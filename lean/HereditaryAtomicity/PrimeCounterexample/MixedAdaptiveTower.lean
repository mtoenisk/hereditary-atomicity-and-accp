import HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice
import HereditaryAtomicity.PrimeCounterexample.MixedRoundPreparation
import HereditaryAtomicity.PrimeCounterexample.MixedArithmeticComponent

/-! # Chronological construction of the mixed arithmetic rings

Each round begins with a finite subring extension of the fixed affine seed in
one overfield. Its geometric labels, transverse form, degree margins and
exceptional equation are chosen before the finite constant field. The selected
cubic determines a literal next ring and a reservation carried into all future
constant choices.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open IntermediateField Module Polynomial
open scoped Classical Polynomial IntermediateField
open MixedRoundPreparation MixedConstantChoice MixedSpecialization MixedProjection TwoEndpointProjection

abbrev ConstantClosure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

variable (p : ℕ) [Fact p.Prime]
variable {U : Type*} [Field U] [Algebra (ConstantClosure p) U] (S : Subring U)

/-- Only choices made through the end of round i-1 are stored here. -/
structure State (i : ℕ) where
  k : IntermediateField (ZMod p) (ConstantClosure p)
  finiteK : Finite k
  A : Subring U
  inc : S ≤ A
  finiteA : (Subring.inclusion inc).Finite
  constants : ∀ z : k, algebraMap (ConstantClosure p) U z.val ∈ A
  endpoint : A
  nonzero : (endpoint : U) ≠ 0
  room : i < Nat.card k
  θ : Fin i → (ConstantClosure p)
  c : Fin i → (ConstantClosure p)
  N : Fin i → ℕ
  m : Fin i → ℕ
  distinct : Function.Injective θ
  positive : ∀ j, 0 < N j
  banned : Finset ℕ
  period : ℕ
  period_pos : 0 < period

attribute [instance] State.finiteK

variable {p S} {i : ℕ}

def initial (k : IntermediateField (ZMod p) (ConstantClosure p)) [Finite k] (hc : ∀ z : k, algebraMap (ConstantClosure p) U z.val ∈ S)
    (e : S) (he : (e : U) ≠ 0) : State p S 0 where
  k := k
  finiteK := inferInstance
  A := S
  inc := le_rfl
  finiteA := RingHom.Finite.of_surjective _ Function.surjective_id
  constants := hc
  endpoint := e
  nonzero := he
  room := Nat.card_pos
  θ := Fin.elim0
  c := Fin.elim0
  N := Fin.elim0
  m := Fin.elim0
  distinct := fun j => j.elim0
  positive := fun j => j.elim0
  banned := ∅
  period := 1
  period_pos := Nat.one_pos

theorem fresh (Z : State p S i) : ∃ θ : Z.k, (θ : (ConstantClosure p)) ∉ Set.range Z.θ := by
  classical
  by_contra! h
  let f (x : Z.k) : Fin i := (h x).choose
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact (h x).choose_spec.symm.trans ((congrArg Z.θ he).trans (h y).choose_spec)
  have hle := Nat.card_le_card_of_injective _ hf
  rw [Nat.card_fin] at hle
  exact (Nat.not_le_of_lt Z.room) hle

/-- Quantities and additional marked points which may depend on the completed
prefix. For example one may request the old boundary pole and points on
finitely many old protected divisors. -/
structure Requests (Z : State p S i) where
  generatorBound : ℕ
  endpointPole : ℕ
  extraDegree : ℕ
  extraPoints : Finset (Z.A →+* (ConstantClosure p))

variable {s : ℕ}

def oldConstant (Z : State p S i) : Z.k →+* Z.A :=
  ((algebraMap (ConstantClosure p) U).comp Z.k.val.toRingHom).codRestrict Z.A Z.constants

/-- The transverse equation uses the coefficients of the already chosen field. -/
def rhs (Z : State p S i) (u : Fin s → S) (θ : Z.k) (N : ℕ) : Z.A :=
  (∑ j : Fin s, oldConstant Z (θ ^ (j : ℕ)) * Subring.inclusion Z.inc (u j)) ^ N

def labels (Z : State p S i) (T : Tags Z.A) (points : Finset (Z.A →+* (ConstantClosure p))) (w : Z.A) :
    Labels Z.A (ConstantClosure p) :=
  ⟨points,T.slots,T.a,T.generate,Z.endpoint,w⟩

def baseLabels {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (Z : State p S i) (R : Requests Z) : Finset (Z.A →+* (ConstantClosure p)) :=
  stageMarks p Z.inc Z.finiteA a ha i ∪ R.extraPoints

def coordDegree (Z : State p S i) (T : Tags Z.A) (J : Finset (Z.A →+* (ConstantClosure p))) :=
  finrank Z.k (coords (labels Z T J 0) Z.k J)

def priorPeak (Z : State p S i) := Finset.univ.sup Z.m

/-- Everything needed to state the finite-field estimate is fixed by the
beginning of the parameter selection. -/
structure Prepared (Z : State p S i) (u : Fin s → S) where
  request : Requests Z
  T : Tags Z.A
  J : Finset (Z.A →+* (ConstantClosure p))
  θ : Z.k
  fresh : (θ : (ConstantClosure p)) ∉ Set.range Z.θ
  weights : Weights p i request.generatorBound T.height request.endpointPole
    (coordDegree Z T J) (priorPeak Z) request.extraDegree

def Prepared.P {Z : State p S i} {u : Fin s → S} (B : Prepared Z u) :=
  labels Z B.T B.J (rhs Z u B.θ B.weights.N)

theorem prepare {ρ : Type*} [Fintype ρ] [Algebra.FiniteType ℤ S]
    (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤) (u : Fin s → S)
    (Z : State p S i) (request : Tags Z.A → Requests Z) :
    ∃ B : Prepared Z u, B.request = request B.T ∧ B.J = baseLabels a ha Z B.request := by
  let : Algebra.FiniteType ℤ Z.A := finiteType_of_inclusion Z.inc Z.finiteA
  obtain ⟨T⟩ := exists_tags Z.A
  obtain ⟨θ,hθ⟩ := fresh Z
  let R := request T
  let J := baseLabels a ha Z R
  obtain ⟨W⟩ := exists_weights p i R.generatorBound T.height R.endpointPole
    (coordDegree Z T J) (priorPeak Z) R.extraDegree
  exact ⟨⟨R,T,J,θ,hθ,W⟩,rfl,rfl⟩

section Selection

variable {Z : State p S i} {u : Fin s → S} (B : Prepared Z u)

def Prepared.excluded : Finset (ConstantClosure p) := by
  classical
  let history (j : Fin i) : Past (ConstantClosure p) := ⟨Z.θ j,Z.c j,Z.N j,Z.m j⟩
  let transverse := (finite_exclusions s history B.θ B.weights.N Z.distinct Z.positive).toFinset
  exact insert 0 (transverse ∪ B.J.image (fun v => v B.P.w))

theorem Prepared.six : 6 < B.weights.n :=
  (le_max_left _ _).trans_lt B.weights.slotBound

theorem Prepared.bound (j : ℕ) (hj : j ∈ B.T.slots) : j < B.weights.n :=
  (B.T.le_height j hj).trans_lt B.weights.slotBound

/-- The selected cubic and its entire finite arithmetic component. The
exceptional equation may have geometric coefficients. -/
structure Selected (H : MvPolynomial (Fin 4) (ConstantClosure p)) where
  K : IntermediateField Z.k (ConstantClosure p)
  finiteK : FiniteDimensional Z.k K
  degree_large : i+1 < finrank Z.k K
  prime : (finrank Z.k K).Prime
  past_period : finrank Z.k K ≡ 1 [MOD Z.period]
  residue : finrank Z.k K ≡ 1 [MOD coordDegree Z B.T B.J]
  allowed : finrank Z.k K ∉ Z.banned
  coeff : Parameters K
  onOpen : MvPolynomial.eval (algebraMap K (ConstantClosure p) ∘ coordinates coeff) H ≠ 0
  avoid : (coeff.1 : (ConstantClosure p)) ∉ B.excluded
  primitive : Z.k⟮coeff.1⟯ = ⊤
  cubic : coeff.2.2.2 ≠ 0
  irreducible : ∀ v, Irreducible (sheet B.P K coeff B.weights.m B.weights.n v)
  A : Subring U
  inc : Z.A ≤ A
  finiteA : (Subring.inclusion inc).Finite
  constants : ∀ v : K, algebraMap (ConstantClosure p) U v.val ∈ A
  x : A
  y : A
  x_ne : (x : U) ≠ 0
  y_ne : (y : U) ≠ 0
  split : (x : U)*(y : U) = (Z.endpoint : U)
  ordinary : (x : U)^B.weights.m+(y : U)^B.weights.n+
    (oldTagged B.T.slots (fun j => (B.T.a j : U)) ((MixedOrdinary.cubic coeff.1 coeff.2.1
      coeff.2.2.1 coeff.2.2.2).map ((algebraMap (ConstantClosure p) U).comp K.val.toRingHom))).eval (y : U) =
      (B.P.w : U)
  generated : A = Subring.closure (((Z.A : Set U) ∪ Set.range ((algebraMap (ConstantClosure p) U).comp K.val.toRingHom)) ∪
    ({(x : U),(y : U)} : Set U))

theorem select [IsAlgClosed U] (H : MvPolynomial (Fin 4) (ConstantClosure p)) (hH : H ≠ 0)
    (count : UniformEntin B.P Z.k B.weights.m B.weights.n) : Nonempty (Selected B H) := by
  obtain ⟨K,hK,hl,hp,hperiod,hr,ha,c,hop,hx,hprim,hc,hfib⟩ := exists_extension_cubic_congr B.P B.weights.m
    B.weights.n B.six B.bound H hH B.excluded Z.banned (i+1) Z.period Z.period_pos count
  let := hK
  have hm : 0 < B.weights.m := Nat.zero_lt_of_lt B.weights.m_large
  obtain ⟨A,inc,hA,hconst,x,y,hx',hy',hxy,hrel,hgen⟩ := MixedEmbeddedStage.exists_tagged_component_generated
    K Z.A Z.constants Z.endpoint B.P.w Z.nonzero B.T.slots B.T.a c.1 c.2.1 c.2.2.1 c.2.2.2
    hm B.six B.bound
  exact ⟨⟨K,hK,hl,hp,hperiod,hr,ha,c,hop,hx,hprim,hc,hfib,A,inc,hA,hconst,x,y,hx',hy',hxy,hrel,hgen⟩⟩

variable {B} {H : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected B H)

def Selected.reserved := finrank Y.K (reserve B.P Y.K Y.coeff B.weights.m B.weights.n)

def Selected.next : State p S (i+1) := by
  letI := Y.finiteK
  letI : Finite Y.K := Module.finite_of_finite Z.k
  refine
    { k := Y.K.restrictScalars (ZMod p)
      finiteK := (inferInstance : Finite Y.K)
      A := Y.A
      inc := Z.inc.trans Y.inc
      finiteA := Y.finiteA.comp Z.finiteA
      constants := Y.constants
      endpoint := Y.x
      nonzero := Y.x_ne
      room := ?_
      θ := Fin.snoc Z.θ (B.θ : (ConstantClosure p))
      c := Fin.snoc Z.c (Y.coeff.1 : (ConstantClosure p))
      N := Fin.snoc Z.N B.weights.N
      m := Fin.snoc Z.m B.weights.m
      distinct := Fin.snoc_injective_of_injective Z.distinct B.fresh
      positive := Fin.lastCases (by simpa using B.weights.positive) (fun j => by simp [Z.positive])
      banned := Z.banned ∪ Y.reserved.primeFactors
      period := Nat.lcm Z.period Y.reserved
      period_pos := Nat.lcm_pos Z.period_pos (by
        let := finite_reserve B.P Y.K Y.coeff B.weights.m B.weights.n
        exact finrank_pos) }
  change i+1 < Nat.card Y.K
  rw [Module.natCard_eq_pow_finrank (K := Z.k)]
  exact Y.degree_large.trans ((finrank Z.k Y.K).lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left Finite.one_lt_card _))

end Selection

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
