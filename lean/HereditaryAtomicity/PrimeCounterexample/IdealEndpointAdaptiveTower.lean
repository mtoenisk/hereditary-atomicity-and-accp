import HereditaryAtomicity.PrimeCounterexample.IdealEndpointComponent
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointTaggedSpecialization
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

/-! # A finite-field round with a marked ideal

A round chooses one field and one cubic on the protected progression. It then
constructs the finite affine component in the ambient algebraic closure and
passes the new marked ideal and generator to the successor state.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open Polynomial Module IntermediateField MixedRoundPreparation MixedConstantChoice
open MixedSpecialization TwoEndpointProjection MixedAdaptiveTower IdealEndpointTaggedSpecialization
open scoped Classical Polynomial IntermediateField nonZeroDivisors WithZero

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {i ℓ s : ℕ}

/-- The marked ideal and its genuine power generator belong to the same affine stage. -/
structure Stage (p : ℕ) [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    (S : Subring U) (ℓ i : ℕ) where
  base : State p S i
  J : Ideal base.A
  power : J^ℓ = Ideal.span {base.endpoint}
  invertible : IsUnit (J : FractionalIdeal base.A⁰ (FractionRing base.A))

/-- The first marked state is determined by the seed ideal and its principal power. -/
def initial (k : IntermediateField (ZMod p) (ConstantClosure p)) [Finite k]
    (hc : ∀ z : k, algebraMap (ConstantClosure p) U z.val ∈ S) (H : S) (hH : (H : U) ≠ 0)
    (J : Ideal S) (hℓ : 0 < ℓ) (hpow : J^ℓ = Ideal.span {H}) : Stage p S ℓ 0 := by
  refine ⟨MixedAdaptiveTower.initial k hc H hH, J, hpow, ?_⟩
  change IsUnit (J : FractionalIdeal S⁰ (FractionRing S))
  apply (isUnit_pow_iff hℓ.ne').mp
  rw [← FractionalIdeal.coeIdeal_pow, hpow]
  apply (FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing S)).mp
  exact FractionalIdeal.coe_ideal_span_singleton_mul_inv _ (fun h => hH (congrArg Subtype.val h))

variable (Z : Stage p S ℓ i) {u : Fin s → S}

/-- Before choosing new constants, compute the labels, transverse parameter and
round weights. The same exponents satisfy the Newton side and the residue period. -/
theorem prepare {ρ : Type*} [Fintype ρ] [Algebra.FiniteType ℤ S]
    (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤) (u : Fin s → S)
    (request : Tags Z.base.A → Requests Z.base) (hℓ : ¬p ∣ ℓ)
    {C K : Type*} [Field C] [Field K] (α : Z.base.A →+* K) (v : Valuation K ℤᵐ⁰)
    (hpole : 0 < (v (α Z.base.endpoint)).log) (F : Tags Z.base.A → K[X])
    (φ : C →+* K) (hφ : ∀ x, v (φ x) ≤ 1)
    (firstBound protect : ℕ) (secondBound : ℕ → ℕ) :
    ∃ (B : MixedAdaptiveTower.Prepared Z.base u) (q : ℕ),
      B.request = request B.T ∧ B.J = baseLabels a ha Z.base B.request ∧
      0 < q ∧ B.weights.m = ℓ*q ∧ labelPeriod B.P Z.base.k ∣ q ∧
      firstBound < B.weights.m ∧ secondBound q < B.weights.n ∧
      B.weights.m * protect < B.weights.m+B.weights.n ∧
      IdealEndpointExponents.MarkedExponents v (α Z.base.endpoint) (α B.P.w) (F B.T) φ p ℓ q B.weights.n := by
  let : Algebra.FiniteType ℤ Z.base.A := finiteType_of_inclusion Z.base.inc Z.base.finiteA
  obtain ⟨T⟩ := exists_tags Z.base.A
  obtain ⟨θ,hθ⟩ := fresh Z.base
  let R := request T
  let J := baseLabels a ha Z.base R
  let N := 8*(R.generatorBound+1)
  let P := labels Z.base T J (rhs Z.base u θ N)
  obtain ⟨W,hN,q,ht,hq,hm,hm₀,hn,hprot,_,hside,_⟩ :=
    IdealEndpointTaggedSpecialization.exists_marked_weights P Z.base.k Z.J Z.power
      (Fact.out : p.Prime) hℓ α v hpole (F T) φ hφ i R.generatorBound T.height
      R.endpointPole (coordDegree Z.base T J) (priorPeak Z.base) R.extraDegree N
      (by dsimp [N]; omega) (by dsimp [N]; omega) firstBound protect secondBound
  let B : MixedAdaptiveTower.Prepared Z.base u := ⟨R,T,J,θ,hθ,W⟩
  have hP : B.P = P := by
    change labels Z.base T J (rhs Z.base u θ W.N) = _
    rw [hN]
  exact ⟨B,q,rfl,rfl,hq,hm,hP ▸ ht,hm₀,hn,hprot,hP ▸ hside⟩

variable (B : MixedAdaptiveTower.Prepared Z.base u) (q : ℕ)
variable (H : MvPolynomial (Fin 4) (ConstantClosure p))

/-- The finite-field arithmetic tests and the marked relations on the actual component. -/
structure Selected where
  K : IntermediateField Z.base.k (ConstantClosure p)
  finiteK : FiniteDimensional Z.base.k K
  degree_large : i+1 < finrank Z.base.k K
  prime : (finrank Z.base.k K).Prime
  past_period : finrank Z.base.k K ≡ 1 [MOD Z.base.period]
  residue : finrank Z.base.k K ≡ 1 [MOD coordDegree Z.base B.T B.J]
  allowed : finrank Z.base.k K ∉ Z.base.banned
  coeff : Parameters K
  onOpen : MvPolynomial.eval (algebraMap K (ConstantClosure p) ∘ coordinates coeff) H ≠ 0
  avoid : (coeff.1 : ConstantClosure p) ∉ B.excluded
  primitive : Z.base.k⟮coeff.1⟯ = ⊤
  cubic : coeff.2.2.2 ≠ 0
  protected_at : ∀ a : B.P.points, let G := markedSheet B.P K coeff B.weights.m B.weights.n q a
    Irreducible G ∧ G.Separable ∧ ∀ r : ConstantClosure p, aeval r G = 0 →
      r ∈ reserve B.P K coeff B.weights.m B.weights.n
  A : Subring U
  inc : Z.base.A ≤ A
  finiteA : (Subring.inclusion inc).Finite
  constants : ∀ v : K, algebraMap (ConstantClosure p) U v.val ∈ A
  H' : A
  y : A
  J' : Ideal A
  H'_ne : (H' : U) ≠ 0
  y_ne : (y : U) ≠ 0
  split : (H' : U)*(y : U)^ℓ = (Z.base.endpoint : U)
  ordinary : (H' : U)^q+(y : U)^B.weights.n+
    (oldTagged B.T.slots (fun j => (B.T.a j : U)) ((MixedOrdinary.cubic coeff.1 coeff.2.1
      coeff.2.2.1 coeff.2.2.2).map ((algebraMap (ConstantClosure p) U).comp K.val.toRingHom))).eval (y : U) =
      (B.P.w : U)
  recurrence : Z.J.map (Subring.inclusion inc) = Ideal.span {y}*J'
  power : J'^ℓ = Ideal.span {H'}
  invertible : IsUnit (J' : FractionalIdeal A⁰ (FractionRing A))
  generated : A = IdealEndpointGluing.componentRing Z.base.A
    ((algebraMap (ConstantClosure p) U).comp K.val.toRingHom) Z.J (y : U)
  m_eq : B.weights.m = ℓ*q
  period_dvd : labelPeriod B.P Z.base.k ∣ q

/-- Selection constructs its finite subring and certifies the marked polynomial
over each reserved label, using the same parameters in both statements. -/
theorem select [IsAlgClosed U] (hℓ : 0 < ℓ) (hm : B.weights.m = ℓ*q)
    (ht : labelPeriod B.P Z.base.k ∣ q) (hH : H ≠ 0)
    (count : UniformEntin B.P Z.base.k B.weights.m B.weights.n) :
    Nonempty (Selected Z B q H) := by
  obtain ⟨K,hK,hl,hp,hperiod,hr,ha,c,hop,hx,hprim,hc,hfib⟩ :=
    exists_extension_cubic_congr B.P B.weights.m B.weights.n B.six B.bound H hH B.excluded
      Z.base.banned (i+1) Z.base.period Z.base.period_pos count
  let := hK
  have hfg := Z.J.fg_of_isUnit (IsFractionRing.injective Z.base.A (FractionRing Z.base.A)) Z.invertible
  obtain ⟨A,inc,hA,hconst,H',y,J',hH',hy,hsplit,hrel,hrec,hpow,hinv,hgen⟩ :=
    IdealEndpointGluing.exists_tagged_marked_component K Z.base.A Z.base.constants Z.J hfg
      Z.base.endpoint B.P.w Z.base.nonzero Z.power hℓ (Nat.zero_lt_of_lt B.weights.m_large) hm
      B.six B.T.slots B.T.a B.bound c.1 c.2.1 c.2.2.1 c.2.2.2
  exact ⟨⟨K,hK,hl,hp,hperiod,hr,ha,c,hop,hx,hprim,hc,
    fun a => markedSheet_of_selected B.P K c B.weights.n a hm ht (hfib a),
    A,inc,hA,hconst,H',y,J',hH',hy,hsplit,hrel,hrec,hpow,hinv,hgen,hm,ht⟩⟩

variable {Z B q H} (Y : Selected Z B q H)

private theorem positive_field_degree {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (E : IntermediateField k Ω) (hE : FiniteDimensional k E) : 0 < finrank k E := by
  let := hE
  exact finrank_pos

/-- Advance the ordinary clock, including the degree of the new reservation. -/
def Selected.nextBase : State p S (i+1) := by
  let := Y.finiteK
  let : Finite Y.K := Module.finite_of_finite Z.base.k
  let d := finrank Y.K (reserve B.P Y.K Y.coeff B.weights.m B.weights.n)
  refine
    { k := Y.K.restrictScalars (ZMod p)
      finiteK := (inferInstance : Finite Y.K)
      A := Y.A
      inc := Z.base.inc.trans Y.inc
      finiteA := Y.finiteA.comp Z.base.finiteA
      constants := Y.constants
      endpoint := Y.H'
      nonzero := Y.H'_ne
      room := ?_
      θ := Fin.snoc Z.base.θ (B.θ : ConstantClosure p)
      c := Fin.snoc Z.base.c (Y.coeff.1 : ConstantClosure p)
      N := Fin.snoc Z.base.N B.weights.N
      m := Fin.snoc Z.base.m B.weights.m
      distinct := Fin.snoc_injective_of_injective Z.base.distinct B.fresh
      positive := Fin.lastCases (by simpa using B.weights.positive) (fun j => by simp [Z.base.positive])
      banned := Z.base.banned ∪ d.primeFactors
      period := Nat.lcm Z.base.period d
      period_pos := Nat.lcm_pos Z.base.period_pos
        (positive_field_degree _ (finite_reserve B.P Y.K Y.coeff B.weights.m B.weights.n)) }
  change i+1 < Nat.card Y.K
  rw [Module.natCard_eq_pow_finrank (K := Z.base.k)]
  exact Y.degree_large.trans ((finrank Z.base.k Y.K).lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left Finite.one_lt_card _))

/-- The successor retains the actual divided ideal and its power identity. -/
def Selected.next : Stage p S ℓ (i+1) := ⟨Y.nextBase, Y.J', Y.power, Y.invertible⟩

/-- A recorded round retains the old prepared data and the actual finite component. -/
structure Round (Z : Stage p S ℓ i) (u : Fin s → S) where
  B : MixedAdaptiveTower.Prepared Z.base u
  q : ℕ
  H : MvPolynomial (Fin 4) (ConstantClosure p)
  selected : Selected Z B q H

/-- Iterate the marked ordinary transition. The per-stage inputs consist of
the exponent choice, a nonzero open equation, and the simultaneous counting
estimate. The rings, ideals, roots and constant extensions are constructed. -/
theorem exists_ordinary_tower [IsAlgClosed U] (start : Stage p S ℓ 0) (u : Fin s → S)
    (hℓ : 0 < ℓ) (choices : ∀ i (Z : Stage p S ℓ i),
      ∃ (B : MixedAdaptiveTower.Prepared Z.base u) (q : ℕ),
        B.weights.m = ℓ*q ∧ labelPeriod B.P Z.base.k ∣ q ∧
        ∃ H : MvPolynomial (Fin 4) (ConstantClosure p), H ≠ 0 ∧
          UniformEntin B.P Z.base.k B.weights.m B.weights.n) :
    ∃ (T : (i : ℕ) → Stage p S ℓ i) (R : (i : ℕ) → Round (T i) u),
      T 0 = start ∧ ∀ i, T (i+1) = (R i).selected.next := by
  have available (i : ℕ) (Z : Stage p S ℓ i) : Nonempty (Round Z u) := by
    obtain ⟨B,q,hm,ht,H,hH,count⟩ := choices i Z
    obtain ⟨Y⟩ := select Z B q H hℓ hm ht hH count
    exact ⟨⟨B,q,H,Y⟩⟩
  let choose (i : ℕ) (Z : Stage p S ℓ i) := Classical.choice (available i Z)
  let T : (i : ℕ) → Stage p S ℓ i := Nat.rec start fun n Z => (choose n Z).selected.next
  exact ⟨T,fun n => choose n (T n),rfl,fun _ => rfl⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
