import HereditaryAtomicity.PrimeCounterexample.MixedIncidence
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The four-parameter family of cubic incidence equations

Quadratic and cubic coefficients remain independent coordinates in the
horizontal candidate ring. Constant and linear coefficients are the two
coordinates cut out by the double-root equations.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedIncidence

open scoped TensorProduct Polynomial
open Polynomial MixedOrdinary OrdinaryPresentation

abbrev Parameters (k : Type*) [CommRing k] := MvPolynomial (Fin 4) k
abbrev High (B : Type*) [CommRing B] := MvPolynomial (Fin 2) B

/-- Read the four universal coefficients as quadratic and cubic parameters
followed by independent linear and constant polynomial variables. -/
def familyEquiv (k B : Type*) [CommRing k] [CommRing B] [Algebra k B] :
    Parameters k ⊗[k] B ≃+* (High B)[X][X] :=
  (Algebra.TensorProduct.comm k _ _).toRingEquiv.trans <|
    (MvPolynomial.algebraTensorAlgEquiv k B).toRingEquiv.trans <|
      (MvPolynomial.finSuccEquiv B 3).toRingEquiv.trans
        (Polynomial.mapAlgEquiv (MvPolynomial.finSuccEquiv B 2)).toRingEquiv

private theorem map_regular {B D : Type*} [CommRing B] [CommRing D] (f : B ≃+* D)
    {t : B} (ht : IsLeftRegular t) : IsLeftRegular (f t) := by
  intro x y he
  apply f.symm.injective
  apply ht
  simpa only [map_mul, f.symm_apply_apply] using congrArg f.symm he

private theorem pair_of_equiv {B D : Type*} [CommRing B] [CommRing D] (e : B ≃+* D)
    (h g : B) (hh : IsLeftRegular h) (hg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {h}) g)) :
    IsLeftRegular (e h) ∧ IsLeftRegular (Ideal.Quotient.mk (Ideal.span {e h}) (e g)) := by
  have hm : Ideal.span {e h} = (Ideal.span {h}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact ⟨map_regular e hh, map_regular (Ideal.quotientEquiv _ _ e hm) hg⟩

/-- The graph in the actual four-dimensional affine parameter space. -/
def graphConstant (k : Type*) {B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    (U : High B) : Parameters k ⊗[k] B :=
  (familyEquiv k B).symm (X - C (C U))

def graphLinear (k : Type*) {B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    (V : High B) : Parameters k ⊗[k] B :=
  (familyEquiv k B).symm (C (X - C V))

/-- One nonzero polynomial handles every prime of every specialized graph,
including in nonreduced and reducible horizontal candidate rings. -/
theorem exists_cubic_graph_open {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (U V : High B) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ {E : Type*} [CommRing E] [Algebra (Parameters k) E],
      IsUnit (algebraMap (Parameters k) E a) →
      ∀ (P : PrimeSpectrum (E ⊗[Parameters k] (Parameters k ⊗[k] B))),
      (1 : E) ⊗ₜ[Parameters k] graphConstant k U ∈ P.asIdeal →
      (1 : E) ⊗ₜ[Parameters k] graphLinear k V ∈ P.asIdeal →
        2 ≤ @Ideal.height (E ⊗[Parameters k] (Parameters k ⊗[k] B)) _ P.asIdeal := by
  obtain ⟨hh, hg⟩ := graph_regular_pair U V
  obtain ⟨hh', hg'⟩ := pair_of_equiv (familyEquiv k B).symm _ _ hh hg
  obtain ⟨a,ha,hreg⟩ := exists_principalOpen_regular_pair (R := Parameters k)
    (graphConstant k U) (graphLinear k V) hh' hg'
  refine ⟨a,ha,?_⟩
  intro E _ _ hE P hp hq
  obtain ⟨h₁, h₂⟩ := hreg hE
  exact two_le_height_of_regular_pair _ _ h₁ h₂ _ hp hq

/-- The two graph functions on the actual ratio chart are evaluated in its
polynomial ring on the high coefficients. -/
def cubicGraph {B : Type*} [CommRing B] (e w : B) (T : B[X]) (m n : ℕ) (u : Bˣ) :
    High B × High B :=
  let f := MvPolynomial.C (σ := Fin 2) (R := B)
  prescribedCoefficients (f e) (f w) (T.map f) m n (Units.map f.toMonoidHom u)
    (MvPolynomial.X 0) (MvPolynomial.X 1)

private def nestedEval {B : Type*} [CommRing B] (c : Fin 4 → B) : (High B)[X][X] →+* B :=
  eval₂RingHom (eval₂RingHom (MvPolynomial.eval ![c 2,c 3]) (c 1)) (c 0)

private def splitEquiv (B : Type*) [CommRing B] :
    MvPolynomial (Fin 4) B ≃ₐ[B] (High B)[X][X] :=
  (MvPolynomial.finSuccEquiv B 3).trans (Polynomial.mapAlgEquiv (MvPolynomial.finSuccEquiv B 2))

private theorem nestedEval_split {B : Type*} [CommRing B] (c : Fin 4 → B)
    (p : MvPolynomial (Fin 4) B) : nestedEval c (splitEquiv B p) = MvPolynomial.eval c p := by
  suffices h : (nestedEval c).comp (splitEquiv B).toRingHom = MvPolynomial.eval c from
    DFunLike.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro b
    simp [nestedEval, splitEquiv, MvPolynomial.finSuccEquiv_apply]
  · intro i
    rw [MvPolynomial.eval_X]
    change nestedEval c (((MvPolynomial.finSuccEquiv B 3) (MvPolynomial.X i)).map
      (MvPolynomial.finSuccEquiv B 2).toRingHom) = c i
    induction i using Fin.cases with
    | zero => simp [MvPolynomial.finSuccEquiv_X_zero, nestedEval]
    | succ j =>
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
      induction j using Fin.cases with
      | zero => simp [MvPolynomial.finSuccEquiv_X_zero, nestedEval]
      | succ i =>
        rw [show (MvPolynomial.finSuccEquiv B 2).toRingHom (MvPolynomial.X i.succ) =
          Polynomial.C (MvPolynomial.X i) from MvPolynomial.finSuccEquiv_X_succ]
        fin_cases i <;> simp [nestedEval]

private theorem nestedEval_family_tmul {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (c : Fin 4 → k) (p : Parameters k) (b : B) :
    nestedEval (algebraMap k B ∘ c) (familyEquiv k B (p ⊗ₜ[k] b)) =
      algebraMap k B (MvPolynomial.eval c p) * b := by
  change nestedEval _ (splitEquiv B ((MvPolynomial.algebraTensorAlgEquiv k B)
    ((Algebra.TensorProduct.comm k _ _) (p ⊗ₜ[k] b)))) = _
  rw [nestedEval_split]
  rw [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul,
    MvPolynomial.smul_eval, ← MvPolynomial.map_eval, mul_comm]

/-- After substituting four constants, the graph is cut out inside the
original candidate ring by the two evaluated graph functions. -/
theorem exists_specialized_graph_open {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (U V : High B) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      ∀ P : PrimeSpectrum B,
        algebraMap k B (c 0) - MvPolynomial.eval ![algebraMap k B (c 2), algebraMap k B (c 3)] U
          ∈ P.asIdeal →
        algebraMap k B (c 1) - MvPolynomial.eval ![algebraMap k B (c 2), algebraMap k B (c 3)] V
          ∈ P.asIdeal → 2 ≤ P.asIdeal.height := by
  obtain ⟨a,ha,hreg⟩ := exists_cubic_graph_open (k := k) U V
  refine ⟨a, ha, ?_⟩
  intro c hc P h₀ h₁
  let R := Parameters k
  let S := R ⊗[k] B
  let : Algebra R k := (MvPolynomial.eval c).toAlgebra
  have : IsScalarTower k R k := IsScalarTower.of_algebraMap_eq fun r => by
    change r = MvPolynomial.eval c (MvPolynomial.C r)
    simp
  let e := (Algebra.TensorProduct.cancelBaseChange k R k k B).trans (Algebra.TensorProduct.lid k B)
  let f : S →+* B := (nestedEval (algebraMap k B ∘ c)).comp (familyEquiv k B).toRingHom
  have hf (s : S) : e ((1 : k) ⊗ₜ[R] s) = f s := by
    induction s using TensorProduct.inductionOn with
    | tmul r b =>
      change e ((1 : k) ⊗ₜ[R] (r ⊗ₜ[k] b)) = nestedEval _ (familyEquiv k B _)
      rw [nestedEval_family_tmul]
      simp [e, Algebra.smul_def]
      rfl
    | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
  let Q := PrimeSpectrum.comap e.toRingHom P
  have hht : 2 ≤ Q.asIdeal.height := by
    apply hreg (E := k) (by exact isUnit_iff_ne_zero.mpr hc) Q
    · change e ((1 : k) ⊗ₜ[R] graphConstant k U) ∈ P.asIdeal
      rw [hf]
      simpa [f, graphConstant, nestedEval] using h₀
    · change e ((1 : k) ⊗ₜ[R] graphLinear k V) ∈ P.asIdeal
      rw [hf]
      simpa [f, graphLinear, nestedEval] using h₁
  change 2 ≤ (P.asIdeal.comap e.toRingEquiv).height at hht
  rwa [RingEquiv.height_comap] at hht

/-- Mapping the two prescribed coefficients only requires functoriality
of the eliminant, including over nonreduced specializations. -/
theorem map_prescribedCoefficients {B D : Type*} [CommRing B] [CommRing D] (f : B →+* D)
    (e w : B) (T : B[X]) (m n : ℕ) (u : Bˣ) (c₂ c₃ : B) :
    Prod.map f f (prescribedCoefficients e w T m n u c₂ c₃) =
      prescribedCoefficients (f e) (f w) (T.map f) m n (Units.map f.toMonoidHom u) (f c₂) (f c₃) := by
  let z := prescribedCoefficients e w T m n u c₂ c₃
  let P := ratioEliminant e w (T + cubic z.1 z.2 c₂ c₃) m n
  have hz : P.eval (u : B) = 0 ∧ P.derivative.eval (u : B) = 0 :=
    (double_root_iff_prescribedCoefficients e w T m n u z.1 z.2 c₂ c₃).2 (Prod.eta z)
  have hP : ratioEliminant (f e) (f w)
      (T.map f + cubic (f z.1) (f z.2) (f c₂) (f c₃)) m n = P.map f := by
    simp [P, ratioEliminant, cubic]
  apply (double_root_iff_prescribedCoefficients (f e) (f w) (T.map f) m n
    (Units.map f.toMonoidHom u) (f z.1) (f z.2) (f c₂) (f c₃)).1
  rw [hP]
  change (P.map f).eval (f u) = 0 ∧ (P.map f).derivative.eval (f u) = 0
  simp [derivative_map, hz.1, hz.2]

private theorem eval_cubicGraph {B : Type*} [CommRing B] (e w : B) (T : B[X])
    (m n : ℕ) (u : Bˣ) (c₂ c₃ : B) :
    let f := MvPolynomial.eval ![c₂,c₃]
    Prod.map f f (cubicGraph e w T m n u) = prescribedCoefficients e w T m n u c₂ c₃ := by
  let f := MvPolynomial.eval ![c₂,c₃]
  let C' := MvPolynomial.C (σ := Fin 2) (R := B)
  have he : f.comp C' = RingHom.id B := by ext b; simp [f,C']
  have hu : Units.map f.toMonoidHom (Units.map C'.toMonoidHom u) = u := by
    ext; simp [f, C']
  dsimp only
  unfold cubicGraph
  rw [map_prescribedCoefficients, hu, Polynomial.map_map, he, Polynomial.map_id]
  simp [MvPolynomial.eval]

/-- A common root of the specialized eliminant and its derivative on the
unit-ratio chart lies in codimension at least two for every parameter in
one nonempty open. The residue-point map may have any field as target. -/
theorem exists_double_root_open {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (e w : B) (T : B[X]) (m n : ℕ) (u : Bˣ) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      ∀ {K : Type*} [Field K] (φ : B →+* K),
        let d := φ.comp (algebraMap k B)
        let P := ratioEliminant (φ e) (φ w)
          (T.map φ + cubic (d (c 0)) (d (c 1)) (d (c 2)) (d (c 3))) m n
        P.eval (φ u) = 0 → P.derivative.eval (φ u) = 0 → 2 ≤ (RingHom.ker φ).height := by
  let z := cubicGraph e w T m n u
  obtain ⟨a,ha,hopen⟩ := exists_specialized_graph_open (k := k) z.1 z.2
  refine ⟨a,ha,?_⟩
  intro c hc K _ φ
  dsimp only
  intro h₀ h₁
  let d := φ.comp (algebraMap k B)
  let b := algebraMap k B ∘ c
  let q := MvPolynomial.eval ![b 2, b 3]
  let y := Units.map φ.toMonoidHom u
  let v := prescribedCoefficients e w T m n u (b 2) (b 3)
  have hev : Prod.map q q z = v := eval_cubicGraph e w T m n u (b 2) (b 3)
  have hφ := map_prescribedCoefficients φ e w T m n u (b 2) (b 3)
  have hroot := (double_root_iff_prescribedCoefficients (φ e) (φ w) (T.map φ) m n y
    (d (c 0)) (d (c 1)) (d (c 2)) (d (c 3))).1 ⟨h₀,h₁⟩
  have hv : (d (c 0), d (c 1)) = Prod.map φ φ (Prod.map q q z) := by
    rw [hev]
    exact hroot.trans hφ.symm
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  apply hopen c hc ⟨RingHom.ker φ,hprime⟩
  · change φ (b 0 - q z.1) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Prod.fst hv
  · change φ (b 1 - q z.2) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Prod.snd hv

/-- Intersect the nonempty chart opens in the same cubic parameter space. -/
theorem exists_common_cubic_open {k ι : Type*} [Field k] [Fintype ι]
    (Good : ι → (Fin 4 → k) → Prop)
    (h : ∀ i, ∃ a : Parameters k, a ≠ 0 ∧ ∀ c, MvPolynomial.eval c a ≠ 0 → Good i c) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c, MvPolynomial.eval c a ≠ 0 → ∀ i, Good i c := by
  classical
  choose a ha hgood using h
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr (fun i _ => ha i), ?_⟩
  intro c hc i
  apply hgood i c
  rw [map_prod] at hc
  exact (Finset.prod_ne_zero_iff.mp hc) i (Finset.mem_univ i)

/-- Over the algebraic closure (or any infinite field), a nonzero open
parameter polynomial admits an actual tuple of four coefficients. -/
theorem exists_cubic_parameter {k : Type*} [Field k] [Infinite k]
    (a : Parameters k) (ha : a ≠ 0) : ∃ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 := by
  by_contra! h
  exact ha (MvPolynomial.funext fun c => by simpa using h c)

end HereditaryAtomicity.PrimeCounterexample.MixedIncidence
