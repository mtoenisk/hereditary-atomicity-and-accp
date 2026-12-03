import HereditaryAtomicity.PrimeCounterexample.MixedPointSchedule
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointProtected

/-!
# Whole-tower mixed point comparison from irreducible ordinary fibres

A protected label supplies a monic irreducible fibre polynomial over its finite
coordinate field. The formulas below evaluate the ordinary equations at the
point, transfer the root through any embedding of the chosen cubic constants,
and apply the reserved-degree theorem to the final constant field.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedPoints

open Polynomial IntermediateField Module Filter
open scoped Polynomial
open MixedSpecialization TwoEndpointProjection OrdinaryPresentation
open HereditaryAtomicity.CharTwoCounterexample

variable {D : Type*} [CommRing D] (p : ℕ) [Fact p.Prime]

variable (C : ℕ → IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)))
abbrev FinalConstants := (⨆ n, C n : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)))

/-- Inclusion of the constants of one round in the final constants. -/
def toFinal (i : ℕ) : C i →+* (FinalConstants p C) := (inclusion (le_iSup C i)).toRingHom

/-- The defining equations in the tower ring. Only the old-stage generators
occupy slots; the cubic coefficients belong to the new finite constants. -/
structure TaggedRound [Algebra (FinalConstants p C) D] (i : ℕ) (A : Subring D) (t : D) where
  e : A
  w : A
  x : D
  m : ℕ
  n : ℕ
  H : ℕ
  m_pos : 0 < m
  markerBound : 6 ≤ H
  high : H < n
  slots : Finset ℕ
  a : ℕ → A
  generate : Algebra.adjoin ℤ (a '' (slots : Set ℕ)) = ⊤
  slotBound : ∀ j ∈ slots, 6 < j ∧ j ≤ H
  c₀ : C i
  c₁ : C i
  c₂ : C i
  c₃ : C i
  split : x * t = e
  ordinary : x^m+t^n+(oldTagged slots (fun j => (a j : D))
    ((MixedOrdinary.cubic (toFinal p C i c₀) (toFinal p C i c₁)
      (toFinal p C i c₂) (toFinal p C i c₃)).map (algebraMap (FinalConstants p C) D))).eval t = w

variable [Algebra (FinalConstants p C) D] {i : ℕ} {A : Subring D} {t : D}
variable (S : TaggedRound p C i A t)

def fibre (L : IntermediateField (C i) (AlgebraicClosure (ZMod p))) (u : A →+* L) : L[X] :=
  let τ := algebraMap (C i) L
  taggedFibre (u S.e) (u S.w) (fun j : S.slots => u (S.a j)) (fun j : S.slots => (j : ℕ))
    (τ S.c₀) (τ S.c₁) (τ S.c₂) (τ S.c₃) S.m S.n

open Classical in
theorem fibre_monic_degree (L : IntermediateField (C i) (AlgebraicClosure (ZMod p))) (u : A →+* L) :
    (fibre p C S L u).IsMonicOfDegree (if u S.e = 0 then S.n else S.m + S.n) := by
  have h := taggedFibre_isMonicOfDegree (m := S.m) (u S.e) (u S.w) (fun j : S.slots => u (S.a j))
    (fun j : S.slots => (j : ℕ)) (algebraMap (C i) L S.c₀) (algebraMap (C i) L S.c₁)
    (algebraMap (C i) L S.c₂) (algebraMap (C i) L S.c₃) (S.markerBound.trans_lt S.high)
    (fun j : S.slots => (S.slotBound j j.property).2.trans_lt S.high)
  by_cases he : u S.e = 0 <;> simpa only [fibre, he, ite_true, ite_false] using h

/-- A point whose constant embedding is the distinguished one is a root of
the appropriate specialized fibre polynomial wherever its ratio is nonzero. -/
theorem aeval_fibre (L : IntermediateField (C i) (AlgebraicClosure (ZMod p))) (u : A →+* L) (f : D →+* (AlgebraicClosure (ZMod p)))
    (hu : ∀ a : A, (u a : (AlgebraicClosure (ZMod p))) = f a)
    (hc : ∀ z : C i, f (algebraMap (FinalConstants p C) D (toFinal p C i z)) = (z : (AlgebraicClosure (ZMod p))))
    (ht : f t ≠ 0) : aeval (f t) (fibre p C S L u) = 0 := by
  classical
  let emb := algebraMap L (AlgebraicClosure (ZMod p))
  let τ := algebraMap (C i) L
  let T := MixedOrdinary.taggedTail (fun j : S.slots => u (S.a j))
    (fun j : S.slots => (j : ℕ)) (τ S.c₀) (τ S.c₁) (τ S.c₂) (τ S.c₃)
  have hxy : f S.x * f t = algebraMap L (AlgebraicClosure (ZMod p)) (u S.e) := by
    rw [← map_mul, S.split, ← hu]
    rfl
  have hrel : f S.x ^ S.m + f t ^ S.n + aeval (f t) T = algebraMap L (AlgebraicClosure (ZMod p)) (u S.w) := by
    have eq := congrArg f S.ordinary
    simp only [map_add, map_pow, ← eval_map_apply] at eq
    change _ = (u S.w : (AlgebraicClosure (ZMod p)))
    rw [hu]
    convert eq using 2
    simp [T, MixedOrdinary.taggedTail, oldTagged, MixedOrdinary.cubic, aeval_def,
      eval₂_eq_eval_map, Polynomial.map_sum, eval_finsetSum, hu, τ, hc]
    exact Finset.sum_attach S.slots (fun j => f (S.a j : D) * f t ^ j)
  by_cases he : u S.e = 0
  · have hx : f S.x = 0 := (mul_eq_zero.mp (hxy.trans (by rw [he,map_zero]))).resolve_right ht
    simp only [fibre, taggedFibre, ite_eq_left he]
    change aeval (f t) (endpointZeroPolynomial (u S.w) T S.n) = 0
    simp only [endpointZeroPolynomial, map_add, map_sub, aeval_C, map_pow, aeval_X]
    rw [hx, zero_pow S.m_pos.ne', zero_add] at hrel
    linear_combination hrel
  · simp only [fibre, taggedFibre, ite_eq_right he]
    exact aeval_ratioEliminant _ _ _ hxy hrel

/-- Any embedding of the final constants extends to an automorphism of the
common algebraic closure over the prime field. -/
theorem exists_ambient_extension (u : (FinalConstants p C) →+* (AlgebraicClosure (ZMod p))) :
    ∃ σ : (AlgebraicClosure (ZMod p)) ≃ₐ[(ZMod p)] (AlgebraicClosure (ZMod p)), ∀ a : (FinalConstants p C), σ (a : (AlgebraicClosure (ZMod p))) = u a := by
  let v : (FinalConstants p C) →ₐ[(ZMod p)] (AlgebraicClosure (ZMod p)) := ⟨u, fun z => DFunLike.congr_fun
    (Subsingleton.elim (u.comp (algebraMap (ZMod p) (FinalConstants p C))) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) z⟩
  exact ⟨AlgEquiv.ofBijective (v.liftNormal (AlgebraicClosure (ZMod p))) (AlgHom.normal_bijective (ZMod p) (AlgebraicClosure (ZMod p)) (AlgebraicClosure (ZMod p)) _),
    fun a => v.liftNormal_commutes (AlgebraicClosure (ZMod p)) a⟩

/-- Explicit finite-stage arithmetic data: one field and one full irreducible
polynomial per label, a common coordinate field, and a finite field containing
all roots of the listed polynomials. -/
structure RegisteredFibres (T : Finset (A →+* (AlgebraicClosure (ZMod p)))) where
  E : IntermediateField (C i) (AlgebraicClosure (ZMod p))
  J : IntermediateField (C i) (AlgebraicClosure (ZMod p))
  finiteJ : FiniteDimensional (C i) J
  leJ : E ≤ J
  label : T → IntermediateField (C i) (AlgebraicClosure (ZMod p))
  leE : ∀ u, label u ≤ E
  point : (u : T) → A →+* label u
  evaluates : ∀ u a, (point u a : (AlgebraicClosure (ZMod p))) = u.val a
  irreducible : ∀ u, Irreducible (fibre p C S (label u) (point u))
  roots : ∀ u r, aeval r (fibre p C S (label u) (point u)) = 0 → r ∈ J
  size : ∀ u, relativeDegree (leE u) * (i * (S.m + S.H)) < S.n

variable {T : Finset (A →+* (AlgebraicClosure (ZMod p)))} (R : RegisteredFibres p C S T)
variable (hC : Monotone C) (hfinite : ∀ n, FiniteDimensional (ZMod p) (C n))

/-- The final constants together with all old geometric coordinates. -/
def commonField : Subfield (AlgebraicClosure (ZMod p)) :=
  (adjoin (⨆ n, constantsFrom C hC i n : IntermediateField (C i) (AlgebraicClosure (ZMod p))) (R.E : Set (AlgebraicClosure (ZMod p)))).toSubfield

private theorem old_mem (f : D →+* (AlgebraicClosure (ZMod p))) (hf : f.comp A.subtype ∈ T) (a : A) :
    f a ∈ commonField p C S R hC := by
  let u : T := ⟨f.comp A.subtype,hf⟩
  have he : (R.point u a : (AlgebraicClosure (ZMod p))) = f a := R.evaluates u a
  exact he ▸ subset_adjoin _ _ (R.leE u (R.point u a).property)

include hfinite in
private theorem constants_mem (f : D →+* (AlgebraicClosure (ZMod p))) (a : (FinalConstants p C)) :
    f (algebraMap (FinalConstants p C) D a) ∈ commonField p C S R hC := by
  have hx := embedding_mem_final_constants p C hC hfinite (f.comp (algebraMap (FinalConstants p C) D)) a
  let z := f (algebraMap (FinalConstants p C) D a)
  have hmem : z ∈ (⨆ n, constantsFrom C hC i n : IntermediateField (C i) (AlgebraicClosure (ZMod p))).restrictScalars (ZMod p) := by
    rw [restrictScalars_iSup_constantsFrom]
    exact hx
  exact (adjoin (⨆ n, constantsFrom C hC i n : IntermediateField (C i) (AlgebraicClosure (ZMod p))) (R.E : Set (AlgebraicClosure (ZMod p)))).algebraMap_mem ⟨z,hmem⟩

include hfinite in
/-- The finite registered polynomial controls the degree in the final common
coordinate field even when the point induces a different embedding of the
new constants. Normalize this embedding, use the invariant label list, then
conjugate the polynomial and its root together. -/
theorem degree_at_point (f : D →+* (AlgebraicClosure (ZMod p))) (hf : f.comp A.subtype ∈ T)
    (hconj : ∀ u (σ : (AlgebraicClosure (ZMod p)) ≃+* (AlgebraicClosure (ZMod p))), u ∈ T → σ.toRingHom.comp u ∈ T)
    (hstep : ∀ n ≥ i, let q := relativeDegree (hC (Nat.le_succ n))
      q.Prime ∧ q ∉ (finrank (C i) R.J).primeFactors)
    (ht : f t ≠ 0) : i * (S.m + S.H) < (minpoly (commonField p C S R hC) (f t)).natDegree := by
  obtain ⟨σ,hσ⟩ := exists_ambient_extension p C (f.comp (algebraMap (FinalConstants p C) D))
  let f₀ := σ.symm.toRingHom.comp f
  let u : T := ⟨f₀.comp A.subtype, hconj _ σ.symm.toRingEquiv hf⟩
  let L := R.label u
  let P := fibre p C S L (R.point u)
  let : FiniteDimensional (ZMod p) (C i) := hfinite i
  let : Finite (C i) := Module.finite_of_finite (ZMod p)
  let : FiniteDimensional (C i) R.J := R.finiteJ
  let : Finite R.J := Module.finite_of_finite (C i)
  let : Finite L := Finite.of_injective (inclusion ((R.leE u).trans R.leJ)) (inclusion ((R.leE u).trans R.leJ)).injective
  let B := L.restrictScalars (ZMod p)
  let Z := R.J.restrictScalars (ZMod p)
  let : Finite B := inferInstanceAs (Finite L)
  let : Finite Z := inferInstanceAs (Finite R.J)
  let τ := σ.restrictNormal B
  let P' := P.map τ.toRingHom
  have hz : aeval (f₀ t) P = 0 := by
    apply aeval_fibre p C S L (R.point u) f₀ (R.evaluates u)
    · intro z
      exact σ.symm_apply_eq.mpr (hσ (toFinal p C i z)).symm
    · exact (map_ne_zero σ.symm.toRingHom).mpr ht
  have hroot : f t ∈ R.J := by
    let r : Z := ⟨_, R.roots u _ hz⟩
    have h : ((σ.restrictNormal Z r : Z) : (AlgebraicClosure (ZMod p))) = f t :=
      (σ.restrictNormal_commutes Z r).trans (σ.apply_symm_apply _)
    exact h ▸ (σ.restrictNormal Z r).property
  have hz' : aeval (f t) P' = 0 := by
    have he := map_aeval_eq_aeval_map (φ := τ.toRingHom) (ψ := σ.toRingHom)
      (RingHom.ext (σ.restrictNormal_commutes B)) P (f₀ t)
    have he' : aeval (σ (f₀ t)) P' = 0 :=
      he.symm.trans ((congrArg σ hz).trans (map_zero σ))
    exact (show σ (f₀ t) = f t from σ.apply_symm_apply _) ▸ he'
  have hm := fibre_monic_degree p C S L (R.point u)
  have hi' : Irreducible P' :=
    (MulEquiv.irreducible_iff (f := Polynomial.mapEquiv τ.toRingEquiv)).mpr (R.irreducible u)
  have hn : S.n ≤ P'.natDegree := by
    rw [show P'.natDegree = P.natDegree from hm.monic.natDegree_map _, hm.natDegree_eq]
    split <;> omega
  exact (preserve_from_registration C hC i R.J L R.E (R.leE u) R.leJ hroot
    (hm.monic.map _) hi' hz' _ ((R.size u).trans_le hn) hstep).2.2.2

include hfinite in
/-- A pair of full geometric points whose restrictions are on the finite
list supplies the two-endpoint block comparison data. -/
def protectedPair (f g : D →+* (AlgebraicClosure (ZMod p))) (hf : f.comp A.subtype ∈ T) (hg : g.comp A.subtype ∈ T)
    (hconj : ∀ u (σ : (AlgebraicClosure (ZMod p)) ≃+* (AlgebraicClosure (ZMod p))), u ∈ T → σ.toRingHom.comp u ∈ T)
    (hstep : ∀ n ≥ i, let q := relativeDegree (hC (Nat.le_succ n))
      q.Prime ∧ q ∉ (finrank (C i) R.J).primeFactors) :
    ProtectedPair (k := (FinalConstants p C)) A f g i t := by
  let K := commonField p C S R hC
  let point (v : D →+* (AlgebraicClosure (ZMod p))) (hv : v.comp A.subtype ∈ T) : A →ₐ[ℤ] K :=
    ((v.comp A.subtype).codRestrict K.toSubring (old_mem p C S R hC v hv)).toIntAlgHom
  exact ProtectedPair.of_ordinary_cubic A f g K (point f hf) (point g hg) (fun _ => rfl) (fun _ => rfl)
    (constants_mem p C S R hC hfinite f) (constants_mem p C S R hC hfinite g)
    i S.m S.n S.H S.slots S.a S.generate S.markerBound S.slotBound _ _ _ _ S.e S.w S.x t S.split S.ordinary
    (degree_at_point p C S R hC hfinite f hf hconj hstep)

end HereditaryAtomicity.PrimeCounterexample.MixedPoints
