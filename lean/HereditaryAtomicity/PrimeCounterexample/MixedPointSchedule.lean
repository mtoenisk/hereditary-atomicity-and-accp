import HereditaryAtomicity.PrimeCounterexample.MixedResidueTower

/-!
# Finite Frobenius-stable lists of mixed geometric points

The affine seed has finitely many generators. At round i, mark the seed
points whose generator values lie in the extension of degree i! and take
all their lifts in the finite stage. This list is invariant under all
embeddings of the algebraic closure, and every whole-tower point belongs
to the lists at every sufficiently late stage.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedPoints

open Polynomial IntermediateField Module Filter
open scoped Polynomial
open HereditaryAtomicity.CharTwoCounterexample

variable {D Ω : Type*} [CommRing D] [Field Ω]

/-- An algebra finite over the base has finitely many lifts of each specified
ring-valued point, including all embeddings above the same closed kernel. -/
theorem finite_point_lifts {A B : Type*} [CommRing A] [CommRing B] (j : A →+* B)
    (hj : j.Finite) (u : A →+* Ω) : {v : B →+* Ω | v.comp j = u}.Finite := by
  let := j.toAlgebra
  let := u.toAlgebra
  let : Module.Finite A B := hj
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun v : {v : B →+* Ω // v.comp j = u} =>
    (⟨v.1, fun a => DFunLike.congr_fun v.2 a⟩ : B →ₐ[A] Ω))
  intro v w he
  exact Subtype.ext (congrArg AlgHom.toRingHom he)

variable (p : ℕ) [Fact p.Prime]
local notation "F" => ZMod p
local notation "Ωₚ" => AlgebraicClosure F

/-- Seed coordinates in the finite extension of degree i!, expressed in the
ambient algebraic closure without choosing compatible field isomorphisms. -/
def seedValues (i : ℕ) : Finset Ωₚ := by
  classical
  exact (X ^ ((Nat.card F)^i.factorial) - X : Ωₚ[X]).roots.toFinset

theorem mem_seedValues (i : ℕ) (a : Ωₚ) :
    a ∈ seedValues p i ↔ a ^ ((Nat.card F)^i.factorial) = a := by
  classical
  have hq : 1 < (Nat.card F)^i.factorial := one_lt_pow₀ Finite.one_lt_card i.factorial_ne_zero
  have hn : (X ^ ((Nat.card F)^i.factorial) - X : Ωₚ[X]) ≠ 0 := by
    intro h
    have he := congrArg natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_X] at he
    omega
  rw [seedValues, Multiset.mem_toFinset, mem_roots hn, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]

theorem eventually_mem_seedValues (a : Ωₚ) : ∀ᶠ i in atTop, a ∈ seedValues p i := by
  have hi := Algebra.IsIntegral.isIntegral (R := F) a
  filter_upwards [eventually_ge_atTop (minpoly F a).natDegree] with i h
  exact (mem_seedValues p i a).mpr ((residueDegree_dvd_iff_frobenius_return hi _).mp
    (Nat.dvd_factorial (minpoly.natDegree_pos hi) h))

variable {ρ : Type*} [Fintype ρ] {A : Type*} [CommRing A]

/-- Only finitely many affine seed points take all listed generator values
in a specified finite set. -/
theorem finite_points_with_generator_values (a : ρ → A) (hgen : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (V : Finset Ω) : {u : A →+* Ω | ∀ j, u (a j) ∈ V}.Finite := by
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun u : {u : A →+* Ω // ∀ j, u (a j) ∈ V} =>
    (fun j => (⟨u.1 (a j), u.2 j⟩ : V)))
  intro u v he
  apply Subtype.ext
  apply RingHom.toIntAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨j,rfl⟩
  exact congrArg Subtype.val (congrFun he j)

variable (stages : ℕ → Subring D) (hmono : Monotone stages)

private def seedMap (i : ℕ) := Subring.inclusion (hmono (Nat.zero_le i))

private theorem finite_list (a : ρ → stages 0) (hgen : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (i : ℕ) (hfinite : (seedMap stages hmono i).Finite) :
    {v : stages i →+* Ωₚ | ∀ j, v (seedMap stages hmono i (a j)) ∈ seedValues p i}.Finite := by
  let M := {u : stages 0 →+* Ωₚ | ∀ j, u (a j) ∈ seedValues p i}
  have hM := finite_points_with_generator_values a hgen (seedValues p i)
  have hl := hM.biUnion (fun u _ => finite_point_lifts (seedMap stages hmono i) hfinite u)
  apply hl.subset
  intro v hv
  exact Set.mem_iUnion.mpr ⟨v.comp (seedMap stages hmono i), Set.mem_iUnion.mpr ⟨hv,rfl⟩⟩

/-- All geometric lifts of all seed points with coordinates in the extension
of degree i!. -/
def markedPoints (a : ρ → stages 0) (hgen : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (hfinite : ∀ i, (Subring.inclusion (hmono (Nat.zero_le i))).Finite) (i : ℕ) : Finset (stages i →+* Ωₚ) :=
  (finite_list p stages hmono a hgen i (hfinite i)).toFinset

/-- The explicit finite lists are invariant under the common geometric
field's automorphisms and eventually contain every whole-tower point. -/
theorem markedPoints_spec (a : ρ → stages 0) (hgen : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (hfinite : ∀ i, (Subring.inclusion (hmono (Nat.zero_le i))).Finite) :
    let T := markedPoints p stages hmono a hgen hfinite
    (∀ i u (σ : Ωₚ ≃+* Ωₚ), u ∈ T i → σ.toRingHom.comp u ∈ T i) ∧
      ∀ f : D →+* Ωₚ, ∀ᶠ i in atTop, f.comp (stages i).subtype ∈ T i := by
  classical
  let h := fun i => finite_list p stages hmono a hgen i (hfinite i)
  constructor
  · intro i u σ hu
    apply (h i).mem_toFinset.mpr
    intro j
    have hv := (mem_seedValues p i _).mp ((h i).mem_toFinset.mp hu j)
    exact (mem_seedValues p i _).mpr ((map_pow σ _ _).symm.trans (congrArg σ hv))
  · intro f
    have hlate := (Filter.eventually_all.mpr (fun j => eventually_mem_seedValues p (f (a j : D))))
    filter_upwards [hlate] with i hi
    exact (h i).mem_toFinset.mpr hi

/-- Any embedding of the union of finite constant fields preserves their
underlying union in the common algebraic closure. -/
theorem embedding_mem_final_constants (C : ℕ → IntermediateField F Ωₚ) (hC : Monotone C)
    (hfinite : ∀ i, FiniteDimensional F (C i)) (σ : (⨆ i, C i : IntermediateField F Ωₚ) →+* Ωₚ)
    (a : (⨆ i, C i : IntermediateField F Ωₚ)) : σ a ∈ ⨆ i, C i := by
  have ha := a.property
  rw [← SetLike.mem_coe, coe_iSup_of_directed hC.directed_le, Set.mem_iUnion] at ha
  obtain ⟨i,hi⟩ := ha
  let : FiniteDimensional F (C i) := hfinite i
  let : Finite (C i) := Module.finite_of_finite F
  let f := σ.comp (inclusion (le_iSup C i)).toRingHom
  let φ : C i →ₐ[F] Ωₚ := ⟨f, fun t => DFunLike.congr_fun (Subsingleton.elim
    (f.comp (algebraMap F (C i))) (algebraMap F Ωₚ)) t⟩
  apply (le_iSup C i)
  rw [← φ.fieldRange_of_normal]
  exact ⟨⟨a.val,hi⟩,rfl⟩

end HereditaryAtomicity.PrimeCounterexample.MixedPoints
