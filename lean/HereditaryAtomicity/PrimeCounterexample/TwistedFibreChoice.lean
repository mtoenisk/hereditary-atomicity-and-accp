import HereditaryAtomicity.PrimeCounterexample.TwistedRootCount
import HereditaryAtomicity.PrimeCounterexample.FrobeniusRootOrbits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Choosing fibre polynomials without twisted root coincidences

Hsu’s prescribed-coefficient estimate supplies candidates over each residue
field. Excluding roots successively gives separation both within one closed
point and across distinct closed points.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial




/-- The choice at one closed point in the successive construction of fibre
polynomials. Earlier forbidden roots have already been multiplied by the twists
and collected in the Frobenius-stable set `prior`. The degree sum
`totalDegree` includes the current closed point. Roots belonging to two
distinct embeddings of this same point are compared in the common overfield
`Ω`. The coefficient field has order `p^d`. -/
theorem exists_fibre_separating_embeddings
    {k Ω : Type*} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP k p] [CharP Ω p]
    (hsu : HsuCoefficientEstimate k) {d N M m l h totalDegree : ℕ}
    (hd : 0 < d) (hdegree : d ≤ totalDegree) (hk : Fintype.card k = p ^ d)
    (hnear : M - m ≤ N) (hNM : N ≤ M) (hM : 32 * (m + 1) ≤ M)
    (hh : 0 < h) (hcoeff : 16 * (l + h) ≤ M)
    (top : Fin l → k) (bottom : Fin h → k) (hunit : bottom ⟨0, hh⟩ ≠ 0)
    (prior twists : Finset Ωˣ) (hprior : prior.card ≤ twists.card * M * totalDegree)
    (hstable : ∀ x ∈ prior, x ^ p ∈ prior)
    (htwist : ∀ x ∈ twists, x ^ p ∈ twists) (hinv : ∀ x ∈ twists, x⁻¹ ∈ twists)
    (hgrowth : (4 : ℝ) * (M : ℝ) ^ 2 * twists.card * totalDegree <
      (2 : ℝ) ^ (13 * (M : ℝ) / 32)) :
    ∃ f : k[X], f ∈ prescribedIrreducibles N top bottom ∧
      (∀ φ : k →+* Ω, ∀ y : Ω, (f.map φ).IsRoot y → y ≠ 0) ∧
      (∀ φ : k →+* Ω, ∀ y : Ωˣ, (f.map φ).IsRoot (y : Ω) → y ∉ prior) ∧
      ∀ φ ψ : k →+* Ω, φ ≠ ψ → ∀ y z : Ωˣ,
        (f.map φ).IsRoot (y : Ω) → (f.map ψ).IsRoot (z : Ω) → z / y ∉ twists := by
  classical
  have : NeZero N := ⟨by omega⟩
  let F := FiniteField.Extension k p N
  let : Fintype F := Fintype.ofFinite F
  let : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let ι : F →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra F Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  have hF : Fintype.card F = Fintype.card k ^ N := by
    simpa only [Fintype.card_eq_nat_card] using FiniteField.natCard_extension k p N
  let emb := Units.map (algebraMap F Ω).toMonoidHom
  have hinj : Function.Injective emb := Units.map_injective (algebraMap F Ω).injective
  let restricted := twists.preimage emb hinj.injOn
  have hrestricted : restricted.card ≤ twists.card := by
    rw [Finset.card_preimage]
    exact Finset.card_filter_le ..
  let priorVals := prior.image (Units.val : Ωˣ → Ω)
  have hbudget := twist_exclusion_budget_lt_supply (Fact.out : p.Prime).two_le hd hk
    (E := N * d) rfl hnear hNM hM hcoeff hprior (Nat.mul_le_mul hNM hdegree) hgrowth
  have hle : priorVals.card + N * d * restricted.card * p ^ (N * d / 2) ≤
      prior.card + N * d * twists.card * p ^ (N * d / 2) := by
    gcongr
    exact Finset.card_image_le
  have hFabs : Fintype.card F = p ^ (N * d) := by rw [hF, hk, ← pow_mul, Nat.mul_comm d N]
  obtain ⟨f, hf, havoidsOld, havoidsSelf⟩ := exists_irreducible_avoiding_twisted_roots
    hsu Fact.out hFabs (by omega : 20 ≤ N) hh (by omega) top bottom hunit priorVals
    restricted ((Nat.cast_le.mpr hle).trans_lt hbudget)
  obtain ⟨hmonic, hdeg, hirr, _, hbottom⟩ := mem_prescribedIrreducibles.mp hf
  have hconst : f.coeff 0 ≠ 0 := (hbottom ⟨0, hh⟩).trans_ne hunit
  obtain ⟨t₀, hroot⟩ := exists_root_of_card_pow hirr (hdeg ▸ hF)
  have hne : t₀ ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero'] at hroot
    exact hconst ((algebraMap k F).injective (hroot.trans (map_zero _).symm))
  let t : Fˣ := Units.mk0 t₀ hne
  have horbit (φ : k →+* Ω) (y : Ωˣ) (hy : (f.map φ).IsRoot (y : Ω)) :
      ∃ u < N * d, y = emb t ^ (p ^ u) ∧
        φ = (algebraMap k Ω).comp (iterateFrobenius k p (u % d)) := by
    obtain ⟨u, hu, he, hφ⟩ :=
      exists_frobenius_index_of_mapped_root hk hF hmonic hirr hdeg hroot φ hy
    refine ⟨u, hu, Units.ext ?_, hφ⟩
    rw [Units.val_pow_eq_pow_val]
    exact he
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rintro φ _ hy rfl
    change (f.map φ).eval 0 = 0 at hy
    rw [← coeff_zero_eq_eval_zero, coeff_map] at hy
    exact hconst (φ.injective (hy.trans (map_zero _).symm))
  · intro φ y hy
    obtain ⟨u, _, rfl, _⟩ := horbit φ y hy
    rw [frobenius_pow_mem_twists_iff p prior hstable]
    intro hmem
    apply havoidsOld _ (Finset.mem_image_of_mem _ hmem)
    change aeval (algebraMap F Ω t₀) f = 0
    rw [aeval_algebraMap_apply, hroot, map_zero]
  · intro φ ψ hdiff y z hy hz
    obtain ⟨u, hu, rfl, hφ⟩ := horbit φ y hy
    obtain ⟨v, hv, rfl, hψ⟩ := horbit ψ z hz
    apply frobenius_ratio_notMem_twists p twists htwist hinv (emb t) (d := d)
      (E := N * d) _ hu hv
    · intro h
      exact hdiff (hφ.trans ((congrArg (fun i => (algebraMap k Ω).comp
        (iterateFrobenius k p i)) h).trans hψ.symm))
    · intro a ha haE _ hmem
      apply havoidsSelf t hroot a ha haE
      change t ^ (p ^ a - 1) ∈ twists.preimage emb hinj.injOn
      rw [Finset.mem_preimage, map_pow]
      exact hmem




open scoped Pointwise

/-- Simultaneous fibre choice from a single-label avoidance result. Each earlier
label contributes at most `twists.card * M * degree i` forbidden root values.
The chosen candidates satisfy their individual condition and no quotient of
roots at distinct labels belongs to the twist set. -/
theorem exists_simultaneous_twist_avoiding
    {ι Ω : Type*} [Fintype ι] [CommGroup Ω] [DecidableEq Ω]
    {A : ι → Type*} (candidates : (i : ι) → Finset (A i))
    (roots : (i : ι) → A i → Finset Ω) (good : (i : ι) → A i → Prop)
    (p M : ℕ) (degree : ι → ℕ) (twists : Finset Ω)
    (twists_stable : twists.image (powMonoidHom p : Ω →* Ω) = twists)
    (twists_inv : ∀ ξ ∈ twists, ξ⁻¹ ∈ twists)
    (roots_stable : ∀ i a, a ∈ candidates i →
      (roots i a).image (powMonoidHom p : Ω →* Ω) = roots i a)
    (roots_card : ∀ i a, a ∈ candidates i → (roots i a).card ≤ M * degree i)
    (choose_one : ∀ (i : ι) (prior : Finset Ω),
      prior.image (powMonoidHom p : Ω →* Ω) = prior →
      prior.card ≤ twists.card * M * ∑ j, degree j →
      ∃ a ∈ candidates i, good i a ∧ Disjoint (roots i a) prior) :
    ∃ f : (i : ι) → A i, (∀ i, f i ∈ candidates i ∧ good i (f i)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ roots i (f i), ∀ y ∈ roots j (f j), x / y ∉ twists := by
  classical
  have partial_selection (s : Finset ι) :
      ∃ f : (i : ι) → A i, (∀ i ∈ s, f i ∈ candidates i ∧ good i (f i)) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
          ∀ x ∈ roots i (f i), ∀ y ∈ roots j (f j), x / y ∉ twists := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun i => (choose_one i ∅ (by simp) (by simp)).choose, ?_, ?_⟩ <;> simp
    | @insert i s his ih =>
      obtain ⟨f, valid, separated⟩ := ih
      let prior := s.biUnion fun j => twists * roots j (f j)
      have stable : prior.image (powMonoidHom p : Ω →* Ω) = prior := by
        unfold prior
        rw [Finset.biUnion_image]
        apply Finset.biUnion_congr rfl
        intro j hj
        rw [Finset.image_mul, twists_stable, roots_stable j _ (valid j hj).1]
      have size : prior.card ≤ twists.card * M * ∑ j, degree j := by
        calc
          prior.card ≤ ∑ j ∈ s, (twists * roots j (f j)).card := Finset.card_biUnion_le
          _ ≤ ∑ j ∈ s, twists.card * M * degree j := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [mul_assoc]
              exact Finset.card_mul_le.trans
                (Nat.mul_le_mul_left _ (roots_card j _ (valid j hj).1))
          _ = (twists.card * M) * ∑ j ∈ s, degree j := (Finset.mul_sum _ _ _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ s))
      obtain ⟨a, ha, hgood, hdisj⟩ := choose_one i prior stable size
      have avoid (j : ι) (hj : j ∈ s) (x : Ω) (hx : x ∈ roots i a)
          (y : Ω) (hy : y ∈ roots j (f j)) : x / y ∉ twists := by
        intro hxy
        apply Finset.disjoint_left.mp hdisj hx
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_mul.mpr ⟨x / y, hxy, y, hy, div_mul_cancel _ _⟩⟩
      refine ⟨Function.update f i a, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa using And.intro ha hgood
        · have hji : j ≠ i := fun h => his (h ▸ hjs)
          simpa [Function.update_of_ne hji] using valid j hjs
      · intro j hj k hk hjk
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · have hks := Finset.mem_of_mem_insert_of_ne hk hjk.symm
          simpa [Function.update_of_ne hjk.symm] using avoid k hks
        · have hji : j ≠ i := fun h => his (h ▸ hjs)
          rcases Finset.mem_insert.mp hk with rfl | hks
          · simp only [Function.update_self, Function.update_of_ne hji]
            intro x hx y hy hxy
            apply avoid j hjs y hy x hx
            simpa only [inv_div] using twists_inv _ hxy
          · have hki : k ≠ i := fun h => his (h ▸ hks)
            simpa [Function.update_of_ne hji, Function.update_of_ne hki] using
              separated j hjs k hks hjk
  obtain ⟨f, valid, hpairs⟩ := partial_selection Finset.univ
  exact ⟨f, fun i => valid i (Finset.mem_univ i),
    fun i j => hpairs i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

/-- Simultaneous choice in Hsu coefficient classes over all protected residue
fields for a fixed prime and ordinary degree. All roots over each embedding
are nonzero. Distinct embeddings of a single residue field and roots at
distinct labels both give ratios outside the prescribed twist set. -/
theorem exists_family_separating_embeddings
    {ι Ω : Type*} [Fintype ι] [Field Ω] [IsAlgClosed Ω]
    (k : ι → Type*) [∀ i, Field (k i)] [∀ i, Fintype (k i)] [∀ i, Algebra (k i) Ω]
    {p : ℕ} [Fact p.Prime] [∀ i, CharP (k i) p] [CharP Ω p]
    (hsu : ∀ i, HsuCoefficientEstimate (k i)) {M m : ℕ}
    (d N l h : ι → ℕ)
    (hd : ∀ i, 0 < d i) (hk : ∀ i, Fintype.card (k i) = p ^ d i)
    (hnear : ∀ i, M - m ≤ N i) (hNM : ∀ i, N i ≤ M) (hM : 32 * (m + 1) ≤ M)
    (hh : ∀ i, 0 < h i) (hcoeff : ∀ i, 16 * (l i + h i) ≤ M)
    (top : ∀ i, Fin (l i) → k i) (bottom : ∀ i, Fin (h i) → k i)
    (hunit : ∀ i, bottom i ⟨0, hh i⟩ ≠ 0)
    (twists : Finset Ωˣ) (htwist : ∀ x ∈ twists, x ^ p ∈ twists)
    (hinv : ∀ x ∈ twists, x⁻¹ ∈ twists)
    (hgrowth : (4 : ℝ) * (M : ℝ) ^ 2 * twists.card * (↑(∑ i, d i) : ℝ) <
      (2 : ℝ) ^ (13 * (M : ℝ) / 32)) :
    ∃ f : (i : ι) → (k i)[X],
      (∀ i, f i ∈ prescribedIrreducibles (N i) (top i) (bottom i)) ∧
      (∀ i (φ : k i →+* Ω) (y : Ω), ((f i).map φ).IsRoot y → y ≠ 0) ∧
      (∀ i (φ ψ : k i →+* Ω), φ ≠ ψ → ∀ y z : Ωˣ,
        ((f i).map φ).IsRoot (y : Ω) → ((f i).map ψ).IsRoot (z : Ω) → z / y ∉ twists) ∧
      ∀ i j, i ≠ j → ∀ (φ : k i →+* Ω) (ψ : k j →+* Ω) (y z : Ωˣ),
        ((f i).map φ).IsRoot (y : Ω) → ((f j).map ψ).IsRoot (z : Ω) → z / y ∉ twists := by
  classical
  let candidates (i : ι) := prescribedIrreducibles (N i) (top i) (bottom i)
  let roots (i : ι) (f : (k i)[X]) := allTwistedUnitRoots (Ω := Ω) p (d i) f
  let good (i : ι) (f : (k i)[X]) :=
    (∀ (φ : k i →+* Ω) (y : Ω), (f.map φ).IsRoot y → y ≠ 0) ∧
    ∀ φ ψ : k i →+* Ω, φ ≠ ψ → ∀ y z : Ωˣ,
      (f.map φ).IsRoot (y : Ω) → (f.map ψ).IsRoot (z : Ω) → z / y ∉ twists
  have twistImage : twists.image (powMonoidHom p : Ωˣ →* Ωˣ) = twists := by
    have hi : Function.Injective (powMonoidHom p : Ωˣ →* Ωˣ) := by
      intro u v hEq
      apply Units.ext
      apply frobenius_inj Ω p
      exact congrArg Units.val hEq
    exact Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr htwist)
      (Finset.card_image_of_injective twists hi).ge
  have rootImage (i : ι) (f : (k i)[X]) (hf : f ∈ candidates i) :
      (roots i f).image (powMonoidHom p : Ωˣ →* Ωˣ) = roots i f :=
    image_pow_allTwistedUnitRoots (Ω := Ω) p (d i) (hk i) (mem_prescribedIrreducibles.mp hf).1.ne_zero
  have rootCard (i : ι) (f : (k i)[X]) (hf : f ∈ candidates i) :
      (roots i f).card ≤ M * d i := by
    have hn := (mem_prescribedIrreducibles.mp hf).2.1
    exact (card_allTwistedUnitRoots_le (Ω := Ω) p (d i) f).trans
      (Nat.mul_le_mul_right (d i) (hn.le.trans (hNM i)))
  have chooser (i : ι) (prior : Finset Ωˣ)
      (hprior : prior.image (powMonoidHom p : Ωˣ →* Ωˣ) = prior)
      (hsize : prior.card ≤ twists.card * M * ∑ j, d j) :
      ∃ f ∈ candidates i, good i f ∧ Disjoint (roots i f) prior := by
    have hi : d i ≤ ∑ j, d j :=
      Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hclosed (y : Ωˣ) (hy : y ∈ prior) : y ^ p ∈ prior := by
      rw [← hprior]
      exact Finset.mem_image_of_mem _ hy
    obtain ⟨f, hf, hnonzero, hold, hself⟩ :=
      exists_fibre_separating_embeddings (hsu i) (hd i) hi (hk i) (hnear i) (hNM i) hM
        (hh i) (hcoeff i) (top i) (bottom i) (hunit i) prior twists hsize hclosed htwist hinv hgrowth
    refine ⟨f, hf, ⟨hnonzero, hself⟩, Finset.disjoint_left.mpr ?_⟩
    intro y hy
    obtain ⟨φ, hφ⟩ := (mem_allTwistedUnitRoots_iff_exists_embedding p (d i) (hk i)
      (mem_prescribedIrreducibles.mp hf).1.ne_zero y).mp hy
    exact hold φ y hφ
  obtain ⟨f, valid, separated⟩ :=
    exists_simultaneous_twist_avoiding candidates roots good p M d twists twistImage hinv
      rootImage rootCard chooser
  refine ⟨f, fun i => (valid i).1, fun i => (valid i).2.1, fun i => (valid i).2.2, ?_⟩
  intro i j hij φ ψ y z hy hz
  apply separated j i hij.symm z _ y _
  · exact (mem_allTwistedUnitRoots_iff_exists_embedding p (d j) (hk j)
      (mem_prescribedIrreducibles.mp (valid j).1).1.ne_zero z).mpr ⟨ψ, hz⟩
  · exact (mem_allTwistedUnitRoots_iff_exists_embedding p (d i) (hk i)
      (mem_prescribedIrreducibles.mp (valid i).1).1.ne_zero y).mpr ⟨φ, hy⟩

end HereditaryAtomicity.PrimeCounterexample
