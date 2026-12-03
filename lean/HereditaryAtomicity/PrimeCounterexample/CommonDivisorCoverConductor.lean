import HereditaryAtomicity.PrimeCounterexample.NonnormalPureTower
import HereditaryAtomicity.PrimeCounterexample.BalancedWildBasis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! # A uniform conductor for the complete local factors of the common-divisor cover -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open HereditaryAtomicity.CharP IsUltrametricDist
open scoped IntermediateField

/-- The translated parameter remains outside the Frobenius image. -/
theorem translated_nonpower {F : Type*} [Field F] {p : ℕ} [ExpChar F p]
    {g : F} (hg : g ∉ pthPowers F p) {s : ℕ} (hs : 0 < s) :
    1 + g ^ (p ^ s) - g ∉ pthPowers F p := by
  intro h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hpow : g ^ (p ^ (t+1)) ∈ pthPowers F p := by
    rw [pow_succ, pow_mul]
    exact pow_mem_pthPowers F p _
  have hh := (pthPowers F p).sub_mem ((pthPowers F p).add_mem (pthPowers F p).one_mem hpow) h
  exact hg (by simpa using hh)

/-- A separating local parameter transfers the nonpower of the translated
function on the curve to its actual Laurent completion. -/
theorem translated_nonpower_laurent {k K l : Type*} [Field k] [PerfectField k] [Field K]
    [Field l] (p : ℕ) [Fact p.Prime] [ExpChar k p] [ExpChar K p] [CharP l p]
    [Algebra k K] [Algebra.EssFiniteType k K] (ι : K →+* LaurentSeries l)
    (hdim : Algebra.trdeg k K = 1) (t : K) (ht : (ι t).coeff 1 ≠ 0)
    {g : K} (hg : g ∉ pthPowers K p) {s : ℕ} (hs : 0 < s) :
    ∀ z : LaurentSeries l, z ^ p ≠ ι (1 + g ^ (p ^ s) - g) := by
  intro z hz
  exact translated_nonpower hg hs ((BalancedCover.curve_mem_laurent_pthPowers_iff
    p ι hdim t ht _).mp ⟨z, hz⟩)

section Complete

variable {F Ω : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    [NormedField Ω] [NormedAlgebra F Ω] [IsUltrametricDist Ω]

/-- The linear combination of the first `Q` powers in the common normed field. -/
noncomputable abbrev powerEvaluation (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (Q : ℕ) (x : E) : (Fin Q → F) →ₗ[F] E :=
  Fintype.linearCombination F (fun i : Fin Q => x ^ (i : ℕ))

omit [IsUltrametricDist Ω] in
/-- Completeness of the base field produces one lower bound for all polynomials
of degree below the pure degree, without compactness of the residue field. -/
theorem exists_root_coefficient_bound {p : ℕ} [ExpChar F p] (hp : p.Prime)
    (d : ℕ) {H : F} (hH : H ∉ pthPowers F p) {ρ : Ω}
    (hρ : ρ ^ (p ^ d) = algebraMap F Ω H) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Fin (p ^ d) → F,
      ‖c‖ ≤ C * ‖powerEvaluation F _ ρ c‖ := by
  have hi : IsIntegral F ρ := IsIntegral.of_pow (pow_pos hp.pos d) (by
    rw [hρ]; exact isIntegral_algebraMap)
  have hd : (minpoly F ρ).natDegree = p ^ d :=
    (IntermediateField.adjoin.finrank hi).symm.trans (finrank_adjoin_coordinate_root hp hH d hρ)
  have hlin := linearIndependent_pow (K := F) ρ
  rw [hd] at hlin
  have hinj := linearIndependent_iff_injective_fintypeLinearCombination.mp hlin
  obtain ⟨C, hC, hanti⟩ := (powerEvaluation F (p ^ d) ρ).injective_iff_antilipschitz.mp hinj
  exact ⟨C, by exact_mod_cast hC, ZeroHomClass.bound_of_antilipschitz _ hanti⟩

private theorem norm_sub_powers_le {u ρ : Ω} (hu : ‖u‖ ≤ 1) (hρ : ‖ρ‖ ≤ 1) (n : ℕ) :
    ‖u^n - ρ^n‖ ≤ ‖u-ρ‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u^(n+1) - ρ^(n+1) = (u^n-ρ^n)*u + ρ^n*(u-ρ) by ring]
    apply (norm_add_le_max _ _).trans
    apply max_le
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hρ)

omit [CompleteSpace F] in
private theorem norm_evaluation_sub_le {Q : ℕ} {u ρ : Ω} (hu : ‖u‖ ≤ 1) (hρ : ‖ρ‖ ≤ 1)
    (c : Fin Q → F) :
    ‖powerEvaluation F Q u c - powerEvaluation F Q ρ c‖ ≤ ‖c‖ * ‖u-ρ‖ := by
  simp only [powerEvaluation, Fintype.linearCombination_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i _
  rw [norm_smul]
  exact mul_le_mul (norm_le_pi_norm c i) (norm_sub_powers_le hu hρ i) (norm_nonneg _) (norm_nonneg _)

omit [CompleteSpace F] in
private theorem norm_evaluation_eq {Q : ℕ} {u ρ : Ω} (hu : ‖u‖ ≤ 1) (hρ : ‖ρ‖ ≤ 1)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ c : Fin Q → F, ‖c‖ ≤ C * ‖powerEvaluation F Q ρ c‖)
    (hclose : ‖u-ρ‖ < 1/C) (c : Fin Q → F) :
    ‖powerEvaluation F Q u c‖ = ‖powerEvaluation F Q ρ c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  have hlt : ‖powerEvaluation F Q u c - powerEvaluation F Q ρ c‖ < ‖powerEvaluation F Q ρ c‖ :=
    (norm_evaluation_sub_le hu hρ c).trans_lt <|
      (mul_lt_mul_of_pos_left hclose (norm_pos_iff.mpr hc)).trans_le (by
        rw [← mul_div_assoc, mul_one, div_le_iff₀ hC, mul_comm]
        exact hbound c)
  have heq := norm_eq_of_add_norm_lt_max (x := powerEvaluation F Q u c)
    (y := -powerEvaluation F Q ρ c) (by
      simpa only [← sub_eq_add_neg, norm_neg] using hlt.trans_le (le_max_right _ _))
  simpa only [norm_neg] using heq

omit [CompleteSpace F] [IsUltrametricDist Ω] in
/-- On the unit-`Y` branch the two defining cover equations give the exact
distance to the fixed pure root, at every depth. -/
theorem norm_cover_root_difference {p : ℕ} [Fact p.Prime] [CharP Ω p] (d m N : ℕ)
    {H T : F} {ρ X Y : Ω} (hρ : ρ ^ (p ^ d) = algebraMap F Ω H)
    (hxy : X*Y = algebraMap F Ω T)
    (hs : X^m + Y^(p^d*N) = algebraMap F Ω H) (hy : ‖Y‖ = 1) :
    ‖Y^N-ρ‖ ^ (p^d) = ‖T‖ ^ m := by
  have hv : ‖X‖ = ‖T‖ := by simpa [norm_mul, hy] using congrArg norm hxy
  have he : (Y^N-ρ)^(p^d) = -(X^m) := by
    rw [sub_pow_char_pow, ← pow_mul, Nat.mul_comm N, hρ]
    linear_combination hs
  rw [← norm_pow, he, norm_neg, norm_pow, hv]

/-- The order generated over the valuation ring by a single branch coordinate,
viewed in the common extension field. -/
def valuationOrder {F Ω : Type*} [NormedField F] [Field Ω] [Algebra F Ω] (u : Ω) : Subring Ω :=
  Subring.closure (insert u (algebraMap F Ω '' {x : F | ‖x‖ ≤ 1}))

omit [CompleteSpace F] [IsUltrametricDist Ω] in
/-- Independent powers in the ambient normed field remain independent in a
subfield containing their generator. -/
theorem linearIndependent_powers_in_subfield {Q : ℕ} {u : Ω} (L : IntermediateField F Ω)
    (hu : u ∈ L) (hi : LinearIndependent F (fun i : Fin Q => u^(i:ℕ))) :
    LinearIndependent F (fun i : Fin Q => (⟨u,hu⟩ : L)^(i:ℕ)) := by
  apply linearIndependent_iff'.mpr
  intro s c hc
  apply linearIndependent_iff'.mp hi s c
  have h := congrArg L.val hc
  simpa only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, map_zero,
    IntermediateField.val_mk] using h

omit [CompleteSpace F] [IsUltrametricDist Ω] in
/-- A full-dimensional power family in a local factor spans its fraction
field. A common bound on its coordinates clears its valuation ring into
the order generated by that same coordinate. -/
private theorem clears_branch_order {Q : ℕ} (hQ : 0 < Q) (u : Ω) {π : F} {b : ℕ}
    (hli : LinearIndependent F (fun i : Fin Q => u ^ (i : ℕ)))
    (hbound : ∀ c : Fin Q → F, ‖powerEvaluation F Q u c‖ ≤ 1 → ∀ i, ‖π^b * c i‖ ≤ 1)
    (L : IntermediateField F Ω) (hu : u ∈ L) (hd : Module.finrank F L = Q) :
    F⟮u⟯ = L ∧ ∀ z : L, ‖(z : Ω)‖ ≤ 1 →
      algebraMap F Ω (π ^ b) * z ∈ valuationOrder (F := F) u := by
  let U : L := ⟨u,hu⟩
  let : FiniteDimensional F L := Module.finite_of_finrank_pos (hd ▸ hQ)
  have hi : LinearIndependent F (fun i : Fin Q => U^(i : ℕ)) :=
    linearIndependent_powers_in_subfield L hu hli
  have hsurj : Function.Surjective (powerEvaluation F Q U) := by
    rw [← LinearMap.range_eq_top, powerEvaluation, Fintype.range_linearCombination]
    exact hi.span_eq_top_of_card_eq_finrank' (by simpa using hd.symm)
  have represent (z : L) : ∃ c : Fin Q → F, powerEvaluation F Q u c = (z : Ω) := by
    obtain ⟨c,hc⟩ := hsurj z
    refine ⟨c, ?_⟩
    simpa only [powerEvaluation, Fintype.linearCombination_apply, map_sum, Algebra.smul_def, map_mul,
      AlgHom.commutes, map_pow, U, IntermediateField.val_mk, IntermediateField.coe_val] using congrArg L.val hc
  constructor
  · apply le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hu)
    intro z hz
    obtain ⟨c,hc⟩ := represent ⟨z,hz⟩
    change powerEvaluation F Q u c = z at hc
    rw [← hc, powerEvaluation, Fintype.linearCombination_apply]
    apply F⟮u⟯.sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact F⟮u⟯.mul_mem (F⟮u⟯.algebraMap_mem _) (pow_mem (IntermediateField.mem_adjoin_simple_self F u) _)
  · intro z hz
    obtain ⟨c,hc⟩ := represent z
    have hc' := hbound c (hc ▸ hz)
    rw [← hc, powerEvaluation, Fintype.linearCombination_apply, Finset.mul_sum]
    apply Subring.sum_mem
    intro i _
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
    apply Subring.mul_mem
    · exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨_, hc' i, rfl⟩)
    · exact Subring.pow_mem _ (Subring.subset_closure (Set.mem_insert _ _)) _

/-- The conductor power and the threshold depend only on the fixed base
parameters. For all later covers the norms agree on every polynomial below
degree `p ^ d`, the powers of `Y ^ N` are independent, and the same
uniformizer power clears the entire valuation ring of each rank-`p ^ d` factor. -/
theorem exists_uniform_complete_conductor {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    [CharP Ω p] (d : ℕ) {T H π : F} (hT : ‖T‖ < 1) (hπ : ‖π‖ < 1)
    (hH : H ∉ pthPowers F p) (hHunit : ‖H‖ ≤ 1) {ρ : Ω}
    (hρ : ρ ^ (p ^ d) = algebraMap F Ω H) :
    ∃ b M : ℕ, ∀ m ≥ M, ∀ (N : ℕ) (X Y : Ω),
      X*Y = algebraMap F Ω T → X^m + Y^(p^d*N) = algebraMap F Ω H → ‖Y‖ = 1 →
      let u := Y^N
      (∀ c : Fin (p ^ d) → F, ‖powerEvaluation F _ u c‖ = ‖powerEvaluation F _ ρ c‖) ∧
      LinearIndependent F (fun i : Fin (p ^ d) => u ^ (i : ℕ)) ∧
      ∀ (L : IntermediateField F Ω), u ∈ L → Module.finrank F L = p ^ d →
        F⟮u⟯ = L ∧ ∀ z : L, ‖(z : Ω)‖ ≤ 1 →
          algebraMap F Ω (π ^ b) * z ∈ valuationOrder (F := F) u := by
  have hQ : 0 < p ^ d := pow_pos hp.out.pos _
  obtain ⟨C, hC, hbound⟩ := exists_root_coefficient_bound hp.out d hH hρ
  have hC' : 0 < 1/C := by positivity
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one hC' hπ
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (pow_pos hC' (p ^ d)) hT
  refine ⟨b,M,?_⟩
  intro m hm N X Y hxy hs hy
  dsimp only
  have hu : ‖Y^N‖ ≤ 1 := by simp [norm_pow, hy]
  have hρ' : ‖ρ‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hQ.ne' zero_le_one
    simpa only [← norm_pow, hρ, norm_algebraMap', one_pow] using hHunit
  have hclose : ‖Y^N - ρ‖ < 1/C := by
    apply lt_of_pow_lt_pow_left₀ (p^d) hC'.le
    rw [norm_cover_root_difference d m N hρ hxy hs hy]
    exact (pow_le_pow_of_le_one (norm_nonneg _) hT.le hm).trans_lt hM
  have heq := norm_evaluation_eq hu hρ' hC hbound hclose
  have hnew (c : Fin (p^d) → F) : ‖c‖ ≤ C * ‖powerEvaluation F _ (Y^N) c‖ :=
    (heq c).symm ▸ hbound c
  have hli : LinearIndependent F (fun i : Fin (p^d) => (Y^N)^(i : ℕ)) := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro c hc
    have h := hnew c
    change powerEvaluation F _ (Y^N) c = 0 at hc
    rw [hc, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  refine ⟨heq,hli,clears_branch_order hQ _ hli ?_⟩
  intro c hc i
  rw [norm_mul, norm_pow]
  have hci : ‖c i‖ ≤ C := (norm_le_pi_norm c i).trans ((hnew c).trans
    (mul_le_of_le_one_right hC.le hc))
  exact (mul_le_mul hb.le hci (norm_nonneg _) hC'.le).trans (by rw [one_div_mul_cancel hC.ne'])

end Complete

/-- Completion detects membership in a lattice over a Noetherian local ring.
This applies directly to a finite normalization module and its raw suborder. -/
theorem mem_lattice_iff_mem_completed {A M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (N : Submodule A M) (x : M) :
    x ∈ N ↔ AdicCompletion.of (IsLocalRing.maximalIdeal A) M x ∈
      LinearMap.range (AdicCompletion.map (IsLocalRing.maximalIdeal A) N.subtype) := by
  let I := IsLocalRing.maximalIdeal A
  constructor
  · intro h
    exact ⟨AdicCompletion.of I N ⟨x,h⟩, AdicCompletion.map_of ..⟩
  · rintro ⟨y,hy⟩
    apply (Submodule.Quotient.mk_eq_zero N).mp
    apply AdicCompletion.of_injective I (M ⧸ N)
    change AdicCompletion.of I (M ⧸ N) (N.mkQ x) = _
    rw [← AdicCompletion.map_of, ← hy, AdicCompletion.map_comp_apply]
    have hz : N.mkQ.comp N.subtype = 0 := by ext t; simp
    rw [hz]
    simp

/-- A single power clears an entire family of lattices if the exceptional
base points are fixed and each has a conductor exponent independent of the
future cover. Both the module and its two lattices may vary with the cover. -/
theorem exists_global_uniform_conductor {A : Type*} [CommRing A]
    {M : ℕ → Type*} [∀ m, AddCommGroup (M m)] [∀ m, Module A (M m)]
    (R N : ∀ m, Submodule A (M m)) (z : A) (bad : Finset (Ideal A))
    (hout : ∀ P : Ideal A, P.IsMaximal → P ∉ bad →
      ∀ m x, x ∈ N m → ∃ s ∉ P, s • x ∈ R m)
    (hin : ∀ P ∈ bad, ∃ b M₀ : ℕ, ∀ m ≥ M₀, ∀ x ∈ N m,
      ∃ s ∉ P, s • (z^b • x) ∈ R m) :
    ∃ b M₀ : ℕ, ∀ m ≥ M₀, ∀ x ∈ N m, z^b • x ∈ R m := by
  classical
  choose b threshold h using (fun P : {P // P ∈ bad} => hin P.1 P.2)
  let B := Finset.univ.sup b
  let M₀ := Finset.univ.sup threshold
  refine ⟨B,M₀,?_⟩
  intro m hm x hx
  let I := (R m).colon {z ^ B • x}
  suffices hI : I = ⊤ by
    have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  by_contra hn
  obtain ⟨P,hP,hIP⟩ := I.exists_le_maximal hn
  by_cases hbad : P ∈ bad
  · let j : {P // P ∈ bad} := ⟨P,hbad⟩
    have hb : b j ≤ B := Finset.le_sup (Finset.mem_univ j)
    have ht : threshold j ≤ M₀ := Finset.le_sup (Finset.mem_univ j)
    obtain ⟨s,hs,hs'⟩ := h j m (ht.trans hm) x hx
    apply hs (hIP (Submodule.mem_colon_singleton.mpr ?_))
    rw [← pow_sub_mul_pow z hb, mul_smul, smul_comm s]
    exact (R m).smul_mem _ hs'
  · obtain ⟨s,hs,hs'⟩ := hout P hP hbad m x hx
    apply hs (hIP (Submodule.mem_colon_singleton.mpr ?_))
    rw [smul_comm]
    exact (R m).smul_mem _ hs'

/-- Membership in the completed localized raw order gives an actual global
denominator outside the base prime. The localization map may have a kernel. -/
theorem exists_denominator_of_completed_localized_mem {A M V B : Type*}
    [CommRing A] [AddCommGroup M] [Module A M] [CommRing V] [Algebra A V]
    [IsLocalRing V] [IsNoetherianRing V] [AddCommGroup B] [Module A B]
    [Module V B] [IsScalarTower A V B] [Module.Finite V B]
    (S : Submonoid A) [IsLocalization S V] (φ : M →ₗ[A] B) [IsLocalizedModule S φ]
    (R : Submodule A M) (x : M)
    (h : AdicCompletion.of (IsLocalRing.maximalIdeal V) B (φ x) ∈
      LinearMap.range (AdicCompletion.map (IsLocalRing.maximalIdeal V) (R.localized' V S φ).subtype)) :
    ∃ s : S, (s : A) • x ∈ R := by
  have hx := (mem_lattice_iff_mem_completed (R.localized' V S φ) (φ x)).mpr h
  obtain ⟨y,hy,t,ht⟩ := (Submodule.mem_localized' V S φ R _).mp hx
  rw [← IsLocalizedModule.mk'_one S φ x] at ht
  obtain ⟨s,hs⟩ := (IsLocalizedModule.mk'_eq_mk'_iff ..).mp ht
  refine ⟨s*t,?_⟩
  change ((s:A)*(t:A)) • x ∈ R
  rw [mul_smul]
  have hxy : (s:A) • (t:A) • x = (s:A) • y := by simpa [Submonoid.smul_def] using hs
  rw [hxy]
  exact R.smul_mem _ hy

/-- Applied to the actual integral closure and raw algebra maps, the uniform
conductor gives exactly the denominator used to expand every integral element
in the signed basis. -/
theorem exists_uniform_raw_range_conductor {A : Type*} [CommRing A]
    {B E : ℕ → Type*} [∀ m, CommRing (B m)] [∀ m, CommRing (E m)]
    [∀ m, Algebra A (B m)] [∀ m, Algebra A (E m)]
    (f : ∀ m, B m →ₐ[A] E m) (z : A) (bad : Finset (Ideal A))
    (hout : ∀ P : Ideal A, P.IsMaximal → P ∉ bad → ∀ m (x : E m), IsIntegral A x →
      ∃ s ∉ P, algebraMap A (E m) s * x ∈ Set.range (f m))
    (hin : ∀ P ∈ bad, ∃ b M : ℕ, ∀ m ≥ M, ∀ x : E m, IsIntegral A x →
      ∃ s ∉ P, algebraMap A (E m) s * (algebraMap A (E m) (z^b) * x) ∈ Set.range (f m)) :
    ∃ b M : ℕ, ∀ m ≥ M, ∀ x : E m, IsIntegral A x →
      algebraMap A (E m) (z^b) * x ∈ Set.range (f m) := by
  simpa only [Algebra.smul_def, Subalgebra.mem_toSubmodule, mem_integralClosure_iff,
    AlgHom.mem_range, Set.mem_range] using exists_global_uniform_conductor
    (fun m => (f m).range.toSubmodule) (fun m => (integralClosure A (E m)).toSubmodule) z bad
    (by simpa only [Algebra.smul_def, Subalgebra.mem_toSubmodule, mem_integralClosure_iff,
      AlgHom.mem_range, Set.mem_range] using hout)
    (by simpa only [Algebra.smul_def, Subalgebra.mem_toSubmodule, mem_integralClosure_iff,
      AlgHom.mem_range, Set.mem_range] using hin)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
