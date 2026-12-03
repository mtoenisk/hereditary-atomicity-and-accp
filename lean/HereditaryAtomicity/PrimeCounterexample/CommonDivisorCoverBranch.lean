import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverConductor
import HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-! # Degrees and separation of the geometric complete branches -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IsLocalRing
open scoped IntermediateField

universe u

section Branch

variable {V F Ω : Type*} [CommRing V] [IsDomain V] [IsIntegrallyClosed V] [IsLocalRing V]
    [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [Algebra V F] [IsFractionRing V F] [NormedField Ω] [NormedAlgebra F Ω]
    [Algebra V Ω] [IsScalarTower V F Ω] [Algebra.IsAlgebraic F Ω]

/-- All conjugates of an integral element at a geometric complete place have
the same residue. This follows from the spectral norm of its difference from
a lift of that residue. -/
theorem residue_minpoly_of_close (hred : ∀ t : V, residue V t = 0 ↔ ‖algebraMap V F t‖ < 1)
    (β : V) {Y : Ω} (hY : IsIntegral V Y) (hclose : ‖Y - algebraMap V Ω β‖ < 1) :
    (minpoly V Y).map (residue V) =
      (X - C (residue V β)) ^ (minpoly F Y).natDegree := by
  let δ := Y - algebraMap V Ω β
  have hδ : IsIntegral V δ := hY.sub isIntegral_algebraMap
  let P := minpoly V δ
  have hP : P.Monic := minpoly.monic hδ
  have hmap : P.map (algebraMap V F) = minpoly F δ :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' F hδ).symm
  have hdeg : (minpoly F δ).natDegree = P.natDegree := by rw [← hmap, hP.natDegree_map]
  have hsv : spectralValue (minpoly F δ) < 1 := by
    rw [NormedAlgebra.norm_eq_spectralNorm F] at hclose
    exact hclose
  have hzero : P.map (residue V) = X ^ P.natDegree := by
    ext i
    rw [coeff_map, coeff_X_pow]
    rcases lt_trichotomy i P.natDegree with hi | rfl | hi
    · rw [ite_eq_right hi.ne]
      apply (hred _).mpr
      have hcoeff : ‖(minpoly F δ).coeff i‖ < 1 := by
        have hval := (le_ciSup (spectralValueTerms_bddAbove (minpoly F δ)) i).trans_lt hsv
        rw [spectralValueTerms_of_lt_natDegree _ (hdeg ▸ hi)] at hval
        by_contra! hn
        exact hval.not_ge (Real.one_le_rpow hn (one_div_nonneg.mpr
          (sub_nonneg.mpr (by exact_mod_cast hi.le.trans_eq hdeg.symm))))
      simpa only [← hmap, coeff_map] using hcoeff
    · simp [hP.coeff_natDegree]
    · simp [coeff_eq_zero_of_natDegree_lt hi, hi.ne']
  have htrans : minpoly V Y = P.comp (X - C β) := by
    apply Polynomial.map_injective (algebraMap V F) (IsFractionRing.injective V F)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hY, Polynomial.map_comp, hmap]
    rw [show Y = δ + algebraMap F Ω (algebraMap V F β) by
      simp [δ, ← IsScalarTower.algebraMap_apply V F Ω], minpoly.add_algebraMap]
    simp
  have hydeg : (minpoly F Y).natDegree = P.natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hY, (minpoly.monic hY).natDegree_map,
      htrans, natDegree_comp, natDegree_X_sub_C, mul_one]
  rw [htrans, Polynomial.map_comp, hzero, hydeg]
  simp

/-- The degree of a complete factor is bounded by the multiplicity of the
specified geometric residue in any monic equation for its coordinate. -/
theorem finrank_branch_le_rootMultiplicity
    (hred : ∀ t : V, residue V t = 0 ↔ ‖algebraMap V F t‖ < 1)
    (β : V) {Y : Ω} (hclose : ‖Y - algebraMap V Ω β‖ < 1)
    {f : V[X]} (hf : f.Monic) (hroot : aeval Y f = 0) :
    Module.finrank F F⟮Y⟯ ≤ (f.map (residue V)).rootMultiplicity (residue V β) := by
  have hY : IsIntegral V Y := ⟨f,hf,hroot⟩
  let : Module.IsTorsionFree V Ω := Module.IsTorsionFree.trans_faithfulSMul V F Ω
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral Y),
    le_rootMultiplicity_iff (hf.map _).ne_zero]
  rw [← residue_minpoly_of_close hred β hY hclose]
  exact (Polynomial.mapRingHom (residue V)).map_dvd (minpoly.isIntegrallyClosed_dvd hY hroot)

/-- Two full-degree factors with the same residue coincide. Otherwise the
product of their distinct minimal polynomials would contribute twice that
degree to the multiplicity of the same residue in the special fibre. -/
theorem minpoly_eq_of_same_full_branch
    (hred : ∀ t : V, residue V t = 0 ↔ ‖algebraMap V F t‖ < 1)
    {f : V[X]} (hf : f.Monic) (β : V) {y₁ y₂ : Ω}
    (h₁ : ‖y₁ - algebraMap V Ω β‖ < 1) (h₂ : ‖y₂ - algebraMap V Ω β‖ < 1)
    (hr₁ : aeval y₁ f = 0) (hr₂ : aeval y₂ f = 0) {q : ℕ} (hq : 0 < q)
    (hd₁ : q ≤ (minpoly F y₁).natDegree) (hd₂ : q ≤ (minpoly F y₂).natDegree)
    (hm : (f.map (residue V)).rootMultiplicity (residue V β) ≤ q) :
    minpoly F y₁ = minpoly F y₂ := by
  by_contra hne
  have hi₁ : IsIntegral V y₁ := ⟨f,hf,hr₁⟩
  have hi₂ : IsIntegral V y₂ := ⟨f,hf,hr₂⟩
  have hi₁' : IsIntegral F y₁ := Algebra.IsIntegral.isIntegral _
  have hi₂' : IsIntegral F y₂ := Algebra.IsIntegral.isIntegral _
  have hc := ((minpoly.irreducible hi₁').isCoprime_or_dvd (minpoly F y₂)).resolve_right
    (fun h => hne ((minpoly.eq_iff_aeval_minpoly_eq_zero hi₂').mpr
      (aeval_eq_zero_of_dvd_aeval_eq_zero h (minpoly.aeval F y₁))).symm)
  have hdiv : minpoly V y₁ * minpoly V y₂ ∣ f := by
    apply (map_dvd_map (algebraMap V F) (IsFractionRing.injective V F)
      ((minpoly.monic hi₁).mul (minpoly.monic hi₂))).mp
    rw [Polynomial.map_mul, ← minpoly.isIntegrallyClosed_eq_field_fractions' F hi₁,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' F hi₂]
    apply hc.mul_dvd
    · apply minpoly.dvd
      simpa [aeval_map_algebraMap] using hr₁
    · apply minpoly.dvd
      simpa [aeval_map_algebraMap] using hr₂
  have hboth := (Polynomial.mapRingHom (residue V)).map_dvd hdiv
  change (minpoly V y₁ * minpoly V y₂).map (residue V) ∣ f.map (residue V) at hboth
  rw [Polynomial.map_mul, residue_minpoly_of_close hred β hi₁ h₁,
    residue_minpoly_of_close hred β hi₂ h₂, ← pow_add] at hboth
  have hle := ((le_rootMultiplicity_iff (hf.map _).ne_zero).mpr hboth).trans hm
  omega

omit [IsLocalRing V] in
/-- Integrality over the old valuation ring bounds the norm of a geometric
point. The coefficient criterion for the spectral radius applies to its
actual monic minimal polynomial. -/
theorem norm_le_one_of_integral_at_complete_place
    (hV : ∀ v : V, ‖algebraMap V F v‖ ≤ 1) {w : Ω} (hw : IsIntegral V w) : ‖w‖ ≤ 1 := by
  rw [NormedAlgebra.norm_eq_spectralNorm F, spectralNorm,
    spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral w)),
    minpoly.isIntegrallyClosed_eq_field_fractions' F hw]
  intro i
  simpa only [coeff_map] using hV ((minpoly V w).coeff i)

end Branch

open Valued in
open scoped NormedField in
/-- The norm criterion for reduction used by the branch degree theorem is
automatic for the valuation ring of the complete nonarchimedean field. -/
theorem residue_integer_eq_zero_iff {F : Type*} [NontriviallyNormedField F]
    [IsUltrametricDist F] (t : 𝒪[F]) :
    residue 𝒪[F] t = 0 ↔ ‖algebraMap 𝒪[F] F t‖ < 1 := by
  change residue 𝒪[F] t = 0 ↔ ‖(t:F)‖ < 1
  rw [← not_iff_not, not_lt]
  change residue 𝒪[F] t ≠ 0 ↔ 1 ≤ ‖(t:F)‖
  rw [residue_ne_zero_iff_isUnit t,Valued.integer.isUnit_iff_norm_eq_one]
  exact ⟨fun h => h.ge, fun h => le_antisymm (Valued.integer.norm_le_one t) h⟩

/-- Geometric unit residues in the wild sheet have multiplicity at most
the fixed power of the characteristic. -/
theorem unit_sheet_rootMultiplicity_le {k : Type*} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (d m N : ℕ) (hN : ¬ p ∣ N) {β : k} (hβ : β ≠ 0) :
    ((X : k[X]) ^ m * (X ^ (p^d*N) - 1)).rootMultiplicity β ≤ p^d := by
  classical
  have hn : N ≠ 0 := by rintro rfl; exact hN (dvd_zero _)
  let g : k[X] := X^N - 1
  have hg : g ≠ 0 := (monic_X_pow_sub_one hn).ne_zero
  have he : (X : k[X])^(p^d*N) - 1 = g^(p^d) := by
    rw [Nat.mul_comm (p^d) N, pow_mul]
    simp [g, sub_pow_char_pow]
  rw [he, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hg)),
    rootMultiplicity_eq_zero (p := (X : k[X])^m) (by simp [IsRoot.def,hβ]), zero_add,
    ← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
  have hsep : g.Separable := by simpa [g] using separable_X_pow_sub_C' p N (1:k) hN one_ne_zero
  simpa using Nat.mul_le_mul_left (p^d) (rootMultiplicity_le_one_of_separable hsep β)

/-- Distinct geometric residues force comaximal annihilators over the entire
valuation ring, yielding integral Chinese remainder projectors. -/
theorem isCoprime_of_distinct_residue_powers {V : Type*} [CommRing V] [IsLocalRing V]
    {f g : V[X]} (hf : f.Monic) (hg : g.Monic) {a b : ResidueField V}
    {i j : ℕ} (ha : f.map (residue V) = (X-C a)^i) (hb : g.map (residue V) = (X-C b)^j)
    (hab : a ≠ b) : IsCoprime f g := by
  have hcop : IsCoprime (f.map (residue V)) (g.map (residue V)) := by
    rw [ha,hb]
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
  apply (isUnit_resultant_iff_isCoprime hf).mp
  apply isUnit_of_map_unit (residue V)
  have hu := (isUnit_resultant_iff_isCoprime (hf.map (residue V))).mpr hcop
  simpa only [hf.natDegree_map, hg.natDegree_map, resultant_map_map] using hu

/-- The wild coordinate itself has degree at most the fixed pure degree in
the completed field. Neither the rank of a branch nor a lifted idempotent
is an input. -/
theorem finrank_unit_sheet_le {V F Ω : Type*} [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [IsLocalRing V] [NontriviallyNormedField F] [CompleteSpace F]
    [IsUltrametricDist F] [Algebra V F] [IsFractionRing V F] [NormedField Ω]
    [NormedAlgebra F Ω] [Algebra V Ω] [IsScalarTower V F Ω] [Algebra.IsAlgebraic F Ω]
    (hred : ∀ t : V, residue V t = 0 ↔ ‖algebraMap V F t‖ < 1)
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p] (d m N : ℕ) (hm : 0 < m)
    (hN : ¬ p ∣ N) (T H β : V) (hT : residue V T = 0) (hH : residue V H = 1)
    (hβ : residue V β ≠ 0) (x y : Ω) (hxy : x*y = algebraMap V Ω T)
    (hs : x^m + y^(p^d*N) = algebraMap V Ω H) (hclose : ‖y - algebraMap V Ω β‖ < 1) :
    Module.finrank F F⟮y⟯ ≤ p^d := by
  have hn : 0 < p^d*N := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _)
    (Nat.pos_of_ne_zero (fun h => hN (h ▸ dvd_zero _)))
  let f := OrdinaryPresentation.ratioEliminant T H 0 m (p^d*N)
  have hf : f.Monic := (OrdinaryPresentation.isMonicOfDegree_ratioEliminant T H 0
    (by simpa using hn)).monic
  have hroot : aeval y f = 0 :=
    OrdinaryPresentation.aeval_ratioEliminant T H 0 hxy (by simpa using hs)
  apply (finrank_branch_le_rootMultiplicity hred β hclose hf hroot).trans
  have he : f.map (residue V) = X^m * (X^(p^d*N)-1) := by
    simp [f, OrdinaryPresentation.ratioEliminant, hH, hT, hm.ne', pow_add]
    ring
  rw [he]
  exact unit_sheet_rootMultiplicity_le d m N hN hβ

/-- Each factor on the unit-X sheet is already defined over the base completion. -/
theorem base_coordinates_of_tame_sheet {V F Ω : Type*} [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [IsLocalRing V] [NontriviallyNormedField F] [CompleteSpace F]
    [IsUltrametricDist F] [Algebra V F] [IsFractionRing V F] [NormedField Ω]
    [NormedAlgebra F Ω] [Algebra V Ω] [IsScalarTower V F Ω] [Algebra.IsAlgebraic F Ω]
    (hred : ∀ t : V, residue V t = 0 ↔ ‖algebraMap V F t‖ < 1)
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p] (m n : ℕ) (hn : 0 < n) (hm : ¬p ∣ m)
    (T H β : V) (hT : residue V T = 0) (hH : residue V H = 1) (hβ : residue V β ≠ 0)
    (x y : Ω) (hx : x ≠ 0) (hxy : x*y = algebraMap V Ω T)
    (hs : x^m+y^n = algebraMap V Ω H) (hclose : ‖x-algebraMap V Ω β‖ < 1) :
    ∃ a b : F, algebraMap F Ω a = x ∧ algebraMap F Ω b = y := by
  have hupper : Module.finrank F F⟮x⟯ ≤ 1 := by
    simpa using finrank_unit_sheet_le hred (p := p) 0 n m hn hm T H β hT hH hβ y x
      ((mul_comm ..).trans hxy) (by simpa [add_comm] using hs) hclose
  let : Module.Finite F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have hbot := IntermediateField.finrank_eq_one_iff.mp (le_antisymm hupper Module.finrank_pos)
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp (hbot ▸ IntermediateField.mem_adjoin_simple_self F x)
  refine ⟨a,algebraMap V F T / a,ha,?_⟩
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ha, ← hxy, mul_div_cancel_left₀ _ hx]

/-- Integral coordinates separating every pair of factors give the whole
product of the images. Each pair may be separated by a different coordinate. -/
theorem simultaneous_branch_values {V R ι : Type*} [CommRing V] [CommRing R] [IsLocalRing V]
    [Algebra V R] [Finite ι] {E : ι → Type*} [∀ i, CommRing (E i)]
    (φ : ∀ i, R →+* E i)
    (sep : ∀ i j, i ≠ j → ∃ (v : R) (f g : V[X]) (a b : ResidueField V) (m n : ℕ),
      f.Monic ∧ g.Monic ∧ f.map (residue V) = (X - C a)^m ∧
      g.map (residue V) = (X - C b)^n ∧ a ≠ b ∧
      φ i (aeval v f) = 0 ∧ φ j (aeval v g) = 0)
    (z : ∀ i, E i) (hz : ∀ i, z i ∈ (φ i).range) :
    ∃ w : R, ∀ i, φ i w = z i := by
  have hc : Pairwise (fun i j => IsCoprime (RingHom.ker (φ i)) (RingHom.ker (φ j))) := by
    intro i j hij
    obtain ⟨v,f,g,a,b,m,n,hf,hg,ha,hb,hab,hfi,hgj⟩ := sep i j hij
    obtain ⟨u,w,huw⟩ := isCoprime_of_distinct_residue_powers hf hg ha hb hab
    apply Ideal.isCoprime_iff_exists.mpr
    refine ⟨aeval v (u*f), by simp [RingHom.mem_ker,hfi], aeval v (w*g), by
      simp [RingHom.mem_ker,hgj], ?_⟩
    rw [← map_add, huw, map_one]
  choose w hw using hz
  obtain ⟨r,hr⟩ := Ideal.pi_quotient_surjective hc
    (fun i => Ideal.Quotient.mk (RingHom.ker (φ i)) (w i))
  refine ⟨r, fun i => ?_⟩
  have h := Ideal.Quotient.eq.mp (hr i)
  simpa [RingHom.mem_ker, hw, sub_eq_zero] using h

/-- At a geometric place every sufficiently close unit has the residue of an
actual constant root. This supplies the residue lift in the branch estimate. -/
theorem exists_constant_root_close {k Ω : Type*} [Field k] [IsAlgClosed k]
    [NormedField Ω] [Algebra k Ω] {N : ℕ} (hN : N ≠ 0) (y : Ω) (hy : ‖y^N-1‖ < 1) :
    ∃ a : k, a^N = 1 ∧ ‖y - algebraMap k Ω a‖ < 1 := by
  classical
  let f : k[X] := X^N-1
  have hm : f.Monic := monic_X_pow_sub_one hN
  have hprod := ((IsAlgClosed.splits f).map (algebraMap k Ω)).aeval_eq_prod_aroots_of_monic hm y
  rw [aroots_def, (IsAlgClosed.splits f).roots_map, Multiset.map_map] at hprod
  have hlt : ((f.roots.map (fun a => ‖y-algebraMap k Ω a‖₊)).prod) < 1 := by
    have hp := congrArg nnnorm hprod
    rw [show ‖(f.roots.map ((y - ·) ∘ algebraMap k Ω)).prod‖₊ =
        (f.roots.map (fun a => ‖y-algebraMap k Ω a‖₊)).prod by
          simpa [Multiset.map_map] using
            map_multiset_prod (nnnormHom.toMonoidHom : Ω →* NNReal)
              (f.roots.map ((y - ·) ∘ algebraMap k Ω))] at hp
    rw [← hp]
    change ‖aeval y f‖ < 1
    simpa [f] using hy
  by_contra! h
  apply hlt.not_ge
  apply Multiset.one_le_prod_of_one_le
  intro t ht
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp ht
  have hroot := (mem_roots hm.ne_zero).mp ha
  exact h a (by simpa [f,IsRoot.def,sub_eq_zero] using hroot)

/-- The cover equation forces a root of unity in the residue of every
unit-`Y` branch. -/
theorem exists_unit_sheet_constant {k Ω : Type*} [Field k] [IsAlgClosed k]
    [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (d m N : ℕ) (hm : 0 < m) (hN : N ≠ 0) {x y T H : Ω}
    (hT : ‖T‖ < 1) (hH : ‖H-1‖ < 1) (hxy : x*y = T) (hy : ‖y‖ = 1)
    (hs : x^m+y^(p^d*N) = H) :
    ∃ a : k, a^N = 1 ∧ ‖y - algebraMap k Ω a‖ < 1 := by
  apply exists_constant_root_close hN
  have hx : ‖x‖ < 1 := by simpa [← hxy, norm_mul, hy] using hT
  have he : (y^N-1)^(p^d) = (H-1) + -(x^m) := by
    rw [sub_pow_char_pow, one_pow, ← pow_mul, Nat.mul_comm N]
    linear_combination hs
  apply lt_of_pow_lt_pow_left₀ (p^d) zero_le_one
  rw [← norm_pow, he, one_pow]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  exact max_lt hH (by simpa using pow_lt_one₀ (norm_nonneg _) hx hm.ne')

/-- The same exponent clears the full valuation ring of every wild branch.
The root field, its pure degree and the geometric residue lift are obtained
from the cover equations and the fixed old valuation. -/
theorem exists_uniform_geometric_branch_conductor {k V F Ω : Type*}
    [Field k] [IsAlgClosed k] [CommRing V] [IsDomain V] [IsIntegrallyClosed V] [IsLocalRing V]
    [Algebra k V] [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [Algebra V F] [IsFractionRing V F] [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    [NormedAlgebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra V Ω] [IsScalarTower V F Ω]
    [Algebra k Ω] [IsScalarTower k V Ω] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP Ω p]
    [CharP (ResidueField V) p] (d : ℕ)
    (hred : ∀ t : V, residue V t = 0 ↔ ‖algebraMap V F t‖ < 1)
    (T H : V) (π : F) (hπ : ‖π‖ < 1) (hT : residue V T = 0) (hH : residue V H = 1)
    (hnp : algebraMap V F H ∉ HereditaryAtomicity.CharP.pthPowers F p) :
    ∃ b M : ℕ, ∀ (m : ℕ), M ≤ m → 0 < m → ∀ (N : ℕ), ¬p ∣ N → ∀ (x y : Ω),
      x*y = algebraMap V Ω T → x^m+y^(p^d*N) = algebraMap V Ω H → ‖y‖ = 1 →
      Module.finrank F F⟮y⟯ = p^d ∧ F⟮y^N⟯ = F⟮y⟯ ∧
      ∀ w : F⟮y⟯, ‖(w:Ω)‖ ≤ 1 → algebraMap F Ω (π^b) * w ∈ valuationOrder (F := F) (y^N) := by
  have hTf := (hred T).mp hT
  have hHf : ‖algebraMap V F H - 1‖ < 1 := by
    simpa using (hred (H-1)).mp (by simp [hH])
  have hHle : ‖algebraMap V F H‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (algebraMap V F H-1) 1).trans
      (max_le hHf.le (by simp))
  obtain ⟨ρ,hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω (algebraMap V F H))
    (pow_pos (Fact.out : p.Prime).pos d)
  obtain ⟨b,M,h⟩ := exists_uniform_complete_conductor d hTf hπ hnp hHle hρ
  refine ⟨b,M,?_⟩
  intro m hM hm N hN x y hxy hs hy
  have hT' : ‖algebraMap V Ω T‖ < 1 := by
    rw [IsScalarTower.algebraMap_apply V F Ω, norm_algebraMap']; exact hTf
  have hH' : ‖algebraMap V Ω H-1‖ < 1 := by
    rw [IsScalarTower.algebraMap_apply V F Ω, ← map_one (algebraMap F Ω), ← map_sub, norm_algebraMap']
    exact hHf
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero _)
  obtain ⟨a,ha,hca⟩ := exists_unit_sheet_constant (k := k) d m N hm hN0 hT' hH' hxy hy hs
  let β := algebraMap k V a
  have hb : residue V β ≠ 0 := by
    have ha0 : a ≠ 0 := by rintro rfl; simp [hN0] at ha
    exact (map_ne_zero ((residue V).comp (algebraMap k V))).mpr ha0
  have hupper := finrank_unit_sheet_le hred d m N hm hN T H β hT hH hb x y hxy hs
    (by simpa [β, ← IsScalarTower.algebraMap_apply k V Ω] using hca)
  obtain ⟨_,hi,hc⟩ := h m hM N x y (hxy.trans (IsScalarTower.algebraMap_apply V F Ω T))
    (hs.trans (IsScalarTower.algebraMap_apply V F Ω H)) hy
  let L := F⟮y⟯
  have hyN : y^N ∈ L := pow_mem (IntermediateField.mem_adjoin_simple_self F y) N
  let u : L := ⟨y^N,hyN⟩
  have hind : LinearIndependent F (fun i : Fin (p^d) => u^(i:ℕ)) :=
    linearIndependent_powers_in_subfield L hyN hi
  let : Module.Finite F L := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have hd : Module.finrank F L = p^d := le_antisymm hupper (by simpa using hind.fintype_card_le_finrank)
  exact ⟨hd, hc L hyN hd⟩

/-- Every geometric point of the completed cover is on exactly one unit
sheet. Bounds on both coordinates follow from the two monic eliminants. -/
theorem complete_cover_unit_sheet_cases {V F Ω : Type*} [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [NontriviallyNormedField F] [CompleteSpace F]
    [IsUltrametricDist F] [Algebra V F] [IsFractionRing V F] [NormedField Ω]
    [IsUltrametricDist Ω] [NormedAlgebra F Ω] [Algebra V Ω] [IsScalarTower V F Ω]
    [Algebra.IsAlgebraic F Ω] (hV : ∀ v : V, ‖algebraMap V F v‖ ≤ 1)
    {T H : V} (hT : ‖algebraMap V Ω T‖ < 1) (hH : ‖algebraMap V Ω H‖ = 1)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x y : Ω}
    (hxy : x*y = algebraMap V Ω T) (hs : x^m+y^n = algebraMap V Ω H) :
    (‖x‖ = 1 ∧ ‖y‖ < 1) ∨ (‖x‖ < 1 ∧ ‖y‖ = 1) := by
  have hcoord {a b : Ω} {i j : ℕ} (hj : 0 < j) (hab : a*b = algebraMap V Ω T)
      (hr : a^i+b^j = algebraMap V Ω H) : ‖b‖ ≤ 1 :=
    norm_le_one_of_integral_at_complete_place hV ⟨OrdinaryPresentation.ratioEliminant T H 0 i j,
      (OrdinaryPresentation.isMonicOfDegree_ratioEliminant T H 0 (by simpa using hj)).monic,
      OrdinaryPresentation.aeval_ratioEliminant T H 0 hab (by simpa using hr)⟩
  have hx := hcoord hm ((mul_comm y x).trans hxy) ((add_comm ..).trans hs)
  have hy := hcoord hn hxy hs
  rcases hx.eq_or_lt with hx | hx
  · exact Or.inl ⟨hx, by simpa [← hxy, norm_mul, hx] using hT⟩
  refine Or.inr ⟨hx, hy.eq_or_lt.resolve_right ?_⟩
  intro hyl
  have hlt := (IsUltrametricDist.norm_add_le_max (x^m) (y^n)).trans_lt
    (max_lt (by simpa using pow_lt_one₀ (norm_nonneg _) hx hm.ne')
      (by simpa using pow_lt_one₀ (norm_nonneg _) hyl hn.ne'))
  simp only [hs,hH,lt_self_iff_false] at hlt

/-- The branch order generated by a power of the ratio sits in the image of
the raw order as soon as the base ring contains every element of norm at most
one. This applies in particular to the canonical valuation ring. -/
theorem valuationOrder_le_branch_range {V R F Ω : Type*} [CommRing V] [CommRing R]
    [NormedField F] [Field Ω] [Algebra V R] [Algebra V F] [Algebra F Ω] [Algebra V Ω]
    [IsScalarTower V F Ω] (hV : ∀ t : F, ‖t‖ ≤ 1 → t ∈ (algebraMap V F).range)
    (φ : R →ₐ[V] Ω) (y : R) (N : ℕ) :
    valuationOrder (F := F) ((φ y)^N) ≤ φ.toRingHom.range := by
  apply Subring.closure_le.mpr
  rintro t (ht | ⟨u,hu,rfl⟩)
  · exact ⟨y^N, (map_pow φ y N).trans ht.symm⟩
  · obtain ⟨v,rfl⟩ := hV u hu
    exact ⟨algebraMap V R v, (φ.commutes v).trans (IsScalarTower.algebraMap_apply V F Ω v)⟩

/-- Bounded values on the tame sheet, whose fraction field is the base,
are already in the projected raw order. -/
theorem mem_branch_range_of_base_value {V R F Ω : Type*} [CommRing V] [CommRing R]
    [NontriviallyNormedField F] [NormedField Ω] [Algebra V R] [Algebra V F]
    [NormedAlgebra F Ω] [Algebra V Ω] [IsScalarTower V F Ω]
    (hV : ∀ t : F, ‖t‖ ≤ 1 → t ∈ (algebraMap V F).range)
    (φ : R →ₐ[V] Ω) {w : Ω} (hw : w ∈ (algebraMap F Ω).range) (hle : ‖w‖ ≤ 1) :
    w ∈ φ.toRingHom.range := by
  obtain ⟨t,rfl⟩ := hw
  obtain ⟨v,rfl⟩ := hV t (by simpa only [norm_algebraMap'] using hle)
  exact ⟨algebraMap V R v, (φ.commutes v).trans (IsScalarTower.algebraMap_apply V F Ω v)⟩

/-- Branch values patch over the completed raw order whenever an integral
coordinate distinguishes each pair of chosen geometric factors by its residue.
The separating polynomials are constructed from the actual minimal polynomials. -/
theorem simultaneous_geometric_branch_values {V R F Ω ι : Type*} [CommRing V]
    [IsDomain V] [IsIntegrallyClosed V] [IsLocalRing V] [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [Algebra V F] [IsFractionRing V F]
    [NormedField Ω] [NormedAlgebra F Ω] [Algebra V Ω] [IsScalarTower V F Ω]
    [Algebra.IsAlgebraic F Ω] [CommRing R] [Algebra V R] [Finite ι]
    (hred : ∀ t : V, residue V t = 0 ↔ ‖algebraMap V F t‖ < 1)
    (φ : ι → R →ₐ[V] Ω)
    (sep : ∀ i j, i ≠ j → ∃ (v : R) (a b : V), IsIntegral V v ∧ residue V a ≠ residue V b ∧
      ‖φ i v - algebraMap V Ω a‖ < 1 ∧ ‖φ j v - algebraMap V Ω b‖ < 1)
    (z : ι → Ω) (hz : ∀ i, z i ∈ (φ i).toRingHom.range) :
    ∃ w : R, ∀ i, φ i w = z i := by
  apply simultaneous_branch_values (V := V) (fun i => (φ i).toRingHom) ?_ z hz
  intro i j hij
  obtain ⟨v,a,b,hv,hab,ha,hb⟩ := sep i j hij
  have hi := hv.map (φ i)
  have hj := hv.map (φ j)
  refine ⟨v,minpoly V (φ i v),minpoly V (φ j v),residue V a,residue V b,
    (minpoly F (φ i v)).natDegree,(minpoly F (φ j v)).natDegree,minpoly.monic hi,minpoly.monic hj,
    residue_minpoly_of_close hred a hi ha,residue_minpoly_of_close hred b hj hb,hab,?_,?_⟩
  · simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,← aeval_algHom_apply] using
      minpoly.aeval V (φ i v)
  · simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,← aeval_algHom_apply] using
      minpoly.aeval V (φ j v)

/-- One geometric embedding of each generic field factor of a finite étale
algebra suffices to detect equality. Different chosen factors have different
kernels, even when their field extensions are isomorphic. -/
theorem exists_separating_geometric_factors {F Ω : Type*} {B : Type u}
    [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [CommRing B] [Algebra F B]
    [Algebra.Etale F B] :
    ∃ (ι : Type u) (_ : Finite ι) (φ : ι → B →ₐ[F] Ω),
      Function.Injective (fun x : B => fun i => φ i x) ∧
      Function.Injective (fun i => RingHom.ker (φ i).toRingHom) := by
  classical
  obtain ⟨ι,_,K,_,_,e,hK⟩ := (Algebra.Etale.iff_exists_algEquiv_prod F B).mp inferInstance
  let (i : ι) : Module.Finite F (K i) := (hK i).1
  let j (i : ι) : K i →ₐ[F] Ω := IsAlgClosed.lift
  let φ (i : ι) := (j i).comp ((Pi.evalAlgHom F K i).comp e.toAlgHom)
  refine ⟨ι,inferInstance,φ,?_,?_⟩
  · intro a b hab
    apply e.injective
    funext i
    exact (j i).injective (congrFun hab i)
  · intro i l h
    by_contra hil
    let w := e.symm (Pi.single i 1)
    have h₁ : φ i w = 1 := by simp [φ,w]
    have h₀ : φ l w = 0 := by simp [φ,w,hil]
    have hw : w ∈ RingHom.ker (φ l).toRingHom := h₀
    have he : RingHom.ker (φ i).toRingHom = RingHom.ker (φ l).toRingHom := h
    have := (show w ∈ RingHom.ker (φ i).toRingHom by rwa [he])
    exact one_ne_zero (h₁.symm.trans this)

/-- On a monogenic generic algebra the minimal polynomial of the image of
the coordinate distinguishes different field factors. -/
theorem ker_eq_of_generator_minpoly_eq {F Ω B : Type*} [Field F] [Field Ω] [CommRing B]
    [Algebra F Ω] [Algebra F B] (y : B) (hgen : Function.Surjective (aeval y : F[X] →ₐ[F] B))
    (f g : B →ₐ[F] Ω) (h : minpoly F (f y) = minpoly F (g y)) :
    RingHom.ker f.toRingHom = RingHom.ker g.toRingHom := by
  ext b
  obtain ⟨P,rfl⟩ := hgen b
  change f (aeval y P) = 0 ↔ g (aeval y P) = 0
  rw [← aeval_algHom_apply, ← aeval_algHom_apply, ← minpoly.dvd_iff, ← minpoly.dvd_iff, h]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
