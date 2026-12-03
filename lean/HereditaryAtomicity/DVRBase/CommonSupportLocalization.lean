import HereditaryAtomicity.DVRBase.SemilocalReduction
import HereditaryAtomicity.PrueferOverring
import Mathlib.RingTheory.Localization.Ideal

/-!
# The actual localization at a common maximal support

The intersection of source maximal stalks containing a fixed nonunit g is the
literal localization at 1+gD. No finite-support condition is imposed.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped nonZeroDivisors
variable {K : Type*} [Field K]

/-- The multiplicative set 1+gD. -/
def oneAddPrincipalSubmonoid {R : Type*} [CommRing R] (g : R) : Submonoid R where
  carrier := {s | ∃ r, s = 1 + g * r}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s + g * r * s, by ring⟩

/-- The literal intersection of exactly the original maximal stalks in V(g). -/
def commonSupportIntersection (D : Subring K) [IsFractionRing D K] (g : D) : Subring K :=
  ⨅ M : {M : MaximalSpectrum D // g ∈ M.asIdeal}, sourceMaximalStalk D M.val

@[simp] theorem mem_commonSupportIntersection
    (D : Subring K) [IsFractionRing D K] (g : D) (z : K) :
    z ∈ commonSupportIntersection D g ↔
      ∀ M : MaximalSpectrum D, g ∈ M.asIdeal → z ∈ sourceMaximalStalk D M := by
  simp only [commonSupportIntersection, Subring.mem_iInf, Subtype.forall]

theorem le_commonSupportIntersection (D : Subring K) [IsFractionRing D K] (g : D) :
    D ≤ commonSupportIntersection D g := by
  intro z hz
  exact (mem_commonSupportIntersection D g z).mpr fun M _ => le_sourceMaximalStalk D M hz

instance commonSupportIntersection_algebra
    (D : Subring K) [IsFractionRing D K] (g : D) : Algebra D (commonSupportIntersection D g) :=
  (Subring.inclusion (le_commonSupportIntersection D g)).toAlgebra

instance commonSupportIntersection_fractionRing
    (D : Subring K) [IsFractionRing D K] (g : D) : IsFractionRing (commonSupportIntersection D g) K :=
  isFractionRing_of_subring_le D _ (le_commonSupportIntersection D g)

/-- A denominator in 1+gD is nonzero whenever g is a nonunit. -/
theorem oneAddPrincipalSubmonoid_le_nonZeroDivisors
    {R : Type*} [CommRing R] [IsDomain R] (g : R) (hg : ¬ IsUnit g) :
    oneAddPrincipalSubmonoid g ≤ R⁰ := by
  apply le_nonZeroDivisors_of_noZeroDivisors
  rintro ⟨r, hr⟩
  apply hg
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-r, ?_⟩
  have hmul : g * r = -1 := by linear_combination -hr
  simp only [mul_neg, hmul, neg_neg]

/-- Every element of the literal intersection has a single original-source
numerator and a denominator in 1+gD. -/
theorem commonSupportIntersection_denominator
    (D : Subring K) [IsFractionRing D K] (g : D) (z : commonSupportIntersection D g) :
    ∃ a s : D, s ∈ oneAddPrincipalSubmonoid g ∧ (z : K) * (s : K) = (a : K) := by
  let I := denominatorIdeal D (z : K)
  have htop : I ⊔ Ideal.span {g} = ⊤ := by
    by_contra hproper
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hproper
    let M : MaximalSpectrum D := ⟨P, hP⟩
    have hgP : g ∈ P := hle ((show Ideal.span {g} ≤ I ⊔ Ideal.span {g} from le_sup_right)
      (Ideal.subset_span (by simp)))
    have hz := (mem_commonSupportIntersection D g z).mp z.property M hgP
    change ∃ (a s : D) (_ : s ∈ P.primeCompl), z.val = (a : K) * (s : K)⁻¹ at hz
    obtain ⟨a, s, hs, he⟩ := hz
    have hs0 : (s : K) ≠ 0 := fun h => hs ((Subtype.ext h : s = 0) ▸ P.zero_mem)
    have hsI : s ∈ I := by
      change (s : K) * z.val ∈ D
      rw [he, mul_left_comm, mul_inv_cancel₀ hs0, mul_one]
      exact a.property
    exact hs (hle ((show I ≤ I ⊔ Ideal.span {g} from le_sup_left) hsI))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hb
  have has : a ∈ oneAddPrincipalSubmonoid g := by
    refine ⟨-r, ?_⟩
    rw [hr] at hab
    linear_combination hab
  refine ⟨⟨(a : K) * (z : K), ha⟩, a, has, mul_comm _ _⟩

/-- Every 1+gD denominator is a unit in the actual intersection. -/
theorem commonSupportIntersection_denominator_isUnit
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g)
    (s : oneAddPrincipalSubmonoid g) :
    IsUnit (algebraMap D (commonSupportIntersection D g) s) := by
  have hs0 : (s.val : K) ≠ 0 := Subtype.coe_ne_coe.mpr
    (nonZeroDivisors.ne_zero (oneAddPrincipalSubmonoid_le_nonZeroDivisors g hg s.property))
  have hinv : (s.val : K)⁻¹ ∈ commonSupportIntersection D g := by
    apply (mem_commonSupportIntersection D g _).mpr
    intro M hgM
    have hsM : s.val ∉ M.asIdeal := by
      obtain ⟨r, hr⟩ := s.property
      intro hmem
      rw [hr] at hmem
      have h1 : (1 : D) ∈ M.asIdeal := by
        simpa only [add_sub_cancel_right] using M.asIdeal.sub_mem hmem (M.asIdeal.mul_mem_right r hgM)
      exact M.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact Submonoid.inv_mem_of_isUnit ((isUnit_sourceMaximalMap_iff D M s.val).mpr hsM)
  exact isUnit_iff_exists_inv.mpr ⟨⟨(s.val : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩

/-- Exact localization at 1+gD, proved for the literal stalk intersection. -/
theorem commonSupportIntersection_isLocalization
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g) :
    IsLocalization (oneAddPrincipalSubmonoid g) (commonSupportIntersection D g) := by
  refine ⟨⟨commonSupportIntersection_denominator_isUnit D g hg, ?_, ?_⟩⟩
  · intro z
    obtain ⟨a, s, hs, he⟩ := commonSupportIntersection_denominator D g z
    exact ⟨⟨a, ⟨s, hs⟩⟩, Subtype.ext he⟩
  · intro a b h
    refine ⟨1, ?_⟩
    have he : a = b := Subtype.ext (congrArg (fun y : commonSupportIntersection D g => (y : K)) h)
    change (1 : D) * a = (1 : D) * b
    simpa only [one_mul] using he

/-- The fixed common-support element belongs to the actual Jacobson radical
of the stalk intersection. -/
theorem commonSupportIntersection_generator_mem_jacobson
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g) :
    algebraMap D (commonSupportIntersection D g) g ∈
      Ideal.jacobson (⊥ : Ideal (commonSupportIntersection D g)) := by
  apply Ideal.mem_jacobson_bot.mpr
  intro z
  obtain ⟨a, s, hs, he⟩ := commonSupportIntersection_denominator D g z
  have hnum : g * a + s ∈ oneAddPrincipalSubmonoid g := by
    obtain ⟨r, hr⟩ := hs
    exact ⟨a + r, by rw [hr]; ring⟩
  have hprod : (algebraMap D (commonSupportIntersection D g) g * z + 1) *
      algebraMap D (commonSupportIntersection D g) s =
        algebraMap D (commonSupportIntersection D g) (g * a + s) := by
    apply Subtype.ext
    change ((g : K) * (z : K) + 1) * (s : K) = (g : K) * (a : K) + (s : K)
    calc
      _ = (g : K) * ((z : K) * (s : K)) + (s : K) := by ring
      _ = _ := by rw [he]
  exact isUnit_of_mul_isUnit_left (hprod.symm ▸
    commonSupportIntersection_denominator_isUnit D g hg ⟨g * a + s, hnum⟩)

/-- Every maximal ideal containing g avoids all 1+gD denominators. -/
theorem oneAddPrincipalSubmonoid_disjoint_of_mem
    {R : Type*} [CommRing R] (g : R) (M : Ideal R) [M.IsMaximal] (hgM : g ∈ M) :
    Disjoint (oneAddPrincipalSubmonoid g : Set R) (M : Set R) := by
  apply Set.disjoint_left.mpr
  rintro s ⟨r, rfl⟩ hs
  have h1 : (1 : R) ∈ M := by
    simpa only [add_sub_cancel_right] using M.sub_mem hs (M.mul_mem_right r hgM)
  exact (show M.IsMaximal from inferInstance).ne_top (M.eq_top_of_isUnit_mem h1 isUnit_one)

/-- Every maximal ideal of the actual intersection contracts to an original
maximal ideal containing g. No dimension hypothesis is needed. -/
theorem commonSupportIntersection_maximal_under
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g)
    (Q : Ideal (commonSupportIntersection D g)) [Q.IsMaximal] :
    (Q.under D).IsMaximal ∧ g ∈ Q.under D := by
  let A := commonSupportIntersection D g
  let T := oneAddPrincipalSubmonoid g
  let : IsLocalization T A := commonSupportIntersection_isLocalization D g hg
  have hgQ : g ∈ Q.under D :=
    (show Ideal.jacobson (⊥ : Ideal A) ≤ Q from sInf_le ⟨bot_le, inferInstance⟩)
      (commonSupportIntersection_generator_mem_jacobson D g hg)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Q.under D)
    (Ideal.comap_isPrime (algebraMap D A) Q).ne_top
  let : M.IsMaximal := hM
  have hdis := oneAddPrincipalSubmonoid_disjoint_of_mem g M (hle hgQ)
  let : (M.map (algebraMap D A)).IsMaximal :=
    IsLocalization.isMaximal_of_isMaximal_disjoint T A M hdis
  have hQle : Q ≤ M.map (algebraMap D A) := by
    rw [← IsLocalization.map_under T A Q]
    exact Ideal.map_mono hle
  have hQeq : Q = M.map (algebraMap D A) :=
    Ideal.IsMaximal.eq_of_le inferInstance (show (M.map (algebraMap D A)).IsMaximal from
      inferInstance).ne_top hQle
  have hunder : Q.under D = M := by
    rw [hQeq, IsLocalization.under_map_of_isPrime_disjoint T A hM.isPrime hdis]
  exact ⟨hunder ▸ hM, hgQ⟩

/-- Source elements lying in every selected maximal ideal lie in the actual
intersection's Jacobson radical. This includes every common-support ratio. -/
theorem commonSupportIntersection_mem_jacobson_of_support
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g)
    (x : D) (hx : ∀ M : MaximalSpectrum D, g ∈ M.asIdeal → x ∈ M.asIdeal) :
    algebraMap D (commonSupportIntersection D g) x ∈
      Ideal.jacobson (⊥ : Ideal (commonSupportIntersection D g)) := by
  apply Ideal.mem_sInf.mpr
  rintro Q ⟨_, hQ⟩
  let : Q.IsMaximal := hQ
  obtain ⟨hunder, hgQ⟩ := commonSupportIntersection_maximal_under D g hg Q
  exact hx ⟨Q.under D, hunder⟩ hgQ

/-- A top divisible by the common-support element belongs to the same actual
Jacobson radical. -/
theorem commonSupportIntersection_mem_jacobson_of_dvd
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g)
    (x : D) (hx : g ∣ x) :
    algebraMap D (commonSupportIntersection D g) x ∈
      Ideal.jacobson (⊥ : Ideal (commonSupportIntersection D g)) :=
  commonSupportIntersection_mem_jacobson_of_support D g hg x
    (fun M hM => M.asIdeal.mem_of_dvd hx hM)

/-- Literal equality with the field-valued localization at 1+gD. -/
theorem commonSupportIntersection_eq_localization
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g) :
    commonSupportIntersection D g =
      (Localization.subalgebra.ofField K (oneAddPrincipalSubmonoid g)
        (oneAddPrincipalSubmonoid_le_nonZeroDivisors g hg)).toSubring := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, s, hs, he⟩ := commonSupportIntersection_denominator D g ⟨z, hz⟩
    have hs0 : (s : K) ≠ 0 := Subtype.coe_ne_coe.mpr
      (nonZeroDivisors.ne_zero (oneAddPrincipalSubmonoid_le_nonZeroDivisors g hg hs))
    exact ⟨a, s, hs, (eq_mul_inv_iff_mul_eq₀ hs0).mpr he⟩
  · rintro ⟨a, s, hs, rfl⟩
    exact (commonSupportIntersection D g).mul_mem
      (le_commonSupportIntersection D g a.property)
      (Submonoid.inv_mem_of_isUnit (commonSupportIntersection_denominator_isUnit D g hg ⟨s, hs⟩))

/-- Conversely every original maximal ideal in the common support extends to
a maximal ideal of the actual intersection, with exact contraction. -/
theorem commonSupportIntersection_map_maximal
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g)
    (M : MaximalSpectrum D) (hgM : g ∈ M.asIdeal) :
    (M.asIdeal.map (algebraMap D (commonSupportIntersection D g))).IsMaximal ∧
      (M.asIdeal.map (algebraMap D (commonSupportIntersection D g))).under D = M.asIdeal := by
  let : IsLocalization (oneAddPrincipalSubmonoid g) (commonSupportIntersection D g) :=
    commonSupportIntersection_isLocalization D g hg
  have hdis := oneAddPrincipalSubmonoid_disjoint_of_mem g M.asIdeal hgM
  exact ⟨IsLocalization.isMaximal_of_isMaximal_disjoint _ _ M.asIdeal hdis,
    IsLocalization.under_map_of_isPrime_disjoint _ _ M.isMaximal.isPrime hdis⟩

/-- Height at most one at every original maximal stalk in the common support
forces dimension at most one of the actual intersection. -/
theorem commonSupportIntersection_krullDimLE_one
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g)
    (hdim : ∀ M : MaximalSpectrum D, g ∈ M.asIdeal → Ring.KrullDimLE 1 (sourceMaximalStalk D M)) :
    Ring.KrullDimLE 1 (commonSupportIntersection D g) := by
  let A := commonSupportIntersection D g
  let T := oneAddPrincipalSubmonoid g
  let : IsLocalization T A := commonSupportIntersection_isLocalization D g hg
  apply Ring.krullDimLE_of_isLocalization_maximal
    (fun (Q : Ideal A) _ => Localization.AtPrime Q)
  intro Q hQ
  obtain ⟨hM, hgM⟩ := commonSupportIntersection_maximal_under D g hg Q
  let M : MaximalSpectrum D := ⟨Q.under D, hM⟩
  let S := Localization.subalgebra.ofField K M.asIdeal.primeCompl
    M.asIdeal.primeCompl_le_nonZeroDivisors
  let : Algebra D (sourceMaximalStalk D M) := inferInstanceAs (Algebra D S)
  let : IsLocalization.AtPrime (sourceMaximalStalk D M) M.asIdeal :=
    inferInstanceAs (IsLocalization.AtPrime S M.asIdeal)
  have hle := Ring.krullDimLE_iff.mp (hdim M hgM)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M.asIdeal] at hle
  apply Ring.krullDimLE_iff.mpr
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q, ← IsLocalization.height_under T Q]
  exact hle

/-- Corresponding maximal stalks are equal as literal subrings of K. -/
theorem commonSupportIntersection_stalk_eq
    (D : Subring K) [IsFractionRing D K] (g : D) (hg : ¬ IsUnit g)
    (Q : MaximalSpectrum (commonSupportIntersection D g)) :
    sourceMaximalStalk (commonSupportIntersection D g) Q =
      sourceMaximalStalk D ⟨Q.asIdeal.under D,
        (commonSupportIntersection_maximal_under D g hg Q.asIdeal).1⟩ := by
  let A := commonSupportIntersection D g
  let T := oneAddPrincipalSubmonoid g
  let M : MaximalSpectrum D := ⟨Q.asIdeal.under D,
    (commonSupportIntersection_maximal_under D g hg Q.asIdeal).1⟩
  let S := sourceMaximalStalk A Q
  let S' := Localization.subalgebra.ofField K Q.asIdeal.primeCompl
    Q.asIdeal.primeCompl_le_nonZeroDivisors
  let : IsLocalization T A := commonSupportIntersection_isLocalization D g hg
  let : Algebra A S := inferInstanceAs (Algebra A S')
  let : IsLocalization.AtPrime S Q.asIdeal := inferInstanceAs (IsLocalization.AtPrime S' Q.asIdeal)
  have hDS : D ≤ S := (le_commonSupportIntersection D g).trans (le_sourceMaximalStalk A Q)
  let : Algebra D S := (Subring.inclusion hDS).toAlgebra
  let : IsScalarTower D A S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsLocalization.AtPrime S M.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization T S Q.asIdeal
  change S = sourceMaximalStalk D M
  ext z
  constructor
  · intro hz
    obtain ⟨⟨a, s⟩, he⟩ := IsLocalization.surj M.asIdeal.primeCompl (⟨z, hz⟩ : S)
    have heK := congrArg (fun a : S => (a : K)) he
    change z * (s.val : K) = (a : K) at heK
    have hs0 : (s.val : K) ≠ 0 := fun h =>
      s.property ((Subtype.ext h : s.val = 0) ▸ M.asIdeal.zero_mem)
    exact ⟨a, s.val, s.property, (eq_mul_inv_iff_mul_eq₀ hs0).mpr heK⟩
  · rintro ⟨a, s, hs, rfl⟩
    exact S.mul_mem (hDS a.property)
      (Submonoid.inv_mem_of_isUnit (IsLocalization.map_units S (⟨s, hs⟩ : M.asIdeal.primeCompl)))

end HereditaryAtomicity.DVRBase
