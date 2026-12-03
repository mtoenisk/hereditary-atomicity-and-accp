import HereditaryAtomicity.DVRBase.CommonSupportLocalization
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# Localization at arbitrary closed maximal support

For a proper ideal I the literal intersection over the source maximal ideals
containing I is the localization at 1+I. Closed-set support is then recovered
from its actual intersection ideal; no finite-support assumption is used.
-/

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped nonZeroDivisors
variable {K : Type*} [Field K]

/-- The multiplicative set 1+I. -/
def oneAddIdealSubmonoid {R : Type*} [CommRing R] (I : Ideal R) : Submonoid R where
  carrier := {s | ∃ r ∈ I, s = 1 + r}
  one_mem' := ⟨0, I.zero_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r + s + r * s, I.add_mem (I.add_mem hr hs) (I.mul_mem_left r hs), by ring⟩

/-- The literal intersection over the original maximal ideals containing I. -/
def closedSupportIntersection (D : Subring K) [IsFractionRing D K] (I : Ideal D) : Subring K :=
  ⨅ M : {M : MaximalSpectrum D // I ≤ M.asIdeal}, sourceMaximalStalk D M.val

@[simp] theorem mem_closedSupportIntersection
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (z : K) :
    z ∈ closedSupportIntersection D I ↔
      ∀ M : MaximalSpectrum D, I ≤ M.asIdeal → z ∈ sourceMaximalStalk D M := by
  simp only [closedSupportIntersection, Subring.mem_iInf, Subtype.forall]

theorem le_closedSupportIntersection (D : Subring K) [IsFractionRing D K] (I : Ideal D) :
    D ≤ closedSupportIntersection D I := by
  intro z hz
  exact (mem_closedSupportIntersection D I z).mpr fun M _ => le_sourceMaximalStalk D M hz

instance closedSupportIntersection_algebra
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) : Algebra D (closedSupportIntersection D I) :=
  (Subring.inclusion (le_closedSupportIntersection D I)).toAlgebra

instance closedSupportIntersection_fractionRing
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) : IsFractionRing (closedSupportIntersection D I) K :=
  isFractionRing_of_subring_le D _ (le_closedSupportIntersection D I)

/-- The multiplicative set 1+I avoids zero for proper I in a domain. -/
theorem oneAddIdealSubmonoid_le_nonZeroDivisors
    {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) (hI : I ≠ ⊤) :
    oneAddIdealSubmonoid I ≤ R⁰ := by
  apply le_nonZeroDivisors_of_noZeroDivisors
  rintro ⟨r, hr, he⟩
  have hneg : -r = 1 := by linear_combination he
  exact hI (I.eq_top_of_isUnit_mem (hneg ▸ I.neg_mem hr) isUnit_one)

/-- A single 1+I denominator clears any element of the actual intersection. -/
theorem closedSupportIntersection_denominator
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (z : closedSupportIntersection D I) :
    ∃ a s : D, s ∈ oneAddIdealSubmonoid I ∧ (z : K) * (s : K) = (a : K) := by
  let J := denominatorIdeal D (z : K)
  have htop : J ⊔ I = ⊤ := by
    by_contra hproper
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hproper
    let M : MaximalSpectrum D := ⟨P, hP⟩
    have hIP : I ≤ P := le_sup_right.trans hle
    have hz := (mem_closedSupportIntersection D I z).mp z.property M hIP
    change ∃ (a s : D) (_ : s ∈ P.primeCompl), z.val = (a : K) * (s : K)⁻¹ at hz
    obtain ⟨a, s, hs, he⟩ := hz
    have hs0 : (s : K) ≠ 0 := fun h => hs ((Subtype.ext h : s = 0) ▸ P.zero_mem)
    have hsJ : s ∈ J := by
      change (s : K) * z.val ∈ D
      rw [he, mul_left_comm, mul_inv_cancel₀ hs0, mul_one]
      exact a.property
    exact hs (hle ((show J ≤ J ⊔ I from le_sup_left) hsJ))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
  have has : a ∈ oneAddIdealSubmonoid I := ⟨-b, I.neg_mem hb, by linear_combination hab⟩
  exact ⟨⟨(a : K) * (z : K), ha⟩, a, has, mul_comm _ _⟩

/-- Every 1+I denominator is a unit in the literal intersection. -/
theorem closedSupportIntersection_denominator_isUnit
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (hI : I ≠ ⊤)
    (s : oneAddIdealSubmonoid I) :
    IsUnit (algebraMap D (closedSupportIntersection D I) s) := by
  have hs0 : (s.val : K) ≠ 0 := Subtype.coe_ne_coe.mpr
    (nonZeroDivisors.ne_zero (oneAddIdealSubmonoid_le_nonZeroDivisors I hI s.property))
  have hinv : (s.val : K)⁻¹ ∈ closedSupportIntersection D I := by
    apply (mem_closedSupportIntersection D I _).mpr
    intro M hIM
    have hsM : s.val ∉ M.asIdeal := by
      obtain ⟨r, hrI, hr⟩ := s.property
      intro hmem
      rw [hr] at hmem
      have h1 : (1 : D) ∈ M.asIdeal := by
        simpa only [add_sub_cancel_right] using M.asIdeal.sub_mem hmem (hIM hrI)
      exact M.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact Submonoid.inv_mem_of_isUnit ((isUnit_sourceMaximalMap_iff D M s.val).mpr hsM)
  exact isUnit_iff_exists_inv.mpr ⟨⟨(s.val : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩

/-- The actual intersection is the localization at 1+I. -/
theorem closedSupportIntersection_isLocalization
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (hI : I ≠ ⊤) :
    IsLocalization (oneAddIdealSubmonoid I) (closedSupportIntersection D I) := by
  refine ⟨⟨closedSupportIntersection_denominator_isUnit D I hI, ?_, ?_⟩⟩
  · intro z
    obtain ⟨a, s, hs, he⟩ := closedSupportIntersection_denominator D I z
    exact ⟨⟨a, ⟨s, hs⟩⟩, Subtype.ext he⟩
  · intro a b h
    refine ⟨1, ?_⟩
    have he : a = b := Subtype.ext (congrArg (fun y : closedSupportIntersection D I => (y : K)) h)
    change (1 : D) * a = (1 : D) * b
    simpa only [one_mul] using he

/-- Every element of I maps into the actual intersection's Jacobson radical. -/
theorem closedSupportIntersection_mem_jacobson_of_mem
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (hI : I ≠ ⊤)
    (x : D) (hx : x ∈ I) :
    algebraMap D (closedSupportIntersection D I) x ∈
      Ideal.jacobson (⊥ : Ideal (closedSupportIntersection D I)) := by
  apply Ideal.mem_jacobson_bot.mpr
  intro z
  obtain ⟨a, s, hs, he⟩ := closedSupportIntersection_denominator D I z
  have hnum : x * a + s ∈ oneAddIdealSubmonoid I := by
    obtain ⟨r, hrI, hr⟩ := hs
    exact ⟨x * a + r, I.add_mem (I.mul_mem_right a hx) hrI, by rw [hr]; ring⟩
  have hprod : (algebraMap D (closedSupportIntersection D I) x * z + 1) *
      algebraMap D (closedSupportIntersection D I) s =
        algebraMap D (closedSupportIntersection D I) (x * a + s) := by
    apply Subtype.ext
    change ((x : K) * (z : K) + 1) * (s : K) = (x : K) * (a : K) + (s : K)
    calc
      _ = (x : K) * ((z : K) * (s : K)) + (s : K) := by ring
      _ = _ := by rw [he]
  exact isUnit_of_mul_isUnit_left (hprod.symm ▸
    closedSupportIntersection_denominator_isUnit D I hI ⟨x * a + s, hnum⟩)

/-- A maximal ideal containing I avoids 1+I. -/
theorem oneAddIdealSubmonoid_disjoint_of_le
    {R : Type*} [CommRing R] (I M : Ideal R) [M.IsMaximal] (hIM : I ≤ M) :
    Disjoint (oneAddIdealSubmonoid I : Set R) (M : Set R) := by
  apply Set.disjoint_left.mpr
  rintro s ⟨r, hrI, rfl⟩ hs
  have h1 : (1 : R) ∈ M := by
    simpa only [add_sub_cancel_right] using M.sub_mem hs (hIM hrI)
  exact (show M.IsMaximal from inferInstance).ne_top (M.eq_top_of_isUnit_mem h1 isUnit_one)

/-- Every maximal ideal contracts to an original maximal ideal containing I. -/
theorem closedSupportIntersection_maximal_under
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (hI : I ≠ ⊤)
    (Q : Ideal (closedSupportIntersection D I)) [Q.IsMaximal] :
    (Q.under D).IsMaximal ∧ I ≤ Q.under D := by
  let A := closedSupportIntersection D I
  let T := oneAddIdealSubmonoid I
  let : IsLocalization T A := closedSupportIntersection_isLocalization D I hI
  have hIQ : I ≤ Q.under D := fun x hx =>
    (show Ideal.jacobson (⊥ : Ideal A) ≤ Q from sInf_le ⟨bot_le, inferInstance⟩)
      (closedSupportIntersection_mem_jacobson_of_mem D I hI x hx)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Q.under D)
    (Ideal.comap_isPrime (algebraMap D A) Q).ne_top
  let : M.IsMaximal := hM
  have hdis := oneAddIdealSubmonoid_disjoint_of_le I M (hIQ.trans hle)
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
  exact ⟨hunder ▸ hM, hIQ⟩

/-- Every source element supported throughout V(I) maps into Jac of the intersection. -/
theorem closedSupportIntersection_mem_jacobson_of_support
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (hI : I ≠ ⊤)
    (x : D) (hx : ∀ M : MaximalSpectrum D, I ≤ M.asIdeal → x ∈ M.asIdeal) :
    algebraMap D (closedSupportIntersection D I) x ∈
      Ideal.jacobson (⊥ : Ideal (closedSupportIntersection D I)) := by
  apply Ideal.mem_sInf.mpr
  rintro Q ⟨_, hQ⟩
  let : Q.IsMaximal := hQ
  obtain ⟨hunder, hIQ⟩ := closedSupportIntersection_maximal_under D I hI Q
  exact hx ⟨Q.under D, hunder⟩ hIQ

/-- Literal equality with the field-valued localization at 1+I. -/
theorem closedSupportIntersection_eq_localization
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (hI : I ≠ ⊤) :
    closedSupportIntersection D I =
      (Localization.subalgebra.ofField K (oneAddIdealSubmonoid I)
        (oneAddIdealSubmonoid_le_nonZeroDivisors I hI)).toSubring := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, s, hs, he⟩ := closedSupportIntersection_denominator D I ⟨z, hz⟩
    have hs0 : (s : K) ≠ 0 := Subtype.coe_ne_coe.mpr
      (nonZeroDivisors.ne_zero (oneAddIdealSubmonoid_le_nonZeroDivisors I hI hs))
    exact ⟨a, s, hs, (eq_mul_inv_iff_mul_eq₀ hs0).mpr he⟩
  · rintro ⟨a, s, hs, rfl⟩
    exact (closedSupportIntersection D I).mul_mem
      (le_closedSupportIntersection D I a.property)
      (Submonoid.inv_mem_of_isUnit (closedSupportIntersection_denominator_isUnit D I hI ⟨s, hs⟩))

/-- Conversely every original maximal ideal in the common support extends to
a maximal ideal of the actual intersection, with exact contraction. -/
theorem closedSupportIntersection_map_maximal
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (hI : I ≠ ⊤)
    (M : MaximalSpectrum D) (hIM : I ≤ M.asIdeal) :
    (M.asIdeal.map (algebraMap D (closedSupportIntersection D I))).IsMaximal ∧
      (M.asIdeal.map (algebraMap D (closedSupportIntersection D I))).under D = M.asIdeal := by
  let : IsLocalization (oneAddIdealSubmonoid I) (closedSupportIntersection D I) :=
    closedSupportIntersection_isLocalization D I hI
  have hdis := oneAddIdealSubmonoid_disjoint_of_le I M.asIdeal hIM
  exact ⟨IsLocalization.isMaximal_of_isMaximal_disjoint _ _ M.asIdeal hdis,
    IsLocalization.under_map_of_isPrime_disjoint _ _ M.isMaximal.isPrime hdis⟩

/-- Height at most one at every original maximal stalk in the common support
forces dimension at most one of the actual intersection. -/
theorem closedSupportIntersection_krullDimLE_one
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (hI : I ≠ ⊤)
    (hdim : ∀ M : MaximalSpectrum D, I ≤ M.asIdeal → Ring.KrullDimLE 1 (sourceMaximalStalk D M)) :
    Ring.KrullDimLE 1 (closedSupportIntersection D I) := by
  let A := closedSupportIntersection D I
  let T := oneAddIdealSubmonoid I
  let : IsLocalization T A := closedSupportIntersection_isLocalization D I hI
  apply Ring.krullDimLE_of_isLocalization_maximal
    (fun (Q : Ideal A) _ => Localization.AtPrime Q)
  intro Q hQ
  obtain ⟨hM, hIM⟩ := closedSupportIntersection_maximal_under D I hI Q
  let M : MaximalSpectrum D := ⟨Q.under D, hM⟩
  let S := Localization.subalgebra.ofField K M.asIdeal.primeCompl
    M.asIdeal.primeCompl_le_nonZeroDivisors
  let : Algebra D (sourceMaximalStalk D M) := inferInstanceAs (Algebra D S)
  let : IsLocalization.AtPrime (sourceMaximalStalk D M) M.asIdeal :=
    inferInstanceAs (IsLocalization.AtPrime S M.asIdeal)
  have hle := Ring.krullDimLE_iff.mp (hdim M hIM)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M.asIdeal] at hle
  apply Ring.krullDimLE_iff.mpr
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q, ← IsLocalization.height_under T Q]
  exact hle

/-- Corresponding maximal stalks are equal as literal subrings of K. -/
theorem closedSupportIntersection_stalk_eq
    (D : Subring K) [IsFractionRing D K] (I : Ideal D) (hI : I ≠ ⊤)
    (Q : MaximalSpectrum (closedSupportIntersection D I)) :
    sourceMaximalStalk (closedSupportIntersection D I) Q =
      sourceMaximalStalk D ⟨Q.asIdeal.under D,
        (closedSupportIntersection_maximal_under D I hI Q.asIdeal).1⟩ := by
  let A := closedSupportIntersection D I
  let T := oneAddIdealSubmonoid I
  let M : MaximalSpectrum D := ⟨Q.asIdeal.under D,
    (closedSupportIntersection_maximal_under D I hI Q.asIdeal).1⟩
  let S := sourceMaximalStalk A Q
  let S' := Localization.subalgebra.ofField K Q.asIdeal.primeCompl
    Q.asIdeal.primeCompl_le_nonZeroDivisors
  let : IsLocalization T A := closedSupportIntersection_isLocalization D I hI
  let : Algebra A S := inferInstanceAs (Algebra A S')
  let : IsLocalization.AtPrime S Q.asIdeal := inferInstanceAs (IsLocalization.AtPrime S' Q.asIdeal)
  have hDS : D ≤ S := (le_closedSupportIntersection D I).trans (le_sourceMaximalStalk A Q)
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

/-- The actual intersection ideal of a set of original maximal ideals. -/
def closedSupportIdeal {R : Type*} [CommRing R] (places : Set (MaximalSpectrum R)) : Ideal R :=
  ⨅ M : places, M.val.asIdeal

/-- A nonempty set of maximal ideals has a proper intersection ideal. -/
theorem closedSupportIdeal_ne_top {R : Type*} [CommRing R]
    (places : Set (MaximalSpectrum R)) (hne : places.Nonempty) :
    closedSupportIdeal places ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hne
  have hle : closedSupportIdeal places ≤ M.asIdeal := iInf_le (fun Q : places => Q.val.asIdeal) ⟨M, hM⟩
  intro he
  exact M.isMaximal.ne_top (top_le_iff.mp (he ▸ hle))

/-- For an actual closed maximal set, its intersection ideal cuts out exactly
that same set, without any finite-support hypothesis. -/
theorem closedSupportIdeal_le_iff_of_isClosed {R : Type*} [CommRing R]
    (places : Set (MaximalSpectrum R)) (hclosed : IsClosed places) (M : MaximalSpectrum R) :
    closedSupportIdeal places ≤ M.asIdeal ↔ M ∈ places := by
  obtain ⟨Z, hZ, hpre⟩ := isClosed_induced_iff.mp hclosed
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
  have hmem (Q : MaximalSpectrum R) : Q ∈ places ↔ J ≤ Q.asIdeal := by
    rw [← hpre, hJ]
    rfl
  constructor
  · intro hIM
    apply (hmem M).mpr
    exact (le_iInf fun Q : places => (hmem Q.val).mp Q.property).trans hIM
  · intro hM
    exact iInf_le (fun Q : places => Q.val.asIdeal) ⟨M, hM⟩

/-- The literal intersection over an arbitrary specified set of source stalks. -/
def sourceStalkIntersection (D : Subring K) [IsFractionRing D K]
    (places : Set (MaximalSpectrum D)) : Subring K :=
  ⨅ M : places, sourceMaximalStalk D M.val

@[simp] theorem mem_sourceStalkIntersection
    (D : Subring K) [IsFractionRing D K] (places : Set (MaximalSpectrum D)) (z : K) :
    z ∈ sourceStalkIntersection D places ↔
      ∀ M : MaximalSpectrum D, M ∈ places → z ∈ sourceMaximalStalk D M := by
  simp only [sourceStalkIntersection, Subring.mem_iInf, Subtype.forall]

theorem le_sourceStalkIntersection
    (D : Subring K) [IsFractionRing D K] (places : Set (MaximalSpectrum D)) :
    D ≤ sourceStalkIntersection D places := by
  intro z hz
  exact (mem_sourceStalkIntersection D places z).mpr fun M _ => le_sourceMaximalStalk D M hz

instance sourceStalkIntersection_algebra
    (D : Subring K) [IsFractionRing D K] (places : Set (MaximalSpectrum D)) :
    Algebra D (sourceStalkIntersection D places) :=
  (Subring.inclusion (le_sourceStalkIntersection D places)).toAlgebra

instance sourceStalkIntersection_fractionRing
    (D : Subring K) [IsFractionRing D K] (places : Set (MaximalSpectrum D)) :
    IsFractionRing (sourceStalkIntersection D places) K :=
  isFractionRing_of_subring_le D _ (le_sourceStalkIntersection D places)

/-- The closed-set intersection is literally the previously constructed
ideal-support localization, with the original indexing set recovered. -/
theorem sourceStalkIntersection_eq_closedSupportIntersection
    (D : Subring K) [IsFractionRing D K] (places : Set (MaximalSpectrum D))
    (hclosed : IsClosed places) :
    sourceStalkIntersection D places = closedSupportIntersection D (closedSupportIdeal places) := by
  ext z
  simp only [mem_sourceStalkIntersection, mem_closedSupportIntersection,
    closedSupportIdeal_le_iff_of_isClosed places hclosed]

/-- Every original element lying in the closed support belongs to the
Jacobson radical of the actual stalk intersection. -/
theorem sourceStalkIntersection_mem_jacobson_of_support
    (D : Subring K) [IsFractionRing D K] (places : Set (MaximalSpectrum D))
    (hclosed : IsClosed places) (hne : places.Nonempty)
    (x : D) (hx : ∀ M ∈ places, x ∈ M.asIdeal) :
    (⟨(x : K), le_sourceStalkIntersection D places x.property⟩ : sourceStalkIntersection D places) ∈
      Ideal.jacobson (⊥ : Ideal (sourceStalkIntersection D places)) := by
  have he := sourceStalkIntersection_eq_closedSupportIntersection D places hclosed
  have hJac := closedSupportIntersection_mem_jacobson_of_support D (closedSupportIdeal places)
    (closedSupportIdeal_ne_top places hne) x
    (fun M hM => hx M ((closedSupportIdeal_le_iff_of_isClosed places hclosed M).mp hM))
  have htransport {A B : Subring K} (h : A = B) (a : A)
      (ha : Subring.inclusion h.le a ∈ Ideal.jacobson (⊥ : Ideal B)) :
      a ∈ Ideal.jacobson (⊥ : Ideal A) := by
    subst B
    exact ha
  exact htransport he ⟨(x : K), le_sourceStalkIntersection D places x.property⟩ hJac

/-- Dimension at most one of the actual selected original stalks gives the
same dimension bound for an arbitrary closed nonempty stalk intersection. -/
theorem sourceStalkIntersection_krullDimLE_one
    (D : Subring K) [IsFractionRing D K] (places : Set (MaximalSpectrum D))
    (hclosed : IsClosed places) (hne : places.Nonempty)
    (hdim : ∀ M ∈ places, Ring.KrullDimLE 1 (sourceMaximalStalk D M)) :
    Ring.KrullDimLE 1 (sourceStalkIntersection D places) := by
  rw [sourceStalkIntersection_eq_closedSupportIntersection D places hclosed]
  exact closedSupportIntersection_krullDimLE_one D (closedSupportIdeal places)
    (closedSupportIdeal_ne_top places hne)
    (fun M hM => hdim M ((closedSupportIdeal_le_iff_of_isClosed places hclosed M).mp hM))

/-- Exact source support identifies the arbitrary-set intersection with the
principal common-support intersection used by UCALL. -/
theorem sourceStalkIntersection_eq_commonSupportIntersection
    (D : Subring K) [IsFractionRing D K] (places : Set (MaximalSpectrum D)) (g : D)
    (hsupport : ∀ M : MaximalSpectrum D, M ∈ places ↔ g ∈ M.asIdeal) :
    sourceStalkIntersection D places = commonSupportIntersection D g := by
  ext z
  simp only [mem_sourceStalkIntersection, mem_commonSupportIntersection, hsupport]

/-- Every maximal ideal of the set-indexed closed-support intersection
contracts to exactly an original maximal ideal in the specified set. -/
theorem sourceStalkIntersection_maximal_under
    (D : Subring K) [IsFractionRing D K] (places : Set (MaximalSpectrum D))
    (hclosed : IsClosed places) (hne : places.Nonempty)
    (Q : Ideal (sourceStalkIntersection D places)) [Q.IsMaximal] :
    ∃ M : MaximalSpectrum D, M ∈ places ∧ Q.under D = M.asIdeal := by
  have htransport (A : Subring K) (hDA : D ≤ A)
      (he : A = closedSupportIntersection D (closedSupportIdeal places))
      (P : Ideal A) (hP : P.IsMaximal) :
      ∃ M : MaximalSpectrum D, M ∈ places ∧
        P.comap (Subring.inclusion hDA) = M.asIdeal := by
    subst A
    let : P.IsMaximal := hP
    obtain ⟨hmax, hle⟩ := closedSupportIntersection_maximal_under D (closedSupportIdeal places)
      (closedSupportIdeal_ne_top places hne) P
    exact ⟨⟨P.under D, hmax⟩,
      (closedSupportIdeal_le_iff_of_isClosed places hclosed _).mp hle, rfl⟩
  exact htransport _ (le_sourceStalkIntersection D places)
    (sourceStalkIntersection_eq_closedSupportIntersection D places hclosed) Q inferInstance

end HereditaryAtomicity.DVRBase
