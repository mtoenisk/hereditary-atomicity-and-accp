import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceLocus
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Tactic.ComputeDegree

/-!
# Gluing the generic cubic bound over the old smooth locus

A positive-dimensional affine domain has a nonzero cotangent fibre at
every point. On principal opens its original algebra generators still
detect tangent directions. Localizing the tagged equations then transfers
the chart criterion back to the original ordinary algebra.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedIncidence

open scoped TensorProduct Polynomial
open Polynomial MixedOrdinary OrdinaryPresentation

/-- Vanishing of a cotangent fibre would make the local ring essentially
of finite type and formally unramified over the ground field, hence finite
as a vector space. A domain embeds in each of its local rings. -/
theorem nontrivial_cotangent_fibre {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (hinf : ¬ Module.Finite k A) (p : PrimeSpectrum A) :
    Nontrivial (p.asIdeal.ResidueField ⊗[A] KaehlerDifferential k A) := by
  apply (Module.mem_support_iff_nontrivial_residueField_tensorProduct p).mp
  by_contra h
  have hm : p ∈ Algebra.unramifiedLocus k A := by
    rw [Algebra.unramifiedLocus_eq_compl_support]
    exact h
  let L := Localization.AtPrime p.asIdeal
  have : Algebra.FormallyUnramified k L := hm
  have : Module.Finite k L := Algebra.FormallyUnramified.finite_of_free k L
  exact hinf (Module.Finite.of_injective (IsScalarTower.toAlgHom k A L).toLinearMap
    (IsLocalization.injective L p.asIdeal.primeCompl_le_nonZeroDivisors))

/-- Although the original generators need not generate the localized
coordinate ring as an algebra, their differentials still detect every
nonzero tangent direction there. -/
theorem exists_detected_old_tag_on_away {k A ι : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] (t : A) (ht : t ≠ 0) [Algebra.Smooth k (Localization.Away t)]
    (hinf : ¬ Module.Finite k A) (h : ι → A) (hgen : Algebra.adjoin k (Set.range h) = ⊤)
    (p : PrimeSpectrum (Localization.Away t)) :
    ∃ (D : Derivation k (Localization.Away t) (Localization.Away t)) (j : ι),
      D (algebraMap A (Localization.Away t) (h j)) ∉ p.asIdeal := by
  let B := Localization.Away t
  have : IsDomain B := IsLocalization.Away.isDomain B ht
  let i := algebraMap A B
  let φ := algebraMap B p.asIdeal.ResidueField
  have hi := IsLocalization.injective B (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr ht))
  have hf : ¬ Module.Finite k B := fun _ => hinf
    (Module.Finite.of_injective (IsScalarTower.toAlgHom k A B).toLinearMap hi)
  have := nontrivial_cotangent_fibre hf p
  obtain ⟨D,b,hb⟩ := exists_detected_tag_of_cotangent (k := k) (K := p.asIdeal.ResidueField)
    (id : B → B) (by simp)
  refine ⟨D, ?_⟩
  by_contra! hz
  let S : Subalgebra k A := {
    carrier := {a | φ (D (i a)) = 0}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change φ (D (i a)) = 0 at ha
      change φ (D (i b)) = 0 at hb
      change φ (D (i (a+b))) = 0
      simp [ha,hb]
    mul_mem' := by
      intro a b ha hb
      change φ (D (i a)) = 0 at ha
      change φ (D (i b)) = 0 at hb
      change φ (D (i (a*b))) = 0
      simp [D.leibniz, smul_eq_mul, ha,hb]
    algebraMap_mem' := fun a => by
      change φ (D (algebraMap A B (algebraMap k A a))) = 0
      rw [← IsScalarTower.algebraMap_apply]
      simp }
  have hle : Algebra.adjoin k (Set.range h) ≤ S := Algebra.adjoin_le (by
    rintro a ⟨j,rfl⟩
    exact Ideal.algebraMap_residueField_eq_zero.mpr (hz j))
  rw [hgen] at hle
  have hz' (a : A) : φ (D (i a)) = 0 := hle (show a ∈ (⊤ : Subalgebra k A) from trivial)
  obtain ⟨⟨a,z⟩,he⟩ := IsLocalization.surj (.powers t) b
  have hu := (IsLocalization.map_units (S := B) z).map φ
  apply hb
  change φ (D b) = 0
  have hd := congrArg (fun z => φ (D z)) he
  change φ (D (b * i z)) = φ (D (i a)) at hd
  simp [D.leibniz, smul_eq_mul, hz'] at hd
  exact hu.mul_right_inj.mp (by simpa [mul_comm] using hd)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
set_option backward.isDefEq.respectTransparency false in
/-- Points of the ordinary algebra on an old principal open keep their
height and both coordinates. Smoothness at the lifted point descends
through this open immersion. -/
theorem exists_point_on_old_chart {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (t e w : A) (F : A[X]) (m n : ℕ) (Q : PrimeSpectrum (Ring e w F m n))
    (ht : t ∉ Q.asIdeal.under A) :
    let i := algebraMap A (Localization.Away t)
    ∃ U : PrimeSpectrum (Ring (i e) (i w) (F.map i) m n),
      U.asIdeal.height = Q.asIdeal.height ∧
        (endpoint (i e) (i w) (F.map i) m n ∈ U.asIdeal ↔ endpoint e w F m n ∈ Q.asIdeal) ∧
        (ratio (i e) (i w) (F.map i) m n ∈ U.asIdeal ↔ ratio e w F m n ∈ Q.asIdeal) ∧
        (Algebra.IsSmoothAt k U.asIdeal → Algebra.IsSmoothAt k Q.asIdeal) := by
  let R := Ring e w F m n
  let t' := algebraMap A R t
  let B := Localization.Away t
  let L := Localization.Away t'
  let i := algebraMap A B
  let D := Ring (i e) (i w) (F.map i) m n
  let J := IsLocalization.Away.tensorRightEquiv (R := A) (A := B) (r := t) R
  let H := baseChangeEquiv B e w F m n
  let E : L ≃ₐ[k] D := {
    oldOpenEquiv t e w F m n with
    commutes' := fun x => by
      change H (J.symm (algebraMap k L x)) = algebraMap k D x
      rw [IsScalarTower.algebraMap_apply k R L, J.symm.commutes,
        IsScalarTower.algebraMap_apply k B D, ← H.commutes (algebraMap k B x)]
      apply congrArg H
      change (1 : B) ⊗ₜ[A] algebraMap k R x = algebraMap k B x ⊗ₜ[A] (1 : R)
      rw [IsScalarTower.algebraMap_apply k A B, IsScalarTower.algebraMap_apply k A R]
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := B) (B := R) (algebraMap k A x)).symm }
  let P := Q.asIdeal.map (algebraMap R L)
  have hdis := (Ideal.disjoint_powers_iff_notMem_of_isPrime t').mpr ht
  have hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers t') L Q.asIdeal
    Q.isPrime hdis
  have hPQ : P.under R = Q.asIdeal := IsLocalization.under_map_of_isPrime_disjoint
    (.powers t') L Q.isPrime hdis
  let p : PrimeSpectrum L := ⟨P,hP⟩
  let U := PrimeSpectrum.comap E.symm.toRingHom p
  have hE (z : R) : E (algebraMap R L z) = H (1 ⊗ₜ[A] z) := by
    change H (J.symm (algebraMap R L z)) = _
    exact congrArg H (J.symm.commutes z)
  have hcoord (x : R) (y : D) (hy : H (1 ⊗ₜ[A] x) = y) : y ∈ U.asIdeal ↔ x ∈ Q.asIdeal := by
    change E.symm y ∈ P ↔ x ∈ Q.asIdeal
    rw [← hy, ← hE, E.symm_apply_apply]
    change x ∈ P.under R ↔ x ∈ Q.asIdeal
    rw [hPQ]
  refine ⟨U, ?_, hcoord _ _ (baseChangeEquiv_endpoint B e w F m n),
    hcoord _ _ (baseChangeEquiv_ratio B e w F m n), ?_⟩
  · change (P.comap E.symm.toRingEquiv).height = Q.asIdeal.height
    rw [RingEquiv.height_comap, ← IsLocalization.height_under (.powers t') P, hPQ]
  · intro hs
    let EE := IsLocalization.algEquivOfAlgEquiv (M := U.asIdeal.primeCompl) (T := P.primeCompl)
      (Localization.AtPrime U.asIdeal)
      (Localization.AtPrime P) E.symm (E.symm.toRingEquiv.map_primeCompl_comap_eq P)
    have hsm : Algebra.IsSmoothAt k P := (Algebra.FormallySmooth.iff_of_equiv EE).mp hs
    have hp : p ∈ Algebra.smoothLocus k L := hsm
    rw [← Algebra.smoothLocus_comap_of_isLocalization (R := k) (A := R) t'] at hp
    change (PrimeSpectrum.comap (algebraMap R L) p) ∈ Algebra.smoothLocus k R at hp
    rwa [show PrimeSpectrum.comap (algebraMap R L) p = Q from PrimeSpectrum.ext hPQ] at hp

private theorem map_taggedTail {k A B ι : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Fintype ι] (f : A →ₐ[k] B) (h : ι → A)
    (slot : ι → ℕ) (c : Fin 4 → k) :
    (taggedTail h slot (c 0) (c 1) (c 2) (c 3)).map f.toRingHom =
      taggedTail (f ∘ h) slot (c 0) (c 1) (c 2) (c 3) := by
  simp [taggedTail, cubic, Polynomial.map_sum]

/-- Generic codimension-one smoothness on the complement of the
simultaneous zero locus. The old stage itself may be singular in
codimension two and higher. -/
theorem exists_tagged_open_over_old_smooth_locus {k A ι : Type*}
    [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FinitePresentation k A] [Fintype ι]
    (hinf : ¬ Module.Finite k A)
    (hold : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k p.asIdeal)
    (e b : A) (he : e ≠ 0) (N m n : ℕ) (hm : 0 < m) (hmk : (m : k) ≠ 0)
    (h : ι → A) (hgen : Algebra.adjoin k (Set.range h) = ⊤) (slot : ι → ℕ)
    (hslot : Function.Injective slot) (hpos : ∀ j, 0 < slot j)
    (hdeg : ∀ c : Fin 4 → k, (taggedTail h slot (c 0) (c 1) (c 2) (c 3)).natDegree < n) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
      ∀ Q : PrimeSpectrum (Ring e (b^N) F m n), Q.asIdeal.height ≤ 1 →
        (endpoint e (b^N) F m n ∉ Q.asIdeal ∨ ratio e (b^N) F m n ∉ Q.asIdeal) →
          Algebra.IsSmoothAt k Q.asIdeal := by
  classical
  obtain ⟨L,hs,hcover⟩ := exists_finite_smooth_charts hold
  let L' := L.filter (· ≠ 0)
  let F (c : Fin 4 → k) := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
  let Good (i : ↥L') (c : Fin 4 → k) :=
    ∀ Q : PrimeSpectrum (Ring e (b^N) (F c) m n), i.val ∉ Q.asIdeal.under A →
      Q.asIdeal.height ≤ 1 →
      (endpoint e (b^N) (F c) m n ∉ Q.asIdeal ∨ ratio e (b^N) (F c) m n ∉ Q.asIdeal) →
        Algebra.IsSmoothAt k Q.asIdeal
  have good (t : ↥L') : ∃ a : Parameters k, a ≠ 0 ∧ ∀ c, MvPolynomial.eval c a ≠ 0 → Good t c := by
    have ht := (Finset.mem_filter.mp t.property).2
    let B := Localization.Away t.val
    let f := IsScalarTower.toAlgHom k A B
    have : Algebra.Smooth k B := hs t.val (Finset.mem_filter.mp t.property).1
    have : IsDomain B := IsLocalization.Away.isDomain B ht
    have hfi : Function.Injective f := IsLocalization.injective B
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr ht))
    have hmap (c : Fin 4 → k) := map_taggedTail f h slot c
    obtain ⟨a,ha,ho⟩ := exists_tagged_smooth_heightOne_open (f e) (f b)
      (by simpa using hfi.ne he) N m n hm hmk (f ∘ h) slot hslot hpos
      (fun c => (hmap c) ▸ (Polynomial.natDegree_map_le.trans_lt (hdeg c)))
      (fun p _ => exists_detected_old_tag_on_away t.val ht hinf h hgen p)
    refine ⟨a,ha,?_⟩
    intro c hc Q htQ hQ haxis
    obtain ⟨U,hU,hx,hy,hsm⟩ := exists_point_on_old_chart (k := k) t.val e (b^N) (F c) m n Q htQ
    apply hsm
    have ho' := ho c hc
    dsimp only at ho'
    rw [show f b ^ N = f (b^N) from (map_pow f b N).symm, ← hmap c] at ho'
    exact ho' U (hU ▸ hQ) (haxis.imp (fun hn hx' => hn (hx.mp hx'))
      (fun hn hy' => hn (hy.mp hy')))
  obtain ⟨a,ha,ho⟩ := exists_common_cubic_open Good good
  refine ⟨a,ha,?_⟩
  intro c hc
  dsimp only
  intro Q hQ haxis
  have : Module.Free A (Ring e (b^N) (F c) m n) := .of_basis (signedBasis e (b^N) (F c) he hm (hdeg c))
  let p := PrimeSpectrum.comap (algebraMap A _) Q
  obtain ⟨t,htL,htQ⟩ := hcover p (under_height_le_of_goingDown (A := A) 1 Q hQ)
  have ht : t ≠ 0 := fun ht => htQ (ht ▸ p.asIdeal.zero_mem)
  exact ho c hc ⟨t,Finset.mem_filter.mpr ⟨htL,ht⟩⟩ Q htQ hQ haxis

/-- In the mixed construction the old endpoint is the polynomial
coordinate and the transverse equation is a nonzero polynomial in the
retained coordinates. Consequently one nonempty principal parameter
open gives smoothness at every prime of height at most one. -/
theorem exists_smooth_in_codimension_one_cubic {k A B ι : Type*}
    [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FinitePresentation k A]
    [CommRing B] [IsDomain B] [Algebra B[X] A] [Algebra.HasGoingDown B[X] A] [Fintype ι]
    (hinf : ¬ Module.Finite k A)
    (hold : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k p.asIdeal)
    (e b : A) (he : e ≠ 0) (N m n : ℕ) (hm : 0 < m) (hmk : (m : k) ≠ 0)
    (h : ι → A) (hgen : Algebra.adjoin k (Set.range h) = ⊤) (slot : ι → ℕ)
    (hslot : Function.Injective slot) (hpos : ∀ j, 0 < slot j)
    (hdeg : ∀ c : Fin 4 → k, (taggedTail h slot (c 0) (c 1) (c 2) (c 3)).natDegree < n)
    (hX : algebraMap B[X] A X = e)
    (htrans : ∀ c : k, ∃ t : B, t ≠ 0 ∧ algebraMap B[X] A (C t) = b^N - algebraMap k A c) :
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
      ∀ Q : PrimeSpectrum (Ring e (b^N) F m n), Q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k Q.asIdeal := by
  obtain ⟨a,ha,ho⟩ := exists_tagged_open_over_old_smooth_locus hinf hold e b he N m n hm
    hmk h hgen slot hslot hpos hdeg
  refine ⟨a,ha,?_⟩
  intro c hc
  let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
  have : Module.Free A (Ring e (b^N) F m n) := .of_basis (signedBasis e (b^N) F he hm (hdeg c))
  dsimp only
  intro Q hQ
  apply ho c hc Q hQ
  by_contra! hz
  obtain ⟨t,ht,hval⟩ := htrans (c 0)
  have hF₀ : F.coeff 0 = algebraMap k A (c 0) := taggedTail_coeff_zero h slot hpos ..
  have hxy := old_equations_of_axis_zero e (b^N) F hm (Nat.zero_le _ |>.trans_lt (hdeg c))
    Q.asIdeal hz.1 hz.2
  have heQ : algebraMap B[X] A X ∈ Q.asIdeal.under A := hX ▸ hxy.1
  have htQ : algebraMap B[X] A (C t) ∈ Q.asIdeal.under A := by
    rw [hval, ← hF₀]
    exact hxy.2
  have htwo := two_le_height_coordinate_intersection (Q.asIdeal.under A) t ht heQ htQ
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (htwo.trans (under_height_le_of_goingDown (A := A) 1 Q hQ))

/-- The source's placement of the tag slots below the new sheet degree
bounds the lower terms uniformly in the four free constants. -/
theorem taggedTail_natDegree_lt {k A ι : Type*} [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Fintype ι] (h : ι → A) (slot : ι → ℕ) (c : Fin 4 → k)
    {n : ℕ} (hn : 6 < n) (hs : ∀ j, slot j < n) :
    (taggedTail h slot (c 0) (c 1) (c 2) (c 3)).natDegree < n := by
  unfold taggedTail
  apply (natDegree_add_le _ _).trans_lt
  apply max_lt
  · apply (natDegree_add_le _ _).trans_lt
    apply max_lt
    · apply (natDegree_add_le _ _).trans_lt
      simpa using (show max 5 6 < n by omega)
    · have hu : (∑ j, C (h j) * X ^ slot j).natDegree ≤ n-1 :=
        natDegree_sum_le_of_forall_le Finset.univ _ (fun j _ => by
          apply natDegree_mul_le.trans
          rw [natDegree_C, zero_add, natDegree_X_pow]
          have := hs j
          omega)
      omega
  · apply natDegree_map_le.trans_lt
    unfold cubic
    calc
      _ ≤ 3 := by compute_degree
      _ < n := by omega

abbrev Retained (s : ℕ) (k : Type*) [CommRing k] := MvPolynomial (Fin (s+1)) k

/-- On the retained polynomial seed the marked transverse form supplies
the required nonzero coordinate equation for every constant term.
Faithfulness supplies both the nonzero old endpoint and the
positive-dimensionality of the old affine stage. -/
theorem exists_smooth_marked_cubic_open {k A ι : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FinitePresentation k A] [Fintype ι] (s : ℕ)
    [Algebra (Retained s k)[X] A] [FaithfulSMul (Retained s k)[X] A]
    [IsScalarTower k (Retained s k)[X] A] [Algebra.HasGoingDown (Retained s k)[X] A]
    (hold : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k p.asIdeal)
    (θ : k) (N m n : ℕ) (hN : 0 < N) (hm : 0 < m) (hmk : (m : k) ≠ 0) (hn : 6 < n)
    (h : ι → A) (hgen : Algebra.adjoin k (Set.range h) = ⊤) (slot : ι → ℕ)
    (hslot : Function.Injective slot) (hpos : ∀ j, 0 < slot j) (hbound : ∀ j, slot j < n) :
    let i := algebraMap (Retained s k)[X] A
    let e := i X
    let b := i (C (transverse θ (fun j : Fin (s+1) => (MvPolynomial.X j : Retained s k))))
    ∃ a : Parameters k, a ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c a ≠ 0 →
      let F := taggedTail h slot (c 0) (c 1) (c 2) (c 3)
      ∀ Q : PrimeSpectrum (Ring e (b^N) F m n), Q.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k Q.asIdeal := by
  let B := Retained s k
  let i := algebraMap B[X] A
  let b₀ := transverse θ (fun j : Fin (s+1) => (MvPolynomial.X j : B))
  have hi := FaithfulSMul.algebraMap_injective B[X] A
  have hinf : ¬ Module.Finite k A := by
    intro hf
    let ψ := (IsScalarTower.toAlgHom k B[X] A).comp (Polynomial.mapAlgHom (Algebra.ofId k B))
    have hj : Function.Injective ψ := hi.comp (Polynomial.map_injective _ (algebraMap k B).injective)
    have : Module.Finite k k[X] := Module.Finite.of_injective ψ.toLinearMap hj
    exact Polynomial.transcendental_X k (Algebra.IsIntegral.isIntegral _).isAlgebraic
  dsimp only
  have hX₀ : i X ≠ 0 := fun hz => X_ne_zero (hi (show i X = i 0 from hz.trans i.map_zero.symm))
  apply exists_smooth_in_codimension_one_cubic (B := B) hinf hold (i X) (i (C b₀))
    hX₀ N m n hm hmk h hgen slot hslot hpos
    (fun c => taggedTail_natDegree_lt h slot c hn hbound) rfl
  intro c
  refine ⟨b₀^N - MvPolynomial.C c,transverse_polynomial_pow_sub_ne_zero θ c hN,?_⟩
  have hC : i (C (MvPolynomial.C c : B)) = algebraMap k A c :=
    (IsScalarTower.algebraMap_apply k B[X] A c).symm
  change i (C (b₀^N - MvPolynomial.C c)) = i (C b₀)^N - algebraMap k A c
  rw [map_sub, map_sub, map_pow, map_pow, hC]

end HereditaryAtomicity.PrimeCounterexample.MixedIncidence
