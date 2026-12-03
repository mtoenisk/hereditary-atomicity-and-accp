import HereditaryAtomicity.CharTwoCounterexample.SmallDivisor
import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Descent of small divisors through the affine stages

For an ordinary cover, the affine divisor is evaluated from its power-basis
polynomial. Removing its coordinate power leaves a polynomial with nonzero
constant term. Reduction at the closed points above the fixed divisor and the
degree formula force this polynomial to be constant.
-/

open Polynomial IsDedekindDomain
open scoped Polynomial BigOperators WithZero

namespace HereditaryAtomicity.CharTwoCounterexample.SmallDivisorDescent

noncomputable section

/-- An integral cofactor of two old elements, with nonzero denominator, comes
from the old normal domain, even when the extension is not birational. -/
theorem integral_cofactor_mem_range {A B : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    {b f : A} {c : B} (hb : b ≠ 0) (hc : IsIntegral A c)
    (hf : algebraMap A B f = algebraMap A B b * c) :
    ∃ d : A, algebraMap A B d = c ∧ f = b * d := by
  let K := FractionRing A
  let L := FractionRing B
  let i := (algebraMap B L).comp (algebraMap A B)
  have hi : Function.Injective i :=
    (IsFractionRing.injective B L).comp (FaithfulSMul.algebraMap_injective A B)
  let σ : K →ₐ[A] L :=
    { IsFractionRing.lift hi with commutes' := IsFractionRing.lift_algebraMap hi }
  let z := algebraMap A K f / algebraMap A K b
  have hz : σ z = algebraMap B L c := by
    change σ (_ / _) = _
    rw [map_div₀, σ.commutes, σ.commutes]
    apply (div_eq_iff (show algebraMap A L b ≠ 0 from (map_ne_zero_iff i hi).mpr hb)).mpr
    change algebraMap B L (algebraMap A B f) = _ * algebraMap B L (algebraMap A B b)
    rw [hf, map_mul, mul_comm]
  have hzint : IsIntegral A z := by
    apply (isIntegral_algHom_iff σ σ.injective).mp
    rw [hz]
    exact hc.map (IsScalarTower.toAlgHom A B L)
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hzint
  have hdc : algebraMap A B d = c := by
    apply IsFractionRing.injective B L
    change algebraMap A L d = _
    rw [← σ.commutes d, hd, hz]
  exact ⟨d, hdc, (FaithfulSMul.algebraMap_injective A B) (by rw [map_mul, hdc, ← hf])⟩

/-- Divisibility between old elements descends along an injective integral
extension of domains when the base is integrally closed. -/
theorem dvd_of_dvd_in_integral_extension {A B : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] {b f : A} (h : algebraMap A B b ∣ algebraMap A B f) :
    b ∣ f := by
  obtain ⟨c, hc⟩ := h
  by_cases hb : b = 0
  · subst b
    apply zero_dvd_iff.mpr
    apply FaithfulSMul.algebraMap_injective A B
    simpa only [map_zero, zero_mul] using hc
  · obtain ⟨d, _, hd⟩ := integral_cofactor_mem_range hb (Algebra.IsIntegral.isIntegral c) hc
    exact ⟨d, hd⟩

/-- At a factorization step the pole gap puts a small divisor in the old
ring. Normality then places its cofactor there as well. The size function
only occurs in the supplied step estimate. -/
theorem descend_small_divisor_of_gap {A B Γ : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] [LT Γ] (size : B → Γ) (cut : Γ)
    (hgap : ∀ x, size x < cut → x ∈ (algebraMap A B).range)
    {g : B} {f : A} (hg : size g < cut) (hgf : g ∣ algebraMap A B f) :
    ∃ b : A, algebraMap A B b = g ∧ b ∣ f := by
  obtain ⟨b, rfl⟩ := hgap g hg
  exact ⟨b, rfl, dvd_of_dvd_in_integral_extension hgf⟩

/-- Clear a locally primitive polynomial over the old Dedekind domain at a
closed point. The denominator is a unit at the point, so the normalized
polynomial retains nonzero reduction over its actual residue field. -/
theorem exists_cleared_content {A : Type*} [CommRing A] [IsDedekindDomain A]
    (P : HeightOneSpectrum A) (p : A[X]) (hp : p ≠ 0) :
    ∃ (b s : A) (u : A[X]), b ≠ 0 ∧ s ∉ P.asIdeal ∧ C s * p = C b * u ∧
      u.map (algebraMap A P.asIdeal.ResidueField) ≠ 0 := by
  classical
  let I := P.asIdeal
  let V := Localization.AtPrime I
  let φ := algebraMap A V
  let ρ := IsLocalRing.residue V
  let : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A P.ne_bot V
  have hφ : Function.Injective φ := IsLocalization.injective V I.primeCompl_le_nonZeroDivisors
  have hpm : p.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨m, q, hpq, hqr⟩ := exists_content_normalization π hπ hpm
  obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj I.primeCompl (π ^ m)
  change π ^ m * φ (d : A) = φ b at hbd
  have hφd : φ (d : A) ≠ 0 := (IsLocalization.map_units V d).ne_zero
  have hb : b ≠ 0 := fun h => (mul_ne_zero (pow_ne_zero _ hπ.ne_zero) hφd)
    (hbd.trans (h ▸ φ.map_zero))
  let u := IsLocalization.integerNormalization I.primeCompl q
  obtain ⟨s, hs, hu⟩ := IsLocalization.integerNormalization_spec I.primeCompl q
  have hu' : u.map φ = C (φ s) * q := by
    rw [hu, ← Polynomial.smul_eq_C_mul, IsScalarTower.algebraMap_smul]
  have hs' : s ∉ I := hs
  refine ⟨b, (d : A) * s, u, hb, I.primeCompl.mul_mem d.property hs, ?_, ?_⟩
  · apply (map_injective φ hφ)
    simp only [Polynomial.map_mul, map_C, hpq, hu', _root_.map_mul, ← hbd, C_pow]
    ring
  · intro hz
    have hres : ρ.comp φ = algebraMap A I.ResidueField :=
      (IsScalarTower.algebraMap_eq A V I.ResidueField).symm
    have hus : (u.map φ).map ρ = 0 := by
      rw [Polynomial.map_map, hres]
      exact hz
    rw [hu', Polynomial.map_mul, map_C] at hus
    have hsρ : ρ (φ s) ≠ 0 := by
      change (ρ.comp φ) s ≠ 0
      rw [hres, ne_eq, Ideal.algebraMap_residueField_eq_zero]
      exact hs'
    exact mul_ne_zero (C_ne_zero.mpr hsρ) hqr hus


variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]

/-- Multiplicity of a nonzero affine function at a finite place. -/
def ord {R : Type*} [CommRing R] [IsDedekindDomain R] (P : HeightOneSpectrum R) (x : R) : ℤ :=
  -WithZero.log (P.intValuation x)

private theorem ord_nonneg {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) : 0 ≤ ord P x := by
  unfold ord
  have h := (WithZero.log_le_log (P.intValuation_ne_zero _ hx) one_ne_zero).mpr (P.intValuation_le_one x)
  simpa using h

private theorem ord_mul {R : Type*} [CommRing R] [IsDedekindDomain R] (P : HeightOneSpectrum R)
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : ord P (x*y) = ord P x + ord P y := by
  simp only [ord, map_mul, WithZero.log_mul (P.intValuation_ne_zero _ hx) (P.intValuation_ne_zero _ hy)]
  ring

private theorem ord_eq_zero_iff {R : Type*} [CommRing R] [IsDedekindDomain R] (P : HeightOneSpectrum R)
    {x : R} (hx : x ≠ 0) : ord P x = 0 ↔ x ∉ P.asIdeal := by
  rw [ord, neg_eq_zero, ← HeightOneSpectrum.intValuation_eq_one_iff]
  constructor
  · intro h
    simpa only [WithZero.exp_log (P.intValuation_ne_zero _ hx), WithZero.exp_zero]
      using congrArg WithZero.exp h
  · intro h
    simp [h]

variable [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

/-- The height-one prime in the new ring corresponding to a closed point of
the fibre of the old finite place. -/
abbrev above (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) : HeightOneSpectrum B :=
  ⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver P.ne_bot Q.property⟩

private noncomputable abbrev residueAlgebra (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) :
    Algebra P.asIdeal.ResidueField Q.val.ResidueField :=
  (Ideal.ResidueField.map P.asIdeal Q.val (algebraMap A B) (Q.val.over_def P.asIdeal)).toAlgebra

local instance (P : HeightOneSpectrum A) (Q : P.asIdeal.primesOver B) :
    Algebra P.asIdeal.ResidueField Q.val.ResidueField := residueAlgebra P Q

/-- The sum of orders in a closed fibre with the arithmetic residue degrees. -/
def fibreOrder (P : HeightOneSpectrum A) (x : B) : ℤ :=
  ∑ Q : P.asIdeal.primesOver B, (Q.val.inertiaDeg A : ℤ) * ord (above P Q) x

/-- Residue and ramification conditions at every lift of one protected point. -/
structure Protected (P : HeightOneSpectrum A) (t : B) (M : ℕ) : Prop where
  unramified : ∀ (Q : P.asIdeal.primesOver B) (a : A), a ≠ 0 →
    ord (above P Q) (algebraMap A B a) = ord P a
  totalDegree : ∑ Q : P.asIdeal.primesOver B, Q.val.inertiaDeg A = M
  residueDegree : ∀ (Q : P.asIdeal.primesOver B), algebraMap B Q.val.ResidueField t ≠ 0 →
    M - 1 ≤ (minpoly P.asIdeal.ResidueField (algebraMap B Q.val.ResidueField t)).natDegree
  degreeAtZero : ∀ (Q : P.asIdeal.primesOver B), algebraMap B Q.val.ResidueField t = 0 →
    Q.val.inertiaDeg A = 1
  uniqueZero : ∀ Q Q' : P.asIdeal.primesOver B, algebraMap B Q.val.ResidueField t = 0 →
    algebraMap B Q'.val.ResidueField t = 0 → Q = Q'

/-- Unramifiedness on a protected fibre and the power basis give its total
residue degree even when the individual lifts are not rational. -/
theorem sum_inertiaDeg_of_unramified (P : HeightOneSpectrum A) (pb : PowerBasis A B)
    (he : ∀ Q : P.asIdeal.primesOver B, Q.val.ramificationIdx A = 1) :
    ∑ Q : P.asIdeal.primesOver B, Q.val.inertiaDeg A = pb.dim := by
  let : Module.Free A B := Module.Free.of_basis pb.basis
  simpa only [he, one_mul, pb.finrank] using Ideal.sum_ramification_inertia_eq_finrank P.asIdeal B

private theorem ord_cleared {R : Type*} [CommRing R] [IsDedekindDomain R] (P : HeightOneSpectrum R)
    {s b x u : R} (hs : s ∉ P.asIdeal) (hb : b ≠ 0) (hx : x ≠ 0)
    (h : s*x = b*u) : ord P x = ord P b + ord P u := by
  have hs0 : s ≠ 0 := fun h => hs (h ▸ P.asIdeal.zero_mem)
  have hu : u ≠ 0 := fun hu => (mul_ne_zero hs0 hx) (h.trans (by simp [hu]))
  have heq := congrArg (ord P) h
  rwa [ord_mul P hs0 hx, ord_mul P hb hu, (ord_eq_zero_iff P hs0).mpr hs, zero_add] at heq

/-- A common denominator outside the old point preserves the polynomial over its
residue field. This computes the content bounds, the exact order on nonzero
sheets, and the possible excess on the unique coordinate-zero sheet. -/
theorem protected_fibre_bounds (P : HeightOneSpectrum A) (t : B) (M R : ℕ)
    (hP : Protected P t M) (p : A[X]) (hc : p.coeff 0 ≠ 0) (hdeg : p.natDegree < M - 1)
    (b s : A) (u : A[X]) (hb : b ≠ 0) (hs : s ∉ P.asIdeal)
    (hclear : C s * p = C b * u)
    (hu : u.map (algebraMap A P.asIdeal.ResidueField) ≠ 0)
    (hf : p.eval₂ (algebraMap A B) t ≠ 0)
    (hbound : ∀ Q : P.asIdeal.primesOver B, ord (above P Q) (p.eval₂ (algebraMap A B) t) ≤ R) :
    (∀ j ∈ p.support, ord P b ≤ ord P (p.coeff j)) ∧
    ord P b * M ≤ fibreOrder P (p.eval₂ (algebraMap A B) t) ∧
    fibreOrder P (p.eval₂ (algebraMap A B) t) ≤
      ord P b * M + R * (ord P (p.coeff 0) - ord P b) := by
  classical
  let ι := algebraMap A B
  have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective A B
  have hs0 : s ≠ 0 := fun h => hs (h ▸ P.asIdeal.zero_mem)
  have hcj (j : ℕ) : s * p.coeff j = b * u.coeff j := by
    simpa only [coeff_C_mul] using congrArg (fun l => coeff l j) hclear
  have hval (j : ℕ) (hj : p.coeff j ≠ 0) := ord_cleared P hs hb hj (hcj j)
  have hune (j : ℕ) (hj : p.coeff j ≠ 0) : u.coeff j ≠ 0 := by
    intro hz
    exact (mul_ne_zero hs0 hj) ((hcj j).trans (by simp [hz]))
  have hmin (j : ℕ) (hj : j ∈ p.support) : ord P b ≤ ord P (p.coeff j) := by
    have hj' := mem_support_iff.mp hj
    rw [hval j hj']
    exact le_add_of_nonneg_right (ord_nonneg P (hune j hj'))
  have hdu : u.natDegree = p.natDegree := by
    simpa only [natDegree_C_mul hs0, natDegree_C_mul hb] using (congrArg natDegree hclear).symm
  have hev : ι s * p.eval₂ ι t = ι b * u.eval₂ ι t := by
    simpa only [eval₂_mul, eval₂_C] using congrArg (fun l => eval₂ ι t l) hclear
  have hue : u.eval₂ ι t ≠ 0 := by
    intro hz
    exact (mul_ne_zero ((map_ne_zero_iff ι hinj).mpr hs0) hf) (hev.trans (by simp [hz]))
  have heq (Q : P.asIdeal.primesOver B) :
      ord (above P Q) (p.eval₂ ι t) = ord P b + ord (above P Q) (u.eval₂ ι t) := by
    have hsQ : ι s ∉ (above P Q).asIdeal := mt (Q.val.mem_of_liesOver P.asIdeal s).mpr hs
    rw [ord_cleared (above P Q) hsQ ((map_ne_zero_iff ι hinj).mpr hb) hf hev, hP.unramified Q b hb]
  let ū := u.map (algebraMap A P.asIdeal.ResidueField)
  have hres (Q : P.asIdeal.primesOver B)
      (hn : aeval (algebraMap B Q.val.ResidueField t) ū ≠ 0) :
      ord (above P Q) (p.eval₂ ι t) = ord P b := by
    rw [heq, add_eq_left, ord_eq_zero_iff _ hue, ← HeightOneSpectrum.intValuation_eq_one_iff]
    exact intValuation_normalized_eval_eq_one (above P Q) ι (algebraMap A P.asIdeal.ResidueField)
      (by ext y; exact (Ideal.ResidueField.map_algebraMap P.asIdeal Q.val ι (Q.val.over_def P.asIdeal) y).symm)
      u t hn
  have hconst (he : ord P (p.coeff 0) = ord P b) : ū.coeff 0 ≠ 0 := by
    have hz : ord P (u.coeff 0) = 0 := by linarith only [hval 0 hc, he]
    simpa only [ū, coeff_map, ne_eq, Ideal.algebraMap_residueField_eq_zero]
      using (ord_eq_zero_iff P (hune 0 hc)).mp hz
  have hloc := fibre_order_sum_bounds (fun Q : P.asIdeal.primesOver B => Q.val.ResidueField)
    (fun Q => algebraMap B Q.val.ResidueField t) ū hu (fun Q => Q.val.inertiaDeg A)
    (fun Q => ord (above P Q) (p.eval₂ ι t)) M R (ord P b) (ord P (p.coeff 0))
    (ord_nonneg P hb) (hmin 0 (mem_support_iff.mpr hc)) hP.totalDegree
    (fun Q => (heq Q) ▸ le_add_of_nonneg_right (ord_nonneg _ hue)) hbound hres
    (fun Q hn => (natDegree_map_le.trans_lt (hdu ▸ hdeg)).trans_le (hP.residueDegree Q hn))
    hP.degreeAtZero hP.uniqueZero hconst
  exact ⟨hmin, by simpa only [fibreOrder, mul_comm (M : ℤ)] using hloc⟩

/-- At one ordinary stage, any suitably small divisor of the fixed protected
element is an old divisor times a bounded power of the coordinate.

The two degree hypotheses express affine zero degrees on the old and new
curves. Only zeros of a divisor of the fixed element must be captured by the
finite list on the new curve. The coefficient orders on the old list can
underestimate the full degree. -/
theorem ordinary_divisor_descent {K : Type*} [Field K] [Algebra B K] [IsFractionRing B K]
    (pb : PowerBasis A B) (v : Valuation K ℤᵐ⁰) (oldPole : A → ℤ)
    (places : Finset (HeightOneSpectrum A)) (degree : HeightOneSpectrum A → ℕ)
    (f : A) (hf : f ≠ 0) (R : ℕ) (hRM : R < pb.dim)
    (hscale : ∀ z ≠ 0, WithZero.log (v (algebraMap B K (algebraMap A B z))) = oldPole z * pb.dim)
    (haffine : ∀ z ≠ 0, 0 ≤ oldPole z)
    (ht : pb.gen ≠ 0) (htunit : ¬IsUnit pb.gen)
    (hpole : 0 < WithZero.log (v (algebraMap B K pb.gen)))
    (hcoprime : IsUnit ((WithZero.log (v (algebraMap B K pb.gen)) : ℤ) : ZMod pb.dim))
    (hprotect : ∀ P ∈ places, Protected P pb.gen pb.dim)
    (horder : ∀ Q : HeightOneSpectrum B, ord Q (algebraMap A B f) ≤ R)
    (hold : ∀ z : A, z ≠ 0 → weightedPlaceOrder places degree (fun P => ord P z) ≤ oldPole z)
    (hnew : ∀ x : B, x ≠ 0 → x ∣ algebraMap A B f →
      weightedPlaceOrder places degree (fun P => fibreOrder P x) = WithZero.log (v (algebraMap B K x)))
    (g : B) (hg : g ∣ algebraMap A B f)
    (hcut : WithZero.log (v (algebraMap B K g)) <
      ((pb.dim - 1 : ℕ) : ℤ) * WithZero.log (v (algebraMap B K pb.gen))) :
    ∃ (b : A) (a : ℕ), b ∣ f ∧ a ≤ R ∧ g = algebraMap A B b * pb.gen ^ a := by
  classical
  let ι := algebraMap A B
  let φ := (algebraMap B K).comp ι
  have hi : Function.Injective ι := FaithfulSMul.algebraMap_injective A B
  have hk := IsFractionRing.injective B K
  have hfB := (map_ne_zero_iff ι hi).mpr hf
  have hg0 := ne_zero_of_dvd_ne_zero hfB hg
  obtain ⟨p, hpdeg, hgp⟩ := pb.exists_eq_aeval g
  change g = p.eval₂ ι pb.gen at hgp
  have hp0 : p ≠ 0 := fun hz => hg0 (by simpa [hz] using hgp)
  have eval_map (q : A[X]) :
      algebraMap B K (q.eval₂ ι pb.gen) = q.eval₂ φ (algebraMap B K pb.gen) := hom_eval₂ ..
  obtain ⟨_, a, q, hpq, hc, hqdeg, _⟩ := exists_ordinary_cofactor_of_pole_lt
    φ (hk.comp hi) v (algebraMap B K pb.gen) ((map_ne_zero_iff _ hk).mpr ht) pb.dim oldPole
    hscale hcoprime hpole haffine p hp0 hpdeg (by rwa [← eval_map, ← hgp])
  let x := q.eval₂ ι pb.gen
  have hxg : g = pb.gen ^ a * x := by rw [hgp, hpq]; simp [x]
  have hxdiv : x ∣ ι f := (dvd_of_mul_left_dvd (hxg ▸ hg))
  have hx0 : x ≠ 0 := ne_zero_of_dvd_ne_zero hfB hxdiv
  have hqn : q ≠ 0 := fun hz => hc (by simp [hz])
  choose b s u hb hs hclear hu using fun P : HeightOneSpectrum A => exists_cleared_content P q hqn
  have estimates (P) (hP : P ∈ places) := protected_fibre_bounds P pb.gen pb.dim R
    (hprotect P hP) q hc hqdeg (b P) (s P) (u P) (hb P) (hs P) (hclear P) (hu P) hx0
    (fun Q => (order_le_of_dvd (above P Q) hfB hxdiv).trans (horder _))
  have hxdegree := hnew x hx0 hxdiv
  have hqConst := eq_C_of_local_norm_bounds places degree q hc pb.dim R hRM
    (WithZero.log (v (algebraMap B K pb.gen))) hpole (fun P => ord P (b P)) (fun P => fibreOrder P x)
    (fun j P => ord P (q.coeff j)) oldPole
    (fun j hj P hP => (estimates P hP).1 j hj) (fun j hj => hold _ (mem_support_iff.mp hj))
    (fun j hj => by
      rw [hxdegree, show x = q.eval₂ ι pb.gen from rfl, eval_map]
      exact term_pole_le_eval_pole φ (hk.comp hi) v _ ((map_ne_zero_iff _ hk).mpr ht)
        pb.dim oldPole hscale hcoprime q (hqdeg.trans_le (Nat.sub_le _ _)) hj)
    (fun P hP => (estimates P hP).2.1) (fun P hP => (estimates P hP).2.2)
  have hxold : x = ι (q.coeff 0) := by change q.eval₂ ι pb.gen = _; conv_lhs => rw [hqConst]; simp
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal (Ideal.span {pb.gen}) (by simpa using htunit)
  have htI : pb.gen ∈ I := hle (Ideal.subset_span (by simp))
  let Q : HeightOneSpectrum B := ⟨I, hI.isPrime, fun h => ht (by simpa [h] using htI)⟩
  have htdvd : pb.gen ^ a ∣ ι f := dvd_of_mul_right_dvd (hxg ▸ hg)
  have ha := (coordinate_exponent_le_order Q hfB ht htI htdvd).trans (horder Q)
  refine ⟨q.coeff 0, a, dvd_of_dvd_in_integral_extension (B := B) (hxold ▸ hxdiv), by exact_mod_cast ha, ?_⟩
  rw [hxg, hxold, mul_comm]

end

section Interleaved

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

/-- The element fixed at the cutoff, viewed in any later affine stage. -/
abbrev cutoffInStage (A : ℕ →o Subalgebra k K) (f : A 0) (n : ℕ) : A n :=
  Subalgebra.inclusion (A.monotone (Nat.zero_le n)) f

/-- A nonnegative pole size additive on nonzero stage products is monotone
on the divisors of every fixed nonzero element. -/
theorem size_le_of_stage_dvd (A : ℕ →o Subalgebra k K) (size : K → ℝ)
    (hadd : ∀ i (x y : A i), x ≠ 0 → y ≠ 0 →
      size ((x : K) * y) = size x + size y)
    (hpos : ∀ i (x : A i), x ≠ 0 → 0 ≤ size x) (n : ℕ)
    (x y : A n) (hy : y ≠ 0) (hxy : x ∣ y) : size x ≤ size y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz := right_ne_zero_of_mul hy
  change size x ≤ size ((x : K) * z)
  rw [hadd n x z (left_ne_zero_of_mul hy) hz]
  exact le_add_of_nonneg_right (hpos n z hz)

/-- The two one-step results used when descending a divisor of the fixed `f`.
Step `i` ends at stage `i + 1`. Repair steps retain all elements of size below one
and reflect divisibility of old elements. -/
structure InterleavedDivisorSteps (A : ℕ →o Subalgebra k K) (f : A 0)
    (ordinary : ℕ → Prop) (t : ∀ i, A (i + 1)) (size : K → ℝ) (R : ℕ) : Prop where
  size_le_of_dvd : ∀ i (x y : A i), y ≠ 0 → x ∣ y → size x ≤ size y
  ordinary_descends : ∀ i, ordinary i → ∀ g : A (i + 1),
    g ∣ cutoffInStage A f (i + 1) → size g < 1 → ∃ (b : A i) (a : ℕ),
      b ∣ cutoffInStage A f i ∧ a ≤ R ∧ (g : K) = b * (t i : K) ^ a
  repair_mem : ∀ i, ¬ordinary i → ∀ g : A (i + 1), size g < 1 → (g : K) ∈ A i
  repair_reflects : ∀ i, ¬ordinary i → ∀ b : A i,
    Subalgebra.inclusion (A.monotone (Nat.le_succ i)) b ∣ cutoffInStage A f (i + 1) →
    b ∣ cutoffInStage A f i

/-- Divisibility reflection at a factorization step follows from relative
integrality and normality of the old affine ring inside its fraction field. -/
theorem dvd_of_integral_inclusion {U V : Subalgebra k K} (h : U ≤ V)
    [IsIntegrallyClosed U] (hint : (Subalgebra.inclusion h).toRingHom.IsIntegral)
    {b x : U} (hd : Subalgebra.inclusion h b ∣ Subalgebra.inclusion h x) : b ∣ x := by
  let : Algebra U V := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let : FaithfulSMul U V := (faithfulSMul_iff_algebraMap_injective U V).mpr
    (fun _ _ he => Subtype.ext (congrArg (fun z : V => (z : K)) he))
  let : Algebra.IsIntegral U V := ⟨hint⟩
  exact dvd_of_dvd_in_integral_extension (B := V) hd

/-- Reindex at the cutoff chosen for the zero divisor of a given element. -/
def afterCutoff (A : ℕ →o Subalgebra k K) (c : ℕ) : ℕ →o Subalgebra k K :=
  ⟨fun n => A (c + n), fun _ _ h => A.monotone (Nat.add_le_add_left h c)⟩

/-- Removing the finite prefix does not alter the actual ambient union. -/
theorem ring_afterCutoff (A : ℕ →o Subalgebra k K) (c : ℕ) :
    StageUnion.ring (afterCutoff A c) = StageUnion.ring A := by
  ext x
  simp only [StageUnion.mem_ring]
  constructor
  · rintro ⟨n, hx⟩
    exact ⟨c + n, hx⟩
  · rintro ⟨n, hx⟩
    exact ⟨n, A.monotone (Nat.le_add_left n c) hx⟩

variable {A : ℕ →o Subalgebra k K} {f : A 0} {ordinary : ℕ → Prop}
  {t : ∀ i, A (i + 1)} {size : K → ℝ} {R : ℕ}

/-- Descend a divisor lying at stage `n` all the way to the cutoff. The
support consists only of ordinary steps with positive, bounded exponents.
The positive-size condition need not survive descent to a constant. -/
theorem InterleavedDivisorSteps.stage_divisor_form
    (steps : InterleavedDivisorSteps A f ordinary t size R) (hf : f ≠ 0)
    (n : ℕ) (g : A n) (hg : g ∣ cutoffInStage A f n) (hs : size g < 1) :
    ∃ (b : A 0) (s : Finset ℕ) (a : ℕ → ℕ), b ∣ f ∧ size b ≤ size g ∧
      (∀ i ∈ s, i < n ∧ ordinary i ∧ 0 < a i ∧ a i ≤ R) ∧
      (g : K) = b * ∏ i ∈ s, (t i : K) ^ a i := by
  classical
  induction n with
  | zero => exact ⟨g, ∅, 0, hg, le_rfl, by simp, by simp⟩
  | succ n ih =>
    have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (fun h => hf (Subtype.ext (congrArg (fun x : A (n+1) => (x : K)) h))) hg
    have hstep : ∃ (b : A n) (e : ℕ), b ∣ cutoffInStage A f n ∧ e ≤ R ∧
        (e ≠ 0 → ordinary n) ∧ (g : K) = b * (t n : K) ^ e := by
      by_cases ho : ordinary n
      · obtain ⟨b, e, hb, he, hge⟩ := steps.ordinary_descends n ho g hg hs
        exact ⟨b, e, hb, he, fun _ => ho, hge⟩
      · let b : A n := ⟨g, steps.repair_mem n ho g hs⟩
        exact ⟨b, 0, steps.repair_reflects n ho b hg, Nat.zero_le _, (fun h => (h rfl).elim), by simp [b]⟩
    obtain ⟨b, e, hb, he, hordinary, hgb⟩ := hstep
    let b' : A (n + 1) := Subalgebra.inclusion (A.monotone (Nat.le_succ n)) b
    have hd : b' ∣ g := ⟨(t n) ^ e, Subtype.ext hgb⟩
    have hbs : size b ≤ size g := steps.size_le_of_dvd _ b' g hg0 hd
    obtain ⟨b₀, s, a, h0, h0size, ha, hform⟩ := ih b hb (hbs.trans_lt hs)
    by_cases he0 : e = 0
    · refine ⟨b₀, s, a, h0, h0size.trans hbs, ?_, ?_⟩
      · intro i hi
        exact ⟨(ha i hi).1.trans (Nat.lt_succ_self _), (ha i hi).2⟩
      · simpa [he0, hform] using hgb
    · have hns : n ∉ s := fun hn => (Nat.lt_irrefl _) (ha n hn).1
      let a' := Function.update a n e
      refine ⟨b₀, insert n s, a', h0, h0size.trans hbs, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨Nat.lt_succ_self _, hordinary he0,
            by simpa [a'] using Nat.pos_of_ne_zero he0, by simpa [a'] using he⟩
        · have hin := (ha i hi).1.ne
          simpa [a', hin] using And.intro ((ha i hi).1.trans (Nat.lt_succ_self n)) (ha i hi).2
      · rw [hgb, hform, Finset.prod_insert hns]
        have hsame : (∏ i ∈ s, (t i : K) ^ a' i) = ∏ i ∈ s, (t i : K) ^ a i :=
          Finset.prod_congr rfl fun i hi => by simp [a', (ha i hi).1.ne]
        rw [hsame]
        simp [a', mul_left_comm, mul_comm]

/-- A cofactor and its divisor in the entire union occur at a common finite
stage. Thus the finite-step descent gives the same normal form in the union,
with intrinsic divisibility by the old factor at the cutoff. -/
theorem InterleavedDivisorSteps.union_divisor_form
    (steps : InterleavedDivisorSteps A f ordinary t size R) (hf : f ≠ 0)
    (g : StageUnion.ring A) (hg : g ∣ StageUnion.inclusion A 0 f) (hs : size g < 1) :
    ∃ (b : A 0) (s : Finset ℕ) (a : ℕ → ℕ), b ∣ f ∧ size b ≤ size g ∧
      (∀ i ∈ s, ordinary i ∧ 0 < a i ∧ a i ≤ R) ∧
      (g : K) = b * ∏ i ∈ s, (t i : K) ^ a i := by
  obtain ⟨n, x, y, hx, hxy⟩ := StageUnion.exists_stage_of_dvd A hg
  have hxeq : (x : K) = g := congrArg Subtype.val hx
  have hd : x ∣ cutoffInStage A f n := ⟨y, Subtype.ext (congrArg (fun x : StageUnion.ring A => (x : K)) hxy.symm)⟩
  obtain ⟨b, s, a, hb, hle, hsup, hres⟩ := steps.stage_divisor_form hf n x hd (hxeq ▸ hs)
  exact ⟨b, s, a, hb, hle.trans_eq (congrArg size hxeq), fun i hi => (hsup i hi).2,
    hxeq.symm.trans hres⟩

end Interleaved
end HereditaryAtomicity.CharTwoCounterexample.SmallDivisorDescent
