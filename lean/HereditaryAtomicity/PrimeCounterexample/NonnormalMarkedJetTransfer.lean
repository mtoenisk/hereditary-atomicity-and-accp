import HereditaryAtomicity.PrimeCounterexample.NonnormalTangentRecovery
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorPartialNormalization

/-! # Transporting the simultaneous jets to the marked normalization -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial CommonDivisorCover
open scoped Polynomial

local instance pointKerPrime {A κ : Type*} [CommRing A] [Field κ] (f : A →+* κ) :
    (RingHom.ker f).IsPrime := RingHom.ker_isPrime f

/-- A uniformizer chosen on the raw affine order, at a point where its
stalk contains the normalization, gives a uniformizer at each normalized
point above it. Units in the same raw stalk remain units. -/
theorem marked_prime_unit_on_normalization {E : Type*} [Field E] (A B : Subring E)
    (i : A≤B) (Q : Ideal B) [Q.IsPrime] (P : Ideal A) [P.IsPrime]
    (hP : P=Q.comap (Subring.inclusion i))
    (hreg : B≤(LocalSubring.ofPrime A P).toSubring) (w b : A)
    (hw : Prime (algebraMap A (Localization.AtPrime P) w))
    (hb : IsUnit (algebraMap A (Localization.AtPrime P) b)) :
    Prime (algebraMap B (Localization.AtPrime Q) (Subring.inclusion i w)) ∧
    IsUnit (algebraMap B (Localization.AtPrime Q) (Subring.inclusion i b)) := by
  let U := (LocalSubring.ofPrime A P).toSubring
  let V := (LocalSubring.ofPrime B Q).toSubring
  have h : U=V := stalk_eq_of_clearing i Q P hP (fun x hx => (mem_stalk_iff A P).mp (hreg hx))
  let e := RingEquiv.subringCongr h
  let f := ((LocalSubring.ofPrimeEquiv A P).toRingEquiv.trans e).trans
    (LocalSubring.ofPrimeEquiv B Q).symm.toRingEquiv
  have hf (a : A) : f (algebraMap A (Localization.AtPrime P) a)=
      algebraMap B (Localization.AtPrime Q) (Subring.inclusion i a) := by
    apply (LocalSubring.ofPrimeEquiv B Q).injective
    change (LocalSubring.ofPrimeEquiv B Q) ((LocalSubring.ofPrimeEquiv B Q).symm
      (e ((LocalSubring.ofPrimeEquiv A P) (algebraMap A (Localization.AtPrime P) a))))=_
    rw [AlgEquiv.apply_symm_apply,AlgEquiv.commutes,AlgEquiv.commutes]
    rfl
  exact ⟨hf w ▸ (MulEquiv.prime_iff f).mpr hw,hf b ▸ hb.map f⟩

/-- Read the simultaneous raw jet as pointwise residue and cotangent
data on the normalization. This form deals with nonrational marked
points through their actual geometric residue homomorphism. -/
theorem geometric_jet_of_marked_stalk {E κ : Type*} [Field E] [Field κ]
    (A B : Subring E) (i : A≤B) (φ : B →+* κ) (P : Ideal A) [P.IsPrime]
    (hP : P=(RingHom.ker φ).comap (Subring.inclusion i))
    (hreg : B≤(LocalSubring.ofPrime A P).toSubring) (w b : A)
    (hw : Prime (algebraMap A (Localization.AtPrime P) w))
    (hb : IsUnit (algebraMap A (Localization.AtPrime P) b))
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker φ))] :
    φ (Subring.inclusion i w)=0 ∧ φ (Subring.inclusion i b)≠0 ∧
    Subring.inclusion i w ∉ (RingHom.ker φ)^2 := by
  let Q := RingHom.ker φ
  let : Q.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨hw',hb'⟩ := marked_prime_unit_on_normalization A B i Q P hP hreg w b hw hb
  exact ⟨(IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mp hw'.not_isUnit,
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q _).mp hb',
    not_mem_square_of_prime_local_image Q _ hw'⟩

/-- The weighted-coordinate derivative is nonzero at every marked point
on the new pure normalization. A single list of raw jets supplies the
hypotheses simultaneously even for nonrational residue points. -/
theorem pure_slot_noncritical_at_all_marked_points {k Ω : Type*} [Field k] [PerfectField k] [Field Ω]
    [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] [PerfectRing Ω p]
    (F : IntermediateField k Ω) (d : ℕ) (hc : ∀ c : k, c^(p^d)=c)
    [Algebra.FormallySmooth k (normalizedInField F)]
    (w b z : normalizedInField F)
    (U : normalizedInField (F.comap (constantFixingFrobenius p d hc)))
    (hU : (U:Ω)^(p^d)=(b:Ω)*(w:Ω))
    (hjet : ∀ α : normalizedInField F →ₐ[k] AlgebraicClosure k, α z=0 →
      α w=0 ∧ α b≠0 ∧ w ∉ (RingHom.ker α.toRingHom)^2)
    (β : normalizedInField (F.comap (constantFixingFrobenius p d hc)) →ₐ[k] AlgebraicClosure k)
    (hz : β ((pureNormalizationFrobeniusEquiv p F d hc).symm z)=0) :
    ¬ OrdinaryPresentation.CriticalAt β U := by
  let e := pureNormalizationFrobeniusEquiv p F d hc
  let α := β.comp e.symm.toAlgHom
  obtain ⟨hw,hb,hs⟩ := hjet α hz
  have hn := weighted_pure_slot_not_critical p F d hc U w b hU α hw hb hs
  have He : α.comp e.toAlgHom=β := by ext x; exact congrArg β (e.symm_apply_apply x)
  exact He ▸ hn

/-- The literal old seed tests the same marked zero after taking full
roots: its Frobenius inverse has zero residue exactly when it does.
For the actual weighted root the multiplier under Frobenius is b^Q. -/
theorem pure_slot_noncritical_over_literal_seed {k Ω : Type*} [Field k] [PerfectField k] [Field Ω]
    [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] [PerfectRing Ω p]
    (F : IntermediateField k Ω) (d : ℕ) (hc : ∀ c : k, c^(p^d)=c)
    [Algebra.FormallySmooth k (normalizedInField F)] (w b z : normalizedInField F)
    (U Z : normalizedInField (F.comap (constantFixingFrobenius p d hc)))
    (hZ : (Z:Ω)=(z:Ω)) (hU : (U:Ω)^(p^d)=(b:Ω)^(p^d)*(w:Ω))
    (jet : ∀ α : normalizedInField F →ₐ[k] AlgebraicClosure k, α z=0 →
      α w=0 ∧ α b≠0 ∧ w ∉ (RingHom.ker α.toRingHom)^2)
    (β : normalizedInField (F.comap (constantFixingFrobenius p d hc)) →ₐ[k] AlgebraicClosure k)
    (hβ : β Z=0) : ¬ OrdinaryPresentation.CriticalAt β U := by
  let e := pureNormalizationFrobeniusEquiv p F d hc
  have hpow : (e.symm z)^(p^d)=Z := Subtype.ext (by
    change (e (e.symm z):Ω)=(Z:Ω)
    rw [e.apply_symm_apply,hZ])
  have zero : β (e.symm z)=0 := by
    by_contra hn
    exact (pow_ne_zero (p^d) hn) (by rw [← map_pow,hpow,hβ])
  exact pure_slot_noncritical_at_all_marked_points p F d hc w (b^(p^d)) z U hU (fun α hz => by
    obtain ⟨hw,hb,hq⟩ := jet α hz
    exact ⟨hw,(map_pow α b _).trans_ne (pow_ne_zero _ hb),hq⟩) β zero

end HereditaryAtomicity.PrimeCounterexample
