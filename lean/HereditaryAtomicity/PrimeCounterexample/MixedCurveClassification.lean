import HereditaryAtomicity.PrimeCounterexample.MixedEndpointConclusion
import HereditaryAtomicity.PrimeCounterexample.NormalCurveSubrings
import HereditaryAtomicity.PrimeCounterexample.CurveFrobeniusImages

/-! # The normal subrings of a one-dimensional mixed endpoint example -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedEndpoints

open HereditaryAtomicity.CharP Factorization
open scoped MixedPrimeAlgebra

/-- In dimension one every normal subring is weak-ACCP. Those failing ACCP
are exactly the Frobenius images, each with a unique exponent. -/
theorem Conclusion.normal_curve_subrings {p : ℕ} [Fact p.Prime]
    {D : Type} [CommRing D] [IsDomain D] [CharP D p] [IsIntegrallyClosed D]
    {e : ℕ → D} (h : Conclusion p 1 D e) (S : Subring D) [IsIntegrallyClosed S] :
    IsWeakACCP S ∧ (¬ WfDvdMonoid S ↔ ∃! b : ℕ, S = (iterateFrobenius D p b).range) := by
  have lt (i : ℕ) : (Ideal.span {e i} : Ideal D) < Ideal.span {e (i+1)} :=
    h.chain (Nat.lt_succ_self i)
  have hn : e 1 ≠ 0 := by
    intro hz
    have hh := lt 0
    change (Ideal.span {e 0} : Ideal D) < Ideal.span {e 1} at hh
    rw [hz,Ideal.span_singleton_zero] at hh
    exact (not_lt_of_ge bot_le) hh
  have hu : ¬ IsUnit (e 1) := by
    intro hu
    have hh := lt 1
    rw [Ideal.span_singleton_eq_top.mpr hu] at hh
    exact (not_lt_of_ge le_top) hh
  obtain ⟨w,hw,hprod⟩ := h.weakACCP.1 (e 1) hn
  have hwne : w ≠ 0 := fun he => hu (hprod.isUnit_iff.mp (by simp [he]))
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hwne
  have atom := hw a ha
  let : CharP (FractionRing D) p := IsFractionRing.charP_of_isFractionRing D p
  have imperfect : ∃ t : FractionRing D, t ∉ pthPowers (FractionRing D) p := by
    refine ⟨algebraMap D _ a,?_⟩
    rintro ⟨x,hx⟩
    have hp : x^p = algebraMap D _ a := hx
    have hf : algebraMap D _ a ∈ (iterateFrobenius (FractionRing D) p 1).fieldRange :=
      ⟨x,by simpa only [iterateFrobenius_def,pow_one] using hp⟩
    obtain ⟨b,hb⟩ := (mem_frobenius_range_iff_mem_fraction_range p 1 a).mpr hf
    have hbpow : b^p = a := by simpa only [iterateFrobenius_def,pow_one] using hb
    exact (not_irreducible_pow (Fact.out : p.Prime).ne_one) (by rwa [hbpow] : Irreducible (b^p))
  have htr : Algebra.trdeg (ZMod p) (FractionRing D) = 1 := by simpa using h.trdeg
  refine ⟨normal_subring_weakACCP_of_curve_return p htr imperfect h.weakACCP h.powers S,?_,?_⟩
  · intro hbad
    obtain ⟨b,hb⟩ := normal_subring_eq_frobenius_range p htr imperfect S (h.powers S hbad)
    exact ⟨b,hb,fun c hc => (strictAnti_frobenius_ranges (p := p) atom).injective (hc.symm.trans hb)⟩
  · rintro ⟨b,rfl,_⟩ accp
    let f := iterateFrobenius D p b
    let equiv := RingEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ he => iterateFrobenius_inj D p b (congrArg Subtype.val he), f.rangeRestrict_surjective⟩
    exact h.nonACCP (wfDvdMonoid_of_ringEquiv equiv accp)

end HereditaryAtomicity.PrimeCounterexample.MixedEndpoints
