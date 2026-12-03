import HereditaryAtomicity.PrimeCounterexample.InterleavedRegisteredDescent

/-! # Divisibility in the literal image of a signed ordinary order -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

/-- A factor and its cofactor both lift to the signed presentation.
Injectivity therefore reflects divisibility, and descending in the presentation
gives a divisor of the original raw dividend on the actual affine image. -/
theorem ordinary_descent_on_embedded_order {A R Ω : Type*} [CommRing A] [CommRing R] [Field Ω]
    [Algebra A R] [Algebra A Ω] (φ : R →ₐ[A] Ω) (inj : Function.Injective φ) (S : Subring Ω)
    (image : ∀ x : Ω, x∈S ↔ x∈φ.range) (f : A) (y : R) (size : Ω → ℝ)
    (descent : ∀ h : R, h ∣ algebraMap A R f → size (φ h)<1 →
      ∃ (d : A) (a : ℕ), d ∣ f ∧ h=algebraMap A R d * y^a)
    (g u : S) (val : (u:Ω)=algebraMap A Ω f) (dg : g ∣ u) (small : size (g:Ω)<1) :
    ∃ (d : A) (a : ℕ), d ∣ f ∧ (g:Ω)=algebraMap A Ω d*(φ y)^a := by
  obtain ⟨h,hh⟩ := (image _).mp g.property
  change φ h=(g:Ω) at hh
  obtain ⟨v,hv⟩ := dg
  obtain ⟨c,hc⟩ := (image _).mp v.property
  change φ c=(v:Ω) at hc
  have eq : algebraMap A R f=h*c := by
    apply inj
    rw [φ.commutes,map_mul,hh,hc,←val]
    exact congrArg Subtype.val hv
  obtain ⟨d,a,hd,ha⟩ := descent h ⟨c,eq⟩ (hh ▸ small)
  refine ⟨d,a,hd,?_⟩
  rw [←hh,ha,map_mul,φ.commutes,map_pow]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
