import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIntrinsic

/-! # Restriction of the signed ordinary pole to the final constants -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open scoped WithZero

/-- The normalized sizes commute with change of constants. Thus the single
absolute Newton side gives the signed valuation data in the final-constant
chart even when its arithmetic residue polynomials split after base change. -/
theorem restricted_pole_data {A B G C : Type*} [CommRing A] [CommRing B] [CommRing G]
    [CommRing C] [Algebra A B] [Algebra G C]
    (a : A →+* G) (c : B →+* C) (ha : Function.Injective a) (hc : Function.Injective c)
    (comm : ∀ z : A, c (algebraMap A B z) = algebraMap G C (a z))
    (sizeA : A → ℝ) (sizeB : B → ℝ) (sizeG : G → ℝ) (sizeC : C → ℝ)
    (preserveA : ∀ z : A, sizeG (a z) = sizeA z) (preserveB : ∀ z : B, sizeC (c z) = sizeB z)
    (y : B) (H : A) {m n q : ℕ} (v : Valuation C ℤᵐ⁰) (γ : ℝ) (hγ : 0 < γ)
    (faithful : ∀ z : C, z ≠ 0 → v z ≠ 0)
    (classes : ∀ z : G, z ≠ 0 → ((v (algebraMap G C z)).log : ZMod (m+n))=0)
    (primitive : IsUnit ((v (c y)).log : ZMod (m+n)))
    (sizes : ∀ z : C, z ≠ 0 → sizeC z = γ*(v z).log)
    (ratio : ((m+n : ℕ) : ℝ)*sizeC (c y) = (q : ℝ)*sizeG (a H)) :
    ∃ (u : Valuation B ℤᵐ⁰) (δ : ℝ), 0 < δ ∧ (∀ z : B, z ≠ 0 → u z ≠ 0) ∧
      (∀ z : A, z ≠ 0 → ((u (algebraMap A B z)).log : ZMod (m+n))=0) ∧
      IsUnit ((u y).log : ZMod (m+n)) ∧
      (∀ z : B, z ≠ 0 → sizeB z = δ*(u z).log) ∧
      ((m+n : ℕ) : ℝ)*sizeB y = (q : ℝ)*sizeA H := by
  refine ⟨v.comap c,γ,hγ,fun z hz => faithful _ ((map_ne_zero_iff c hc).mpr hz),?_,primitive,?_,?_⟩
  · intro z hz
    change ((v (c (algebraMap A B z))).log : ZMod (m+n))=0
    rw [comm]
    exact classes _ ((map_ne_zero_iff a ha).mpr hz)
  · intro z hz
    exact (preserveB z).symm.trans (sizes _ ((map_ne_zero_iff c hc).mpr hz))
  · simpa only [preserveB,preserveA] using ratio

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
