import HereditaryAtomicity.PrimeCounterexample.IdealEndpointTaggedSpecialization
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPointTests
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorProbeLifts

/-! # Protected geometric fibres of the actual marked equation

The geometric fibre needs separability and two simple nonvanishing conditions.
Monicity allows all three to be detected at a registered point on the divisor,
even if adjoining the geometric constants splits its arithmetic polynomial.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

open Polynomial OrdinaryPresentation IdealEndpointGluing MixedConstantChoice MixedSpecialization
  IdealEndpointTaggedSpecialization
open scoped Polynomial

theorem generic_separable_protected {A Ω : Type*} [CommRing A] [Nontrivial A] [Field Ω] (P : Ideal A) [P.IsPrime]
    (v : A →+* Ω) (hv : P ≤ RingHom.ker v) (H W : A) (G : A[X]) {m n q : ℕ}
    (hd : G.natDegree < n) (hb : v H = 0 ↔ H ∈ P)
    (hn : v H = 0 → v W - (G.map v).coeff 0 ≠ 0 ∧ (m : Ω) ≠ 0)
    (hs : (protectedPolynomial (v H) (v H) (v W) (G.map v) m n q).Separable) :
    let π := algebraMap A P.ResidueField
    (π H = 0 → π W - (G.map π).coeff 0 ≠ 0 ∧ (m : P.ResidueField) ≠ 0) ∧
      (protectedPolynomial (π H) (π H) (π W) (G.map π) m n q).Separable := by
  classical
  let π := algebraMap A P.ResidueField
  have alive (a : A) (h : v a ≠ 0) : π a ≠ 0 := fun he => h (hv (Ideal.algebraMap_residueField_eq_zero.mp he))
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨hc,hm⟩ := hn (hb.mpr (Ideal.algebraMap_residueField_eq_zero.mp h))
    exact ⟨by simpa [coeff_map] using alive (W - G.coeff 0) (by simpa [coeff_map] using hc),
      by simpa using alive (m : A) (by simpa using hm)⟩
  · change (protectedPolynomial (π H) (π H) (π W) (G.map π) m n q).Separable
    by_cases h : H ∈ P
    · have hz : π H = 0 := Ideal.algebraMap_residueField_eq_zero.mpr h
      have hx := MixedDivisorProbes.generic_separable P v hv
        (endpointZeroPolynomial W G n) (endpointZeroPolynomial_monic W G hd)
        (by simpa [protectedPolynomial,hb.mpr h,endpointZeroPolynomial] using hs)
      simpa [protectedPolynomial,hz,endpointZeroPolynomial] using hx
    · have hz : π H ≠ 0 := fun h₀ => h (Ideal.algebraMap_residueField_eq_zero.mp h₀)
      have hx := MixedDivisorProbes.generic_separable P v hv
        (eliminant H W G m n q) (monic_eliminant H W G hd)
        (by simpa [protectedPolynomial,mt hb.mp h,eliminant] using hs)
      simpa [protectedPolynomial,hz,eliminant] using hx

/-- Polynomial comparison for an evaluation on the actual coefficient-enlarged
ring and any compatible embedding of the registered singleton label field. -/
theorem map_markedSheet_at_probe {A k Ω B E : Type*} [CommRing A] [Field k] [Field Ω]
    [CommRing B] [Field E] [Algebra k Ω] (L : Labels A Ω) (K : IntermediateField k Ω)
    [Algebra K B] (c : Parameters K) (m n q : ℕ) (u : L.points)
    (t : A →+* B) (s : B →+* E) (φ : coords L K {u.val} →+* E)
    (ht : ∀ a, φ (point L K u.val a) = s (t a))
    (hc : ∀ b : K, φ (algebraMap K (coords L K {u.val}) b) = s (algebraMap K B b)) :
    (markedSheet L K c m n q u).map φ =
      protectedPolynomial (s (t L.e)) (s (t L.e)) (s (t L.w))
        ((MixedOrdinary.taggedTail (fun j : L.slots => t (L.tags j)) Subtype.val
          c.1 c.2.1 c.2.2.1 c.2.2.2).map s) m n q := by
  unfold markedSheet
  simp only [map_protectedPolynomial,ht]
  simp [MixedOrdinary.taggedTail,MixedOrdinary.cubic,Polynomial.map_sum,ht,hc]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees
