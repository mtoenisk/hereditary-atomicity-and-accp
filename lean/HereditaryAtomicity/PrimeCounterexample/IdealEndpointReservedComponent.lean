import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNormalizedComponent
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricTests
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceCharts

/-! # The marked arithmetic polynomial at a prime over the final constants

The finite probes and their conjugates are fixed on the old arithmetic stage.
The selected roots are reserved there. The resulting tests below apply to
the polynomial with its actual selected cubic on the final tensor component.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction

open CharTwoCounterexample Polynomial Algebra IntermediateField IdealEndpointFibreDegrees
  IdealEndpointGeometricLabel IdealEndpointTaggedSpecialization IdealEndpointGluing
  OrdinaryPresentation MixedConstantChoice MixedSpecialization
open scoped TensorProduct

variable {k A Ω : Type*} [Field k] [Finite k] [CommRing A] [Nontrivial A] [Algebra k A] [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]

set_option maxHeartbeats 1000000 in
/-- The registered marked sheets protect any prime over the final constants whose
contracted divisor supplied all the finite conjugate probes. -/
theorem residueTests_after_constant_union (L : Labels A Ω) (K : IntermediateField k Ω)
    [FiniteDimensional k K] (c : Parameters K) {m n q : ℕ} (hn : 6 < n)
    (hslots : ∀ j ∈ L.slots, j < n) (hm : (m : k) ≠ 0)
    (hsel : ∀ u : L.points, let G := markedSheet L K c m n q u
      Irreducible G ∧ ∀ r : Ω, aeval r G = 0 → r ∈ reserve L K c m n)
    (C : ℕ → IntermediateField K Ω) (hC : Monotone C) (h₀ : C 0 = ⊥)
    (hstep : ∀ j, let d := relativeDegree (hC (Nat.le_succ j))
      d.Prime ∧ d ∉ (Module.finrank K (reserve L K c m n)).primeFactors) :
    let Λ := (⨆ j, C j : IntermediateField K Ω)
    ∀ (Q : Ideal (Λ ⊗[k] A)) [Q.IsPrime] (U : ClosedProbe (oldPrime Q) L.e),
      U.points k Ω ⊆ L.points →
      let t := (Algebra.TensorProduct.includeRight : A →ₐ[k] Λ ⊗[k] A).toRingHom
      let G := MixedOrdinary.taggedTail (fun j : L.slots => t (L.tags j)) Subtype.val
        c.1 c.2.1 c.2.2.1 c.2.2.2
      ResidueTests (algebraMap (Λ ⊗[k] A) Q.ResidueField) (t L.e) (t L.w) G m n q := by
  classical
  intro Λ Q hQ U hreq
  have : IsScalarTower k Λ Ω := IsScalarTower.of_algebraMap_eq (R := k) (S := Λ) (A := Ω) fun _ => rfl
  have : Algebra.IsAlgebraic k Λ := Algebra.IsAlgebraic.tower_bot_of_injective (A := Ω) (algebraMap Λ Ω).injective
  have : Algebra.IsAlgebraic Λ Ω := Algebra.IsAlgebraic.tower_top (K := k) Λ
  let B := Λ ⊗[k] A
  let t := (Algebra.TensorProduct.includeRight : A →ₐ[k] B).toRingHom
  let G := MixedOrdinary.taggedTail (fun j : L.slots => t (L.tags j)) Subtype.val c.1 c.2.1 c.2.2.1 c.2.2.2
  let c' : Fin 4 → K := ![c.1,c.2.1,c.2.2.1,c.2.2.2]
  have hG : G.natDegree < n := MixedIncidence.taggedTail_natDegree_lt _ _ c' hn (fun j => hslots j j.property)
  obtain ⟨ρ,s,hs₁,hs₂,tests⟩ := exists_point_on_component (Ω := Ω) Q L.e U
  let u : L.points := ⟨ρ.toRingHom.comp U.quotient,hreq (U.mem_points ρ)⟩
  let T := coords L K {u.val}
  let E := IntermediateField.adjoin Λ (Set.range ρ : Set Ω)
  let J := reserve L K c m n
  have : FiniteDimensional K J := finite_reserve L K c m n
  have hTJ : T ≤ J := by
    apply le_trans _ (show coords L K L.points ≤ J from le_sup_left)
    apply IntermediateField.adjoin.mono
    intro x hx
    obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp hx
    obtain rfl := Finset.mem_singleton.mp hv
    exact Finset.mem_biUnion.mpr ⟨u.val,u.property,hx⟩
  have hE : IntermediateField.adjoin Λ (T : Set Ω) = E := by
    change IntermediateField.adjoin Λ (coords L K {ρ.toRingHom.comp U.quotient} : Set Ω) = _
    rw [U.coords_eq ρ L K,IntermediateField.adjoin_adjoin_right]
  let e := IntermediateField.equivOfEq hE
  let φ := e.toRingHom.comp (labelInclusion T Λ)
  let v := point L K u.val
  have hv (a : A) : φ (v a) = s (t a) := Subtype.ext (hs₂ a).symm
  have hc (b : K) : φ (algebraMap K T b) = s (algebraMap K B b) := by
    change _ = s ((algebraMap K Λ b) ⊗ₜ[k] (1:A))
    rw [hs₁]
    rfl
  have hT : (MixedOrdinary.taggedTail (fun j : L.slots => v (L.tags j)) Subtype.val
      (algebraMap K T c.1) (algebraMap K T c.2.1) (algebraMap K T c.2.2.1) (algebraMap K T c.2.2.2)).natDegree < n :=
    MixedIncidence.taggedTail_natDegree_lt _ _ (fun i => algebraMap K T (c' i)) hn (fun j => hslots j j.property)
  let G₀ := markedSheet L K c m n q u
  have mono : G₀.Monic := by
    change (protectedPolynomial (v L.e) (v L.e) (v L.w) _ m n q).Monic
    by_cases h : v L.e = 0
    · simpa only [protectedPolynomial,ite_eq_left h] using
        endpointZeroPolynomial_monic (v L.w) _ hT
    · simpa only [protectedPolynomial,ite_eq_right h] using
        monic_eliminant (v L.e) (v L.w) _ (m := m) (q := q) hT
  obtain ⟨hirr,hroots⟩ := hsel u
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_aeval_eq_zero Ω G₀ (degree_pos_of_irreducible hirr).ne'
  have hpre := (irreducible_after_constants J T hTJ (hroots r hr) mono hirr hr C hC h₀ hstep).2
  have hpost : Irreducible (G₀.map φ) := by
    change Irreducible (G₀.map (e.toRingHom.comp (labelInclusion T Λ)))
    rw [← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (f := Polynomial.mapEquiv e.toRingEquiv)).mpr hpre
  rw [show G₀.map φ = protectedPolynomial (s (t L.e)) (s (t L.e)) (s (t L.w)) (G.map s) m n q from
    map_markedSheet_at_probe L K c m n q u t s φ hv hc] at hpost
  have hmE : (m : E) ≠ 0 := by
    rw [← map_natCast (algebraMap k E) m]
    exact (_root_.map_ne_zero (algebraMap k E)).mpr hm
  exact tests (t L.w) G (by omega) hG hmE hpost

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorFraction
