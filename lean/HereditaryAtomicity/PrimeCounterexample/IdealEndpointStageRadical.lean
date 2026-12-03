import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion
import HereditaryAtomicity.AdditiveLengthCriteria

/-! # Radicality and properness of the evolving endpoint ideals

The protected pullback of the original ideal is a nonzero principal
multiple of each current ideal. Cancelling that factor preserves
radicality without a Noetherian or dimension hypothesis.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival

variable {D : Type*} [CommRing D] [IsDomain D]

theorem radical_of_principal_multiple {u : D} (hu : u ≠ 0) (J : Ideal D)
    (h : (Ideal.span {u} * J).IsRadical) : J.IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  have hux : u*x ∈ Ideal.span {u} * J := by
    apply h
    refine ⟨n+1,Ideal.mem_span_singleton_mul.mpr ⟨(u^n*x)*x^n,J.mul_mem_left _ hn,?_⟩⟩
    rw [mul_pow, pow_succ, pow_succ]
    ring
  obtain ⟨c,hc,he⟩ := Ideal.mem_span_singleton_mul.mp hux
  exact mul_left_cancel₀ hu he ▸ hc

/-- The old seed ideal at a finite stage has a nonzero prefix factor times
the current ideal. -/
theorem stage_principal_multiple {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (U : ℕ →o Subalgebra R K) (J : ∀ i, Ideal (U i)) (y : ∀ i, U (i+1))
    (hy : ∀ i, y i ≠ 0)
    (hstep : ∀ i, (J i).map (Subalgebra.inclusion (U.monotone (Nat.le_succ i))).toRingHom =
      Ideal.span {y i} * J (i+1)) (i : ℕ) :
    ∃ u : U i, u ≠ 0 ∧ (J 0).map (Subalgebra.inclusion (U.monotone (Nat.zero_le i))).toRingHom =
      Ideal.span {u} * J i := by
  induction i with
  | zero =>
    refine ⟨1,one_ne_zero,?_⟩
    change (J 0).map (RingHom.id (U 0)) = _
    simp
  | succ i ih =>
    obtain ⟨u,hu,he⟩ := ih
    let inc := (Subalgebra.inclusion (U.monotone (Nat.le_succ i))).toRingHom
    refine ⟨inc u*y i,mul_ne_zero ((map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hu) (hy i),?_⟩
    change (J 0).map (inc.comp (Subalgebra.inclusion (U.monotone (Nat.zero_le i))).toRingHom) = _
    rw [← Ideal.map_map, he, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
      show (J i).map inc = _ from hstep i, ← mul_assoc, Ideal.span_singleton_mul_span_singleton]

theorem radical_at_stage {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (U : ℕ →o Subalgebra R K) (J : ∀ i, Ideal (U i)) (y : ∀ i, U (i+1))
    (hy : ∀ i, y i ≠ 0)
    (hstep : ∀ i, (J i).map (Subalgebra.inclusion (U.monotone (Nat.le_succ i))).toRingHom =
      Ideal.span {y i} * J (i+1)) (i : ℕ)
    (hred : ((J 0).map (Subalgebra.inclusion (U.monotone (Nat.zero_le i))).toRingHom).IsRadical) :
    (J i).IsRadical := by
  obtain ⟨u,hu,h⟩ := stage_principal_multiple U J y hy hstep i
  exact radical_of_principal_multiple hu _ (h ▸ hred)

theorem proper_of_ideal_floor (L : NonnegativeAdditiveLength D) (J : Ideal D)
    (h : ∀ x ∈ J, x ≠ 0 → 0 < L.degree x) : J ≠ ⊤ := by
  intro he
  exact (h 1 (by simp [he]) one_ne_zero).ne' L.map_one

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival
