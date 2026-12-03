import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff

/-! # Geometric survival for an invertible marked ideal

The zero set of J is the zero set of H whenever J^ℓ=(H). Radicality
detects ideal membership by geometric points. Ordinary continuation and
ratio-zero branches at those points give an actual divisor floor for
each power of a survivor in the union.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival

open CharTwoCounterexample SmallDivisorDescent StageUnion DivisorCutoff

variable {A k F : Type*} [CommRing A] [Field k] [Field F]

/-- The power equation replaces vanishing of the entire marked ideal by
vanishing of its single power generator. -/
theorem kills_iff_generator_zero (J : Ideal A) {ℓ : ℕ} (hℓ : 0 < ℓ) {H : A}
    (hp : J^ℓ = Ideal.span {H}) (φ : A →+* F) : J ≤ RingHom.ker φ ↔ φ H = 0 := by
  constructor
  · intro hk
    apply hk
    exact (Ideal.pow_le_self hℓ.ne') (hp.symm ▸ (Ideal.subset_span (Set.mem_singleton H)))
  · intro h c hc
    have hmem := Ideal.pow_mem_pow hc ℓ
    rw [hp, Ideal.mem_span_singleton] at hmem
    obtain ⟨d, hd⟩ := hmem
    have he := congrArg φ hd
    rw [map_pow, map_mul, h, zero_mul] at he
    exact (pow_eq_zero_iff hℓ.ne').mp he

/-- Over a finite type algebra, every element outside a radical marked
ideal survives on a geometric point of that ideal. -/
theorem mem_iff_vanishes (J : Ideal A) (hJ : J.IsRadical) [Algebra k A] [Algebra k F]
    [Algebra.FiniteType k A] [IsAlgClosed F] (z : A) :
    z ∈ J ↔ ∀ φ : A →ₐ[k] F, J ≤ RingHom.ker φ.toRingHom → φ z = 0 := by
  constructor
  · exact fun hz φ hφ => hφ hz
  · intro h
    let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    rw [← hJ.radical, J.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro M ⟨hJM, hm⟩
    let : M.IsMaximal := hm
    let : Field (A ⧸ M) := Ideal.Quotient.field M
    let : Module.Finite k (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
    let ι : (A ⧸ M) →ₐ[k] F := IsAlgClosed.lift
    have hker : J ≤ RingHom.ker (ι.comp (Ideal.Quotient.mkₐ k M)).toRingHom := by
      intro a ha
      change ι (Ideal.Quotient.mk M a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJM ha), map_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply ι.injective
    simpa using h _ hker

/-- An integral prepared step admits a point above every old active zero;
the extended marked ideal is killed by every such lift. -/
theorem lift_mapped_ideal [IsAlgClosed F] {B : Type*} [CommRing B] (f : A →+* B)
    (hinj : Function.Injective f) (hint : f.IsIntegral) (J : Ideal A)
    (φ : A →+* F) (hφ : J ≤ RingHom.ker φ) :
    ∃ ψ : B →+* F, ψ.comp f = φ ∧ J.map f ≤ RingHom.ker ψ := by
  obtain ⟨ψ,hψ⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral f hinj hint φ
  refine ⟨ψ,hψ,Ideal.map_le_iff_le_comap.mpr ?_⟩
  intro a ha
  change ψ (f a) = 0
  exact (DFunLike.congr_fun hψ a).trans (hφ ha)

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable (U : ℕ →o Subalgebra R K) (J : ∀ i, Ideal (U i)) (H : ∀ i, U i)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hp : ∀ i, (J i)^ℓ = Ideal.span {H i})

include hℓ hp in
/-- A nonzero value at one active point excludes all late ratios and
gives a positive floor for divisors of the specified power. -/
theorem surviving_power_floor [IsAlgClosed F] (L : NonnegativeAdditiveLength (ring U))
    (size : K → ℝ) (hsize : ∀ g : ring U, L.degree g = size g)
    {c j bound : ℕ} (ordinary : ℕ → Prop) (t : ∀ i, U (i+1)) (f : U c)
    (steps : InterleavedDivisorSteps (afterCutoff U c) f (fun i => ordinary (c+i))
      (fun i => t (c+i)) size bound)
    (hint : ∀ i, (Subalgebra.inclusion (U.monotone (Nat.le_succ i))).toRingHom.IsIntegral)
    (keep : ∀ i (φ : U i →+* F), J i ≤ RingHom.ker φ → ∃ ψ : U (i+1) →+* F,
      ψ.comp (Subalgebra.inclusion (U.monotone (Nat.le_succ i))).toRingHom = φ ∧ J (i+1) ≤ RingHom.ker ψ)
    (zero : ∀ i, ordinary i → ∀ φ : U i →+* F, J i ≤ RingHom.ker φ → ∃ ψ : U (i+1) →+* F,
      ψ.comp (Subalgebra.inclusion (U.monotone (Nat.le_succ i))).toRingHom = φ ∧ ψ (t i) = 0)
    (x : U j) (φ : U j →+* F) (hφ : J j ≤ RingHom.ker φ) (hx : φ x ≠ 0)
    (n : ℕ) (hf : inclusion U c f = (inclusion U j x)^n) {δ : ℝ} (hδ : 0 < δ)
    (hlattice : ∀ v : U (max c j), v ≠ 0 →
      ∃ a : ℤ, L.degree (inclusion U (max c j) v) = δ*a) :
    HasDivisorFloor L ((inclusion U j x)^n) := by
  have hkill (i : ℕ) (g : U i →+* F) := kills_iff_generator_zero (J i) hℓ (hp i) g
  apply surviving_power_hasDivisorFloor L hsize steps H hint _ _ x φ ((hkill j φ).mp hφ) hx n hf hδ hlattice
  · intro i g hg
    obtain ⟨ψ,he,hψ⟩ := keep i g ((hkill i g).mpr hg)
    exact ⟨ψ,he,(hkill (i+1) ψ).mp hψ⟩
  · exact fun i ho g hg => zero i ho g ((hkill i g).mpr hg)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival
