import HereditaryAtomicity.PrimeCounterexample.CurveScheduleSeed
import HereditaryAtomicity.PrimeCounterexample.BalancedWildGeometricGap
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! # The balanced successor of a scheduled normal affine curve -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open HereditaryAtomicity.CharTwoCounterexample

/-- A reduced nonzero divisor on a Dedekind affine curve has reduced
pullback in an étale cover. Its finite set of prime factors consists of
pairwise comaximal closed points, each with reduced pullback. -/
theorem radical_map_of_unramified_curve {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [Algebra A B] [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B]
    {I : Ideal A} (hI : I.IsRadical) (hne : I ≠ ⊥) :
    (I.map (algebraMap A B)).IsRadical := by
  classical
  let M := I.finite_minimalPrimes_of_isNoetherianRing A
  let s := M.toFinset
  have hmax {P : Ideal A} (hP : P ∈ s) : P.IsMaximal := by
    have h : P ∈ I.minimalPrimes := M.mem_toFinset.mp hP
    exact h.isPrime.isMaximal (fun hz => hne (le_bot_iff.mp (hz ▸ h.1.2)))
  have hcop : (s : Set (Ideal A)).Pairwise (fun P Q => IsCoprime P Q) := by
    intro P hP Q hQ hPQ
    exact Ideal.isCoprime_iff_sup_eq.mpr ((hmax hP).coprime_of_ne (hmax hQ) hPQ)
  let F := Ideal.mapHom (algebraMap A B)
  have hcop' : (s : Set (Ideal A)).Pairwise (fun P Q => IsCoprime (F P) (F Q)) :=
    fun _ hP _ hQ hPQ => (hcop hP hQ hPQ).map F
  have hprod : I = ∏ P ∈ s, P := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop]
    rw [← hI.radical, ← I.sInf_minimalPrimes, ← M.coe_toFinset, sInf_eq_iInf]
    rfl
  change (F I).IsRadical
  rw [hprod, map_prod, Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop']
  apply Ideal.isRadical_iInf
  intro P
  apply Ideal.isRadical_iInf
  intro hP
  let := hmax hP
  exact Algebra.FormallyUnramified.isRadical_map_isMaximal A B P

/-- In a finite normal affine stage the old fraction field contributes
exactly the old affine ring to the new normalization. -/
theorem old_scalar_mem_iff {A K E : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E] (x : K) :
    algebraMap K E x ∈ integralClosure A E ↔ ∃ a : A, algebraMap A K a = x := by
  change IsIntegral A (algebraMap K E x) ↔ _
  rw [isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff]

variable {p : ℕ} [Fact p.Prime]

/-- The balanced coordinates specialize to opposite unit/zero pairs at
every geometric zero of the scheduled endpoint. -/
theorem balanced_request_lifts (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (a : S.Request) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {Ω : Type*} [Field Ω] (φ : S.ring →+* Ω) (he : φ S.endpoint = 0) :
    ∃ left right : FactorCover.Ring a.val m n →+* Ω,
      left.comp (algebraMap S.ring _) = φ ∧ right.comp (algebraMap S.ring _) = φ ∧
      left (FactorCover.B a.val m n) = 1 ∧ left (FactorCover.C a.val m n) = 0 ∧
      right (FactorCover.B a.val m n) = 0 ∧ right (FactorCover.C a.val m n) = 1 := by
  obtain ⟨z, hz⟩ := a.property.1
  exact BalancedCover.zero_fibre_lifts φ (by rw [hz, map_mul, he, zero_mul]) hm hn

/-- A full-degree balanced branch gives the embedded successor of the
scheduled stage in the common separable closure. The equivalence with its
normalization tracks all affine elements, including both children. -/
theorem exists_balanced_successor {R Ω : Type*} [CommRing R] [Nontrivial R] [Ring.DimensionLEOne R]
    [IsNoetherianRing R] [Field Ω] [Algebra R Ω] [CharP Ω p] (S : Stage R Ω p)
    (a : S.Request) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmp : ¬ p ∣ m) (hsum : p ∣ m+n)
    (hrad : (Ideal.span {S.endpoint}).IsRadical)
    {K E : Type*} [Field K] [Algebra S.ring K] [IsFractionRing S.ring K]
    [Algebra K Ω] [IsScalarTower S.ring K Ω]
    [Field E] [Algebra K E] [Algebra S.ring E]
    [IsScalarTower S.ring K E] (j : E →ₐ[K] Ω)
    (σ : FactorCover.Ring (algebraMap S.ring K a.val) m n ≃ₐ[K] E) :
    ∃ T : Stage R Ω p, S.Split T (a.val : Ω) ∧
      ∃ (ι : FactorCover.Ring a.val m n ≃ₐ[R] T.ring)
        (e : FactorCover.Ring a.val m n ≃ₐ[S.ring] integralClosure S.ring E),
        (∀ x : FactorCover.Ring a.val m n, (ι x : Ω) = j (e x : E)) ∧
        (∀ r : S.ring, (ι (algebraMap S.ring _ r) : Ω) = r) ∧
        (Ideal.span {T.endpoint}).IsRadical ∧ Algebra.Etale S.ring (FactorCover.Ring a.val m n) := by
  let A := S.ring
  let P := FactorCover.Ring a.val m n
  let : Module.Finite R A := S.finite
  let : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  let : Ring.DimensionLEOne A := Ring.DimensionLEOne.of_isIntegral R A
  let : IsIntegrallyClosed A := S.normal
  let : IsDedekindDomain A := { }
  let : CharP A p := S.ring.val.toRingHom.charP Subtype.val_injective p
  obtain ⟨hDed, e, _, _⟩ := BalancedCover.affine_normalization p a.val hm hn hmp hsum σ
  let : Module.Finite A P := FactorCover.finite a.val m n hm hn
  let : Algebra.Etale A P := BalancedCover.etale p a.val hm hn hmp hsum
  let ψ : P →ₐ[A] Ω :=
    (j.restrictScalars A).comp ((integralClosure A E).val.comp e.toAlgHom)
  let C := (ψ.restrictScalars R).range
  have hψ : Function.Injective ψ := j.injective.comp (Subtype.val_injective.comp e.injective)
  let ι : P ≃ₐ[R] C := AlgEquiv.ofInjective _ hψ
  have hbase (r : A) : (ι (algebraMap A P r) : Ω) = r := ψ.commutes r
  have hle : A ≤ C := fun x hx => ⟨algebraMap A P ⟨x, hx⟩, hbase _⟩
  let : Module.Finite R P := Module.Finite.trans A P
  let ey := algebraMap A P S.endpoint
  let er := algebraMap A P S.ratio
  have hey : (ι ey : Ω) = S.endpoint := hbase _
  have her : (ι er : Ω) = S.ratio := hbase _
  have hx0 : S.endpoint ≠ 0 := by
    intro hz
    apply S.primitive 0
    simp [hz, (Fact.out : p.Prime).ne_zero]
  have hradP : (Ideal.span {ey}).IsRadical := by
    have h := radical_map_of_unramified_curve (B := P) hrad
      (mt Ideal.span_singleton_eq_bot.mp hx0)
    simpa only [Ideal.map_span, Set.image_singleton] using h
  let ε : P ≃+* C := ι.toRingEquiv
  have hradC := hradP.comap (f := ε.symm)
  rw [Ideal.comap_symm, Ideal.map_span, Set.image_singleton] at hradC
  let T : Stage R Ω p :=
    ⟨C, Module.Finite.equiv ι.toLinearEquiv, IsIntegrallyClosed.of_equiv ι.toRingEquiv,
      ι ey, ι er, fun z hz => S.primitive z (hz.trans hey), fun i l hil =>
        S.powers_injective (Subtype.ext (by
          have h := congrArg (fun x : C => (x : Ω)) hil
          simpa only [Subalgebra.coe_pow, hey] using h))⟩
  refine ⟨T, ⟨hle, hey, her, ι (FactorCover.B a.val m n), ι (FactorCover.C a.val m n),
    m, n, ?_, hmp, hsum, ?_⟩, ι, e, fun _ => rfl, hbase, hradC, inferInstance⟩
  · rw [← Subalgebra.coe_mul, ← map_mul, FactorCover.mul_coordinates, hbase]
  · rw [← map_pow, ← map_pow, ← map_add, FactorCover.add_powers, map_one]

omit [Fact p.Prime] in
/-- The upper embedded ring meets the embedded old fraction field exactly
in the old affine ring. Finiteness over the seed and normality of the
old ring suffice for this part of a successor. -/
theorem stage_scalar_intersection {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω]
    (S T : Stage R Ω p) (hle : S.ring ≤ T.ring) {K : Type*} [Field K] [Algebra S.ring K]
    [IsFractionRing S.ring K] [Algebra K Ω] [IsScalarTower S.ring K Ω] (x : K) :
    algebraMap K Ω x ∈ T.ring ↔ ∃ a : S.ring, algebraMap S.ring K a = x := by
  let : IsIntegrallyClosed S.ring := S.normal
  let : Module.Finite R T.ring := T.finite
  let j := algebraMap K Ω
  constructor
  · intro hx
    let y : T.ring := ⟨j x, hx⟩
    have h : IsIntegral R (j x) :=
      (Algebra.IsIntegral.isIntegral y).map T.ring.val
    exact IsIntegrallyClosed.algebraMap_eq_of_integral
      ((isIntegral_algebraMap_iff (R := S.ring)).mp h.tower_top)
  · rintro ⟨a, rfl⟩
    rw [← IsScalarTower.algebraMap_apply S.ring K Ω]
    exact hle a.property

/-- The two opposite coordinate specializations lift an old endpoint
point to the actual embedded stage and retain its endpoint value. -/
theorem balanced_stage_zero_lifts {S T : Stage (CurveSeed.Ring p) (CommonField p) p}
    (a : S.Request) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ι : FactorCover.Ring a.val m n ≃ₐ[CurveSeed.Ring p] T.ring)
    (hbase : ∀ r : S.ring, (ι (algebraMap S.ring _ r) : CommonField p) = r)
    (he : (T.endpoint : CommonField p) = S.endpoint)
    {Ω : Type*} [Field Ω] (φ : S.ring →+* Ω) (hφ : φ S.endpoint = 0) :
    ∃ left right : T.ring →+* Ω,
      (∀ r : S.ring, left (ι (algebraMap S.ring _ r)) = φ r ∧
        right (ι (algebraMap S.ring _ r)) = φ r) ∧
      left T.endpoint = 0 ∧ right T.endpoint = 0 ∧
      left (ι (FactorCover.B a.val m n)) = 1 ∧ left (ι (FactorCover.C a.val m n)) = 0 ∧
      right (ι (FactorCover.B a.val m n)) = 0 ∧ right (ι (FactorCover.C a.val m n)) = 1 := by
  obtain ⟨l, r, hl, hr, lb, lc, rb, rc⟩ := balanced_request_lifts S a hm hn φ hφ
  have heq : T.endpoint = ι (algebraMap S.ring _ S.endpoint) := Subtype.ext (he.trans (hbase _).symm)
  refine ⟨l.comp ι.symm.toRingHom, r.comp ι.symm.toRingHom, ?_, ?_⟩
  · intro s
    change l (ι.symm (ι _)) = _ ∧ r (ι.symm (ι _)) = _
    rw [ι.symm_apply_apply]
    exact ⟨DFunLike.congr_fun hl s, DFunLike.congr_fun hr s⟩
  · rw [heq]
    change l (ι.symm (ι _)) = 0 ∧ r (ι.symm (ι _)) = 0 ∧
      l (ι.symm (ι _)) = 1 ∧ l (ι.symm (ι _)) = 0 ∧
      r (ι.symm (ι _)) = 0 ∧ r (ι.symm (ι _)) = 1
    simp only [ι.symm_apply_apply]
    exact ⟨(DFunLike.congr_fun hl S.endpoint).trans hφ,
      (DFunLike.congr_fun hr S.endpoint).trans hφ, lb, lc, rb, rc⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
