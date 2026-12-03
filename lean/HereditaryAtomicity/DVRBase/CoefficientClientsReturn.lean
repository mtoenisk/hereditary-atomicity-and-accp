import HereditaryAtomicity.DVRBase.CoefficientClientsATC
import HereditaryAtomicity.DVRBase.FamilyReturn

/-!
# Returning actual unit-twisted certificates to the original domain

The target is the original actual first cofactor. A late-quotient return
condition covers the varying-support argument, and the concrete maximal-stalk
client discharges it for arbitrary common support, including infinite sets.
-/
noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped BigOperators NNReal
variable {K : Type*} [Field K] {R : Subring K}
namespace SourceBlockData
variable (D : SourceBlockData R)

/-- A local actual certificate returns to the literal source intersection
whenever each actual ideal element has all sufficiently late quotients there.
The target itself must already be global, as in GRT. -/
theorem twisted_intersection_not_atomic_of_late_return
    (B O G : Subring K) (hBO : B ≤ O)
    (hO : ∀ a : O, D.valuation (a : K) ≤ 1) (u : Oˣ)
    (Λ : Set ℕ) (hcofinal : ∀ N : ℕ, ∃ m, N ≤ m ∧ m ∈ Λ)
    (hyG : ∀ m ∈ Λ, (D.ratio m : K) ∈ G)
    (hzG : D.twistedEndpoint (u : K) 1 ∈ G)
    (hreturn : ∀ x ∈ G, x ∈ D.twistedJunk B (u : K) → x ≠ 0 →
      ∃ N : ℕ, ∀ m, N ≤ m → m ∈ Λ → x / (D.ratio m : K) ∈ G)
    (hno : D.TwistedNoOutsideJunkFactorization B (u : K) Λ) :
    ¬ Factorization.IsAtomicDomain ↥(D.twistedSubring B (u : K) Λ ⊓ G) := by
  classical
  let S := D.twistedSubring B (u : K) Λ
  let T : Subring K := S ⊓ G
  have hbound : ∀ x : T, D.valuation (x : K) ≤ 1 := fun x =>
    D.twistedSubring_bounded B O hBO hO u Λ ⟨x, x.property.1⟩
  have hunit : ∀ x : T, (x : K) ∈ D.twistedJunk B (u : K) → ¬ IsUnit x := by
    intro x hx hu
    have hp := D.sourceJunk_order_pos O hO
      (D.twistedJunk_le_sourceJunk B O hBO (u : K) (u : O).property
        (Submonoid.inv_mem_of_isUnit u.isUnit) hx)
      (Subtype.coe_ne_coe.mpr hu.ne_zero)
    exact not_isUnit_of_mapped_order_pos T.subtype D.valuation hbound hp hu
  have hatom : ∀ x : T, (x : K) ∈ D.twistedJunk B (u : K) → ¬ Irreducible x := by
    intro x hx hirr
    have hx0 : (x : K) ≠ 0 := Subtype.coe_ne_coe.mpr hirr.ne_zero
    obtain ⟨N, hN⟩ := hreturn x x.property.2 hx hx0
    obtain ⟨m, hm, hmΛ, q, hq, he, hym, hyp, hqp⟩ :=
      D.twistedJunk_fresh_split B O hBO hO u Λ hcofinal hx hx0 N
    have hqeq : (x : K) / (D.ratio m : K) = q := by
      rw [he, mul_div_cancel_left₀ q (Subtype.coe_ne_coe.mpr (D.ratio_ne_zero m))]
    have hqG : q ∈ G := hqeq ▸ hN m hm hmΛ
    let b : T := ⟨D.ratio m, hym, hyG m hmΛ⟩
    let c : T := ⟨q, D.twistedJunk_le_twistedSubring B (u : K) Λ hq, hqG⟩
    have heq : x = b * c := Subtype.ext he
    rcases hirr.isUnit_or_isUnit heq with hb | hc
    · exact not_isUnit_of_mapped_order_pos T.subtype D.valuation hbound (r := b) hyp hb
    · exact not_isUnit_of_mapped_order_pos T.subtype D.valuation hbound (r := c) hqp hc
  intro ha
  let z : T := ⟨D.twistedEndpoint (u : K) 1,
    D.twistedJunk_le_twistedSubring B (u : K) Λ
      (D.twistedEndpoint_mem_twistedJunk B (u : K) 1), hzG⟩
  have hz : z ≠ 0 := by
    intro he
    exact mul_ne_zero (inv_ne_zero (Subtype.coe_ne_coe.mpr u.ne_zero))
      (Subtype.coe_ne_coe.mpr (D.endpoint_ne_zero 1))
      (congrArg (fun a : T => (a : K)) he)
  obtain ⟨n, f, hf, v, hv⟩ := exists_fin_atomic_factorization ha z hz
  let g : Fin (n + 1) → T := Fin.cons (v : T) f
  have hprod : (∏ i, g i) = z := by
    simpa [g, Fin.prod_univ_succ, mul_comm] using hv
  apply hno (n + 1) (fun i => (g i : K)) (fun i => (g i).property.1)
  · intro i
    refine Fin.cases ?_ (fun j hj => hatom (f j) hj (hf j)) i
    exact fun hj => hunit (v : T) hj v.isUnit
  · change (∏ i, (g i : K)) = (z : K)
    exact_mod_cast hprod

/-- The common-support return in ATC, GALL and UCALL. The set of maximal
stalks is arbitrary and may be infinite. Actual ideal membership handles the
chosen stalks; denominator units handle every other stalk. -/
theorem twisted_intersection_not_atomic_of_stalks
    (B O G : Subring K) [IsFractionRing G K] (hBO : B ≤ O)
    (hO : ∀ a : O, D.valuation (a : K) ≤ 1) (u : Oˣ)
    (Λ : Set ℕ) (hcofinal : ∀ N : ℕ, ∃ m, N ≤ m ∧ m ∈ Λ)
    (places : Set (MaximalSpectrum G))
    (hyG : ∀ m ∈ Λ, (D.ratio m : K) ∈ G)
    (hzG : D.twistedEndpoint (u : K) 1 ∈ G)
    (hJ : ∀ x ∈ D.twistedJunk B (u : K),
      ∀ M ∈ places, x ∈ sourceMaximalStalk G M)
    (hunits : ∀ m (hm : m ∈ Λ) M, M ∉ places →
      IsUnit (sourceMaximalMap G M ⟨D.ratio m, hyG m hm⟩))
    (hno : D.TwistedNoOutsideJunkFactorization B (u : K) Λ) :
    ¬ Factorization.IsAtomicDomain ↥(D.twistedSubring B (u : K) Λ ⊓ G) := by
  apply D.twisted_intersection_not_atomic_of_late_return B O G hBO hO u Λ hcofinal hyG hzG
    ?_ hno
  intro x hx hxJ hx0
  obtain ⟨n, a, ha⟩ := (D.mem_twistedJunk_iff B (u : K) x).mp hxJ
  refine ⟨n, fun m hnm hm => ?_⟩
  have hspan : D.twistedRingEndpoint B (u : K) n * a ∈
      Ideal.span ({D.twistedRingEndpoint B (u : K) m} : Set (D.twistedRing B (u : K))) :=
    chain_principal_monotone (D.twistedRingEndpoint B (u : K))
      (D.twistedRingRatio B (u : K)) (D.twistedRing_step B (u : K)) hnm
      (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hspan
  let q : D.twistedRing B (u : K) := D.twistedRingEndpoint B (u : K) (m + 1) * b
  have hq : (q : K) ∈ D.twistedJunk B (u : K) :=
    ⟨q, (D.twistedIdeal B (u : K)).mul_mem_right b (endpoint_mem_chainIdeal _ (m + 1)), rfl⟩
  have he : x = (D.ratio m : K) * (q : K) := by
    have hb' := congrArg (fun z : D.twistedRing B (u : K) => (z : K)) hb
    change D.twistedEndpoint (u : K) n * (a : K) =
      D.twistedEndpoint (u : K) m * (b : K) at hb'
    rw [ha, hb']
    have hs := congrArg (fun z : D.twistedRing B (u : K) => (z : K))
      (D.twistedRing_step B (u : K) m)
    change D.twistedEndpoint (u : K) m =
      D.twistedEndpoint (u : K) (m + 1) * (D.ratio m : K) at hs
    change D.twistedEndpoint (u : K) m * (b : K) =
      (D.ratio m : K) * (D.twistedEndpoint (u : K) (m + 1) * (b : K))
    rw [hs]
    ring
  have heq : x / (D.ratio m : K) = (q : K) := by
    rw [he, mul_div_cancel_left₀ (q : K) (Subtype.coe_ne_coe.mpr (D.ratio_ne_zero m))]
  apply source_div_mem_of_stalks_and_units G places hx ⟨D.ratio m, hyG m hm⟩ ?_
    (hunits m hm)
  intro M hM
  rw [heq]
  exact hJ q hq M hM

/-- The common-support actual certificate refutes hereditary atomicity of
the original domain, not merely of a localization. -/
theorem not_hereditarilyAtomic_of_twisted_stalk_certificate
    (B O G E : Subring K) [IsFractionRing G K] (hBO : B ≤ O)
    (hO : ∀ a : O, D.valuation (a : K) ≤ 1) (u : Oˣ)
    (Λ : Set ℕ) (hΛ : D.AdmissibleTail Λ) (I : Ideal E)
    (hcert : D.ConductorTwistedCertificate B E (u : K) Λ I)
    (places : Set (MaximalSpectrum G))
    (hR : ∀ M ∈ places, R ≤ sourceMaximalStalk G M)
    (hyG : ∀ m ∈ Λ, (D.ratio m : K) ∈ G)
    (hzG : D.twistedEndpoint (u : K) 1 ∈ G)
    (hunits : ∀ m (hm : m ∈ Λ) M, M ∉ places →
      IsUnit (sourceMaximalMap G M ⟨D.ratio m, hyG m hm⟩)) :
    ¬ Factorization.IsHereditarilyAtomic G := by
  have hna := D.twisted_intersection_not_atomic_of_stalks B O G hBO hO u Λ
    hΛ.cofinal places hyG hzG (fun x hx M hM =>
      hR M hM (hcert.source_le (D.twistedJunk_le_twistedSubring B (u : K) Λ hx)))
    hunits hcert.no_outside
  intro hG
  exact hna (hG.of_injective (Subring.inclusion inf_le_right)
    (Subring.inclusion_injective inf_le_right)).isAtomicDomain

end SourceBlockData

/-- Actual cofactors return from chosen stalks using the original global
top and ratio units at every complementary stalk. -/
theorem chain_cofactors_mem_of_stalks_units
    (R G : Subring K) [IsFractionRing G K] (places : Set (MaximalSpectrum G))
    (hR : ∀ M ∈ places, R ≤ sourceMaximalStalk G M)
    (c t : ℕ → R) (hc0 : ∀ n, c n ≠ 0)
    (hstep : ∀ n, c n = c (n + 1) * t n)
    (hctop : (c 0 : K) ∈ G) (htG : ∀ n, (t n : K) ∈ G)
    (hunits : ∀ n M, M ∉ places →
      IsUnit (sourceMaximalMap G M ⟨t n, htG n⟩)) :
    ∀ n, (c n : K) ∈ G := by
  intro n
  apply (mem_source_iff_mem_stalks G _).mpr
  intro M
  by_cases hM : M ∈ places
  · exact hR M hM (c n).property
  · induction n with
    | zero => exact le_sourceMaximalStalk G M hctop
    | succ n ih =>
      have ht0 : (t n : K) ≠ 0 := by
        intro hz
        have he := congrArg (fun x : R => (x : K)) (hstep n)
        exact Subtype.coe_ne_coe.mpr (hc0 n) (by simpa [hz] using he)
      have he : (c (n + 1) : K) = (c n : K) / (t n : K) := by
        apply (eq_div_iff ht0).mpr
        exact (congrArg (fun x : R => (x : K)) (hstep n)).symm
      rw [he, div_eq_mul_inv]
      exact (sourceMaximalStalk G M).mul_mem ih (Submonoid.inv_mem_of_isUnit (hunits n M hM))

/-- Full global clause of ATC from the original actual chain and an arbitrary
common support set. The actual anchor and all late quotients are proved to
return; neither return nor global cofactor membership is an input. -/
theorem atc_not_hereditarilyAtomic
    (B O R E G : Subring K) [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    [IsFractionRing G K] (hBO : B ≤ O) (hBR : B ≤ R) (hRE : R ≤ E)
    (π : B) (hπ : Irreducible (Subring.inclusion hBO π))
    (κ : ℕ) (hκ : 0 < κ) (u : Oˣ) (huE : (u : K) ∈ E)
    (c t : ℕ → R) (hc0 : ∀ n, c n ≠ 0)
    (htop : (u : K) * (c 0 : K) = (π : K) ^ κ)
    (hstep : ∀ n, c n = c (n + 1) * t n)
    (hpower : ∀ n, ∃ e : ℕ, 0 < e ∧ (Subring.inclusion hBR π) ^ κ ∣ t n ^ e)
    (I : Ideal E) (hIR : ∀ x : E, x ∈ I → (x : K) ∈ R)
    (hcI : ∀ n, 0 < n → (⟨c n, hRE (c n).property⟩ : E) ∈ I)
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (π : K) = 1)
    (hAF : UniformizerDivisionClosed B π w)
    (ht : ∀ n, 0 < realValuationOrder w (t n : K))
    (hc : ∀ n, 1 ≤ realValuationOrder w (c n : K))
    (places : Set (MaximalSpectrum G))
    (hR : ∀ M ∈ places, R ≤ sourceMaximalStalk G M)
    (hctop : (c 0 : K) ∈ G) (htG : ∀ n, (t n : K) ∈ G)
    (hunits : ∀ n M, M ∉ places →
      IsUnit (sourceMaximalMap G M ⟨t n, htG n⟩)) :
    ¬ Factorization.IsHereditarilyAtomic G := by
  classical
  obtain ⟨D, a, l, hDπ, hDκ, hDw, ha, ha0, has, hDc, hDt, hcert⟩ :=
    exists_atc_certificate B O R E hBO hBR hRE π hπ κ hκ u huE c t hc0 htop hstep
      hpower I hIR hcI w hO hnorm hAF ht hc
  obtain ⟨N, _, hΛ⟩ := D.exists_admissibleTail
  let Λ := Set.Ici N
  have hcertificate := hcert Λ hΛ
  have hcG := chain_cofactors_mem_of_stalks_units R G places hR c t hc0 hstep hctop htG hunits
  let tG : ℕ → G := fun n => ⟨t n, htG n⟩
  have hblock : ∀ n, ((sourceBlock tG (a n) (l n) : G) : K) = (D.ratio n : K) := by
    intro n
    rw [hDt n]
    simp only [sourceBlock, SubmonoidClass.coe_finsetProd]
    rfl
  have hyG : ∀ n ∈ Λ, (D.ratio n : K) ∈ G := by
    intro n _
    rw [← hblock n]
    exact (sourceBlock tG (a n) (l n)).property
  apply D.not_hereditarilyAtomic_of_twisted_stalk_certificate B O G E hBO
    (by simpa only [hDw] using hO) u Λ hΛ I hcertificate places hR hyG
    (by rw [hDc 1]; exact hcG (a 1))
  intro n hn M hM
  have he : (⟨D.ratio n, hyG n hn⟩ : G) = sourceBlock tG (a n) (l n) :=
    Subtype.ext (hblock n).symm
  rw [he]
  unfold sourceBlock
  rw [map_prod]
  apply IsUnit.prod_iff.mpr
  intro i _
  exact hunits (a n + i) M hM

end HereditaryAtomicity.DVRBase
