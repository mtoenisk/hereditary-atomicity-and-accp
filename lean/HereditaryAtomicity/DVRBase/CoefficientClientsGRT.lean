import HereditaryAtomicity.DVRBase.CoefficientClientsReturn
import HereditaryAtomicity.DVRBase.SourceTailConcentration

noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped BigOperators NNReal
variable {K : Type*} [Field K] {R : Subring K}
namespace SourceBlockData
variable (D : SourceBlockData R)

/-- GRT's actual fixed-conductor-factor return. Tail regularity concerns the
single coefficient d*r in the source, never the auxiliary multiplier r. -/
theorem twisted_late_return_of_conductor_factor
    (B G E : Subring K) [IsFractionRing G K] (h : K)
    (haux : D.twistedRing B h ≤ E) (I : Ideal E)
    (hIR : ∀ x : E, x ∈ I → (x : K) ∈ R)
    (d : E) (hdI : d ∈ I) (hd0 : (d : K) ≠ 0)
    (b : ℕ → G) (hy : ∀ m, (D.ratio m : K) ∈ G)
    (hz : ∀ n, D.twistedEndpoint h n = (d : K) * (b n : K))
    (htail : ∀ f ∈ R, ∃ N : ℕ, ∀ m, N ≤ m → ∀ M : MaximalSpectrum G,
      ¬ IsUnit (sourceMaximalMap G M ⟨D.ratio m, hy m⟩) →
        f ∈ sourceMaximalStalk G M) :
    ∀ x ∈ G, x ∈ D.twistedJunk B h → x ≠ 0 →
      ∃ N : ℕ, ∀ m, N ≤ m → x / (D.ratio m : K) ∈ G := by
  classical
  let y : ℕ → G := fun m => ⟨D.ratio m, hy m⟩
  have hb : ∀ n, b n = b (n + 1) * y n := by
    intro n
    apply Subtype.ext
    apply mul_left_cancel₀ hd0
    have he := congrArg (fun z : D.twistedRing B h => (z : K))
      (D.twistedRing_step B h n)
    change D.twistedEndpoint h n =
      D.twistedEndpoint h (n + 1) * (D.ratio n : K) at he
    rw [hz n, hz (n + 1)] at he
    simpa only [Subring.coe_mul, mul_assoc] using he
  intro x hx hxJ _
  obtain ⟨n, r, hr⟩ := (D.mem_twistedJunk_iff B h x).mp hxJ
  let rE : E := ⟨r, haux r.property⟩
  let f : K := (d : K) * (r : K)
  have hf : f ∈ R := hIR (d * rE) (I.mul_mem_right rE hdI)
  obtain ⟨N, hN⟩ := htail f hf
  refine ⟨max n N, fun m hm => ?_⟩
  have hnm : n ≤ m := (le_max_left n N).trans hm
  have hNm : N ≤ m := (le_max_right n N).trans hm
  have hdiv : y m ∣ b n := by
    have hspan := chain_principal_monotone b y hb hnm
      (Ideal.subset_span (Set.mem_singleton (b n)))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hspan
    refine ⟨b (m + 1) * q, ?_⟩
    rw [hq, hb m]
    ring
  obtain ⟨q, hq⟩ := hdiv
  have hxq : x / (D.ratio m : K) = (q : K) * f := by
    have heq := congrArg (fun z : G => (z : K)) hq
    change (b n : K) = (D.ratio m : K) * (q : K) at heq
    rw [hr, hz n, heq]
    dsimp [f]
    apply (div_eq_iff (Subtype.coe_ne_coe.mpr (D.ratio_ne_zero m))).mpr
    ring
  apply (mem_source_iff_mem_stalks G _).mpr
  intro M
  by_cases hu : IsUnit (sourceMaximalMap G M (y m))
  · rw [div_eq_mul_inv]
    exact (sourceMaximalStalk G M).mul_mem (le_sourceMaximalStalk G M hx)
      (Submonoid.inv_mem_of_isUnit hu)
  · rw [hxq]
    exact (sourceMaximalStalk G M).mul_mem (le_sourceMaximalStalk G M q.property)
      (hN m hNm M hu)

/-- The GRT final nonatomic intersection from the actual fixed conductor
factor and tail regularity; no quotient-return or splitting premise remains. -/
theorem twisted_intersection_not_atomic_of_conductor_tail
    (B O G E : Subring K) [IsFractionRing G K] (hBO : B ≤ O)
    (hO : ∀ a : O, D.valuation (a : K) ≤ 1) (u : Oˣ)
    (Λ : Set ℕ) (hΛ : D.AdmissibleTail Λ) (I : Ideal E)
    (hcert : D.ConductorTwistedCertificate B E (u : K) Λ I)
    (hIR : ∀ x : E, x ∈ I → (x : K) ∈ R)
    (d : E) (hdI : d ∈ I) (hd0 : (d : K) ≠ 0) (b : ℕ → G)
    (hy : ∀ m, (D.ratio m : K) ∈ G) (hdG : (d : K) ∈ G)
    (hz : ∀ n, D.twistedEndpoint (u : K) n = (d : K) * (b n : K))
    (htail : ∀ f ∈ R, ∃ N : ℕ, ∀ m, N ≤ m → ∀ M : MaximalSpectrum G,
      ¬ IsUnit (sourceMaximalMap G M ⟨D.ratio m, hy m⟩) →
        f ∈ sourceMaximalStalk G M) :
    ¬ Factorization.IsAtomicDomain ↥(D.twistedSubring B (u : K) Λ ⊓ G) := by
  apply D.twisted_intersection_not_atomic_of_late_return B O G hBO hO u Λ hΛ.cofinal
    (fun m _ => hy m) ?_ ?_ hcert.no_outside
  · rw [hz 1]
    exact G.mul_mem hdG (b 1).property
  · intro x hx hxJ hx0
    obtain ⟨N, hN⟩ := D.twisted_late_return_of_conductor_factor B G E (u : K)
      hcert.auxiliary_le I hIR d hdI hd0 b hy hz htail x hx hxJ hx0
    exact ⟨N, fun m hm _ => hN m hm⟩

/-- GRT return from regularity on the actual closed-tail core of the constructed
ratios. TC and the conductor argument discharge every late quotient. -/
theorem twisted_intersection_not_atomic_of_conductor_core
    (B O G E : Subring K) [IsFractionRing G K] (hBO : B ≤ O)
    (hO : ∀ a : O, D.valuation (a : K) ≤ 1) (u : Oˣ)
    (Λ : Set ℕ) (hΛ : D.AdmissibleTail Λ) (I : Ideal E)
    (hcert : D.ConductorTwistedCertificate B E (u : K) Λ I)
    (hIR : ∀ x : E, x ∈ I → (x : K) ∈ R)
    (d : E) (hdI : d ∈ I) (hd0 : (d : K) ≠ 0) (b : ℕ → G)
    (hy : ∀ m, (D.ratio m : K) ∈ G) (hdG : (d : K) ∈ G)
    (hz : ∀ n, D.twistedEndpoint (u : K) n = (d : K) * (b n : K))
    (hcore : ∀ M ∈ maximalClosedTailCore (fun n => (⟨D.ratio n, hy n⟩ : G)),
      R ≤ sourceMaximalStalk G M) :
    ¬ Factorization.IsAtomicDomain ↥(D.twistedSubring B (u : K) Λ ⊓ G) := by
  apply D.twisted_intersection_not_atomic_of_conductor_tail B O G E hBO hO u Λ hΛ
    I hcert hIR d hdI hd0 b hy hdG hz
  intro f hf
  exact exists_tail_source_regularity G (fun n => ⟨D.ratio n, hy n⟩) f
    (fun M hM => hcore M hM hf)

end SourceBlockData

/-- GRT's complete return stage from the original conductor-scaled source
chain and its actual closed-tail core. The canonical ATC construction supplies
all blocks, junk and factor capture; TC proves the global late returns. -/
theorem grt_not_hereditarilyAtomic_of_conductor_chain
    (B O R E G : Subring K) [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    [IsFractionRing G K] (hBO : B ≤ O) (hBR : B ≤ R) (hRE : R ≤ E) (hGR : G ≤ R)
    (π : B) (hπ : Irreducible (Subring.inclusion hBO π))
    (κ : ℕ) (hκ : 0 < κ) (u : Oˣ) (huE : (u : K) ∈ E)
    (c t : ℕ → R) (hc0 : ∀ n, c n ≠ 0)
    (htop : (u : K) * (c 0 : K) = (π : K) ^ κ)
    (hstep : ∀ n, c n = c (n + 1) * t n)
    (hpower : ∀ n, ∃ e : ℕ, 0 < e ∧ (Subring.inclusion hBR π) ^ κ ∣ t n ^ e)
    (I : Ideal E) (hIR : ∀ x : E, x ∈ I → (x : K) ∈ R)
    (d : E) (hdI : d ∈ I) (hd0 : (d : K) ≠ 0) (hdG : (d : K) ∈ G)
    (b : ℕ → G) (hfactor : ∀ n, (c n : K) = (d : K) * (b n : K))
    (w : Valuation K ℝ≥0) (hO : ∀ a : O, w (a : K) ≤ 1)
    (hnorm : realValuationOrder w (π : K) = 1)
    (hAF : UniformizerDivisionClosed B π w)
    (ht : ∀ n, 0 < realValuationOrder w (t n : K))
    (hc : ∀ n, 1 ≤ realValuationOrder w (c n : K))
    (htG : ∀ n, (t n : K) ∈ G)
    (hcore : ∀ M ∈ maximalClosedTailCore (fun n => (⟨t n, htG n⟩ : G)),
      R ≤ sourceMaximalStalk G M) :
    ¬ Factorization.IsHereditarilyAtomic G := by
  classical
  have hcI : ∀ n, 0 < n → (⟨c n, hRE (c n).property⟩ : E) ∈ I := by
    intro n _
    have he : (⟨c n, hRE (c n).property⟩ : E) =
        d * (⟨b n, hRE (hGR (b n).property)⟩ : E) := Subtype.ext (hfactor n)
    rw [he]
    exact I.mul_mem_right _ hdI
  obtain ⟨D, a, l, _, _, hDw, ha, _, _, hDc, hDt, hcert⟩ :=
    exists_atc_certificate B O R E hBO hBR hRE π hπ κ hκ u huE c t hc0 htop hstep
      hpower I hIR hcI w hO hnorm hAF ht hc
  obtain ⟨N, _, hΛ⟩ := D.exists_admissibleTail
  let Λ := Set.Ici N
  let tG : ℕ → G := fun n => ⟨t n, htG n⟩
  have hblock : ∀ n, ((sourceBlock tG (a n) (l n) : G) : K) = (D.ratio n : K) := by
    intro n
    rw [hDt n]
    simp only [sourceBlock, SubmonoidClass.coe_finsetProd]
    rfl
  have hyG : ∀ n, (D.ratio n : K) ∈ G := by
    intro n
    rw [← hblock n]
    exact (sourceBlock tG (a n) (l n)).property
  have hnonatomic := D.twisted_intersection_not_atomic_of_conductor_tail B O G E hBO
    (by simpa only [hDw] using hO) u Λ hΛ I (hcert Λ hΛ) hIR d hdI hd0
    (fun n => b (a n)) hyG hdG (fun n => (hDc n).trans (hfactor (a n))) (by
      intro f hf
      obtain ⟨N, hN⟩ := exists_tail_sourceBlock_regularity G tG a l ha f
        (fun M hM => hcore M hM hf)
      refine ⟨N, fun n hn M hM => hN n hn M ?_⟩
      have he : (⟨D.ratio n, hyG n⟩ : G) = sourceBlock tG (a n) (l n) :=
        Subtype.ext (hblock n).symm
      simpa only [he] using hM)
  intro hHA
  exact hnonatomic (hHA.of_injective (Subring.inclusion inf_le_right)
    (Subring.inclusion_injective inf_le_right)).isAtomicDomain

end HereditaryAtomicity.DVRBase
