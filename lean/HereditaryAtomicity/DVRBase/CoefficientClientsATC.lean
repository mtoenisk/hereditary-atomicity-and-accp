import HereditaryAtomicity.DVRBase.TwistedCertificate
import HereditaryAtomicity.DVRBase.CanonicalCoefficientTransfer

/-!
# Finite-conductor certificates with the actual global anchor

This is the local assertion for the finite-conductor certificate, in a stronger ideal interface:
only an overring ideal contained in the source is needed. Finiteness and the
choice of the conductor are used upstream to supply that ideal. The input
chain has its actual top and cofactors; the old uniformizer-power chain and
all completed-field and block construction data are built in the proof.
-/
noncomputable section
namespace HereditaryAtomicity.DVRBase
open scoped NNReal
variable {K : Type*} [Field K]

namespace SourceBlockData
variable {R : Subring K} (D : SourceBlockData R)

/-- The literal ATC conclusions, including the auxiliary ring rather than
only the selected subring, and the ideal in the finite overring. -/
structure ConductorTwistedCertificate (B E : Subring K) (h : K) (Λ : Set ℕ)
    (I : Ideal E) : Prop where
  auxiliary_le : D.twistedRing B h ≤ E
  auxiliary_bounded : ∀ x : D.twistedRing B h, D.valuation (x : K) ≤ 1
  ideal_le : ∀ x ∈ D.twistedJunk B h, ∃ c : E, c ∈ I ∧ (c : K) = x
  source_le : D.twistedSubring B h Λ ≤ R
  no_outside : D.TwistedNoOutsideJunkFactorization B h Λ
  atomless : ∀ x : D.twistedSubring B h Λ,
    (x : K) ∈ D.twistedJunk B h → ¬ Irreducible x
  nonatomic : ¬ Factorization.IsAtomicDomain (D.twistedSubring B h Λ)

/-- Assemble ATC from the actual old coefficient certificate and Claim AB. -/
theorem conductorTwistedCertificate_of_untwisted
    (B O E : Subring K) (hBO : B ≤ O) (hBR : B ≤ R) (hRE : R ≤ E)
    (hO : ∀ a : O, D.valuation (a : K) ≤ 1) (u : Oˣ) (huE : (u : K) ∈ E)
    (I : Ideal E) (hIR : ∀ c : E, c ∈ I → (c : K) ∈ R)
    (hzE : ∀ n, D.twistedEndpoint (u : K) n ∈ E)
    (hzI : ∀ n, (⟨D.twistedEndpoint (u : K) n, hzE n⟩ : E) ∈ I)
    (Λ : Set ℕ) (hΛ : D.AdmissibleTail Λ)
    (hAB : (D.sourceSubring B Λ).toAddSubgroup ⊓ D.sourceJunk O = D.sourceJunk B)
    (hold : D.NoOutsideJunkFactorization O Λ) :
    D.ConductorTwistedCertificate B E (u : K) Λ I := by
  have haux := D.twistedRing_le B E (u : K) ((D.sourceRing_le B hBR).trans hRE) huE hzE
  have hc : ∀ n, (⟨D.twistedEndpoint (u : K) n,
      haux (D.twistedEndpoint_mem_twistedRing B (u : K) n)⟩ : E) ∈ I := hzI
  obtain ⟨hno, hna, hatom⟩ := D.twisted_source_certificate_of_untwisted
    B O hBO hO u Λ hΛ.cofinal hAB hold
  refine ⟨haux, ?_, fun _ hx => D.twistedJunk_mem_ideal B E (u : K) haux I hc hx,
    D.twistedSubring_le_of_ideal B E hBR (u : K) haux I hIR hc Λ, hno, hatom, hna⟩
  intro x
  exact D.sourceRing_bounded O hO ⟨(x : K),
    D.twistedRing_le_sourceRing B O hBO (u : K) (u : O).property
      (Submonoid.inv_mem_of_isUnit u.isUnit) x.property⟩

end SourceBlockData

/-- Local ATC from the original actual cofactor chain. `u*c₀=π^κ` is the
true unit-twisted anchor, and `cₙ` for positive `n` lie in an overring ideal
contained in the source. The output actual endpoints are exactly `c_(a n)`;
no denominator or replacement anchor is introduced after construction.
No kernel, completion, moving-basis or block-existence hypothesis remains. -/
theorem exists_atc_certificate
    (B O R E : Subring K) [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O K]
    (hBO : B ≤ O) (hBR : B ≤ R) (hRE : R ≤ E)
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
    (hc : ∀ n, 1 ≤ realValuationOrder w (c n : K)) :
    ∃ (D : SourceBlockData R) (a l : ℕ → ℕ),
      D.uniformizer = Subring.inclusion hBR π ∧ D.exponent = κ ∧
      D.valuation = w ∧ StrictMono a ∧ a 0 = 0 ∧
      (∀ n, a (n + 1) = a n + l n + 1) ∧
      (∀ n, D.twistedEndpoint (u : K) n = (c (a n) : K)) ∧
      (∀ n, D.ratio n = sourceBlock t (a n) (l n)) ∧
      ∀ Λ : Set ℕ, D.AdmissibleTail Λ →
        D.ConductorTwistedCertificate B E (u : K) Λ I := by
  have hu0 : (u : K) ≠ 0 := Subtype.coe_ne_coe.mpr u.ne_zero
  have hcall : ∀ n, (⟨c n, hRE (c n).property⟩ : E) ∈ I := by
    intro n
    by_cases hn : n = 0
    · subst n
      have he : (⟨c 0, hRE (c 0).property⟩ : E) =
          (⟨c 1, hRE (c 1).property⟩ : E) * (⟨t 0, hRE (t 0).property⟩ : E) := by
        apply Subtype.ext
        exact congrArg (fun z : R => (z : K)) (hstep 0)
      rw [he]
      exact I.mul_mem_right _ (hcI 1 (by omega))
    · exact hcI n (Nat.pos_of_ne_zero hn)
  have hscaled : ∀ n, (u : K) * (c n : K) ∈ R := by
    intro n
    exact hIR ((⟨(u : K), huE⟩ : E) * ⟨c n, hRE (c n).property⟩)
      (I.mul_mem_left _ (hcall n))
  let z : ℕ → R := fun n => ⟨(u : K) * (c n : K), hscaled n⟩
  let C : UniformizerChainData (Subring.inclusion hBR π) t := {
    exponent := κ
    exponent_pos := hκ
    endpoint := z
    endpoint_ne_zero := fun n => by
      intro hz
      exact mul_ne_zero hu0 (Subtype.coe_ne_coe.mpr (hc0 n))
        (congrArg (fun a : R => (a : K)) hz)
    top := Subtype.ext htop
    step := fun n => by
      apply Subtype.ext
      change (u : K) * (c n : K) = ((u : K) * (c (n + 1) : K)) * (t n : K)
      have he := congrArg (fun a : R => (a : K)) (hstep n)
      change (c n : K) = (c (n + 1) : K) * (t n : K) at he
      rw [he, mul_assoc]
    ratio_power := hpower }
  have hcz : ∀ n, 1 ≤ realValuationOrder w (C.endpoint n : K) := by
    intro n
    change 1 ≤ realValuationOrder w ((u : K) * (c n : K))
    rw [realValuationOrder_mul w hu0 (Subtype.coe_ne_coe.mpr (hc0 n)),
      coefficient_unit_order O w hO u, zero_add]
    exact hc n
  obtain ⟨D, a, l, hDπ, hDκ, hDw, ha, ha0, has, hDz, hDt, hcert⟩ :=
    UniformizerChainData.exists_completed_shrunk_source_certificate
      B O R hBO hBR π hπ C w hO hnorm hAF ht hcz
  have hactual : ∀ n, D.twistedEndpoint (u : K) n = (c (a n) : K) := by
    intro n
    change (u : K)⁻¹ * (D.endpoint n : K) = _
    rw [hDz n]
    change (u : K)⁻¹ * ((u : K) * (c (a n) : K)) = _
    rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  refine ⟨D, a, l, hDπ, hDκ, hDw, ha, ha0, has, hactual, hDt, ?_⟩
  intro Λ hΛ
  obtain ⟨hold, hAB, _⟩ := hcert Λ hΛ
  have hzE : ∀ n, D.twistedEndpoint (u : K) n ∈ E := by
    intro n
    rw [hactual n]
    exact hRE (c (a n)).property
  have hzI : ∀ n, (⟨D.twistedEndpoint (u : K) n, hzE n⟩ : E) ∈ I := by
    intro n
    have he : (⟨D.twistedEndpoint (u : K) n, hzE n⟩ : E) =
        (⟨c (a n), hRE (c (a n)).property⟩ : E) := Subtype.ext (hactual n)
    rw [he]
    exact hcall (a n)
  exact D.conductorTwistedCertificate_of_untwisted B O E hBO hBR hRE
    (by simpa only [hDw] using hO) u huE I hIR hzE hzI Λ hΛ hAB hold

end HereditaryAtomicity.DVRBase
