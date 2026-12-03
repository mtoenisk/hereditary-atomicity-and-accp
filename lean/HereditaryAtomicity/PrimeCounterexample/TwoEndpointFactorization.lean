import HereditaryAtomicity.PrimeCounterexample.TwoEndpointUnion
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointBudget

/-! # Finite common divisors and the two bad ACCP residuals on the scheduled union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run

open CharTwoCounterexample Factorization

variable {Ω F k σ : Type*} [Field Ω] [Field F] [IsAlgClosed F] [Field k]
    {p : ℕ} {field : σ → IntermediateField k (AlgebraicClosure k)}
    {view : σ → Stage Ω} {eligible : σ → Ω → Prop} (T : Run field view eligible p F)

/-- A finite arithmetic stage inside the domain on which factorization is tested. -/
def subring (i : ℕ) : Subring T.domain := (T.inc i).range

def equiv (i : ℕ) : (T.atStage i).ring ≃+* T.subring i :=
  RingEquiv.ofBijective (T.inc i).rangeRestrict ⟨fun _ _ h => Subtype.ext
    (congrArg (fun z : T.subring i => ((z : T.domain) : Ω)) h), (T.inc i).rangeRestrict_surjective⟩

theorem subring_mono : Monotone T.subring := by
  rintro i j hij x ⟨a,rfl⟩
  exact ⟨Subring.inclusion (T.mono hij) a,rfl⟩

theorem subtype_integral (i : ℕ) : (T.subring i).subtype.IsIntegral :=
  RingHom.IsIntegral.tower_top (T.equiv i).toRingHom (T.subring i).subtype (T.inc_integral i)

theorem covers (s : Finset T.domain) : ∃ n, ∀ x ∈ s, x ∈ T.subring n := by
  obtain ⟨n,h⟩ := StageUnion.exists_stage T.rings s
  exact ⟨n,fun x hx => ⟨⟨(x : Ω),h x hx⟩,rfl⟩⟩

def marked (i : ℕ) (b : Bool) : T.subring i := T.equiv i ((T.atStage i).endpoint b)
def raw (i : ℕ) : T.subring (i+1) := T.equiv (i+1) ((T.atStage (i+1)).ratio)

/-- The two geometric choices above the selected seed zero, after passage
to the actual union's stage subrings. -/
theorem zero_lifts (i : ℕ) (P : T.subring i →+* F) (hP : P (T.marked i (decide (i%2=1))) = 0) :
    (∃ Q : T.subring (i+1) →+* F, Q.comp (Subring.inclusion (T.subring_mono (Nat.le_succ i))) = P ∧
      Q (T.marked (i+1) (decide (i%2=1))) = 0) ∧
    (∃ Q : T.subring (i+1) →+* F, Q.comp (Subring.inclusion (T.subring_mono (Nat.le_succ i))) = P ∧
      Q (T.raw i) = 0) := by
  let P' := P.comp (T.equiv i).toRingHom
  obtain ⟨⟨V,hV,hx⟩,⟨W,hW,hy⟩⟩ := (T.ordinary i).lifts P' hP
  let E := T.equiv (i+1)
  have back (J : (T.atStage (i+1)).ring →+* F) (hJ : J.comp (Subring.inclusion (T.ordinary i).le) = P') :
      (J.comp E.symm.toRingHom).comp (Subring.inclusion (T.subring_mono (Nat.le_succ i))) = P := by
    ext a
    obtain ⟨u,rfl⟩ := (T.equiv i).surjective a
    change J (E.symm (E (Subring.inclusion (T.ordinary i).le u))) = P _
    rw [E.symm_apply_apply]
    exact RingHom.congr_fun hJ u
  refine ⟨⟨V.comp E.symm.toRingHom,back V hV,?_⟩,⟨W.comp E.symm.toRingHom,back W hW,?_⟩⟩
  · change V (E.symm (E _)) = 0; rwa [E.symm_apply_apply]
  · change W (E.symm (E _)) = 0; rwa [E.symm_apply_apply]

/-- The old seed fibre stays radical and each endpoint divides its pullback. -/
theorem marked_radical (i : ℕ) (b : Bool)
    (hseed : (T.atStage 0).endpoint b ≠ 0)
    (hred : IsRadical (Subring.inclusion (T.mono (Nat.zero_le i)) ((T.atStage 0).endpoint b))) :
    IsRadical (T.marked i b) := by
  let E := T.equiv i
  have h := T.endpoint_radical i b hseed hred
  intro n x hx
  have hh := map_dvd E.symm.toRingHom hx
  change E.symm (E _) ∣ E.symm (x^n) at hh
  rw [E.symm_apply_apply, map_pow] at hh
  change E ((T.atStage i).endpoint b) ∣ x
  exact (by simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
    using map_dvd E.toRingHom (h n _ hh))

/-- On the embedded endpoints the actual product equation and the pole
fraction give the strict, uniform bounds for both colours and every ratio. -/
theorem pole_budget (L : NonnegativeAdditiveLength T.domain)
    (hn : ∀ b, (T.atStage 0).endpoint b ≠ 0)
    (m M : ℕ → ℕ) (hm : ∀ i, 0 < m i) (hM : ∀ i, 2^(i+4)*m i < M i)
    (h8 : ∀ b, L.degree (T.ep 0 b) = 8)
    (hratio : ∀ i, L.degree (T.y i) = L.degree (T.ep i (decide (i%2=1))) * m i / M i) (i : ℕ) :
    (∀ b, 7 < L.degree (T.ep i b) ∧ L.degree (T.ep i b) ≤ 8) ∧
      0 < L.degree (T.y i) ∧ L.degree (T.y i) < 1/(2 : ℝ)^(i+1) := by
  have ep0 := T.ep_ne_zero hn
  have hrec (i : ℕ) : L.degree (T.ep (i+1) (decide (i%2=1))) =
      L.degree (T.ep i (decide (i%2=1))) - L.degree (T.y i) := by
    have h := T.split i
    dsimp only at h
    have hy := right_ne_zero_of_mul (h.symm.trans_ne (ep0 i _))
    rw [h,L.map_mul _ _ (ep0 (i+1) _) hy]; abel
  have size := two_endpoint_budget (fun i => decide (i%2=1)) m M (fun i b => L.degree (T.ep i b))
    (fun i => L.degree (T.y i)) h8 hm hM (fun i c hc => congrArg L.degree (T.keep i hc)) hrec hratio
  exact size i

/-- The signed-pole relation for the ratio, the dyadic degree choice, and
the two protected seed fibres give strong atomicity and failure of weak ACCP
in the actual union once hereditary atomicity and small-block descent hold. -/
theorem factorization_properties {K k₀ : Type*} [Field K] [Algebra K T.domain]
    [Field k₀] [Algebra k₀ F] [∀ i, Algebra k₀ (T.subring i)] [∀ i, Algebra.FiniteType k₀ (T.subring i)]
    (hHA : IsHereditarilyAtomic T.domain) (L : NonnegativeAdditiveLength T.domain)
    (hsize : ∀ x : T.domain, x ≠ 0 → ¬ IsUnit x → 0 < L.degree x)
    (hn : ∀ b, (T.atStage 0).endpoint b ≠ 0)
    (hdiff : (T.atStage 0).endpoint true = (T.atStage 0).endpoint false-1)
    (hrad : ∀ i b, IsRadical (Subring.inclusion (T.mono (Nat.zero_le i)) ((T.atStage 0).endpoint b)))
    (m M : ℕ → ℕ) (hm : ∀ i, 0 < m i) (hM : ∀ i, 2^(i+4)*m i < M i)
    (h8 : ∀ b, L.degree (T.ep 0 b) = 8)
    (hratio : ∀ i, L.degree (T.y i) = L.degree (T.ep i (decide (i%2=1))) * m i / M i)
    (hsmall : ∀ w : T.domain, w ≠ 0 → 0 < L.degree w → HasSmallBlockDivisors L K T.y w) :
    (∀ s : Finset T.domain, s.Nonempty → (∀ x ∈ s, x ≠ 0) → ∃ d : T.domain, IsMaximalCommonDivisor s d) ∧
      IsStronglyAtomicDomain T.domain ∧ ¬ IsWeakACCP T.domain := by
  have ep0 := T.ep_ne_zero hn
  have size := T.pole_budget L hn m M hm hM h8 hratio
  apply two_endpoint_properties_of_geometric_lifts (k := K) (k₀ := k₀) (F := F) hHA L hsize
    T.subring T.subring_mono T.subtype_integral (fun s _ => T.covers s) T.marked T.raw ep0
    (fun i b => (by norm_num : (0:ℝ)<7).trans ((size i).1 b).1) (fun i => (size i).2.1)
    (fun i b => T.marked_radical i b (hn b) (hrad i b)) _ (fun i c hc => T.keep i hc) T.split
    (fun i P hp => (T.zero_lifts i P hp).1) (fun i P hp => (T.zero_lifts i P hp).2) hsmall
  change T.inc 0 _ = T.inc 0 _ - 1
  rw [hdiff,map_sub,map_one]

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run
