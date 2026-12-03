import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSchedule

/-! # Endpoint divisors and factorization on the actual alternating union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run

open CharTwoCounterexample Factorization

variable {Ω F k σ : Type*} [Field Ω] [Field F] [IsAlgClosed F] [Field k]
    {p : ℕ} {field : σ → IntermediateField k (AlgebraicClosure k)}
    {view : σ → Stage Ω} {eligible : σ → Ω → Prop} (T : Run field view eligible p F)

abbrev atStage (i : ℕ) := view (T.stage i)

theorem ordinary (i : ℕ) : Ordinary F (T.atStage i) (T.atStage (i+1)) (decide (i%2=1)) := (T.round i).ordinary

theorem mono : Monotone (fun i => (T.atStage i).ring) :=
  monotone_nat_of_le_succ (fun i => (T.ordinary i).le)

def rings : ℕ →o Subalgebra ℤ Ω :=
  ⟨fun i => subalgebraOfSubring (T.atStage i).ring, T.mono⟩

abbrev domain := StageUnion.ring T.rings

abbrev inc (i : ℕ) : (T.atStage i).ring →+* T.domain := (StageUnion.inclusion T.rings i).toRingHom

theorem inc_integral (i : ℕ) : (T.inc i).IsIntegral := by
  intro z
  obtain ⟨n,hn⟩ := (StageUnion.mem_ring T.rings).mp z.property
  let j := max i n
  let x : T.rings j := ⟨z,T.rings.monotone (Nat.le_max_right ..) hn⟩
  let h : i ≤ j := Nat.le_max_left ..
  have hint := DivisorCutoff.isIntegral_stage_inclusion T.rings (fun n => (T.ordinary n).integral) h
  exact (hint x).map (T.inc j)

def ep (i : ℕ) (b : Bool) : T.domain := T.inc i ((T.atStage i).endpoint b)
def y (i : ℕ) : T.domain := T.inc (i+1) ((T.atStage (i+1)).ratio)

theorem keep (i : ℕ) {c : Bool} (hc : c ≠ decide (i % 2 = 1)) : T.ep (i+1) c = T.ep i c :=
  Subtype.ext ((T.ordinary i).keep c hc)

theorem split (i : ℕ) : let b := decide (i%2 = 1)
    T.ep i b = T.ep (i+1) b * T.y i := Subtype.ext (T.ordinary i).split

/-- In every stage each marked endpoint divides its own original seed. -/
theorem endpoint_dvd_seed (i : ℕ) (b : Bool) :
    (T.atStage i).endpoint b ∣ Subring.inclusion (T.mono (Nat.zero_le i)) ((T.atStage 0).endpoint b) := by
  induction i with
  | zero => exact dvd_refl _
  | succ i ih =>
    let j := Subring.inclusion (T.ordinary i).le
    apply dvd_trans _ (map_dvd j ih)
    by_cases h : b = decide (i%2=1)
    · subst b
      exact ⟨(T.atStage (i+1)).ratio, Subtype.ext (T.ordinary i).split⟩
    · exact dvd_of_eq (Subtype.ext ((T.ordinary i).keep b h))

/-- Marking the two seed divisors throughout the tower guarantees radicality
of both current endpoints, including every retained one. -/
theorem endpoint_radical (i : ℕ) (b : Bool)
    (hn : (T.atStage 0).endpoint b ≠ 0)
    (hr : IsRadical (Subring.inclusion (T.mono (Nat.zero_le i)) ((T.atStage 0).endpoint b))) :
    IsRadical ((T.atStage i).endpoint b) :=
  hr.of_dvd ((map_ne_zero_iff _ (Subring.inclusion_injective _)).mpr hn) (T.endpoint_dvd_seed i b)

theorem ep_ne_zero (hseed : ∀ b, (T.atStage 0).endpoint b ≠ 0) (i : ℕ) (b : Bool) :
    T.ep i b ≠ 0 := by
  have hs := (map_ne_zero_iff _ (Subring.inclusion_injective (T.mono (Nat.zero_le i)))).mpr (hseed b)
  exact (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr
    (ne_zero_of_dvd_ne_zero hs (T.endpoint_dvd_seed i b))

/-- The two explicit seed chains already force failure of weak ACCP without
any factorization or hereditary-atomicity assumption on the union. -/
theorem not_weakACCP (L : NonnegativeAdditiveLength T.domain)
    (hseed : ∀ b, (T.atStage 0).endpoint b ≠ 0)
    (hdiff : (T.atStage 0).endpoint true = (T.atStage 0).endpoint false - 1)
    (hy : ∀ i, 0 < L.degree (T.y i)) : ¬ IsWeakACCP T.domain := by
  have h := strict_chains_of_alternating_steps L T.ep T.y (T.ep_ne_zero hseed) hy
    (fun i _ hc => T.keep i hc) T.split
  have hseed' : T.ep 0 true = T.ep 0 false - 1 := by
    change T.inc 0 _ = T.inc 0 _ - 1
    rw [hdiff, map_sub, map_one]
  exact not_weakACCP_of_two_endpoints _ (h false) (hseed' ▸ h true)

/-- Each union-primitive element of size at least five is served exactly once,
even if the common overfield contains all its roots. -/
theorem serves_primitive (L : NonnegativeAdditiveLength T.domain)
    (size : ∀ s, (view s).ring → ℝ)
    (hel : ∀ i w, eligible (T.stage i) w ↔ Eligible p (T.atStage i) (size (T.stage i)) w)
    (hs : ∀ i a, size (T.stage i) a = L.degree (T.inc i a))
    (x : T.domain) (h5 : 5 ≤ L.degree x)
    (hprimitive : ∀ t : FractionRing T.domain, t^p ≠ algebraMap T.domain _ x) :
    ∃! i, T.job i = some (x : Ω) := by
  obtain ⟨j,hj⟩ := (StageUnion.mem_ring T.rings).mp x.property
  obtain ⟨i,hi⟩ := T.fair x ⟨j, fun n hn => by
    let a : (T.atStage n).ring := ⟨x,T.mono hn hj⟩
    have ha : T.inc n a = x := rfl
    apply (hel n _).mpr
    refine ⟨a,rfl,by simpa only [hs,ha] using h5,?_⟩
    let f := (algebraMap T.domain (FractionRing T.domain)).comp (T.inc n)
    have hinj : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun z : T.domain => (z : Ω))
      (IsFractionRing.injective T.domain (FractionRing T.domain) h))
    let φ : FractionRing (T.atStage n).ring →+* FractionRing T.domain := IsFractionRing.lift hinj
    intro t ht
    apply hprimitive (φ t)
    rw [← map_pow,ht]
    exact IsFractionRing.lift_algebraMap hinj a⟩
  exact ⟨i,hi,fun j hj => T.unique j i x hj hi⟩

/-- Normality of the actual union follows from normality on the finite stages. -/
theorem normal (hn : ∀ i, IsIntegrallyClosed (T.atStage i).ring) : IsIntegrallyClosed T.domain :=
  StageUnion.integrallyClosed T.rings hn

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run
