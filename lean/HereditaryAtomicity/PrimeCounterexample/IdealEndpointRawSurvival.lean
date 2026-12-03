import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRepairs
import HereditaryAtomicity.PrimeCounterexample.BlockDivisorFloor
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointFairSchedule

/-! # Survivor floors on the arithmetic marked union

Small divisor blocks may be established on models over the final constant
field. Their divisors and their floors live in the union, where the active
points of the original finite-field stages suffice to exclude late ratios.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival

open CharTwoCounterexample Filter
open scoped WithZero

variable {D F : Type*} [CommRing D] [IsDomain D] [Field F] [IsAlgClosed F]
variable (A : ℕ → Subring D) (mono : Monotone A) (J : ∀ i, Ideal (A i))

/-- A raw arithmetic point detecting the element on its marked fibre. -/
def RawSurvives (w : D) : Prop := ∃ i, ∃ x : A i, ∃ φ : A i →+* F,
    (x : D) = w ∧ J i ≤ RingHom.ker φ ∧ φ x ≠ 0

omit [IsDomain D] in
/-- Active lifts and the zero-ratio lifts on finite arithmetic stages
exclude all sufficiently late ratios from every power of the survivor. -/
theorem raw_eventually_not_dvd (y : ℕ → D) (hy : ∀ i, y i ∈ A (i+1))
    (hint : ∀ i, (A i).subtype.IsIntegral)
    (keep : ∀ i (φ : A i →+* F), J i ≤ RingHom.ker φ → ∃ ψ : A (i+1) →+* F,
      ψ.comp (Subring.inclusion (mono (Nat.le_succ i))) = φ ∧ J (i+1) ≤ RingHom.ker ψ)
    (kill : ∀ i (φ : A i →+* F), J i ≤ RingHom.ker φ → ∃ ψ : A (i+1) →+* F,
      ψ.comp (Subring.inclusion (mono (Nat.le_succ i))) = φ ∧ ψ ⟨y i,hy i⟩ = 0)
    {w : D} (hw : RawSurvives (F := F) A J w) :
    ∃ j, ∀ i ≥ j, ∀ n : ℕ, ¬ y i ∣ w^n := by
  obtain ⟨j,x,P,rfl,hP,hx⟩ := hw
  refine ⟨j,fun i h n hd => ?_⟩
  obtain ⟨Q,hQ,hJ⟩ := exists_point_over_of_step mono (fun n P => J n ≤ RingHom.ker P) keep h P hP
  obtain ⟨T,hT,ht⟩ := kill i Q hJ
  obtain ⟨v,hv⟩ := exists_extend_geometric_point_of_isIntegral (A (i+1)).subtype Subtype.val_injective (hint _) T
  have hxv : v (x : D) = P x := (RingHom.congr_fun hv (Subring.inclusion (mono (h.trans (Nat.le_succ i))) x)).trans
    ((RingHom.congr_fun hT (Subring.inclusion (mono h) x)).trans (RingHom.congr_fun hQ x))
  have hyv : v (y i) = 0 := (RingHom.congr_fun hv ⟨y i,hy i⟩).trans ht
  obtain ⟨b,hb⟩ := hd
  have h := congrArg v hb
  rw [map_pow,map_mul,hxv,hyv,zero_mul] at h
  exact (pow_ne_zero n hx) h

/-- A single lower bound for the positive small divisors of each surviving
power uses the same scalar field as the block theorem on the union. -/
theorem raw_survivor_floor {k : Type*} [Field k] [Algebra k D]
    (L : NonnegativeAdditiveLength D) (y : ℕ → D) (hpos : ∀ i, 0 < L.degree (y i))
    (small : ∀ w : D, w ≠ 0 → 0 < L.degree w → HasSmallBlockDivisors L k y w)
    (hy : ∀ i, y i ∈ A (i+1)) (hint : ∀ i, (A i).subtype.IsIntegral)
    (keep : ∀ i (φ : A i →+* F), J i ≤ RingHom.ker φ → ∃ ψ : A (i+1) →+* F,
      ψ.comp (Subring.inclusion (mono (Nat.le_succ i))) = φ ∧ J (i+1) ≤ RingHom.ker ψ)
    (kill : ∀ i (φ : A i →+* F), J i ≤ RingHom.ker φ → ∃ ψ : A (i+1) →+* F,
      ψ.comp (Subring.inclusion (mono (Nat.le_succ i))) = φ ∧ ψ ⟨y i,hy i⟩ = 0)
    {w : D} (hw : RawSurvives (F := F) A J w) (n : ℕ) : HasDivisorFloor L (w^n) := by
  obtain ⟨j₀,avoid⟩ := raw_eventually_not_dvd A mono J y hy hint keep kill hw
  obtain ⟨j,x,P,hx,_,hn⟩ := hw
  have hnz : w ≠ 0 := hx ▸ (fun h => hn (by rw [show x=0 from Subtype.ext h,map_zero]))
  have hpow := pow_ne_zero n hnz
  by_cases hp : 0 < L.degree (w^n)
  · exact hasDivisorFloor_of_smallBlocks_of_eventually_not_dvd L y hpos hpow (small _ hpow hp)
      ⟨j₀,fun i hi => avoid i hi n⟩
  · refine ⟨1,zero_lt_one,?_⟩
    rintro d ⟨c,hc⟩ hd _
    obtain ⟨hd0,hc0⟩ := mul_ne_zero_iff.mp (hc ▸ hpow)
    exact (hp (by rw [hc,L.map_mul d c hd0 hc0]; linarith [L.nonneg c hc0])).elim

/-- Each individual input primitive on a stage stays primitive on all later
arithmetic fraction fields when the transitions are separable. -/
theorem primitive_on_later (p : ℕ) [Fact p.Prime] [CharP D p]
    (incl : ∀ i, FractionRing (A i) →+* FractionRing (A (i+1)))
    (comm : ∀ i (x : A i), incl i (algebraMap _ _ x) =
      algebraMap _ _ (Subring.inclusion (mono (Nat.le_succ i)) x))
    (sep : ∀ i, letI := (incl i).toAlgebra
      Algebra.IsSeparable (FractionRing (A i)) (FractionRing (A (i+1))))
    {i j : ℕ} (hij : i ≤ j) {w : A i}
    (hw : ∀ z : FractionRing (A i), z^p ≠ algebraMap (A i) _ w) :
    ∀ z : FractionRing (A j), z^p ≠ algebraMap _ _ (Subring.inclusion (mono hij) w) := by
  induction j,hij using Nat.le_induction with
  | base => exact hw
  | succ j hj ih =>
    let := (incl j).toAlgebra
    let : CharP (A j) p := (A j).subtype.charP Subtype.val_injective p
    let : CharP (FractionRing (A j)) p := IsFractionRing.charP_of_isFractionRing (A j) p
    let : Algebra.IsSeparable (FractionRing (A j)) (FractionRing (A (j+1))) := sep j
    intro z
    have H := primitive_algebraMap_of_isSeparable p _ _ ih z
    change z^p ≠ incl j (algebraMap _ _ _) at H
    rw [comm] at H
    exact H

/-- A job is eligible once the raw stage contains its input and sees the
permanent size threshold and primitive fraction-field condition. -/
def RawEligible (p : ℕ) (L : NonnegativeAdditiveLength D) (threshold : ℝ) (i : ℕ) (w : D) : Prop :=
  ∃ a : A i, (a : D) = w ∧ threshold ≤ L.degree w ∧ ∀ z : FractionRing (A i), z^p ≠ algebraMap _ _ a

/-- A fair marked run serves every primitive input in its current marked
ideal, using the permanent numerical ideal floor through later stages. -/
theorem job_of_marked (p : ℕ) [Fact p.Prime] [CharP D p]
    (L : NonnegativeAdditiveLength D) (threshold : ℝ) (job : ℕ → Option D)
    (fair : ∀ w, (∃ j, ∀ i ≥ j, RawEligible A p L threshold i w) → ∃ i, job i = some w)
    (incl : ∀ i, FractionRing (A i) →+* FractionRing (A (i+1)))
    (comm : ∀ i (x : A i), incl i (algebraMap _ _ x) =
      algebraMap _ _ (Subring.inclusion (mono (Nat.le_succ i)) x))
    (sep : ∀ i, letI := (incl i).toAlgebra
      Algebra.IsSeparable (FractionRing (A i)) (FractionRing (A (i+1))))
    (hJ : ∀ i (x : A i), x ≠ 0 → x ∈ J i → threshold ≤ L.degree (x : D))
    {i : ℕ} (w : A i) (hw : w ∈ J i) (hp : ∀ z : FractionRing (A i), z^p ≠ algebraMap _ _ w) :
    ∃ j, job j = some (w : D) := by
  have hn : w ≠ 0 := fun h => hp 0 (by rw [h,map_zero,zero_pow (Fact.out : p.Prime).ne_zero])
  apply fair
  exact ⟨i,fun j hij => ⟨Subring.inclusion (mono hij) w,rfl,hJ i w hn hw,
    primitive_on_later A mono p incl comm sep hij hp⟩⟩


/-- Raw finite-type stages can supply the active points and repair jobs,
while the union's block theorem is expressed over a larger constant field.
In particular the cofinality statement on jobs concerns only actual
primitive elements of the raw arithmetic fraction fields. -/
theorem hereditary_of_fair_marked_stages {k k₀ : Type*} [Field k] [Field k₀]
    [Algebra k D] [Algebra k₀ F] [∀ i, Algebra k₀ (A i)] [∀ i, Algebra.FiniteType k₀ (A i)]
    (p : ℕ) [Fact p.Prime] [CharP D p] [Algebra (ZMod p) D] [∀ i, IsIntegrallyClosed (A i)]
    (L : NonnegativeAdditiveLength D) (y : ℕ → D) (hpos : ∀ i, 0 < L.degree (y i))
    (small : ∀ w : D, w ≠ 0 → 0 < L.degree w → HasSmallBlockDivisors L k y w)
    (hy : ∀ i, y i ∈ A (i+1)) (hint : ∀ i, (A i).subtype.IsIntegral)
    (keep : ∀ i (φ : A i →+* F), J i ≤ RingHom.ker φ → ∃ ψ : A (i+1) →+* F,
      ψ.comp (Subring.inclusion (mono (Nat.le_succ i))) = φ ∧ J (i+1) ≤ RingHom.ker ψ)
    (kill : ∀ i (φ : A i →+* F), J i ≤ RingHom.ker φ → ∃ ψ : A (i+1) →+* F,
      ψ.comp (Subring.inclusion (mono (Nat.le_succ i))) = φ ∧ ψ ⟨y i,hy i⟩ = 0)
    (pole : (i : ℕ) → Valuation (FractionRing (A i)) ℤᵐ⁰)
    (hstage : ∀ z : D, ¬ IsIntegral (ZMod p) z → ∃ i, ∃ a : A i,
      (a : D) = z ∧ 0 < (pole i (algebraMap (A i) _ a)).log)
    (hrad : ∀ i, (J i).IsRadical) (threshold : ℝ)
    (hJ : ∀ i (x : A i), x ≠ 0 → x ∈ J i → threshold ≤ L.degree (x : D))
    (incl : ∀ i, FractionRing (A i) →+* FractionRing (A (i+1)))
    (comm : ∀ i (x : A i), incl i (algebraMap _ _ x) =
      algebraMap _ _ (Subring.inclusion (mono (Nat.le_succ i)) x))
    (sep : ∀ i, letI := (incl i).toAlgebra
      Algebra.IsSeparable (FractionRing (A i)) (FractionRing (A (i+1))))
    (job : ℕ → Option D)
    (fair : ∀ w, (∃ j, ∀ i ≥ j, RawEligible A p L threshold i w) → ∃ i, job i = some w)
    (children : ∀ i z, job i = some z → ∃ (b c : D) (m n : ℕ),
      b*c=z ∧ ¬ p ∣ m ∧ p ∣ m+n ∧ b^m+c^n=1 ∧ RawSurvives (F := F) A J b ∧ RawSurvives (F := F) A J c)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (hreturn : ∀ S : Subring D, ¬ WfDvdMonoid S → ∀ z : D, ∃ n, z^(p^n) ∈ S) :
    Factorization.IsHereditarilyAtomic D := by
  apply isHereditarilyAtomic_of_stage_splits L hconst A pole hstage (RawSurvives (F := F) A J)
    (fun w hw a => raw_survivor_floor A mono J L y hpos small hy hint keep kill hw (p^a)) _ hreturn
  intro i w hp hn
  have hw : w ∈ J i := (mem_iff_vanishes (k := k₀) (F := F) (J i) (hrad i) w).mpr (by
    intro φ hφ
    by_contra! h
    exact hn ⟨i,w,φ.toRingHom,rfl,hφ,h⟩)
  obtain ⟨j,hj⟩ := job_of_marked A mono J p L threshold job fair incl comm sep hJ w hw hp
  exact children j w hj

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival
