import HereditaryAtomicity.PrimeCounterexample.BlockDivisorFloor
import HereditaryAtomicity.PrimeCounterexample.DivisorCutoff
import HereditaryAtomicity.PrimeCounterexample.EndpointWeakACCP
import HereditaryAtomicity.PrimeCounterexample.StageCriterion
import HereditaryAtomicity.CharTwoCounterexample.PoleLength

/-! # One-endpoint factorization over a growing algebraic constant field

A surviving geometric point need only be continued to the next ratio to be
tested. Small divisors are bounded blocks over the final constant field,
while points are tested on the finite stages over the prime field.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedEndpoints

open CharTwoCounterexample Factorization
open scoped WithZero

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] [IsDomain D]
variable {k : Type*} [Field k] [Algebra k D]
variable (A : ℕ → Subring D) (e : (i : ℕ) → A i) (y : (i : ℕ) → A (i+1))

/-- A geometric point at a finite-stage endpoint sees the specified function. -/
def Survives (p : ℕ) [Fact p.Prime] (w : D) : Prop :=
  ∃ (j : ℕ) (x : A j) (P : A j →+* AlgebraicClosure (ZMod p)),
    (x : D) = w ∧ P (e j) = 0 ∧ P x ≠ 0

/-- Data for the two ordinary branches after each preparation, in subrings
of the actual union. These maps fix all functions in the previous stage. -/
structure Lifts (p : ℕ) [Fact p.Prime] (mono : Monotone A) : Prop where
  endpoint : ∀ i (P : A i →+* AlgebraicClosure (ZMod p)), P (e i) = 0 →
    ∃ Q : A (i+1) →+* AlgebraicClosure (ZMod p),
      Q.comp (Subring.inclusion (mono (Nat.le_succ i))) = P ∧ Q (e (i+1)) = 0
  ratio : ∀ i (P : A i →+* AlgebraicClosure (ZMod p)), P (e i) = 0 →
    ∃ Q : A (i+1) →+* AlgebraicClosure (ZMod p),
      Q.comp (Subring.inclusion (mono (Nat.le_succ i))) = P ∧ Q (y i) = 0

variable {A e y}

omit [IsDomain D] in
/-- Divisibility by every late ratio is excluded even after taking an
arbitrary power of a surviving function. -/
theorem Survives.avoids_late_ratios {w : D} (hw : Survives A e p w)
    (mono : Monotone A) (lifts : Lifts A e y p mono)
    (hint : ∀ j, (A j).subtype.IsIntegral) :
    ∃ j, ∀ i ≥ j, ∀ n : ℕ, ¬ (y i : D) ∣ w^n := by
  obtain ⟨j,x,P,rfl,hP,hx⟩ := hw
  refine ⟨j,fun i hi n => ?_⟩
  obtain ⟨Q,hQ,hQy⟩ := exists_zero_ratio_point mono e lifts.endpoint hi P hP (y i) (lifts.ratio i)
  obtain ⟨U,hU⟩ := exists_extend_geometric_point_of_isIntegral (A (i+1)).subtype
    Subtype.val_injective (hint _) Q
  have hUy : U (y i : D) = 0 := (RingHom.congr_fun hU (y i)).trans hQy
  have hUx : U (x : D) = P x := (RingHom.congr_fun hU
    (Subring.inclusion (mono (hi.trans (Nat.le_succ i))) x)).trans (RingHom.congr_fun hQ x)
  rintro ⟨d, hd⟩
  exact (pow_ne_zero n (hUx.trans_ne hx)) (by rw [← map_pow, hd, map_mul, hUy, zero_mul])

/-- Positive small divisors of a power of a survivor have a uniform floor.
The coefficient field for the blocks may be an infinite algebraic extension. -/
theorem Survives.floor {w : D} (hw : Survives A e p w) (mono : Monotone A)
    (lifts : Lifts A e y p mono) (hint : ∀ j, (A j).subtype.IsIntegral)
    (L : NonnegativeAdditiveLength D) (hy : ∀ i, 0 < L.degree (y i : D))
    (small : ∀ f : D, f ≠ 0 → 0 < L.degree f → HasSmallBlockDivisors L k (fun i => (y i : D)) f)
    (n : ℕ) : HasDivisorFloor L (w^n) := by
  have hw0 : w ≠ 0 := by
    obtain ⟨j,x,P,rfl,_,hx⟩ := hw
    exact fun h => hx (by rw [show x = 0 from Subtype.ext h, map_zero])
  have hn := pow_ne_zero n hw0
  by_cases hpos : 0 < L.degree (w^n)
  · obtain ⟨j,hj⟩ := hw.avoids_late_ratios mono lifts hint
    exact hasDivisorFloor_of_smallBlocks_of_eventually_not_dvd L _ hy hn (small _ hn hpos)
      ⟨j,fun i hi => hj i hi n⟩
  · refine ⟨1,zero_lt_one,?_⟩
    rintro d ⟨c,hc⟩ hd _
    obtain ⟨hd0,hc0⟩ := mul_ne_zero_iff.mp (hc ▸ hn)
    exact (hpos (by rw [hc,L.map_mul d c hd0 hc0]; linarith [L.nonneg c hc0])).elim

/-- A radical stage endpoint detects nondivisibility on its geometric
zero fibre over the algebraic closure of the prime field. -/
theorem survives_of_not_dvd [∀ i, Algebra (ZMod p) (A i)] [∀ i, Algebra.FiniteType (ZMod p) (A i)]
    (j : ℕ) (x : A j) (hrad : IsRadical (e j)) (hx : ¬ e j ∣ x) :
    Survives A e p (x : D) := by
  obtain ⟨P,hP,hn⟩ := DivisorCutoff.exists_surviving_point_of_not_dvd
    (k' := ZMod p) (F := AlgebraicClosure (ZMod p)) hrad hx
  exact ⟨j,x,P,rfl,hP,hn⟩

/-- Strong atomicity and weak ACCP in the same union whose non-ACCP
subrings receive the individual Frobenius powers. Each prepared balanced
split only has to concern an endpoint multiple primitive in its stage. -/
theorem factorization_of_endpoint_splits [CharP D p] [Algebra (ZMod p) D]
    [∀ i, Algebra (ZMod p) (A i)] [∀ i, Algebra.FiniteType (ZMod p) (A i)]
    [∀ i, IsIntegrallyClosed (A i)] (mono : Monotone A) (cover : ∀ x : D, ∃ j, x ∈ A j)
    (hint : ∀ j, (A j).subtype.IsIntegral) (lifts : Lifts A e y p mono)
    (hrad : ∀ j, IsRadical (e j)) (he : ∀ j, (e j : D) ≠ 0)
    (hrec : ∀ j, (e j : D) = (e (j+1) : D) * (y j : D))
    (L : NonnegativeAdditiveLength D) (hy : ∀ i, 0 < L.degree (y i : D))
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (small : ∀ f : D, f ≠ 0 → 0 < L.degree f → HasSmallBlockDivisors L k (fun i => (y i : D)) f)
    (v : (i : ℕ) → Valuation (FractionRing (A i)) ℤᵐ⁰)
    (hpole : ∀ i (x : A i), ¬ IsIntegral (ZMod p) (x : D) →
      0 < ((v i) (algebraMap (A i) _ x)).log)
    (split : ∀ i (z : A i), (∀ w : FractionRing (A i), w ^ p ≠ algebraMap (A i) _ z) → e i ∣ z →
      ∃ (b c : D) (m n : ℕ), b*c = z ∧ ¬ p ∣ m ∧ p ∣ m+n ∧ b^m+c^n=1 ∧
        Survives A e p b ∧ Survives A e p c)
    (ret : ∀ S : Subring D, ¬ WfDvdMonoid S → ∀ z : D, ∃ h, z^(p^h) ∈ S) :
    IsHereditarilyAtomic D ∧ IsWeakACCP D ∧ IsStronglyAtomicDomain D ∧
      StrictMono (fun j => Ideal.span {(e j : D)}) ∧ ¬ WfDvdMonoid D := by
  have ha : IsHereditarilyAtomic D := by
    apply isHereditarilyAtomic_of_stage_splits L hconst A v _ (Survives A e p) _ _ ret
    · intro u hu
      obtain ⟨i,hi⟩ := cover u
      exact ⟨i,⟨u,hi⟩,rfl,hpole i ⟨u,hi⟩ hu⟩
    · exact fun w h a => h.floor mono lifts hint L hy small (p^a)
    · exact fun i z hp hs => split i z hp (by_contra fun h => hs (survives_of_not_dvd i z (hrad i) h))
  have hw : IsWeakACCP D := by
    apply isWeakACCP_of_endpoint_divisor_floor ha.isAtomicDomain L A e _ he _ _
    · intro s _
      choose t ht using cover
      exact ⟨s.sup t,fun x hx => mono (Finset.le_sup (f := t) hx) (ht x)⟩
    · intro j
      have hn := right_ne_zero_of_mul ((hrec j).symm.trans_ne (he j))
      rw [hrec, L.map_mul _ _ (he _) hn]
      exact add_pos_of_nonneg_of_pos (L.nonneg _ (he _)) (hy j)
    · intro i q hq
      have hs := survives_of_not_dvd (p := p) i q (hrad i) hq
      obtain ⟨δ,hδ,hf⟩ := hs.floor mono lifts hint L hy small 1
      rw [pow_one] at hf
      refine ⟨min δ 1,lt_min hδ zero_lt_one,fun d hd hdiv hnu => ?_⟩
      by_cases hlt : L.degree d < 1
      · exact (min_le_left ..).trans (hf d hdiv (lt_of_le_of_ne (L.nonneg d hd)
          (fun hz => hnu ((hconst _ hd hz.symm).isUnit hd))) hlt)
      · exact (min_le_right ..).trans (le_of_not_gt hlt)
  exact ⟨ha,hw,hw.isStronglyAtomicDomain,endpoint_chain L _ _ he hy hrec⟩

end HereditaryAtomicity.PrimeCounterexample.MixedEndpoints
