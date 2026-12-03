import HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedTwistCount

/-! # Counting one twisted frame for each distinct orbit polynomial

The adaptive schedule records every protected evaluation. Different evaluations
can have the same descended orbit polynomial. Requiring irreducibility once
for each such polynomial gives exactly the same set of cubic parameters.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice

open Polynomial Module IntermediateField MixedSpecialization MixedChebotarevTwists
open scoped Polynomial

section Representatives

variable {I T : Type*} [Fintype I] (f : I → T)

/-- Pick a representative in each fibre, including when there are no indices. -/
private def repr (q : Set.range f) : I := q.property.choose

omit [Fintype I] in
private theorem repr_spec (q : Set.range f) : f (repr f q) = q.val := q.property.choose_spec

open Classical in
def representatives : Finset I :=
  Finset.univ.image (fun i => repr f ⟨f i,i,rfl⟩)

theorem representatives_cover (i : I) : ∃ j ∈ representatives f, f j = f i := by
  classical
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), repr_spec f ⟨f i,i,rfl⟩⟩

theorem representatives_injOn : Set.InjOn f (representatives f : Set I) := by
  classical
  rintro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  apply congrArg (repr f)
  apply Subtype.ext
  exact (repr_spec f ⟨f i,i,rfl⟩).symm.trans (hab.trans (repr_spec f ⟨f j,j,rfl⟩))

variable {K : Type*} [Field K] [Fintype K]

theorem irreducibleCubics_representatives (O : I → K[X][X]) :
    irreducibleCubics (fun i : representatives O => O i.val) = irreducibleCubics O := by
  classical
  ext c
  simp only [mem_irreducibleCubics]
  constructor
  · rintro ⟨hc, hi⟩
    refine ⟨hc, fun i => ?_⟩
    obtain ⟨j, hj, hji⟩ := representatives_cover O i
    exact hji ▸ hi ⟨j,hj⟩
  · rintro ⟨hc, hi⟩
    exact ⟨hc, fun i => hi i.val⟩

end Representatives

variable {A k Ω : Type*} [CommRing A] [Field k] [Finite k] [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] (P : Labels A Ω)

section Field

variable (K : IntermediateField k Ω) [FiniteDimensional k K]

local instance finiteConstants : Finite K := Module.finite_of_finite k
local instance finiteLabel (u : P.points) : FiniteDimensional K (coords P K {u.val}) :=
  finiteDimensional_adjoin fun x _ => (Algebra.IsIntegral.isIntegral (R := k) x).tower_top
local instance finiteLabelRing (u : P.points) : Finite (coords P K {u.val}) :=
  Module.finite_of_finite K
local instance fintypeConstants : Fintype K := Fintype.ofFinite _

/-- The orbit polynomial over the new constants of one scheduled evaluation. -/
def orbitAt (m n : ℕ) (u : P.points) : K[X][X] :=
  labelOrbit (K := K) (fun j : P.points => coords P K {j.val})
    (fun j => point P K j.val P.e) (fun j => point P K j.val P.w)
    (fun j (a : P.slots) => point P K j.val (P.tags a)) Subtype.val m n u

open Classical in
/-- Arithmetic Frobenius frames at one representative of each distinct
orbit polynomial over the selected finite constant field. -/
def representativeTwist (m n : ℕ) : Type _ :=
  let R := representatives (orbitAt P K m n)
  let L (j : R) := ↥(coords P K {j.val.val})
  let e (j : R) := point P K j.val.val P.e
  let w (j : R) := point P K j.val.val P.w
  let h (j : R) (a : P.slots) := point P K j.val.val (P.tags a)
  orbitCubicTwist (K := K) L (taggedOrbitGraphs L e w h Subtype.val m n)
    (fun j => if e j = 0 then n else m+n)

/-- The actual frame count controls the cubic count on the full request,
even when different old points give the same irreducibility condition. -/
theorem card_representativeTwist_le (m n : ℕ) (hn : 6 < n) (hs : ∀ j ∈ P.slots, j < n) :
    Nat.card (representativeTwist P K m n) ≤ (m+n)^P.points.card * (goodCubics P K m n).card := by
  classical
  let O := orbitAt P K m n
  let R := representatives O
  let L (j : R) := ↥(coords P K {j.val.val})
  let e (j : R) := point P K j.val.val P.e
  let w (j : R) := point P K j.val.val P.w
  let h (j : R) (a : P.slots) := point P K j.val.val (P.tags a)
  let d (j : R) := if e j = 0 then n else m+n
  have hd (j : R) : 0 < d j := by dsimp [d]; split <;> omega
  let G := taggedOrbitGraphs L e w h Subtype.val m n
  have hm (c : Parameters K) (j : R) :
      ((G j).eval ((polynomial c).map (algebraMap K (L j)))).IsMonicOfDegree (d j) := by
    let φ := algebraMap K (L j)
    have hc : (polynomial c).map φ = MixedOrdinary.cubic (φ c.1) (φ c.2.1)
        (φ c.2.2.1) (φ c.2.2.2) := by simp [polynomial, MixedOrdinary.cubic]
    rw [show G j = taggedOrbitGraphs L e w h Subtype.val m n j from rfl, taggedOrbitGraphs, hc, eval_graph_cubic]
    have ht := taggedFibre_isMonicOfDegree (e j) (w j) (h j) Subtype.val
      (φ c.1) (φ c.2.1) (φ c.2.2.1) (φ c.2.2.2) (m := m) hn (fun a : P.slots => hs a a.property)
    by_cases hz : e j = 0 <;> simpa only [d, hz, ite_true, ite_false] using ht
  have he := card_orbitCubicTwist (K := K) L G d hd hm
  change Nat.card (representativeTwist P K m n) =
    (irreducibleCubics (fun j : R => O j.val)).card * ∏ j : R, d j at he
  rw [irreducibleCubics_representatives O] at he
  have hdeg : (∏ j : R, d j) ≤ (m+n)^P.points.card := by
    calc
      _ ≤ ∏ _j : R, (m+n) := Finset.prod_le_prod (fun j _ => by dsimp [d]; split <;> omega)
      _ = (m+n)^R.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by
        simpa only [Finset.card_univ, Fintype.card_coe] using Finset.card_le_card (Finset.subset_univ R))
  rw [he, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hdeg

end Field

/-- An eventual half-main-term lower bound on the representative frames
supplies the literal arithmetic premise of the adaptive mixed tower. -/
theorem uniformEntin_of_representativeTwists {m n B period : ℕ} (hn : 6 < n)
    (hs : ∀ j ∈ P.slots, j < n) (hp : 0 < period)
    (h : ∀ (K : IntermediateField k Ω) [FiniteDimensional k K],
      (finrank k K).Prime → finrank k K ≡ 1 [MOD period] →
      finrank k K ≡ 1 [MOD finrank k (coords P k P.points)] → B < Nat.card K →
      (Nat.card K)^4 ≤ 2 * Nat.card (representativeTwist P K m n)) :
    UniformEntin P k m n := by
  refine ⟨B,period,hp,fun K _ hprime hper hcoord hcard => ?_⟩
  have hc := Nat.mul_le_mul_left 2 (card_representativeTwist_le P K m n hn hs)
  rw [← Nat.mul_assoc] at hc
  exact (h K hprime hper hcoord hcard).trans hc

end HereditaryAtomicity.PrimeCounterexample.MixedConstantChoice
