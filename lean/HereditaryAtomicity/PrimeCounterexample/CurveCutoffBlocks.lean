import HereditaryAtomicity.PrimeCounterexample.CutoffBlocks
import HereditaryAtomicity.PrimeCounterexample.CurveSchedule

/-! # Small divisors in a scheduled curve

Each round has one preparation and one ordinary step. The preparation may
be empty. Ordinary coordinate `i` in the block criterion is the ratio of
stage `i+1` in the actual run. The preparation gap removes all balanced
coordinates before assembling a block.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run

open CharTwoCounterexample SmallDivisorDescent StageUnion DivisorCutoff

variable {R Ω k σ : Type*} [CommRing R] [Field Ω] [Algebra R Ω] [Field k]
variable {p : ℕ} [Fact p.Prime] [Countable R]
variable {view : σ → Stage R Ω p} (T : Run view)

private theorem integral_preparation (i : ℕ) :
    (Subalgebra.inclusion (T.before i).le).toRingHom.IsIntegral := by
  let U := (view (T.stage i)).ring
  let V := (view (T.prepared i)).ring
  let h : U ≤ V := (T.before i).le
  let := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower R U V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite R V := (view (T.prepared i)).finite
  exact (Algebra.IsIntegral.tower_top (R := R) (S := U) (T := V)).isIntegral

/-- The discrete lattice and full constant field are needed only at the
cutoff for the chosen dividend. The later geometric inputs concern a
single ordinary equation or a single balanced preparation. -/
theorem hasSmallBlockDivisors_of_prepared_descent [Algebra k T.domain]
    (L : NonnegativeAdditiveLength T.domain) (size : Ω → ℝ)
    (hsize : ∀ x : T.domain, L.degree x = size x)
    (c N : ℕ) (f : T.rings c) (hf : f ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hlattice : ∀ b : T.rings c, b ≠ 0 →
      ∃ z : ℤ, L.degree (inclusion T.rings c b) = δ * z)
    (hconst : ∀ b : T.rings c, b ≠ 0 → L.degree (inclusion T.rings c b) = 0 →
      ∃ α : k, inclusion T.rings c b = algebraMap k T.domain α)
    (hgap : ∀ i ≥ c, ∀ b : (view (T.prepared i)).ring, (b : Ω) ∉ T.rings i → 1 ≤ size b)
    (hd : ∀ i (hi : c ≤ i) (g : T.rings (i+1)),
      g ∣ Subalgebra.inclusion (T.rings.monotone (hi.trans (Nat.le_succ i))) f →
      size g < 1 → ∃ (b : (view (T.prepared i)).ring) (a : ℕ),
        b ∣ Subalgebra.inclusion ((T.rings.monotone hi).trans (T.before i).le) f ∧
        a ≤ N ∧ (g : Ω) = b * ((view (T.stage (i+1))).ratio : Ω)^a) :
    HasSmallBlockDivisors L k T.ratio (inclusion T.rings c f) := by
  let B := afterCutoff T.rings c
  have hmono (j : ℕ) (x y : T.rings j) (hy : y ≠ 0) (hxy : x ∣ y) : size x ≤ size y := by
    obtain ⟨z, rfl⟩ := hxy
    let φ := inclusion T.rings j
    have inj : Function.Injective φ := Subalgebra.inclusion_injective _
    have hx := (map_ne_zero_iff φ inj).mpr (left_ne_zero_of_mul hy)
    have hz := (map_ne_zero_iff φ inj).mpr (right_ne_zero_of_mul hy)
    have h := L.map_mul (φ x) (φ z) hx hz
    have hn := L.nonneg (φ z) hz
    have hle : L.degree (φ x) ≤ L.degree (φ (x*z)) := by rw [map_mul, h]; linarith
    rw [hsize, hsize] at hle
    exact hle
  apply hasSmallBlockDivisors_of_cutoff L size hsize (fun _ => True)
    (fun j => (view (T.stage (j+1))).ratio) id Function.injective_id.injOn
    T.ratio (fun _ _ => rfl) c N f hf _ hδ hlattice hconst
  refine ⟨(fun i => hmono (c+i)), ?_, fun _ h => (h trivial).elim, fun _ h => (h trivial).elim⟩
  intro i _ g hg hsmall
  let j := c+i
  have hcj : c ≤ j := Nat.le_add_right c i
  let f' := Subalgebra.inclusion (T.rings.monotone hcj) f
  have hf' : f' ≠ 0 := (map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hf
  let : IsIntegrallyClosed (view (T.stage j)).ring := (view (T.stage j)).normal
  exact descend_prepared_round (T.before j).le (T.ordinary j).le (T.integral_preparation j)
    f' hf' (view (T.stage (j+1))).ratio g size N (hmono (j+1)) (hgap j hcj)
    hsmall (hd j hcj g hg hsmall) hg

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule.Run
