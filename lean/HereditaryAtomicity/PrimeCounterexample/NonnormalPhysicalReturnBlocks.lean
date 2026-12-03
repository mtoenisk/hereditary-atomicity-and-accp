import HereditaryAtomicity.PrimeCounterexample.NonnormalEmbeddedReturn

/-! # From ordered ordinary blocks to Frobenius powers in an ambient subring -/

namespace HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn

open CharTwoCounterexample StageUnion Polynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [CharP Ω p]
    [Algebra (ZMod p) Ω] [Algebra (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω]
local notation "k" => ZMod p

/-- The first nonconstant block supplies the finite integral projection.
Separation by the same ordered blocks then returns each element to any
ambient subring admitting a strict divisibility chain. -/
theorem ambient_return_of_stage_poles (A : ℕ →o Subalgebra (ZMod p)[X] Ω)
    (integral : ∀ i, Algebra.IsIntegral k[X] (A i)) (pole : ∀ i, PoleData k (A i))
    (L : NonnegativeAdditiveLength (ring A)) (y : ℕ → ring A)
    (constant : ∀ x : ring A, x≠0 → L.degree x=0 → IsIntegral k x)
    (ratio : ∀ i, y i≠0 ∧ 0<L.degree (y i))
    (small : ∀ f : ring A, f≠0 → 0<L.degree f → HasSmallBlockDivisors L k y f)
    (separate : ∀ {R : ℕ} (b : ℕ → BoundedRatioBlock k R), BoundedRatioBlock.Ordered b →
      ∀ f g : ring A →+* AlgebraicClosure k, (∀ n, f ((b n).value y)=g ((b n).value y)) → f=g)
    (T : Subring Ω) (sub : T≤(ring A).toSubring) (bad : ¬WfDvdMonoid T) (x : ring A) :
    ∃ n : ℕ, (x:Ω)^(p^n)∈T := by
  let : CharP (ring A) p := (ring A).val.toRingHom.charP Subtype.val_injective p
  apply return_in_ambient_subring p (ring A).toSubring T sub bad _ x x.property
  intro U hu a
  apply elementwise_return_of_ordered_blocks p L y constant (fun i => (ratio i).2) small _ separate U hu a
  intro R b _
  exact ⟨1,integral_first_block A integral pole y b
    (fun i _ => ⟨(ratio i).1,fun h => (ratio i).2.ne' (L.map_unit _ h)⟩)⟩

end HereditaryAtomicity.PrimeCounterexample.InterleavedBlockReturn
