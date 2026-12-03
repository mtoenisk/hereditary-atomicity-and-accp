import HereditaryAtomicity.PrimeCounterexample.MixedGeometricState
import HereditaryAtomicity.PrimeCounterexample.MixedRunSize

/-! # Eligibility of primitive requests at the geometric size of their own stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedPrincipalSize MixedDivisorDegree
variable {p s : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} (F : FixedSeed p S s) {i : ℕ} (Z : State p S i)

local notation "Ω" => ConstantClosure p
local notation "R" => Seed (Fin (s+1)) Ω
local notation "G" => MixedCommonImage.Stage Ω Z.A

/-- Eligibility is a predicate of the completed arithmetic state alone.
The nonpower condition is tested in its arithmetic fraction field. -/
def eligible (z : U) : Prop :=
  let := F.algebra Z
  let := F.faithful Z
  ∃ hn : IsIntegrallyClosed G, ∃ hf : Module.Finite R G,
    let := hn
    let := hf
    ∃ w : Z.A, (w : U) = z ∧
      5 ≤ size (ι := Fin (s+1)) (k := Ω) G (MixedCommonImage.oldMap Ω Z.A w) ∧
      ∀ t : FractionRing Z.A, t^p ≠ algebraMap Z.A _ w

/-- Recover the size condition in the geometry used by the actual successor. -/
theorem eligible_iff (hn : IsIntegrallyClosed G)
    (hf : let := F.algebra Z; Module.Finite R G) (z : U) :
    let := F.algebra Z
    let := F.faithful Z
    let := hn
    let := hf
    F.eligible Z z ↔ ∃ w : Z.A, (w : U) = z ∧
      5 ≤ size (ι := Fin (s+1)) (k := Ω) G (MixedCommonImage.oldMap Ω Z.A w) ∧
      ∀ t : FractionRing Z.A, t^p ≠ algebraMap Z.A _ w := by
  constructor
  · rintro ⟨_,_,data⟩
    exact data
  · exact fun data => ⟨hn,hf,data⟩

variable {u : Fin s → S} {ρ : Type*} [Fintype ρ] {a : ρ → S}
  {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}

/-- Equality of the geometric norm size and the glued arithmetic size on old
functions puts every sufficiently large primitive element in the actual queue. -/
theorem qualifies (V : Run (p := p) (u := u) (a := a) (ha := ha))
    (L : NonnegativeAdditiveLength V.unionRing) (j : ℕ)
    (hn : IsIntegrallyClosed (MixedCommonImage.Stage Ω ((V.state j).A)))
    (hf : let := F.algebra (V.state j); Module.Finite R (MixedCommonImage.Stage Ω ((V.state j).A)))
    (eq_size : let := F.algebra (V.state j)
      let := F.faithful (V.state j)
      let := hn
      let := hf
      ∀ x : (V.state j).A, L.degree (V.intoUnion j x) =
        size (ι := Fin (s+1)) (k := Ω) (MixedCommonImage.Stage Ω ((V.state j).A))
          (MixedCommonImage.oldMap Ω ((V.state j).A) x))
    (z : (V.state j).A) (hs : 5 ≤ L.degree (V.intoUnion j z))
    (hp : ∀ t : FractionRing ((V.state j).A), t^p ≠ algebraMap _ _ z) :
    F.eligible (V.state j) z :=
  (F.eligible_iff (V.state j) hn hf z).mpr ⟨z,rfl,(eq_size z) ▸ hs,hp⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
