import HereditaryAtomicity.PrimeCounterexample.TwoEndpointScheduledSurvival
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointFactorization
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSeedProjection
import HereditaryAtomicity.PrimeCounterexample.TwoEndpointGeometricReturn

/-! # The factorization conclusions for the two endpoints on one scheduled mixed union -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run

open CharTwoCounterexample Factorization
open scoped WithZero

variable {Ω F k σ : Type*} [Field Ω] [Field F] [IsAlgClosed F] [Field k]
    {p : ℕ} {field : σ → IntermediateField k (AlgebraicClosure k)}
    {view : σ → Stage Ω} {eligible : σ → Ω → Prop} (T : Run field view eligible p F)

/-- The normality, hereditary atomicity, strong atomicity and failure of weak
ACCP refer to the same ring and the same chosen sequence of ordinary and
balanced extensions. Finite-type stages, protected fibres, normalized poles,
small-block descent and Frobenius return are the geometric inputs. -/
theorem example_of_geometric_inputs [Fact p.Prime] [CharP T.domain p] [Algebra (ZMod p) T.domain]
    {K k₀ : Type*} [Field K] [Algebra K T.domain] [Field k₀] [Algebra k₀ F]
    [∀ i, Algebra k₀ (T.atStage i).ring] [∀ i, Algebra.FiniteType k₀ (T.atStage i).ring]
    [∀ i, IsIntegrallyClosed (T.atStage i).ring]
    (L : NonnegativeAdditiveLength T.domain) (size : ∀ s, (view s).ring → ℝ)
    (hel : ∀ i w, eligible (T.stage i) w ↔ Eligible p (T.atStage i) (size (T.stage i)) w)
    (hs : ∀ i a, size (T.stage i) a = L.degree (T.inc i a))
    (hseed : ∀ b, (T.atStage 0).endpoint b ≠ 0 ∧
      ∃ P : (T.atStage 0).ring →+* F, P ((T.atStage 0).endpoint b) = 0)
    (hdiff : (T.atStage 0).endpoint true = (T.atStage 0).endpoint false-1)
    (hrad : ∀ i b, IsRadical (Subring.inclusion (T.mono (Nat.zero_le i)) ((T.atStage 0).endpoint b)))
    (m M : ℕ → ℕ) (hm : ∀ i, 0 < m i) (hM : ∀ i, 2^(i+4)*m i < M i)
    (h8 : ∀ b, L.degree (T.ep 0 b) = 8)
    (hratio : ∀ i, L.degree (T.y i) = L.degree (T.ep i (decide (i%2=1))) * m i / M i)
    (hconst : ∀ u : T.domain, u ≠ 0 → L.degree u = 0 → IsIntegral (ZMod p) u)
    (pole : (i : ℕ) → Valuation (FractionRing (T.atStage i).ring) ℤᵐ⁰)
    (hpos : ∀ i (x : (T.atStage i).ring), ¬ IsIntegral (ZMod p) (T.inc i x) →
      0 < (pole i (algebraMap (T.atStage i).ring _ x)).log)
    (hsep : ∀ i, letI := (T.nextFractionMap i).toAlgebra
      Algebra.IsSeparable (FractionRing (T.atStage i).ring) (FractionRing (T.atStage (i+1)).ring))
    (hsmall : ∀ w : T.domain, w ≠ 0 → 0 < L.degree w → HasSmallBlockDivisors L K T.y w)
    (hreturn : ∀ S : Subring T.domain, ¬ WfDvdMonoid S → ∀ v : T.domain, ∃ a : ℕ, v^(p^a) ∈ S) :
    IsIntegrallyClosed T.domain ∧ IsHereditarilyAtomic T.domain ∧
    (∀ s : Finset T.domain, s.Nonempty → (∀ x ∈ s, x ≠ 0) → ∃ d : T.domain, IsMaximalCommonDivisor s d) ∧
      IsStronglyAtomicDomain T.domain ∧ ¬ IsWeakACCP T.domain := by
  have hn := fun b => (hseed b).1
  have bd := T.pole_budget L hn m M hm hM h8 hratio
  have hHA := T.hereditaryAtomic (k₀ := k₀) L size hel hs (fun i b => (by norm_num : (5:ℝ) ≤ 7).trans ((bd i).1 b).1.le)
    (fun i => (bd i).2.1) (fun i b => T.endpoint_radical i b (hn b) (hrad i b))
    (fun b => (hseed b).2) hconst pole hpos hsep hsmall hreturn
  refine ⟨T.normal (fun _ => inferInstance),hHA,?_⟩
  let (i : ℕ) : Algebra k₀ (T.subring i) :=
    ((T.equiv i).toRingHom.comp (algebraMap k₀ (T.atStage i).ring)).toAlgebra
  let (i : ℕ) : Algebra.FiniteType k₀ (T.subring i) := by
    let e : (T.atStage i).ring →ₐ[k₀] T.subring i := { (T.equiv i).toRingHom with commutes' := fun _ => rfl }
    exact Algebra.FiniteType.of_surjective e (T.equiv i).surjective
  apply T.factorization_properties (k₀ := k₀) hHA L _ hn hdiff hrad m M hm hM h8 hratio hsmall
  intro x hx hu
  apply lt_of_le_of_ne (L.nonneg x hx)
  intro hz
  let z : (⊤ : Subring T.domain) := ⟨x,by simp⟩
  have h := subring_isUnit_of_integral (⊤ : Subring T.domain) z (fun h => hx (congrArg Subtype.val h))
    (hconst x hx hz.symm)
  exact hu (h.map (⊤ : Subring T.domain).subtype)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run
