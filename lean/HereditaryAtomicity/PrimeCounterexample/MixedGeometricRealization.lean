import HereditaryAtomicity.PrimeCounterexample.MixedGeometricData

/-! # The selected ordinary component and its literal normalized geometric image -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open scoped Polynomial
open Polynomial MixedRoundPreparation MixedOrdinarySuccessor OrdinaryPresentation IsDedekindDomain

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {i d : ℕ} {Z : State p S i} {u : Fin d → S}
local notation "Ω" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω Z.A
variable {B : Prepared Z u} {H : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected B H)

/-- The geometric presentation with the exponents actually chosen in this round. -/
def Prepared.modelData (B : Prepared Z u) :=
  geometricData Z u B.T B.θ B.weights.N B.weights.m B.weights.n

def Selected.geometricCubic : Fin 4 → Ω :=
  algebraMap Y.K Ω ∘ MixedSpecialization.coordinates Y.coeff

private theorem oldTagged_map {A T : Type*} [CommRing A] [CommRing T] (φ : A →+* T)
    (slots : Finset ℕ) (a : ℕ → A) (F : A[X]) :
    (TwoEndpointProjection.oldTagged slots a F).map φ =
      TwoEndpointProjection.oldTagged slots (fun j => φ (a j)) (F.map φ) := by
  simp only [TwoEndpointProjection.oldTagged,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,Polynomial.map_sum]

private theorem cubic_map {A T : Type*} [CommRing A] [CommRing T] (φ : A →+* T) (a b c d : A) :
    (MixedOrdinary.cubic a b c d).map φ = MixedOrdinary.cubic (φ a) (φ b) (φ c) (φ d) := by
  simp only [MixedOrdinary.cubic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,Polynomial.map_pow]

set_option maxHeartbeats 60000 in
/-- Evaluating the tagged tail on the geometric ratio is the ordinary equation
of this selected component, with the old generators in their actual slots. -/
theorem Selected.geometric_relation :
    (Y.x : U) ^ B.modelData.m + (Y.y : U) ^ B.modelData.n +
      (B.modelData.tail Y.geometricCubic).aeval (Y.y : U) =
      ((B.modelData.b^B.modelData.N : G) : U) := by
  rw [show (B.modelData.b^B.modelData.N : G) = MixedCommonImage.oldMap Ω Z.A B.P.w from
    geometric_rhs Z u B.T B.θ B.weights.N B.weights.m B.weights.n]
  apply Eq.trans _ Y.ordinary
  apply congrArg ((Y.x : U)^B.weights.m + (Y.y : U)^B.weights.n + ·)
  rw [show B.modelData.tail Y.geometricCubic = TwoEndpointProjection.oldTagged B.T.slots
      (fun j => MixedCommonImage.oldMap Ω Z.A (B.T.a j))
      ((MixedOrdinary.cubic (Y.geometricCubic 0) (Y.geometricCubic 1)
        (Y.geometricCubic 2) (Y.geometricCubic 3)).map (algebraMap Ω G)) from
    TwoEndpointProjection.taggedTail_eq_oldTagged (k := Ω) (A := G) B.T.slots
      (fun j => MixedCommonImage.oldMap Ω Z.A (B.T.a j))
      (Y.geometricCubic 0) (Y.geometricCubic 1) (Y.geometricCubic 2) (Y.geometricCubic 3)]
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map,oldTagged_map,
    Polynomial.map_map,cubic_map,cubic_map]
  rfl

variable {K V : Type*} [Field K] [Algebra (MixedCommonImage.Stage (ConstantClosure p) Z.A) K] [CommRing V] [IsDedekindDomain V]
  [Algebra V K] [IsFractionRing V K] (v : HeightOneSpectrum V)

/-- The selected points generate the full normal geometric presentation,
including its endpoint, ratio, and smoothness at height at most one. -/
theorem Selected.normalized_image (hn : B.modelData.NormalStep (K := K) v Y.geometricCubic) :
    ∃ E : B.modelData.Next Y.geometricCubic ≃ₐ[Ω] MixedCommonImage.Stage Ω Y.A,
      (E (endpoint B.modelData.e (B.modelData.b^B.modelData.N) (B.modelData.tail Y.geometricCubic)
        B.modelData.m B.modelData.n) : U) = Y.x ∧
      (E (ratio B.modelData.e (B.modelData.b^B.modelData.N) (B.modelData.tail Y.geometricCubic)
        B.modelData.m B.modelData.n) : U) = Y.y ∧ IsIntegrallyClosed (MixedCommonImage.Stage Ω Y.A) ∧
      ∀ q : PrimeSpectrum (MixedCommonImage.Stage Ω Y.A), q.asIdeal.height ≤ 1 →
        Algebra.IsSmoothAt Ω q.asIdeal := by
  apply MixedCommonImage.normalized_ordinary_image Ω Z.A Y.A _ _ B.modelData Y.geometricCubic
    (Y.x : U) (Y.y : U) Y.generated v hn Y.split Y.geometric_relation
  rintro _ ⟨c,rfl⟩
  exact ⟨c.val,rfl⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
