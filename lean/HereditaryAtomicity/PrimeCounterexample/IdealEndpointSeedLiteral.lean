import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedImage
import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

/-! # The marked seed in the actual literal models obtained by adjoining constants -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed.Embedded

open MixedGeometricSeed MixedCommonImage
open scoped IdealEndpointSeed

variable {σ k l Ω : Type*} [Field k] [Field l] [Field Ω]
    (c : k →+* l) (d : l →+* Ω) {ℓ b : ℕ} (hl : 0 < ℓ) (hb : 1 < b)
local notation "U₀" => Ambient (Option σ) Ω
local notation "S₀" => model σ (d.comp c) ℓ b hl
local notation "B₀" => Coordinates σ l ℓ b
local notation "R₀" => MvPolynomial (Option σ) l

variable [Algebra l (Ambient (Option σ) Ω)]
variable (compat : algebraMap l (Ambient (Option σ) Ω) = (ambientConstants (Option σ) Ω).comp d)

include compat

/-- The common-field stage formed by adjoining constants is the full marked
seed over those constants, including a non-finitely generated final field. -/
theorem stage_eq_model : (Stage l S₀).toSubring = model σ d ℓ b hl := by
  change (Algebra.adjoin l (S₀ : Set U₀)).toSubring = _
  rw [Algebra.adjoin_eq_ring_closure,compat,Set.union_comm]
  exact model_change_constants σ c d hl

def literalEquiv : B₀ ≃+* Stage l S₀ :=
  (equiv σ d hl hb).trans (RingEquiv.subringCongr (stage_eq_model (σ := σ) c d hl compat).symm)

theorem literalEquiv_apply (z : B₀) :
    (literalEquiv c d hl hb compat z : U₀) = embed σ d ℓ b hl z := rfl

/-- The common polynomial projection on this literal stage. -/
def literalPolynomial : R₀ →+* Stage l S₀ :=
  (seedMap (Option σ) d).codRestrict (Stage l S₀).toSubring fun f => by
    rw [stage_eq_model c d hl compat]
    exact ⟨algebraMap R₀ B₀ f,embed_polynomial σ d hl f⟩

@[instance_reducible] def literalAlgebra : Algebra R₀ (Stage l S₀) :=
  (literalPolynomial c d hl compat).toAlgebra

def literalPolynomialEquiv :
    letI := literalAlgebra (σ := σ) (b := b) c d hl compat
    B₀ ≃ₐ[R₀] Stage l S₀ := by
  letI := literalAlgebra (σ := σ) (b := b) c d hl compat
  let e := literalEquiv (σ := σ) c d hl hb compat
  exact { e with commutes' := fun a => Subtype.ext (embed_polynomial σ d hl a) }

/-- The scalar equivalence respects the coefficient field's actual embedding,
so smoothness of the explicit Frobenius seed passes to this same literal stage. -/
def literalConstantEquiv : B₀ ≃ₐ[l] Stage l S₀  := by
  let e := literalEquiv (σ := σ) c d hl hb compat
  refine { e with commutes' := fun a => Subtype.ext ?_ }
  change embed σ d ℓ b hl (scalars (Parameters σ l) ℓ b (MvPolynomial.C a)) = algebraMap l U₀ a
  simp only [embed,scalars,RingHom.comp_apply,AdjoinRoot.lift_of,coefficients_scalar]
  exact (RingHom.congr_fun compat a).symm

theorem literal_smooth [Finite σ] {p a : ℕ} [Fact p.Prime] [CharP l p] (ha : 0 < a) :
    Algebra.Smooth l (Stage l (model σ (d.comp c) ℓ (p^a) hl)) := by
  let := smooth (Parameters σ l) (ℓ := ℓ) ha
  let : Algebra.Smooth l (Coordinates σ l ℓ (p^a)) := Algebra.Smooth.comp l (Parameters σ l) _
  exact Algebra.Smooth.of_equiv (literalConstantEquiv c d hl
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne') compat)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed.Embedded
