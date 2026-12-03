import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveRepairs

/-! # The fixed mark at a finite arithmetic stage

The distinguished ideal extends from the seed. Its factor in front of the
current residual ideal gains the selected ratio in an ordinary round and
extends unchanged through a finite repair.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower

open MixedAdaptiveTower

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    {S : Subring U} {ℓ i s : ℕ} {u : Fin s → S} {Z : Stage p S ℓ i}

def Stage.fixedIdeal (Z : Stage p S ℓ i) (I : Ideal S) : Ideal Z.base.A :=
  I.map (Subring.inclusion Z.base.inc)

theorem Stage.fixedIdeal_pow (Z : Stage p S ℓ i) (I : Ideal S) {r : ℕ} {t : S}
    (h : I^r = Ideal.span {t}) :
    (Z.fixedIdeal I)^r = Ideal.span {Subring.inclusion Z.base.inc t} := by
  rw [Stage.fixedIdeal, ← Ideal.map_pow, h, Ideal.map_span, Set.image_singleton]

theorem initial_fixedIdeal (k : IntermediateField (ZMod p) (ConstantClosure p)) [Finite k]
    (hc : ∀ z : k, algebraMap (ConstantClosure p) U z.val ∈ S) (H : S) (hH : (H : U) ≠ 0)
    (I : Ideal S) (hℓ : 0 < ℓ) (hpow : I^ℓ = Ideal.span {H}) :
    (initial k hc H hH I hℓ hpow).fixedIdeal I = (initial k hc H hH I hℓ hpow).J := by
  change I.map (RingHom.id S) = I
  exact Ideal.map_id I

theorem Selected.fixedIdeal_prefix {B : Prepared Z.base u} {q Δ} (Y : Selected Z B q Δ)
    (I : Ideal S) {z : Z.base.A} (h : Z.fixedIdeal I = Ideal.span {z}*Z.J) :
    Y.next.fixedIdeal I = Ideal.span {Subring.inclusion Y.inc z * Y.y} * Y.J' := by
  change I.map ((Subring.inclusion Y.inc).comp (Subring.inclusion Z.base.inc)) = _ * Y.J'
  rw [← Ideal.map_map]
  change (Z.fixedIdeal I).map (Subring.inclusion Y.inc) = _
  rw [h, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    Y.recurrence, ← mul_assoc, Ideal.span_singleton_mul_span_singleton]

theorem Stage.fixedIdeal_prefix_after (Z : Stage p S ℓ i) (hℓ : 0 < ℓ) (P : Refinement Z.base)
    (I : Ideal S) {z : Z.base.A} (h : Z.fixedIdeal I = Ideal.span {z} * Z.J) :
    (Z.after hℓ P).fixedIdeal I =
      Ideal.span {Subring.inclusion P.inc z} * Z.J.map (Subring.inclusion P.inc) := by
  change I.map ((Subring.inclusion P.inc).comp (Subring.inclusion Z.base.inc)) =
    _ * Z.J.map (Subring.inclusion P.inc)
  rw [← Ideal.map_map]
  change (Z.fixedIdeal I).map (Subring.inclusion P.inc) = _
  rw [h, Ideal.map_mul, Ideal.map_span, Set.image_singleton]

/-- At every finite stage, a nonzero prefix relates the fixed and current marks in the stage
itself, so that the prefix is available for its own successor's cubic open. -/
theorem Run.exists_fixedIdeal_prefix {hℓ : 0 < ℓ} (V : Run p u hℓ) (I : Ideal S)
    (hstart : (V.state 0).fixedIdeal I = (V.state 0).J) (n : ℕ) :
    ∃ z : (V.state n).base.A, z ≠ 0 ∧ (V.state n).fixedIdeal I = Ideal.span {z} * (V.state n).J := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,by simpa using hstart⟩
  | succ n ih =>
    obtain ⟨z,hz,h⟩ := ih
    let Y := (V.round n).selected
    let P := V.post n
    have hz' : (z : U) ≠ 0 := fun e => hz (Subtype.ext e)
    have hyz : Subring.inclusion Y.inc z * Y.y ≠ 0 :=
      fun e => mul_ne_zero hz' Y.y_ne (congrArg Subtype.val e)
    rw [V.next_eq n]
    exact ⟨Subring.inclusion P.inc (Subring.inclusion Y.inc z * Y.y),
      (map_ne_zero_iff (Subring.inclusion P.inc) (Subring.inclusion_injective _)).mpr hyz,
      Y.next.fixedIdeal_prefix_after hℓ P I (Y.fixedIdeal_prefix I h)⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
