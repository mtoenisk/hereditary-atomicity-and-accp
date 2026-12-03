import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedImage
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower
import HereditaryAtomicity.PrimeCounterexample.MixedPrimeAlgebra
import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveReturn

/-! # The initial embedded marked arithmetic state

Both distinguished elements and their ideal belong to the initial state in
the chosen algebraic closure. Its projection onto the transverse variables
and t is integral and its defining ideal is radical.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open IdealEndpointSeed MixedAdaptiveTower MixedRoundPreparation MixedGeometricSeed
open scoped IdealEndpointSeed MixedPrimeAlgebra Classical

variable (p d ℓ b : ℕ) [Fact p.Prime] (hl : 0 < ℓ) (hb : 1 < b)

abbrev U := Ambient (Option (Fin d)) (ConstantClosure p)
private local instance : Algebra (ConstantClosure p) (U p d) :=
  (ambientConstants (Option (Fin d)) (ConstantClosure p)).toAlgebra

abbrev ring := Embedded.model (Fin d) (algebraMap (ZMod p) (ConstantClosure p)) ℓ b hl

def equiv : Coordinates (Fin d) (ZMod p) ℓ b ≃+* ring p d ℓ b hl :=
  Embedded.equiv (Fin d) _ hl hb

def parameter : ring p d ℓ b hl := (equiv p d ℓ b hl hb) (t (Parameters (Fin d) (ZMod p)) ℓ b)

def root : ring p d ℓ b hl := (equiv p d ℓ b hl hb) (s (Parameters (Fin d) (ZMod p)) ℓ b)

def ideal : Ideal (ring p d ℓ b hl) := Ideal.span {parameter p d ℓ b hl hb, root p d ℓ b hl hb}

theorem image_ideal : (markedIdeal (Parameters (Fin d) (ZMod p)) ℓ b).map
    (equiv p d ℓ b hl hb).toRingHom = ideal p d ℓ b hl hb := by
  rw [markedIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  rfl

theorem power (hlb : ℓ ≤ b) : ideal p d ℓ b hl hb ^ ℓ = Ideal.span {parameter p d ℓ b hl hb} := by
  rw [← image_ideal,← Ideal.map_pow,markedIdeal_pow _ hl hlb,Ideal.map_span,Set.image_singleton]
  rfl

theorem prime : (ideal p d ℓ b hl hb).IsPrime := by
  rw [← image_ideal]
  let := markedIdeal_prime (Parameters (Fin d) (ZMod p)) hl (Nat.zero_lt_of_lt hb)
  change ((markedIdeal (Parameters (Fin d) (ZMod p)) ℓ b).map (equiv p d ℓ b hl hb)).IsPrime
  infer_instance

/-- Evaluation at the transverse origin is an arithmetic geometric point
annihilating the whole marked ideal. -/
theorem active_point : ∃ P : ring p d ℓ b hl →+* ConstantClosure p, ideal p d ℓ b hl hb ≤ RingHom.ker P := by
  let v : Parameters (Fin d) (ZMod p) →+* ConstantClosure p :=
    MvPolynomial.eval₂Hom (algebraMap (ZMod p) (ConstantClosure p)) (fun _ => 0)
  let e := equiv p d ℓ b hl hb
  let f := (v.comp (origin _ hl (Nat.zero_lt_of_lt hb))).comp e.symm.toRingHom
  refine ⟨f,Ideal.span_le.mpr ?_⟩
  rintro z (rfl|hz)
  · change v (origin _ hl _ (e.symm (e _))) = 0
    rw [e.symm_apply_apply,origin_t,map_zero]
  · rw [Set.mem_singleton_iff.mp hz]
    change v (origin _ hl _ (e.symm (e _))) = 0
    rw [e.symm_apply_apply,origin_s,map_zero]

theorem parameter_ne : (parameter p d ℓ b hl hb : U p d) ≠ 0 := by
  intro he
  have h : parameter p d ℓ b hl hb = 0 := Subtype.ext he
  exact t_ne_zero (Parameters (Fin d) (ZMod p)) hl
    ((map_eq_zero_iff (equiv p d ℓ b hl hb) (equiv p d ℓ b hl hb).injective).mp h)

def initial (hlb : ℓ ≤ b) : Stage p (ring p d ℓ b hl) ℓ 0 := by
  let K : IntermediateField (ZMod p) (ConstantClosure p) := ⊥
  let : Finite K := Finite.of_equiv (ZMod p) (IntermediateField.botEquiv (ZMod p) (ConstantClosure p)).symm.toEquiv
  apply IdealEndpointAdaptiveTower.initial K _ (parameter p d ℓ b hl hb) (parameter_ne p d ℓ b hl hb)
    (ideal p d ℓ b hl hb) hl (power p d ℓ b hl hb hlb)
  intro z
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp z.property
  refine ⟨algebraMap (MvPolynomial (Option (Fin d)) (ZMod p)) (Coordinates (Fin d) (ZMod p) ℓ b) (MvPolynomial.C c),?_⟩
  rw [Embedded.embed_polynomial,seedMap_constants, hc]
  rfl

include hb in
/-- Arithmetic tags, including all needed constants, can be computed before
selecting the first ordinary cover. -/
theorem finite_type : Algebra.FiniteType ℤ (ring p d ℓ b hl) := by
  let A := MvPolynomial (Option (Fin d)) (ZMod p)
  let B := Coordinates (Fin d) (ZMod p) ℓ b
  let : Module.Finite ℤ (ZMod p) := Module.Finite.of_finite
  let : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (R := ℤ) (S := ZMod p) inferInstance inferInstance
  let : Module.Finite A B := (coordinate_finite_free (σ := Fin d) (k := ZMod p) (b := b) hl).1
  let : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (R := ℤ) (S := A) inferInstance inferInstance
  exact (inferInstance : Algebra.FiniteType ℤ B).equiv (equiv p d ℓ b hl hb).toIntAlgEquiv

def retained (j : Fin d) : ring p d ℓ b hl :=
  equiv p d ℓ b hl hb (algebraMap (MvPolynomial (Option (Fin d)) (ZMod p)) (Coordinates (Fin d) (ZMod p) ℓ b) (MvPolynomial.X (some j)))

/-- Finiteness of the polynomial seed projection transports through the
image equivalence to give the initial reverse projection for the marked run. -/
theorem projection :
    Algebra.IsIntegral (Algebra.adjoin (ZMod p) (insert (parameter p d ℓ b hl hb)
      (Set.range (retained p d ℓ b hl hb)))) (ring p d ℓ b hl) := by
  let A := MvPolynomial (Option (Fin d)) (ZMod p)
  let B := Coordinates (Fin d) (ZMod p) ℓ b
  let E := equiv p d ℓ b hl hb
  let f := E.toRingHom.comp (algebraMap A B)
  let C := Algebra.adjoin (ZMod p) (insert (parameter p d ℓ b hl hb) (Set.range (retained p d ℓ b hl hb)))
  let : Module.Finite A B := (coordinate_finite_free (σ := Fin d) (k := ZMod p) (b := b) hl).1
  have hi : f.IsIntegral := RingHom.IsIntegral.trans (algebraMap A B) E.toRingHom
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral A B))
    (RingHom.Finite.of_surjective _ E.surjective).to_isIntegral
  have hgen (w : A) : f w ∈ C := by
    induction w using MvPolynomial.induction_on with
    | C a =>
      have e : f.comp MvPolynomial.C = algebraMap (ZMod p) (ring p d ℓ b hl) := Subsingleton.elim _ _
      exact (RingHom.congr_fun e a).symm ▸ C.algebraMap_mem a
    | add a b ha hb => exact (map_add f _ _).symm ▸ C.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      apply C.mul_mem ha
      cases i with
      | none =>
        apply Algebra.subset_adjoin
        exact Set.mem_insert_iff.mpr (Or.inl (congrArg E coordinate_algebraMap_X_none))
      | some j => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  let j := f.codRestrict C.toSubring hgen
  exact algebraMap_isIntegral_iff.mp (RingHom.IsIntegral.tower_top j (algebraMap C (ring p d ℓ b hl)) hi)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
