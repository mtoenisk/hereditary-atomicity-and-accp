import HereditaryAtomicity.PrimeCounterexample.MixedFairEligibility
import HereditaryAtomicity.PrimeCounterexample.RootDepth

/-! # Transport of a pending repair request across a separable step -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed

open MixedDivisorDegree MixedPrincipalSize
attribute [local instance] FractionRing.liftAlgebra

variable {p s i j : ℕ} [Fact p.Prime] {U : Type} [Field U] [Algebra (ConstantClosure p) U]
  [CharP U p] [Algebra (ZMod p) U] {S : Subring U}
  (F : FixedSeed p S s) (u : Fin s → S) {Z : State p S i} {W : State p S j}

local notation "Ω" => ConstantClosure p
local notation "S₀" => Seed (Fin (s+1)) Ω
local notation "A" => MixedCommonImage.Stage Ω Z.A
local notation "B" => MixedCommonImage.Stage Ω W.A

omit [Algebra (ZMod p) U] in
theorem eligible_of_inclusion (v : F.Witness Z u) (w : F.Witness W u) (h : Z.A ≤ W.A)
    (sep : letI := (Subring.inclusion h).toAlgebra
      letI : FaithfulSMul Z.A W.A := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective _)
      Algebra.IsSeparable (FractionRing Z.A) (FractionRing W.A))
    (z : U) (old : F.eligible Z z) : F.eligible W z := by
  let := F.algebra Z
  let := F.faithful Z
  let := v.normal
  let := v.finite
  let := F.algebra W
  let := F.faithful W
  let := w.normal
  let := w.finite
  let ι := Subring.inclusion h
  let := ι.toAlgebra
  let : FaithfulSMul Z.A W.A := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subring.inclusion_injective h)
  let hb := Subalgebra.inclusion (Algebra.adjoin_mono (R := Ω) h)
  let := hb.toRingHom.toAlgebra
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr (Subalgebra.inclusion_injective _)
  let : IsScalarTower S₀ A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite A B := Module.Finite.of_restrictScalars_finite S₀ A B
  let : Algebra.IsSeparable (FractionRing Z.A) (FractionRing W.A) := sep
  let : CharP (FractionRing Z.A) p := IsFractionRing.charP_of_isFractionRing Z.A p
  obtain ⟨a,ha,hs,hp⟩ := (F.eligible_iff Z v.normal v.finite z).mp old
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hp 0 (by simp [(Fact.out : p.Prime).ne_zero])
  have hf0 : MixedCommonImage.oldMap Ω Z.A a ≠ 0 := fun eq => ha0 (Subtype.ext (congrArg (fun r : A => (r : U)) eq))
  apply (F.eligible_iff W w.normal w.finite z).mpr
  refine ⟨ι a,ha,?_,?_⟩
  · exact hs.trans_eq (MixedSizeTower.size_algebraMap (ι := Fin (s+1)) (k := Ω) A B _ hf0).symm
  · have hcomp : algebraMap (FractionRing Z.A) (FractionRing W.A) (algebraMap Z.A (FractionRing Z.A) a) =
        algebraMap W.A (FractionRing W.A) (ι a) :=
      (IsScalarTower.algebraMap_apply Z.A (FractionRing Z.A) (FractionRing W.A) a).symm.trans
        (IsScalarTower.algebraMap_apply Z.A W.A (FractionRing W.A) a)
    exact hcomp ▸ primitive_algebraMap_of_isSeparable p (FractionRing Z.A) (FractionRing W.A) hp

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.FixedSeed
