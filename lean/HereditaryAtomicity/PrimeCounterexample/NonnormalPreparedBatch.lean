import HereditaryAtomicity.PrimeCounterexample.NonnormalPreparedData

/-! # Finite batches preserve the data of every pending request -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]

variable {S T : PhysicalStage p C Ω}

/-- A firing test remains valid on the present fields, including its
separating coordinate and its residue period at every new endpoint zero. -/
noncomputable def PreparedFiring.map [CharP Ω p] {i : ℕ} {r : RawRequest i}
    (a : PreparedFiring S r) (f : BatchExtension S T) : PreparedFiring T r := by
  let : CharP S.fields.geometric p := S.fields.geometric.subtype.charP Subtype.val_injective p
  let : CharP T.fields.geometric p := T.fields.geometric.subtype.charP Subtype.val_injective p
  let j := Subfield.inclusion f.arithmetic
  let J := Subfield.inclusion f.geometric
  let N := f.normalMap
  have hN : Function.Injective N := fun x y h => Subtype.ext (J.injective (congrArg Subtype.val h))
  let e : T.raw := ⟨j a.endpoint,f.raw_mem a.endpoint⟩
  let h : T.raw := ⟨j a.block,f.raw_mem a.block⟩
  let := J.toAlgebra
  let : Algebra.IsSeparable S.fields.geometric T.fields.geometric := f.separable
  refine ⟨e,h,(fun z => a.endpoint_ne (Subtype.ext (j.injective (congrArg Subtype.val z)))),
    j a.t,j a.g,a.s,a.s_pos,?_,?_,nonpower_after_separable_extension p (K := S.fields.geometric) (L := T.fields.geometric) a.separating,N a.T,N a.H,N a.z,
    (map_ne_zero_iff N hN).mpr a.nonzero_T,(map_ne_zero_iff N hN).mpr a.nonzero_z,?_,?_,?_,?_⟩
  · exact (map_pow j _ _).symm.trans ((congrArg j a.endpoint_power).trans (map_pow j _ _))
  · exact (map_pow j _ _).symm.trans (congrArg j a.block_power)
  · exact congrArg J a.T_eq
  · rw [← map_pow,← map_one j,← map_add,← map_sub]
    exact congrArg J a.H_eq
  · intro Q hQ _ hT
    let P := Q.comap N.toRingHom
    have hP : P.IsPrime := Ideal.comap_isPrime _ Q
    obtain ⟨hz,hH⟩ := a.zeros P hP (fun h => a.nonzero_T (show a.T ∈ (⊥ : Ideal _) from h ▸ hT)) hT
    exact ⟨hz,by simpa only [map_sub,map_one] using (show N (a.H-1) ∈ Q from hH)⟩
  · rw [f.size (a.T:S.fields.geometric) (N a.T:T.fields.geometric) rfl]
    exact a.fires

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
