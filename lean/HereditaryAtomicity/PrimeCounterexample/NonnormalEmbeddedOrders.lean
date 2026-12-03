import HereditaryAtomicity.PrimeCounterexample.NonnormalPureTower

/-! # Passing between an affine order in a stage field and its image in the fixed closure -/

namespace HereditaryAtomicity.PrimeCounterexample

open scoped IntermediateField

/-- The finite-stage fraction map is the actual inclusion into the
specified field in the fixed closure. -/
def stageFractionMap {Ω : Type*} [Field Ω] (A : Subring Ω) (F : Subfield Ω)
    (h : (A : Set Ω) ⊆ F) : A →+* F := A.subtype.codRestrict F (fun a => h a.property)

/-- An equality of embedded fields supplies the fraction-ring instance
on the literal raw order, including the weighted nonnormal ones. -/
theorem isFractionRing_of_field_closure {Ω : Type*} [Field Ω] (A : Subring Ω) (F : Subfield Ω)
    (h : Subfield.closure (A : Set Ω)=F) :
    let j := stageFractionMap A F (h ▸ Subfield.subset_closure)
    letI := j.toAlgebra
    IsFractionRing A F := by
  let j := stageFractionMap A F (h ▸ Subfield.subset_closure)
  let := j.toAlgebra
  have hj : Function.Injective j := fun _ _ he => Subtype.ext (congrArg (fun b : F => (b:Ω)) he)
  let : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective ..).mpr hj
  let ι := IsFractionRing.lift (K := FractionRing A) (show Function.Injective A.subtype from Subtype.val_injective)
  have him : ι.fieldRange=F := by
    rw [show ι.fieldRange=Subfield.closure (A.subtype.range : Set Ω) from IsFractionRing.lift_fieldRange _,
      Subring.range_subtype,h]
  apply IsFractionRing.of_field
  intro x
  have hx : (x:Ω) ∈ ι.fieldRange := him ▸ x.property
  obtain ⟨t,ht⟩ := hx
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A t
  refine ⟨a,b,Subtype.ext ?_⟩
  change (x:Ω)=(a:Ω)/(b:Ω)
  exact ht.symm.trans (by simp only [ι,map_div₀,IsFractionRing.lift_algebraMap]; rfl)

/-- Conversely a raw order finite in an actual field retains exactly
that field as its fraction field when mapped into the common closure. -/
theorem closure_of_embedded_fraction_order {R E Ω : Type*} [CommRing R] [Field E] [Field Ω]
    [Algebra R E] [Algebra R Ω] [Algebra E Ω] [IsScalarTower R E Ω]
    (A : Subalgebra R E) [IsFractionRing A E] :
    Subfield.closure (A.map (IsScalarTower.toAlgHom R E Ω) : Set Ω)=(algebraMap E Ω).fieldRange := by
  let i := (algebraMap E Ω).comp A.val.toRingHom
  have hi : Function.Injective i := (algebraMap E Ω).injective.comp Subtype.val_injective
  have hc : (i.range : Set Ω)=(A.map (IsScalarTower.toAlgHom R E Ω) : Set Ω) := by
    ext z
    exact ⟨fun ⟨a,h⟩ => ⟨a,a.property,h⟩,fun ⟨a,ha,h⟩ => ⟨⟨a,ha⟩,h⟩⟩
  rw [←hc,← IsFractionRing.lift_fieldRange (K := E) hi]
  exact congrArg RingHom.fieldRange (IsFractionRing.lift_unique hi (fun _ => rfl))

/-- Mapping an affine order with one adjoined coordinate into the fixed
closure gives precisely the embedded old order with that coordinate.
This permits applying the literal weighted-root contraction and gap. -/
theorem map_single_affine_order {R K E Ω : Type*} [CommRing R] [Field K] [Field E] [Field Ω]
    [Algebra R K] [Algebra R E] [Algebra R Ω] [Algebra K E] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower R K E] [IsScalarTower R K Ω] [IsScalarTower R E Ω] [IsScalarTower K E Ω]
    (A : Subalgebra R K) (U : E) :
    (((Algebra.adjoin A {U}).restrictScalars R).map (IsScalarTower.toAlgHom R E Ω)).toSubring=
      (Algebra.adjoin (A.map (IsScalarTower.toAlgHom R K Ω)).toSubring {algebraMap E Ω U}).toSubring := by
  let i := IsScalarTower.toAlgHom R E Ω
  let B := (A.map (IsScalarTower.toAlgHom R K Ω)).toSubring
  let V := Algebra.adjoin B {algebraMap E Ω U}
  let W := (((Algebra.adjoin A {U}).restrictScalars R).map i).toSubring
  have hBW : B≤W := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨algebraMap K E a,(Algebra.adjoin A {U}).algebraMap_mem (⟨a,ha⟩ : A),
      (IsScalarTower.algebraMap_apply K E Ω a).symm⟩
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    change i a ∈ V
    change a ∈ Algebra.adjoin A {U} at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact Algebra.subset_adjoin (Set.mem_singleton _)
    | algebraMap a =>
      have H : i (algebraMap A E a)=algebraMap K Ω (a:K) := by
        rw [IsScalarTower.algebraMap_apply A K E]
        exact (IsScalarTower.algebraMap_apply K E Ω _).symm
      rw [H]
      exact V.algebraMap_mem (⟨_,⟨(a:K),a.property,rfl⟩⟩ : B)
    | add a b _ _ ha hb => exact (map_add i a b).symm ▸ V.add_mem ha hb
    | mul a b _ _ ha hb => exact (map_mul i a b).symm ▸ V.mul_mem ha hb
  · let T : Subalgebra B Ω := { W with algebraMap_mem' := fun b => hBW b.property }
    change V≤T
    apply Algebra.adjoin_le
    exact Set.singleton_subset_iff.mpr ⟨U,Algebra.subset_adjoin (Set.mem_singleton U),rfl⟩

end HereditaryAtomicity.PrimeCounterexample
