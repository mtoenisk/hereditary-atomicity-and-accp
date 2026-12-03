import HereditaryAtomicity.PrimeCounterexample.NonnormalFiringSheets

/-! # Both point lifts on the full normalized field of a chosen firing -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open OrdinaryPresentation IntermediateField
open scoped IntermediateField

/-- The unpowered coordinates of the chosen full-degree presentation
are integral. Its two sheets extend to the entire affine normalization
of the chosen field, fixing its old normalization. -/
theorem sheets_on_full_affine_normalization {R K L κ : Type*} [CommRing R] [Field K] [Field L]
    [Field κ] [IsAlgClosed κ] [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [IsFractionRing (integralClosure R K) K] [FiniteDimensional K L]
    (a H : integralClosure R K) (x y : L) {m n : ℕ} (ha : a≠0) (hm : 0<m) (hn : 0<n)
    (xy : x*y=algebraMap K L (a:K)) (sum : x^m+y^n=algebraMap K L (H:K))
    (gen : K⟮x,y⟯=⊤) (deg : Module.finrank K L=m+n)
    (P : integralClosure R K →+* κ) (hP : P a=0) (hH : P H=1) :
    ∃ X Y : integralClosure R L, (X:L)=x ∧ (Y:L)=y ∧ ∃ α β : integralClosure R L →+* κ,
      (∀ z : integralClosure R K, ∀ t : integralClosure R L, (t:L)=algebraMap K L (z:K) →
        α t=P z ∧ β t=P z) ∧ α X=0 ∧ α Y=1 ∧ β X=1 ∧ β Y=0 := by
  let A := integralClosure R K
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  let : SMul A K := (inferInstance : Algebra A K).toSMul
  let : SMul A L := (inferInstance : Algebra A L).toSMul
  let : IsScalarTower A A L := IsScalarTower.of_algebraMap_eq (R := A) (S := A) (A := L) fun _ => rfl
  let : IsScalarTower A K L := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower R A L := .of_algebraMap_eq fun z => IsScalarTower.algebraMap_apply R K L z
  obtain ⟨equiv,_,_⟩ := exists_raw_presentation (K := K) a H x y ha hm hn xy sum gen deg
  let Z := Algebra.adjoin A ({x,y} : Set L)
  let : Module.Finite A Z := Module.Finite.of_basis
    ((signedBasis a H 0 ha hm (by simpa using hn)).map equiv.toLinearEquiv)
  have integral (b : L) (hb : b ∈ Z) : IsIntegral R b :=
    isIntegral_trans (R := R) (A := A) b ((Algebra.IsIntegral.isIntegral (R := A) (⟨b,hb⟩ : Z)).map Z.val)
  let N : Subalgebra A L := { (integralClosure R L).toSubring with
    algebraMap_mem' := fun b => b.property.map (IsScalarTower.toAlgHom R K L) }
  have hx : x ∈ N := integral x (Algebra.subset_adjoin (Set.mem_insert ..))
  have hy : y ∈ N := integral y (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))
  obtain ⟨α,β,hα,hβ,ax,ay,bx,by'⟩ := sheets_on_chosen_normalization (R := R) (K := K)
    a H x y ha hm hn xy sum gen deg N (fun b => b.property) hx hy P hP hH
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,rfl,rfl,α,β,?_,ax,ay,bx,by'⟩
  intro z t ht
  have he : (⟨(t:L),t.property⟩ : N)=algebraMap A N z := Subtype.ext ht
  exact ⟨(congrArg α he).trans (DFunLike.congr_fun hα z),(congrArg β he).trans (DFunLike.congr_fun hβ z)⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
