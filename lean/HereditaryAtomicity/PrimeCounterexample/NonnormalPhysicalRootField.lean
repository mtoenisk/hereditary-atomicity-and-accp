import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalNormalizedFiring

/-! # Specialization in the actual embedded field selected by a full-degree root -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IntermediateField
open scoped IntermediateField

/-- A root generating the indicated embedded extension with the full
presentation degree produces the two normalized points on that very
field. Neither the old nor the new field is replaced by a fresh model. -/
theorem sheets_of_embedded_root {R k Ω κ : Type*} [CommRing R] [Field k] [Field Ω] [Field κ] [IsAlgClosed κ]
    [Algebra k Ω] [Algebra R Ω] (K L : IntermediateField k Ω) [Algebra R K] [Algebra R L]
    [IsScalarTower R K Ω] [IsScalarTower R L Ω] [IsFractionRing (integralClosure R K) K]
    (leKG : K.toSubfield≤L.toSubfield) (x₀ y₀ : Ω) (genField : L.toSubfield=K⟮x₀⟯.toSubfield)
    (y_mem : y₀ ∈ L) (a H : integralClosure R K) (ha : a≠0) {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (degree : Module.finrank K K⟮x₀⟯=m+n) (eqProd : x₀*y₀=((a:K):Ω)) (eqSum : x₀^m+y₀^n=((H:K):Ω))
    (P : integralClosure R K →+* κ) (vanish : P a=0) (hH : P H=1) :
    ∃ X Y : integralClosure R L, ((X:L):Ω)=x₀ ∧ ((Y:L):Ω)=y₀ ∧
      ∃ α β : integralClosure R L →+* κ, (∀ z : integralClosure R K, ∀ t : integralClosure R L,
        ((t:L):Ω)=((z:K):Ω) → α t=P z ∧ β t=P z) ∧ α X=0 ∧ α Y=1 ∧ β X=1 ∧ β Y=0 := by
  have sum_pos := Nat.add_pos_left hm n
  let j := Subfield.inclusion leKG
  let := j.toAlgebra
  let : IsScalarTower K L Ω := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower R K L := .of_algebraMap_eq fun a =>
    Subtype.ext ((IsScalarTower.algebraMap_apply R L Ω a).symm.trans (IsScalarTower.algebraMap_apply R K Ω a))
  let η : K⟮x₀⟯ ≃ₐ[K] L := {
    toFun a := ⟨a,genField.ge a.property⟩
    invFun b := ⟨b,genField.le b.property⟩
    left_inv _ := rfl, right_inv _ := rfl, map_mul' _ _ := rfl, map_add' _ _ := rfl
    commutes' _ := rfl }
  have deg : Module.finrank K L=m+n :=
    η.toLinearEquiv.finrank_eq.symm.trans (degree)
  let : FiniteDimensional K L := Module.finite_of_finrank_pos
    (deg ▸ sum_pos)
  let x : L := ⟨x₀,genField.ge (mem_adjoin_simple_self K x₀)⟩
  let y : L := ⟨y₀,y_mem⟩
  let inc := IsScalarTower.toAlgHom K L Ω
  have xgen : K⟮x⟯=(⊤ : IntermediateField K L) := by
    apply IntermediateField.map_injective inc
    rw [IntermediateField.adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map,
      show inc x=x₀ from rfl]
    ext a
    exact ⟨fun ha => ⟨⟨a,genField.ge ha⟩,rfl⟩,
      fun ⟨b,hb⟩ => hb ▸ genField.le b.property⟩
  have gen : K⟮x,y⟯=⊤ := by
    apply top_unique
    rw [← xgen]
    exact IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin K _ (Set.mem_insert ..))
  have xy : x*y=algebraMap K L (a:K) := Subtype.ext eqProd
  have sum : x^m+y^n=algebraMap K L (H:K) := Subtype.ext eqSum
  obtain ⟨X,Y,hx,hy,α,β,fixes,ax,ay,bx,by'⟩ := sheets_on_full_affine_normalization (R := R)
    a H x y ha hm hn xy sum gen deg P vanish hH
  exact ⟨X,Y,congrArg Subtype.val hx,congrArg Subtype.val hy,α,β,
    fun z t h => fixes z t (Subtype.ext h),ax,ay,bx,by'⟩

/-- Restrict the two geometric points to the arithmetic normalizations.
An old arithmetic point first extends integrally to geometric constants.
The terminal root equation forces its parameter to vanish there, while
taking powers preserves the residue one of the two complementary slots. -/
theorem powered_sheets_under_integral_constants {Ω κ : Type*} [Field Ω] [Field κ] [IsAlgClosed κ]
    {A B G H : Subring Ω} (ar : A≤B) (geo : G≤H) (old : A≤G) (newer : B≤H)
    (integral : (Subring.inclusion old).IsIntegral) (z : A) (root : G) (x y : H) (b c : B)
    (q power : ℕ) (hp : 0<power) (hr : root^q=(Subring.inclusion old z)^power)
    (hx : Subring.inclusion newer b=x^q) (hy : Subring.inclusion newer c=y^q)
    (split : ∀ g : G →+* κ, g root=0 → ∃ α β : H →+* κ,
      α.comp (Subring.inclusion geo)=g ∧ β.comp (Subring.inclusion geo)=g ∧ α x=1 ∧ β y=1)
    (P : A →+* κ) (hz : P z=0) : ∃ α β : B →+* κ,
      α.comp (Subring.inclusion ar)=P ∧ β.comp (Subring.inclusion ar)=P ∧ α b=1 ∧ β c=1 := by
  obtain ⟨g,hg⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral
    (Subring.inclusion old) (Subring.inclusion_injective old) integral P
  have h := congrArg g hr
  have h₀ : g (Subring.inclusion old z)=0 := (DFunLike.congr_fun hg z).trans hz
  rw [map_pow,map_pow,h₀,zero_pow hp.ne'] at h
  obtain ⟨α,β,hα,hβ,ax,by'⟩ := split g (eq_zero_of_pow_eq_zero h)
  let inc := Subring.inclusion newer
  have fixes (f : H →+* κ) (hf : f.comp (Subring.inclusion geo)=g) :
      (f.comp inc).comp (Subring.inclusion ar)=P :=
    RingHom.ext (fun a => (DFunLike.congr_fun hf (Subring.inclusion old a)).trans (DFunLike.congr_fun hg a))
  refine ⟨α.comp inc,β.comp inc,fixes _ hα,fixes _ hβ,?_,?_⟩
  · change α (Subring.inclusion newer b)=1
    rw [hx,map_pow,ax,one_pow]
  · change β (Subring.inclusion newer c)=1
    rw [hy,map_pow,by',one_pow]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
