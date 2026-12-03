import HereditaryAtomicity.PrimeCounterexample.NonnormalPairedFrobenius

/-! # The arithmetic and geometric fields throughout a finite batch -/

namespace HereditaryAtomicity.PrimeCounterexample

open scoped IntermediateField

/-- Both fields are literal subfields of the same closure. Extra
geometric constants can be algebraic of infinite degree. -/
structure EmbeddedFieldPair (k c Ω : Type*) [Field k] [Field c] [Field Ω]
    [Algebra k Ω] [Algebra c Ω] where
  arithmetic : IntermediateField k Ω
  geometric : IntermediateField c Ω
  contains : arithmetic.toSubfield≤geometric.toSubfield
  separable : letI := (Subfield.inclusion contains).toAlgebra
    Algebra.IsSeparable arithmetic geometric

variable {k c Ω : Type*} [Field k] [Field c] [Field Ω] [Algebra k Ω] [Algebra c Ω]

/-- Embed a separable pair of rational seed fields using their given
embeddings, with no choice of an arithmetic conjugate. -/
noncomputable def EmbeddedFieldPair.seed [Algebra k c] [IsScalarTower k c Ω]
    [Algebra.IsSeparable k c] : EmbeddedFieldPair k c Ω := by
  let K := (⊥ : IntermediateField k Ω)
  let F := (⊥ : IntermediateField c Ω)
  have h : K.toSubfield≤F.toSubfield := by
    rintro x hx
    obtain ⟨a,rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨algebraMap k c a,(IsScalarTower.algebraMap_apply k c Ω a).symm⟩
  refine ⟨K,F,h,?_⟩
  let := (Subfield.inclusion h).toAlgebra
  let e := IntermediateField.botEquiv k Ω
  let f := IntermediateField.botEquiv c Ω
  apply (Algebra.IsSeparable.iff_of_equiv_equiv e.toRingEquiv f.toRingEquiv ?_).mpr inferInstance
  apply RingHom.ext
  intro x
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp x.property
  have H : algebraMap k K a=x := Subtype.ext ha
  rw [← H]
  symm
  change f ((Subfield.inclusion h) (algebraMap k K a))=algebraMap k c (e (algebraMap k K a))
  have he : Subfield.inclusion h (algebraMap k K a)=algebraMap c F (algebraMap k c a) :=
    Subtype.ext (IsScalarTower.algebraMap_apply k c Ω a)
  rw [he,f.commutes,e.commutes]
  rfl

/-- Each ordinary or inserted cover preserves the separable extension
between the two new fields, on the selected common root. -/
noncomputable def EmbeddedFieldPair.adjoinRoot (S : EmbeddedFieldPair k c Ω) (y : Ω)
    (hs : Algebra.IsSeparable S.geometric S.geometric⟮y⟯) : EmbeddedFieldPair k c Ω := by
  let K := S.arithmetic
  let F := S.geometric
  let K' := K⟮y⟯
  let F' := F⟮y⟯
  let := (Subfield.inclusion S.contains).toAlgebra
  let : IsScalarTower K F Ω := .of_algebraMap_eq fun _ => rfl
  let : Algebra K F' := ((algebraMap F F').comp (algebraMap K F)).toAlgebra
  let : IsScalarTower K F F' := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower K F' Ω := .of_algebraMap_eq fun _ => rfl
  have h : K'.toSubfield≤F'.toSubfield :=
    (show K' ≤ F'.restrictScalars K from
      IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self F y))
  refine ⟨K'.restrictScalars k,F'.restrictScalars c,h,?_⟩
  let := (Subfield.inclusion h).toAlgebra
  let : IsScalarTower K K' F' := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsSeparable K F := S.separable
  let : Algebra.IsSeparable F F' := hs
  let : Algebra.IsSeparable K F' := Algebra.IsSeparable.trans K F F'
  exact Algebra.isSeparable_tower_top_of_isSeparable K K' F'

/-- A full pure round preserves relative separability by applying the
same power isomorphism to both fields. -/
noncomputable def EmbeddedFieldPair.pure (S : EmbeddedFieldPair k c Ω) (p : ℕ) [Fact p.Prime]
    [CharP Ω p] [PerfectRing Ω p] (d : ℕ) : EmbeddedFieldPair k c Ω where
  arithmetic := geometricRootField p S.arithmetic d
  geometric := geometricRootField p S.geometric d
  contains := fun _ hx => S.contains hx
  separable := separable_between_full_root_fields p S.arithmetic.toSubfield S.geometric.toSubfield S.contains d
    S.separable

private theorem relative_separability_of_eq {A B A' B' : Subfield Ω}
    (i : A≤B) (j : A'≤B') (ha : A=A') (hb : B=B') :
    (letI := (Subfield.inclusion i).toAlgebra; Algebra.IsSeparable A B) →
    (letI := (Subfield.inclusion j).toAlgebra; Algebra.IsSeparable A' B') := by
  subst A' B'
  exact id

/-- Realize a full pure pair on the same chosen weighted root used in
the raw affine order. This form retains the simple field and its
coordinate without transporting the new ring along an equivalence. -/
noncomputable def EmbeddedFieldPair.adjoinPure (S : EmbeddedFieldPair k c Ω) (p : ℕ)
    [Fact p.Prime] [CharP Ω p] [PerfectRing Ω p] (d : ℕ) (u : Ω)
    (hK : S.arithmetic⟮u⟯.toSubfield=(geometricRootField p S.arithmetic d).toSubfield)
    (hF : S.geometric⟮u⟯.toSubfield=(geometricRootField p S.geometric d).toSubfield) :
    EmbeddedFieldPair k c Ω := by
  let R := S.pure p d
  have h : S.arithmetic⟮u⟯.toSubfield≤S.geometric⟮u⟯.toSubfield := by
    rw [hK,hF]
    exact R.contains
  exact ⟨S.arithmetic⟮u⟯.restrictScalars k,S.geometric⟮u⟯.restrictScalars c,h,
    relative_separability_of_eq R.contains h hK.symm hF.symm R.separable⟩

end HereditaryAtomicity.PrimeCounterexample
