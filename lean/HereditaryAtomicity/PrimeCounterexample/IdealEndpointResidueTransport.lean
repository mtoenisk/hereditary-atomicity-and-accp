import HereditaryAtomicity.PrimeCounterexample.IdealEndpointDivisorProbes

/-! # Transport of marked protected tests to the embedded affine model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees

open Polynomial

/-- The branch, its nonvanishing conditions, and separable irreducibility
are invariant under any isomorphism of the actual residue field. -/
theorem residueTests_fieldEquiv {A L E : Type*} [CommRing A] [Field L] [Field E]
    (f : A →+* L) (e : L ≃+* E) {H W : A} {F : A[X]} {m n q : ℕ}
    (hs : ResidueTests f H W F m n q) : ResidueTests (e.toRingHom.comp f) H W F m n q := by
  let T := protectedPolynomial (f H) (f H) (f W) (F.map f) m n q
  let g := e.toRingHom.comp f
  have h : T.map e.toRingHom = protectedPolynomial (g H) (g H) (g W) (F.map g) m n q := by
    simp only [T,g,map_protectedPolynomial,Polynomial.map_map,RingHom.comp_apply]
  obtain ⟨hbranch,hirr,hsep⟩ := hs
  refine ⟨?_,h ▸ (MulEquiv.irreducible_iff (f := Polynomial.mapEquiv e)).mpr hirr,
    h ▸ hsep.map (f := e.toRingHom)⟩
  intro hzero
  obtain ⟨hconst,hm⟩ := hbranch ((map_eq_zero_iff e e.injective).mp hzero)
  refine ⟨?_,?_⟩
  · rw [coeff_map]
    change e (f W) - e (f (F.coeff 0)) ≠ 0
    rw [← map_sub,map_ne_zero_iff e e.injective]
    simpa only [coeff_map] using hconst
  · rw [← map_natCast e m,map_ne_zero_iff e e.injective]
    exact hm

/-- A presentation of an affine ring by an equivalent tensor model induces
the canonical residue-field isomorphism at the contracted prime. -/
theorem residueTests_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (P : Ideal B) [P.IsPrime] {H W : A} {F : A[X]} {m n q : ℕ}
    (h : ResidueTests (algebraMap A (P.comap e.toRingHom).ResidueField) H W F m n q) :
    ResidueTests (algebraMap B P.ResidueField) (e H) (e W) (F.map e.toRingHom) m n q := by
  let Q := P.comap e.toRingHom
  let j := Ideal.ResidueField.map Q P e.toRingHom rfl
  let d := RingEquiv.ofBijective j (e.surjectiveOnStalks.residueFieldMap_bijective Q P rfl)
  have hc : d.toRingHom.comp (algebraMap A Q.ResidueField) = (algebraMap B P.ResidueField).comp e.toRingHom :=
    RingHom.ext (Ideal.ResidueField.map_algebraMap Q P e.toRingHom rfl)
  have hd := residueTests_fieldEquiv (algebraMap A Q.ResidueField) d h
  rw [hc] at hd
  simpa only [ResidueTests,Polynomial.map_map,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe] using hd

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibreDegrees
