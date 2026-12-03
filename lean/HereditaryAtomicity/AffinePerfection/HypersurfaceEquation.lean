import HereditaryAtomicity.AffinePerfection.BertiniAffineSpread

namespace HereditaryAtomicity.AffinePerfection

open scoped TensorProduct

/-- If the affine hypersurface embeds in a ring which remains integral after a
change of coefficients, its nonzero defining equation remains irreducible. -/
theorem irreducible_map_of_isDomain_tensor_hypersurface
    {F Ω E σ : Type*} [Field F] [Field Ω] [CommRing E] [Algebra F Ω] [Algebra F E]
    [IsDomain (Ω ⊗[F] E)] {f : MvPolynomial σ F} (hf : f ≠ 0)
    (j : hypersurfaceAlgebra f →ₐ[F] E) (hj : Function.Injective j) :
    Irreducible (MvPolynomial.map (algebraMap F Ω) f) := by
  let g := MvPolynomial.map (algebraMap F Ω) f
  have hg : g ≠ 0 := fun hz => hf ((MvPolynomial.map_injective _ (algebraMap F Ω).injective)
    (hz.trans (map_zero _).symm))
  let i : Ω ⊗[F] hypersurfaceAlgebra f →ₐ[Ω] Ω ⊗[F] E :=
    Algebra.TensorProduct.map (AlgHom.id Ω Ω) j
  have hi : Function.Injective i := Module.Flat.lTensor_preserves_injective_linearMap j.toLinearMap hj
  have : IsDomain (Ω ⊗[F] hypersurfaceAlgebra f) := Function.Injective.isDomain i.toRingHom hi
  let e := hypersurfaceBaseChange (E := Ω) f
  have hd : IsDomain (hypersurfaceAlgebra g) := e.symm.injective.isDomain _
  exact ((Ideal.span_singleton_prime hg).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hd)).irreducible

end HereditaryAtomicity.AffinePerfection
