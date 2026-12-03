import HereditaryAtomicity.PrimeCounterexample.MixedTwistGeometry
import HereditaryAtomicity.PrimeCounterexample.MixedSlopeSpread
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Testing the generic slope fibre in a chosen algebraically closed field -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedVerticalSpread

open scoped TensorProduct

/-- A geometrically integral fibre over one algebraically closed model of the generic
slope point gives an integral generic fibre over every extension of the slope field. -/
theorem generic_domain_of_independent_slopes {k C A : Type*} [Field k] [Field C] [IsAlgClosed C]
    [Algebra k C] [CommRing A] [Algebra (MvPolynomial (Fin 3) k) A]
    (b : Fin 3 → C) (hb : AlgebraicIndependent k b)
    (hC : letI := (MvPolynomial.aeval (R := k) b).toRingHom.toAlgebra
      IsDomain (C ⊗[MvPolynomial (Fin 3) k] A))
    (F Ω : Type*) [Field F] [Algebra (MvPolynomial (Fin 3) k) F] [IsFractionRing (MvPolynomial (Fin 3) k) F]
    [Field Ω] [Algebra F Ω] [Algebra (MvPolynomial (Fin 3) k) Ω] [IsScalarTower (MvPolynomial (Fin 3) k) F Ω] :
    IsDomain (Ω ⊗[MvPolynomial (Fin 3) k] A) := by
  let U := MvPolynomial (Fin 3) k
  let G := F ⊗[U] A
  let j := (MvPolynomial.aeval (R := k) b).toRingHom
  let : Algebra U C := j.toAlgebra
  let hj : Function.Injective j := algebraicIndependent_iff_injective_aeval.mp hb
  let f : F →+* C := IsFractionRing.lift hj
  let : Algebra F C := f.toAlgebra
  have : IsScalarTower U F C := .of_algebraMap_eq fun z => (IsFractionRing.lift_algebraMap hj z).symm
  have : IsDomain (C ⊗[U] A) := hC
  have : IsDomain (C ⊗[F] G) := (Algebra.TensorProduct.cancelBaseChange U F C C A).injective.isDomain _
  let i : AlgebraicClosure F →ₐ[F] C := IsAlgClosed.lift
  let φ := Algebra.TensorProduct.map i (AlgHom.id F G)
  have hi : Function.Injective φ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := G) i.toLinearMap i.injective
  have : IsDomain (AlgebraicClosure F ⊗[F] G) := hi.isDomain φ
  have : IsDomain (Ω ⊗[F] G) := MixedAffineDescent.isDomain_field_baseChange G (AlgebraicClosure F) Ω
  exact (Algebra.TensorProduct.cancelBaseChange U F Ω Ω A).symm.injective.isDomain _

end HereditaryAtomicity.PrimeCounterexample.MixedVerticalSpread
