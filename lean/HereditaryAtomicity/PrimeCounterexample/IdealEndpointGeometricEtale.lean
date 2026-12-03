import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field

/-!
# Étaleness of geometrically reduced finite fibres

After scalar extension to an algebraic closure, a reduced finite algebra is
a product of finite separable fields. Étaleness descends along this field extension.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibre

open scoped TensorProduct

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal

private theorem etale_over_algebraic_closure (K D : Type*) [Field K] [IsAlgClosed K]
    [CommRing D] [Algebra K D] [Module.Finite K D] [IsReduced D] : Algebra.Etale K D := by
  classical
  have : IsArtinianRing D := isArtinian_of_tower K inferInstance
  apply (Algebra.Etale.iff_exists_algEquiv_prod K D).mpr
  exact ⟨MaximalSpectrum D, inferInstance, fun P => D ⧸ P.asIdeal, inferInstance, inferInstance,
    (IsArtinianRing.equivPi D).restrictScalars K, fun _ => ⟨inferInstance, inferInstance⟩⟩

/-- A finite algebra over any field is étale if its geometric fibre is reduced. -/
theorem etale_of_reduced_geometric_fibre (k D : Type*) [Field k] [CommRing D]
    [Algebra k D] [Module.Finite k D] [IsReduced (AlgebraicClosure k ⊗[k] D)] :
    Algebra.Etale k D := by
  have := etale_over_algebraic_closure (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] D)
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat (AlgebraicClosure k)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointFibre
