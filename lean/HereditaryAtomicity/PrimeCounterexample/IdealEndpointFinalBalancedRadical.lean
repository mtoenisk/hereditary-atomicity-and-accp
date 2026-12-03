import HereditaryAtomicity.PrimeCounterexample.IdealEndpointFinalChartRank
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointConstantDescent
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedRadicalStage
import HereditaryAtomicity.PrimeCounterexample.MixedBalancedImage

/-! # The balanced repair over all intermediate constant fields -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedCommonImage MixedBalanced BalancedCover CharTwoCounterexample
open scoped TensorProduct

variable {U : Type*} [Field U] (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    [Algebra K U] [Algebra Ω U] [IsScalarTower K Ω U]
    {A B : Subring U} (i : A ≤ B) (p : ℕ) [Fact p.Prime] [CharP K p]
local notation "D₀" => Stage K A
local notation "G₀" => Stage Ω A
local notation "N₀" => Stage K B

/-- The arithmetic presentation of a chosen balanced repair descends to every
intermediate coefficient field. Its absolute domain and étale equations force
the same presentation and preservation of all radical ideals there. -/
theorem balanced_radical_at_constants (f : A) {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (hpm : ¬p∣m) (hsum : p∣m+n)
    (g : FactorCover.Ring f m n →+* U) (acts : g.comp (algebraMap A _) = A.subtype)
    (image : B = g.range) (absDomain : IsDomain (FactorCover.Ring (oldMap Ω A f) m n)) :
    letI := finalChartAlgebra K i
    ∀ J : Ideal D₀, J.IsRadical → (J.map (algebraMap D₀ N₀)).IsRadical := by
  let := finalChartAlgebra K i
  let := intermediateAlgebra K Ω A
  let z := oldMap K A f
  let C := FactorCover.Ring z m n
  have : CharP D₀ p := charP_of_injective_algebraMap (algebraMap K D₀).injective p
  obtain ⟨_,_,_,_⟩ := finite_free_etale p z hm hn hpm hsum
  let : IsDomain (FactorCover.Ring (algebraMap D₀ G₀ z) m n) := absDomain
  let E := FactorCover.baseChangeEquiv G₀ z m n
  let t : C →ₐ[D₀] G₀ ⊗[D₀] C := Algebra.TensorProduct.includeRight
  have inject : Function.Injective t := Algebra.TensorProduct.includeRight_injective
    (show Function.Injective (algebraMap D₀ G₀) from fun a b e =>
      Subtype.ext (congrArg (fun u : G₀ => (u : U)) e))
  have : IsDomain C := (E.injective.comp inject).isDomain (E.toRingHom.comp t.toRingHom)
  obtain ⟨e,_,_⟩ := geometric_image_equiv f m n hm hn g D₀ N₀ (Algebra.adjoin_mono i)
    (congrArg (fun Q : Subring U => Stage K Q) image) z (RingHom.congr_fun acts f).symm
    (fun a => (RingHom.congr_fun acts a).symm ▸ (oldMap K A a).property)
  intro J hJ
  apply radical_of_equiv_map e.symm.toRingEquiv
  rw [Ideal.map_map]
  change (J.map (e.symm.toRingHom.comp (algebraMap D₀ N₀))).IsRadical
  rw [show e.symm.toRingHom.comp (algebraMap D₀ N₀) = algebraMap D₀ C from RingHom.ext e.symm.commutes]
  exact map_isRadical p z hm hn hpm hsum J hJ

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
