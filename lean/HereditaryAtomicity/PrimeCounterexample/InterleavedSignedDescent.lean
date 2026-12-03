import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryDivisor
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibres
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-! # Recovering the old scalar from the normalized signed power basis -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation
open scoped Polynomial TensorProduct

/-- A single basis coefficient of a scalar extension recovers the
actual scalar in the input ring, with no assumption of normality. -/
theorem scalar_on_basis_descends {A B S I : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [CommRing S] [Algebra A S] (inj : Function.Injective (algebraMap A S))
    (b : Module.Basis I A B) (i : I) (g : B) (s : S)
    (h : 1 ⊗ₜ[A] g = s • (b.baseChange S i)) :
    ∃ a : A, algebraMap A S a = s ∧ g = a • b i := by
  classical
  let a := b.repr g i
  have coeff := congrArg (fun w => (b.baseChange S).repr w i) h
  have ha : algebraMap A S a = s := by
    simpa [a,Algebra.smul_def] using coeff
  let : Module.Free A B := Module.Free.of_basis b
  let u : B →ₐ[A] S ⊗[A] B := Algebra.TensorProduct.includeRight
  refine ⟨a,ha,Algebra.TensorProduct.includeRight_injective (A := S) (B := B) inj ?_⟩
  change u g = u (a • b i)
  rw [map_smul]
  rw [Module.Basis.baseChange_apply,← ha,algebraMap_smul] at h
  exact h

/-- If the normalized ordinary ring writes the image of a raw divisor
as a scalar times a ratio power in the signed basis, that scalar comes
from the old raw order and divides the raw dividend there. -/
theorem raw_factor_of_normalized_ratio_power {A S : Type*} [CommRing A] [IsDomain A]
    [CommRing S] [Algebra A S] (inj : Function.Injective (algebraMap A S))
    (e w : A) (F : A[X]) {m n : ℕ} (he : e ≠ 0) (hm : 0 < m) (hF : F.natDegree < n)
    (f : A) (g : Ring e w F m n) (hg : g ∣ algebraMap A _ f)
    (s : S) (l : ℕ) (hl : l ≤ n)
    (shape : baseChangeEquiv S e w F m n (1 ⊗ₜ[A] g) =
      ratio (algebraMap A S e) (algebraMap A S w) (F.map (algebraMap A S)) m n ^ l *
        algebraMap S _ s) :
    ∃ a : A, algebraMap A S a = s ∧ a ∣ f ∧ g = algebraMap A _ a * ratio e w F m n ^ l := by
  let b := signedBasis e w F he hm hF
  let i : Fin (n+1) ⊕ Fin (m-1) := Sum.inl ⟨l,by omega⟩
  have bi : b i = ratio e w F m n ^ l := by simp [b,i,signedBasis,signedPowers]
  let β := baseChangeEquiv S e w F m n
  let u : Ring e w F m n →ₐ[A] S ⊗[A] Ring e w F m n := Algebra.TensorProduct.includeRight
  have coordinate := baseChangeEquiv_ratio S e w F m n
  have power : β (u ((ratio e w F m n)^l)) =
      ratio (algebraMap A S e) (algebraMap A S w) (F.map (algebraMap A S)) m n ^ l := by
    exact (congrArg β (u.toRingHom.map_pow _ l)).trans
      ((β.toRingHom.map_pow _ l).trans (congrArg (· ^ l) coordinate))
  have tensor : 1 ⊗ₜ[A] g = s • (b.baseChange S i) := by
    apply β.injective
    rw [map_smul,Module.Basis.baseChange_apply,bi]
    change β (1 ⊗ₜ[A] g) = s • β (u _)
    rw [power]
    exact shape.trans ((mul_comm _ _).trans (Algebra.smul_def _ _).symm)
  obtain ⟨a,ha,raw⟩ := scalar_on_basis_descends inj b i g s tensor
  rw [bi,Algebra.smul_def] at raw
  obtain ⟨c,hc⟩ := exists_ordinary_constant_projection e w F he hm hF
  rw [raw] at hg
  exact ⟨a,ha,dvd_of_linear_retraction c hc (dvd_of_mul_right_dvd hg),raw⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
