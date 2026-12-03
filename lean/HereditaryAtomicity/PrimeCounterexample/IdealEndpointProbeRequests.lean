import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricLabel
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking
import HereditaryAtomicity.PrimeCounterexample.MixedIncidenceLocus
import Mathlib.RingTheory.Flat.Basic

/-! # Finite old requests for every future divisor over a protected seed equation

Contract a height-one prime of the scalar-extended affine ring containing one
of the finitely many protected nonzero elements. Flatness bounds the height of
the contraction above, and the element it contains bounds the height below.
All conjugates of a finite normalization point of that old divisor are then
included in the same fixed list.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricLabel

open AffinePerfection MixedDivisorMarking
open scoped TensorProduct

theorem exists_probe_requests {k Ω A : Type*} [Field k] [Finite k] [Field Ω] [Algebra k Ω]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [IsNoetherianRing A]
    (H : A) (fs : Finset A) : ∃ points : Finset (A →+* Ω),
    ∀ (F : Type*) [Field F] [Algebra k F] (Q : Ideal (F ⊗[k] A)) [Q.IsPrime],
      Q.height ≤ 1 → (∃ f ∈ fs, f ≠ 0 ∧ (1:F) ⊗ₜ[k] f ∈ Q) →
      ∃ U : ClosedProbe (Q.comap (Algebra.TensorProduct.includeRight.toRingHom : A →+* F ⊗[k] A)) H,
        U.points k Ω ⊆ points := by
  classical
  let marks := fs.biUnion (seedZeros A)
  let U (P : marks) := Classical.choice (exists_closedProbe (k := k) P.val.val.asIdeal H)
  refine ⟨Finset.univ.biUnion (fun P : marks => (U P).points k Ω),?_⟩
  intro F _ _ Q hQ hheight hf
  obtain ⟨f,hs,hf,hmem⟩ := hf
  let B := F ⊗[k] A
  let := Algebra.TensorProduct.rightAlgebra (R := k) (A := F) (B := A)
  have : Module.Flat A B := Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight k A F).symm.toLinearEquiv
  let P := Q.under A
  have htop : P.height ≤ 1 := MixedIncidence.under_height_le_of_goingDown (A := A) 1 ⟨Q,hQ⟩ hheight
  have hbot : 1 ≤ P.height := (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf)).trans (Ideal.height_mono (P.span_singleton_le_iff_mem.mpr hmem))
  let pt : HeightOnePoint A := ⟨⟨P,inferInstance⟩,htop.antisymm hbot⟩
  have hpt : pt ∈ marks := Finset.mem_biUnion.mpr ⟨f,hs,(mem_seedZeros pt f).mpr ⟨hf,hmem⟩⟩
  exact ⟨U ⟨pt,hpt⟩,fun v hv => Finset.mem_biUnion.mpr ⟨⟨pt,hpt⟩,Finset.mem_univ _,hv⟩⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGeometricLabel
