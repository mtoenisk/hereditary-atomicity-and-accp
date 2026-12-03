import HereditaryAtomicity.AffinePerfection.MarkedJets
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Tangent equations at ordinary and boundary marks

The local linear equations in the affine slicing lemma cut out a plane of the
requested dimension, carrying the marked tangent direction and transverse to
the boundary. Simultaneous interpolation of cotangent vectors gives actual
homogeneous equations.
-/

open Module MvPolynomial

namespace HereditaryAtomicity.AffinePerfection

/-- Choose independent equations for a plane of dimension `d` containing a
given tangent subspace. Independence is expressed by simultaneous surjectivity. -/
theorem exists_tangent_equations {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (S : Submodule k V) (d : ℕ)
    (hS : finrank k S ≤ d) (hd : d ≤ finrank k V) :
    ∃ Q : V →ₗ[k] (Fin (finrank k V - d) → k), Function.Surjective Q ∧
      S ≤ Q.ker ∧ finrank k Q.ker = d := by
  have hdim := S.finrank_quotient_add_finrank
  have hle : finrank k V - d ≤ finrank k (V ⧸ S) := by omega
  let b := (Module.finBasis k (V ⧸ S)).equivFun
  let proj : (Fin (finrank k (V ⧸ S)) → k) →ₗ[k] (Fin (finrank k V - d) → k) :=
    LinearMap.pi (fun i => LinearMap.proj (Fin.castLE hle i))
  let Q := proj.comp (b.toLinearMap.comp S.mkQ)
  have hp : Function.Surjective proj := (Fin.castLE_injective hle).surjective_comp_right
  have hQ : Function.Surjective Q := hp.comp (b.surjective.comp S.mkQ_surjective)
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro v hv
    change proj (b (S.mkQ v)) = 0
    rw [S.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hv, map_zero, map_zero]
  · have h := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hQ, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
    omega

/-- At a marked boundary point, a plane of dimension at least two may carry
the required tangent vector while meeting the boundary transversely. -/
theorem exists_transverse_tangent_equations {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (v : V) (boundary : V →ₗ[k] k) (hb : boundary ≠ 0)
    (d : ℕ) (hd₂ : 2 ≤ d) (hd : d ≤ finrank k V) :
    ∃ Q : V →ₗ[k] (Fin (finrank k V - d) → k), Function.Surjective Q ∧
      finrank k Q.ker = d ∧ Q v = 0 ∧ Function.Surjective (boundary.domRestrict Q.ker) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, boundary u ≠ 0 := by
    by_contra! h
    exact hb (LinearMap.ext h)
  let s : Finset V := {v, u}
  let S := Submodule.span k (s : Set V)
  have hrank : finrank k S ≤ d := by
    apply (finrank_span_finset_le_card (R := k) s).trans
    exact (Finset.card_insert_le ..).trans (by simpa using hd₂)
  obtain ⟨Q, hQ, hSQ, hdim⟩ := exists_tangent_equations S d hrank hd
  have hv : v ∈ S := Submodule.subset_span (by simp [s])
  have hu' : u ∈ S := Submodule.subset_span (by simp [s])
  refine ⟨Q, hQ, hdim, hSQ hv, ?_⟩
  intro c
  refine ⟨(c / boundary u) • (⟨u, hSQ hu'⟩ : Q.ker), ?_⟩
  change boundary ((c / boundary u) • u) = c
  simp [hu]

/-- In a fixed high degree, homogeneous equations can realize any cotangent
vectors at a finite set of closed points, vanishing at all those points. -/
theorem exists_prescribed_cotangent_sections {k A σ ι : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [Finite ι]
    (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    (M : ι → Ideal A) (hM : ∀ i, (M i).IsMaximal) (hd : Function.Injective M) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ w : ∀ i, (M i).Cotangent,
      ∃ F : MvPolynomial (Option σ) k, F.IsHomogeneous d ∧
        ∀ i, ∃ h : π (restrictStandardChart k σ F) ∈ M i,
          (M i).toCotangent ⟨π (restrictStandardChart k σ F), h⟩ = w i := by
  obtain ⟨d₀, h⟩ := exists_prescribed_homogeneous_jets π hπ M hM hd (fun _ => 2)
  refine ⟨d₀, fun d hd' w => ?_⟩
  choose a ha using fun i => (M i).toCotangent_surjective (w i)
  obtain ⟨F, hF, hjet⟩ := h d hd' (fun i => Ideal.Quotient.mk _ (a i))
  refine ⟨F, hF, fun i => ?_⟩
  have hm := Ideal.Quotient.eq.mp (hjet i)
  have hle : M i ^ 2 ≤ M i := Ideal.pow_le_self (by decide)
  have hFi := (M i).add_mem (hle hm) (a i).property
  rw [sub_add_cancel] at hFi
  exact ⟨hFi, ((M i).toCotangent_eq.mpr hm).trans (ha i)⟩

/-- The cotangent space of a closed point embeds in its finite algebra of first jets. -/
theorem finiteDimensional_cotangent_of_maximal {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (M : Ideal A) [M.IsMaximal] :
    FiniteDimensional k M.Cotangent := by
  let : FiniteDimensional k (A ⧸ M ^ 2) := finiteDimensional_quotient_maximal_pow k A M 2
  exact FiniteDimensional.of_injective (M.cotangentToQuotientSquare.restrictScalars k)
    M.cotangentToQuotientSquare_injective

/-- Prescribe simultaneously the differential of each actual homogeneous
equation on the tangent space dual to the cotangent space at each rational
mark. The degree bound is uniform in the number and choice of equations. -/
theorem exists_equations_with_prescribed_differentials {k A σ ι : Type*}
    [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Finite ι]
    (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    (M : ι → Ideal A) (hM : ∀ i, (M i).IsMaximal) (hd : Function.Injective M) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ c : ℕ, ∀ w : Fin c → ∀ i, Dual k (Dual k (M i).Cotangent),
      ∃ F : Fin c → MvPolynomial (Option σ) k, ∀ j, (F j).IsHomogeneous d ∧
        ∀ i, ∃ h : π (restrictStandardChart k σ (F j)) ∈ M i, ∀ δ : Dual k (M i).Cotangent,
          δ ((M i).toCotangent ⟨π (restrictStandardChart k σ (F j)), h⟩) = w j i δ := by
  let : ∀ i, FiniteDimensional k (M i).Cotangent :=
    fun i => finiteDimensional_cotangent_of_maximal (M i)
  obtain ⟨d₀, h⟩ := exists_prescribed_cotangent_sections π hπ M hM hd
  refine ⟨d₀, fun d hd' c w => ?_⟩
  choose F hF hcot using fun j => h d hd' (fun i => (evalEquiv k (M i).Cotangent).symm (w j i))
  refine ⟨F, fun j => ⟨hF j, fun i => ?_⟩⟩
  obtain ⟨hi, hvalue⟩ := hcot j i
  exact ⟨hi, fun δ => by rw [hvalue, apply_evalEquiv_symm_apply]⟩

/-- In a sufficiently large common degree, choose actual equations realizing
the slice-tangent planes at all boundary marks. Their independent differential
equations give planes of dimension `r` containing the designated directions
and transverse to the prescribed boundary covectors. -/
theorem exists_transverse_marked_sections {k A σ ι : Type*}
    [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Finite ι]
    (π : MvPolynomial σ k →ₐ[k] A) (hπ : Function.Surjective π)
    (M : ι → Ideal A) (hM : ∀ i, (M i).IsMaximal) (hd : Function.Injective M)
    (n r : ℕ) (h₂ : 2 ≤ r) (hr : r ≤ n)
    (hn : ∀ i, finrank k (Dual k (M i).Cotangent) = n)
    (v : ∀ i, Dual k (M i).Cotangent)
    (boundary : ∀ i, Dual k (Dual k (M i).Cotangent)) (hb : ∀ i, boundary i ≠ 0) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ (F : Fin (n - r) → MvPolynomial (Option σ) k)
      (Q : ∀ i, Dual k (M i).Cotangent →ₗ[k] (Fin (n - r) → k)),
      (∀ i, Function.Surjective (Q i) ∧ finrank k (Q i).ker = r ∧ Q i (v i) = 0 ∧
        Function.Surjective ((boundary i).domRestrict (Q i).ker)) ∧
      ∀ j, (F j).IsHomogeneous d ∧ ∀ i, ∃ h : π (restrictStandardChart k σ (F j)) ∈ M i,
        ∀ δ : Dual k (M i).Cotangent,
          δ ((M i).toCotangent ⟨π (restrictStandardChart k σ (F j)), h⟩) = Q i δ j := by
  let : ∀ i, FiniteDimensional k (M i).Cotangent :=
    fun i => finiteDimensional_cotangent_of_maximal (M i)
  have localPlanes (i : ι) : ∃ Q : Dual k (M i).Cotangent →ₗ[k] (Fin (n - r) → k),
      Function.Surjective Q ∧ finrank k Q.ker = r ∧ Q (v i) = 0 ∧
        Function.Surjective ((boundary i).domRestrict Q.ker) := by
    rw [← hn i]
    exact exists_transverse_tangent_equations (v i) (boundary i) (hb i) r h₂
      (by simpa only [hn i] using hr)
  choose Q hQ using localPlanes
  obtain ⟨d₀, h⟩ := exists_equations_with_prescribed_differentials π hπ M hM hd
  refine ⟨d₀, fun d hd' => ?_⟩
  obtain ⟨F, hF⟩ := h d hd' (n - r) (fun j i => (LinearMap.proj j).comp (Q i))
  exact ⟨F, Q, hQ, hF⟩

end HereditaryAtomicity.AffinePerfection
