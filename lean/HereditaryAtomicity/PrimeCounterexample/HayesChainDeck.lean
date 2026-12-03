import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierChains
import HereditaryAtomicity.PrimeCounterexample.HayesTruncatedCoordinates
import Mathlib.FieldTheory.Finite.Basic

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- The polynomial with constant one and the entries of the chain above it. -/
noncomputable def hayesChainPolynomial (u : Fin n → R) : R[X] := ofFn (n+1) (Fin.cons (α := fun _ => R) 1 u)

private theorem chainPolynomial_coeff (u : Fin n → R) (i : Fin (n+1)) :
    (hayesChainPolynomial u).coeff i.val = Fin.cons (α := fun _ => R) 1 u i := ofFn_coeff_eq_val_of_lt _ i.isLt

private theorem chainPolynomial_zero (u : Fin n → R) : (hayesChainPolynomial u).coeff 0 = 1 :=
  (chainPolynomial_coeff u 0).trans (Fin.cons_zero (α := fun _ => R) 1 u)

private theorem chainPolynomial_succ (u : Fin n → R) (i : Fin n) :
    (hayesChainPolynomial u).coeff (i.val+1) = u i := (chainPolynomial_coeff u i.succ).trans (Fin.cons_succ (α := fun _ => R) 1 u i)

/-- The universal truncated coefficient ring over an arbitrary coefficient algebra. -/
abbrev HayesChainJet (R : Type*) [CommRing R] (n : ℕ) := AdjoinRoot ((X : R[X]) ^ (n+1))

/-- The chain polynomial taken modulo `X^(n+1)`. -/
noncomputable def hayesChainJet (u : Fin n → R) : HayesChainJet R n :=
  AdjoinRoot.mk _ (hayesChainPolynomial u)

private theorem jet_mk_eq_iff (f g : R[X]) :
    AdjoinRoot.mk (X ^ (n+1)) f = AdjoinRoot.mk _ g ↔ ∀ i : Fin (n+1), f.coeff i = g.coeff i := by
  simp only [AdjoinRoot.mk_eq_mk, X_pow_dvd_iff, coeff_sub, sub_eq_zero]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

theorem hayesChainJet_injective : Function.Injective (hayesChainJet (R := R) (n := n)) := by
  intro u v he
  funext i
  have hc := (jet_mk_eq_iff _ _).mp he i.succ
  simpa only [Fin.val_succ, chainPolynomial_succ] using hc

/-- Coefficient change on jets over arbitrary commutative rings. -/
noncomputable def hayesChainJetMap (φ : R →+* S) (n : ℕ) : HayesChainJet R n →+* HayesChainJet S n :=
  AdjoinRoot.map φ _ _ (by simp)

theorem hayesChainJetMap_mk (φ : R →+* S) (n : ℕ) (f : R[X]) :
    hayesChainJetMap φ n (AdjoinRoot.mk _ f) = AdjoinRoot.mk _ (f.map φ) := by
  rw [hayesChainJetMap, AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
    ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

theorem hayesChainJet_map (φ : R →+* S) (u : Fin n → R) :
    hayesChainJetMap φ n (hayesChainJet u) = hayesChainJet (fun i => φ (u i)) := by
  rw [hayesChainJet, hayesChainJetMap_mk]
  apply (jet_mk_eq_iff _ _).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.val_zero, coeff_map, chainPolynomial_zero, map_one]
  · simp only [Fin.val_succ, coeff_map, chainPolynomial_succ]

/-- Coefficients in slots `1,...,n` of the truncated polynomial product. -/
noncomputable def hayesChainMultiply (d : R[X]) (u : Fin n → R) : Fin n → R :=
  fun i => (d * hayesChainPolynomial u).coeff (i.val+1)

theorem hayesChainJet_multiply (d : R[X]) (hd : d.coeff 0 = 1) (u : Fin n → R) :
    hayesChainJet (hayesChainMultiply d u) = AdjoinRoot.mk _ d * hayesChainJet u := by
  change AdjoinRoot.mk _ _ = AdjoinRoot.mk _ d * AdjoinRoot.mk _ _
  rw [← map_mul]
  apply (jet_mk_eq_iff _ _).mpr
  intro i
  refine Fin.cases ?_ (fun _ => ?_) i
  · simp only [Fin.val_zero, chainPolynomial_zero, mul_coeff_zero, hd, one_mul]
  · exact chainPolynomial_succ _ _

/-- The additive recurrences are the positive-degree coefficients of a single
multiplicative equality modulo `X^(n+1)`. -/
theorem hayesArtinSchreierChain_iff_jet {q : ℕ} (φ : R →+* R) (hφ : ∀ x : R, φ x = x ^ q)
    (c : R) (u : Fin n → R) : HayesArtinSchreierChain q c u ↔
    hayesChainJetMap φ n (hayesChainJet u) = AdjoinRoot.mk _ (1 + C c * X) * hayesChainJet u := by
  let U := hayesChainPolynomial u
  change HayesArtinSchreierChain q c u ↔
    hayesChainJetMap φ n (AdjoinRoot.mk _ U) = AdjoinRoot.mk _ (1 + C c * X) * AdjoinRoot.mk _ U
  rw [hayesChainJetMap_mk, ← map_mul, jet_mk_eq_iff]
  have hs (i : Fin n) : ((U.map φ).coeff (i.val+1) = ((1 + C c * X) * U).coeff (i.val+1)) ↔
      u i ^ q - u i = c * Fin.cons (α := fun _ => R) 1 u i.castSucc := by
    rw [coeff_map, hφ, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
    have hp : U.coeff i.val = Fin.cons (α := fun _ => R) 1 u i.castSucc := chainPolynomial_coeff u i.castSucc
    rw [hp, show U.coeff (i.val+1) = u i from chainPolynomial_succ u i]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro hu i
    refine Fin.cases ?_ (fun j => (hs j).mpr (hu j)) i
    simp only [Fin.val_zero, coeff_map, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul,
      coeff_X_mul_zero, mul_zero, add_zero, U, chainPolynomial_zero, map_one]
  · intro he i
    exact (hs i).mp (he i.succ)

variable {k : Type*} [Field k] [Algebra k R]

/-- The unique degree-at-most-`n` representative of a rational principal unit. -/
noncomputable def hayesChainDeckPolynomial (D : (Units.map (truncatedConstant k n).toMonoidHom).ker) : k[X] :=
  ofFn (n+1) (truncatedCoeffVector k n D.val.val)

private theorem deckPolynomial_mk (D : (Units.map (truncatedConstant k n).toMonoidHom).ker) :
    AdjoinRoot.mk (X ^ (n+1)) (hayesChainDeckPolynomial D) = D.val.val :=
  (truncateCoeffsEquiv k n).apply_symm_apply _

private theorem deckPolynomial_zero (D : (Units.map (truncatedConstant k n).toMonoidHom).ker) :
    (hayesChainDeckPolynomial D).coeff 0 = 1 := by
  have h0 := (mem_principalUnits_iff_truncatedCoeffVector_zero n D.val).mp D.property
  exact (ofFn_coeff_eq_val_of_lt _ (by omega : 0 < n+1)).trans h0

/-- Action by a rational truncated principal unit on the free chain coordinates. -/
noncomputable def hayesChainDeckTransform (D : (Units.map (truncatedConstant k n).toMonoidHom).ker)
    (u : Fin n → R) : Fin n → R := hayesChainMultiply ((hayesChainDeckPolynomial D).map (algebraMap k R)) u

/-- The action is exactly multiplication of jet classes after extension of scalars. -/
theorem hayesChainJet_deckTransform (D : (Units.map (truncatedConstant k n).toMonoidHom).ker)
    (u : Fin n → R) : hayesChainJet (hayesChainDeckTransform D u) =
      hayesChainJetMap (algebraMap k R) n D.val.val * hayesChainJet u := by
  rw [hayesChainDeckTransform, hayesChainJet_multiply _ (by rw [coeff_map, deckPolynomial_zero, map_one]),
    ← hayesChainJetMap_mk, deckPolynomial_mk]

/-- Any representative of the same truncated principal unit acts by the same polynomial formula. -/
theorem hayesChainDeckTransform_of_mk (D : (Units.map (truncatedConstant k n).toMonoidHom).ker)
    (d : k[X]) (hd : AdjoinRoot.mk (X ^ (n+1)) d = D.val.val) (u : Fin n → R) :
    hayesChainDeckTransform D u = hayesChainMultiply (d.map (algebraMap k R)) u := by
  have h0 := (mem_principalUnits_iff_truncatedCoeffVector_zero n D.val).mp D.property
  rw [← hd, truncatedCoeffVector_mk] at h0
  change d.coeff 0 = 1 at h0
  apply hayesChainJet_injective
  rw [hayesChainJet_deckTransform, hayesChainJet_multiply _ (by rw [coeff_map, h0, map_one]),
    ← hayesChainJetMap_mk, hd]

theorem hayesChainDeckTransform_one (u : Fin n → R) : hayesChainDeckTransform (k := k) 1 u = u := by
  apply hayesChainJet_injective
  rw [hayesChainJet_deckTransform]
  change hayesChainJetMap (algebraMap k R) n 1 * hayesChainJet u = _
  rw [map_one, one_mul]

theorem hayesChainDeckTransform_mul (D E : (Units.map (truncatedConstant k n).toMonoidHom).ker)
    (u : Fin n → R) : hayesChainDeckTransform (D * E) u = hayesChainDeckTransform D (hayesChainDeckTransform E u) := by
  apply hayesChainJet_injective
  rw [hayesChainJet_deckTransform, hayesChainJet_deckTransform, hayesChainJet_deckTransform]
  change hayesChainJetMap (algebraMap k R) n (D.val.val * E.val.val) * _ = _
  rw [map_mul, mul_assoc]

private theorem jetMap_scalar {T : Type*} [CommRing T] [Algebra k T] (φ : R →ₐ[k] T)
    (d : TruncatedCoefficients k n) : hayesChainJetMap φ.toRingHom n (hayesChainJetMap (algebraMap k R) n d) =
      hayesChainJetMap (algebraMap k T) n d := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective d
  rw [hayesChainJetMap_mk, hayesChainJetMap_mk, hayesChainJetMap_mk]
  apply (jet_mk_eq_iff _ _).mpr
  intro i
  simp only [coeff_map]
  exact φ.commutes (f.coeff i)

theorem hayesChainDeckTransform_map [Algebra k S] (φ : R →ₐ[k] S)
    (D : (Units.map (truncatedConstant k n).toMonoidHom).ker) (u : Fin n → R) :
    (fun i => φ (hayesChainDeckTransform D u i)) = hayesChainDeckTransform D (fun i => φ (u i)) := by
  apply hayesChainJet_injective
  change hayesChainJet (fun i => φ.toRingHom (hayesChainDeckTransform D u i)) =
    hayesChainJet (hayesChainDeckTransform D (fun i => φ.toRingHom (u i)))
  rw [← hayesChainJet_map φ.toRingHom, hayesChainJet_deckTransform, map_mul, jetMap_scalar,
    hayesChainJet_map, hayesChainJet_deckTransform]

theorem hayesChainDeckTransform_preserves [Fintype k]
    (D : (Units.map (truncatedConstant k n).toMonoidHom).ker) {c : R} {u : Fin n → R}
    (hu : HayesArtinSchreierChain (Fintype.card k) c u) :
    HayesArtinSchreierChain (Fintype.card k) c (hayesChainDeckTransform D u) := by
  let φ := FiniteField.frobeniusAlgHom k R
  have hφ : ∀ x : R, φ.toRingHom x = x ^ Fintype.card k := fun _ => rfl
  apply (hayesArtinSchreierChain_iff_jet φ.toRingHom hφ c _).mpr
  have he := (hayesArtinSchreierChain_iff_jet φ.toRingHom hφ c u).mp hu
  rw [hayesChainJet_deckTransform, map_mul, jetMap_scalar φ, he, mul_left_comm]

/-- A principal unit acts invertibly on the solution set for every fixed coefficient. -/
noncomputable def hayesChainDeckEquiv [Fintype k] (c : R)
    (D : (Units.map (truncatedConstant k n).toMonoidHom).ker) :
    {u : Fin n → R // HayesArtinSchreierChain (Fintype.card k) c u} ≃
      {u : Fin n → R // HayesArtinSchreierChain (Fintype.card k) c u} where
  toFun u := ⟨hayesChainDeckTransform D u.val, hayesChainDeckTransform_preserves D u.property⟩
  invFun u := ⟨hayesChainDeckTransform D⁻¹ u.val, hayesChainDeckTransform_preserves D⁻¹ u.property⟩
  left_inv u := by
    apply Subtype.ext
    change hayesChainDeckTransform D⁻¹ (hayesChainDeckTransform D u.val) = u.val
    rw [← hayesChainDeckTransform_mul, inv_mul_cancel, hayesChainDeckTransform_one]
  right_inv u := by
    apply Subtype.ext
    change hayesChainDeckTransform D (hayesChainDeckTransform D⁻¹ u.val) = u.val
    rw [← hayesChainDeckTransform_mul, mul_inv_cancel, hayesChainDeckTransform_one]

/-- In the finite-field coordinates the polynomial deck action is multiplication
of the actual truncated units, with the complete constant-inclusive coefficient vector. -/
theorem truncatedCoeffVector_deckTransform {F : Type*} [Field F] [Algebra k F]
    (D : (Units.map (truncatedConstant k n).toMonoidHom).ker) (U : (TruncatedCoefficients F n)ˣ)
    (u : Fin n → F) (hU : truncatedCoeffVector F n U.val = Fin.cons (α := fun _ => F) 1 u) :
    truncatedCoeffVector F n ((Units.map (truncatedCoefficientsMap (algebraMap k F) n).toMonoidHom D.val) * U).val =
      Fin.cons (α := fun _ => F) 1 (hayesChainDeckTransform D u) := by
  have hvec (v : Fin n → F) : truncatedCoeffVector F n (hayesChainJet v) = Fin.cons (α := fun _ => F) 1 v :=
    (truncateCoeffsEquiv F n).symm_apply_apply _
  have hu : U.val = hayesChainJet u := (truncatedCoeffVector F n).injective (hU.trans (hvec u).symm)
  change truncatedCoeffVector F n (hayesChainJetMap (algebraMap k F) n D.val.val * U.val) = _
  rw [hu, ← hayesChainJet_deckTransform, hvec]

end HereditaryAtomicity.PrimeCounterexample
