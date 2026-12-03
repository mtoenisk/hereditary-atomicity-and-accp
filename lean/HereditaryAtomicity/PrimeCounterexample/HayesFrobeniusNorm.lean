import HereditaryAtomicity.PrimeCounterexample.HsuPrimePowers
import HereditaryAtomicity.PrimeCounterexample.FrobeniusRootOrbits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Frobenius factorization of extension-point polynomials -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial Finset IntermediateField
open scoped Classical

/-- The extension-point polynomial includes all `N` relative Frobenius
conjugates of `t`, repeated when `t` is defined over a proper subfield. -/
theorem extensionPointPolynomial_map_eq_prod_frobenius {k F : Type*}
    [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F] {N : ℕ}
    (hcard : Fintype.card F = Fintype.card k ^ N) (t : F) :
    (extensionPointPolynomial k N t).map (algebraMap k F) =
      ∏ j : Fin N, (X - C (t ^ (Fintype.card k ^ j.val))) := by
  classical
  let K := k⟮t⟯
  let _ : Fintype K := Fintype.ofFinite _
  let u : K := AdjoinSimple.gen k t
  let d := Module.finrank k K
  let q := Fintype.card k
  let factor (j : ℕ) : F[X] := X - C (t ^ (q ^ j))
  have ht : IsIntegral k t := Algebra.IsIntegral.isIntegral t
  have hd : (minpoly k t).natDegree = d := (adjoin.finrank ht).symm
  have hdN : d ∣ N := by
    rw [← hd]
    exact (minpoly.irreducible ht).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
      (minpoly.dvd k t (by simp [Nat.card_eq_fintype_card, ← hcard, FiniteField.pow_card]))
  let rs := (minpoly k t).aroots F
  let rootsEquiv : (K →ₐ[k] F) ≃ {v // v ∈ rs} := algHomAdjoinIntegralEquiv k ht
  have rootsEquiv_val (σ : K →ₐ[k] F) : (rootsEquiv σ).val = σ u := by
    have he := algHomAdjoinIntegralEquiv_symm_apply_gen k ht (rootsEquiv σ)
    change rootsEquiv.symm (rootsEquiv σ) u = (rootsEquiv σ).val at he
    simpa only [Equiv.symm_apply_apply] using he.symm
  let frob : Fin d ≃ (K ≃ₐ[k] K) :=
    Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k K)
  let res : (K →ₐ[k] F) ≃ (K ≃ₐ[k] K) := Normal.algHomEquivAut k F K
  let e : Fin d ≃ {v // v ∈ rs} := frob.trans (res.symm.trans rootsEquiv)
  have heval (j : Fin d) : (e j).val = t ^ (q ^ j.val) := by
    change (rootsEquiv (res.symm (frob j))).val = _
    rw [rootsEquiv_val]
    change algebraMap K F ((FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ j.val) u) = _
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow]
    rfl
  have hsplit : ((minpoly k t).map (algebraMap k F)).Splits :=
    irreducible_splits_of_card_pow (minpoly.irreducible ht) (by rwa [hd]) hcard
  have hnd : rs.Nodup := nodup_roots (.map (Algebra.IsSeparable.isSeparable k t))
  have horbit : (minpoly k t).map (algebraMap k F) = ∏ i ∈ range d, factor i := by
    calc
      _ = (rs.map (fun y => X - C y)).prod := hsplit.eq_prod_roots_of_monic ((minpoly.monic ht).map _)
      _ = ∏ v : {v // v ∈ rs}, (X - C v.val) := by
        rw [Finset.prod_mem_multiset rs _ (fun y => X - C y) (fun _ => rfl),
          Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
      _ = ∏ j : Fin d, factor j.val := by
        symm
        apply Fintype.prod_equiv e
        intro j
        rw [heval]
      _ = _ := Fin.prod_univ_eq_prod_range factor d
  have hfixedK : u ^ (q ^ d) = u := by
    have hq : Fintype.card K = q ^ d := Module.card_eq_pow_finrank
    rw [← hq]
    exact FiniteField.pow_card _
  have hfixed : t ^ (q ^ d) = t := by
    change (algebraMap K F u) ^ (q ^ d) = algebraMap K F u
    rw [← map_pow, hfixedK]
  have hperiod (j : ℕ) : factor (d+j) = factor j := by
    dsimp only [factor]
    rw [pow_add, pow_mul, hfixed]
  have hblocks (m : ℕ) : (∏ j ∈ range (d*m), factor j) = (∏ j ∈ range d, factor j) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Nat.add_comm (d*m) d, Finset.prod_range_add, pow_succ', ← ih]
      simp only [hperiod]
  rw [extensionPointPolynomial, Polynomial.map_pow, hd, horbit]
  calc
    _ = ∏ j ∈ range (d * (N / d)), factor j := (hblocks (N / d)).symm
    _ = ∏ j : Fin N, factor j.val := by rw [Nat.mul_div_cancel' hdN, Fin.prod_univ_eq_prod_range]

end HereditaryAtomicity.PrimeCounterexample
