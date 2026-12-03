import HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic

/-!
# Signed ideal powers in the global ordinary algebra

The positive slots have unrestricted old coefficients. In the slot y⁻ʲ
the coefficient ranges over Jʲ. The relation reduces both extreme slots
inside this same module without choosing an ideal generator.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open Polynomial

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]

def signedTerms (J : Ideal A) (y : E) (m n : ℕ) : Set E :=
  {z | (∃ i ≤ n, y^i = z) ∨
    ∃ j < m, ∃ a ∈ J^j, algebraMap A E a / y^j = z}

private theorem divided_power_mem (J : Ideal A) (y : E) (j : ℕ) :
    ∀ a ∈ J^j, algebraMap A E a / y^j ∈ extension J y := by
  induction j with
  | zero => intro a _; simp
  | succ j ih =>
    let U := extension J y
    let I : Ideal A :=
      { carrier := {a : A | algebraMap A E a / y^(j+1) ∈ U}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change algebraMap A E (a+b) / y^(j+1) ∈ U
          rw [map_add, add_div]; exact U.add_mem ha hb
        smul_mem' := fun r a ha => by
          change algebraMap A E (r*a) / y^(j+1) ∈ U
          rw [map_mul, mul_div_assoc]; exact U.mul_mem (U.algebraMap_mem _) ha }
    change J^(j+1) ≤ I
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    change algebraMap A E (a*b) / y^(j+1) ∈ U
    rw [map_mul, pow_succ, ← div_mul_div_comm]
    exact U.mul_mem (ih _ ha) (dividedGenerator J y ⟨b,hb⟩).property

theorem span_signedTerms (J : Ideal A) (y : E) {H W : A} {Q : A[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (hmeq : m=ℓ*q) (hQ : Q.natDegree < n) (hy : y ≠ 0)
    (hH : J^ℓ = Ideal.span {H}) (hgen : (eliminant H W Q m n q).aeval y = 0) :
    Submodule.span A (signedTerms J y m n) = (extension J y).toSubmodule := by
  let N := Submodule.span A (signedTerms J y m n)
  let f := algebraMap A E
  have pos (i : ℕ) (hi : i ≤ n) : y^i ∈ N := Submodule.subset_span (Or.inl ⟨i,hi,rfl⟩)
  have neg (j : ℕ) (hj : j < m) (a : A) (ha : a ∈ J^j) : f a / y^j ∈ N :=
    Submodule.subset_span (Or.inr ⟨j,hj,a,ha,rfl⟩)
  have hold (a : A) : f a ∈ N := by simpa using neg 0 hm a (by simp)
  have hpoly : Q.aeval y ∈ N := by
    rw [aeval_eq_sum_range' hQ]
    exact N.sum_mem fun i hi => N.smul_mem _ (pos _ (Finset.mem_range.mp hi).le)
  have hypoly : y * Q.aeval y ∈ N := by
    rw [aeval_eq_sum_range' hQ, Finset.mul_sum]
    apply N.sum_mem
    intro i hi
    rw [mul_smul_comm, ← pow_succ']
    exact N.smul_mem _ (pos _ (Finset.mem_range.mp hi))
  have hJM : J^m = Ideal.span {H^q} := by rw [hmeq, pow_mul, hH, Ideal.span_singleton_pow]
  have hrel : y^m * (y^n+Q.aeval y-f W) + f H^q = 0 := by
    have h := hgen
    simp only [eliminant, map_add, map_mul, map_pow, aeval_X, map_sub, aeval_C, pow_add] at h
    change y^m * (y^n+Q.aeval y-algebraMap A E W) + algebraMap A E H ^ q = 0
    linear_combination h
  have negTop (a : A) (ha : a ∈ J^m) : f a / y^m ∈ N := by
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (hJM ▸ ha)
    have he : f a / y^m = (-c) • (y^n+Q.aeval y-f W) := by
      apply (div_eq_iff (pow_ne_zero _ hy)).mpr
      rw [hc, map_mul, map_pow, Algebra.smul_def, map_neg]
      linear_combination f c * hrel
    rw [he]
    exact N.smul_mem _ (N.sub_mem (N.add_mem (pos _ le_rfl) hpoly) (hold _))
  have posTop : y^(n+1) ∈ N := by
    have hHmem : H^q ∈ J^(m-1) :=
      Ideal.pow_le_pow_right (Nat.sub_le ..) (hJM ▸ Ideal.mem_span_singleton_self _)
    have he : y^(n+1) = W • y - y * Q.aeval y - f (H^q) / y^(m-1) := by
      apply mul_right_cancel₀ (pow_ne_zero (m-1) hy)
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hy), Algebra.smul_def, map_pow]
      rw [show m = (m-1)+1 by omega, pow_succ] at hrel
      rw [pow_succ]
      change _ = (f W * y * y^(m-1) - _ ) - _
      linear_combination hrel
    rw [he]
    exact N.sub_mem (N.sub_mem (N.smul_mem W (by simpa using pos 1 (by omega))) hypoly)
      (neg _ (by omega) _ hHmem)
  have stable (z : E) (h : ∀ a ∈ signedTerms J y m n, z*a ∈ N) : ∀ a ∈ N, z*a ∈ N := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha => exact h a ha
    | zero => simp
    | add a b _ _ ha hb => simpa only [mul_add] using N.add_mem ha hb
    | smul r a _ ha => simpa only [mul_smul_comm] using N.smul_mem r ha
  have mulY : ∀ a ∈ N, y*a ∈ N := by
    apply stable
    rintro _ (⟨i,hi,rfl⟩ | ⟨j,hj,a,ha,rfl⟩)
    · rw [← pow_succ']
      rcases hi.eq_or_lt with rfl | hi
      · exact posTop
      · exact pos _ hi
    · cases j with
      | zero => simpa [mul_comm, Algebra.smul_def] using N.smul_mem a (by simpa using pos 1 (by omega))
      | succ j =>
        have he : y * (f a / y^(j+1)) = f a / y^j := by rw [pow_succ]; field_simp
        rw [he]
        exact neg j (by omega) a (Ideal.pow_le_pow_right (Nat.le_succ j) ha)
  have mulDiv (a : A) (ha : a ∈ J) : ∀ z ∈ N, (f a / y)*z ∈ N := by
    apply stable
    rintro _ (⟨i,hi,rfl⟩ | ⟨j,hj,c,hc,rfl⟩)
    · cases i with
      | zero =>
        rw [pow_zero,mul_one]
        by_cases hm1 : m=1
        · simpa [hm1] using negTop a (by simpa [hm1] using ha)
        · simpa using neg 1 (by omega) a (by simpa using ha)
      | succ i =>
        rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hy, ← Algebra.smul_def]
        exact N.smul_mem a (pos i (by omega))
    · have he : (f a / y) * (f c / y^j) = f (a*c) / y^(j+1) := by
        rw [div_mul_div_comm, map_mul, pow_succ']
      rw [he]
      have hac : a*c ∈ J^(j+1) := by rw [pow_succ']; exact Ideal.mul_mem_mul ha hc
      rcases (Nat.succ_le_iff.mpr hj).eq_or_lt with hj' | hj'
      · change j+1=m at hj'
        rw [hj'] at hac ⊢
        exact negTop _ hac
      · exact neg _ hj' _ hac
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (⟨i,_,rfl⟩ | ⟨j,_,a,ha,rfl⟩)
    · exact (extension J y).pow_mem (ratio J y).property i
    · exact divided_power_mem J y j a ha
  · intro z hz
    have hz' : ∀ a ∈ N, z*a ∈ N := by
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        rcases Set.mem_insert_iff.mp hz with rfl | ⟨c,hc,rfl⟩
        · exact mulY
        · exact mulDiv c hc
      | algebraMap c => exact fun z hz => by simpa [Algebra.smul_def] using N.smul_mem c hz
      | add _ _ _ _ ha hb => exact fun z hz => by simpa [add_mul] using N.add_mem (ha z hz) (hb z hz)
      | mul _ _ _ _ ha hb => exact fun z hz => by simpa [mul_assoc] using ha _ (hb z hz)
    simpa using hz' 1 (by simpa using pos 0 (Nat.zero_le n))

/-- Number the consecutive signed exponents after shifting them up by m−1.
The old ideal power in slot i is J^(m−1−i), which is the whole ring
on the nonnegative side. -/
abbrev Coefficients (J : Ideal A) (m n : ℕ) :=
  (i : Fin (m+n)) → ↥(J^(m-1-i.val))

def expansion (J : Ideal A) (y : E) (m n : ℕ) : Coefficients J m n →ₗ[A] E where
  toFun c := (∑ i, (c i : A) • y^i.val) / y^(m-1)
  map_add' c d := by
    simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib, add_div]
  map_smul' a c := by
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul, RingHom.id_apply,
      ← smul_smul, ← Finset.smul_sum, smul_div_assoc]

theorem expansion_injective (J : Ideal A) {y : E} {m n : ℕ} (hy : y ≠ 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) :
    Function.Injective (expansion J y m n) := by
  intro c d h
  have he := (div_left_inj' (pow_ne_zero (m-1) hy)).mp h
  have hcd := (linearIndependent_iff_injective_fintypeLinearCombination.mp hli)
    (show Fintype.linearCombination A (fun i : Fin (m+n) => y^i.val) (fun i => (c i : A)) =
      Fintype.linearCombination A (fun i : Fin (m+n) => y^i.val) (fun i => (d i : A)) from he)
  exact funext fun i => Subtype.ext (congrFun hcd i)

theorem expansion_range (J : Ideal A) {y : E} {m n : ℕ} (hm : 0 < m) (hy : y ≠ 0) :
    LinearMap.range (expansion J y m n) = Submodule.span A (signedTerms J y m n) := by
  classical
  let N := Submodule.span A (signedTerms J y m n)
  let f := algebraMap A E
  have slot (i : Fin (m+n)) (a : ↥(J^(m-1-i.val))) :
      f a.val * y^i.val / y^(m-1) ∈ LinearMap.range (expansion J y m n) := by
    refine ⟨Pi.single i a, ?_⟩
    change (∑ j, ((Pi.single i a : Coefficients J m n) j : A) • y^j.val) / y^(m-1) = _
    rw [Finset.sum_eq_single i]
    · simp [Algebra.smul_def, f]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    change (∑ i, (c i : A) • y^i.val) / y^(m-1) ∈ N
    rw [Finset.sum_div]
    apply N.sum_mem
    intro i _
    rw [Algebra.smul_def]
    by_cases hi : m-1 ≤ i.val
    · let j := i.val-(m-1)
      have hej : i.val = j+(m-1) := by dsimp [j]; omega
      have hp : y^j ∈ N := Submodule.subset_span (Or.inl ⟨j,by dsimp [j]; omega,rfl⟩)
      have hey : y^i.val = y^j * y^(m-1) := by rw [← pow_add, ← hej]
      rw [hey, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]
      simpa only [Algebra.smul_def] using N.smul_mem (c i : A) hp
    · let j := m-1-i.val
      have hej : m-1 = j+i.val := by dsimp [j]; omega
      have he : f (c i : A) * y^i.val / y^(m-1) = f (c i : A) / y^j := by
        have hey : y^(m-1) = y^j * y^i.val := by rw [← pow_add, ← hej]
        rw [hey, mul_div_mul_right _ _ (pow_ne_zero _ hy)]
      rw [show algebraMap A E = f from rfl, he]
      exact Submodule.subset_span (Or.inr ⟨j,by dsimp [j]; omega,c i,(c i).property,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ (⟨j,hj,rfl⟩ | ⟨j,hj,a,ha,rfl⟩)
    · let i : Fin (m+n) := ⟨j+(m-1), by omega⟩
      have hi : m-1-i.val = 0 := by dsimp [i]; omega
      have hs := slot i (⟨1, by simp [hi]⟩ : ↥(J^(m-1-i.val)))
      simpa [i,f,pow_add, pow_ne_zero _ hy] using hs
    · let i : Fin (m+n) := ⟨m-1-j, by omega⟩
      have hi : m-1-i.val = j := by dsimp [i]; omega
      have hs := slot i (⟨a, hi ▸ ha⟩ : ↥(J^(m-1-i.val)))
      have hej : y^(m-1) = y^j * y^i.val := by rw [← pow_add]; congr 1; dsimp [i]; omega
      have hs' : f a * y^i.val / y^(m-1) ∈ (expansion J y m n).range := hs
      rw [hej, mul_div_mul_right _ _ (pow_ne_zero _ hy)] at hs'
      exact hs'

/-- The global signed ideal-power direct sum for the marked ideal. -/
def coefficientEquiv (J : Ideal A) {y : E} {H W : A} {Q : A[X]} {m n q ℓ : ℕ}
    (hm : 0 < m) (hmeq : m=ℓ*q) (hQ : Q.natDegree < n) (hy : y ≠ 0)
    (hH : J^ℓ = Ideal.span {H}) (hgen : (eliminant H W Q m n q).aeval y = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) :
    Coefficients J m n ≃ₗ[A] extension J y :=
  (LinearEquiv.ofInjective _ (expansion_injective J hy hli)).trans <|
    LinearEquiv.ofEq _ _ ((expansion_range J hm hy).trans (span_signedTerms J y hm hmeq hQ hy hH hgen))

open scoped nonZeroDivisors in
private theorem projective_ideal_power [IsDomain A] (J : Ideal A)
    (hJ : IsUnit (J : FractionalIdeal A⁰ (FractionRing A))) (i : ℕ) :
    Module.Projective A ↥(J^i) := by
  let K := FractionRing A
  have hpow : IsUnit ((J^i : Ideal A) : FractionalIdeal A⁰ K) :=
    by rw [FractionalIdeal.coeIdeal_pow]; exact hJ.pow i
  have hsub := hpow.map (FractionalIdeal.coeSubmoduleHom A⁰ K)
  let : Module.Projective A (Submodule.map (Algebra.linearMap A K) (J^i : Ideal A)) :=
    Submodule.projective_of_isUnit hsub
  exact Module.Projective.of_equiv'
    (Submodule.equivMapOfInjective (Algebra.linearMap A K) (IsFractionRing.injective A K) (J^i)).symm

open scoped nonZeroDivisors in
theorem projective_extension [IsDomain A] (J : Ideal A)
    (hI : IsUnit (J : FractionalIdeal A⁰ (FractionRing A))) {y : E} {H W : A} {Q : A[X]}
    {m n q ℓ : ℕ} (hm : 0 < m) (hmeq : m=ℓ*q) (hQ : Q.natDegree < n) (hy : y ≠ 0)
    (hH : J^ℓ = Ideal.span {H}) (hgen : (eliminant H W Q m n q).aeval y = 0)
    (hli : LinearIndependent A (fun i : Fin (m+n) => y^i.val)) :
    Module.Projective A (extension J y) := by
  classical
  let : ∀ i : Fin (m+n), Module.Projective A ↥(J^(m-1-i.val)) :=
    fun i => projective_ideal_power J hI _
  let : Module.Projective A (Coefficients J m n) :=
    Module.Projective.of_equiv' DFinsupp.linearEquivFunOnFintype
  exact Module.Projective.of_equiv' (coefficientEquiv J hm hmeq hQ hy hH hgen hli)

/-- A degree-(m+n) generic ratio has the required independent powers over
the old affine coefficient ring. -/
theorem independent_powers_of_degree {K : Type*} [Field K] [Algebra A K] [FaithfulSMul A K]
    [Algebra K E] [IsScalarTower A K E] {y : E} {d : ℕ} (h : d ≤ (minpoly K y).natDegree) :
    LinearIndependent A (fun i : Fin d => y^i.val) :=
  ((linearIndependent_pow (K := K) y).comp (Fin.castLE h) (Fin.castLE_injective _)).restrict_scalars' A

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
