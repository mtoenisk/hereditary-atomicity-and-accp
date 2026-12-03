import HereditaryAtomicity.PrimeCounterexample.OrdinaryInfinity
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # The powered coordinates and signed presentation of a common-divisor cover -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open OrdinaryPresentation Polynomial IntermediateField
open scoped IntermediateField

/-- Taking a fixed Frobenius power of both coordinates preserves their field
inside a separable extension. -/
theorem field_powered_coordinates (K : Type*) [Field K] {E : Type*} [Field E]
    [Algebra K E] [Algebra.IsSeparable K E] (p : ℕ) [ExpChar K p] (d : ℕ) (X Y : E) :
    K⟮X ^ (p ^ d), Y ^ (p ^ d)⟯ = K⟮X, Y⟯ := by
  simpa only [Set.image_insert_eq, Set.image_singleton] using
    (adjoin_eq_adjoin_pow_expChar_pow_of_isSeparable' K E {X, Y} p d).symm

/-- The equations of the powered coordinates, with the eliminant in the form
used by local descent. -/
theorem powered_coordinate_equations {E : Type*} [CommRing E] (p : ℕ) [ExpChar E p]
    (d s m n : ℕ) {a h T g X Y : E} (ha : T ^ (p ^ d) = a) (hh : g ^ (p ^ d) = h)
    (hxy : X * Y = T) (hrel : X ^ m + Y ^ n = 1 + g ^ (p ^ s) - g) :
    let B := X ^ (p ^ d)
    let C := Y ^ (p ^ d)
    B * C = a ∧ B ^ m + C ^ n = 1 + h ^ (p ^ s) - h ∧
      B ^ (m+n) = (1 + h ^ (p ^ s) - h) * B ^ n - a ^ n := by
  dsimp only
  have hbc : X ^ (p ^ d) * Y ^ (p ^ d) = a := by rw [← mul_pow, hxy, ha]
  have hsum := congrArg (iterateFrobenius E p d) hrel
  simp only [map_add, map_sub, map_pow, map_one, iterateFrobenius_def, hh] at hsum
  refine ⟨hbc, hsum, ?_⟩
  rw [← hsum, ← hbc, mul_pow, pow_add]
  ring

/-- The signed presentation of the actual affine order in a field of the
expected degree. In particular the two signed bases agree under specialization. -/
theorem exists_raw_presentation {A K E : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E]
    [Algebra A E] [IsScalarTower A K E] [FiniteDimensional K E]
    (a H : A) (B C : E) {m n : ℕ} (ha : a ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (hbc : B * C = algebraMap A E a) (hs : B ^ m + C ^ n = algebraMap A E H)
    (hgen : K⟮B, C⟯ = ⊤) (hdeg : Module.finrank K E = m + n) :
    ∃ e : Ring a H 0 m n ≃ₐ[A] Algebra.adjoin A ({B,C} : Set E),
      (e (endpoint a H 0 m n) : E) = B ∧ (e (ratio a H 0 m n) : E) = C := by
  let φ := lift a H 0 m n B C hbc (by simpa using hs)
  have hgen' : Algebra.adjoin K ({B,C} : Set E) = ⊤ := by
    rw [← adjoin_toSubalgebra, hgen]
    rfl
  have hlin : LinearIndependent K (signedPowers B C m n) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · apply (span_signedPowers (algebraMap A K a) (algebraMap A K H) 0 B C hm
        (by simpa using hn) _ _ hgen').ge
      · exact hbc.trans (IsScalarTower.algebraMap_apply A K E a)
      · simpa using hs.trans (IsScalarTower.algebraMap_apply A K E H)
    · simp [hdeg]; omega
  let bas := signedBasis a H 0 ha hm (by simpa using hn)
  have hlinA : LinearIndependent A (fun i => φ.toLinearMap (bas i)) := by
    convert hlin.restrict_scalars' A using 1
    funext i
    have hbas : bas i = signedPowers (endpoint a H 0 m n) (ratio a H 0 m n) m n i := by
      simp [bas, signedBasis]
    rw [hbas]
    rcases i with i | j <;> simp [signedPowers, φ]
  have hinj : Function.Injective φ.toLinearMap := by
    simpa only [bas.constr_self] using bas.injective_constr_of_linearIndependent (R₂ := A) hlinA
  have hr : φ.range = Algebra.adjoin A ({B,C} : Set E) := by
    rw [← Algebra.map_top, ← adjoin_coordinates a H 0 m n, AlgHom.map_adjoin]
    simp [φ]
  let e := (AlgEquiv.ofInjective φ hinj).trans (Subalgebra.equivOfEq _ _ hr)
  exact ⟨e, lift_endpoint a H 0 m n B C hbc (by simpa using hs),
    lift_ratio a H 0 m n B C hbc (by simpa using hs)⟩

/-- The embedded raw order contracts to the preceding order in its fraction
field, including when the preceding order is nonnormal. -/
theorem raw_order_contracts {A K E : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E] [Algebra A E]
    [IsScalarTower A K E] {a H : A} {B C : E} {m n : ℕ}
    (ha : a ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (e : Ring a H 0 m n ≃ₐ[A] Algebra.adjoin A ({B,C} : Set E)) (z : K) :
    algebraMap K E z ∈ Algebra.adjoin A ({B,C} : Set E) ↔ z ∈ (algebraMap A K).range := by
  let S := Algebra.adjoin A ({B,C} : Set E)
  let : Module.Free A S :=
    .of_basis ((signedBasis a H 0 ha hm (by simpa using hn)).map e.toLinearEquiv)
  constructor
  · intro hz
    obtain ⟨u, v, hv, huv⟩ := IsFractionRing.div_surjective A z
    have hv' : algebraMap A K v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
    let I : Ideal A := Ideal.span {v}
    have hmem : u ∈ (I.map (algebraMap A S)).comap (algebraMap A S) := by
      change algebraMap A S u ∈ (Ideal.span {v}).map (algebraMap A S)
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
      refine ⟨⟨algebraMap K E z, hz⟩, Subtype.ext ?_⟩
      change algebraMap A E u = algebraMap A E v * algebraMap K E z
      rw [IsScalarTower.algebraMap_apply A K E u, IsScalarTower.algebraMap_apply A K E v,
        (div_eq_iff hv').mp huv, map_mul, mul_comm]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (show u ∈ I from (I.comap_map_eq_self_of_faithfullyFlat (B := S)) ▸ hmem)
    exact ⟨c, by rw [← huv, hc, map_mul, mul_div_cancel_left₀ _ hv']⟩
  · rintro ⟨u, rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact S.algebraMap_mem u

/-- Above a base point with `a = 0` and `H = 1`, the raw order has both
coordinate sheets over the given residue field. -/
theorem raw_zero_fibre_sheets {A E k : Type*} [CommRing A] [CommRing E] [Algebra A E]
    [CommRing k] (σ : A →+* k) (a H : A) (B C : E) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : σ a = 0) (hH : σ H = 1) (e : Ring a H 0 m n ≃ₐ[A] Algebra.adjoin A ({B,C} : Set E))
    (hB : (e (endpoint a H 0 m n) : E) = B) (hC : (e (ratio a H 0 m n) : E) = C) :
    let S := Algebra.adjoin A ({B,C} : Set E)
    let b : S := ⟨B, Algebra.subset_adjoin (Set.mem_insert ..)⟩
    let c : S := ⟨C, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
    ∃ left right : S →+* k, left.comp (algebraMap A S) = σ ∧ right.comp (algebraMap A S) = σ ∧
      left b = 1 ∧ left c = 0 ∧ right b = 0 ∧ right c = 1 := by
  let := σ.toAlgebra
  have ha' : algebraMap A k a = 0 := ha
  have hH' : algebraMap A k H = 1 := hH
  let left := (lift a H 0 m n (1 : k) 0 (by simp [ha']) (by simp [hH', hn.ne'])).comp
    e.symm.toAlgHom
  let right := (lift a H 0 m n (0 : k) 1 (by simp [ha']) (by simp [hH', hm.ne'])).comp
    e.symm.toAlgHom
  have h₁ : (⟨B, Algebra.subset_adjoin (Set.mem_insert ..)⟩ : Algebra.adjoin A ({B,C} : Set E)) =
      e (endpoint a H 0 m n) := Subtype.ext hB.symm
  have h₂ : (⟨C, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩ :
      Algebra.adjoin A ({B,C} : Set E)) = e (ratio a H 0 m n) := Subtype.ext hC.symm
  exact ⟨left, right, RingHom.ext left.commutes, RingHom.ext right.commutes,
    by simp [left, h₁], by simp [left, h₂], by simp [right, h₁], by simp [right, h₂]⟩

/-- Balanced exponents exist beyond any cutoff. Taking the cofactor congruent
to one modulo `p` keeps the multiplicities on the exceptional fibre prescribed. -/
theorem exists_cover_exponents {p Q : ℕ} (hp : p.Prime) (hQ : 0 < Q) (cutoff : ℕ) :
    ∃ L m n N : ℕ, L.Prime ∧ cutoff < L ∧ p < L ∧ cutoff < N ∧
      L = m+n ∧ n = Q*N ∧ ¬ p ∣ N ∧
      2*L < 5*m ∧ 5*m < 3*L ∧ 2*L < 5*n ∧ 5*n < 3*L := by
  let S := Q*p
  have hS : 0 < S := Nat.mul_pos hQ hp.pos
  have hQS : Q ≤ S := Nat.le_mul_of_pos_right Q hp.pos
  obtain ⟨L, hL, hprime⟩ := Nat.exists_infinite_primes
    (cutoff + p + 12*S + (cutoff+1)*(2*S) + 1)
  let t := L / (2*S)
  have hlow : 2 * (S*t) ≤ L := by simpa [t, Nat.mul_assoc] using Nat.mul_div_le L (2*S)
  have hhigh : L < 2 * (S*t) + 2*S := by
    simpa [t, Nat.mul_add, Nat.mul_assoc] using Nat.lt_mul_div_succ L (show 0 < 2*S by omega)
  have hc : cutoff+1 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < 2*S)).mpr (by omega)
  let N := p*t + 1
  let n := Q*N
  have hn : n = S*t+Q := by dsimp [n, N, S]; ring
  let m := L-n
  have ht : t ≤ p*t := Nat.le_mul_of_pos_left t hp.pos
  have hnp : ¬ p ∣ N := fun h => hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_mul_right p t)).mp h)
  refine ⟨L, m, n, N, hprime, by omega, by omega, by dsimp [N]; omega, ?_, rfl, hnp, ?_⟩
  · dsimp [m]; omega
  · dsimp [m]; omega

open OrdinaryInfinity CharTwoCounterexample.OrdinaryCover IsDedekindDomain
open scoped WithZero

/-- For the trinomial only the coefficient of the interior monomial needs a
Newton bound. Both exponents can grow proportionally to the prime degree. -/
private theorem constant_side {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {T H : K}
    {m n : ℕ} (hn : 0 < n) (he : T ≠ 0) (hT : 0 < (v T).log)
    (hL : n+m ≤ 3*n) (hH : 3*(v H).log.natAbs ≤ m) :
    CoefficientSide v T H 0 n m := by
  apply coefficientSide_of_pole_bounds v (by omega) he
  intro b hb
  have hb0 : b = 0 := by
    by_contra h
    exact (mem_support_iff.mp hb) (by simp [coeff_C, h])
  subst b
  simp only [zero_sub, coeff_neg, coeff_C_zero, v.map_neg, Nat.sub_zero]
  have hden : (0 : ℚ) < n+m := by positivity
  apply (le_div_iff₀ hden).mpr
  have h1 : (v H).log ≤ ((v H).log.natAbs : ℤ) := by omega
  have h2 : 1 ≤ (v T).log := by omega
  have hab : (v H).log.natAbs * (n+m) ≤ m*n := calc
    _ ≤ (v H).log.natAbs * (3*n) := Nat.mul_le_mul_left _ hL
    _ = (3*(v H).log.natAbs)*n := by ring
    _ ≤ m*n := Nat.mul_le_mul_right _ hH
  have hbound : (v H).log * (↑(n+m) : ℤ) ≤ (m : ℤ)*n :=
    (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by exact_mod_cast hab)
  have hmul : (m : ℤ)*n ≤ m*(n*(v T).log) := by
    calc
      _ = ((m : ℤ)*n)*1 := (mul_one _).symm
      _ ≤ ((m : ℤ)*n)*(v T).log := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  exact_mod_cast hbound.trans hmul

/-- The trinomial defines separable prime-degree root fields for arbitrarily
large scheduled exponents. The unique place above the chosen pole has ramification
index the full degree and residue degree one. -/
theorem exists_prime_root_field {V K : Type*} [CommRing V] [IsDedekindDomain V]
    [Field K] [Algebra V K] [IsFractionRing V K] (p : ℕ) [CharP K p] (hp : p.Prime)
    (v : HeightOneSpectrum V) (T H : K) (hT : 0 < ((v.valuation K) T).log)
    (Q : ℕ) (hQ : 0 < Q) (cutoff : ℕ) :
    ∃ m n N : ℕ, (m+n).Prime ∧ cutoff < m+n ∧ p < m+n ∧ cutoff < N ∧
      n = Q*N ∧ ¬ p ∣ N ∧ 2*(m+n) < 5*m ∧ 5*m < 3*(m+n) ∧
      2*(m+n) < 5*n ∧ 5*n < 3*(m+n) ∧
      let P := ratioEliminant T H 0 n m
      let E := AdjoinRoot P
      Irreducible P ∧ Algebra.IsSeparable K E ∧ Module.finrank K E = m+n ∧
        (∃ Y : E, AdjoinRoot.root P * Y = algebraMap K E T ∧
          AdjoinRoot.root P ^ m + Y ^ n = algebraMap K E H ∧
          Algebra.adjoin K ({AdjoinRoot.root P, Y} : Set E) = ⊤) ∧
        ∃ q : v.asIdeal.primesOver (integralClosure V E),
          q.1.ramificationIdx V = m+n ∧ q.1.inertiaDeg V = 1 ∧
            ∀ q' : v.asIdeal.primesOver (integralClosure V E), q' = q := by
  let P₀ := ((v.valuation K) T).log.natAbs
  let H₀ := ((v.valuation K) H).log.natAbs
  obtain ⟨L, m, n, N, hL, hcut, hpL, hN, heq, hnN, haN, hm₁, hm₂, hn₁, hn₂⟩ :=
    exists_cover_exponents hp hQ (cutoff+P₀+20*(H₀+1))
  have hmn : n+m = L := by omega
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hF : (0 : K[X]).natDegree < m := by simpa using hm
  have he : T ≠ 0 := by rintro rfl; simp at hT
  have hc : (n+m).Coprime ((v.valuation K) (T ^ n)).log.natAbs := by
    rw [map_pow, WithZero.log_pow, Int.nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
      hmn, Nat.coprime_mul_iff_right]
    exact ⟨hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn (by omega)),
      hL.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hT.ne') (show P₀ < L by omega))⟩
  have side := constant_side (v.valuation K) hn he hT
    (show n+m ≤ 3*n by omega) (show 3*H₀ ≤ m by omega)
  let P := ratioEliminant T H 0 n m
  let E := AdjoinRoot P
  have hirr : Irreducible P := irreducible_ratioEliminant (v.valuation K) hn hF he hc side
  let : Fact (Irreducible P) := ⟨hirr⟩
  have hdeg := isMonicOfDegree_ratioEliminant T H 0 (m := n) hF
  have hsep : P.Separable := by
    apply separable_of_not_dvd_natDegree (p := p) hirr
    rw [show P.natDegree = n+m from hdeg.natDegree_eq, hmn, Nat.dvd_prime hL]
    exact fun h => h.elim hp.ne_one hpL.ne
  obtain ⟨hse, hdim⟩ := adjoinRoot_separable_and_finrank P hdeg.monic hsep
  have hdim' : Module.finrank K E = n+m := hdim.trans hdeg.natDegree_eq
  let : Algebra.IsSeparable K E := hse
  let : FiniteDimensional K E := hdeg.monic.finite_adjoinRoot
  refine ⟨m, n, N, heq ▸ hL, by omega, by omega, by omega, hnN, haN, by omega, by omega,
    by omega, by omega, hirr, hse, hdim'.trans (Nat.add_comm ..), ?_, ?_⟩
  · obtain ⟨Y, hY, hs, hgen, _⟩ := exists_comparison_endpoint T H 0 n m he hn hF
    exact ⟨Y, (mul_comm ..).trans hY, by simpa only [map_zero, add_zero, add_comm] using hs,
      by rw [Set.pair_comm]; exact hgen⟩
  let x : E := AdjoinRoot.root P
  have hx : aeval x P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hc' : (n+m).Coprime ((v.valuation K) (-(T^n))).log.natAbs := by simpa using hc
  have hz : 0 < (v.valuation K) (-(T ^ n)) := pos_iff_ne_zero.mpr (by simp [he])
  have hdeg' : ((0 : K[X]) - Polynomial.C H).natDegree < m := by
    simpa only [natDegree_sub_C] using hF
  rw [Nat.add_comm m n]
  apply (normalization_place_of_single_side v (0-Polynomial.C H).support
    (0-Polynomial.C H).coeff (fun b => n+b) hz hc'
    (fun b hb => Nat.add_lt_add_left ((le_natDegree_of_mem_supp b hb).trans_lt hdeg') n)
    ?_ (root_equation hx)).2 hdim'.le
  intro b hb
  have hb' := (le_natDegree_of_mem_supp b hb).trans_lt hdeg'
  rw [(v.valuation K).map_neg]
  apply strict_interior_of_primitive_side (by omega) (by omega) hc
  simpa only [show n+m-(n+b) = m-b by omega] using side b hb

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
