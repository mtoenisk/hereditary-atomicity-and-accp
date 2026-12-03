import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedStage
import HereditaryAtomicity.PrimeCounterexample.CurveFirstStep
import HereditaryAtomicity.PrimeCounterexample.OrdinaryInfinity
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreParameters

/-! # The first mixed ordinary cover over the geometric polynomial seed

The primitive Newton side is checked entirely from polynomial total degrees over the
arithmetic coefficient field. The identical check works over every extension, on either
translated coordinate endpoint. In particular the whole two-equation presentation is a
domain, and it embeds into the chosen common overfield over the specified polynomial stage.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedGeometricSeed

open AffinePerfection Polynomial OrdinaryPresentation
open scoped Polynomial TensorProduct

variable {ι k : Type*} [Field k]

private theorem log_polynomial (f : MvPolynomial ι k) :
    (degreeInfinity ι k (algebraMap _ (FractionRing (MvPolynomial ι k)) f)).log = f.totalDegree := by
  by_cases hf : f = 0
  · simp [hf]
  rw [degreeInfinity, Valuation.extendToLocalization_apply_map_apply,
    polynomialDegreeValuation_apply_of_ne_zero _ _ hf, WithZero.log_exp]

private theorem degree_shift (j : ι) (a : k) :
    (MvPolynomial.X j - MvPolynomial.C a).totalDegree = 1 := by
  rw [sub_eq_add_neg, ← map_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
  · exact MvPolynomial.totalDegree_X _
  · simp

/-- A prime-length ordinary cover of either initial endpoint is a domain under the explicit
coefficient degree inequalities, including the transverse right hand side in degree zero. -/
theorem ordinary_domain (j : ι) (a : k) (w : MvPolynomial ι k) (F : (MvPolynomial ι k)[X])
    {m n : ℕ} (hm : 0 < m) (hF : F.natDegree < n) (hprime : (m+n).Prime)
    (hdeg : ∀ b, ((F - C w).coeff b).totalDegree * (m+n) ≤ (n-b) * m) :
    IsDomain (Ring (MvPolynomial.X j - MvPolynomial.C a) w F m n) := by
  let R := MvPolynomial ι k
  let K := FractionRing R
  let i := algebraMap R K
  let e : R := MvPolynomial.X j - MvPolynomial.C a
  let v := degreeInfinity ι k (K := K)
  have hd : e.totalDegree = 1 := degree_shift j a
  have he : e ≠ 0 := fun h => by simp [h] at hd
  have heK : i e ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr he
  have hv : (v (i e)).log = 1 := by simpa only [hd, Nat.cast_one] using log_polynomial e
  apply CurveFirstStep.isDomain_of_irreducible_generic (K := K) e w F he hm hF
  rw [CurveFirstStep.map_ratioEliminant]
  apply OrdinaryInfinity.irreducible_ratioEliminant v hm (natDegree_map_le.trans_lt hF) heK
  · apply OrdinaryInfinity.coprime_constant_pole_of_prime v hprime hm
    · simp [hv]
    · simp only [hv, Int.natAbs_one, mul_one]
      omega
  · apply OrdinaryInfinity.coefficientSide_of_pole_bounds v (by omega) heK
    intro b _
    have hcoeff : (F.map i - C (i w)).coeff b = i ((F - C w).coeff b) := by
      rw [← Polynomial.map_C, ← Polynomial.map_sub, Polynomial.coeff_map]
    rw [hcoeff, hv]
    change ((degreeInfinity ι k (i ((F - C w).coeff b))).log : ℚ) ≤ _
    rw [log_polynomial]
    have hpos : 0 < (m : ℚ) + n := by positivity
    apply (le_div_iff₀ hpos).mpr
    simpa only [Int.cast_natCast, Int.cast_one, mul_one, Nat.cast_add, Nat.cast_mul] using
      (show ((((F-C w).coeff b).totalDegree * (m+n) : ℕ) : ℚ) ≤ (((n-b)*m : ℕ) : ℚ) by
        exact_mod_cast hdeg b)

/-- The arithmetic coefficient bound proves the full presentation is a domain over *every*
extension of constants, without testing an independent Newton polygon over each extension. -/
theorem ordinary_domain_after_change {l : Type*} [Field l] (c : k →+* l) (j : ι) (a : k)
    (w : MvPolynomial ι k) (F : (MvPolynomial ι k)[X]) {m n : ℕ}
    (hm : 0 < m) (hF : F.natDegree < n) (hprime : (m+n).Prime)
    (hdeg : ∀ b, ((F - C w).coeff b).totalDegree * (m+n) ≤ (n-b) * m) :
    IsDomain (Ring (MvPolynomial.X j - MvPolynomial.C (c a)) (MvPolynomial.map c w)
      (F.map (MvPolynomial.map c)) m n) := by
  apply ordinary_domain j (c a) _ _ hm (natDegree_map_le.trans_lt hF) hprime
  intro b
  rw [← Polynomial.map_C, ← Polynomial.map_sub, Polynomial.coeff_map, totalDegree_change]
  exact hdeg b

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Geometric integrality of the actual scalar tensor product of the two-relation algebra. -/
theorem ordinary_geometricallyIntegral (l : Type*) [Field l] [Algebra k l] (j : ι) (a : k)
    (w : MvPolynomial ι k) (F : (MvPolynomial ι k)[X]) {m n : ℕ}
    (hm : 0 < m) (hF : F.natDegree < n) (hprime : (m+n).Prime)
    (hdeg : ∀ b, ((F - C w).coeff b).totalDegree * (m+n) ≤ (n-b) * m) :
    IsDomain (l ⊗[k] Ring (MvPolynomial.X j - MvPolynomial.C a) w F m n) := by
  let A := MvPolynomial ι k
  let A' := MvPolynomial ι l
  let e : A := MvPolynomial.X j - MvPolynomial.C a
  let B := Ring e w F m n
  let i := algebraMap A A'
  let : IsDomain (Ring (i e) (i w) (F.map i) m n) := by
    have he : i e = MvPolynomial.X j - MvPolynomial.C (algebraMap k l a) := by
      exact (map_sub i (MvPolynomial.X j) (MvPolynomial.C a)).trans
        (congrArg₂ (· - ·) (MvPolynomial.map_X (algebraMap k l) j)
          (MvPolynomial.map_C (algebraMap k l) a))
    rw [he]
    exact ordinary_domain_after_change (algebraMap k l) j a w F hm hF hprime hdeg
  let g := baseChangeEquiv A' e w F m n
  let : IsDomain (A' ⊗[A] B) := g.injective.isDomain _
  exact (Algebra.IsPushout.cancelBaseChangeAlg k l A A' B).symm.injective.isDomain _

/-- For any chosen polynomial tags and transverse right hand side, one can take the two
exponents arbitrarily large with the first prime to the characteristic and their sum prime.
The same exponents serve every change of constants. -/
theorem exists_ordinary_exponents {p : ℕ} (hp : p.Prime) (H : ℕ) (w : MvPolynomial ι k)
    (F : (MvPolynomial ι k)[X]) :
    ∃ m n : ℕ, H < m ∧ H < n ∧ ¬p ∣ m ∧ p ≠ m+n ∧ (m+n).Prime ∧ F.natDegree < n ∧
      ∀ b, ((F-C w).coeff b).totalDegree * (m+n) ≤ (n-b)*m := by
  let G := F-C w
  let D := G.support.sup (fun b => (G.coeff b).totalDegree)
  obtain ⟨m, hm, hpm, -⟩ := exists_pristine_pole_order hp (H + 2*D + 1) 0
  obtain ⟨M, hM, hprime⟩ :=
    Nat.exists_infinite_primes (2*m + 2*G.natDegree + F.natDegree + H + p + 1)
  let n := M-m
  have hsum : m+n=M := by dsimp [n]; omega
  refine ⟨m, n, by omega, by dsimp [n]; omega, hpm, by omega, hsum ▸ hprime,
    by dsimp [n]; omega, ?_⟩
  intro b
  change (G.coeff b).totalDegree * (m+n) ≤ (n-b)*m
  by_cases hb : b ∈ G.support
  · have hd : (G.coeff b).totalDegree ≤ D := Finset.le_sup (f := fun t => (G.coeff t).totalDegree) hb
    have hb' := le_natDegree_of_mem_supp b hb
    calc
      _ ≤ (G.coeff b).totalDegree * (2*(n-b)) := Nat.mul_le_mul_left _ (by omega)
      _ = (n-b)*(2*(G.coeff b).totalDegree) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · simp [notMem_support_iff.mp hb]

/-- The specified arithmetic ordinary ring can be embedded over the literal seed inside its
one common overfield; all later stages may extend this choice. -/
theorem ordinary_embedding {Ω : Type*} [Field Ω] (c : k →+* Ω) (j : ι) (a : k)
    (w : MvPolynomial ι k) (F : (MvPolynomial ι k)[X]) {m n : ℕ}
    (hm : 0 < m) (hF : F.natDegree < n) (hprime : (m+n).Prime)
    (hdeg : ∀ b, ((F - C w).coeff b).totalDegree * (m+n) ≤ (n-b) * m) :
    let R := MvPolynomial ι k
    let B := Ring (MvPolynomial.X j - MvPolynomial.C a) w F m n
    ∃ g : B →+* Ambient ι Ω, Function.Injective g ∧
      g.comp (algebraMap R B) = seedMap ι c ∧ (seedMap ι c).range ≤ g.range := by
  let e : MvPolynomial ι k := MvPolynomial.X j - MvPolynomial.C a
  let B := Ring e w F m n
  have hd := degree_shift j a
  have he : e ≠ 0 := fun h => by change MvPolynomial.X j - MvPolynomial.C a = 0 at h; simp [h] at hd
  let : IsDomain B := ordinary_domain j a w F hm hF hprime hdeg
  let : Module.Free (MvPolynomial ι k) B := Module.Free.of_basis (signedBasis e w F he hm hF)
  let : Module.Finite (MvPolynomial ι k) B := finite e w F hm hF
  exact MixedEmbeddedStage.extend_embedding _ (FaithfulSMul.algebraMap_injective _ _)
    (algebraMap_isIntegral_iff.mpr inferInstance) (seedMap ι c) (seedMap_injective ι c)

end HereditaryAtomicity.PrimeCounterexample.MixedGeometricSeed
