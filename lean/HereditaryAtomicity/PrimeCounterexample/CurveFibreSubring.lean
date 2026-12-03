import HereditaryAtomicity.PrimeCounterexample.CurveFirstStep
import HereditaryAtomicity.CharTwoCounterexample.EndpointFibres
import HereditaryAtomicity.SparseProductCut
import HereditaryAtomicity.HereditaryTransfer
import Mathlib.Algebra.CharP.Reduced

/-!
# The subring of functions constant on the first endpoint fibre

On the first ordinary curve, a root of the irreducible endpoint polynomial
of degree greater than one gives a geometric point where the ratio lies
outside the prime field. This persists under integral inclusions. Elementwise
Frobenius return then forces hereditary ACCP for the subring of functions
congruent to a prime-field constant modulo the endpoint.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CurveFibreSubring

open Polynomial OrdinaryPresentation
open scoped Polynomial

noncomputable section

variable {D : Type*} [CommRing D] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) D]

/-- The manuscript's subring of functions congruent to a constant modulo the endpoint. -/
def constantOnFibre (x : D) : Subring D :=
  subringPlusIdeal (algebraMap (ZMod p) D).range (Ideal.span {x})

/-- At a geometric point of the endpoint, a ratio of residue degree greater
than one has no Frobenius power in the constant-on-fibre subring. -/
theorem ratio_pow_not_mem {Ω : Type*} [Field Ω] [Algebra (ZMod p) Ω] [CharP Ω p]
    (φ : D →+* Ω) {x y : D} (hx : φ x = 0)
    {g : (ZMod p)[X]} (hg : Irreducible g) (hd : 1 < g.natDegree)
    (hy : aeval (φ y) g = 0) (n : ℕ) : y ^ p ^ n ∉ constantOnFibre p x := by
  rintro ⟨_, ⟨a, rfl⟩, v, hv, he⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hpow := congrArg φ he
  rw [map_pow, map_add, map_mul, hx, zero_mul, add_zero] at hpow
  have hc : φ (algebraMap (ZMod p) D a) = algebraMap (ZMod p) Ω a :=
    DFunLike.congr_fun (Subsingleton.elim (φ.comp (algebraMap (ZMod p) D))
      (algebraMap (ZMod p) Ω)) a
  have hv : φ y = algebraMap (ZMod p) Ω a := by
    apply iterateFrobenius_inj Ω p n
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow (algebraMap (ZMod p) Ω), ZMod.pow_card_pow]
    exact hpow.trans hc
  rw [hv, aeval_algebraMap_apply_eq_algebraMap_eval] at hy
  exact hg.not_isRoot_of_natDegree_ne_one hd.ne' <|
    (map_eq_zero_iff _ (algebraMap (ZMod p) Ω).injective).mp hy

omit [Fact p.Prime] [Algebra (ZMod p) D] in
/-- A subring omitting every Frobenius power of one element has hereditary
ACCP whenever every non-ACCP subring of the ambient domain has return. -/
theorem hereditarilyACCP_of_missing_powers [IsDomain D] (S : Subring D) {y : D}
    (hmiss : ∀ n : ℕ, y ^ p ^ n ∉ S)
    (hreturn : ∀ T : Subring D, ¬ WfDvdMonoid T → ∀ z : D, ∃ n : ℕ, z ^ p ^ n ∈ T) :
    Factorization.IsHereditarilyACCP S := by
  intro T
  apply (Factorization.subring_map_wfDvdMonoid_iff T S.subtype Subtype.val_injective).mp
  by_contra h
  obtain ⟨n, b, _, he⟩ := hreturn (T.map S.subtype) h y
  exact hmiss n (he ▸ b.property)

/-- The ordinary presentation has an actual geometric point at the new
endpoint where its ratio is a root of the specialized endpoint polynomial. -/
theorem exists_endpoint_point (w : (ZMod p)[X]) (F : ((ZMod p)[X])[X]) {m n : ℕ}
    (hm : 0 < m) (g : (ZMod p)[X])
    (hspec : (X ^ n + F - C w).map (evalRingHom 0) = g) (hg : Irreducible g) :
    ∃ φ : Ring (X : (ZMod p)[X]) w F m n →+* AlgebraicClosure (ZMod p),
      φ (endpoint X w F m n) = 0 ∧ aeval (φ (ratio X w F m n)) g = 0 := by
  let Ω := AlgebraicClosure (ZMod p)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_aeval_eq_zero Ω g (degree_pos_of_irreducible hg).ne'
  let ε : (ZMod p)[X] →+* Ω := (algebraMap (ZMod p) Ω).comp (evalRingHom 0)
  let : Algebra (ZMod p)[X] Ω := ε.toAlgebra
  have hxy : 0 * t = algebraMap (ZMod p)[X] Ω X := by
    change 0 * t = algebraMap (ZMod p) Ω (X.eval 0)
    simp
  have hrel : 0 ^ m + t ^ n + F.aeval t = algebraMap (ZMod p)[X] Ω w := by
    rw [← hspec, aeval_def, eval₂_map, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at ht
    rw [zero_pow hm.ne', zero_add]
    exact sub_eq_zero.mp ht
  let φ := lift X w F m n 0 t hxy hrel
  exact ⟨φ.toRingHom, by simp [φ], by simpa [φ] using ht⟩

private theorem ker_isMaximal (φ : D →+* AlgebraicClosure (ZMod p)) : (RingHom.ker φ).IsMaximal := by
  let := φ.toAlgebra
  let : IsScalarTower (ZMod p) D (AlgebraicClosure (ZMod p)) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let := Algebra.IsIntegral.tower_top (S := D) (T := AlgebraicClosure (ZMod p)) (ZMod p)
  exact Algebra.ker_algebraMap_isMaximal_of_isIntegral D (AlgebraicClosure (ZMod p))

/-- A closed point over the first endpoint in every integral overring
realizes the same irreducible ratio equation. -/
theorem integral_extension_closed_point (w : (ZMod p)[X]) (F : ((ZMod p)[X])[X])
    {m n : ℕ} (hm : 0 < m) {g : (ZMod p)[X]}
    (hspec : (X ^ n + F - C w).map (evalRingHom 0) = g) (hg : Irreducible g)
    (ι : Ring (X : (ZMod p)[X]) w F m n →+* D) (hinj : Function.Injective ι)
    (hint : ι.IsIntegral) : ∃ ψ : D →+* AlgebraicClosure (ZMod p),
      (RingHom.ker ψ).IsMaximal ∧ ψ (ι (endpoint X w F m n)) = 0 ∧
      aeval (ψ (ι (ratio X w F m n))) g = 0 := by
  obtain ⟨φ, hx, hy⟩ := exists_endpoint_point p w F hm g hspec hg
  obtain ⟨ψ, hψ⟩ := CharTwoCounterexample.exists_extend_geometric_point_of_isIntegral ι hinj hint φ
  exact ⟨ψ, ker_isMaximal p ψ, (DFunLike.congr_fun hψ _).trans hx,
    by simpa only [← hψ, RingHom.comp_apply] using hy⟩

/-- The first residue obstruction persists in every integral extension
containing the first ordinary stage. -/
theorem integral_extension_ratio_pow_not_mem (w : (ZMod p)[X]) (F : ((ZMod p)[X])[X])
    {m n : ℕ} (hm : 0 < m) {g : (ZMod p)[X]}
    (hspec : (X ^ n + F - C w).map (evalRingHom 0) = g) (hg : Irreducible g)
    (hd : 1 < g.natDegree) (ι : Ring (X : (ZMod p)[X]) w F m n →+* D)
    (hinj : Function.Injective ι) (hint : ι.IsIntegral) (h : ℕ) :
    (ι (ratio X w F m n)) ^ p ^ h ∉ constantOnFibre p (ι (endpoint X w F m n)) := by
  obtain ⟨ψ, _, hx, hy⟩ := integral_extension_closed_point p w F hm hspec hg ι hinj hint
  exact ratio_pow_not_mem p ψ hx hg hd hy h

/-- Hereditary ACCP of the first endpoint subring in a tower with return. -/
theorem integral_extension_hereditarilyACCP [IsDomain D]
    (w : (ZMod p)[X]) (F : ((ZMod p)[X])[X]) {m n : ℕ} (hm : 0 < m) {g : (ZMod p)[X]}
    (hspec : (X ^ n + F - C w).map (evalRingHom 0) = g) (hg : Irreducible g)
    (hd : 1 < g.natDegree) (ι : Ring (X : (ZMod p)[X]) w F m n →+* D)
    (hinj : Function.Injective ι) (hint : ι.IsIntegral)
    (hreturn : ∀ T : Subring D, ¬ WfDvdMonoid T → ∀ z : D, ∃ h : ℕ, z ^ p ^ h ∈ T) :
    Factorization.IsHereditarilyACCP (constantOnFibre p (ι (endpoint X w F m n))) :=
  hereditarilyACCP_of_missing_powers p _
    (integral_extension_ratio_pow_not_mem p w F hm hspec hg hd ι hinj hint) hreturn

open CurveFirstStep

private theorem first_binary_specialization :
    (X ^ 50 + lowerPhi - C 1).map (evalRingHom (0 : ZMod 2)) = fibreZero := by
  simpa only [phi, map_one, CharTwo.sub_eq_add] using phi_at_zero

/-- A closed point of the rank-53 ring lies on the first endpoint and the
residue of the ratio has exactly the verified degree-50 minimal polynomial. -/
theorem first_binary_closed_point :
    ∃ φ : FirstRing →+* AlgebraicClosure (ZMod 2), (RingHom.ker φ).IsMaximal ∧
      φ (endpoint X 1 lowerPhi 3 50) = 0 ∧
      minpoly (ZMod 2) (φ (ratio X 1 lowerPhi 3 50)) = fibreZero := by
  obtain ⟨φ, hx, hy⟩ := exists_endpoint_point 2 1 lowerPhi (by decide : 0 < 3)
    fibreZero first_binary_specialization irreducible_zero
  have hmon : fibreZero.Monic :=
    (show ∀ a : ZMod 2, a ≠ 0 → a = 1 from by decide) _ <|
      leadingCoeff_ne_zero.mpr irreducible_zero.ne_zero
  exact ⟨φ, ker_isMaximal 2 φ, hx, (minpoly.eq_of_irreducible_of_monic irreducible_zero hy hmon).symm⟩

/-- In the verified rank-53 binary ring, the degree-50 residue fibre rules out
every power of Frobenius of the first ratio in the actual endpoint subring. -/
theorem first_binary_ratio_pow_not_mem (h : ℕ) :
    (ratio (X : (ZMod 2)[X]) 1 lowerPhi 3 50) ^ 2 ^ h ∉
      constantOnFibre 2 (endpoint X 1 lowerPhi 3 50) := by
  exact integral_extension_ratio_pow_not_mem 2 1 lowerPhi (by decide : 0 < 3)
    (g := fibreZero) first_binary_specialization irreducible_zero (by rw [degree_zero_fibre]; decide)
    (RingHom.id FirstRing) Function.injective_id ((RingHom.id _).isIntegral_of_surjective Function.surjective_id) h

end
end HereditaryAtomicity.PrimeCounterexample.CurveFibreSubring
