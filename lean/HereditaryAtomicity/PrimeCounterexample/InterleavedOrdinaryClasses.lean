import HereditaryAtomicity.PrimeCounterexample.OrdinaryBasisSize

/-! # Signed pole classes from the actual ordinary ratio and endpoint -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open OrdinaryBasisSize
open scoped WithZero

/-- The physical ordinary successor already measures the pole of its
ratio. Together with the product identity this recovers the signed basis
classes on its normalization and the exact norm balance for the dividend. -/
theorem ordinary_classes_of_measured_ratio {A K L : Type*} [CommRing A] [Field K] [Field L]
    [Algebra A K] [FaithfulSMul A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    (v : Valuation K ℤᵐ⁰) (u : Valuation L ℤᵐ⁰) {e : K} {x y : L} {m n : ℕ}
    (hm : 0 < m) (prime : (m+n).Prime) (hp : 0 < (v e).log)
    (newton : m*(v e).log.natAbs < m+n) (res : ∀ a : K, u (algebraMap K L a)=(v a)^(m+n))
    (prod : x*y=algebraMap K L e) (ratio : (u y).log=(m : ℤ)*(v e).log) :
    PoleClasses (A := A) u x y m n ∧ (u x).log = (n : ℤ)*(v e).log ∧
      ((m+n : ℕ) : ℝ)*(u y).log = (m : ℝ)*((u (algebraMap K L e)).log : ℝ) := by
  have he : e≠0 := fun h => by simp [h] at hp
  have ne : x*y≠0 := prod.trans_ne ((map_ne_zero_iff _ (algebraMap K L).injective).mpr he)
  have hx := u.ne_zero_iff.mpr (left_ne_zero_of_mul ne)
  have hy := u.ne_zero_iff.mpr (right_ne_zero_of_mul ne)
  have val := congrArg (fun a => (u a).log) prod
  simp only [map_mul,WithZero.log_mul hx hy,res,WithZero.log_pow,Int.nsmul_eq_mul] at val
  have cop := OrdinaryInfinity.coprime_constant_pole_of_prime v prime hm (Int.natAbs_pos.mpr hp.ne') newton
  refine ⟨⟨?_,?_,hx,hy,?_,?_⟩,?_,?_⟩
  · intro a ha
    rw [IsScalarTower.algebraMap_apply A K L,res]
    exact pow_ne_zero _ (v.ne_zero_iff.mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A K)).mpr ha))
  · intro a _
    rw [IsScalarTower.algebraMap_apply A K L,res,WithZero.log_pow,Int.nsmul_eq_mul,
      Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  · rw [← Int.cast_add,val,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  · let : Fact (m+n).Prime := ⟨prime⟩
    apply isUnit_iff_ne_zero.mpr
    apply ZMod.ne_zero_of_gcd_eq_one prime
    rw [ratio,Int.gcd_def,Int.natAbs_natCast]
    simpa only [map_pow,WithZero.log_pow,Int.nsmul_eq_mul] using cop.symm
  · rw [ratio,Nat.cast_add,add_mul] at val
    linarith
  · rw [ratio,res,WithZero.log_pow,Int.nsmul_eq_mul]
    push_cast
    ring

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
