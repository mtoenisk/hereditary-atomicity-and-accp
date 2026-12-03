import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibres
import HereditaryAtomicity.PrimeCounterexample.InterleavedOrdinaryClasses

/-! # Evaluating the raw and normalized ordinary presentations on the same coordinates -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation
open scoped Polynomial TensorProduct WithZero

variable {A B L : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Field L] [Algebra A L] [Algebra B L] [IsScalarTower A B L]
    (e w : A) (F : A[X]) (m n : ℕ)

local notation "π" => algebraMap A B
local notation "C" => Ring (π e) (π w) (F.map π) m n
local notation "β" => baseChangeEquiv B e w F m n

/-- The normalized model evaluates the scalar extension of every raw
element at the same point when the two realized coordinate pairs agree. -/
theorem normalized_eval_of_same_pair
    (raw : Ring e w F m n →ₐ[A] L) (normal : C →ₐ[B] L)
    (x : raw (endpoint e w F m n) = normal (endpoint (π e) (π w) (F.map π) m n))
    (y : raw (ratio e w F m n) = normal (ratio (π e) (π w) (F.map π) m n))
    (g : Ring e w F m n) : normal (β (1 ⊗ₜ[A] g)) = raw g := by
  let inc : Ring e w F m n →ₐ[A] B ⊗[A] Ring e w F m n := Algebra.TensorProduct.includeRight
  let φ := (normal.comp (β).toAlgHom).restrictScalars A
  have eq : φ.comp inc = raw := by
    apply OrdinaryPresentation.hom_ext
    · change normal (β (1 ⊗ₜ[A] endpoint e w F m n))=_
      rw [baseChangeEquiv_endpoint,x]
    · change normal (β (1 ⊗ₜ[A] ratio e w F m n))=_
      rw [baseChangeEquiv_ratio,y]
  exact DFunLike.congr_fun eq g

/-- The global small-divisor inequality yields the local pole inequality
in the normalized signed basis. Both use the same physical scale. -/
theorem normalized_pole_lt_of_scaled_size
    (raw : Ring e w F m n →ₐ[A] L) (normal : C →ₐ[B] L) (v : Valuation L ℤᵐ⁰)
    (x : raw (endpoint e w F m n) = normal (endpoint (π e) (π w) (F.map π) m n))
    (y : raw (ratio e w F m n) = normal (ratio (π e) (π w) (F.map π) m n))
    (g : Ring e w F m n) {s : ℚ} (hs : 0 < s)
    (small : s*(v (raw g)).log < 1) (large : 1 ≤ s*(v (raw (endpoint e w F m n))).log) :
    (v (normal (β (1 ⊗ₜ[A] g)))).log <
      (v (normal (endpoint (π e) (π w) (F.map π) m n))).log := by
  rw [normalized_eval_of_same_pair e w F m n raw normal x y g,← x]
  exact_mod_cast (lt_of_mul_lt_mul_left (small.trans_le large) hs.le)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
