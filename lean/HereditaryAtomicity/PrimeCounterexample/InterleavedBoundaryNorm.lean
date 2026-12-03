import HereditaryAtomicity.PrimeCounterexample.InterleavedNormLength
import HereditaryAtomicity.PrimeCounterexample.NonnormalAffineBoundary

/-! # Norm degrees at the boundary through ordinary, pure and cover extensions -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain CharTwoCounterexample SmallDivisorDescent
open scoped WithZero RatFunc

variable {k K L : Type*} [Field k] [Field K] [Field L]

/-- In a pure extension of the full indicated degree the relative norm
is exactly the power already in the old field. -/
theorem norm_eq_full_pure_power [Algebra K L] [FiniteDimensional K L]
    (p d : ℕ) [Fact p.Prime] [CharP K p] (degree : Module.finrank K L = p^d)
    (x : L) (b : K) (hx : algebraMap K L b=x^(p^d)) :
    Algebra.norm K x=b := by
  apply (iterateFrobenius K p d).injective
  change (Algebra.norm K x)^(p^d)=b^(p^d)
  rw [← map_pow,← hx,Algebra.norm_algebraMap,degree]

variable [Algebra k⟮X⟯ K]

/-- Agreement with the norm from the original seed field uses the whole
field degree, including its inseparable part. -/
def RealizesSeedNorm (v : Valuation K ℤᵐ⁰) : Prop :=
  ∀ x : K, x≠0 → (v x).log = (Algebra.norm k⟮X⟯ x).intDegree

variable [Algebra K L] [Algebra k⟮X⟯ L] [IsScalarTower k⟮X⟯ K L]
  [FiniteDimensional k⟮X⟯ K] [FiniteDimensional K L]

private theorem realizes_of_relative_norm {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
    (h : RealizesSeedNorm (k := k) v)
    (rel : ∀ x : L, x≠0 → (v (Algebra.norm K x)).log=(w x).log) :
    RealizesSeedNorm (k := k) w := by
  intro x hx
  rw [← rel x hx,h _ (Algebra.norm_ne_zero_iff.mpr hx),Algebra.norm_norm]

/-- Ordinary moves and the prime-degree covers each propagate the norm
formula at their single boundary prime of relative residue degree one. -/
theorem realizesSeedNorm_separable
    {V W : Type*} [CommRing V] [IsDedekindDomain V] [CommRing W] [IsDedekindDomain W]
    [Algebra V W] [Module.Finite V W] [FaithfulSMul V W] [Algebra V K] [IsFractionRing V K]
    [Algebra.IsSeparable K L] [Algebra V L] [Algebra W L]
    [IsScalarTower V K L] [IsScalarTower V W L] [IsFractionRing W L] [IsIntegralClosure W V L]
    (P : HeightOneSpectrum V) (Q : P.asIdeal.primesOver W) (unique : ∀ q : P.asIdeal.primesOver W,q=Q)
    (rational : Q.val.inertiaDeg V=1) (h : RealizesSeedNorm (k := k) (P.valuation K)) :
    RealizesSeedNorm (k := k) ((above P Q).valuation L) := by
  apply realizes_of_relative_norm h
  intro x hx
  simpa only [rational,Nat.cast_one,one_mul] using MixedInfinityNorm.log_norm_of_unique P Q unique x hx

/-- The same norm formula survives a pure step with the actual pulled-back
valuation. The power map can fix or permute constants. -/
theorem realizesSeedNorm_pure (p d : ℕ) [Fact p.Prime] [CharP K p]
    (degree : Module.finrank K L=p^d) (power : L →+* K)
    (hp : ∀ x, algebraMap K L (power x)=x^(p^d)) (v : Valuation K ℤᵐ⁰)
    (h : RealizesSeedNorm (k := k) v) : RealizesSeedNorm (k := k) (v.comap power) := by
  apply realizes_of_relative_norm h
  intro x _
  rw [norm_eq_full_pure_power p d degree x (power x) (hp x)]
  rfl

section Size
variable {Ω : Type*} [Field Ω] [Algebra k⟮X⟯ Ω] (F : IntermediateField k⟮X⟯ Ω)
    [FiniteDimensional k⟮X⟯ F]

/-- A finite stage computes the common size used for the singular union
by dividing its pole order by its full field degree. -/
theorem seedPoleSize_eq_normalized_log (v : Valuation F ℤᵐ⁰) (h : RealizesSeedNorm (k := k) v)
    (x : F) (hx : x≠0) :
    seedPoleSize (k := k) (x : Ω) = ((v x).log : ℚ) / Module.finrank k⟮X⟯ F := by
  rw [seedPoleSize_on_field F x,h x hx]
  rfl

end Size
end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
