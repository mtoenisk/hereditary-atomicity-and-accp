import HereditaryAtomicity.PrimeCounterexample.IdealEndpointIntrinsic
import HereditaryAtomicity.PrimeCounterexample.MixedBoundaryPole
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointExponents

/-! # The moving marked endpoint at the selected Newton place -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open MixedPrincipalSize MixedDivisorDegree MixedCommonBoundary MixedInfinityNorm IsDedekindDomain
  IdealEndpointExponents Polynomial AffinePerfection
open CharTwoCounterexample.SmallDivisorDescent
open scoped Polynomial nonZeroDivisors WithZero
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] MixedBalanced.mixedSizeOldFinite MixedBalanced.mixedSizeNewFinite
  MixedBalanced.mixedSizeVOld MixedBalanced.mixedSizeOldFraction MixedBalanced.mixedSizeOldIntFinite
  MixedBalanced.mixedSizeSeedTorsion MixedBalanced.mixedSizeSeedClosureTorsion

/-- The affine valuation of the actual selected component and its intrinsic
normalization. Its pole classes distinguish the signed powers in the marked
basis, including after a restriction of constants. -/
def SignedNewtonPole {A B : Type*} [CommRing A] [CommRing B] (j : A →+* B)
    (H : A) (y : B) (m n q : ℕ) (sizeA : A → ℝ) (sizeB : B → ℝ) : Prop :=
  ∃ (v : Valuation B ℤᵐ⁰) (γ : ℝ), 0<γ ∧
    (∀ b : B, b≠0 → v b≠0) ∧
    (∀ a : A, a≠0 → ((v (j a)).log : ZMod (m+n))=0) ∧
    IsUnit ((v y).log : ZMod (m+n)) ∧
    (∀ z : B, z≠0 → sizeB z=γ*(v z).log) ∧
    ((m+n : ℕ) : ℝ)*sizeB y=(q:ℝ)*sizeA H

variable {ι k A B : Type} [Field k] [Finite ι] [Nonempty ι]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [Algebra (Seed ι k) B]
    [IsScalarTower (Seed ι k) A B] [Module.Finite (Seed ι k) B] [FaithfulSMul (Seed ι k) B]
    [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]

local notation "K₁" => FractionRing A
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal (BoundaryBase ι k (K := FractionRing (Seed ι k)))

omit [Finite ι] in
/-- A tame absolute Newton side and the actual finite affine rank suffice to
continue the construction. Both the selected ratio and the remaining endpoint
have positive order at the unique new place. -/
theorem marked_pole_successor {p : ℕ} (hp : p.Prime) [CharP K₁ p]
    (Q : BoundaryFibre (ι := ι) (k := k) A) (uniq : ∀ t, t=Q)
    (H W : A) (H' y : B) (F : A[X]) {m n q ℓ : ℕ} (hm : m=ℓ*q)
    (hold : 0 < boundaryPole A Q H) (rel : algebraMap A B H = H'*y^ℓ)
    (root : aeval y (eliminant H W F m n q)=0) (rank : Module.finrank A B = m+n)
    (hF : F.natDegree<n)
    (side : let v := (above P₀ Q).valuation K₁
      let α := algebraMap A K₁
      let G := (F-C W).map α
      0 < q ∧ 0 < m ∧ (m+n).Prime ∧ ¬p ∣ m+n ∧ q*(v (α H)).log.natAbs < m+n ∧
      ∀ j ∈ G.support, v (G.coeff j)^(m+n) ≤ v ((α H)^q)^(n-j)) :
    ∃ (sep : Algebra.IsSeparable K₁ (FractionRing B)),
      letI := sep
      letI : Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B) := .trans _ K₁ _
      ∃ T : BoundaryFibre (ι := ι) (k := k) B, (∀ t, t=T) ∧
        0 < boundaryPole B T y ∧ 0 < boundaryPole B T H' ∧
        SignedNewtonPole (algebraMap A B) H y m n q
          (size (ι := ι) (k := k) A) (size (ι := ι) (k := k) B) := by
  obtain ⟨hq,hmp,hprime,htame,hlt,hs⟩ := side
  have hne : p ≠ m+n := fun h => htame (by rw [h])
  obtain ⟨hd,sep⟩ := MixedOrdinarySuccessor.Data.fraction_separable_and_degree hp
    (K := K₁) (L := FractionRing B) rank hprime hne
  let := sep
  let : Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing B) := .trans _ K₁ _
  have hpole : boundaryPole A Q (H^q) = (q : ℤ)*boundaryPole A Q H := by
    simp only [boundaryPole,map_pow,WithZero.log_pow,Int.nsmul_eq_mul]
  have bound : (boundaryPole A Q (H^q)).natAbs < m+n := by
    rwa [hpole,Int.natAbs_mul,Int.natAbs_natCast]
  obtain ⟨⟨T,hT⟩,val,γ,hγ,faith,classes,primitive,sizes,ratio⟩ := intrinsic_marked_boundary Q uniq y H W F hmp hF
    hprime (by rw [hpole]; positivity) bound hs root hd
  have hH := ne_zero_of_positive_pole Q hold
  have hH' : algebraMap A B H ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hH
  have hNZ : H' ≠ 0 := fun h => hH' (by rw [rel,h,zero_mul])
  have hl : ℓ ≠ 0 := fun h => hmp.ne' (by simp [hm,h])
  have hy : y ≠ 0 := fun h => hH' (by rw [rel,h,zero_pow hl,mul_zero])
  have h0 := (positive_pole_iff Q uniq H hH).mp hold
  have hMr : (0:ℝ) < ((m+n : ℕ) : ℝ) := by exact_mod_cast hprime.pos
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hypos : 0 < size (ι := ι) (k := k) B y :=
    (mul_pos_iff_of_pos_left hMr).mp (ratio.symm ▸ mul_pos hqr h0)
  have split := congrArg (size (ι := ι) (k := k) B) rel
  rw [MixedSizeTower.size_algebraMap A B H hH] at split
  let L := length (ι := ι) (k := k) B
  change size (ι := ι) (k := k) A H = L.degree (H'*y^ℓ) at split
  rw [L.map_mul _ _ hNZ (pow_ne_zero _ hy),L.map_pow _ hy] at split
  change size (ι := ι) (k := k) A H = size (ι := ι) (k := k) B H'+(ℓ:ℝ)*size (ι := ι) (k := k) B y at split
  have hn : 0 < n := Nat.zero_lt_of_lt hF
  have hm' : (m:ℝ)=(ℓ:ℝ)*q := by exact_mod_cast hm
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have eq : ((m+n : ℕ) : ℝ)*size (ι := ι) (k := k) B H' = n*size (ι := ι) (k := k) A H := by
    rw [Nat.cast_add] at ratio ⊢
    linear_combination ((m:ℝ)+n) * (-split) + (ℓ:ℝ) * (-ratio) + size (ι := ι) (k := k) A H * hm'
  exact ⟨sep,T,hT,(positive_pole_iff T hT y hy).mpr hypos,
    (positive_pole_iff T hT H' hNZ).mpr ((mul_pos_iff_of_pos_left hMr).mp (eq.symm ▸ mul_pos hn' h0)),val,γ,hγ,faith,classes,primitive,sizes,ratio⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
