import HereditaryAtomicity.PrimeCounterexample.MixedBalancedSize
import HereditaryAtomicity.PrimeCounterexample.MixedEmbeddedBalanced
import HereditaryAtomicity.AffinePerfection.FrobeniusDifferentials

/-! # A normalized mixed-dimensional balanced successor -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedBalanced

open CharTwoCounterexample MixedPrincipalSize MixedInfinityNorm MixedDivisorDegree IsDedekindDomain
open CharTwoCounterexample.SmallDivisorDescent BalancedCover
open scoped TensorProduct nonZeroDivisors WithZero

attribute [local instance] FractionRing.liftAlgebra

/-- Primitive input in the old normal affine ring remains primitive in its
fraction field. Thus no independently supplied field differential is needed. -/
theorem fraction_nonpower {A K : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] (p : ℕ) (hp : 0 < p)
    (f : A) (hf : ∀ a : A, a^p ≠ f) (b : K) : b^p ≠ algebraMap A K f := by
  intro h
  have hi : IsIntegral A b := IsIntegral.of_pow hp (h ▸ isIntegral_algebraMap)
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact hf a ((IsFractionRing.injective A K) ((map_pow _ a p).trans h))

/-- The finite-stage affine nonpower has a nonzero Kähler differential
over the perfect constants. -/
theorem primitive_differential {A k K : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field k] [PerfectField k] [Field K] [Algebra k K] [Algebra A K] [IsFractionRing A K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (f : A) (hf : ∀ a : A, a^p ≠ f) :
    KaehlerDifferential.D k K (algebraMap A K f) ≠ 0 := by
  intro hz
  obtain ⟨b,hb⟩ := (CharP.mem_pthPowers K p _).mp
    ((AffinePerfection.kaehlerDifferential_eq_zero_iff_mem_pthPowers k K p _).mp hz)
  exact fraction_nonpower p hp.out.pos f hf b hb

private theorem fraction_equiv_of_generic {A C : Type} [CommRing A] [IsDomain A]
    [CommRing C] [IsDomain C] [Algebra A C] [Module.Flat A C] [FaithfulSMul A C]
    {E : Type} [Field E] [Algebra (FractionRing A) E]
    (e : FractionRing A ⊗[A] C ≃ₐ[FractionRing A] E) :
    Nonempty (E ≃ₐ[FractionRing A] FractionRing C) := by
  let K := FractionRing A
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := E) fun _ => rfl
  let := (FactorCover.genericFiberMap e).toAlgebra
  obtain ⟨_,_⟩ := FactorCover.genericFiber_domain_fraction e
  have := FactorCover.genericFiber_scalarTower (A := A) e
  exact ⟨IsFractionRing.fieldEquivOfAlgEquiv K E (FractionRing C) (AlgEquiv.refl : C ≃ₐ[A] C)⟩

private theorem exists_integralClosure_prime {V E : Type*} [CommRing V] [Field E] [Algebra V E]
    (hi : Function.Injective (algebraMap V E)) (P : Ideal V) [P.IsPrime] :
    Nonempty (P.primesOver (integralClosure V E)) := by
  have : FaithfulSMul V (integralClosure V E) := (faithfulSMul_iff_algebraMap_injective ..).mpr
    fun _ _ h => hi (congrArg Subtype.val h)
  infer_instance

variable {ι k : Type} [Field k] [Finite ι] [Nonempty ι]
variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra (Seed ι k) A] [Module.Finite (Seed ι k) A] [FaithfulSMul (Seed ι k) A]
variable [Algebra.IsSeparable (FractionRing (Seed ι k)) (FractionRing A)]

local notation "R₀" => Seed ι k
local notation "K₀" => FractionRing R₀
local notation "K₁" => FractionRing A
local notation "V₀" => BoundaryBase ι k (K := K₀)
local notation "V₁" => integralClosure V₀ K₁
local notation "P₀" => IsDiscreteValuationRing.maximalIdeal V₀

local instance mixedSuccOldFinite : FiniteDimensional K₀ K₁ := .of_isLocalization R₀ A R₀⁰
local instance mixedSuccOldDVR : IsDedekindDomain V₁ := integralClosure.isDedekindDomain V₀ K₀ K₁
local instance mixedSuccOldFraction : IsFractionRing V₁ K₁ := IsIntegralClosure.isFractionRing_of_finite_extension V₀ K₀ K₁ V₁
local instance mixedSuccOldIntegralFinite : Module.Finite V₀ V₁ := IsIntegralClosure.finite V₀ K₀ K₁ V₁
local instance mixedSuccOldTorsion : Module.IsTorsionFree V₀ K₁ := Module.IsTorsionFree.trans_faithfulSMul V₀ K₀ K₁
local instance mixedSuccOldClosureTorsion : Module.IsTorsionFree V₀ V₁ := IsIntegralClosure.isTorsionFree V₀ K₁

/-- The affine algebra itself is normal finite étale. Its intrinsic fraction
field is separable of the full chosen degree, it has exactly one prime over
the original hyperplane, and every affine function of size at most one
comes from the old stage. -/
def NormalStep (f : A) (p L : ℕ) : Prop :=
  let n := smallExponent p L
  let m := p*L-n
  let C := FactorCover.Ring f m n
  ∃ (_ : IsDomain C) (_ : IsIntegrallyClosed C) (_ : Module.Free A C)
    (_ : Module.Finite A C) (_ : Algebra.Etale A C) (_ : FaithfulSMul A C),
    ∃ (tower : IsScalarTower R₀ A C) (finite : Module.Finite R₀ C) (faithful : FaithfulSMul R₀ C),
    letI := tower
    letI := finite
    letI := faithful
    ∃ (sep : Algebra.IsSeparable K₁ (FractionRing C)),
    letI := sep
    Module.finrank K₁ (FractionRing C) = p*L ∧
    (letI : Algebra.IsSeparable K₀ (FractionRing C) := .trans K₀ K₁ (FractionRing C)
     ∃ q : BoundaryFibre (ι := ι) (k := k) C, ∀ t : BoundaryFibre (ι := ι) (k := k) C, t = q) ∧
    (∀ b : C, size (ι := ι) (k := k) C b ≤ 1 → b ∈ Set.range (algebraMap A C))

omit [Finite ι] in
set_option maxHeartbeats 700000 in
private theorem normalStep_of_choice {p L : ℕ} [hp : Fact p.Prime] [CharP A p]
    (hL : L.Prime) (hlarge : 6 < L)
    (Q : BoundaryFibre (ι := ι) (k := k) A)
    (hq : ∀ q : BoundaryFibre (ι := ι) (k := k) A, q = Q)
    (f : A) (hf : f ≠ 0) (hbig : 3 ≤ size (ι := ι) (k := k) A f)
    (hb : BranchAt (K := K₁) (Ω := AlgebraicClosure K₁) (above P₀ Q) f p L)
    (hs : SharpAt (K := K₁) (above P₀ Q) f p L (boundaryPole A Q f).toNat) :
    NormalStep (ι := ι) (k := k) A f p L := by
  let n := smallExponent p L
  let m := p*L-n
  have hsps := smallExponent_spec hp.out hL hlarge
  obtain ⟨hc,hhalf,hthird,_⟩ := hsps
  change (p*L).Coprime n at hc
  change 2*n < p*L at hhalf
  change p*L < 3*n at hthird
  have hm : 0 < m := by dsimp only [m]; omega
  have hn : 0 < n := by omega
  have hsum : m+n = p*L := by dsimp only [m]; omega
  have hpd := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1
  have hpN : p ∣ m+n := hsum ▸ dvd_mul_right p L
  have hpm : ¬p ∣ m := fun h => hpd ((Nat.dvd_add_right h).mp hpN)
  obtain ⟨E,hsep,hdeg,⟨σ⟩,hrel⟩ := hb
  let C := FactorCover.Ring f m n
  have : Algebra.IsSeparable K₁ E := hsep
  obtain ⟨hdom,hnorm⟩ := MixedEmbeddedBalanced.normalDomain_of_generic_model f hm hn hpm hpN σ
  obtain ⟨hfin,hfree,_,het⟩ := finite_free_etale p f hm hn hpm hpN
  have := (faithfulSMul_iff_algebraMap_injective A C).mpr (FaithfulSMul.algebraMap_injective A C)
  have := IsScalarTower.of_algebraMap_eq (R := R₀) (S := A) (A := C) fun _ => rfl
  have : Module.Finite R₀ C := .trans A C
  have : FaithfulSMul R₀ C := (faithfulSMul_iff_algebraMap_injective R₀ C).mpr (by
    rw [IsScalarTower.algebraMap_eq R₀ A C]
    exact (FaithfulSMul.algebraMap_injective A C).comp (FaithfulSMul.algebraMap_injective R₀ A))
  obtain ⟨F⟩ := fraction_equiv_of_generic ((FactorCover.baseChangeEquiv K₁ f m n).trans σ)
  let : Algebra.IsSeparable K₁ (FractionRing C) := AlgEquiv.Algebra.isSeparable F
  have hdeg' := F.toLinearEquiv.finrank_eq.symm.trans hdeg
  refine ⟨hdom,hnorm,hfree,hfin,het,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,hdeg',?_⟩
  let K₂ := FractionRing C
  let : FiniteDimensional K₁ K₂ := .of_isLocalization A C A⁰
  let : Algebra.IsSeparable K₀ K₂ := .trans K₀ K₁ K₂
  let : Algebra V₁ K₂ := ((algebraMap K₁ K₂).comp (algebraMap V₁ K₁)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := V₁) (S := K₁) (A := K₂) fun _ => rfl
  let V₂ := integralClosure V₁ K₂
  let : IsDedekindDomain V₂ := integralClosure.isDedekindDomain V₁ K₁ K₂
  let : Module.Finite V₁ V₂ := IsIntegralClosure.finite V₁ K₁ K₂ V₂
  let : IsFractionRing V₂ K₂ := IsIntegralClosure.isFractionRing_of_finite_extension V₁ K₁ K₂ V₂
  let : Module.IsTorsionFree V₁ K₂ := Module.IsTorsionFree.trans_faithfulSMul V₁ K₁ K₂
  let : Module.IsTorsionFree V₁ V₂ :=
    (Module.isTorsionFree_iff_algebraMap_injective (R := V₁) (A := V₂)).mpr fun _ _ h =>
      ((algebraMap K₁ K₂).injective.comp (IsFractionRing.injective V₁ K₁)) (congrArg Subtype.val h)
  have hur : (Q.val.primesOver V₂).Subsingleton := relative_unique_of_field_equiv Q.val F (by
    obtain ⟨w,_,_,hw⟩ := hrel
    exact fun r hr t ht => (hw r hr).trans (hw t ht).symm)
  have hvt := IsScalarTower.of_algebraMap_eq (R := V₀) (S := V₁) (A := K₂) fun c =>
    IsScalarTower.algebraMap_apply K₀ K₁ K₂ (algebraMap V₀ K₀ c)
  have hu := absolute_unique_of_relative (L := K₂) (P₀).asIdeal Q hq hur
  have : FaithfulSMul V₀ (integralClosure V₀ K₂) := (faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ h =>
    ((algebraMap K₀ K₂).injective.comp (IsFractionRing.injective V₀ K₀)) (congrArg Subtype.val h)
  obtain ⟨q,hqmax,hql⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := integralClosure V₀ K₂) (P₀).asIdeal
  refine ⟨⟨⟨q,hqmax.isPrime,hql⟩,fun t => Subtype.ext (hu t.property ⟨hqmax.isPrime,hql⟩)⟩,?_⟩
  have hQprime : Q.val.IsPrime := Q.property.1
  have hi : Function.Injective (algebraMap V₁ K₂) := by
    rw [IsScalarTower.algebraMap_eq V₁ K₁ K₂]
    exact (algebraMap K₁ K₂).injective.comp (IsFractionRing.injective V₁ K₁)
  obtain ⟨t⟩ := exists_integralClosure_prime (V := V₁) (E := K₂) hi Q.val
  exact mem_old_of_size_le_one A C hp.out hL hlarge Q hq t
    (fun s => Subtype.ext (hur s.property t.property)) f hf hbig hs (AlgEquiv.refl)

/-- At a primitive non-survivor of old size at least three, all
sufficiently late auxiliary primes give an actual normal affine successor
whose new elements have intrinsic size strictly exceeding one. -/
theorem eventually_normalStep (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]
    (Q : BoundaryFibre (ι := ι) (k := k) A)
    (hq : ∀ q : BoundaryFibre (ι := ι) (k := k) A, q = Q)
    (f : A) (hf : ∀ a : A, a^p ≠ f)
    (hbig : 3 ≤ size (ι := ι) (k := k) A f) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime → NormalStep (ι := ι) (k := k) A f p L := by
  let : CharP R₀ p := inferInstance
  let : CharP A p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R₀ A) p
  have hf0 : f ≠ 0 := fun h => hf 0 (by simp [h,hp.out.ne_zero])
  obtain ⟨N,hN⟩ := eventually_branch_and_sharp A p Q hq f (fraction_nonpower p hp.out.pos f hf) (by linarith)
  refine ⟨max 7 N,fun L hL hprime => ?_⟩
  obtain ⟨h,hs⟩ := hN L (by omega) hprime
  exact normalStep_of_choice A hprime (by omega) Q hq f hf0 hbig h hs

/-- The same normal affine model can be embedded in the prescribed common
algebraically closed overfield, fixing the actual previous stage and
realizing both named factors. -/
theorem eventually_embedded_normalStep {U : Type} [Field U] [IsAlgClosed U]
    (i : A →+* U) (hi : Function.Injective i)
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]
    (Q : BoundaryFibre (ι := ι) (k := k) A)
    (hq : ∀ q : BoundaryFibre (ι := ι) (k := k) A, q = Q)
    (f : A) (hf : ∀ a : A, a^p ≠ f) (hbig : 3 ≤ size (ι := ι) (k := k) A f) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      let n := smallExponent p L
      let m := p*L-n
      let C := FactorCover.Ring f m n
      NormalStep (ι := ι) (k := k) A f p L ∧
        ∃ g : C →+* U, Function.Injective g ∧ g.comp (algebraMap A C) = i ∧ i.range ≤ g.range ∧
          g (FactorCover.B f m n)*g (FactorCover.C f m n) = i f ∧
          g (FactorCover.B f m n)^m+g (FactorCover.C f m n)^n = 1 := by
  have : CharP A p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R₀ A) p
  obtain ⟨N,hN⟩ := eventually_normalStep A p Q hq f hf hbig
  obtain ⟨T,hT⟩ := eventually_branch_and_sharp A p Q hq f (fraction_nonpower p hp.out.pos f hf) (by linarith)
  refine ⟨max 7 (max N T), fun L hL hprime => ?_⟩
  obtain ⟨⟨E,_,_,⟨σ⟩,_⟩,_⟩ := hT L (by omega) hprime
  obtain ⟨hc,hh,ht,_⟩ := smallExponent_spec hp.out hprime (by omega)
  let n := smallExponent p L
  change (p*L).Coprime n at hc
  change 2*n < p*L at hh
  change p*L < 3*n at ht
  have hsum : p*L-n+n=p*L := by omega
  have hd : p ∣ p*L-n+n := by rw [hsum]; exact dvd_mul_right p L
  have hpm : ¬p ∣ p*L-n := fun h => hp.out.coprime_iff_not_dvd.mp
    (Nat.coprime_mul_iff_left.mp hc).1 ((Nat.dvd_add_right h).mp hd)
  exact ⟨hN L (by omega) hprime, MixedEmbeddedBalanced.embed_balanced i hi f
    (m := p*L-n) (n := n) (by omega) (by omega) hpm hd σ⟩

end HereditaryAtomicity.PrimeCounterexample.MixedBalanced
