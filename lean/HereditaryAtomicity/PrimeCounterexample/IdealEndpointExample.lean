import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativePair
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeBlocks
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeUnits

/-! # Normal hereditarily atomic domains with a pair having no maximal common divisor -/

noncomputable section
set_option maxHeartbeats 1200000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedPoints MixedCommonImage MixedGeometricSeed MixedDivisorDegree MixedPrincipalSize
  IdealEndpointGap IdealEndpointPair Factorization
open scoped MixedPrimeAlgebra Classical nonZeroDivisors TensorProduct
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local instance exampleInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → ring p d ℓ b hl} {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (W : FairRun hl hb hℓb a ha (onlineRequests p d hl hb))
local notation "V" => W.run
local notation "K∞" => FinalConstants p W.run.C
local notation "R₀" => Seed ι₀ K∞
local instance exampleInstance2 : Algebra K∞ U₀ := ((V).unionRing.subtype.comp (V).scalar).toAlgebra
local notation "act" => final_action hl hb W.run
local notation "L₀" => nativeLength hl hb W.run W.geometric

/-- In every positive finite dimension and every prime characteristic the same
normal domain is hereditarily atomic, fails both strong atomicity and weak
ACCP, and has a marked invertible radical ideal. Its two generators admit
exactly nonzero constant multiples of squarefree ratio products as common
divisors. Every common division leaves a strict chain at each residual. -/
theorem exists_normal_hereditarilyAtomic_no_maximal_common_divisor (p d : ℕ) [Fact p.Prime] :
    ∃ (D : Subring (U p d)) (K : IntermediateField (ZMod p) (ConstantClosure p)) (κ : K →+* D)
      (t s : D) (y : ℕ → D),
      CharP D p ∧ IsIntegrallyClosed D ∧ IsHereditarilyAtomic D ∧
      ringKrullDim D=(d+1:ℕ) ∧ Algebra.trdeg (ZMod p) (FractionRing D)=(d+1:ℕ) ∧
      (Ideal.span {t,s} : Ideal D).IsRadical ∧ IsUnit ((Ideal.span {t,s} : Ideal D) : FractionalIdeal D⁰ (FractionRing D)) ∧
      BadResidualPair t s ∧ (∀ z, ¬IsMaximalCommonDivisor ({t,s} : Finset D) z) ∧
      ¬IsStronglyAtomicDomain D ∧ ¬IsWeakACCP D ∧
      (∀ z : D, z∣t ∧ z∣s ↔ ∃ c : K, c≠0 ∧ ∃ I : Finset ℕ, z=κ c*∏ i ∈ I,y i) ∧
      (letI : Algebra K D := κ.toAlgebra
       ∀ (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
         IsDomain (L ⊗[K] D) ∧ IsIntegrallyClosed (L ⊗[K] D)) := by
  obtain ⟨ℓ,a,prime,large,tame,ha,hlb,⟨W⟩⟩ := exists_registered_run p d
  let b := p^a
  have hb : 1<b := one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'
  have hℓ : 16≤ℓ := by omega
  have cop : b.Coprime ℓ := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr tame).pow_left a
  let t := W.run.seedIntoUnion (parameter p d ℓ b prime.pos hb)
  let s := W.run.seedIntoUnion (root p d ℓ b prime.pos hb)
  obtain ⟨_,_,rad,invert,_⟩ := W.pair_geometry
  obtain ⟨dim,trdeg⟩ := W.dimension
  obtain ⟨bad,mcd,strong,weak,classes⟩ := W.no_maximal_common_divisor hℓ ha rfl cop tame
  refine ⟨W.run.unionRing,FinalConstants p W.run.C,W.run.scalar,t,s,W.run.ratio,inferInstance,
    W.normal,W.hereditary hℓ ha rfl cop tame,dim,trdeg,rad,invert,bad,mcd,strong,weak,?_,W.geometric_normal⟩
  intro z
  rw [classes z]
  constructor
  · rintro ⟨I,assoc⟩
    obtain ⟨u,eu⟩ := assoc.symm
    obtain ⟨c,hn,sc⟩ := W.units_are_constants u u.isUnit
    exact ⟨c,hn,I,by rw [sc,mul_comm]; exact eu.symm⟩
  · rintro ⟨c,hc,I,rfl⟩
    exact ⟨I,associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hc).map W.run.scalar)⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
