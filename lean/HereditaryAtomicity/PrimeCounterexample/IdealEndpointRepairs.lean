import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival
import HereditaryAtomicity.PrimeCounterexample.BalancedCover
import HereditaryAtomicity.PrimeCounterexample.StageCriterion

/-! # Hereditary atomicity from scheduled marked-ideal repairs

A primitive input outside the marked ideal survives on its own stage.
For a scheduled input in the ideal, the two opposite geometric points
of the balanced factorization survive in the next ordinary stage. The
two resulting floors give atomic factorizations inside an arbitrary
subring with elementwise Frobenius return.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival

open CharTwoCounterexample StageUnion
open scoped WithZero

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable {F : Type*} [Field F]
variable (U : ℕ →o Subalgebra R K) (J : ∀ i, Ideal (U i))

/-- Nonvanishing at an active geometric point of some stage of the union. -/
def Survives (F : Type*) [Field F] (w : ring U) : Prop :=
  ∃ (i : ℕ) (x : U i) (φ : U i →+* F), inclusion U i x = w ∧ J i ≤ RingHom.ker φ ∧ φ x ≠ 0

/-- A scheduled factorization chart and its continuation into the next
ordinary affine stage. Every point killing the extended ideal continues
actively, as in the ordinary chart. -/
structure Repair (F : Type*) [Field F] (p : ℕ) (w : ring U) where
  index : ℕ
  input : U index
  mem : input ∈ J index
  m : ℕ
  n : ℕ
  positive_left : 0 < m
  positive_right : 0 < n
  tame : ¬ p ∣ m
  sum : p ∣ m+n
  intoStage : FactorCover.Ring input m n →+* U (index+1)
  realizes : inclusion U (index+1) (intoStage (algebraMap (U index) _ input)) = w
  continues : ∀ φ : FactorCover.Ring input m n →+* F,
    (J index).map (algebraMap (U index) _) ≤ RingHom.ker φ →
      ∃ ψ : U (index+1) →+* F, ψ.comp intoStage = φ ∧ J (index+1) ≤ RingHom.ker ψ

/-- Both coordinates of the same scheduled repair give surviving union
elements satisfying the balanced product and unit-sum identities. -/
theorem Repair.children {p : ℕ} {w : ring U} (T : Repair U J F p w)
    (φ : U T.index →+* F) (hφ : J T.index ≤ RingHom.ker φ) :
    ∃ (b c : ring U) (m n : ℕ), b*c=w ∧ ¬ p ∣ m ∧ p ∣ m+n ∧
      b^m+c^n=1 ∧ Survives U J F b ∧ Survives U J F c := by
  let A := U T.index
  let B := FactorCover.Ring T.input T.m T.n
  let inc := (inclusion U (T.index+1)).toRingHom.comp T.intoStage
  let b := FactorCover.B T.input T.m T.n
  let c := FactorCover.C T.input T.m T.n
  obtain ⟨left,right,hl,hr,hbl,_,_,hcr⟩ := BalancedCover.zero_fibre_lifts φ (hφ T.mem)
    T.positive_left T.positive_right
  have hker (g : B →+* F) (he : g.comp (algebraMap A B) = φ) :
      (J T.index).map (algebraMap A B) ≤ RingHom.ker g := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact fun x hx => (DFunLike.congr_fun he x).trans (hφ hx)
  obtain ⟨l,hle,hJl⟩ := T.continues left (hker left hl)
  obtain ⟨r,hre,hJr⟩ := T.continues right (hker right hr)
  refine ⟨inc b,inc c,T.m,T.n,?_,T.tame,T.sum,?_,?_,?_⟩
  · rw [← map_mul, show b*c = _ from FactorCover.mul_coordinates T.input T.m T.n]
    exact T.realizes
  · simpa only [map_add,map_pow,map_one] using congrArg inc (FactorCover.add_powers T.input T.m T.n)
  · exact ⟨T.index+1,T.intoStage b,l,rfl,hJl,
      ((DFunLike.congr_fun hle b).trans hbl).trans_ne one_ne_zero⟩
  · exact ⟨T.index+1,T.intoStage c,r,rfl,hJr,
      ((DFunLike.congr_fun hre c).trans hcr).trans_ne one_ne_zero⟩

/-- Actual geometric survival, stage normality and scheduled factorization
charts yield hereditary atomicity under elementwise Frobenius return. -/
theorem isHereditarilyAtomic_of_repairs {p : ℕ} [Fact p.Prime] [CharP (ring U) p]
    [Algebra (ZMod p) (ring U)] [∀ i, Algebra (ZMod p) (U i)]
    [∀ i, Algebra.FiniteType (ZMod p) (U i)] [Algebra (ZMod p) F] [IsAlgClosed F]
    [∀ i, IsIntegrallyClosed (U i)] (L : NonnegativeAdditiveLength (ring U))
    (hconst : ∀ x : ring U, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (pole : (i : ℕ) → Valuation (FractionRing (U i)) ℤᵐ⁰)
    (hpos : ∀ i (x : U i), ¬ IsIntegral (ZMod p) (inclusion U i x) →
      0 < (pole i (algebraMap (U i) _ x)).log)
    (hrad : ∀ i, (J i).IsRadical) (hproper : ∀ i, J i ≠ ⊤)
    (hfloor : ∀ w : ring U, Survives U J F w → ∀ a : ℕ, HasDivisorFloor L (w^(p^a)))
    (hrepair : ∀ i (w : U i), w ∈ J i →
      (∀ z : FractionRing (U i), z^p ≠ algebraMap (U i) _ w) →
      Nonempty (Repair U J F p (inclusion U i w)))
    (hreturn : ∀ S : Subring (ring U), ¬ WfDvdMonoid S →
      ∀ v : ring U, ∃ a : ℕ, v^(p^a) ∈ S) : Factorization.IsHereditarilyAtomic (ring U) := by
  apply isHereditarilyAtomic_of_elementwise_return L hconst _ hreturn
  intro u hu
  obtain ⟨i,hi⟩ := (mem_ring U).mp u.property
  let x : U i := ⟨u,hi⟩
  let inc := inclusion U i
  obtain ⟨a,w,hw,hprim,_⟩ := exists_affine_maximal_power_root p (Fact.out : p.Prime).one_lt
    (U i) _ (pole i) x (hpos i x hu)
  have heq : inc w^(p^a) = u := (map_pow inc w _).symm.trans (congrArg inc hw)
  by_cases hs : Survives U J F (inc w)
  · exact Or.inl (heq ▸ hfloor _ hs a)
  · have hwJ : w ∈ J i := (mem_iff_vanishes (k := ZMod p) (F := F) (J i) (hrad i) w).mpr
      (fun φ hφ => by
        by_contra! h
        exact hs ⟨i,w,φ.toRingHom,rfl,hφ,h⟩)
    obtain ⟨T⟩ := hrepair i w hwJ hprim
    have hnot : (1 : U T.index) ∉ J T.index := fun h => hproper _ ((J T.index).eq_top_iff_one.mpr h)
    have hpoints := (mem_iff_vanishes (k := ZMod p) (F := F) (J T.index) (hrad T.index) 1).not.mp hnot
    push Not at hpoints
    obtain ⟨φ,hφ,_⟩ := hpoints
    obtain ⟨b,c,m,n,hbc,hm,hsum,hrel,hb,hc⟩ := T.children U J φ.toRingHom hφ
    let split : PoweredSplit p u := ⟨b,c,a,m,n,hm,hsum,hrel,hbc ▸ heq⟩
    exact Or.inr ⟨split,hfloor _ hb a,hfloor _ hc a⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSurvival
