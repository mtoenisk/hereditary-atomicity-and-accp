import HereditaryAtomicity.PrimeCounterexample.CurveBalancedField
import HereditaryAtomicity.PrimeCounterexample.CurveBalancedPoints
import HereditaryAtomicity.PrimeCounterexample.CurveStageData

/-! # Geometric state after a balanced scheduled step -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample IsDedekindDomain FunctionField FunctionField.Chart
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]

private theorem balanced_boundary_at_fractionfields {A B K L E : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field K] [Field L]
    [Algebra (CurveSeed.Ring p) A] [Algebra (CurveSeed.Ring p) B]
    [Algebra (CurveSeed.Ring p) K] [Algebra (CurveSeed.Ring p) L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [IsScalarTower (CurveSeed.Ring p) A K] [IsScalarTower (CurveSeed.Ring p) B L]
    [Algebra (RatFunc (ZMod p)) K] [Algebra (RatFunc (ZMod p)) L]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) K]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) L]
    [FunctionField (ZMod p) K] [FunctionField (ZMod p) L]
    [Algebra.IsSeparable (RatFunc (ZMod p)) K] [Algebra.IsSeparable (RatFunc (ZMod p)) L]
    [Field E] [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Algebra A E] [IsScalarTower A K E] [IsFractionRing (integralClosure A E) E]
    (i : A →ₐ[CurveSeed.Ring p] B) (hi : Function.Injective i)
    (P : OnePole.RationalInfinity (ZMod p) K) (e : A) {f : A} {m n : ℕ}
    (hP : 0 < (P.point.valuation K (algebraMap A K e)).log)
    (t : FactorCover.Ring f m n ≃ₐ[CurveSeed.Ring p] B)
    (tE : FactorCover.Ring f m n ≃ₐ[A] integralClosure A E)
    (hbase : ∀ a : A, t (algebraMap A _ a) = i a)
    (hw : letI := ((algebraMap K E).comp (algebraMap (infiniteIntegers (ZMod p) K) K)).toAlgebra
      ∃ w : HeightOneSpectrum (integralClosure (infiniteIntegers (ZMod p) K) E),
        w.asIdeal.LiesOver P.point.asIdeal ∧
          w.asIdeal.ramificationIdx (infiniteIntegers (ZMod p) K) = Module.finrank K E) :
    ∃ Q : OnePole.RationalInfinity (ZMod p) L,
      0 < (Q.point.valuation L (algebraMap B L (i e))).log := by
  let j := (algebraMap B L).comp i.toRingHom
  have hj : Function.Injective j := (IsFractionRing.injective B L).comp hi
  let g : K →+* L := IsFractionRing.lift hj
  let : Algebra K L := g.toAlgebra
  have hg (a : A) : algebraMap K L (algebraMap A K a) = algebraMap B L (i a) :=
    IsFractionRing.lift_algebraMap hj a
  have : IsScalarTower (CurveSeed.Ring p) K L :=
    IsScalarTower.of_algebraMap_eq (R := CurveSeed.Ring p) (S := K) (A := L) fun c => by
      rw [IsScalarTower.algebraMap_apply (CurveSeed.Ring p) A K, hg, i.commutes,
        ← IsScalarTower.algebraMap_apply (CurveSeed.Ring p) B L]
  have := ratFunc_tower_of_seed p (F := K) (G := L)
  let : Algebra A B := i.toRingHom.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  let : Algebra A L := j.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := L) fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := L) fun a => (hg a).symm
  let : Algebra (ZMod p) K := ((algebraMap (CurveSeed.Ring p) K).comp Polynomial.C).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := CurveSeed.Ring p) (A := K) fun _ => rfl
  let : Algebra (ZMod p) L := ((algebraMap (CurveSeed.Ring p) L).comp Polynomial.C).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := CurveSeed.Ring p) (A := L) fun _ => rfl
  let tA := AlgEquiv.ofRingEquiv (f := t.toRingEquiv) hbase
  obtain ⟨F, _⟩ := balanced_field_equiv (K := K) (L := L) tA tE
  let : FiniteDimensional K L := Module.Finite.equiv F.toLinearEquiv
  obtain ⟨Q⟩ := rationalInfinity_of_balanced_field_equiv P F hw
  exact ⟨Q, hg e ▸ positive_pole_of_old_value P Q (algebraMap A K e) hP⟩

private theorem log_nonneg_of_affine {A K : Type*} [CommRing A] [Field K]
    [Algebra (CurveSeed.Ring p) A] [Module.Finite (CurveSeed.Ring p) A]
    [Algebra (CurveSeed.Ring p) K] [Algebra A K] [IsScalarTower (CurveSeed.Ring p) A K]
    [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) K]
    [FunctionField (ZMod p) K] [Algebra.IsSeparable (RatFunc (ZMod p)) K]
    (P : OnePole.RationalInfinity (ZMod p) K) (a : A) (ha : algebraMap A K a ≠ 0) :
    0 ≤ (P.point.valuation K (algebraMap A K a)).log := by
  let x : ringOfIntegers (ZMod p) K :=
    ⟨algebraMap A K a, (Algebra.IsIntegral.isIntegral (R := CurveSeed.Ring p) a).map
      ((Algebra.ofId A K).restrictScalars (CurveSeed.Ring p))⟩
  have hx : x ≠ 0 := fun hz => ha (congrArg Subtype.val hz)
  have hs := OnePole.poleSize_nonneg (ZMod p) K x hx
  change 0 ≤ ((Algebra.norm (RatFunc (ZMod p)) (algebraMap A K a)).intDegree : ℚ) /
    Module.finrank (RatFunc (ZMod p)) K at hs
  rw [le_div_iff₀ (by exact_mod_cast (Module.finrank_pos (R := RatFunc (ZMod p)) (M := K))),
    zero_mul] at hs
  have hlog := OnePole.log_valuation_infty_eq_normDegree (ZMod p) K P (Units.mk0 _ ha)
  change (P.point.valuation K (algebraMap A K a)).log = _ at hlog
  rw [hlog]
  exact_mod_cast hs

local instance balancedRoundStageFunctionField (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

private theorem primeField_tower (K : Type*) [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] : IsScalarTower (ZMod p) (RatFunc (ZMod p)) K :=
  IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := RatFunc (ZMod p)) (A := K)
    (Subsingleton.elim _ _)

private theorem finite_of_exact_degree {K E : Type*} [Field K] [Field E] [Algebra K E]
    {d : ℕ} (h : Module.finrank K E = d) (hd : 0 < d) : FiniteDimensional K E :=
  Module.finite_of_finrank_pos (h ▸ hd)

set_option maxHeartbeats 700000 in
/-- The input to every scheduled repair has a genuine pole at the
unique boundary of the stage, since its old endpoint divides it. -/
theorem stageRequest_pole (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (o : StageData p S) (a : S.Request) :
    1 < o.infinity.point.valuation (FractionRing S.ring)
      (algebraMap S.ring (FractionRing S.ring) a.val) := by
  let K := FractionRing S.ring
  let v := o.infinity.point.valuation K
  let : Module.Finite (CurveSeed.Ring p) S.ring := S.finite
  have hf : a.val ≠ 0 := by
    intro hz
    apply a.property.2 0
    simp [hz, (Fact.out : p.Prime).ne_zero]
  obtain ⟨z,hz⟩ := a.property.1
  have hz0 : S.endpoint*z ≠ 0 := hz ▸ hf
  have h0 (x : S.ring) (h : x ≠ 0) : v (algebraMap S.ring K x) ≠ 0 :=
    v.ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective S.ring K)).mpr h)
  have hpos : 0 < (v (algebraMap S.ring K a.val)).log := by
    rw [hz, map_mul, map_mul, WithZero.log_mul (h0 _ (left_ne_zero_of_mul hz0))
      (h0 _ (right_ne_zero_of_mul hz0))]
    exact add_pos_of_pos_of_nonneg o.positive (log_nonneg_of_affine o.infinity z
      ((map_ne_zero_iff _ (IsFractionRing.injective S.ring K)).mpr (right_ne_zero_of_mul hz0)))
  exact (WithZero.log_lt_log one_ne_zero (h0 _ hf)).mp (by simpa using hpos)

/-- The normalization field and its unique boundary prime, including
the compatibility of the two affine realizations in the ambient field. -/
def BalancedBranchModel {R A V K Ω B : Type*} [CommRing R] [CommRing A] [CommRing V]
    [CommRing B] [Field K] [Field Ω] [Algebra R A] [Algebra R B]
    [Algebra A K] [Algebra V K] [Algebra K Ω] (f : A) (m n d : ℕ)
    (v : HeightOneSpectrum V) (ι : FactorCover.Ring f m n ≃ₐ[R] B) (jB : B →+* Ω) : Prop :=
  ∃ E : IntermediateField K (AlgebraicClosure K), Algebra.IsSeparable K E ∧
    Module.finrank K E = d ∧
    (letI := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
     ∃ (e : FactorCover.Ring f m n ≃ₐ[A] integralClosure A E) (j : E →ₐ[K] Ω),
       ∀ x, jB (ι x) = j (e x : E)) ∧
    (letI := ((algebraMap K E).comp (algebraMap V K)).toAlgebra
     ∃ w : HeightOneSpectrum (integralClosure V E), w.asIdeal.LiesOver v.asIdeal ∧
       w.asIdeal.ramificationIdx V = d ∧ w.asIdeal.inertiaDeg V = 1 ∧
       ∀ q ∈ v.asIdeal.primesOver (integralClosure V E), q = w.asIdeal)

/-- The actual prime, exponents, affine children and branch field retained
by a scheduled balanced repair. -/
structure BalancedRoundModel (p : ℕ) [Fact p.Prime]
    (S T : Stage (CurveSeed.Ring p) (CommonField p) p) (a : S.Request) where
  auxPrime : ℕ
  prime : auxPrime.Prime
  large : 6 < auxPrime
  affine : let n := BalancedCover.smallExponent p auxPrime
    FactorCover.Ring a.val (p*auxPrime-n) n ≃ₐ[CurveSeed.Ring p] T.ring
  fixes : ∀ r : S.ring, (affine (algebraMap S.ring _ r) : CommonField p) = r
  oldInfinity : OnePole.RationalInfinity (ZMod p) (FractionRing S.ring)
  branch : letI := FractionRing.liftAlgebra S.ring (CommonField p)
    let n := BalancedCover.smallExponent p auxPrime
    BalancedBranchModel (K := FractionRing S.ring) a.val (p*auxPrime-n) n (p*auxPrime)
      oldInfinity.point affine T.ring.val.toRingHom

set_option maxHeartbeats 900000 in
/-- Every request on the scheduled smooth curve can be split in an
embedded successor at an arbitrarily late auxiliary prime. -/
theorem StageData.exists_balanced_round_after (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (o : StageData p S) (a : S.Request) (cutoff : ℕ) :
    ∃ T : Stage (CurveSeed.Ring p) (CommonField p) p, Nonempty (StageData p T) ∧
      S.Split T (a.val : CommonField p) ∧
      ∃ M : BalancedRoundModel p S T a, cutoff ≤ M.auxPrime := by
  let A := S.ring
  let K := FractionRing A
  let k := ZMod p
  let : Module.Finite (CurveSeed.Ring p) A := S.finite
  let : CharP A p := S.ring.val.toRingHom.charP Subtype.val_injective p
  let : CharP K p := IsFractionRing.charP_of_isFractionRing A p
  let : Algebra k A := ZMod.algebra _ _
  let : Algebra.Smooth k A := o.smooth
  let : IsNoetherianRing A := IsNoetherianRing.of_finite (CurveSeed.Ring p) A
  let : Ring.DimensionLEOne A := Ring.DimensionLEOne.of_isIntegral (CurveSeed.Ring p) A
  let : IsIntegrallyClosed A := S.normal
  let : IsDedekindDomain A := {}
  let : Algebra K (CommonField p) := FractionRing.liftAlgebra A _
  have := FractionRing.isScalarTower_liftAlgebra (R := A) (K := CommonField p)
  let : Algebra k K := ((algebraMap (CurveSeed.Ring p) K).comp Polynomial.C).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := CurveSeed.Ring p) (A := K) fun _ => rfl
  have := primeField_tower (p := p) K
  have : Algebra.EssFiniteType k K := CharP.FunctionField.essFiniteType_of_finite_ratFunc k K
  have htr := CharP.FunctionField.trdeg_eq_one_of_finite_ratFunc k K
  obtain ⟨N, hN⟩ := eventually_balanced_successor p S a k htr o.infinity.point
    (stageRequest_pole S o a) o.radical
  obtain ⟨L, hLN, hL⟩ := Nat.exists_infinite_primes (max cutoff (max 7 N))
  let n := BalancedCover.smallExponent p L
  obtain ⟨hc, hh, ht, _⟩ := BalancedCover.smallExponent_spec (Fact.out : p.Prime) hL (by omega)
  change (p*L).Coprime n at hc
  change 2*n < p*L at hh
  change p*L < 3*n at ht
  let m := p*L-n
  have hm : 0 < m := by dsimp [m]; omega
  have hn : 0 < n := by omega
  have hsum : m+n = p*L := by dsimp [m]; omega
  have hd := (Fact.out : p.Prime).coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1
  have hm' : ¬p ∣ m := fun h => hd ((Nat.dvd_add_right h).mp (by rw [hsum]; exact dvd_mul_right p L))
  obtain ⟨E,T,hsep,hdeg,hs,hr,hnorm,hw⟩ := hN L (by omega) hL
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := E) fun _ => rfl
  let : FiniteDimensional K E := finite_of_exact_degree hdeg (Nat.mul_pos (Fact.out : p.Prime).pos hL.pos)
  let : Algebra.IsSeparable K E := hsep
  obtain ⟨_, _, _, hfrac, _⟩ := FactorCover.integralClosure_finiteFlat_degree A K E
  obtain ⟨ι,e,j,heq,hbase⟩ := hnorm
  let : CharP T.ring p := T.ring.val.toRingHom.charP Subtype.val_injective p
  let : Algebra k T.ring := ZMod.algebra _ _
  have hEt := BalancedCover.etale p a.val hm hn hm' (by rw [hsum]; exact dvd_mul_right p L)
  obtain ⟨hsm,β,hβ,hnc⟩ := balanced_point_and_smooth S T a hm hn ι hbase hs.endpoint_eq
    hEt o.zero o.vanishes o.noncritical
  have heT : T.endpoint = Subalgebra.inclusion hs.le S.endpoint := Subtype.ext hs.endpoint_eq
  obtain ⟨Q,hpos⟩ := balanced_boundary_at_fractionfields (L := FractionRing T.ring)
    (Subalgebra.inclusion hs.le) (Subalgebra.inclusion_injective hs.le) o.infinity S.endpoint
    o.positive ι e (fun r => Subtype.ext (hbase r)) (by
      obtain ⟨w,hover,hi,_,_⟩ := hw
      exact ⟨w, hover, hi.trans hdeg.symm⟩)
  let M : BalancedRoundModel p S T a :=
    ⟨L, hL, by omega, ι, hbase, o.infinity, E, hsep, hdeg, ⟨e, j, heq⟩, hw⟩
  refine ⟨T, ⟨⟨hsm,Q,?_,hr,β,hβ,hnc⟩⟩, hs, M, show cutoff ≤ L by omega⟩
  rwa [heT]

/-- A balanced round with a model for the fair schedule to retain. -/
theorem StageData.exists_balanced_round_model (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (o : StageData p S) (a : S.Request) :
    ∃ T : Stage (CurveSeed.Ring p) (CommonField p) p, Nonempty (StageData p T) ∧
      S.Split T (a.val : CommonField p) ∧ Nonempty (BalancedRoundModel p S T a) := by
  obtain ⟨T, d, h, M, _⟩ := o.exists_balanced_round_after S a 0
  exact ⟨T,d,h,⟨M⟩⟩

/-- The affine equivalence over the seed carries the actual children
and fixes every element of the input stage. -/
theorem StageData.exists_balanced_round (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (o : StageData p S) (a : S.Request) :
    ∃ T : Stage (CurveSeed.Ring p) (CommonField p) p, Nonempty (StageData p T) ∧
      S.Split T (a.val : CommonField p) ∧
      ∃ (m n : ℕ) (ι : FactorCover.Ring a.val m n ≃ₐ[CurveSeed.Ring p] T.ring),
        0 < m ∧ 0 < n ∧ (∀ r : S.ring, (ι (algebraMap S.ring _ r) : CommonField p) = r) := by
  obtain ⟨T,d,h,⟨M⟩⟩ := o.exists_balanced_round_model S a
  let n := BalancedCover.smallExponent p M.auxPrime
  obtain ⟨_, h₁, h₂, _⟩ := BalancedCover.smallExponent_spec (Fact.out : p.Prime) M.prime M.large
  change 2*n < p*M.auxPrime at h₁
  change p*M.auxPrime < 3*n at h₂
  exact ⟨T,d,h,_,n,M.affine,by omega,by omega,M.fixes⟩

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
