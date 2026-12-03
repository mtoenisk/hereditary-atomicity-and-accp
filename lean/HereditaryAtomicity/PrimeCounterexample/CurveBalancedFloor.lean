import HereditaryAtomicity.PrimeCounterexample.CurveBalancedIntrinsic
import HereditaryAtomicity.PrimeCounterexample.CurveBalancedModel
import HereditaryAtomicity.PrimeCounterexample.CurveUnionLength

/-! # A balanced round with a preselected intrinsic size floor -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open CharTwoCounterexample IsDedekindDomain FunctionField FunctionField.Chart
open scoped Polynomial WithZero

variable {p : ℕ} [hp : Fact p.Prime]

set_option maxHeartbeats 700000 in
private theorem norm_floor_at_fractionfields {A B K E : Type}
    [CommRing A] [CommRing B] [Field K] [Field E]
    [Algebra (CurveSeed.Ring p) A] [Algebra (CurveSeed.Ring p) B]
    [Algebra (CurveSeed.Ring p) K] [Algebra (CurveSeed.Ring p) E]
    [Algebra A K] [IsFractionRing A K] [Algebra B E] [IsFractionRing B E]
    [IsScalarTower (CurveSeed.Ring p) A K] [IsScalarTower (CurveSeed.Ring p) B E]
    [Algebra (RatFunc (ZMod p)) K] [Algebra (RatFunc (ZMod p)) E]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) K]
    [IsScalarTower (CurveSeed.Ring p) (RatFunc (ZMod p)) E]
    [FunctionField (ZMod p) K] [FunctionField (ZMod p) E]
    [Algebra.IsSeparable (RatFunc (ZMod p)) K] [Algebra.IsSeparable (RatFunc (ZMod p)) E]
    (i : A →ₐ[CurveSeed.Ring p] B) (hi : Function.Injective i)
    (P : OnePole.RationalInfinity (ZMod p) K) (Q : OnePole.RationalInfinity (ZMod p) E)
    {f : A} {L H : ℕ} (hsharp : SharpCurveAt (K := K) P.point f p L H)
    (t : let n := BalancedCover.smallExponent p L
      FactorCover.Ring f (p*L-n) n ≃ₐ[CurveSeed.Ring p] B)
    (hb : ∀ r : A, t (algebraMap A _ r) = i r) (b : B) (hne : b ∉ Set.range i) :
    (((BalancedCover.smallExponent p L : ℚ)*H/(p*L))/Module.finrank (RatFunc (ZMod p)) K) ≤
      OnePole.poleSize (ZMod p) E (algebraMap B E b) := by
  let j := (algebraMap B E).comp i.toRingHom
  have hj : Function.Injective j := (IsFractionRing.injective B E).comp hi
  let g : K →+* E := IsFractionRing.lift hj
  let : Algebra K E := g.toAlgebra
  have hg (a : A) : algebraMap K E (algebraMap A K a) = algebraMap B E (i a) :=
    IsFractionRing.lift_algebraMap hj a
  have : IsScalarTower (CurveSeed.Ring p) K E :=
    IsScalarTower.of_algebraMap_eq (R := CurveSeed.Ring p) (S := K) (A := E) fun c => by
      rw [IsScalarTower.algebraMap_apply (CurveSeed.Ring p) A K, hg, i.commutes,
        ← IsScalarTower.algebraMap_apply (CurveSeed.Ring p) B E]
  have := ratFunc_tower_of_seed p (F := K) (G := E)
  let : Algebra A B := i.toRingHom.toAlgebra
  let : Algebra A E := j.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := E) fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := E) fun a => (hg a).symm
  let tA := AlgEquiv.ofRingEquiv (f := t.toRingEquiv) hb
  let φ := (IsScalarTower.toAlgHom A B E).comp tA.toAlgHom
  have hx : algebraMap B E b ∉ Set.range (algebraMap A E) := by
    rintro ⟨a,ha⟩
    exact hne ⟨a,(IsFractionRing.injective B E) ha⟩
  apply (hsharp.least_poleSize P Q φ).2
  refine ⟨algebraMap B E b, ⟨⟨t.symm b,?_⟩,hx⟩,rfl⟩
  change algebraMap B E (t (t.symm b)) = _
  rw [t.apply_symm_apply]

local instance balancedFloorStageFunctionField (S : Stage (CurveSeed.Ring p) (CommonField p) p) :
    FunctionField (ZMod p) (FractionRing S.ring) := functionField_of_stage p S

/-- A balanced preparation has no new affine element of size at most one
when the old endpoint has size greater than seven. -/
def BalancedFloor (p : ℕ) [Fact p.Prime]
    (S T : Stage (CurveSeed.Ring p) (CommonField p) p) : Prop :=
  7 < S.poleLength.degree S.endpoint →
    ∀ b : T.ring, (b : CommonField p) ∉ S.ring → 1 < T.poleLength.degree b

/-- A prepared element of size at most one already belongs to the old
stage whenever its endpoint retains the scheduled size bound. -/
theorem BalancedFloor.mem_of_size_le_one {S T : Stage (CurveSeed.Ring p) (CommonField p) p}
    (h : BalancedFloor p S T) (he : 7 < S.poleLength.degree S.endpoint)
    (b : T.ring) (hb : T.poleLength.degree b ≤ 1) : (b : CommonField p) ∈ S.ring := by
  by_contra hnew
  exact (not_lt_of_ge hb) (h he b hnew)

private theorem floor_primeField_tower (K : Type*) [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] : IsScalarTower (ZMod p) (RatFunc (ZMod p)) K :=
  IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := RatFunc (ZMod p)) (A := K)
    (Subsingleton.elim _ _)

private theorem positive_field_degree (k K : Type*) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] : (0:ℝ) < Module.finrank k K := by
  exact_mod_cast (Module.finrank_pos (R := k) (M := K))

set_option maxHeartbeats 900000 in
/-- The sharp-order cutoff is imposed before the choice of the auxiliary
prime, along with an arbitrary external lower bound. -/
theorem StageData.exists_balanced_round_floor (S : Stage (CurveSeed.Ring p) (CommonField p) p)
    (o : StageData p S) (a : S.Request) (cutoff : ℕ) :
    ∃ T : Stage (CurveSeed.Ring p) (CommonField p) p, Nonempty (StageData p T) ∧
      S.Split T (a.val : CommonField p) ∧
      (∃ M : BalancedRoundModel p S T a, cutoff ≤ M.auxPrime) ∧ BalancedFloor p S T := by
  let k := ZMod p
  let A := S.ring
  let K := FractionRing A
  let v := o.infinity.point
  let : CharP A p := S.ring.val.toRingHom.charP Subtype.val_injective p
  let : CharP K p := IsFractionRing.charP_of_isFractionRing A p
  let : Algebra k K := ((algebraMap (CurveSeed.Ring p) K).comp Polynomial.C).toAlgebra
  have := floor_primeField_tower (p := p) K
  have : Algebra.EssFiniteType k K := CharP.FunctionField.essFiniteType_of_finite_ratFunc k K
  have htr := CharP.FunctionField.trdeg_eq_one_of_finite_ratFunc k K
  let : Algebra K (CommonField p) := FractionRing.liftAlgebra A _
  have := FractionRing.isScalarTower_liftAlgebra (R := A) (K := CommonField p)
  have hf (b : K) : b^p ≠ algebraMap A K a.val := by
    intro he
    apply a.property.2 (algebraMap K (CommonField p) b)
    rw [← map_pow, he, ← IsScalarTower.algebraMap_apply A K (CommonField p)]
    rfl
  have hpos := stageRequest_pole S o a
  have hl : 0 < (v.valuation K (algebraMap A K a.val)).log := by
    simpa using (WithZero.log_lt_log one_ne_zero (zero_lt_one.trans hpos).ne').mpr hpos
  let H := (v.valuation K (algebraMap A K a.val)).log.toNat
  have hH : (v.valuation K (algebraMap A K a.val)).log = (H:ℤ) := (Int.toNat_of_nonneg hl.le).symm
  let d := Module.finrank (RatFunc k) K
  have hd : (0:ℝ) < d := positive_field_degree (RatFunc k) K
  have haff (x : A) (h : algebraMap A K x ≠ 0) : 0 ≤ (v.valuation K (algebraMap A K x)).log := by
    have hx : x ≠ 0 := fun hz => h (by rw [hz, map_zero])
    have hnon := S.poleLength.nonneg x hx
    rw [S.poleLength_eq_log o.infinity x hx] at hnon
    change 0 ≤ 8 * (((v.valuation K (algebraMap A K x)).log : ℤ):ℝ)/d at hnon
    rw [le_div_iff₀ hd, zero_mul] at hnon
    exact_mod_cast (show (0:ℝ) ≤ ((v.valuation K (algebraMap A K x)).log:ℤ) by linarith)
  obtain ⟨N,hN⟩ := eventually_sharp_curve_order k p htr v a.val haff hf hpos hH
  obtain ⟨T,⟨oT⟩,split,M,hL⟩ := o.exists_balanced_round_after S a (max cutoff N)
  refine ⟨T,⟨oT⟩,split,⟨M,by omega⟩,?_⟩
  intro hlarge b hnew
  have ha : a.val ≠ 0 := fun hz => by simp [hz] at hpos
  have hbound := hlarge.trans_le (request_size_ge_endpoint S a S.poleLength)
  rw [S.poleLength_eq_log o.infinity a.val ha] at hbound
  change (7:ℝ) < 8 * (((v.valuation K (algebraMap A K a.val)).log : ℤ):ℝ)/d at hbound
  rw [hH] at hbound
  have hsize : (3:ℚ) ≤ 8*H/d := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast at hbound ⊢
    linarith
  have hb := M.new_size_gt_one hsize
  have hsharp : SharpCurveAt (K := K) v a.val p M.auxPrime H := hN _ (by omega) M.prime
  have hge := norm_floor_at_fractionfields (p := p) (A := S.ring) (B := T.ring)
    (K := FractionRing S.ring) (E := FractionRing T.ring) (f := a.val)
    (Subalgebra.inclusion split.le) (Subalgebra.inclusion_injective split.le)
    o.infinity oT.infinity hsharp M.affine (fun x => Subtype.ext (M.fixes x)) b (by
      rintro ⟨r,hr⟩
      exact hnew (hr ▸ r.property))
  have heq : (M.n:ℚ)*(8*H/d)/(p*M.auxPrime) = 8*((M.n:ℚ)*H/(p*M.auxPrime)/d) := by ring
  rw [heq] at hb
  change (1:ℝ) < 8*(OnePole.poleSize (ZMod p) (FractionRing T.ring) (algebraMap T.ring _ b) : ℝ)
  have hpole := hb.trans_le (mul_le_mul_of_nonneg_left hge (by norm_num))
  simpa only [Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hpole

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
