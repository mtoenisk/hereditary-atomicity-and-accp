import HereditaryAtomicity.PrimeCounterexample.CurveGeometricRun
import HereditaryAtomicity.PrimeCounterexample.CurveFibreSubring

/-! # The constant-on-fibre test on the scheduled curve

A protected old endpoint zero lifts to a zero of the new endpoint. Its
ratio cannot have the value of any old function there, since the equation
on the nonzero-ratio sheet is irreducible of degree greater than one.
Integrality extends the point to the same domain as the scheduled chain.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation CharTwoCounterexample
open scoped Polynomial WithZero

variable {p : ℕ} [Fact p.Prime]

private theorem ratio_ne_old_at_endpoint {A K ι : Type*} [CommRing A] [Field K]
    [Algebra A K] [Fintype ι] {e : A} {v : Valuation K ℤᵐ⁰} {I : ι ↪ Ideal A}
    {twists : Finset (AlgebraicClosure (ZMod p))ˣ} {r : ℕ}
    (Q : CurveEquation p e v I twists r) (j : ι) (hj : (I j).IsMaximal)
    (φ : A →+* AlgebraicClosure (ZMod p)) (hk : RingHom.ker φ = I j) (he : φ e = 0)
    (β : Q.affine →+* AlgebraicClosure (ZMod p)) (hβ : β.comp (algebraMap A Q.affine) = φ)
    (hx : β (endpoint e 0 Q.lower Q.m Q.n) = 0) (a : A) :
    β (ratio e 0 Q.lower Q.m Q.n) ≠ φ a := by
  classical
  let := hj
  let k := A ⧸ I j
  let : Field k := Ideal.Quotient.field (I j)
  let f : A →+* k := Ideal.Quotient.mk (I j)
  have heq : f e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hk ▸ (show e ∈ RingHom.ker φ from he))
  let g : k[X] := X ^ Q.n + Q.lower.map f
  have hirr : Irreducible g := by
    have hi := Q.irreducible j
    unfold ordinarySpecialization at hi
    split at hi
    next => exact hi
    next hn => exact (hn heq).elim
  have hdeg : g.natDegree = Q.n :=
    ((isMonicOfDegree_X_pow k Q.n).add_right (natDegree_map_le.trans_lt Q.degree_lt)).natDegree_eq
  have hbig : 1 < Q.n := by
    have h8 : 8 ≤ 2 ^ (r+3) := by
      rw [pow_add]
      have hp : 0 < (2:ℕ)^r := by positivity
      simp only [Nat.reducePow]
      omega
    have := (Nat.mul_le_mul_right Q.m h8).trans_lt Q.loss
    have := Q.m_pos
    omega
  intro hy
  apply hirr.not_isRoot_of_natDegree_ne_one (hdeg.trans_ne hbig.ne') (x := f a)
  change g.eval (f a) = 0
  simp only [g, eval_add, eval_pow, eval_X, eval_map_apply, ← map_pow, ← map_add]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← hk]
  let x := endpoint e 0 Q.lower Q.m Q.n
  let y := ratio e 0 Q.lower Q.m Q.n
  have hval : β (Q.lower.aeval y) = (Q.lower.map φ).eval (β y) :=
    map_aeval_eq_aeval_map (ψ := β) (φ := φ) hβ.symm Q.lower y
  have hrel := congrArg β (coordinate_equation e 0 Q.lower Q.m Q.n)
  change β (x^Q.m + y^Q.n + Q.lower.aeval y) = β (algebraMap A Q.affine 0) at hrel
  change φ (a^Q.n + Q.lower.eval a) = 0
  simpa only [map_add, map_pow, show β x = 0 from hx, zero_pow Q.m_pos.ne', zero_add,
    hval, show β y = φ a from hy, eval_map_apply, map_zero] using hrel

private theorem closed_kernel {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (φ : A →ₐ[ZMod p] AlgebraicClosure (ZMod p)) : (RingHom.ker φ.toRingHom).IsMaximal := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) A (AlgebraicClosure (ZMod p)) :=
    IsScalarTower.of_algebraMap_eq (R := ZMod p) (S := A) (A := AlgebraicClosure (ZMod p)) fun c => (φ.commutes c).symm
  have := Algebra.IsIntegral.tower_top (S := A) (T := AlgebraicClosure (ZMod p)) (ZMod p)
  exact Algebra.ker_algebraMap_isMaximal_of_isIntegral A (AlgebraicClosure (ZMod p))

private theorem pow_not_constant_at_point {D Ω : Type*} [CommRing D] [Field Ω]
    [Algebra (ZMod p) D] [Algebra (ZMod p) Ω] [CharP Ω p] (φ : D →+* Ω)
    {x y : D} (hx : φ x = 0) (hy : ∀ c : ZMod p, φ y ≠ algebraMap (ZMod p) Ω c) (h : ℕ) :
    y ^ p^h ∉ CurveFibreSubring.constantOnFibre p x := by
  rintro ⟨_, ⟨c, rfl⟩, v, hv, he⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hpow := congrArg φ he
  rw [map_pow, map_add, map_mul, hx, zero_mul, add_zero] at hpow
  apply hy c
  apply iterateFrobenius_inj Ω p h
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow (algebraMap (ZMod p) Ω), ZMod.pow_card_pow]
  exact hpow.trans ((asPrimeAlgHom φ).commutes c)

set_option maxHeartbeats 800000 in
/-- No Frobenius power of an ordinary ratio is constant along its new endpoint fibre. -/
theorem Run.ratio_pow_not_mem_constantOnFibre (T : Run (fun s : GeometricStage p => s.1))
    [Algebra (ZMod p) T.domain] (i : ℕ) (O : OrdinaryRound p (i+1) (T.prepared i) (T.stage (i+1))) (h : ℕ) :
    (T.ratio i) ^ p^h ∉ CurveFibreSubring.constantOnFibre p (T.endpoint (i+1)) := by
  let s := T.prepared i
  let u := T.stage (i+1)
  let : CharP s.1.ring p := s.1.ring.val.toRingHom.charP Subtype.val_injective p
  let : Algebra (ZMod p) s.1.ring := ZMod.algebra _ _
  let φ := s.2.zero
  let q := RingHom.ker φ.toRingHom
  have hq : q.IsMaximal := closed_kernel φ
  let j : O.protected := ⟨q, O.critical q hq (.inl s.2.vanishes)⟩
  let Q := O.equation
  let x := OrdinaryPresentation.endpoint s.1.endpoint 0 Q.lower Q.m Q.n
  let y := OrdinaryPresentation.ratio s.1.endpoint 0 Q.lower Q.m Q.n
  obtain ⟨β, hβ, hx, _⟩ := (Q.lifts φ.toRingHom s.2.vanishes).2
  have hnot (a : s.1.ring) : β y ≠ φ a := ratio_ne_old_at_endpoint Q j hq φ.toRingHom rfl s.2.vanishes β hβ hx a
  let ψ := β.comp O.model.symm.toRingHom
  let inc := StageUnion.inclusion T.rings (i+1)
  have hint : inc.toRingHom.IsIntegral := RingHom.IsIntegral.tower_top
    (algebraMap (CurveSeed.Ring p) (T.rings (i+1))) inc.toRingHom T.integral.isIntegral
  obtain ⟨z, hz⟩ := exists_extend_geometric_point_of_isIntegral inc.toRingHom
    (Subalgebra.inclusion_injective _) hint ψ
  have evaluates (a : Q.affine) : z (inc (O.model a)) = β a :=
    (RingHom.congr_fun hz (O.model a)).trans (congrArg β (O.model.symm_apply_apply a))
  apply pow_not_constant_at_point z _ _ h
  · change z (inc u.1.endpoint) = 0
    rw [← O.endpoint_eq]
    exact (evaluates x).trans hx
  · intro c hc
    apply hnot (algebraMap (ZMod p) s.1.ring c)
    have hyr : z (T.ratio i) = β y := by
      change z (inc u.1.ratio) = β y
      rw [← O.ratio_eq]
      exact evaluates y
    exact hyr.symm.trans (hc.trans (φ.commutes c).symm)

/-- The manuscript's first-ratio test on the very domain of the scheduled chain. -/
theorem Run.first_ratio_pow_not_mem (T : Run (fun s : GeometricStage p => s.1))
    [Algebra (ZMod p) T.domain] (O : OrdinaryRound p 1 (T.prepared 0) (T.stage 1)) (h : ℕ) :
    (T.ratio 0) ^ p^h ∉ CurveFibreSubring.constantOnFibre p (T.endpoint 1) :=
  T.ratio_pow_not_mem_constantOnFibre 0 O h

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
