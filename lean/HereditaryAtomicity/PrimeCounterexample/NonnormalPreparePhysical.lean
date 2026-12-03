import HereditaryAtomicity.PrimeCounterexample.NonnormalBatchRows
import HereditaryAtomicity.PrimeCounterexample.NonnormalRequestPreparation

/-! # Preparing an eligible physical request from the marked ordinary ratio -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField OrdinaryPresentation IsDedekindDomain
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Algebra (ZMod p) C] [Field Ω] [CharP Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]
attribute [local instance] Polynomial.algebra

/-- A root in the old arithmetic normalization has the same translated
endpoint zeros in the geometric normalization, including at nonrational
closed points. The strict pole firing test can be computed on the old
endpoint; extracting its prescribed root changes the pole by exactly r. -/
theorem eligible_of_marked_block [IsScalarTower (ZMod p)[X] C[X] Ω] (S : PhysicalStage p C Ω)
    {i : ℕ} (r : RawRequest i) (e h : S.raw) (he : e≠0)
    (A : Subalgebra (ZMod p)[X] S.fields.arithmetic) [IsFractionRing A S.fields.arithmetic]
    [IsDedekindDomain A] [Algebra (ZMod p) A] [Algebra.Smooth (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    [Algebra.IsIntegral (ZMod p)[X] A] (raw : S.raw≤A)
    (z : A) (hz : z≠0) (hez : Subalgebra.inclusion raw e ∣ z) (y : ℕ → A)
    (hh : Subalgebra.inclusion raw h=r.block y)
    (eroot : ∃ x : A,x^(p*r.rootPower p)=Subalgebra.inclusion raw e)
    (yroot : ∀ j < i,∃ x : A,x^(p*r.rootPower p)=y j)
    (β : A →ₐ[(ZMod p)] AlgebraicClosure (ZMod p)) (hv : β (r.block y)≠0) (hy : ¬CriticalAt β (y i))
    (hfire : 6<(r.power:ℚ)*(S.scale*(S.boundary (Subfield.inclusion S.fields.contains e)).log)/
      (r.rootPower p:ℚ)) :
    ∃ a : PreparedFiring S r,a.endpoint=e ∧ a.block=h := by
  let K := S.fields.arithmetic
  let F := S.fields.geometric
  let B := integralClosure C[X] F
  let j := Subfield.inclusion S.fields.contains
  let : Algebra K F := j.toAlgebra
  let : Algebra.IsSeparable K F := S.fields.separable
  let : CharP K p := (algebraMap K Ω).charP (algebraMap K Ω).injective p
  let : CharP F p := (algebraMap F Ω).charP (algebraMap F Ω).injective p
  let : CharP A p := A.val.toRingHom.charP Subtype.val_injective p
  have he' : Subalgebra.inclusion raw e≠0 :=
    (map_ne_zero_iff _ (Subalgebra.inclusion_injective raw)).mpr he
  obtain ⟨t,g,H,s,hs,ht,hg,hsep,ht₀,hH,hzeros,_⟩ := r.exists_prepared_parameters (K := K) p
    (Subalgebra.inclusion raw e) z he' hez y eroot yroot β hv hy
  let ι : A →+* F := j.comp A.val.toRingHom
  have ints (a : A) : IsIntegral C[X] (ι a) := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom C[X] F Ω) Subtype.val_injective).mp
    exact ((Algebra.IsIntegral.isIntegral (R := (ZMod p)[X]) a).map ((IsScalarTower.toAlgHom (ZMod p)[X] K Ω).comp A.val)).tower_top
  let J : A →+* B := ι.codRestrict B ints
  have inj : Function.Injective J := fun _ _ eq =>
    Subtype.ext (j.injective (congrArg Subtype.val eq))
  have hsize : (r.rootPower p:ℤ)*(S.boundary (J t)).log=
      (r.power:ℤ)*(S.boundary (j e)).log := by
    have h := congrArg (fun z : A => (S.boundary (ι z)).log) ht
    change (r.rootPower p:ℤ)*(S.boundary (ι t)).log=(r.power:ℤ)*(S.boundary (ι (Subalgebra.inclusion raw e))).log
    simpa only [map_pow,WithZero.log_pow,Int.nsmul_eq_mul] using h
  let a : PreparedFiring S r := {
    endpoint := e, block := h, endpoint_ne := he, t := t, g := g, s := s, s_pos := hs
    endpoint_power := congrArg Subtype.val ht
    block_power := congrArg Subtype.val (hg.trans hh.symm)
    separating := nonpower_after_separable_extension (L := F) p hsep
    T := J t, H := J H, z := J z
    nonzero_T := (map_ne_zero_iff J inj).mpr ht₀
    nonzero_z := (map_ne_zero_iff J inj).mpr hz
    T_eq := rfl
    H_eq := by rw [hH]; rfl
    zeros := by
      intro Q hQ _ hT
      let P : HeightOneSpectrum A := ⟨Q.comap J,Ideal.comap_isPrime J Q,
        fun Eq => ht₀ (show t ∈ (⊥ : Ideal A) from Eq ▸ hT)⟩
      obtain ⟨zQ,HQ⟩ := hzeros P hT
      exact ⟨zQ,by simpa only [map_sub,map_one] using (show J (H-1) ∈ Q from HQ)⟩
    fires := by
      have hq : 0<(r.rootPower p:ℚ) := by
        exact_mod_cast (pow_pos (Fact.out : p.Prime).pos (padicValNat p (r.exponent i)))
      apply hfire.trans_le
      apply (div_le_iff₀ hq).mpr
      have heq : (r.rootPower p:ℚ)*(S.boundary (J t)).log=
          (r.power:ℚ)*(S.boundary (j e)).log := by exact_mod_cast hsize
      linarith [congrArg (S.scale * ·) heq] }
  exact ⟨a,rfl,rfl⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
