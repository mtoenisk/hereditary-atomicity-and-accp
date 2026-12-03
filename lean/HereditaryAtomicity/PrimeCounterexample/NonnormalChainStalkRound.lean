import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkGeometry
import HereditaryAtomicity.PrimeCounterexample.NonnormalLocalizedReturn

/-! # Recovering old functions at one nonvanishing terminal block -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation
open scoped Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [CharP Ω p] [PerfectRing Ω p]
    [Algebra (ZMod p) Ω] [Algebra (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω]
local notation "k" => ZMod p

variable {D : Subalgebra (ZMod p) Ω} {z : D} {y : ℕ → D} {i : ℕ}

/-- A returned block avoiding the specific lifted prime detects its terminal
jet there. The Frobenius embedding sends this jet's root to the unscaled
block in S, and sends a root of the prescribed old x to x itself. -/
theorem ChainStalkRound.mem_chain_stalk (W : ChainStalkRound D z y i) (r : RawRequest i)
    (integral : ∀ a : D, IsIntegral k[X] (a : Ω))
    (S : Subring Ω) (hSD : S ≤ D.toSubring)
    (returns : ∀ x : D, ∃ n : ℕ, (x : Ω)^(p^n) ∈ S)
    (M : MaximalSpectrum S) (Q : MaximalSpectrum D)
    (hover : M.asIdeal=Q.asIdeal.comap (Subring.inclusion hSD))
    (hz : z ∈ Q.asIdeal) (hnz : z≠0)
    (hblock : ((r.block y : D) : Ω) ∈ S) (avoid : r.block y ∉ Q.asIdeal)
    (hy : y i ∉ Q.asIdeal) (x : Ω) (hx : x ∈ normalizedInField W.old) :
    x ∈ (LocalSubring.ofPrime S M.asIdeal).toSubring := by
  classical
  let A := normalizedInField W.post
  let : Algebra.Smooth k A := W.smooth
  let : IsDedekindDomain A := W.dedekind
  let : CharP A p := A.val.toRingHom.charP Subtype.val_injective p
  have reg := normalized_le_union_stalk_of_raw W.raw.toSubring (normalizedInField W.post).toSubring
    D.toSubring W.raw_le (integral_raw_to_union W.raw D.toSubring W.raw_le integral)
    ⟨z,W.seed_raw⟩ W.raw_regular Q hz
  obtain ⟨β,center⟩ := geometric_point_at_chain_prime D.toSubring Q.asIdeal A reg z hz hnz W.seed
  have roots (j : ℕ) (hj : j < i) := r.root_in_later_normalization p W.old W.post
    (fun c => ZMod.pow_card_pow c) W.pure (y j) (W.earlier j hj)
  have mem (j : ℕ) (hj : j ≤ i) : (y j : Ω) ∈ A := by
    rcases lt_or_eq_of_le hj with hh|rfl
    · obtain ⟨t,ht⟩ := roots j hh
      exact ht ▸ A.pow_mem t.property _
    · exact W.terminal
  let ys (j : ℕ) : A := if hj : j ≤ i then ⟨y j,mem j hj⟩ else 1
  have yscoe (j : ℕ) (hj : j ≤ i) : (ys j : Ω) = y j := by simp only [ys,dite_eq_left hj]
  have coeBlock : ((r.block ys : A) : Ω) = ((r.block y : D) : Ω) := by
    change A.val (r.block ys) = D.val (r.block y)
    simp only [RawRequest.block,map_prod,map_pow]
    refine Finset.prod_congr rfl fun j hj => ?_
    exact congrArg (·^r.exponent j) (yscoe j (by simpa using Finset.mem_range.mp hj))
  have hv := (center_iff_mem D.toSubring Q.asIdeal A reg β center (r.block ys) (r.block y) coeBlock).not.mpr avoid
  have ht := center_iff_mem D.toSubring Q.asIdeal A reg β center ⟨y i,W.terminal⟩ (y i) rfl
  have hmarked := (center_iff_mem D.toSubring Q.asIdeal A reg β center ⟨z,W.seed⟩ z rfl).mpr hz
  have jet : ¬ CriticalAt β (ys i) := by
    rw [show ys i=⟨y i,W.terminal⟩ from Subtype.ext (yscoe i le_rfl)]
    exact W.tangent β hmarked (ht.not.mpr hy)
  obtain ⟨g,hg,jetg⟩ := r.noncritical_terminal_root p ys β (fun j hj => by
    obtain ⟨t,ht⟩ := roots j hj
    exact ⟨t,Subtype.ext (ht.trans (yscoe j hj.le).symm)⟩) hv jet
  let d := padicValNat p (r.exponent i)
  let φ : A →ₐ[k] Ω := (constantFixingFrobenius p d (fun c => ZMod.pow_card_pow c)).comp A.val
  have powφ (b : A) : φ b = (b : Ω)^(p^d) := rfl
  have gb : φ g = ((r.block y : D) : Ω) := (congrArg Subtype.val hg).trans coeBlock
  let q := RingHom.ker β.toRingHom
  have : q.IsMaximal := by
    let := β.toRingHom.toAlgebra
    let : IsScalarTower k A (AlgebraicClosure k) := IsScalarTower.of_algebraMap_eq' β.comp_algebraMap.symm
    let := Algebra.IsIntegral.tower_top (S := A) (T := AlgebraicClosure k) k
    exact Algebra.ker_algebraMap_isMaximal_of_isIntegral A (AlgebraicClosure k)
  let : Field (A ⧸ q) := Ideal.Quotient.field q
  let : Module.Finite k (A ⧸ q) := finite_of_finite_type_of_isJacobsonRing k _
  let : Finite (A ⧸ q) := Module.finite_of_finite k
  have qne : q≠⊥ := by
    intro h
    have memq : (⟨z,W.seed⟩ : A)∈q := hmarked
    rw [h,Ideal.mem_bot] at memq
    exact hnz (Subtype.ext (congrArg A.val memq))
  let : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A qne _
  have powReg (b : A) : φ b ∈ (LocalSubring.ofPrime D.toSubring Q.asIdeal).toSubring := by
    rw [powφ]
    exact Subring.pow_mem _ (reg b.property) _
  have powerCenter (b : A)
      (hb : (⟨φ b,powReg b⟩ : (LocalSubring.ofPrime D.toSubring Q.asIdeal).toSubring) ∈
        IsLocalRing.maximalIdeal _) : β b=0 := by
    apply (center b).mpr
    let T := (LocalSubring.ofPrime D.toSubring Q.asIdeal).toSubring
    exact (inferInstance : (IsLocalRing.maximalIdeal T).IsPrime).mem_of_pow_mem (p^d) hb
  have all := normalized_block_stage_in_chain_stalk p S D.toSubring hSD
    (fun v hv => returns ⟨v,hv⟩) Q.asIdeal M.asIdeal hover φ (fun a b h => Subtype.ext
      (iterateFrobenius_inj Ω p d h)) β g (by rw [gb]; exact hblock) jetg
    (prime_constant_mem S) powReg powerCenter
  obtain ⟨t,ht⟩ := r.root_in_later_normalization p W.old W.post (fun c => ZMod.pow_card_pow c) W.pure x hx
  have he : φ (t^p) = x := by
    rw [powφ,Subalgebra.coe_pow,← pow_mul]
    exact ht
  exact he ▸ all (t^p)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
