import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkPoint
import HereditaryAtomicity.PrimeCounterexample.NonnormalRequestPreparation

/-! # Finite normalized geometry for the marked ordinary stage -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial OrdinaryPresentation
open scoped Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [CharP Ω p] [PerfectRing Ω p]
    [Algebra (ZMod p) Ω] [Algebra (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω]
local notation "k" => ZMod p

/-- Stage facts retained by the finite protected ordinary step. The old and
postordinary normalizations may be incomparable with the raw union. -/
structure ChainStalkRound (D : Subalgebra (ZMod p) Ω) (z : D) (y : ℕ → D) (i : ℕ) where
  old : IntermediateField (ZMod p) Ω
  post : IntermediateField (ZMod p) Ω
  pure : old.comap (constantFixingFrobenius p (i+1) (fun c => ZMod.pow_card_pow c)) ≤ post
  earlier : ∀ j < i, (y j : Ω) ∈ normalizedInField old
  terminal : (y i : Ω) ∈ normalizedInField post
  seed : (z : Ω) ∈ normalizedInField post
  smooth : Algebra.Smooth (ZMod p) (normalizedInField post)
  dedekind : IsDedekindDomain (normalizedInField post)
  raw : Subalgebra (ZMod p)[X] Ω
  raw_le : raw.toSubring ≤ D.toSubring
  seed_raw : (z : Ω) ∈ raw
  raw_regular : ∀ M : MaximalSpectrum raw, (⟨z,seed_raw⟩ : raw) ∈ M.asIdeal →
    (normalizedInField post).toSubring ≤ (LocalSubring.ofPrime raw.toSubring M.asIdeal).toSubring
  tangent : ∀ β : normalizedInField post →ₐ[ZMod p] AlgebraicClosure (ZMod p),
    β ⟨z,seed⟩=0 → β ⟨y i,terminal⟩≠0 → ¬ CriticalAt β ⟨y i,terminal⟩

/-- A finite normalized-over-raw stalk bound remains valid in the raw
union, using contraction of its maximal ideal along the integral inclusion. -/
theorem normalized_le_union_stalk_of_raw {K : Type*} [Field K] (O B D : Subring K) (h : O ≤ D)
    (hint : (Subring.inclusion h).IsIntegral) (z : O)
    (sat : ∀ M : MaximalSpectrum O, z ∈ M.asIdeal → B ≤ (LocalSubring.ofPrime O M.asIdeal).toSubring)
    (Q : MaximalSpectrum D) (hz : Subring.inclusion h z ∈ Q.asIdeal) :
    B ≤ (LocalSubring.ofPrime D Q.asIdeal).toSubring := by
  let q := Q.asIdeal.comap (Subring.inclusion h)
  let m : MaximalSpectrum O := ⟨q,Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hint Q.asIdeal⟩
  exact (sat m hz).trans (stalk_le_stalk_comap O D h Q.asIdeal)

/-- Since the original seed already makes each union element integral,
every intermediate raw affine stage has integral inclusion in the union. -/
theorem integral_raw_to_union {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (O : Subalgebra R K) (D : Subring K) (h : O.toSubring ≤ D)
    (hint : ∀ x : D, IsIntegral R (x : K)) : (Subring.inclusion h).IsIntegral := by
  let : Algebra O D := (Subring.inclusion h).toAlgebra
  have : IsScalarTower O D K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change (algebraMap O D).IsIntegral
  apply algebraMap_isIntegral_iff.mpr
  refine ⟨fun x => ?_⟩
  have htop : IsIntegral O (x : K) := (hint x).tower_top
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom O D K) Subtype.val_injective).mp htop

/-- The normalized ordinary equation keeps the zero-ratio and zero-endpoint
sheets disjoint at every prime, including primes above an earlier exit. -/
theorem endpoint_avoids_zero_ratio {C : Type*} [CommRing C] (Q : Ideal C) [Q.IsPrime]
    (x y : C) (F : Polynomial C) {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (hF : F.coeff 0=1) (rel : x^m+y^n+F.eval y=0) (hy : y∈Q) : x∉Q := by
  intro hx
  let π := Ideal.Quotient.mk Q
  have hx' : π x=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hy' : π y=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hh := congrArg π rel
  rw [map_add,map_add,map_pow,map_pow,hx',hy',zero_pow hm.ne',zero_pow hn.ne',
    zero_add,zero_add,← Polynomial.eval_map_apply,hy',← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,hF,map_one,map_zero] at hh
  exact one_ne_zero hh

omit [PerfectRing Ω p] [Algebra (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω] in
/-- Every subring of a characteristic-p field contains all its prime
constants, so removing the scalar of a block is an operation inside it. -/
theorem prime_constant_mem (S : Subring Ω) (c : k) : algebraMap k Ω c ∈ S := by
  let : CharP S p := S.subtype.charP Subtype.val_injective p
  let : Algebra k S := ZMod.algebra _ _
  have h : S.subtype.comp (algebraMap k S) = algebraMap k Ω := Subsingleton.elim _ _
  exact (RingHom.congr_fun h c) ▸ (algebraMap k S c).property

omit [CharP Ω p] [PerfectRing Ω p] in
/-- Exhaustion of the raw union and monotonicity of its finite fields put
every prescribed function in all sufficiently late old normalizations. -/
theorem eventually_mem_old_normalization (D : Subalgebra (ZMod p) Ω) (old : ℕ → IntermediateField k Ω)
    (mon : Monotone old) (fields : ∀ x : D, ∃ i, (x : Ω) ∈ old i)
    (integral : ∀ a : D, IsIntegral k[X] (a : Ω)) (x : D) :
    ∃ c, ∀ i ≥ c, (x : Ω) ∈ normalizedInField (old i) := by
  obtain ⟨c,hc⟩ := fields x
  exact ⟨c,fun _ hi => ⟨mon hi hc,integral x⟩⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
