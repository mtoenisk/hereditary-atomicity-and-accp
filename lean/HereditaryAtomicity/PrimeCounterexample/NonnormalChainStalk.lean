import HereditaryAtomicity.PrimeCounterexample.NonnormalChainStalkRound

/-! # Marked stalks of arbitrary strict-chain subrings -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Factorization Polynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [CharP Ω p] [PerfectRing Ω p]
    [Algebra (ZMod p) Ω] [Algebra (ZMod p)[X] Ω] [IsScalarTower (ZMod p) (ZMod p)[X] Ω]
local notation "k" => ZMod p

/-- Once the supports avoid a prime, the entire block avoids it, including
the algebraic scalar and all of the terminal multiplicity. -/
private theorem block_notMem {K D : Type*} [Field K] [CommRing D] [Algebra K D]
    (Q : Ideal D) [Q.IsPrime] {R : ℕ} (b : BoundedRatioBlock K R) (y : ℕ → D)
    (avoid : ∀ j ∈ b.support, y j ∉ Q) : b.value y ∉ Q := by
  intro h
  change algebraMap K D b.scalar * (∏ j ∈ b.support, y j^b.exponent j) ∈ Q at h
  rcases (inferInstance : Q.IsPrime).mem_or_mem h with u | prod
  · exact (inferInstance : Q.IsPrime).ne_top
      (Q.eq_top_of_isUnit_mem u ((isUnit_iff_ne_zero.mpr b.scalar_ne).map (algebraMap K D)))
  · obtain ⟨j,hj,hp⟩ := Ideal.IsPrime.prod_mem_iff.mp prod
    exact avoid j hj ((inferInstance : Q.IsPrime).mem_of_pow_mem _ hp)

variable (D : Subalgebra (ZMod p) Ω) [CharP D p]

omit [CharP D p] in
/-- At a fixed prime of the union, a strict chain supplies arbitrarily
late returned blocks nonvanishing at that prime. For each old function,
one such block recovers its entire normalized power-field stage. -/
theorem union_le_chain_stalk (e y : ℕ → D) (hz : e 0≠0) (prod : ∀ i, e (i+1)*y i=e i)
    (integral : ∀ a : D, IsIntegral k[X] (a : Ω))
    (geometry : ∀ i, ChainStalkRound D (e 0) y i)
    (exhausts : ∀ x : D, ∃ c, ∀ i ≥ c, (x : Ω) ∈ normalizedInField (geometry i).old)
    (S : Subring Ω) (hSD : S ≤ D.toSubring) (returns : ∀ x : D, ∃ n : ℕ, (x : Ω)^(p^n) ∈ S)
    (Q : MaximalSpectrum D) (seed : e 0 ∈ Q.asIdeal)
    (sheets : ∀ i, y i ∈ Q.asIdeal → e (i+1) ∉ Q.asIdeal)
    (M : MaximalSpectrum S) (hover : M.asIdeal=Q.asIdeal.comap (Subring.inclusion hSD))
    {R : ℕ} (b : ℕ → BoundedRatioBlock (ZMod p) R) (ord : BoundedRatioBlock.Ordered b)
    (members : ∀ j, (((b j).value y : D) : Ω) ∈ S) : D.toSubring ≤ (LocalSubring.ofPrime S M.asIdeal).toSubring := by
  classical
  obtain ⟨t,ht⟩ := late_blocks_avoid_prime Q.asIdeal e y prod sheets b ord
  have increasing : StrictMono (fun j => blockTerminal (b j)) :=
    fun a b' hab => ord a b' hab _ ((b a).support.max'_mem _) _ ((b b').support.max'_mem _)
  intro x hx
  obtain ⟨c,hc⟩ := exhausts (⟨x,hx⟩ : D)
  let j := c+t+R+1
  let i := blockTerminal (b j)
  have hij : j ≤ i := increasing.id_le j
  have hci : c ≤ i := by dsimp [j] at hij; omega
  have hin : 0 < i := by dsimp [j] at hij; omega
  have bounds := ht j (show t ≤ j by dsimp [j]; omega)
  obtain ⟨r,_,_,_,_,_,eq⟩ := exists_request_for_block (b j) y (N := 0) (k₀ := 1) (d := 1)
    hin (by decide) hin (by decide) hin (by dsimp [j] at hij; omega)
  have eqΩ : (((b j).value y : D) : Ω) = algebraMap k Ω (b j).scalar * ((r.block y : D) : Ω) := by
    exact congrArg Subtype.val eq
  have hb : ((r.block y : D) : Ω) ∈ S := by
    have hm := S.mul_mem (prime_constant_mem S ((b j).scalar)⁻¹) (members j)
    rw [eqΩ,← mul_assoc,← map_mul,inv_mul_cancel₀ (b j).scalar_ne,map_one,one_mul] at hm
    exact hm
  have avoid : r.block y ∉ Q.asIdeal := fun h =>
    block_notMem Q.asIdeal (b j) y bounds (eq ▸ Q.asIdeal.mul_mem_left _ h)
  exact (geometry i).mem_chain_stalk r integral S hSD returns M Q hover seed hz hb avoid
    (bounds i ((b j).support.max'_mem _)) x (hc i hci)

/-- This is the marked-stalk condition of the raw tuple-cover theorem.
It holds for every maximal ideal containing any returned endpoint power in
an arbitrary subring admitting a strict chain. -/
theorem unionStalk_of_strict_chain (e y : ℕ → D) (hz : e 0≠0) (prod : ∀ i, e (i+1)*y i=e i)
    (integral : ∀ a : D, IsIntegral k[X] (a : Ω))
    (geometry : ∀ i, ChainStalkRound D (e 0) y i)
    (exhausts : ∀ x : D, ∃ c, ∀ i ≥ c, (x : Ω) ∈ normalizedInField (geometry i).old)
    (sheets : ∀ (Q : MaximalSpectrum D) i, y i ∈ Q.asIdeal → e (i+1) ∉ Q.asIdeal)
    (L : NonnegativeAdditiveLength D) (positive : ∀ i, 0 < L.degree (y i))
    (hconst : ∀ x : D, x≠0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (S : Subring Ω) (hSD : S ≤ D.toSubring) (f : S) (chain : HasStrictPrincipalIdealChainAt f)
    (small : HasSmallBlockDivisors L (ZMod p) y (⟨f,hSD f.property⟩ : D))
    (returns : ∀ x : D, ∃ d : ℕ, (x : Ω)^(p^d) ∈ S)
    (N n : ℕ) (hn : (e N : Ω)^n ∈ S) (M : MaximalSpectrum S)
    (hm : (⟨(e N : Ω)^n,hn⟩ : S) ∈ M.asIdeal) : D.toSubring ≤ (LocalSubring.ofPrime S M.asIdeal).toSubring := by
  obtain ⟨Q,hover⟩ := exists_prime_over_returned_subring p S D.toSubring hSD returns M
  have hq : (e N)^n ∈ Q.asIdeal := (show M.asIdeal ≤ Q.asIdeal.comap (Subring.inclusion hSD) from hover.le) hm
  have seed : e 0 ∈ Q.asIdeal := by
    have divs (i : ℕ) : e i ∣ e 0 := by
      induction i with
      | zero => exact dvd_rfl
      | succ i ih => exact Dvd.dvd.trans ⟨y i,(prod i).symm⟩ ih
    exact Q.asIdeal.mem_of_dvd (divs N) ((inferInstance : Q.asIdeal.IsPrime).mem_of_pow_mem _ hq)
  let T := S.comap D.val.toRingHom
  let η := insideEquiv D S hSD
  obtain ⟨R,b,ord,H⟩ := exists_ordered_dividing_blocks («k» := k) p T (η f) (strictChain_inside hSD chain)
    L y positive hconst small
  exact union_le_chain_stalk D e y hz prod integral geometry exhausts S hSD returns Q seed (sheets Q) M hover
    b ord (fun j => (H j).1)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
