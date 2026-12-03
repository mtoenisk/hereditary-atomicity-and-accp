import HereditaryAtomicity.PrimeCounterexample.NonnormalRawCoverSheets

/-! # Actual common-divisor cover rows and their minimizing residuals -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Factorization IsDedekindDomain Polynomial
open scoped Polynomial WithZero

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k[X] Ω]
    [IsScalarTower k k[X] Ω] (D : Subalgebra k Ω) (p : ℕ) [Fact p.Prime]
    [CharP Ω p] [CharP D p] [Algebra (ZMod p) D] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]

/-- The selected roots satisfy the two equations before taking the terminal
Frobenius power. Only their powered coordinates need belong to the raw order. -/
structure ChosenRootRow {K : Type*} [Field K] (p : ℕ) (order : Subring K) (endpoint block : K)
    {i : ℕ} (request : RawRequest i) where
  X : K
  Y : K
  T : K
  g : K
  s : ℕ
  m : ℕ
  n : ℕ
  endpoint_root : T ^ request.rootPower p = endpoint ^ request.power
  block_root : g ^ request.rootPower p = block
  product : X*Y = T
  relation : X^m+Y^n = 1+g^(p^s)-g
  X_mem : X ^ request.rootPower p ∈ order
  Y_mem : Y ^ request.rootPower p ∈ order
  prime_degree : (m+n).Prime
  large_degree : p < m+n
  n_pos : 0 < n
  return_dvd : p^request.returnDepth ∣ n

omit [CharP Ω p] in
/-- The scheduled stage is chosen after the order-minimizing entry and the
return depth. The union supplies cofactors, while valuation data are all taken
on its numbered finite normalizations. -/
theorem exists_common_firing_of_normalized_sheets {κ : Type*} (S : Subring Ω) (hS : S ≤ D.toSubring)
    (F : Finset S) (hF : F.Nonempty) (hchain : ∀ f ∈ F, HasStrictPrincipalIdealChainAt f)
    (P : Set κ) (hP : P.Nonempty) (ord : S → κ → ℕ) (z : κ → ℕ) (hz : ∀ v ∈ P, 0 < z v)
    (e : D) (N : ℕ) (L : NonnegativeAdditiveLength D) (y : ℕ → D)
    (hy : ∀ i, 0 < L.degree (y i)) (size : ℚ) (hsize : 7 < size)
    (hInt : ∀ c : D, IsIntegral k[X] (c : Ω))
    (hconst : ∀ x : D, x ≠ 0 → L.degree x=0 → IsIntegral (ZMod p) x)
    (small : ∀ f ∈ F, HasSmallBlockDivisors L k y (⟨f,hS f.property⟩ : D))
    (returns : ∀ x : D, ∃ d : ℕ, (x : Ω)^(p^d) ∈ S)
    (stages : ℕ → IntermediateField k Ω)
    (lifts : ∀ f ∈ F, ∀ v ∈ P, ∃ cut, ∀ i ≥ cut,
      ∃ j, NormalizedPairOrders (stages j) (y i) f (z v) (ord f v)) :
    ∃ power : ℕ, (∀ f ∈ F, ∀ v ∈ P, power*z v ≤ ord f v) ∧
      ∃ f ∈ F, ∃ v ∈ P, ord f v-power*z v < z v ∧
        ∃ d : ℕ, 0 < d ∧ ((e : Ω)^power)^(p^d) ∈ S ∧
          ∀ cut, ∃ i ≥ cut, ∃ r ∈ finiteRequests i, r.old=N ∧ r.power=power ∧
            r.returnDepth=d ∧ ((r.block y : D) : Ω) ∈ S ∧ r.rootPower p ≤ power ∧
            6 < (power : ℚ)*size/(r.rootPower p : ℚ) := by
  classical
  let T := S.comap D.val.toRingHom
  let η := insideEquiv D S hS
  let E := F.map η.toEmbedding
  have inverse (x : S) : η.symm (η.toEmbedding x) = x := η.symm_apply_apply x
  have chains (x : T) (hx : x ∈ E) : HasStrictPrincipalIdealChainAt x := by
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hx
    exact strictChain_inside hS (hchain f hf)
  have blocks (x : T) (hx : x ∈ E) : HasSmallBlockDivisors L k y (x : D) := by
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hx
    exact small f hf
  obtain ⟨q,all,f,hf,v,hv,least,d,hd,hpow,ready⟩ := exists_common_firing_stage p T E
    hF.map chains P hP (fun x => ord (η.symm x)) z hz e N L y hy size hsize
    hconst blocks (fun x => returns x) (by
      intro x hx v hv R b ordered divides
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨cut,hcut⟩ := lifts f hf v hv
      have increasing : StrictMono (fun j => blockTerminal (b j)) :=
        fun a b' hab => ordered a b' hab _ ((b a).support.max'_mem _) _ ((b b').support.max'_mem _)
      refine ⟨cut,fun j hj => ?_⟩
      obtain ⟨ix,H⟩ := hcut _ (hj.trans (increasing.id_le j))
      have bound := terminal_bound_of_pair_orders D hInt y (b j) (divides j) (z v) (ord f v) H
      exact ⟨1,by decide,by simpa only [one_mul,inverse] using bound⟩)
  obtain ⟨f₀,h₀,rfl⟩ := Finset.mem_map.mp hf
  exact ⟨q,fun x hx u hu => by simpa only [inverse] using all (η.toEmbedding x) (Finset.mem_map.mpr ⟨x,hx,rfl⟩) u hu,
    f₀,h₀,v,hv,by simpa only [one_mul,inverse] using least 1 (by decide),d,hd,hpow,ready⟩

/-- The two prolonged sheets concern the same chosen coordinate. At the
first it has order zero, at the second it has the full endpoint order. -/
def RootRowSheets {κ : Type*} {S : Subring Ω} (F : Finset S) (P : Set κ)
    (ord : S → κ → ℕ) (z : κ → ℕ) (stages : ℕ → IntermediateField k Ω)
    (y : ℕ → Ω) (time : ℕ) (B : Ω) (power : ℕ) : Prop :=
  ∀ v ∈ P, (∃ cut ≥ time, ∀ i ≥ cut, ∃ j ≥ time,
    NormalizedPairOrders (stages j) (y i) B (z v) 0) ∧
    ∀ f ∈ F, ∃ cut ≥ time, ∀ i ≥ cut, ∃ j ≥ time,
      NormalizedCoverOrders (stages j) (y i) (f : Ω) B (z v) (ord f v) power

/-- On a prolongation of the sheet where the complementary coordinate is a
unit, the cover identity supplies the entire scaled order of the chosen factor. -/
theorem coverOrders_of_complement_unit {E : IntermediateField k Ω} {t f e b c : Ω}
    {seed ord power r : ℕ} (ht : t ∈ normalizedInField E) (hf : f ∈ normalizedInField E)
    (he : e ∈ normalizedInField E) (hb : b ∈ normalizedInField E) (hc : c ∈ normalizedInField E)
    (v : Valuation (normalizedInField E) ℤᵐ⁰) (hr : 0 < r) (hreg : ∀ a, v a ≤ 1)
    (vt : v ⟨t,ht⟩ = WithZero.exp (-(r*seed : ℕ) : ℤ))
    (vf : v ⟨f,hf⟩ = WithZero.exp (-(r*ord : ℕ) : ℤ))
    (ve : v ⟨e,he⟩ = WithZero.exp (-(r*seed : ℕ) : ℤ))
    (vc : v ⟨c,hc⟩ = 1) (prod : b*c=e^power) : NormalizedCoverOrders E t f b seed ord power := by
  have hh : (⟨b,hb⟩ : normalizedInField E) * ⟨c,hc⟩ = ⟨e,he⟩^power := Subtype.ext prod
  have val := congrArg v hh
  rw [map_mul,map_pow,vc,mul_one,ve,← WithZero.exp_nsmul,Int.nsmul_eq_mul] at val
  refine ⟨ht,hf,hb,v,r,hr,hreg,vt,vf, val.trans ?_⟩
  congr 1
  push_cast
  ring

/-- The affine orders on the initial normalization are the actual prime
multiplicities of the principal ideal. -/
def localMultiplicity {B : Type*} [CommRing B] [IsDedekindDomain B]
    (v : HeightOneSpectrum B) (b : B) : ℕ := multiplicity v.asIdeal (Ideal.span {b})

/-- Height-one zeros of the endpoint in the chosen old normalization. -/
abbrev normalizedEndpointZeros {B : Type*} [CommRing B] [IsDedekindDomain B] (e : B) : Set (HeightOneSpectrum B) :=
  {v | e ∈ v.asIdeal}

section Assembly
variable (S : Subring Ω) (hS : S ≤ D.toSubring) (F : Finset S)
    (E : IntermediateField k Ω) (O B : Subring E) [IsDedekindDomain B] [IsFractionRing B E]
    (hOB : O ≤ B) (endpoint : O) (entry : S → O)
local notation "seedAt" => fun v : HeightOneSpectrum B => localMultiplicity v (Subring.inclusion hOB endpoint)
local notation "entryAt" => fun (f : S) (v : HeightOneSpectrum B) => localMultiplicity v (Subring.inclusion hOB (entry f))
local notation "zeros" => normalizedEndpointZeros (Subring.inclusion hOB endpoint)

include hS in
/-- One actual raw cover and a minimizing entry give a common divisor with
bounded factorizations and one bounded residual. All quotients are first
recovered in the original old affine order. -/
theorem rawTupleCover_of_normalized_rows (hF : F.Nonempty)
    (chains : ∀ f ∈ F, HasStrictPrincipalIdealChainAt f)
    (inD : ∀ x : O, ((x : E) : Ω) ∈ D) (he : endpoint ≠ 0)
    (entries : ∀ f ∈ F, ((entry f : E) : Ω) = (f : Ω)) (hzeros : (zeros).Nonempty)
    (oldStalk : ∀ M : MaximalSpectrum O, endpoint ∈ M.asIdeal →
      B ≤ (LocalSubring.ofPrime O M.asIdeal).toSubring)
    (N : ℕ) (L : NonnegativeAdditiveLength D) (y : ℕ → D) (hy : ∀ i, 0 < L.degree (y i))
    (size : ℚ) (hsize : 7 < size)
    (hInt : ∀ c : D, IsIntegral k[X] (c : Ω))
    (hconst : ∀ x : D, x ≠ 0 → L.degree x=0 → IsIntegral (ZMod p) x)
    (small : ∀ x : D, x ≠ 0 → HasSmallBlockDivisors L k y x)
    (returns : ∀ x : D, ∃ d : ℕ, (x : Ω)^(p^d) ∈ S)
    (stages : ℕ → IntermediateField k Ω)
    (terminalSheets : ∀ f ∈ F, ∀ v ∈ zeros, ∃ cut, ∀ i ≥ cut,
      ∃ j, NormalizedPairOrders (stages j) (y i) f (seedAt v) (entryAt f v))
    (unionStalk : ∀ n : ℕ, ∀ hn : ((endpoint : E) : Ω)^n ∈ S, ∀ M : MaximalSpectrum S,
      (⟨((endpoint : E) : Ω)^n,hn⟩ : S) ∈ M.asIdeal → D.toSubring ≤ (LocalSubring.ofPrime S M.asIdeal).toSubring)
    (cutoff : ℕ) (serve : ∀ i ≥ cutoff, ∀ r ∈ finiteRequests i, r.old=N →
      r.rootPower p ≤ r.power → 6 < (r.power : ℚ)*size/(r.rootPower p : ℚ) →
      ∃ j ≥ i, ∃ W : ChosenRootRow p D.toSubring ((endpoint : E) : Ω) ((r.block y : D) : Ω) r,
        W.X ∈ stages j ∧ W.Y ∈ stages j ∧
          RootRowSheets F zeros entryAt seedAt stages (fun a => (y a : Ω)) j (W.X^r.rootPower p) r.power) :
    Nonempty (RawTupleCover p S D.toSubring F) := by
  let e : D := ⟨((endpoint : E) : Ω),inD endpoint⟩
  have hE : (endpoint : E) ≠ 0 := fun h => he (Subtype.ext h)
  have heΩ : (e : Ω) ≠ 0 := (map_ne_zero_iff _ E.subtype.injective).mpr hE
  have hrnz : Subring.inclusion hOB endpoint ≠ 0 := (map_ne_zero_iff _ (Subring.inclusion_injective _)).mpr he
  have hz (v : HeightOneSpectrum B) (hv : v ∈ zeros) : 0 < seedAt v := by
    have h := (v.intValuation_lt_one_iff_mem _).mpr hv
    rw [v.intValuation_eq_exp_neg_multiplicity hrnz,WithZero.exp_lt_one_iff] at h
    exact_mod_cast (neg_lt_zero.mp h)
  have entryNZ (f : S) (hf : f ∈ F) : (f : Ω) ≠ 0 := fun eq => (chains f hf).ne_zero (Subtype.ext eq)
  obtain ⟨power,all,f₀,h₀,v,hv,hless,d,hd,hret,fires⟩ :=
    exists_common_firing_of_normalized_sheets D p S hS F hF chains zeros hzeros entryAt seedAt hz e N L y hy
      size hsize hInt hconst (fun f hf => small _ (fun eq => entryNZ f hf (congrArg Subtype.val eq))) returns
      stages terminalSheets
  obtain ⟨i,hi,r,hr,hN,hpow,hdepth,hblock,hroot,hfire⟩ := fires cutoff
  obtain ⟨j,_,W,_,_,sheets⟩ := serve i hi r hr hN (by simpa only [hpow] using hroot) (by simpa only [hpow] using hfire)
  let b : D := ⟨W.X^r.rootPower p,W.X_mem⟩
  let c : D := ⟨W.Y^r.rootPower p,W.Y_mem⟩
  have eqs := powered_coordinate_equations p (padicValNat p (r.exponent i)) W.s W.m W.n
    W.endpoint_root W.block_root W.product W.relation
  have prod : (b : Ω)*(c : Ω) = (e : Ω)^power := eqs.1.trans (congrArg ((e : Ω)^·) hpow)
  have hbΩ := left_ne_zero_of_mul (prod.trans_ne (pow_ne_zero power heΩ))
  have hcΩ := right_ne_zero_of_mul (prod.trans_ne (pow_ne_zero power heΩ))
  have hbn : b ≠ 0 := fun hh => hbΩ (congrArg Subtype.val hh)
  have regular (f : S) (hf : f ∈ F) : (f : Ω)/(e : Ω)^power ∈ D := by
    have hne : Subring.inclusion hOB (entry f) ≠ 0 := by
      intro hh
      apply entryNZ f hf
      rw [← entries f hf]
      exact congrArg (fun x : B => ((x : E) : Ω)) hh
    have H := quotient_mem_old_order_of_marked_bounds O B hOB endpoint.property (entry f).property hE power
      (fun Q hQ => by
        change Q.intValuation (Subring.inclusion hOB (entry f)) ≤ (Q.intValuation (Subring.inclusion hOB endpoint))^power
        rw [Q.intValuation_eq_exp_neg_multiplicity hne,Q.intValuation_eq_exp_neg_multiplicity hrnz,
          ← WithZero.exp_nsmul,WithZero.exp_le_exp,Int.nsmul_eq_mul,mul_neg,neg_le_neg_iff]
        exact_mod_cast all f hf Q hQ) oldStalk
    have eq : (((entry f : E)/(endpoint : E)^power : E) : Ω) = (f : Ω)/(e : Ω)^power := by
      rw [IntermediateField.coe_div,IntermediateField.coe_pow]
      exact congrArg (fun z : Ω => z/(e : Ω)^power) (entries f hf)
    exact eq ▸ inD ⟨_,H⟩
  have Qdvd : p^d ∣ W.n := hdepth ▸ W.return_dvd
  have hcop : ¬p ∣ W.m+W.n := fun hh => ((Nat.dvd_prime W.prime_degree).mp hh).elim
    (Fact.out : p.Prime).ne_one W.large_degree.ne
  have hmark (M : MaximalSpectrum S) (hm : (⟨((e : Ω)^power)^(p^d),hret⟩ : S) ∈ M.asIdeal) :
      D.toSubring ≤ (LocalSubring.ofPrime S M.asIdeal).toSubring := by
    have hpowmem : (e : Ω)^(power*p^d) ∈ S := by simpa only [pow_mul] using hret
    exact unionStalk _ hpowmem M (by simpa only [pow_mul] using hm)
  have hresD : (f₀ : Ω)/(b : Ω) ∈ D := by
    have heq : (f₀ : Ω)/(b : Ω) = ((f₀ : Ω)/(e : Ω)^power)*(c : Ω) := by
      rw [← prod]
      field_simp [hbΩ,hcΩ]
    rw [heq]
    exact D.mul_mem (regular f₀ h₀) c.property
  let remn : D := ⟨(f₀ : Ω)/(b : Ω),hresD⟩
  have hnRem : remn ≠ 0 := fun h => div_ne_zero (entryNZ f₀ h₀) hbΩ (congrArg Subtype.val h)
  obtain ⟨units,vals⟩ := sheets v hv
  refine ⟨{ a := (e : Ω)^power, h := ⟨((r.block y : D) : Ω),hblock⟩, B := b, C := c,
            s := W.s, Q := p^d, L := W.m+W.n, n := W.n, a_ne := pow_ne_zero power heΩ,
            product := prod, B_order := b.property, C_order := c.property, regular := regular,
            coprime := hcop, n_pos := W.n_pos, p_dvd_Q := dvd_pow_self p hd.ne',
            Q_dvd_n := Qdvd, old_power := hret, root_power := returns b,
            eliminant := ?_, marked := hmark, factor_bound := ?_, residual_bound := ?_ }⟩
  · exact (hpow ▸ eqs.2.2)
  · intro hs
    obtain ⟨cut,_,H⟩ := units
    exact bounded_of_late_pair_orders D p hInt L y hy hconst S hS hbn (small b hbn) (seedAt v) 0
      (hz v hv) stages ⟨cut,fun l hl => by obtain ⟨s,_,hh⟩ := H l hl; exact ⟨s,hh⟩⟩ hs
  · refine ⟨f₀,h₀,fun hs => ?_⟩
    apply bounded_of_late_pair_orders D p hInt L y hy hconst S hS hnRem (small remn hnRem)
      (seedAt v) (entryAt f₀ v-power*seedAt v) hless stages _ hs
    obtain ⟨cut,_,H⟩ := vals f₀ h₀
    refine ⟨cut,fun l hl => ?_⟩
    obtain ⟨s,_,hh⟩ := H l hl
    rw [hpow] at hh
    exact ⟨s,hh.quotient hbΩ (hInt remn) (by change (f₀ : Ω) = b*((f₀ : Ω)/(b : Ω)); field_simp)
      (all f₀ h₀ v hv)⟩

end Assembly
end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
