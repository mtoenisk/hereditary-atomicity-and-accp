import HereditaryAtomicity.PrimeCounterexample.NonnormalCoverChoice
import HereditaryAtomicity.PrimeCounterexample.NonnormalRootBoundary

/-! # The pole gap at the selected prime cover's boundary -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain OrdinaryBasisSize OrdinaryPresentation Polynomial
open scoped IntermediateField WithZero

section Boundary

variable {V K E : Type*} [CommRing V] [IsDedekindDomain V] [Field K] [Field E]
    [Algebra V K] [IsFractionRing V K] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] [Algebra V E] [IsScalarTower V K E]

private theorem constant_side_of_integer_poles (v : Valuation K ℤᵐ⁰) {T H : K} {m n : ℕ}
    (hT : T ≠ 0) (h : ((m+n : ℕ) : ℤ)*(v H).log ≤ (n:ℤ)*((m:ℤ)*(v T).log)) :
    OrdinaryInfinity.CoefficientSide v T H 0 m n := by
  intro j hj
  have hj₀ : j = 0 := by
    by_contra h
    exact (mem_support_iff.mp hj) (by simp [coeff_C,h])
  subst j
  have hH : H ≠ 0 := by rintro rfl; simp at hj
  simp only [zero_sub,coeff_neg,coeff_C_zero,v.map_neg,Nat.sub_zero]
  rw [← WithZero.log_le_log (pow_ne_zero _ (v.ne_zero_iff.mpr hH))
    (pow_ne_zero _ (v.ne_zero_iff.mpr (pow_ne_zero _ hT))),
    WithZero.log_pow,WithZero.log_pow,map_pow,WithZero.log_pow]
  simpa only [Int.nsmul_eq_mul] using h

/-- Full ramification at the selected prime gives both actual coordinate orders and
the primitive signed pole classes over the old field. -/
theorem rootBoundary_poles (v : HeightOneSpectrum V) (q : v.asIdeal.primesOver (integralClosure V E))
    {T H : K} {m n : ℕ} (hL : (m+n).Prime) (hm : 0 < m) (hn : 0 < n)
    (hT : 0 < (v.valuation K T).log) (hLT : (v.valuation K T).log.natAbs < m+n)
    (hLH : 3*(v.valuation K H).log.natAbs ≤ n) (hmL : m+n ≤ 3*m)
    (hfull : q.1.ramificationIdx V = m+n) {x y : E} (hxy : x*y = algebraMap K E T)
    (hs : x^m+y^n = algebraMap K E H) :
    let u := rootBoundaryVal (K := K) v q
    PoleClasses (A := K) u x y m n ∧ (u x).log = (n:ℤ)*(v.valuation K T).log ∧
      (u y).log = (m:ℤ)*(v.valuation K T).log := by
  let t := v.valuation K
  let u := rootBoundaryVal (K := K) v q
  have hbase (a : K) : u (algebraMap K E a) = t a ^ (m+n) := by
    rw [rootBoundaryVal_restricts (K := K),hfull]
  have ht : T ≠ 0 := by rintro rfl; simp at hT
  have hcop : (m+n).Coprime (t (T^m)).log.natAbs := by
    rw [map_pow,WithZero.log_pow,Int.nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast,
      Nat.coprime_mul_iff_right]
    exact ⟨hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (by omega)),
      hL.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hT.ne') hLT)⟩
  have hbound : (m+n)*(t H).log.natAbs ≤ n*m := calc
    _ ≤ (3*m)*(t H).log.natAbs := Nat.mul_le_mul_right _ hmL
    _ = (3*(t H).log.natAbs)*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right m hLH
  have hh : (t H).log ≤ ((t H).log.natAbs:ℤ) := by omega
  have hside := constant_side_of_integer_poles (m := m) (n := n) t ht (calc
    _ ≤ ((m+n : ℕ):ℤ)*(↑(t H).log.natAbs:ℤ) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (n:ℤ)*m := by exact_mod_cast hbound
    _ ≤ (n:ℤ)*((m:ℤ)*(t T).log) := by
      have h₁ : (1:ℤ) ≤ (t T).log := hT
      have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (n:ℤ)*m by positivity)
      simpa only [mul_one,mul_assoc] using h₂)
  have hF : (0 : K[X]).natDegree < n := by simpa using hn
  have he : x^m+y^n + (0:K[X]).aeval y = algebraMap K E H := by simpa using hs
  have pc := poleClasses_of_ramification (A := K) t u hL hbase hm hF ht hcop hside hxy he
  obtain ⟨hy,hx⟩ := OrdinaryInfinity.coordinate_values t u hL.pos hbase hm hF ht hcop hside hxy he
  have logEq (r : ℕ) (z : E) (hz : u z^(m+n) = u (algebraMap K E T)^r) :
      (u z).log = (r:ℤ)*(t T).log := by
    rw [hbase,pow_right_comm] at hz
    have h := congrArg WithZero.log hz
    simp only [WithZero.log_pow,Int.nsmul_eq_mul] at h
    exact mul_left_cancel₀ (show ((m+n:ℕ):ℤ) ≠ 0 by exact_mod_cast hL.ne_zero) h
  exact ⟨pc,logEq n x hx,logEq m y hy⟩

end Boundary

/-- Convert the width chosen in scaled old pole units to the integer bounds
at a totally ramified place. The last equivalence records the same size-one
cutoff in the new discrete valuation. -/
theorem exists_scaled_pole_window (c : ℚ) (hc : 0 < c) {P Z : ℤ}
    {m n b J : ℕ} (hroot : 6 < c*P) (hL : 0 < m+n)
    (hm : 2*(m+n) < 5*m) (hn : 2*(m+n) < 5*n)
    (hwidth : ∀ j : ℕ, (j:ℚ)*(2*(c*P)/5) ≤ 1+(b:ℚ)*(c*Z) → j<J) :
    ∃ lower top : ℤ, 0 ≤ top ∧ top < lower ∧ lower ≤ (n:ℤ)*P ∧ lower ≤ (m:ℤ)*P ∧
      (∀ j : ℕ, (j:ℤ)*lower ≤ top+(b:ℤ)*(((m+n:ℕ):ℤ)*Z) → j ≤ J) ∧
      ∀ W : ℤ, W ≤ top ↔ c*W ≤ ((m+n:ℕ):ℚ) := by
  let L : ℚ := (m+n:ℕ)
  have hLq : 0 < L := by dsimp [L]; exact_mod_cast hL
  let δ := c/L
  have hδ : 0 < δ := div_pos hc hLq
  have hδL : δ*L = c := div_mul_cancel₀ c hLq.ne'
  let U := min (n*P) (m*P)
  let top := ⌊1/δ⌋
  have hp : 0 < (P:ℚ) := by nlinarith
  have hl' : 2*L*(P:ℚ) < 5*(U:ℚ) := by
    have aux {r : ℕ} (hr : 2*(m+n) < 5*r) : 2*L*(P:ℚ) < 5*((r:ℚ)*P) := by
      have h : 2*L < 5*(r:ℚ) := by dsimp [L]; exact_mod_cast hr
      simpa only [mul_assoc] using mul_lt_mul_of_pos_right h hp
    rcases min_cases ((n:ℤ)*P) ((m:ℤ)*P) with h|h
    · simpa only [U,h.1,Int.cast_mul,Int.cast_natCast] using aux hn
    · simpa only [U,h.1,Int.cast_mul,Int.cast_natCast] using aux hm
  have hl : 2*(c*P)/5 < δ*U := by
    calc
      _ = δ*(2*L*P)/5 := by rw [← hδL]; ring
      _ < δ*(5*(U:ℚ))/5 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hl' hδ) (by norm_num)
      _ = _ := by ring
  have htq : δ*(top:ℚ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Int.floor_le (1/δ)) hδ.le
    simpa [top,one_div,hδ.ne'] using h
  have htu : top < U := by
    have h1 : 1 < 2*(c*P)/5 := by linarith
    exact_mod_cast (mul_lt_mul_iff_right₀ hδ).mp (htq.trans_lt (h1.trans hl))
  refine ⟨U,top,Int.floor_nonneg.mpr (by positivity),htu,min_le_left ..,min_le_right ..,?_,?_⟩
  · intro j hj
    apply Nat.le_of_lt (hwidth j ?_)
    have hjq : (j:ℚ)*(U:ℚ) ≤ (top:ℚ)+(b:ℚ)*(L*Z) := by
      dsimp [L]
      exact_mod_cast hj
    calc
      _ ≤ j*(δ*(U:ℚ)) := mul_le_mul_of_nonneg_left hl.le (by positivity)
      _ = δ*((j:ℚ)*U) := by ring
      _ ≤ δ*((top:ℚ)+(b:ℚ)*(L*Z)) := mul_le_mul_of_nonneg_left hjq hδ.le
      _ = δ*(top:ℚ)+(b:ℚ)*(c*Z) := by rw [← hδL]; ring
      _ ≤ _ := add_le_add_left htq _
  · intro W
    rw [Int.le_floor,le_div_iff₀ hδ]
    change (W:ℚ)*(c/L) ≤ 1 ↔ c*(W:ℚ) ≤ L
    rw [← mul_div_assoc,div_le_iff₀ hLq,one_mul,mul_comm (W:ℚ)]

/-- At a full boundary prime of this cover, every integral affine function of
scaled pole size at most one is an element of the old affine normalization. -/
theorem mem_old_of_small_rootBoundary {A V K E : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing V] [IsDedekindDomain V] [Field K] [Field E] [Algebra A K] [IsFractionRing A K]
    [Algebra V K] [IsFractionRing V K] [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Algebra V E] [IsScalarTower V K E] [Algebra A E] [IsScalarTower A K E]
    (p : ℕ) [hp : Fact p.Prime] [CharP A p] (v : HeightOneSpectrum V)
    (q : v.asIdeal.primesOver (integralClosure V E)) (T H z : A) (hz : z ≠ 0)
    (hT : 0 < (v.valuation K (algebraMap A K T)).log)
    (hgood : ∀ P : HeightOneSpectrum A, T ∈ P.asIdeal → H-1 ∈ P.asIdeal)
    (hold : ∀ a : A, a ≠ 0 → 0 ≤ (v.valuation K (algebraMap A K a)).log)
    {m n N d b J : ℕ} (hd : 0 < d) (hprime : (m+n).Prime) (hpL : p < m+n)
    (hnQ : n=p^d*N) (hm' : ¬p ∣ m) (hN' : ¬p ∣ N) (hm : J<m) (hN : J<N)
    (hJ : 2*J<m+n) (hmL : 2*(m+n)<5*m) (hnL : 2*(m+n)<5*n)
    (hLT : (v.valuation K (algebraMap A K T)).log.natAbs < m+n)
    (hLH : 3*(v.valuation K (algebraMap A K H)).log.natAbs ≤ n)
    (hfull : q.1.ramificationIdx V=m+n) (c : ℚ) (hc : 0 < c)
    (hroot : 6 < c*(v.valuation K (algebraMap A K T)).log)
    (hwidth : ∀ j : ℕ, (j:ℚ)*(2*(c*(v.valuation K (algebraMap A K T)).log)/5)
      ≤ 1+(b:ℚ)*(c*(v.valuation K (algebraMap A K z)).log) → j<J)
    {x y : E} (hxy : x*y=algebraMap A E T) (hs : x^m+y^n=algebraMap A E H)
    (hgen : Algebra.adjoin K ({x,y}:Set E)=⊤) (hdeg : Module.finrank K E=m+n)
    (w : E) (hi : IsIntegral A w) (hclear : algebraMap A E (z^b)*w ∈ Algebra.adjoin A ({x,y}:Set E))
    (hw : c*((rootBoundaryVal (K := K) v q w).log:ℚ) ≤ ((m+n:ℕ):ℚ)) :
    w ∈ (algebraMap A E).range := by
  let u := rootBoundaryVal (K := K) v q
  have hn₀ : 0 < n := by omega
  have hm₀ : 0 < m := by omega
  have hT₀ : T ≠ 0 := by rintro rfl; simp at hT
  obtain ⟨pc,hx,hy⟩ := rootBoundary_poles v q hprime hm₀ hn₀ hT hLT hLH (by omega) hfull
    (hxy.trans (IsScalarTower.algebraMap_apply A K E _)) (hs.trans (IsScalarTower.algebraMap_apply A K E _))
  have hbase (a : K) : (u (algebraMap K E a)).log = ((m+n:ℕ):ℤ)*(v.valuation K a).log := by
    rw [rootBoundaryVal_restricts (K := K),hfull,WithZero.log_pow,Int.nsmul_eq_mul]
  obtain ⟨lower,top,ht,htl,hlx,hly,hwidth',hw'⟩ := exists_scaled_pole_window c hc hroot
    hprime.pos hmL hnL hwidth
  have hgen' : K⟮x,y⟯ = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_toSubalgebra,hgen]
    rfl
  let R := Algebra.adjoin A ({x,y}:Set E)
  obtain ⟨e,he₁,he₂⟩ := exists_raw_presentation (K := K) T H x y hT₀ hm₀ hn₀ hxy hs hgen' hdeg
  let f := R.val.comp e.toAlgHom
  have hJn : J ≤ n := by
    rw [hnQ]
    exact hN.le.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos _))
  have hreg (a : A) (ha : algebraMap A K a≠0) : 0≤(u (algebraMap A E a)).log := by
    rw [IsScalarTower.algebraMap_apply A K E,hbase]
    exact mul_nonneg (by positivity) (hold a (fun ha₀ => ha (ha₀ ▸ map_zero _)))
  have hc' : algebraMap K E ((algebraMap A K z)^b)*w ∈ Set.range f := by
    let r : R := ⟨_,hclear⟩
    obtain ⟨s,hs'⟩ := e.surjective r
    refine ⟨s,?_⟩
    change (e s:E) = _
    rw [hs']
    change algebraMap A E (z^b)*w = _
    rw [IsScalarTower.algebraMap_apply A K E,map_pow]
  exact old_function_of_small_pole p T H hT₀ hm hN (by omega) hJn hm' hN' (hnQ ▸
    dvd_mul_of_dvd_left (dvd_pow_self p hd.ne') N) (by
      rw [Nat.add_comm n m,Nat.dvd_prime hprime]
      exact fun h => h.elim hp.out.ne_one hpL.ne) hn₀ hnQ hgood f x y he₁ he₂ hgen' hdeg
    u pc hreg (algebraMap A K z)
    ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hz) b lower top ht htl
    (hx ▸ hlx) (hy ▸ hly) (fun j hj => hwidth' j (by simpa only [hbase] using hj))
    w hi hc' ((hw' _).mpr hw)

/-- After the scaled old pole bound and conductor have been fixed, there is
an actual prime root field with the size-one gap at its unique boundary.
The statement includes the valuation classes and the exact orders of both roots. -/
theorem exists_prime_cover_with_small_pole_gap {k A K V : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDedekindDomain A] [CommRing V] [IsDedekindDomain V]
    [Field K] [Algebra A K] [IsFractionRing A K] [Algebra V K] [IsFractionRing V K]
    [Algebra k A] [Algebra k K] [IsScalarTower k A K] [Algebra.EssFiniteType k K]
    {p : ℕ} [hp : Fact p.Prime] [CharP k p] [CharP K p]
    (hdim : Algebra.trdeg k K=1) {g : K} (hg : g ∉ HereditaryAtomicity.CharP.pthPowers K p)
    {s d : ℕ} (hs : 0<s) (hd : 0<d) (T H z : A) (hT : T ≠ 0) (hz : z ≠ 0)
    (hbad : ∀ v : HeightOneSpectrum A, T ∈ v.asIdeal → z ∈ v.asIdeal ∧ H-1 ∈ v.asIdeal)
    (htrans : algebraMap A K H=1+g^(p^s)-g)
    (v : HeightOneSpectrum V) (hTp : 0 < (v.valuation K (algebraMap A K T)).log)
    (hold : ∀ a : A, a ≠ 0 → 0 ≤ (v.valuation K (algebraMap A K a)).log)
    (c : ℚ) (hc : 0 < c) (hroot : 6 < c*(v.valuation K (algebraMap A K T)).log) (cutoff : ℕ) :
    ∃ m n N : ℕ, (m+n).Prime ∧ cutoff < m+n ∧ p < m+n ∧ n=p^d*N ∧ ¬p ∣ m ∧ ¬p ∣ N ∧
      let P := ratioEliminant (algebraMap A K T) (algebraMap A K H) 0 n m
      let E := AdjoinRoot P
      let x := AdjoinRoot.root P
      ∃ hP : Irreducible P, letI : Fact (Irreducible P) := ⟨hP⟩
      ∃ hsep : Algebra.IsSeparable K E, letI := hsep
      ∃ hfd : FiniteDimensional K E, letI := hfd
      Module.finrank K E=m+n ∧ ∃ y : E, x*y=algebraMap A E T ∧ x^m+y^n=algebraMap A E H ∧
        Algebra.adjoin K ({x,y}:Set E)=⊤ ∧ ∃ q : v.asIdeal.primesOver (integralClosure V E),
          q.1.ramificationIdx V=m+n ∧ q.1.inertiaDeg V=1 ∧ (∀ q', q'=q) ∧
          let u := rootBoundaryVal (K := K) v q
          PoleClasses (A := K) u x y m n ∧ (u x).log = (n:ℤ)*(v.valuation K (algebraMap A K T)).log ∧
            (u y).log = (m:ℤ)*(v.valuation K (algebraMap A K T)).log ∧
            ∀ w : E, IsIntegral A w → c*(u w).log ≤ ((m+n:ℕ):ℚ) → w ∈ (algebraMap A E).range := by
  let t := v.valuation K
  let PT := (t (algebraMap A K T)).log.natAbs
  let PH := (t (algebraMap A K H)).log.natAbs
  obtain ⟨b,J,m,n,N,hL,hcut,hpL,hnQ,hpm,hpN,hm,hN,hJ,hmL,_,hnL,_,hwidth,
    hP,hsep,hdeg,hy,hq⟩ := exists_conductor_controlled_root_field hdim hg hs hd T H z hT hbad
      htrans v hTp (c*(t (algebraMap A K z)).log) (c*(t (algebraMap A K T)).log) hroot
      (cutoff+PT+20*(PH+1))
  have hLT : PT < m+n := by omega
  have hLH : 3*PH ≤ n := by omega
  let P := ratioEliminant (algebraMap A K T) (algebraMap A K H) 0 n m
  let E := AdjoinRoot P
  let x := AdjoinRoot.root P
  let : Fact (Irreducible P) := ⟨hP⟩
  let : Algebra.IsSeparable K E := hsep
  let : FiniteDimensional K E := Module.finite_of_finrank_pos (hdeg ▸ hL.pos)
  let : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  obtain ⟨y,hxy,hsum,hgen,hclear⟩ := hy
  obtain ⟨q,hfull,hf,hunique⟩ := hq
  have hu := rootBoundary_poles v q hL (by omega : 0 < m) (by omega : 0 < n) hTp hLT hLH
    (by omega) hfull (hxy.trans (IsScalarTower.algebraMap_apply A K E _))
    (hsum.trans (IsScalarTower.algebraMap_apply A K E _))
  refine ⟨m,n,N,hL,by omega,hpL,hnQ,hpm,hpN,hP,hsep,inferInstance,hdeg,y,hxy,hsum,
    hgen,q,hfull,hf,hunique,hu.1,hu.2.1,hu.2.2,?_⟩
  intro w hi hw
  exact mem_old_of_small_rootBoundary p v q T H z hz hTp (fun P h => (hbad P h).2)
    hold hd hL hpL hnQ hpm hpN hm hN hJ hmL hnL hLT hLH hfull c hc hroot hwidth hxy hsum hgen hdeg
    w hi (hclear w hi) hw

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
