import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverGlobal
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverPoleGap

/-! # Choosing an actual cover after its uniform affine conductor

At the geometric stage the uniform conductor is chosen first. Its support
bound and the caller's current threshold then enter the prime root-field
construction. The conductor conclusion concerns this very field and its
chosen pair of generating roots.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open IsDedekindDomain HereditaryAtomicity.CharP OrdinaryPresentation
open scoped Polynomial WithZero

/-- A single pair of exponents meets the support and pole bounds, defines
a separable prime root field, has a unique totally ramified boundary, and
has the promised conductor on the affine normalization. -/
theorem exists_conductor_controlled_root_field {k A K V : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDedekindDomain A] [CommRing V] [IsDedekindDomain V]
    [Field K] [Algebra A K] [IsFractionRing A K] [Algebra V K] [IsFractionRing V K]
    [Algebra k A] [Algebra k K] [IsScalarTower k A K] [Algebra.EssFiniteType k K]
    {p : ℕ} [hp : Fact p.Prime] [CharP k p] [CharP K p]
    (hdim : Algebra.trdeg k K=1) {g : K} (hg : g ∉ pthPowers K p) {s d : ℕ} (hs : 0<s) (hd : 0<d)
    (T H z : A) (hT : T≠0)
    (hbad : ∀ v : HeightOneSpectrum A, T ∈ v.asIdeal → z ∈ v.asIdeal ∧ H-1 ∈ v.asIdeal)
    (htrans : algebraMap A K H=1+g^(p^s)-g)
    (v : HeightOneSpectrum V) (hTp : 0<((v.valuation K) (algebraMap A K T)).log)
    (seedSize rootSize : ℚ) (hroot : 6<rootSize) (cutoff : ℕ) :
    ∃ b J m n N : ℕ, (m+n).Prime ∧ cutoff<m+n ∧ p<m+n ∧ n=p^d*N ∧ ¬p ∣ m ∧ ¬p ∣ N ∧
      J<m ∧ J<N ∧ 2*J<m+n ∧ 2*(m+n)<5*m ∧ 5*m<3*(m+n) ∧
      2*(m+n)<5*n ∧ 5*n<3*(m+n) ∧
      (∀ j : ℕ, (j : ℚ)*(2*rootSize/5) ≤ 1+(b : ℚ)*seedSize → j<J) ∧
      let P := ratioEliminant (algebraMap A K T) (algebraMap A K H) 0 n m
      let E := AdjoinRoot P
      let x := AdjoinRoot.root P
      Irreducible P ∧ Algebra.IsSeparable K E ∧ Module.finrank K E=m+n ∧
        (∃ y : E, x*y=algebraMap A E T ∧ x^m+y^n=algebraMap A E H ∧
          Algebra.adjoin K ({x,y} : Set E)=⊤ ∧
          ∀ w : E, IsIntegral A w → algebraMap A E (z^b)*w ∈ Algebra.adjoin A ({x,y} : Set E)) ∧
        ∃ q : v.asIdeal.primesOver (integralClosure V E), q.1.ramificationIdx V=m+n ∧
          q.1.inertiaDeg V=1 ∧ ∀ q' : v.asIdeal.primesOver (integralClosure V E), q'=q := by
  classical
  obtain ⟨b,M,hclear⟩ := exists_uniform_affine_raw_conductor hdim hg hs hd T H z hT hbad htrans
  have hpos : 0 < 2*rootSize/5 := by linarith
  obtain ⟨J,hJ⟩ := exists_nat_gt ((1+(b : ℚ)*seedSize)/(2*rootSize/5))
  obtain ⟨m,n,N,hL,hcut,hpL,hN,hn,hpN,hm₁,hm₂,hn₁,hn₂,hP,hsep,hdeg,hy,hv⟩ :=
    exists_prime_root_field p hp.out v (algebraMap A K T) (algebraMap A K H) hTp
      (p^d) (pow_pos hp.out.pos _) (cutoff+5*(J+M+1))
  have hpn : p ∣ n := hn ▸ dvd_mul_of_dvd_left (dvd_pow_self p hd.ne') N
  have hpm : ¬p ∣ m := fun hm => (Nat.dvd_prime hL).mp (dvd_add hm hpn) |>.elim hp.out.ne_one hpL.ne
  refine ⟨b,J,m,n,N,hL,by omega,hpL,hn,hpm,hpN,by omega,by omega,by omega,
    hm₁,hm₂,hn₁,hn₂,fun j hj => ?_,hP,hsep,hdeg,?_,hv⟩
  · exact_mod_cast ((le_div_iff₀ hpos).mpr hj).trans_lt hJ
  let P := ratioEliminant (algebraMap A K T) (algebraMap A K H) 0 n m
  let E := AdjoinRoot P
  let : Fact (Irreducible P) := ⟨hP⟩
  let : Algebra.IsSeparable K E := hsep
  let : FiniteDimensional K E := Module.finite_of_finrank_pos (hdeg ▸ (by omega : 0<m+n))
  obtain ⟨y,hxy,hadd,hgen⟩ := hy
  exact ⟨y,hxy,hadd,hgen,hclear m (by omega) (by omega) hpm N hpN (AdjoinRoot.root P) y hxy (hn ▸ hadd) hgen⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
