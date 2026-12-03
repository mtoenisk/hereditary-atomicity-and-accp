import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticCover
import HereditaryAtomicity.PrimeCounterexample.NonnormalRealizedRow
import HereditaryAtomicity.PrimeCounterexample.NonnormalAffineBoundary
import HereditaryAtomicity.PrimeCounterexample.NonnormalBoundaryResidue
import HereditaryAtomicity.AffinePerfection.GeometricProlongation

/-! # Firing a request on the current arithmetic and geometric fields -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField IsDedekindDomain
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p

local instance firingPolynomialTower {K Ω R : Type*} [CommRing R] [Field K] [Field Ω]
    [Algebra R K] [Algebra R Ω] [Algebra K Ω] [IsScalarTower R K Ω] (u : Ω) :
    IsScalarTower R K⟮u⟯ Ω := .of_algebraMap_eq fun a => by
  rw [IsScalarTower.algebraMap_apply R K K⟮u⟯,IsScalarTower.algebraMap_apply R K Ω]
  rfl

/-- One physical firing on the paired fields. The old and new rings
are the raw ones, while the exposed geometric valuation can be used
again for the next request in the very same batch. -/
theorem exists_firing_step {C K F Ω B : Type*} [Field C] [IsAlgClosed C] [CharP C p]
    [Field K] [Field F] [Field Ω] [IsAlgClosed Ω] [CharP K p] [CharP F p] [CharP Ω p]
    [Algebra K F] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    [CommRing B] [IsDedekindDomain B] [Algebra B F] [IsFractionRing B F]
    [Algebra C B] [Algebra C F] [IsScalarTower C B F] [Algebra.EssFiniteType C F]
    [Algebra k[X] B] [Algebra k[X] K] [Algebra k[X] F] [Algebra k[X] Ω]
    [IsScalarTower k[X] B F] [IsScalarTower k[X] K Ω] [IsScalarTower k[X] F Ω]
    [Algebra (RatFunc k) K] [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
    (hdim : Algebra.trdeg C F=1) (A : Subalgebra k[X] K) [IsFractionRing A K] [Module.Finite k[X] A]
    (hold : partialOrder A (integralClosure k[X] K)≤A) {i : ℕ} (a : RawRequest i)
    (e h : A) (he : e≠0) (t g : K) (s : ℕ) (hs : 0<s)
    (ht : t^a.rootPower p=(e:K)^a.power) (hg : g^a.rootPower p=(h:K))
    (hsep : algebraMap K F g ∉ HereditaryAtomicity.CharP.pthPowers F p)
    (T H z : B) (hT : T≠0) (hz : z≠0) (hT' : algebraMap K F t=algebraMap B F T)
    (hH' : algebraMap K F (1+g^(p^s)-g)=algebraMap B F H)
    (hzero : ∀ q : HeightOneSpectrum B,T ∈ q.asIdeal → z ∈ q.asIdeal ∧ H-1 ∈ q.asIdeal)
    (v : Valuation F ℤᵐ⁰) (hv : Function.Surjective v)
    (hvK : Function.Surjective (v.comap (algebraMap K F)))
    (hpos : ∀ b : B,b≠0 → 0≤(v (algebraMap B F b)).log)
    (c : ℚ) (hc : 0<c) (hfire : 6<c*(v (algebraMap B F T)).log) (cut : ℕ) :
    ∃ u : Ω, ∃ L : ℕ, L.Prime ∧ cut<L ∧
      Module.finrank F F⟮u⟯=L ∧ Algebra.IsSeparable F F⟮u⟯ ∧
      Module.finrank K K⟮u⟯=L ∧ Algebra.IsSeparable K K⟮u⟯ ∧
      ∃ (μ : Valuation F⟮u⟯ ℤᵐ⁰) (ν : Valuation K⟮u⟯ ℤᵐ⁰),
        Function.Surjective μ ∧ Function.Surjective ν ∧
        (∀ b : F,μ (algebraMap F F⟮u⟯ b)=(v b)^L) ∧
        (∀ (b : K⟮u⟯) (b' : F⟮u⟯), (b:Ω)=(b':Ω) → ν b=μ b') ∧
        (∀ b : F⟮u⟯,IsIntegral k[X] (b:Ω) → 0≤(μ b).log) ∧
        ∃ D : Subalgebra k[X] K⟮u⟯, Module.Finite k[X] D ∧ IsFractionRing D K⟮u⟯ ∧
          (∀ M : MaximalSpectrum D,algebraMap k[X] D X ∈ M.asIdeal →
            IsIntegrallyClosed (LocalSubring.ofPrime D.toSubring M.asIdeal).toSubring) ∧
          (∀ b : K,algebraMap K K⟮u⟯ b ∈ D ↔ b ∈ A) ∧
          (∀ b : D,c/L*(ν (b:K⟮u⟯)).log≤1 → ∃ b' : A,algebraMap K K⟮u⟯ b'=(b:K⟮u⟯)) ∧
          ∃ row : ChosenRootRow p (D.map (IsScalarTower.toAlgHom k[X] K⟮u⟯ Ω)).toSubring
            (algebraMap K Ω (e:K)) (algebraMap K Ω (h:K)) a,
            row.X=u ∧ row.Y ∈ K⟮u⟯ ∧ row.T=algebraMap K Ω t ∧ row.g=algebraMap K Ω g ∧
              row.s=s ∧ row.m+row.n=L ∧ 0<row.m := by
  obtain ⟨hV,q,hq⟩ := discrete_boundary_as_height_one_prime v hv
  let : IsDiscreteValuationRing v.valuationSubring := hV
  have hpole : 0<(v (algebraMap B F T)).log := by
    by_contra! h
    exact (by norm_num : ¬ (6:ℚ)<0) (hfire.trans_le (mul_nonpos_of_nonneg_of_nonpos hc.le (by exact_mod_cast h)))
  obtain ⟨m,n,N,hL,hcut,hpL,hn,hpm,hpN,u,w,huw,hadd,hdK,hsK,hdF,hsF,μ,ν,hμs,hμ,hpos',hcompat,
    hνs,hν,_,hgap⟩ := exists_arithmetic_cover_with_small_pole_gap (Ω := Ω) (R := k[X])
      hdim hsep hs (show 0<a.returnDepth from Nat.succ_pos _) T H z hT hz t (1+g^(p^s)-g) hT' hH'
      hzero (by simpa only [map_sub,map_add,map_pow,map_one] using hH'.symm) q
      (hq.symm ▸ hpole) (hq.symm ▸ hpos) c hc (hq.symm ▸ hfire) cut
  let E := K⟮u⟯
  let : FiniteDimensional K E := Module.finite_of_finrank_pos (hdK ▸ hL.pos)
  let : Algebra.IsSeparable K E := hsK
  let : Algebra (RatFunc k) E := ((algebraMap K E).comp (algebraMap (RatFunc k) K)).toAlgebra
  let : IsScalarTower (RatFunc k) K E := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k[X] (RatFunc k) E := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k[X] K E,IsScalarTower.algebraMap_apply k[X] (RatFunc k) K]
    rfl
  let : FiniteDimensional (RatFunc k) E := Module.Finite.trans K E
  let : FaithfulSMul k[X] E := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    rw [IsScalarTower.algebraMap_eq k[X] (RatFunc k) E]
    exact (algebraMap (RatFunc k) E).injective.comp (IsFractionRing.injective _ _))
  let : Module.Finite k[X] (integralClosure k[X] E) :=
    AffinePerfection.finite_integralClosure_of_finite_frobenius (K := RatFunc k) p
      (AffinePerfection.finite_over_frobenius_range k k[X] p)
  have hm : 0<m := Nat.pos_of_ne_zero (fun z => hpm (z ▸ dvd_zero p))
  have hn' : 0<n := hn ▸ Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _)
    (Nat.pos_of_ne_zero (fun z => hpN (z ▸ dvd_zero p)))
  let small (b : E) := c/(m+n:ℕ)*(ν b).log≤1
  obtain ⟨D,hfin,hfrac,hmark,hcon,hsmall,hrow⟩ :=
    exists_firing_order_in_chosen_field p A hold a e h he t g s m n ht hg u w huw hadd hm hn' hpL hL
      ⟨N,hn⟩ hdK small (fun b hb hsize => hgap b hb (by
        have hL' : 0<((m+n:ℕ):ℚ) := by exact_mod_cast hL.pos
        have h := (div_le_iff₀ hL').mp (show c*(ν b).log/((m+n:ℕ):ℚ)≤1 from by
          simpa only [small,div_mul_eq_mul_div] using hsize)
        linarith))
  obtain ⟨row,hx,_,hy,ht',hg',hs',hm',hn''⟩ := hrow
  exact ⟨u,m+n,hL,hcut,hdF,hsF,hdK,hsK,μ,ν,hμs,hνs (hq.symm ▸ hvK),hq ▸ hμ,hcompat,
    hpos',D,hfin,hfrac,hmark,hcon,hsmall,row,hx,hy,ht',hg',hs',by rw [hm',hn''],hm'.symm ▸ hm⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
