import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryRound
import HereditaryAtomicity.PrimeCounterexample.NonnormalOrdinaryFields

/-! # The protected ordinary comparison on a single chosen pair of field coordinates -/

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open Polynomial OrdinaryPresentation OrdinaryInfinity CommonDivisorCover
open scoped Polynomial IntermediateField WithZero

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p

/-- Perform the corrected residue choice, then choose a single pair in the
common closure. The comparison maps, the two field degrees, the relative
boundary and the smooth normalization use the same ordinary equation. -/
theorem exists_comparison_in_paired_fields {A B K F Ω : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra k A] [Algebra k[X] A]
    [Module.Finite k[X] A] [Algebra.FiniteType k A] [CharP A p]
    [Algebra k B] [Algebra.Smooth k B] [CharP B p]
    [Field K] [Field F] [Field Ω] [IsAlgClosed Ω] [CharP K p] [CharP F p]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra K Ω]
    [Algebra F Ω] [IsScalarTower K F Ω] [Algebra A Ω] [IsScalarTower A K Ω]
    [Algebra k[X] F] [Algebra k[X] Ω] [IsScalarTower k[X] F Ω]
    (e U : A) (v : Valuation F ℤᵐ⁰) (hv : Function.Surjective v)
    (hvK : Function.Surjective (v.comap (algebraMap K F)))
    (hpole : 0<(v (algebraMap K F (algebraMap A K e))).log)
    (nonneg : ∀ a : F, IsIntegral k[X] a → 0≤(v a).log)
    (he : algebraMap A B e≠0) (hep : ∃ a : B, algebraMap A B e=a^p)
    (β : B →ₐ[k] AlgebraicClosure k) (hβ : ¬ CriticalAt β (algebraMap A B U)) (i cut : ℕ) :
    ∃ S : Finset (Ideal A), ∃ (k' : Subfield (AlgebraicClosure k)) (_ : Fintype k'),
      ∃ (x y : Ω) (q : InterleavedBlockReturn.Round (p := p) (algebraMap A Ω)
        (algebraMap k[X] A X) e x y (Function.Embedding.subtype (· ∈ S)) k' i),
      cut≤q.round ∧ q.lower.natDegree<q.choice.n ∧
      q.v=(v.comap (algebraMap K F)).comap (FractionRing.algEquiv A K).toRingHom ∧
      CoefficientSide (v.comap (algebraMap K F)) (algebraMap A K e) 0 (q.lower.map (algebraMap A K))
        q.choice.m q.choice.n ∧
      (∃ G : A[X], q.lower=G+C U*X ∧ ∀ j, ∃ a : A, G.coeff j=a^p) ∧
      Algebra.Smooth k (Ring (algebraMap A B e) 0 (q.lower.map (algebraMap A B)) q.choice.m q.choice.n) ∧
      Irreducible ((ratioEliminant e 0 q.lower q.choice.m q.choice.n).map (algebraMap A K)) ∧
      Module.finrank K K⟮y⟯=q.choice.m+q.choice.n ∧ Algebra.IsSeparable K K⟮y⟯ ∧
      Module.finrank F F⟮y⟯=q.choice.m+q.choice.n ∧ Algebra.IsSeparable F F⟮y⟯ ∧
      ∃ (μ : Valuation F⟮y⟯ ℤᵐ⁰) (ν : Valuation K⟮y⟯ ℤᵐ⁰),
        Function.Surjective μ ∧ Function.Surjective ν ∧
        (∀ b : F,μ (algebraMap F F⟮y⟯ b)=(v b)^(q.choice.m+q.choice.n)) ∧
        (∀ b : F⟮y⟯, IsIntegral k[X] (b:Ω) → 0≤(μ b).log) ∧
        (∀ (a : K⟮y⟯) (b : F⟮y⟯), (a:Ω)=(b:Ω) → ν a=μ b) ∧
        (ν (IntermediateField.AdjoinSimple.gen K y)).log=q.choice.m*(v (algebraMap K F (algebraMap A K e))).log := by
  let ka := FractionRing.algEquiv A K
  let vK := v.comap (algebraMap K F)
  let vA := vK.comap ka.toRingHom
  have hP : 0<(vA (algebraMap A (FractionRing A) e)).log := by
    change 0<(vK (ka (algebraMap A (FractionRing A) e))).log
    rw [ka.commutes]
    exact hpole
  obtain ⟨S,c,fc,m,n,G,hdeg,hcorr,hsmooth,q,hc,hv',hm,hn,hG,hside⟩ :=
    exists_nonnormal_comparison_round e U vA hP he hep β hβ i cut
  let : Fintype c := fc
  have heA : e≠0 := fun h => he (h ▸ map_zero _)
  have heK : algebraMap A K e≠0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr heA
  have hcut : m*(vK (algebraMap A K e)).log.natAbs<m+n := by
    have h := q.choice.newtonDegree
    rw [hm,hn,hv'] at h
    change m*(vK (ka (algebraMap A (FractionRing A) e))).log.natAbs<m+n at h
    rwa [ka.commutes] at h
  have hsK : CoefficientSide vK (algebraMap A K e) 0 (G.map (algebraMap A K)) m n := by
    have h := ordinary_side_on_geometric_field ka.toRingHom vK hside
    have hc : ka.toRingHom.comp (algebraMap A (FractionRing A))=algebraMap A K := RingHom.ext ka.commutes
    rw [Polynomial.map_map,hc,map_zero] at h
    exact (ka.commutes e) ▸ h
  have hL : (m+n).Prime := by simpa only [hm,hn] using q.choice.prime
  have hm₀ : 0<m := hm ▸ q.choice.m_pos
  have hne : p≠m+n := by simpa only [hm,hn] using q.choice.different.symm
  have hir := irreducible_ratioEliminant vK hm₀ (natDegree_map_le.trans_lt hdeg) heK
    (coprime_constant_pole_of_prime vK hL hm₀ (Int.natAbs_pos.mpr hpole.ne') hcut) hsK
  obtain ⟨hV,P,hvP⟩ := discrete_boundary_as_height_one_prime v hv
  let : IsDiscreteValuationRing v.valuationSubring := hV
  obtain ⟨x,y,hxy,hrel,hKd,hKs,hFd,hFs,μ,ν,hμ,hres,hpos,hcmp,_,hY,hν⟩ :=
    exists_paired_ordinary_root (Ω := Ω) (R := k[X]) p P (algebraMap A K e) (G.map (algebraMap A K))
      hm₀ (natDegree_map_le.trans_lt hdeg) hL hne (hvP.symm ▸ hpole) (hvP.symm ▸ hcut)
      (hvP.symm ▸ hsK) (hvP.symm ▸ nonneg)
  let φ := lift e 0 G m n x y (hxy.trans (IsScalarTower.algebraMap_apply A K Ω e).symm)
    (by rw [map_zero]; rwa [aeval_map_algebraMap] at hrel)
  let q' := q.map φ.toRingHom
  have hx : φ.toRingHom (endpoint e 0 G m n)=x := lift_endpoint ..
  have hy : φ.toRingHom (ratio e 0 G m n)=y := lift_ratio ..
  have hmap : φ.toRingHom.comp (algebraMap A (Ring e 0 G m n))=algebraMap A Ω := φ.comp_algebraMap
  -- Build the transported round explicitly to retain definitional coefficient fields.
  let Q : InterleavedBlockReturn.Round (p := p) (algebraMap A Ω)
      (algebraMap k[X] A X) e x y (Function.Embedding.subtype (· ∈ S)) c i := {
    q' with
    relation := by have h := q'.relation; simpa only [hmap,hx,hy] using h
    product := by have h := q'.product; simpa only [hmap,hx,hy] using h }
  refine ⟨S,c,fc,x,y,Q,hc,?_,hv',?_,?_,?_,?_,?_,hKs,?_,hFs,μ,ν,hμ,hν (hvP.symm ▸ hvK),?_,hpos,hcmp,?_⟩
  · simpa only [Q,q',InterleavedBlockReturn.Round.map,hG,hn] using hdeg
  · simpa only [Q,q',InterleavedBlockReturn.Round.map,hG,hm,hn] using hsK
  · simpa only [Q,q',InterleavedBlockReturn.Round.map,hG] using hcorr
  · change Algebra.Smooth k (Ring (algebraMap A B e) 0 (q.lower.map (algebraMap A B)) q.choice.m q.choice.n)
    rwa [hG,hm,hn]
  · simpa only [Q,q',InterleavedBlockReturn.Round.map,hG,hm,hn,CurveFirstStep.map_ratioEliminant,map_zero] using hir
  · simpa only [Q,q',InterleavedBlockReturn.Round.map,hm,hn] using hKd
  · simpa only [Q,q',InterleavedBlockReturn.Round.map,hm,hn] using hFd
  · simpa only [Q,q',InterleavedBlockReturn.Round.map,hm,hn,hvP] using hres
  · simpa only [Q,q',InterleavedBlockReturn.Round.map,hm,hvP] using hY

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
