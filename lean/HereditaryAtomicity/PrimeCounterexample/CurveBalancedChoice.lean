import HereditaryAtomicity.PrimeCounterexample.CurveBalancedSuccessor
import HereditaryAtomicity.PrimeCounterexample.CurveBalancedSize

/-! # Choosing the geometric branch and its actual embedded balanced successor -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

open HereditaryAtomicity.CharTwoCounterexample IsDedekindDomain BalancedCover

/-- A geometric curve pole gives a scheduled affine successor, together
with the actual field, unique totally ramified boundary, and normalization.
The choice works for every sufficiently large auxiliary prime. -/
theorem eventually_balanced_successor {R Ω V K : Type*}
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [Ring.DimensionLEOne R] [Field Ω] [Algebra R Ω]
    [IsSepClosed Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] (S : Stage R Ω p) (a : S.Request)
    [Field K] [Algebra S.ring K] [IsFractionRing S.ring K]
    [Algebra K Ω] [IsScalarTower S.ring K Ω] [CharP K p]
    (k : Type*) [Field k] [PerfectField k] [CharP k p] [Algebra k K] [Algebra.EssFiniteType k K]
    (htr : Algebra.trdeg k K = 1)
    [CommRing V] [IsDedekindDomain V] [Algebra V K] [IsFractionRing V K]
    (v : HeightOneSpectrum V) (hpole : 1 < v.valuation K (algebraMap S.ring K a.val))
    (hrad : (Ideal.span {S.endpoint}).IsRadical) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      let n := smallExponent p L
      ∃ (E : IntermediateField K (AlgebraicClosure K)) (T : Stage R Ω p),
        Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧ S.Split T (a.val : Ω) ∧
        (Ideal.span {T.endpoint}).IsRadical ∧
        (letI := ((algebraMap K E).comp (algebraMap S.ring K)).toAlgebra
         ∃ (ι : FactorCover.Ring a.val (p*L-n) n ≃ₐ[R] T.ring)
           (e : FactorCover.Ring a.val (p*L-n) n ≃ₐ[S.ring] integralClosure S.ring E)
           (j : E →ₐ[K] Ω),
           (∀ x, (ι x : Ω) = j (e x : E)) ∧
           ∀ r : S.ring, (ι (algebraMap S.ring _ r) : Ω) = r) ∧
        (letI := ((algebraMap K E).comp (algebraMap V K)).toAlgebra
         ∃ w : HeightOneSpectrum (integralClosure V E), w.asIdeal.LiesOver v.asIdeal ∧
           w.asIdeal.ramificationIdx V = p*L ∧ w.asIdeal.inertiaDeg V = 1 ∧
           ∀ q ∈ v.asIdeal.primesOver (integralClosure V E), q = w.asIdeal) := by
  have hf : algebraMap S.ring K a.val ∉ CharP.pthPowers K p := by
    intro h
    obtain ⟨b, hb⟩ := (CharP.mem_pthPowers K p _).mp h
    apply a.property.2 (algebraMap K Ω b)
    rw [← map_pow, hb, ← IsScalarTower.algebraMap_apply S.ring K Ω]
    rfl
  obtain ⟨N,hN⟩ := eventually_full_degree_curve_branch (Ω := AlgebraicClosure K) p htr v hf hpole
  refine ⟨max 7 N, fun L hLN hL => ?_⟩
  let n := smallExponent p L
  obtain ⟨hcop,hh,ht,_⟩ := smallExponent_spec hp.out hL (by omega)
  change (p*L).Coprime n at hcop
  change 2*n < p*L at hh
  change p*L < 3*n at ht
  have hsum : p*L-n+n=p*L := by omega
  have hn' := hp.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hcop).1
  have hm' : ¬p ∣ p*L-n := fun h => hn' ((Nat.dvd_add_right h).mp
    (by rw [hsum]; exact dvd_mul_right p L))
  obtain ⟨E,hsep,hdeg,⟨σ⟩,hw⟩ := hN L (by omega) hL
  let : Algebra.IsSeparable K E := hsep
  let : Algebra S.ring E := ((algebraMap K E).comp (algebraMap S.ring K)).toAlgebra
  let : IsScalarTower S.ring K E := IsScalarTower.of_algebraMap_eq' rfl
  let j : E →ₐ[K] Ω := IsSepClosed.lift
  obtain ⟨T, hs, ι, e, heq, hbase, hradT, _⟩ := exists_balanced_successor S a
    (m := p*L-n) (n := n) (by omega) (by omega) hm' (by rw [hsum]; exact dvd_mul_right p L) hrad j σ
  exact ⟨E, T, hsep, hdeg, hs, hradT, ⟨ι,e,j,heq,hbase⟩,hw⟩

/-- For the realized normalization, elements below the new-size floor
already belong to the old embedded ring. This uses the same affine
equivalence as the scheduled successor. -/
theorem balanced_normalization_floor {p m n : ℕ} {R Ω E : Type*} [CommRing R] [Field Ω]
    [Algebra R Ω] (S T : Stage R Ω p) (a : S.Request) [Field E] [Algebra S.ring E]
    (ι : FactorCover.Ring a.val m n ≃ₐ[R] T.ring)
    (e : FactorCover.Ring a.val m n ≃ₐ[S.ring] integralClosure S.ring E)
    (hbase : ∀ r : S.ring, (ι (algebraMap S.ring _ r) : Ω) = r)
    (size : E → ℚ)
    (hfloor : ∀ x, (e x : E) ∉ Set.range (algebraMap S.ring E) → 1 < size (e x)) :
    ∀ x : T.ring, (x : Ω) ∉ S.ring → 1 < size (e (ι.symm x)) := by
  intro x hx
  apply hfloor
  rintro ⟨r, hr⟩
  have he : ι.symm x = algebraMap S.ring _ r := e.injective (Subtype.ext (by
    rw [e.commutes]
    exact hr.symm))
  have eqx : x = ι (algebraMap S.ring _ r) := by rw [← he, ι.apply_symm_apply]
  apply hx
  rw [eqx, hbase]
  exact r.property

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
