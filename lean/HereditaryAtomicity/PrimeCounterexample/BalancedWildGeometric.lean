import HereditaryAtomicity.PrimeCounterexample.BalancedWildBest
import HereditaryAtomicity.PrimeCounterexample.BalancedWildKrull
import HereditaryAtomicity.PrimeCounterexample.BalancedWildCurveBranch
import HereditaryAtomicity.PrimeCounterexample.BalancedWildResidueBranch

/-! # The full degree of a balanced split at a geometric divisorial valuation

The local ring at a divisor of a normal variety over a perfect field is a
DVR essentially of finite type. Krull intersection gives a best old-field
approximation even when the residue field is imperfect. Its first
obstruction determines which of ramification and residue degree contributes
the characteristic to the degree of the cover.
-/

namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open HereditaryAtomicity.CharTwoCounterexample IsDedekindDomain

/-- At a geometric divisorial pole of a function outside Frobenius, every
sufficiently large prime gives a field of the entire proposed degree and a
unique boundary prime. This allows both ramification profiles. -/
theorem eventually_full_degree_divisorial_branch {A K Ω : Type*} (k : Type*) [Field k]
    [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    (v : HeightOneSpectrum A) {f : K} (hf : ∀ a : K, a^p ≠ f) (hpole : 1 < v.valuation K f) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → L.Prime →
      let n := smallExponent p L
      ∃ E : IntermediateField K Ω, Algebra.IsSeparable K E ∧ Module.finrank K E = p*L ∧
        Nonempty (FactorCover.Ring f (p*L-n) n ≃ₐ[K] E) ∧
        (letI : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
         ∃ (w : HeightOneSpectrum (integralClosure A E)) (hw : w.asIdeal.LiesOver v.asIdeal),
           ((w.asIdeal.ramificationIdx A = p*L ∧ w.asIdeal.inertiaDeg A = 1) ∨
            (w.asIdeal.ramificationIdx A = L ∧ w.asIdeal.inertiaDeg A = p ∧
              (letI := (Ideal.ResidueField.map v.asIdeal w.asIdeal
                (algebraMap A (integralClosure A E)) hw.over).toAlgebra
               IsPurelyInseparable v.asIdeal.ResidueField w.asIdeal.ResidueField))) ∧
           ∀ q ∈ v.asIdeal.primesOver (integralClosure A E), q = w.asIdeal) := by
  let V := v.valuation K
  let H := (WithZero.log (V f)).natAbs
  by_cases hdiv : p ∣ H
  · obtain ⟨a, ha⟩ := exists_best_frobenius_at_heightOne k v p f hf
    obtain ⟨a, hbest, hcase⟩ : ∃ a : K, (∀ b : K, V (f-a^p) ≤ V (f-b^p)) ∧
        (a = 0 ∨ V (f-a^p) < V f) := by
      by_cases hlt : V (f-a^p) < V f
      · exact ⟨a, ha, Or.inr hlt⟩
      · refine ⟨0, fun b => ?_, Or.inl rfl⟩
        simpa only [zero_pow hp.out.ne_zero, sub_zero] using (le_of_not_gt hlt).trans (ha b)
    rcases obstruction_of_best_frobenius v p hf hbest with ho | ⟨s, hs, ho⟩
    · have hclose : V (f-a^p) < V f := hcase.resolve_left (by
        rintro rfl
        exact hp.out.coprime_iff_not_dvd.mp (by simpa [hp.out.ne_zero, H, V] using ho) hdiv)
      obtain ⟨N, hN⟩ := eventually_branch_of_seed_order (Ω := Ω) p v hpole hclose hdiv
        (hp.out.coprime_iff_not_dvd.mp ho)
      refine ⟨N, fun L hLN hL => ?_⟩
      obtain ⟨E, hsep, hdeg, hφ, w, hw, he, hres, huniq⟩ := hN L hLN hL
      exact ⟨E, hsep, hdeg, hφ, w, hw, Or.inl ⟨he, hres⟩, huniq⟩
    · obtain ⟨N, hN⟩ := eventually_branch_of_seed_residue_with_purity (Ω := Ω) p v hpole hcase hs ho
      refine ⟨N, fun L hLN hL => ?_⟩
      obtain ⟨E, hsep, hdeg, hφ, w, hw, he, hres, huniq, hpure⟩ := hN L hLN hL
      exact ⟨E, hsep, hdeg, hφ, w, hw, Or.inr ⟨he, hres, hpure⟩, huniq⟩
  · refine ⟨max 7 (H+1), fun L hLN hL => ?_⟩
    obtain ⟨E, hsep, hdeg, hφ, w, hw, he, hres, huniq⟩ :=
      exists_branch_of_pole_order (Ω := Ω) p v hpole L hL (by omega) hdiv
        (show H < L by omega)
    exact ⟨E, hsep, hdeg, hφ, w, hw, Or.inl ⟨he, hres⟩, huniq⟩

end HereditaryAtomicity.PrimeCounterexample.BalancedCover
