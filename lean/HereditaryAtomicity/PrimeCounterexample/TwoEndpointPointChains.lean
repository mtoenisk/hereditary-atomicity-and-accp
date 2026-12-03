import HereditaryAtomicity.PrimeCounterexample.TwoEndpointScheduledSurvival

/-! # Strict chains from the two sheets without a pole-length hypothesis -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run

open CharTwoCounterexample Factorization

variable {U F k σ : Type*} [Field U] [Field F] [IsAlgClosed F] [Field k]
    {p : ℕ} {field : σ → IntermediateField k (AlgebraicClosure k)}
    {view : σ → Stage U} {eligible : σ → U → Prop} (T : Run field view eligible p F)

/-- Each of the two old endpoint loci has a point on every stage. Choosing
the other sheet at a fixed round kills that round's ratio on the entire union. -/
theorem ratio_zero_in_union
    (initial : ∀ b, ∃ P : (T.atStage 0).ring →+* F, P ((T.atStage 0).endpoint b) = 0)
    (i : ℕ) : ∃ Q : T.domain →+* F, Q (T.y i) = 0 := by
  have marks (j : ℕ) (b : Bool) : ∃ P : (T.atStage j).ring →+* F, P ((T.atStage j).endpoint b) = 0 := by
    induction j with
    | zero => exact initial b
    | succ j ih =>
      obtain ⟨P,hP⟩ := ih
      obtain ⟨Q,_,hQ⟩ := (T.ordinary j).lift_colour b P hP
      exact ⟨Q,hQ⟩
  obtain ⟨P,hP⟩ := marks i (decide (i%2=1))
  obtain ⟨Q,_,hQ⟩ := ((T.ordinary i).lifts P hP).2
  obtain ⟨g,hg⟩ := exists_extend_geometric_point_of_isIntegral (T.inc (i+1))
    (Subalgebra.inclusion_injective _) (T.inc_integral (i+1)) Q
  exact ⟨g,(RingHom.congr_fun hg _).trans hQ⟩

/-- The zero sheet makes every ratio a nonunit. The two sequences of
principal ideals obtained at even rounds are strictly increasing even
before any normalized size or atomicity is constructed. -/
theorem strict_chains_of_seed_points
    (hn : ∀ b, (T.atStage 0).endpoint b ≠ 0)
    (points : ∀ b, ∃ P : (T.atStage 0).ring →+* F, P ((T.atStage 0).endpoint b) = 0)
    (b : Bool) : HasStrictPrincipalIdealChainAt (T.ep 0 b) := by
  let e j := T.ep (2*j) b
  let t j := T.y (2*j+b.toNat)
  have recurrence (j : ℕ) : e j = e (j+1)*t j := by
    have h0 : decide (2*j%2=1)=false := by simp
    have h1 : decide ((2*j+1)%2=1)=true := by simp
    have heq : 2*(j+1)=2*j+1+1 := by omega
    cases b
    · have h := T.split (2*j)
      simp only [h0] at h
      dsimp only [e,t]
      rw [heq,T.keep _ (show false ≠ decide ((2*j+1)%2=1) by rw [h1]; decide)]
      exact h
    · have h := T.split (2*j+1)
      simp only [h1] at h
      dsimp only [e,t]
      rw [heq,← T.keep (2*j) (show true ≠ decide (2*j%2=1) by rw [h0]; decide)]
      exact h
  refine ⟨e,rfl,fun _ => T.ep_ne_zero hn _ _,strictMono_nat_of_lt_succ fun j => ?_⟩
  obtain ⟨Q,hQ⟩ := T.ratio_zero_in_union points (2*j+b.toNat)
  have hu : ¬IsUnit (t j) := fun h => (h.map Q).ne_zero hQ
  exact Ideal.span_singleton_lt_span_singleton.mpr ⟨T.ep_ne_zero hn _ _,t j,hu,recurrence j⟩

theorem not_weakACCP_of_seed_points
    (hn : ∀ b, (T.atStage 0).endpoint b ≠ 0)
    (points : ∀ b, ∃ P : (T.atStage 0).ring →+* F, P ((T.atStage 0).endpoint b) = 0)
    (shift : (T.atStage 0).endpoint true = (T.atStage 0).endpoint false - 1) :
    ¬ IsWeakACCP T.domain := by
  have h := T.strict_chains_of_seed_points hn points
  have he : T.ep 0 true = T.ep 0 false - 1 := by
    change T.inc 0 _ = T.inc 0 _ - 1
    rw [shift,map_sub,map_one]
  exact not_weakACCP_of_two_endpoints _ (h false) (he ▸ h true)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower.Run
