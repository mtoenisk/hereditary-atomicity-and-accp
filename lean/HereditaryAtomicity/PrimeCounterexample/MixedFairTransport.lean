import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveRepair

/-! # Reading a repair certificate on the original certified run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
  {S : Subring U} {u : Fin s → S} {ι : Type*} [Fintype ι] {a : ι → S}
  {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
  {Q : ∀ i, State p S i → Type*} {G : Policy u a ha Q}
  {eligible : ∀ i, State p S i → U → Prop}
  {source target : ∀ i (Z : State p S i) (r : Round u a ha Z), U → Refinement r.chosen.next → Prop}

/-- Read the algebraic children from a more detailed post-ordinary
certificate while keeping every arithmetic stage and every job. -/
def FairRun.mapRepair (V : FairRun G eligible source)
    (f : ∀ i (Z : State p S i) (r : Round u a ha Z) (z : U) (P : Refinement r.chosen.next),
      source i Z r z P → target i Z r z P) : FairRun G eligible target where
  toCertifiedRun := V.toCertifiedRun
  job := V.job
  repaired i z hz := f i _ _ z _ (V.repaired i z hz)
  eligible_at := V.eligible_at
  unique := V.unique
  fair := V.fair

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
