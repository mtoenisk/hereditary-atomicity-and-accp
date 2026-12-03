import HereditaryAtomicity.CharP.CofinalAlgebra

/-!
# The directed source union in COFINAL

The supremum below is literally the union of the polynomial stages.  A finite
collection of source elements is captured in one stage, without any restriction
on the cardinality of the index type.
-/

namespace HereditaryAtomicity.CharP.Cofinal
noncomputable section

variable (R : Type*) [CommRing R] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
variable {ι : Type*} (π y₀ : R) (y : ι → R)

/-- The actual COFINAL subring of the original source. -/
def sourceRing : Subring R :=
  ⨆ i, (stage R p (generator R p π y₀ (y i))).toSubring

 theorem stage_le_sourceRing (i : ι) :
    (stage R p (generator R p π y₀ (y i))).toSubring ≤ sourceRing R p π y₀ y := by
  unfold sourceRing
  exact le_iSup (fun j : ι => (stage R p (generator R p π y₀ (y j))).toSubring) i

 theorem stages_directed
    (hdir : ∀ i j, ∃ k, y k ∣ y i ∧ y k ∣ y j) :
    Directed (· ≤ ·) (fun i => (stage R p (generator R p π y₀ (y i))).toSubring) := by
  intro i j
  obtain ⟨k, hki, hkj⟩ := hdir i j
  exact ⟨k, stage_le_of_dvd R p π y₀ hki, stage_le_of_dvd R p π y₀ hkj⟩

 theorem mem_sourceRing [Nonempty ι]
    (hdir : ∀ i j, ∃ k, y k ∣ y i ∧ y k ∣ y j) {a : R} :
    a ∈ sourceRing R p π y₀ y ↔ ∃ i, a ∈ stage R p (generator R p π y₀ (y i)) :=
  Subring.mem_iSup_of_directed (stages_directed R p π y₀ y hdir)

 theorem coefficient_mem_sourceRing [Nonempty ι] {c : R}
    (hc : c ∈ coefficientRing R p) : c ∈ sourceRing R p π y₀ y := by
  let i : ι := Classical.choice inferInstance
  exact stage_le_sourceRing R p π y₀ y i (coefficient_mem_stage R p _ hc)

 theorem generator_mem_sourceRing (i : ι) :
    generator R p π y₀ (y i) ∈ sourceRing R p π y₀ y :=
  stage_le_sourceRing R p π y₀ y i (generator_mem_stage R p _)

/-- Every finite set in the source union lies in a single actual stage. -/
theorem finite_capture [Nonempty ι]
    (hdir : ∀ i j, ∃ k, y k ∣ y i ∧ y k ∣ y j)
    (s : Finset R) (hs : ∀ a ∈ s, a ∈ sourceRing R p π y₀ y) :
    ∃ i, ∀ a ∈ s, a ∈ stage R p (generator R p π y₀ (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.choice inferInstance, by simp⟩
  | @insert a s has ih =>
    obtain ⟨i, hi⟩ := (mem_sourceRing R p π y₀ y hdir).mp (hs a (Finset.mem_insert_self _ _))
    obtain ⟨j, hj⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
    obtain ⟨k, hki, hkj⟩ := hdir i j
    refine ⟨k, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact stage_le_of_dvd R p π y₀ hki hi
    · exact stage_le_of_dvd R p π y₀ hkj (hj b hb)

/-- Finite families can be captured directly, including factors with repetition. -/
theorem finite_family_capture [Nonempty ι]
    (hdir : ∀ i j, ∃ k, y k ∣ y i ∧ y k ∣ y j)
    {α : Type*} [Finite α] (a : α → sourceRing R p π y₀ y) :
    ∃ i, ∀ j, (a j : R) ∈ stage R p (generator R p π y₀ (y i)) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨i, hi⟩ := finite_capture R p π y₀ y hdir
    (Finset.univ.image fun j => (a j : R)) (by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (a j).property)
  exact ⟨i, fun j => hi _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩

omit [IsDomain R] [Fact p.Prime] [CharP R p] in
/-- The geometric source ratios give precisely the generator identity needed
for division in the refined stage. -/
theorem generator_refinement {u v z e F : R} (hu : u = v * e) (hv : v = z * F) :
    generator R p π y₀ u = F ^ p * (e ^ p * generator R p π y₀ z) := by
  simp only [generator, hu, hv, mul_pow]
  ring

/-- Division is performed inside the literal source union, using only the
actual source quotient and two source divisibility equations. -/
theorem sourceRing_division {i j k : ι} {F e a w : R} (hF : F ≠ 0)
    (hij : y i = y j * e) (hjk : y j = y k * F)
    (ha : a ∈ stage R p (generator R p π y₀ (y i))) (haw : a = F ^ p * w) :
    w ∈ sourceRing R p π y₀ y :=
  stage_le_sourceRing R p π y₀ y k
    (stage_division R p hF (generator_refinement R p π y₀ hij hjk) ha haw)

end
end HereditaryAtomicity.CharP.Cofinal
