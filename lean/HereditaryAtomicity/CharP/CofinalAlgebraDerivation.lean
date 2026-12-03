import HereditaryAtomicity.CharP.CofinalAlgebraUnion
import HereditaryAtomicity.CharP.CofinalDerivation

/-!
# The actual Euler derivation of the COFINAL source union

Every stage lies in the actual coordinate field.  The constructed derivation
has a source-valued coefficient after factoring out the stage generator.
-/

namespace HereditaryAtomicity.CharP.Cofinal
noncomputable section

variable (R : Type*) [CommRing R] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
local instance : CharP (FractionRing R) p := IsFractionRing.charP_of_isFractionRing R p

/-- Stage differentiation is an ordinary polynomial computation: after
removing one generator, its derivative coefficient remains in the stage. -/
theorem stage_derivative (S : Subring R) (δ : Derivation ℤ S (FractionRing R))
    {t : R} (hstage : (stage R p t).toSubring ≤ S)
    (hconstant : ∀ c : coefficientRing R p,
      δ ⟨c, hstage (coefficient_mem_stage R p t c.property)⟩ = 0)
    (hgenerator : δ ⟨t, hstage (generator_mem_stage R p t)⟩ =
      algebraMap R (FractionRing R) t)
    {a : R} (ha : a ∈ stage R p t) :
    ∃ r : R, r ∈ stage R p t ∧
      δ ⟨a, hstage ha⟩ = algebraMap R (FractionRing R) (t * r) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1, (stage R p _).one_mem, by simpa only [mul_one] using hgenerator⟩
  | algebraMap c =>
    exact ⟨0, (stage R p t).zero_mem, by simpa only [mul_zero, map_zero, Algebra.algebraMap_ofSubsemiring_apply] using hconstant c⟩
  | @add x y hx hy ihx ihy =>
    obtain ⟨r, hr, hδr⟩ := ihx
    obtain ⟨s, hs, hδs⟩ := ihy
    refine ⟨r + s, (stage R p t).add_mem hr hs, ?_⟩
    change δ (⟨x, hstage hx⟩ + ⟨y, hstage hy⟩) = _
    rw [map_add, hδr, hδs, mul_add, map_add]
  | @mul x y hx hy ihx ihy =>
    obtain ⟨r, hr, hδr⟩ := ihx
    obtain ⟨s, hs, hδs⟩ := ihy
    refine ⟨x * s + y * r,
      (stage R p t).add_mem ((stage R p t).mul_mem hx hs)
        ((stage R p t).mul_mem hy hr), ?_⟩
    change δ (⟨x, hstage hx⟩ * ⟨y, hstage hy⟩) = _
    rw [Derivation.leibniz, hδr, hδs]
    simp only [Algebra.smul_def]
    change algebraMap R (FractionRing R) x * algebraMap R (FractionRing R) (t * s) +
      algebraMap R (FractionRing R) y * algebraMap R (FractionRing R) (t * r) = _
    simp only [map_mul, map_add]
    ring

/-- Every source stage maps into the actual single-coordinate field. -/
theorem stage_mem_coordinateField (π y₀ y : R) {a : R}
    (ha : a ∈ stage R p (generator R p π y₀ y)) :
    algebraMap R (FractionRing R) a ∈
      coordinateField (FractionRing R) p (algebraMap R (FractionRing R) π) := by
  let L := coordinateField (FractionRing R) p (algebraMap R (FractionRing R) π)
  have hc (c : coefficientRing R p) : algebraMap R (FractionRing R) (c : R) ∈ L := by
    exact L.algebraMap_mem ⟨_, c.property⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    simp only [generator, map_mul, map_pow]
    exact L.mul_mem (L.mul_mem
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
      (by simpa only [map_pow] using hc ⟨y₀ ^ p, pow_mem_coefficientRing R p y₀⟩))
      (by simpa only [map_pow] using hc ⟨y ^ p, pow_mem_coefficientRing R p y⟩)
  | algebraMap c => exact hc c
  | add x y _ _ ihx ihy => simpa only [map_add] using L.add_mem ihx ihy
  | mul x y _ _ ihx ihy => simpa only [map_mul] using L.mul_mem ihx ihy

variable {ι : Type*} [Nonempty ι] (π y₀ : R) (y : ι → R)
  (hdir : ∀ i j, ∃ k, y k ∣ y i ∧ y k ∣ y j)

include hdir

 theorem sourceRing_mem_coordinateField (a : sourceRing R p π y₀ y) :
    algebraMap (sourceRing R p π y₀ y) (FractionRing R) a ∈
      coordinateField (FractionRing R) p (algebraMap R (FractionRing R) π) := by
  obtain ⟨i, hi⟩ := (mem_sourceRing R p π y₀ y hdir).mp a.property
  exact stage_mem_coordinateField R p π y₀ (y i) hi

/-- The canonical derivation of the actual directed source union. -/
def unionDerivation (hπ : algebraMap R (FractionRing R) π ∉ pthPowers (FractionRing R) p) :
    Derivation ℤ (sourceRing R p π y₀ y) (FractionRing R) :=
  sourceDerivation (FractionRing R) p (sourceRing R p π y₀ y)
    (algebraMap R (FractionRing R) π) hπ (sourceRing_mem_coordinateField R p π y₀ y hdir)

 theorem unionDerivation_constant
    (hπ : algebraMap R (FractionRing R) π ∉ pthPowers (FractionRing R) p)
    (c : coefficientRing R p) :
    unionDerivation R p π y₀ y hdir hπ
      ⟨c, coefficient_mem_sourceRing R p π y₀ y c.property⟩ = 0 :=
  sourceDerivation_constant _ _ _ _ _ _ _ c.property

 theorem unionDerivation_generator
    (hπ : algebraMap R (FractionRing R) π ∉ pthPowers (FractionRing R) p) (i : ι) :
    unionDerivation R p π y₀ y hdir hπ
      ⟨generator R p π y₀ (y i), generator_mem_sourceRing R p π y₀ y i⟩ =
        algebraMap R (FractionRing R) (generator R p π y₀ (y i)) := by
  apply sourceDerivation_eigenvector _ _ _ _ _ _ _
    ((algebraMap R (FractionRing R) y₀) ^ p * (algebraMap R (FractionRing R) (y i)) ^ p)
  · exact (pthPowers (FractionRing R) p).mul_mem
      (pow_mem_pthPowers _ _ _) (pow_mem_pthPowers _ _ _)
  · change algebraMap R (FractionRing R) (generator R p π y₀ (y i)) = _
    simp only [generator, map_mul, map_pow, mul_assoc]

 theorem unionDerivation_stage
    (hπ : algebraMap R (FractionRing R) π ∉ pthPowers (FractionRing R) p)
    (i : ι) {a : R} (ha : a ∈ stage R p (generator R p π y₀ (y i))) :
    ∃ r : R, r ∈ stage R p (generator R p π y₀ (y i)) ∧
      unionDerivation R p π y₀ y hdir hπ ⟨a, stage_le_sourceRing R p π y₀ y i ha⟩ =
        algebraMap R (FractionRing R) (generator R p π y₀ (y i) * r) :=
  stage_derivative R p _ _ (stage_le_sourceRing R p π y₀ y i)
    (unionDerivation_constant R p π y₀ y hdir hπ)
    (unionDerivation_generator R p π y₀ y hdir hπ i) ha

/-- The stage derivative statement for an element already bundled in the source. -/
theorem unionDerivation_stage_element
    (hπ : algebraMap R (FractionRing R) π ∉ pthPowers (FractionRing R) p)
    (i : ι) (a : sourceRing R p π y₀ y)
    (ha : (a : R) ∈ stage R p (generator R p π y₀ (y i))) :
    ∃ r : R, unionDerivation R p π y₀ y hdir hπ a =
      algebraMap R (FractionRing R) (generator R p π y₀ (y i) * r) := by
  obtain ⟨r, _, hr⟩ := unionDerivation_stage R p π y₀ y hdir hπ i ha
  exact ⟨r, hr⟩

/-- The whole source derivative is contained in the original principal ideal
`y₀ R`. This also covers derivatives of source units. -/
theorem unionDerivation_mem_principal
    (hπ : algebraMap R (FractionRing R) π ∉ pthPowers (FractionRing R) p)
    (a : sourceRing R p π y₀ y) :
    ∃ r : R, unionDerivation R p π y₀ y hdir hπ a =
      algebraMap R (FractionRing R) (y₀ * r) := by
  obtain ⟨i, hi⟩ := (mem_sourceRing R p π y₀ y hdir).mp a.property
  obtain ⟨r, hr⟩ := unionDerivation_stage_element R p π y₀ y hdir hπ i a hi
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  refine ⟨π * y₀ ^ n * (y i) ^ p * r, ?_⟩
  rw [hr]
  congr 1
  simp only [generator, hn, pow_succ]
  ring

end
end HereditaryAtomicity.CharP.Cofinal
