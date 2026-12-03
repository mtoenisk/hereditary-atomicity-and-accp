import HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
import HereditaryAtomicity.PrimeCounterexample.MixedRotationCentralizer

/-! # The ordered-root twist over cubic parameter space

Project a fixed Frobenius twist to the parameter locus where the descended
orbit polynomials are simultaneously irreducible. Each nonempty fibre has
exactly the product of the geometric sheet degrees as its size.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Polynomial MixedSpecialization MixedFrobeniusDensity

noncomputable section

theorem isCycleOn_of_twistedFrame {A Y S : Type*} [Finite A] {lab : A → S} {μ : Y → S}
    {τ : Equiv.Perm A} {F : Equiv.Perm Y} (e : TwistedFrame lab μ τ F)
    (hτ : τ.IsCycleOn Set.univ) : F.IsCycleOn Set.univ := by
  refine ⟨F.bijective.bijOn_univ, fun x _ y _ => ?_⟩
  obtain ⟨a, rfl⟩ := e.val.val.surjective x
  obtain ⟨b, rfl⟩ := e.val.val.surjective y
  obtain ⟨j, hj⟩ := (hτ.2 (Set.mem_univ a) (Set.mem_univ b)).exists_nat_pow_eq
  have comm : Function.Semiconj e.val.val τ F := fun z => (e.property z).symm
  refine ⟨(j : ℤ), ?_⟩
  rw [zpow_natCast, ← hj, ← τ.iterate_eq_pow, ← F.iterate_eq_pow]
  exact (comm.iterate_right j a).symm

variable {K I : Type*} [Field K] [Fintype K] [Fintype I]

/-- The chart removes the leading-coefficient hyperplane and the discriminants
of the specialized orbit products. -/
abbrev SquarefreeCubics (O : I → K[X][X]) :=
  {c : Parameters K // c.2.2.2 ≠ 0 ∧ ∀ i, ((O i).eval (polynomial c)).Separable}

abbrev cubicRootSet (O : I → K[X][X]) (c : Parameters K) (i : I) :=
  let P := (O i).eval (polynomial c)
  P.rootSet P.SplittingField

/-- Points of the ordered-root twist, simultaneously over all residue orbits,
using the actual arithmetic Frobenius on each specialized splitting field. -/
abbrev CubicTwist (O : I → K[X][X]) (d r : I → ℕ)
    (μ : (c : SquarefreeCubics O) → (i : I) → cubicRootSet O c.val i → Fin (r i + 1))
    (g : (i : I) → OverRotation (d i) (r i)) :=
  (c : SquarefreeCubics O) × ((i : I) → TwistedFrame Prod.fst (μ c i) (g i).val
     (splittingFrobenius ((O i).eval (polynomial c.val))))

/-- Each twisted cubic lies above an irreducible cubic, with multiplicity
bounded by the product of the geometric degrees. The cycle criterion on the
concrete orbit products is supplied by `mem_tagged_cubics_iff`. -/
theorem card_cubicTwist_le (O : I → K[X][X]) (d r : I → ℕ)
    (μ : (c : SquarefreeCubics O) → (i : I) → cubicRootSet O c.val i → Fin (r i + 1))
    (g : (i : I) → OverRotation (d i) (r i)) (hd : ∀ i, 0 < d i)
    (hcycle : ∀ i, (g i).val.IsCycleOn Set.univ)
    (hgood : ∀ c : SquarefreeCubics O,
      (∀ i, (splittingFrobenius ((O i).eval (polynomial c.val))).IsCycleOn Set.univ) →
        c.val ∈ irreducibleCubics O) :
    Nat.card (CubicTwist O d r μ g) ≤ (irreducibleCubics O).card * ∏ i, d i := by
  let T (c : SquarefreeCubics O) := (i : I) → TwistedFrame Prod.fst (μ c i) (g i).val
    (splittingFrobenius ((O i).eval (polynomial c.val)))
  let C := (i : I) → frameCentralizer Prod.fst (g i).val
  let norm (c : SquarefreeCubics O) (he : Nonempty (T c)) : T c ≃ C :=
    Equiv.piCongrRight fun i => twistEquivCentralizer (he.some i)
  let lift (x : CubicTwist O d r μ g) : (irreducibleCubics O) × C :=
    (⟨x.1.val, hgood x.1 (fun i => isCycleOn_of_twistedFrame (x.2 i) (hcycle i))⟩,
      norm x.1 ⟨x.2⟩ x.2)
  have hinj : Function.Injective lift := by
    rintro ⟨c, e⟩ ⟨c', e'⟩ heq
    have hcc : c = c' := Subtype.ext (congrArg (fun z => z.1.val) heq)
    subst c'
    exact congrArg (Sigma.mk c) ((norm c ⟨e⟩).injective (congrArg Prod.snd heq))
  have hc := Nat.card_le_card_of_injective lift hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥(irreducibleCubics O)), Fintype.card_coe,
    card_joint_centralizer d r hd g hcycle] at hc
  exact hc

variable {ι : Type*} [Fintype ι] (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)] [∀ i, IsGalois K (L i)]

/-- A lower estimate for a single ordered-root twist implies Entin's
half-main-term bound on the simultaneous tagged specialization count. -/
theorem tagged_entin_bound_of_twist (e w : (i : I) → L i) (h : (i : I) → ι → L i)
    (slot : ι → ℕ) {m n : ℕ} (hn : 6 < n) (hs : ∀ j, slot j < n)
    (d r : I → ℕ) (g : (i : I) → OverRotation (d i) (r i)) (hd : ∀ i, 0 < d i)
    (hcycle : ∀ i, (g i).val.IsCycleOn Set.univ)
    (μ : let O := labelOrbit (K := K) L e w h slot m n
      (c : SquarefreeCubics O) → (i : I) → cubicRootSet O c.val i → Fin (r i + 1))
    (hpoints : (Nat.card K)^4 ≤
      2 * Nat.card (CubicTwist (labelOrbit (K := K) L e w h slot m n) d r μ g)) :
    (Nat.card K)^4 ≤ 2 * (∏ i, d i) *
      (irreducibleCubics (labelOrbit (K := K) L e w h slot m n)).card := by
  let O := labelOrbit (K := K) L e w h slot m n
  have hb := card_cubicTwist_le O d r μ g hd hcycle fun c hc =>
    (mem_tagged_cubics_iff L e w h slot hn hs c.val).mpr
      ⟨c.property.1, fun i => ⟨c.property.2 i, hc i⟩⟩
  exact hpoints.trans ((Nat.mul_le_mul_left 2 hb).trans_eq (by ac_rfl))

end
end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
