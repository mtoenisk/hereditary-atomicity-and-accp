import HereditaryAtomicity.PrimeCounterexample.MixedOrbitRootTwistCount
import HereditaryAtomicity.PrimeCounterexample.MixedChebotarevCubics

/-! # Twisted Frobenius frames of the tagged cubics

The root equations are evaluated in the splitting field of each descended
polynomial after extending constants to its label field. Its residue labels
are determined by the conjugate factor vanishing at each root. The resulting
count is exactly the tagged irreducible cubic count times the geometric
degrees, without any choice of a reference frame.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Polynomial Module MixedSpecialization MixedFrobeniusDensity MixedOrbitRootLabels
open scoped Polynomial
noncomputable section

section RootFields

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Frames in a common finite field containing the label field and every root
of the descended polynomial. The canonical embedding goes through L. -/
def orbitRootTwist {P : K[X]} {Q : L[X]} (hf : IsOrbitProduct P Q) (hs : P.Separable)
    (d : ℕ) : Type _ :=
  let E := (P.map (algebraMap K L)).SplittingField
  let : Finite L := Module.finite_of_finite K
  let : Finite E := Module.finite_of_finite L
  let : Fintype E := Fintype.ofFinite E
  let r := finrank K L - 1
  let hr : finrank K L = r+1 := (Nat.sub_add_cancel finrank_pos).symm
  TwistedRootFrame P Prod.fst (numberedLabel hf hs (E := E) hr) (cyclicRotation d r).val 1

instance finiteOrbitRootTwist {P : K[X]} {Q : L[X]} (hf : IsOrbitProduct P Q) (hs : P.Separable)
    (d : ℕ) : Finite (orbitRootTwist hf hs d) := by
  unfold orbitRootTwist
  infer_instance

/-- Exact multiplicity of the actual root equations in the chosen common splitting field. -/
theorem card_orbitRootTwist {P : K[X]} {Q : L[X]} (hf : IsOrbitProduct P Q) (hs : P.Separable)
    {d : ℕ} (hm : Q.IsMonicOfDegree d) (hd : 0 < d) :
    Nat.card (orbitRootTwist hf hs d) = @ite ℕ (Irreducible P) (Classical.propDecidable _) d 0 := by
  let E := (P.map (algebraMap K L)).SplittingField
  let : Finite L := Module.finite_of_finite K
  let : Finite E := Module.finite_of_finite L
  let : Fintype E := Fintype.ofFinite E
  have hsp : (P.map (algebraMap K E)).Splits := by
    rw [IsScalarTower.algebraMap_eq K L E, ← map_map]
    exact SplittingField.splits _
  have hr : finrank K L = (finrank K L - 1)+1 := (Nat.sub_add_cancel finrank_pos).symm
  exact card_cyclic_orbit_rootFrames hf hs hsp hm.monic hr hm.natDegree_eq hd

end RootFields

section Cubics

variable {K I : Type*} [Field K] [Fintype K] [Fintype I]
  (L : I → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  [∀ i, FiniteDimensional K (L i)] [∀ i, IsGalois K (L i)]

/-- The total space of the q-power twisted root equations over the squarefree
cubic parameter chart. Its data are determined by the geometric graphs. -/
def orbitCubicTwist (G : (i : I) → (L i)[X][X]) (d : I → ℕ) : Type _ :=
  let O i := orbitPolynomial K (G i)
  (c : SquarefreeCubics O) × ((i : I) →
    orbitRootTwist (orbit_specialization_map (G i) _ (orbitPolynomial_map (G i)) (polynomial c.val))
      (c.property.2 i) (d i))

private def irreducibleCubicEquiv (O : I → K[X][X]) :
    {c : SquarefreeCubics O // ∀ i, Irreducible ((O i).eval (polynomial c.val))} ≃
      ↥(irreducibleCubics O) where
  toFun c := ⟨c.val.val, mem_irreducibleCubics.mpr ⟨c.val.property.1, c.property⟩⟩
  invFun c :=
    let h := mem_irreducibleCubics.mp c.property
    ⟨⟨c.val, h.1, fun i => PerfectField.separable_of_irreducible (h.2 i)⟩, h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For any orbit graphs with constant positive geometric degrees, the exact
twisted root-frame count over the cubic chart is the irreducible cubic count
multiplied by these degrees. -/
theorem card_orbitCubicTwist (G : (i : I) → (L i)[X][X]) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hm : ∀ (c : Parameters K) (i : I),
      ((G i).eval ((polynomial c).map (algebraMap K (L i)))).IsMonicOfDegree (d i)) :
    Nat.card (orbitCubicTwist (K := K) L G d) =
      (irreducibleCubics (fun i => orbitPolynomial K (G i))).card * ∏ i, d i := by
  classical
  let O i := orbitPolynomial K (G i)
  let : Fintype (SquarefreeCubics O) := Fintype.ofFinite _
  let T (c : SquarefreeCubics O) (i : I) :=
    orbitRootTwist (orbit_specialization_map (G i) _ (orbitPolynomial_map (G i)) (polynomial c.val))
      (c.property.2 i) (d i)
  have (c : SquarefreeCubics O) (i : I) : Finite (T c i) := finiteOrbitRootTwist _ _ _
  have hx := card_joint_fibres T (fun c i => Irreducible ((O i).eval (polynomial c.val))) d
    (fun c i => card_orbitRootTwist _ _ (hm c.val i) (hd i))
  rw [Nat.card_congr (irreducibleCubicEquiv O), Nat.card_eq_fintype_card
    (α := ↥(irreducibleCubics O)), Fintype.card_coe] at hx
  exact hx

variable {ι : Type*} [Fintype ι]

/-- The tagged graphs used in the ordinary-stage specialization, prior to
descending their orbit products. -/
def taggedOrbitGraphs (e w : (i : I) → L i) (h : (i : I) → ι → L i) (slot : ι → ℕ)
    (m n : ℕ) (i : I) : (L i)[X][X] :=
  graph (e i) (w i) (X^5 + X^6 + ∑ j, C (h i j) * X^slot j) m n

open Classical in
/-- The exact geometric multiplier for the mixed-pole construction is n
over a vanishing endpoint and m+n at each remaining orbit. -/
theorem card_tagged_cubic_twist (e w : (i : I) → L i) (h : (i : I) → ι → L i) (slot : ι → ℕ)
    {m n : ℕ} (hn : 6 < n) (hs : ∀ j, slot j < n) :
    let d i := if e i = 0 then n else m+n
    Nat.card (orbitCubicTwist (K := K) L (taggedOrbitGraphs L e w h slot m n) d) =
      (irreducibleCubics (labelOrbit (K := K) L e w h slot m n)).card * ∏ i, d i := by
  classical
  dsimp only
  apply card_orbitCubicTwist
  · intro i
    split <;> omega
  · intro c i
    let φ := algebraMap K (L i)
    have hc : (polynomial c).map φ = MixedOrdinary.cubic (φ c.1) (φ c.2.1)
        (φ c.2.2.1) (φ c.2.2.2) := by simp [polynomial, MixedOrdinary.cubic]
    rw [taggedOrbitGraphs, hc, eval_graph_cubic]
    exact taggedFibre_isMonicOfDegree _ _ _ _ _ _ _ _ hn hs

open Classical in
/-- Entin's half-main-term input for the original specialization theorem is
equivalent to a lower bound on this canonical family of twisted frames. -/
theorem tagged_entin_iff_twisted_half_count (e w : (i : I) → L i) (h : (i : I) → ι → L i)
    (slot : ι → ℕ) {m n : ℕ} (hn : 6 < n) (hs : ∀ j, slot j < n) :
    let d i := if e i = 0 then n else m+n
    (Nat.card K)^4 ≤ 2 * (∏ i, d i) * (irreducibleCubics (labelOrbit (K := K) L e w h slot m n)).card ↔
      (Nat.card K)^4 ≤ 2 * Nat.card
        (orbitCubicTwist (K := K) L (taggedOrbitGraphs L e w h slot m n) d) := by
  classical
  dsimp only
  rw [card_tagged_cubic_twist L e w h slot hn hs]
  simp only [Nat.mul_left_comm, Nat.mul_comm]

end Cubics
end
end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
