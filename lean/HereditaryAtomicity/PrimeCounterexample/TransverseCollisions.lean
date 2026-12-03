import HereditaryAtomicity.PrimeCounterexample.TwoEndpointProtected
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Pi

/-! # Finite transverse exclusions for simultaneous zero coordinates -/

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection

open MixedProjection Polynomial
open scoped Matrix Classical

variable {Ω : Type*} [Field Ω]

/-- Tuples satisfying s prescribed power equations at s distinct
Vandermonde forms constitute a finite set, over any test field. -/
theorem finite_transverse_solutions {s : ℕ} (θ c : Fin s → Ω) (N : Fin s → ℕ)
    (hθ : Function.Injective θ) (hN : ∀ j, 0 < N j) :
    {u : Fin s → Ω | ∀ j, transverseForm (RingHom.id Ω) (θ j) u ^ N j = c j}.Finite := by
  let V := Matrix.vandermonde θ
  have hv : Function.Injective V.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    (V.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hθ)))
  let roots (j : Fin s) := {x : Ω | x ^ N j = c j}
  have hroot (j : Fin s) : (roots j).Finite := by
    simpa only [roots, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using
      (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero (hN j) (c j)))
  apply ((Set.Finite.pi hroot).preimage hv.injOn).subset
  intro u hu j _
  simpa only [roots, Set.mem_ofPred_eq, V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply,
    transverseForm, RingHom.id_apply] using hu j

/-- Values of the new cubic constant term that could produce a collision
with some s earlier ordinary steps. For s=0 the previous tuple is empty. -/
def excludedTransverseValues {s : ℕ} (θ : ℕ → Ω) (N : ℕ → ℕ) (c : ℕ → Ω) (i : ℕ) : Set Ω :=
  ⋃ a : Fin s ↪ Fin i, (fun u : Fin s → Ω => transverseForm (RingHom.id Ω) (θ i) u ^ N i) ''
    {u | ∀ j, transverseForm (RingHom.id Ω) (θ (a j)) u ^ N (a j) = c (a j)}

theorem finite_excludedTransverseValues (s : ℕ) (θ : ℕ → Ω) (N : ℕ → ℕ) (c : ℕ → Ω) (i : ℕ)
    (hθ : Set.InjOn θ (Finset.range i)) (hN : ∀ j < i, 0 < N j) :
    (excludedTransverseValues (s := s) θ N c i).Finite := by
  apply Set.finite_iUnion
  intro a
  refine (finite_transverse_solutions _ _ _ ?_ (fun j => hN _ (a j).isLt)).image _
  intro j l he
  exact a.injective (Fin.ext (hθ (Finset.mem_range.mpr (a j).isLt) (Finset.mem_range.mpr (a l).isLt) he))

/-- Every embedding of the constants induced by an automorphism of the
geometric field transports the same forbidden set. -/
theorem excludedTransverseValues_conjugate {s : ℕ} (θ : ℕ → Ω) (N : ℕ → ℕ) (c : ℕ → Ω)
    (i : ℕ) (σ : Ω ≃+* Ω) (z : Ω) :
    σ z ∈ excludedTransverseValues (s := s) (σ ∘ θ) N (σ ∘ c) i ↔
      z ∈ excludedTransverseValues (s := s) θ N c i := by
  have equiv (τ : Ω ≃+* Ω) (q : Ω) (u : Fin s → Ω) :
      τ (transverseForm (RingHom.id Ω) q u) =
        transverseForm (RingHom.id Ω) (τ q) (τ ∘ u) := by
    simp [transverseForm, map_sum]
  constructor
  · rintro h
    obtain ⟨a,u,hu,he⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨a,σ.symm ∘ u,?_,?_⟩
    · intro j
      have hh := congrArg σ.symm (hu j)
      simpa only [Function.comp_apply, map_pow, equiv, σ.symm_apply_apply] using hh
    · have hh := congrArg σ.symm he
      simpa only [Function.comp_apply, map_pow, equiv, σ.symm_apply_apply] using hh
  · rintro h
    obtain ⟨a,u,hu,he⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨a,σ ∘ u,?_,?_⟩
    · intro j
      simpa only [Function.comp_apply, map_pow, equiv] using congrArg σ (hu j)
    · simpa only [Function.comp_apply, map_pow, equiv] using congrArg σ he

/-- Avoiding the finitely many values at every new stage bounds the number
of matching transverse equations by s, simultaneously on every finite
prefix and at every test tuple. -/
theorem transverse_collision_card_le (s : ℕ) (θ : ℕ → Ω) (N : ℕ → ℕ) (c : ℕ → Ω)
    (avoid : ∀ i, c i ∉ excludedTransverseValues (s := s) θ N c i)
    (u : Fin s → Ω) (T : Finset ℕ) :
    (T.filter (fun i => transverseForm (RingHom.id Ω) (θ i) u ^ N i = c i)).card ≤ s := by
  let B := T.filter (fun i => transverseForm (RingHom.id Ω) (θ i) u ^ N i = c i)
  by_contra! h
  have hB : s+1 ≤ B.card := h
  let j := B.orderEmbOfCardLe hB
  have hj (l : Fin (s+1)) : transverseForm (RingHom.id Ω) (θ (j l)) u ^ N (j l) = c (j l) :=
    (Finset.mem_filter.mp (B.orderEmbOfCardLe_mem hB l)).2
  let t := j (Fin.last s)
  let a : Fin s ↪ Fin t := ⟨fun l => ⟨j l.castSucc,j.strictMono (Fin.castSucc_lt_last l)⟩,
    fun x y h => Fin.castSucc_injective _ (j.injective (congrArg Fin.val h))⟩
  apply avoid t
  exact Set.mem_iUnion.mpr ⟨a,u,(fun l => hj l.castSucc),hj (Fin.last s)⟩

/-- At a simultaneous axis zero, evaluating the actual ordinary equation
at the point identifies the transverse right side with the constant term
of the newly chosen cubic. -/
theorem point_axis_forces_constant {D k : Type*} [CommRing D] [Field k] [Algebra k D]
    (f : D →+* Ω) (slots : Finset ℕ) (a : ℕ → D) (hslots : ∀ j ∈ slots, 0 < j)
    (c₀ c₁ c₂ c₃ : k) (x y w : D) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrel : x^m+y^n + (oldTagged slots a ((MixedOrdinary.cubic c₀ c₁ c₂ c₃).map
      (algebraMap k D))).eval y = w) (hx : f x = 0) (hy : f y = 0) :
    f w = f (algebraMap k D c₀) := by
  have hp := congrArg f hrel
  rw [map_add, map_add, map_pow, map_pow, hx, hy, zero_pow hm.ne', zero_pow hn.ne',
    zero_add, zero_add, ← Polynomial.eval_map_apply, hy, ← coeff_zero_eq_eval_zero, coeff_map] at hp
  rw [← hp]
  congr 1
  have hzero : 0 ∉ slots := fun h => (Nat.lt_irrefl 0) (hslots 0 h)
  simp [oldTagged, MixedOrdinary.cubic, finsetSum_coeff, coeff_add, hzero]

/-- The point-count input for two-endpoint separation follows from the
chronological exclusions and the necessary transverse equation at a
simultaneous axis zero. -/
theorem point_collision_card_le {D : Type*} [CommRing D] (f : D →+* Ω) (x y : ℕ → D)
    {s : ℕ} (θ : ℕ → Ω) (N : ℕ → ℕ) (c : ℕ → Ω) (u : Fin s → Ω)
    (avoid : ∀ i, c i ∉ excludedTransverseValues (s := s) θ N c i)
    (haxis : ∀ i, f (y i) = 0 → f (x i) = 0 →
      transverseForm (RingHom.id Ω) (θ i) u ^ N i = c i) (T : Finset ℕ) :
    (T.filter (fun i => f (y i) = 0 ∧ f (x i) = 0)).card ≤ s := by
  apply le_trans _ (transverse_collision_card_le s θ N c avoid u T)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,h₁,h₂⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,haxis i h₁ h₂⟩

/-- For the actual sequence of tagged ordinary equations, the forbidden
cubic constants give the collision bound consumed by two-colour block
separation. The coordinate map can induce any embedding of the constants. -/
theorem point_collision_card_le_of_ordinary
    {D k : Type*} [CommRing D] [Field k] [Algebra k D] (f : D →+* Ω)
    {s : ℕ} (θ c₀ c₁ c₂ c₃ : ℕ → k) (N m n : ℕ → ℕ) (u : Fin s → D)
    (x y : ℕ → D) (slots : ℕ → Finset ℕ) (a : ℕ → ℕ → D)
    (hslots : ∀ i j, j ∈ slots i → 0 < j) (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (hr : ∀ i, x i ^ m i + y i ^ n i +
      (oldTagged (slots i) (a i) ((MixedOrdinary.cubic (c₀ i) (c₁ i) (c₂ i) (c₃ i)).map
        (algebraMap k D))).eval (y i) = (MixedOrdinary.transverse (θ i) u) ^ N i)
    (avoid : ∀ i, f (algebraMap k D (c₀ i)) ∉ excludedTransverseValues (s := s)
      (fun j => f (algebraMap k D (θ j))) N (fun j => f (algebraMap k D (c₀ j))) i)
    (T : Finset ℕ) : (T.filter (fun i => f (y i) = 0 ∧ f (x i) = 0)).card ≤ s := by
  apply point_collision_card_le f x y _ N _ (fun j => f (u j)) avoid _ T
  intro i hy hx
  have h := point_axis_forces_constant f (slots i) (a i) (hslots i)
    (c₀ i) (c₁ i) (c₂ i) (c₃ i) (x i) (y i) _ (hm i) (hn i) (hr i) hx hy
  simpa only [map_pow, MixedOrdinary.transverse, map_sum, map_mul, transverseForm, RingHom.id_apply] using h

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection
