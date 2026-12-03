import HereditaryAtomicity.PrimeCounterexample.MixedSpecialization

/-!
# Distinct mixed label orbits give nonassociate Entin inputs

In the common algebraic closure, the residue-coordinate tuple distinguishes
the representatives of different Frobenius orbits, even after conjugating
one of them. Comparing a single geometric graph with the factors of a
descended orbit product gives the required pairwise nonassociation.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSpecialization

open Polynomial Module OrdinaryPresentation
open scoped Polynomial

variable {k L : Type*} [Field k] [Field L] {ι : Type*} [Fintype ι]

/-- One mixed graph with its ordered list of residue-field tags. -/
def taggedGraph (e w : k) (h : ι → k) (slot : ι → ℕ) (m n : ℕ) : k[X][X] :=
  graph e w (X^5 + X^6 + ∑ j, C (h j) * X^slot j) m n

theorem map_taggedGraph (φ : k →+* L) (e w : k) (h : ι → k) (slot : ι → ℕ) (m n : ℕ) :
    (taggedGraph e w h slot m n).map (mapRingHom φ) = taggedGraph (φ e) (φ w) (φ ∘ h) slot m n := by
  classical
  by_cases he : e = 0
  · simp [taggedGraph, graph, he, endpointZeroPolynomial, Polynomial.map_sum]
  · have hφ := (map_ne_zero_iff φ φ.injective).mpr he
    simp [taggedGraph, graph, he, hφ, ratioEliminant, Polynomial.map_sum]

open Classical in
theorem eval_zero_taggedGraph_isMonicOfDegree (e w : k) (h : ι → k) (slot : ι → ℕ)
    {m n : ℕ} (hn : 6 < n) (hs : ∀ j, slot j < n) :
    ((taggedGraph e w h slot m n).eval 0).IsMonicOfDegree (if e = 0 then n else m+n) := by
  have he := eval_graph_cubic e w h slot 0 0 0 0 m n
  simp only [MixedOrdinary.cubic, map_zero, zero_mul, add_zero] at he
  unfold taggedGraph
  rw [he]
  exact taggedFibre_isMonicOfDegree e w h slot 0 0 0 0 hn hs

/-- Distinct residue-coordinate tuples give nonassociate geometric graphs.
The endpoint and nonendpoint cases are distinguished by their degrees. -/
theorem not_associated_taggedGraphs (e₁ w₁ e₂ w₂ : k) (h₁ h₂ : ι → k) (hdiff : h₁ ≠ h₂)
    (slot : ι → ℕ) (hi : Function.Injective slot) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    ¬Associated (taggedGraph e₁ w₁ h₁ slot m n) (taggedGraph e₂ w₂ h₂ slot m n) := by
  classical
  intro ha
  have h₁m := eval_zero_taggedGraph_isMonicOfDegree (m := m) e₁ w₁ h₁ slot hn fun j => (hs j).2
  have h₂m := eval_zero_taggedGraph_isMonicOfDegree (m := m) e₂ w₂ h₂ slot hn fun j => (hs j).2
  have heq := eq_of_monic_of_associated h₁m.monic h₂m.monic (ha.map (evalRingHom (0 : k[X])))
  have he : (if e₁ = 0 then 0 else m) = (if e₂ = 0 then 0 else m) := by
    have hdeg := h₁m.natDegree_eq.symm.trans ((congrArg natDegree heq).trans h₂m.natDegree_eq)
    split_ifs at hdeg ⊢ <;> omega
  apply hdiff
  funext j
  have hc := congrArg (fun P : k[X] => P.coeff (slot j + (if e₁ = 0 then 0 else m))) heq
  change ((taggedGraph e₁ w₁ h₁ slot m n).eval 0).coeff _ =
    ((taggedGraph e₂ w₂ h₂ slot m n).eval 0).coeff _ at hc
  rw [show ((taggedGraph e₁ w₁ h₁ slot m n).eval 0).coeff _ = h₁ j from
    coeff_tag_of_zero_cubic e₁ w₁ h₁ slot hi j (hs j).1 (hs j).2, he] at hc
  exact hc.trans (coeff_tag_of_zero_cubic e₂ w₂ h₂ slot hi j (hs j).1 (hs j).2)

variable [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
variable {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω]

/-- The factors after embedding a residue field in a common overfield are
indexed by its embeddings over the constants. -/
theorem baseChange_orbitPolynomial (G : L[X][X]) :
    (orbitPolynomial k G).map (mapRingHom (algebraMap k Ω)) =
      ∏ σ : L ≃ₐ[k] L, G.map (mapRingHom ((algebraMap L Ω).comp σ.toRingHom)) := by
  rw [IsScalarTower.algebraMap_eq k L Ω, ← mapRingHom_comp, ← Polynomial.map_map,
    orbitPolynomial_map, Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro σ _
  rw [Polynomial.map_map, mapRingHom_comp]

variable {B : Type*} [Field B] [Algebra k B] [FiniteDimensional k B] [IsGalois k B]
  [Algebra B Ω] [IsScalarTower k B Ω]

/-- Distinct Frobenius orbits of the tag tuple give nonassociate polynomials
over the constants, also when the two residue fields have different degrees. -/
theorem not_associated_label_orbits (e₁ w₁ : L) (e₂ w₂ : B) (h₁ : ι → L) (h₂ : ι → B)
    (hsep : ∀ σ : B ≃ₐ[k] B, (algebraMap L Ω) ∘ h₁ ≠ ((algebraMap B Ω).comp σ.toRingHom) ∘ h₂)
    (slot : ι → ℕ) (hi : Function.Injective slot) {m n : ℕ} (hm : 0 < m) (hn : 6 < n)
    (hs : ∀ j, 6 < slot j ∧ slot j < n) :
    ¬Associated (orbitPolynomial k (taggedGraph e₁ w₁ h₁ slot m n))
      (orbitPolynomial k (taggedGraph e₂ w₂ h₂ slot m n)) := by
  classical
  let G := taggedGraph e₁ w₁ h₁ slot m n
  let H := taggedGraph e₂ w₂ h₂ slot m n
  let G₀ := G.map (mapRingHom (algebraMap L Ω))
  let factors (σ : B ≃ₐ[k] B) := H.map (mapRingHom ((algebraMap B Ω).comp σ.toRingHom))
  have hg : Irreducible G₀ := by
    change Irreducible ((taggedGraph ..).map (mapRingHom (algebraMap L Ω)))
    rw [map_taggedGraph]
    exact irreducible_graph _ _ _ hm
  intro ha
  have hd := _root_.map_dvd (mapRingHom (mapRingHom (algebraMap k Ω))) ha.dvd
  change (orbitPolynomial k G).map (mapRingHom (algebraMap k Ω)) ∣
    (orbitPolynomial k H).map (mapRingHom (algebraMap k Ω)) at hd
  rw [baseChange_orbitPolynomial, baseChange_orbitPolynomial] at hd
  have hfac : G₀ ∣ ∏ σ, factors σ := by
    apply dvd_trans _ hd
    have h := Finset.dvd_prod_of_mem
      (fun σ : L ≃ₐ[k] L => G.map (mapRingHom ((algebraMap L Ω).comp σ.toRingHom)))
      (Finset.mem_univ 1)
    exact h
  obtain ⟨σ, _, hdvd⟩ := (hg.prime.dvd_finsetProd_iff factors).mp hfac
  let ψ := (algebraMap B Ω).comp σ.toRingHom
  have hh : Irreducible (factors σ) := by
    change Irreducible ((taggedGraph e₂ w₂ h₂ slot m n).map (mapRingHom ψ))
    rw [map_taggedGraph]
    exact irreducible_graph _ _ _ hm
  have ha' := hg.associated_of_dvd hh hdvd
  change Associated ((taggedGraph e₁ w₁ h₁ slot m n).map (mapRingHom (algebraMap L Ω)))
    ((taggedGraph e₂ w₂ h₂ slot m n).map (mapRingHom ψ)) at ha'
  rw [map_taggedGraph, map_taggedGraph] at ha'
  exact not_associated_taggedGraphs _ _ _ _ _ _ (hsep σ) slot hi hm hn hs ha'

end HereditaryAtomicity.PrimeCounterexample.MixedSpecialization
