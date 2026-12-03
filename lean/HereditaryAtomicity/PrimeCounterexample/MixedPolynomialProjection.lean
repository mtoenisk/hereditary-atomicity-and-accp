import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveSeed

/-! # The endpoint projection at the literal mixed polynomial seed -/

namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed

variable (p s : ℕ) [Fact p.Prime] [Algebra (ZMod p) (ring p s)]

/-- The initial endpoint and its s retained coordinates generate the
embedded polynomial seed. -/
theorem coordinate_projection : Algebra.IsIntegral
    (Algebra.adjoin (ZMod p) (insert (coordinate p s 0) (Set.range (retained p s)))) (ring p s) := by
  let G := Algebra.adjoin (ZMod p) (insert (coordinate p s 0) (Set.range (retained p s)))
  have hX (j : Fin (s+1)) : coordinate p s j ∈ G := by
    refine Fin.cases (Algebra.subset_adjoin (Set.mem_insert _ _)) (fun j => ?_) j
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  have hpoly (f : MvPolynomial (Fin (s+1)) (ZMod p)) : equiv p s f ∈ G := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      have h : (equiv p s).toRingHom.comp MvPolynomial.C = algebraMap (ZMod p) (ring p s) :=
        Subsingleton.elim _ _
      exact (RingHom.congr_fun h a).symm ▸ G.algebraMap_mem a
    | add a b ha hb =>
      rw [map_add]
      exact G.add_mem ha hb
    | mul_X a j ha =>
      rw [map_mul]
      exact G.mul_mem ha (hX _)
  constructor
  intro a
  obtain ⟨f,rfl⟩ := (equiv p s).surjective a
  exact isIntegral_algebraMap (x := (⟨_,hpoly f⟩ : G))

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower.PolynomialSeed
