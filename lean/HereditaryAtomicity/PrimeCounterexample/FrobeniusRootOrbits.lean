import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Frobenius orbits of geometric roots over finite fields

Every embedding of a finite residue field is a bounded Frobenius twist. For
a monic irreducible polynomial, the roots of all twists in a common overfield
lie in one absolute Frobenius orbit. Its index recovers the embedding.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

/-- Every irreducible of degree dividing the relative degree splits over a finite
field of the indicated cardinality. -/
theorem irreducible_splits_of_card_pow {k L : Type*} [Field k] [Fintype k]
    [Field L] [Fintype L] [Algebra k L] {f : k[X]} {N : ℕ} (hf : Irreducible f)
    (hN : f.natDegree ∣ N) (hcard : Fintype.card L = Fintype.card k ^ N) :
    (f.map (algebraMap k L)).Splits := by
  refine (FiniteField.isSplittingField_sub L k).splits.of_dvd ?_ ?_
  · exact map_ne_zero (FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card)
  · apply Polynomial.map_dvd (algebraMap k L)
    rw [hcard, Fintype.card_eq_nat_card]
    exact hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hN

/-- A degree-`N` irreducible has a root in every extension field of cardinality
`q^N`, where `q` is the size of its coefficient field. -/
theorem exists_root_of_card_pow {k L : Type*} [Field k] [Fintype k] [Field L]
    [Fintype L] [Algebra k L] {f : k[X]} (hf : Irreducible f)
    (hcard : Fintype.card L = Fintype.card k ^ f.natDegree) :
    ∃ x : L, aeval x f = 0 := by
  obtain ⟨x, hx⟩ :=
    (irreducible_splits_of_card_pow hf (dvd_refl _) hcard).exists_eval_eq_zero
      (by
        rw [degree_map]
        exact degree_ne_of_natDegree_ne hf.natDegree_pos.ne')
  exact ⟨x, by simpa only [eval_map, aeval_def] using hx⟩

variable {k F : Type*} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F]

/-- In the extension of cardinality `|k|^N`, roots of the same monic
irreducible are conjugate under one of the first `N` relative Frobenius powers. -/
theorem exists_frobenius_pow_of_irreducible_roots {N : ℕ}
    (hcard : Fintype.card F = Fintype.card k ^ N)
    {f : k[X]} (hmon : f.Monic) (hirr : Irreducible f)
    {t y : F} (ht : aeval t f = 0) (hy : aeval y f = 0) :
    ∃ j < N, y = t ^ (Fintype.card k ^ j) := by
  have hdeg : Module.finrank k F = N :=
    Nat.pow_right_injective Fintype.one_lt_card (Module.card_eq_pow_finrank.symm.trans hcard)
  have hconj : IsConjRoot k y t := isConjRoot_def.mpr
    ((minpoly.eq_of_irreducible_of_monic hirr hy hmon).symm.trans
      (minpoly.eq_of_irreducible_of_monic hirr ht hmon))
  obtain ⟨g, hg⟩ := hconj.exists_algEquiv
  obtain ⟨j, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k F).surjective g
  refine ⟨j, hdeg ▸ j.isLt, ?_⟩
  simpa only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] using hg.symm

/-- Twisting the coefficients by `p^c` moves every root into the absolute
Frobenius positions `c + d*j` of one fixed root, when `|k| = p^d`. -/
theorem exists_frobenius_pow_of_twisted_root {p d N : ℕ} [Fact p.Prime]
    [CharP k p] [CharP F p] (hk : Fintype.card k = p ^ d)
    (hcard : Fintype.card F = Fintype.card k ^ N)
    {f : k[X]} (hmon : f.Monic) (hirr : Irreducible f)
    {t y : F} (ht : aeval t f = 0) (c : ℕ)
    (hy : aeval y (f.map (iterateFrobenius k p c)) = 0) :
    ∃ j < N, y = t ^ (p ^ (c + d * j)) := by
  obtain ⟨b, rfl⟩ := (iterateFrobeniusEquiv F p c).surjective y
  have hcomm : (algebraMap k F).comp (iterateFrobenius k p c) =
      (iterateFrobenius F p c).comp (algebraMap k F) :=
    RingHom.ext (fun a => (algebraMap k F).map_iterateFrobenius p a c)
  have hroot : aeval b f = 0 := (iterateFrobenius F p c).injective <| by
    rw [map_zero, map_aeval_eq_aeval_map hcomm]
    exact hy
  obtain ⟨j, hj, hb⟩ := exists_frobenius_pow_of_irreducible_roots hcard hmon hirr ht hroot
  refine ⟨j, hj, ?_⟩
  rw [iterateFrobeniusEquiv_def, hb, hk, ← pow_mul, ← pow_mul, Nat.add_comm c, pow_add]

/-- The same bounded orbit formula holds for geometric roots in any overfield.
Splitting over the finite field first shows that the geometric root descends
to that field. -/
theorem exists_frobenius_pow_of_twisted_root_in_overfield {Ω : Type*} [Field Ω]
    [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
    {p d N : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
    (hk : Fintype.card k = p ^ d) (hcard : Fintype.card F = Fintype.card k ^ N)
    {f : k[X]} (hmon : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = N)
    {t : F} (ht : aeval t f = 0) (c : ℕ) {y : Ω}
    (hy : aeval y (f.map (iterateFrobenius k p c)) = 0) :
    ∃ j < N, y = (algebraMap F Ω t) ^ (p ^ (c + d * j)) := by
  let fc := f.map (iterateFrobenius k p c)
  have hfc : fc ≠ 0 := map_ne_zero hmon.ne_zero
  have hcomm : (algebraMap k F).comp (iterateFrobenius k p c) =
      (iterateFrobenius F p c).comp (algebraMap k F) :=
    RingHom.ext (fun a => (algebraMap k F).map_iterateFrobenius p a c)
  have hsplit : (fc.map (algebraMap k F)).Splits := by
    have h := irreducible_splits_of_card_pow hirr (hdeg ▸ dvd_refl _) hcard
    simpa only [fc, map_map, hcomm] using h.map (iterateFrobenius F p c)
  have hy' : y ∈ fc.rootSet Ω := (mem_rootSet_of_ne hfc).mpr hy
  rw [← hsplit.image_rootSet_algebraMap] at hy'
  obtain ⟨b, hb, rfl⟩ := hy'
  obtain ⟨j, hj, rfl⟩ := exists_frobenius_pow_of_twisted_root hk hcard hmon hirr ht c
    ((mem_rootSet_of_ne hfc).mp hb)
  exact ⟨j, hj, map_pow _ _ _⟩

/-- All embeddings of a degree-`d` residue field into a common overfield
are obtained by twisting its chosen embedding by a bounded Frobenius power. -/
theorem exists_embedding_eq_frobenius {Ω : Type*} [Field Ω] [Algebra k Ω]
    {p d : ℕ} [hp : Fact p.Prime] [CharP k p] [CharP Ω p]
    (hk : Fintype.card k = p ^ d) (φ : k →+* Ω) :
    ∃ c < d, φ = (algebraMap k Ω).comp (iterateFrobenius k p c) := by
  let := ZMod.algebra k p
  let := ZMod.algebra Ω p
  let : IsScalarTower (ZMod p) k Ω := IsScalarTower.of_algebraMap_eq fun x =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) Ω)
      ((algebraMap k Ω).comp (algebraMap (ZMod p) k))) x
  let ψ : k →ₐ[ZMod p] Ω :=
    { φ with commutes' := fun x =>
        RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap (ZMod p) k))
          (algebraMap (ZMod p) Ω)) x }
  have hd : Module.finrank (ZMod p) k = d :=
    Nat.pow_right_injective hp.out.two_le ((FiniteField.pow_finrank_eq_card p k).trans hk)
  obtain ⟨c, hc⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) k).surjective
    (ψ.restrictNormal' k)
  refine ⟨c, hd ▸ c.isLt, RingHom.ext (fun x => ?_)⟩
  have hx := ψ.restrictNormal_commutes k x
  have heq := AlgEquiv.congr_fun hc x
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ZMod.card] at heq
  change x ^ p ^ c.val = (ψ.restrictNormal k) x at heq
  change (algebraMap k Ω) ((ψ.restrictNormal k) x) = φ x at hx
  exact hx.symm.trans (congrArg (algebraMap k Ω) heq.symm)

/-- An actual embedding and a root in the overfield give an exponent below
the absolute extension degree. Its residue modulo the degree of the coefficient
field recovers the embedding, so distinct embeddings give different residues. -/
theorem exists_frobenius_index_of_mapped_root {Ω : Type*} [Field Ω]
    [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
    {p d N : ℕ} [Fact p.Prime] [CharP k p] [CharP F p] [CharP Ω p]
    (hk : Fintype.card k = p ^ d) (hcard : Fintype.card F = Fintype.card k ^ N)
    {f : k[X]} (hmon : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = N)
    {t : F} (ht : aeval t f = 0) (φ : k →+* Ω) {y : Ω}
    (hy : (f.map φ).IsRoot y) :
    ∃ u < N * d, y = (algebraMap F Ω t) ^ (p ^ u) ∧
      φ = (algebraMap k Ω).comp (iterateFrobenius k p (u % d)) := by
  obtain ⟨c, hc, hφ⟩ := exists_embedding_eq_frobenius hk φ
  have hy' : aeval y (f.map (iterateFrobenius k p c)) = 0 := by
    rw [← eval_map_algebraMap, map_map, ← hφ]
    exact hy
  obtain ⟨j, hj, hyj⟩ :=
    exists_frobenius_pow_of_twisted_root_in_overfield hk hcard hmon hirr hdeg ht c hy'
  refine ⟨c + d * j, ?_, hyj, ?_⟩
  · calc
      _ < d + d * j := Nat.add_lt_add_right hc _
      _ = (j + 1) * d := by rw [Nat.succ_mul, Nat.mul_comm, Nat.add_comm]
      _ ≤ N * d := Nat.mul_le_mul_right d hj
  · simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] using hφ



section RootSets

variable {k Ω : Type*} [Field k] [Field Ω]

/-- Nonzero roots after a specified embedding of the coefficient field. -/
noncomputable def unitRootsOfMap (f : k[X]) (φ : k →+* Ω) : Finset Ωˣ := by
  classical
  exact (f.map φ).roots.toFinset.preimage (fun u : Ωˣ => (u : Ω)) Units.val_injective.injOn

theorem mem_unitRootsOfMap {f : k[X]} (hf : f ≠ 0) (φ : k →+* Ω) (u : Ωˣ) :
    u ∈ unitRootsOfMap f φ ↔ (f.map φ).IsRoot (u : Ω) := by
  classical
  simp only [unitRootsOfMap, Finset.mem_preimage, Multiset.mem_toFinset]
  exact mem_roots ((Polynomial.map_ne_zero_iff φ.injective).mpr hf)

theorem card_unitRootsOfMap_le (f : k[X]) (φ : k →+* Ω) :
    (unitRootsOfMap f φ).card ≤ f.natDegree := by
  classical
  unfold unitRootsOfMap
  rw [Finset.card_preimage]
  exact (Finset.card_filter_le ..).trans
    ((Multiset.toFinset_card_le _).trans f.card_roots_map_le_natDegree)

section Twists

variable [Algebra k Ω] (p : ℕ) [ExpChar k p] (d : ℕ)

/-- Nonzero geometric roots of all coefficient twists with indices below `d`. -/
noncomputable def allTwistedUnitRoots (f : k[X]) : Finset Ωˣ := by
  classical
  exact (Finset.range d).biUnion fun c =>
    unitRootsOfMap f ((algebraMap k Ω).comp (iterateFrobenius k p c))

theorem mem_allTwistedUnitRoots {f : k[X]} (hf : f ≠ 0) (u : Ωˣ) :
    u ∈ allTwistedUnitRoots p d f ↔ ∃ c < d,
      (f.map ((algebraMap k Ω).comp (iterateFrobenius k p c))).IsRoot (u : Ω) := by
  classical
  simp only [allTwistedUnitRoots, Finset.mem_biUnion, Finset.mem_range, mem_unitRootsOfMap hf]

theorem card_allTwistedUnitRoots_le (f : k[X]) :
    (allTwistedUnitRoots (Ω := Ω) p d f).card ≤ f.natDegree * d := by
  classical
  simpa only [allTwistedUnitRoots, Finset.card_range, mul_comm d] using
    Finset.card_biUnion_le_card_mul (Finset.range d)
      (fun c => unitRootsOfMap f ((algebraMap k Ω).comp (iterateFrobenius k p c)))
      f.natDegree (fun c _ => card_unitRootsOfMap_le f _)

theorem pow_mem_allTwistedUnitRoots [Fintype k] [ExpChar Ω p] (hk : Fintype.card k = p ^ d)
    {f : k[X]} (hf : f ≠ 0) {u : Ωˣ} (hu : u ∈ allTwistedUnitRoots p d f) :
    u ^ p ∈ allTwistedUnitRoots p d f := by
  obtain ⟨c, hc, hroot⟩ := (mem_allTwistedUnitRoots p d hf u).mp hu
  have hcomp : (frobenius Ω p).comp ((algebraMap k Ω).comp (iterateFrobenius k p c)) =
      (algebraMap k Ω).comp (iterateFrobenius k p (c + 1)) := by
    ext a
    simp only [RingHom.comp_apply, frobenius_def, iterateFrobenius_def, map_pow, pow_succ p c,
      pow_mul]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hroot' := hroot.map (f := frobenius Ω p)
  rw [Polynomial.map_map, hcomp] at hroot'
  apply (mem_allTwistedUnitRoots p d hf (u ^ p)).mpr
  by_cases hlt : c + 1 < d
  · exact ⟨c + 1, hlt, hroot'⟩
  · have hlast : c + 1 = d := by omega
    have hwrap : iterateFrobenius k p d = iterateFrobenius k p 0 := by
      ext a
      simp only [iterateFrobenius_def, pow_zero, pow_one, ← hk, FiniteField.pow_card]
    rw [hlast, hwrap] at hroot'
    exact ⟨0, by omega, hroot'⟩

/-- The arithmetic Frobenius permutes the entire finite geometric support. -/
theorem image_pow_allTwistedUnitRoots [Fintype k] [ExpChar Ω p] (hk : Fintype.card k = p ^ d)
    {f : k[X]} (hf : f ≠ 0) [DecidableEq Ωˣ] :
    (allTwistedUnitRoots (Ω := Ω) p d f).image (fun u => u ^ p) =
      allTwistedUnitRoots p d f := by
  let s := allTwistedUnitRoots (Ω := Ω) p d f
  have hmap : Set.MapsTo (fun u : Ωˣ => u ^ p) (↑s : Set Ωˣ) s :=
    fun _ hu => pow_mem_allTwistedUnitRoots p d hk hf hu
  have hinj : Function.Injective (fun u : Ωˣ => u ^ p) := fun u v h =>
    Units.ext ((frobenius Ω p).injective (congrArg (fun a : Ωˣ => (a : Ω)) h))
  exact Finset.image_eq_iff_surjOn_mapsTo.mpr
    ⟨Finset.surjOn_of_injOn_of_card_le _ hmap hinj.injOn le_rfl, hmap⟩

end Twists

/-- Membership is intrinsic: it ranges over every embedding into the geometric field. -/
theorem mem_allTwistedUnitRoots_iff_exists_embedding [Algebra k Ω] (p d : ℕ)
    [Fact p.Prime] [CharP k p] [CharP Ω p] [Fintype k] (hk : Fintype.card k = p ^ d)
    {f : k[X]} (hf : f ≠ 0) (u : Ωˣ) :
    u ∈ allTwistedUnitRoots p d f ↔ ∃ φ : k →+* Ω, (f.map φ).IsRoot (u : Ω) := by
  rw [mem_allTwistedUnitRoots p d hf]
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨_, hc⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨c, hc, rfl⟩ := exists_embedding_eq_frobenius hk φ
    exact ⟨c, hc, hφ⟩


end RootSets

end HereditaryAtomicity.PrimeCounterexample
