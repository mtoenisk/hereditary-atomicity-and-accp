import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveConstants
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPointSeparation
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointPointReservation

/-! # Geometric points on the marked arithmetic union

Finite stage labels, their actual selected marked polynomials and the
subsequent prime indices give the full geometric comparison in the union.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open CharTwoCounterexample Polynomial IntermediateField Module Filter MixedAdaptiveTower
open MixedSpecialization MixedRoundPreparation TwoEndpointProjection MixedPoints IdealEndpointPoints
open IdealEndpointTaggedSpecialization MixedConstantChoice
open scoped Classical Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {ℓ s : ℕ} {u : Fin s → S} {hℓ : 0 < ℓ}
variable (V : IdealEndpointAdaptiveTower.Run p u hℓ)

abbrev cubic (i : ℕ) : (FinalConstants p V.C)[X] :=
  let a := (V.round i).selected.coeff
  MixedOrdinary.cubic (toFinal p V.C i a.1) (toFinal p V.C i a.2.1)
    (toFinal p V.C i a.2.2.1) (toFinal p V.C i a.2.2.2)

theorem ordinary_eq (i : ℕ) :
    V.e (i+1) ^ (V.round i).q + V.ratio i ^ (V.round i).B.weights.n +
      (oldTagged (V.round i).B.T.slots (fun j => V.intoUnion i ((V.round i).B.T.a j))
        ((V.cubic i).map (algebraMap (FinalConstants p V.C) V.unionRing))).eval (V.ratio i) =
      V.intoUnion i (V.round i).B.P.w := by
  rw [← V.e_next i]
  apply Subtype.ext
  apply Eq.trans _ (V.round i).selected.ordinary
  change V.unionRing.subtype (_ + _ + _) = _
  simp only [map_add,map_pow,← Polynomial.eval_map_apply,oldTagged,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,cubic,MixedOrdinary.cubic]
  rfl

theorem rhs_eq (i : ℕ) : V.intoUnion i (V.round i).B.P.w =
    MixedOrdinary.transverse (V.θ i) (V.seedIntoUnion ∘ u) ^ V.N i := by
  apply Subtype.ext
  change (V.state i).base.A.subtype ((∑ j : Fin s, _ * _) ^ (V.N i)) =
    V.unionRing.subtype ((∑ j : Fin s, _ * _) ^ (V.N i))
  simp only [map_pow,map_sum,map_mul]
  rfl

theorem collides_at_most (f : V.unionRing →+* Geometry p) (I : Finset ℕ) :
    (I.filter (fun i => f (V.ratio i) = 0 ∧ f (V.e (i+1)) = 0)).card ≤ s := by
  obtain ⟨σ,hσ⟩ := exists_ambient_extension p V.C (f.comp (algebraMap (FinalConstants p V.C) V.unionRing))
  apply point_collision_card_le_of_ordinary f V.θ
    (fun i => toFinal p V.C i (V.round i).selected.coeff.1)
    (fun i => toFinal p V.C i (V.round i).selected.coeff.2.1)
    (fun i => toFinal p V.C i (V.round i).selected.coeff.2.2.1)
    (fun i => toFinal p V.C i (V.round i).selected.coeff.2.2.2)
    V.N (fun i => (V.round i).q) (fun i => (V.round i).B.weights.n) (V.seedIntoUnion ∘ u)
    (fun i => V.e (i+1)) V.ratio (fun i => (V.round i).B.T.slots)
    (fun i j => V.intoUnion i ((V.round i).B.T.a j))
    (fun i j hj => (by decide : 0 < 6).trans ((V.round i).B.T.positive j hj))
    (fun i => by
      have hm := Nat.zero_lt_of_lt (V.round i).B.weights.m_large
      rw [(V.round i).selected.m_eq] at hm
      exact Nat.pos_of_ne_zero (fun h => by simp [h] at hm))
    (fun i => (by decide : 0 < 6).trans (V.round i).B.six)
    (fun i => (V.ordinary_eq i).trans (V.rhs_eq i)) _ I
  intro i
  have ha := mt (excludedTransverseValues_conjugate (s := s) (fun j => (V.θ j : Geometry p)) V.N
    V.constantTerm i σ.toRingEquiv (V.round i).selected.coeff.1).mp (V.avoid i)
  have eq (z : FinalConstants p V.C) : f (algebraMap (FinalConstants p V.C) V.unionRing z) =
      σ.toRingEquiv (z : Geometry p) := (hσ z).symm
  simp only [Function.comp_def] at ha
  simp only [eq]
  exact ha

/-- Every conjugate of a full point occurs on the scheduled finite list at
all sufficiently late stages. Additional divisor probes may be present. -/
theorem eventually_all_embeddings {ρ : Type*} [Fintype ρ] (a : ρ → S)
    (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (hl : ∀ i, (V.round i).B.J = baseLabels a ha (V.state i).base (V.round i).B.request)
    (f : V.unionRing →+* Geometry p) : ∀ᶠ i in atTop,
      ∀ σ : Geometry p ≃+* Geometry p, (σ.toRingHom.comp f).comp (V.intoUnion i) ∈ (V.round i).B.J := by
  have h := Filter.eventually_all.mpr (fun l : ρ => eventually_mem_seedValues p (f (V.seedIntoUnion (a l))))
  filter_upwards [h] with i hi σ
  rw [hl i]
  apply Finset.mem_union_left
  apply (finite_marks p (V.state i).base.inc (V.state i).base.finiteA a ha i).mem_toFinset.mpr
  intro l
  rw [mem_seedValues]
  exact (map_pow σ _ _).symm.trans (congrArg σ ((mem_seedValues p i _).mp (hi l)))

def comparisonField (i : ℕ) : Subfield (Geometry p) :=
  (adjoin (⨆ n, constantsFrom V.C V.C_mono i n : IntermediateField (V.C i) (Geometry p))
    (coords (V.round i).B.P (V.round i).selected.K (V.round i).B.J : Set (Geometry p))).toSubfield

private theorem scalar_in_comparison (i : ℕ) (f : V.unionRing →+* Geometry p) (a : FinalConstants p V.C) :
    f (algebraMap (FinalConstants p V.C) V.unionRing a) ∈ V.comparisonField i := by
  have h := embedding_mem_final_constants p V.C V.C_mono V.C_fin (f.comp (algebraMap (FinalConstants p V.C) V.unionRing)) a
  let z := f (algebraMap (FinalConstants p V.C) V.unionRing a)
  have hmem : z ∈ (⨆ n, constantsFrom V.C V.C_mono i n : IntermediateField (V.C i) (Geometry p)).restrictScalars (ZMod p) := by
    rw [restrictScalars_iSup_constantsFrom]
    exact h
  let D : IntermediateField (V.C i) (Geometry p) := ⨆ n, constantsFrom V.C V.C_mono i n
  exact (adjoin D (coords (V.round i).B.P (V.round i).selected.K (V.round i).B.J :
    Set (Geometry p))).algebraMap_mem (⟨z,hmem⟩ : D)

set_option maxHeartbeats 1200000 in
private theorem marked_root (i : ℕ) (f : V.unionRing →+* Geometry p)
    (hf : f.comp (V.intoUnion i) ∈ (V.round i).B.J)
    (hc : ∀ v : V.C i, f (algebraMap (FinalConstants p V.C) V.unionRing (toFinal p V.C i v)) = (v : Geometry p))
    (hy : f (V.ratio i) ≠ 0) :
    let R := V.round i
    aeval (f (V.ratio i)) (markedSheet R.B.P R.selected.K R.selected.coeff R.B.weights.m R.B.weights.n R.q
      ⟨f.comp (V.intoUnion i),hf⟩) = 0 := by
  let R := V.round i
  let Y := R.selected
  let B := R.B
  let L := coords B.P Y.K {f.comp (V.intoUnion i)}
  let v : (V.state i).base.A →+* L := MixedConstantChoice.point B.P Y.K (f.comp (V.intoUnion i))
  let τ := algebraMap Y.K L
  let t := f (V.ratio i)
  let T := MixedOrdinary.taggedTail (fun j : B.T.slots => v (B.T.a j)) (fun j => (j : ℕ))
    (τ Y.coeff.1) (τ Y.coeff.2.1) (τ Y.coeff.2.2.1) (τ Y.coeff.2.2.2)
  have hq : 0 < R.q := by
    have hm := Nat.zero_lt_of_lt B.weights.m_large
    rw [Y.m_eq] at hm
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
  have hu (z : (V.state i).base.A) : (v z : Geometry p) = f (V.intoUnion i z) := rfl
  apply aeval_marked_sheet (v B.P.e) (v B.P.w) T (f (V.e (i+1))) t hq Y.m_eq hy
  · change f (V.e (i+1)) * f (V.ratio i)^ℓ = f (V.e i)
    rw [← map_pow,← map_mul,← V.split]
  · have eq := congrArg f (V.ordinary_eq i)
    simp only [map_add,map_pow,← eval_map_apply] at eq
    change _ = (v B.P.w : Geometry p)
    rw [hu]
    convert eq using 2
    have hc' (z : (V.round i).selected.K) : f (algebraMap (FinalConstants p V.C) V.unionRing (toFinal p V.C i z)) = (z : Geometry p) := hc z
    simp [T, MixedOrdinary.taggedTail, oldTagged, MixedOrdinary.cubic, cubic, aeval_def,
      eval₂_eq_eval_map, Polynomial.map_sum, eval_finsetSum, hu, τ]
    rw [Finset.sum_attach B.T.slots (fun j => f (V.intoUnion i (B.T.a j)) * t ^ j),
      hc' _,hc' _,hc' _,hc' _]

private theorem relative_degree_bound {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (A B : IntermediateField k Ω) [FiniteDimensional k A] (h : A ≤ B) : relativeDegree h ≤ finrank k B := by
  have he : finrank k A * relativeDegree h = finrank k B := finrank_mul_finrank k A (extendScalars h)
  rw [← he]
  exact Nat.le_mul_of_pos_left _ finrank_pos

set_option maxHeartbeats 1200000 in
private theorem degree_at (i : ℕ) (f : V.unionRing →+* Geometry p)
    (hf : ∀ σ : Geometry p ≃+* Geometry p, (σ.toRingHom.comp f).comp (V.intoUnion i) ∈ (V.round i).B.J)
    (hy : f (V.ratio i) ≠ 0) : i*((V.round i).B.weights.m+(V.round i).B.T.height) <
      (minpoly (V.comparisonField i) (f (V.ratio i))).natDegree := by
  obtain ⟨σ,hσ⟩ := exists_ambient_extension p V.C (f.comp (algebraMap (FinalConstants p V.C) V.unionRing))
  let R := V.round i
  let B := R.B
  let Y := R.selected
  let f₀ := σ.symm.toRingHom.comp f
  let v : B.P.points := ⟨f₀.comp (V.intoUnion i),hf σ.symm.toRingEquiv⟩
  let L := coords B.P Y.K {v.val}
  let E := coords B.P Y.K B.J
  let J := reserve B.P Y.K Y.coeff B.weights.m B.weights.n
  let : FiniteDimensional (ZMod p) (V.C i) := V.C_fin i
  let : FiniteDimensional Y.K J := finite_reserve B.P Y.K Y.coeff B.weights.m B.weights.n
  let : FiniteDimensional Y.K L := finite_coords B.P Y.K _
  let : FiniteDimensional (V.state i).base.k Y.K := Y.finiteK
  have hLE : L ≤ E := by
    apply IntermediateField.adjoin.mono
    apply Finset.biUnion_subset_biUnion_of_subset_left
    exact Finset.singleton_subset_iff.mpr v.property
  obtain ⟨hirr,_,hroots⟩ := Y.protected_at v
  have hz := V.marked_root i f₀ v.property
    (fun z => σ.symm_apply_eq.mpr (hσ (toFinal p V.C i z)).symm) ((map_ne_zero σ.symm.toRingHom).mpr hy)
  have hre (n : ℕ) (hn : i ≤ n) : let d := relativeDegree (V.C_mono (Nat.le_succ n))
      d.Prime ∧ d ∉ (finrank Y.K J).primeFactors := by
    rw [V.C_next_degree]
    exact V.reserved (Nat.lt_succ_of_le hn)
  have hd := relative_degree_bound L E hLE
  have hb := (Nat.mul_le_mul_right (i*(B.weights.m+B.T.height))
    (hd.trans (MixedConstantChoice.common_degree_le B.P Y.K))).trans_lt B.weights.residueBound
  let v' := MixedConstantChoice.point B.P Y.K v.val
  let a := Y.coeff
  let τ := algebraMap Y.K L
  let P := markedSheet B.P Y.K a B.weights.m B.weights.n R.q v
  have hmon : P.IsMonicOfDegree (if v' B.P.e = 0 then B.weights.n else B.weights.m+B.weights.n) := by
    change (markedSheet B.P Y.K a B.weights.m B.weights.n R.q v).IsMonicOfDegree _
    rw [markedSheet_eq_sheet B.P Y.K a B.weights.n v Y.m_eq Y.period_dvd]
    have hh := taggedFibre_isMonicOfDegree (m := B.weights.m) (v' B.P.e) (v' B.P.w) (fun j : B.P.slots => v' (B.P.tags j)) Subtype.val (τ a.1) (τ a.2.1)
      (τ a.2.2.1) (τ a.2.2.2) B.six (fun j => B.bound j j.property)
    change (taggedFibre (v' B.P.e) (v' B.P.w) (fun j : B.P.slots => v' (B.P.tags j)) Subtype.val (τ a.1) (τ a.2.1) (τ a.2.2.1) (τ a.2.2.2) B.weights.m B.weights.n).IsMonicOfDegree _
    by_cases h : v' B.P.e=0 <;> simpa only [h,ite_true,ite_false] using hh
  have hn : B.weights.n ≤ P.natDegree := by rw [hmon.natDegree_eq]; split <;> omega
  have h := @degree_conjugate_reserved p _ V.C V.C_mono i (V.C_fin i) J L E
    (finite_reserve B.P Y.K Y.coeff B.weights.m B.weights.n) hLE (show E ≤ J from le_sup_left) σ P
    hmon.monic hirr (f₀ (V.ratio i)) hz (hroots _ hz) _ (hb.trans_le hn) hre
  exact (show σ (f₀ (V.ratio i)) = f (V.ratio i) from σ.apply_symm_apply _) ▸ h

/-- The residue degree and both comparison equations hold for each pair
of points conjugate to labels on the chosen finite list. -/
def pair_at (i : ℕ) (f g : V.unionRing →+* Geometry p)
    (hf : ∀ σ : Geometry p ≃+* Geometry p, (σ.toRingHom.comp f).comp (V.intoUnion i) ∈ (V.round i).B.J)
    (hg : ∀ σ : Geometry p ≃+* Geometry p, (σ.toRingHom.comp g).comp (V.intoUnion i) ∈ (V.round i).B.J) :
    ProtectedPair (k := FinalConstants p V.C) (V.stage i) f g i (V.ratio i) := by
  let B := (V.round i).B
  let Y := (V.round i).selected
  let E : (V.state i).base.A ≃+* V.stage i := V.stageEquiv i
  let F := V.comparisonField i
  have maps (v : V.unionRing →+* Geometry p) (hv : v.comp (V.intoUnion i) ∈ B.J) :
      ∀ x : V.stage i, v x ∈ F := by
    intro x
    apply IntermediateField.subset_adjoin
    exact MixedConstantChoice.eval_mem B.P Y.K hv (E.symm x)
  let point (v : V.unionRing →+* Geometry p) (hv : v.comp (V.intoUnion i) ∈ B.J) : V.stage i →ₐ[ℤ] F :=
    ((v.comp (V.stage i).subtype).codRestrict F.toSubring (maps v hv)).toIntAlgHom
  let phi := point f (hf (RingEquiv.refl _))
  let psi := point g (hg (RingEquiv.refl _))
  let tags := E ∘ B.T.a
  have gen : Algebra.adjoin ℤ (tags '' (B.T.slots : Set ℕ)) = ⊤ := by
    rw [show tags '' (B.T.slots : Set ℕ) = E.toIntAlgEquiv.toAlgHom '' (B.T.a '' (B.T.slots : Set ℕ))
      from Set.image_comp _ _ _]
    rw [Algebra.adjoin_image ℤ E.toIntAlgEquiv.toAlgHom,B.T.generate,Algebra.map_top]
    exact (AlgHom.range_eq_top _).mpr E.surjective
  have hd (a b c d : FinalConstants p V.C) : (MixedOrdinary.cubic a b c d).natDegree ≤ 3 := by
    unfold MixedOrdinary.cubic
    apply natDegree_add_le_of_degree_le _ (natDegree_C_mul_X_pow_le d 3)
    apply natDegree_add_le_of_degree_le _ ((natDegree_C_mul_X_pow_le c 2).trans (by decide))
    apply natDegree_add_le_of_degree_le (by simp)
    exact (natDegree_C_mul_le b X).trans (by simp)
  exact IdealEndpointPoints.protectedPair (V.stage i) f g F phi psi (fun _ => rfl) (fun _ => rfl)
    (V.scalar_in_comparison i f) (V.scalar_in_comparison i g) i ℓ (V.round i).q B.weights.m
    B.weights.n B.T.height B.T.slots tags gen (le_max_left _ _) (fun j hj => ⟨B.T.positive _ hj,B.T.le_height _ hj⟩)
    (V.cubic i) (hd _ _ _ _) (E (V.state i).base.endpoint) (E B.P.w) (V.e (i+1)) (V.ratio i)
    Y.m_eq (V.split i).symm (V.ordinary_eq i) (V.degree_at i f hf)

/-- Old-stage finite labels alone suffice for separation on the actual marked
union. Divisor probes and balanced refinements may both occur in the same run. -/
theorem separates {ρ : Type*} [Fintype ρ] (a : ρ → S) (ha : Algebra.adjoin ℤ (Set.range a) = ⊤)
    (hl : ∀ i, (V.round i).B.J = baseLabels a ha (V.state i).base (V.round i).B.request)
    {r : ℕ} (b : ℕ → BoundedRatioBlock (FinalConstants p V.C) r)
    (dis : Pairwise fun i j => Disjoint (b i).support (b j).support)
    (f g : V.unionRing →+* Geometry p) (h : ∀ j, f ((b j).value V.ratio) = g ((b j).value V.ratio)) :
    f = g := by
  apply separating_marked_blocks V.stage V.stage_mono V.stage_cover V.e V.ratio hℓ V.split
    V.y_prior b dis f g (V.collides_at_most f) _ h
  filter_upwards [V.eventually_all_embeddings a ha hl f,V.eventually_all_embeddings a ha hl g] with i hf hg
  exact ⟨V.pair_at i f g hf hg⟩

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run
