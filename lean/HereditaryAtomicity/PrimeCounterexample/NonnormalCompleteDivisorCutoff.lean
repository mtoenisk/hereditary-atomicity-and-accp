import HereditaryAtomicity.PrimeCounterexample.NonnormalCompleteDivisorStep
import HereditaryAtomicity.PrimeCounterexample.NonnormalRawCoverSheets
import HereditaryAtomicity.PrimeCounterexample.InterleavedUnionSize

/-! # Uniform small blocks on the union of complete rounds -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open CharTwoCounterexample StageUnion SmallDivisorDescent Polynomial
open scoped Polynomial RatFunc

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k⟮X⟯ Ω] [Algebra k[X] Ω]
    [IsScalarTower k[X] k⟮X⟯ Ω] [Algebra k Ω] [IsScalarTower k k[X] Ω]

/-- The ambient size is the same number at every finite stage, including
the stages that do not survive as a complete-round output. -/
abbrev completeSize (k : Type*) [Field k] [Algebra (RatFunc k) Ω] (x : Ω) : ℝ :=
  8 * (seedPoleSize (k := k) x : ℝ)

omit [Algebra k Ω] [IsScalarTower k k[X] Ω] in
/-- Within an integral order a nonzero element bounds each of its divisors
in the size used by the normalized boundary and by the union lattice. -/
theorem completeSize_mono (B : Subalgebra k[X] Ω) [Algebra.IsIntegral k[X] B]
    (b g : B) (hg : g≠0) (hd : b∣g) : completeSize k (b:Ω) ≤ completeSize k (g:Ω) := by
  obtain ⟨v,rfl⟩ := hd
  let L := seedNormLength B
  change L.degree b ≤ L.degree (b*v)
  rw [L.map_mul _ _ (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  exact le_add_of_nonneg_right (L.nonneg _ (right_ne_zero_of_mul hg))

variable (A : ℕ →o Subalgebra k[X] Ω) (integral : ∀ i, Algebra.IsIntegral k[X] (A i))
    (K : ℕ → IntermediateField (RatFunc k) Ω) (finite : ∀ i, FiniteDimensional (RatFunc k) (K i))
    (inK : ∀ i, (A i : Set Ω) ⊆ K i) (y : ∀ i, A (i+1))

include K finite inK in
/-- Cut off both eventual statements only after the dividend occurs.
The normalized sheet can occur anywhere in the finite tower: the
cofactor is integral over the seed and is the quotient of its two
functions, so it is present on the same normalized sheet. -/
theorem small_blocks_of_complete_rounds (f : ring A) (hf : f≠0)
    (scalars : ∃ c, ∀ j ≥ c, ∀ fj : A j, (fj:Ω)=(f:Ω) →
      RawOrdinaryScalar (A.monotone (Nat.le_succ j)) (completeSize k) fj (y j))
    (sheets : ∃ c seed ord : ℕ, 0<seed ∧ ∀ j ≥ c, ∃ F : IntermediateField k Ω,
      NormalizedPairOrders F (y j) f seed ord)
    (constants : ∀ i (a : A i), a≠0 → completeSize k (a:Ω)=0 → ∃ c : k, algebraMap k Ω c=(a:Ω)) :
    HasSmallBlockDivisors (interleavedUnionLength A integral) k (fun i => inclusion A (i+1) (y i)) f := by
  obtain ⟨c₀,hc₀⟩ := (mem_ring A).mp f.property
  obtain ⟨c₁,hscalar⟩ := scalars
  obtain ⟨c₂,seed,ord,hs,horder⟩ := sheets
  let c := max c₀ (max c₁ c₂)
  have hc₁ : c₁≤c := (le_max_left ..).trans (le_max_right ..)
  have hc₂ : c₂≤c := (le_max_right ..).trans (le_max_right ..)
  let fc : A c := ⟨f,A.monotone (le_max_left ..) hc₀⟩
  have hfc : fc≠0 := fun h => hf (Subtype.ext (congrArg (A c).val h))
  let D := (ring A).restrictScalars k
  let : Algebra.IsIntegral k[X] (ring A) := StageUnion.integral A integral
  have hInt (a : D) : IsIntegral k[X] (a:Ω) := (Algebra.IsIntegral.isIntegral (show ring A from a)).map (ring A).val
  let : FiniteDimensional (RatFunc k) (K c) := finite c
  change HasSmallBlockDivisors _ k _ (inclusion A c fc)
  apply DivisorCutoff.hasSmallBlockDivisors_of_cutoff (interleavedUnionLength A integral) (completeSize k)
    (fun _ => rfl) (fun _ => True) y id (fun _ _ _ _ eq => eq) _ (fun _ _ => rfl) c (ord/seed) fc hfc _
    (div_pos (by norm_num : (0:ℝ)<8) (Nat.cast_pos.mpr (Module.finrank_pos (R := RatFunc k) (M := K c))))
    (fun b _ => interleavedUnionLength_lattice A integral c (K c) (inK c) b)
    (fun b hb hdeg => by
      obtain ⟨a,ha⟩ := constants c b hb hdeg
      exact ⟨a,Subtype.ext ha.symm⟩)
  constructor
  · intro i
    let := integral (c+i)
    exact completeSize_mono (A (c+i))
  · intro i _ g hg hsmall
    let j := c+i
    have hj : c≤j := Nat.le_add_right ..
    let fj := Subalgebra.inclusion (A.monotone hj) fc
    obtain ⟨b,a,hb,eq⟩ := hscalar j (hc₁.trans hj) fj rfl g hg hsmall
    obtain ⟨F,hy,hf',v,r,hr,hreg,hv,hvf⟩ := horder j (hc₂.trans hj)
    have div : (y j)^a∣g := ⟨Subalgebra.inclusion (A.monotone (Nat.le_succ j)) b,
      Subtype.ext (eq.trans (mul_comm ..))⟩
    have hd : (inclusion A (j+1) (y j))^a ∣ f := by
      have dd := map_dvd (inclusion A (j+1)) (div.trans hg)
      rw [map_pow] at dd
      have e : inclusion A (j+1) (cutoffInStage (afterCutoff A c) fc (i+1))=f := Subtype.ext rfl
      exact e ▸ dd
    have bound := terminal_order_le_on_normalized_sheet D hInt F (inclusion A (j+1) (y j)) f
      hy hf' a seed ord r hr hd v hreg hv hvf
    exact ⟨b,a,hb,(Nat.le_div_iff_mul_le hs).mpr bound,eq⟩
  · exact fun _ no => False.elim (no trivial)
  · exact fun _ no => False.elim (no trivial)

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
