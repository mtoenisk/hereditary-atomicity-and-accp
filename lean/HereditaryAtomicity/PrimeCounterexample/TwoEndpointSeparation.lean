import HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection
import HereditaryAtomicity.PrimeCounterexample.CurvePointSeparation
import HereditaryAtomicity.PrimeCounterexample.MixedSeparation
import HereditaryAtomicity.PrimeCounterexample.BlockConstants
import Mathlib.Algebra.CharP.Reduced

/-!
# Comparison of geometric points along two endpoint chains

At a point, the disjoint seed divisors force all vanishing ratios to
have one colour. After a zero ratio with nonzero successor that colour
has no later zero. The bounded collision count then leaves one comparison
block with nonzero value at each chosen point.
-/

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection

open scoped Classical

variable {D Ω : Type*} [CommRing D] [Field Ω]

/-- The endpoint recurrence for two colours, at all ordinary stages. -/
structure EndpointRecurrence (colour : ℕ → Bool) (e : Bool → ℕ → D) (y : ℕ → D) : Prop where
  split : ∀ i, e (colour i) i = e (colour i) (i+1) * y i
  retain : ∀ c i, c ≠ colour i → e c (i+1) = e c i
  seeds : e false 0 - e true 0 = 1

/-- Even-numbered ordinary steps split the first seed; odd-numbered steps
split the second. -/
def alternatingColour (i : ℕ) : Bool := decide (i % 2 = 1)

/-- Select the current endpoint of each colour after the first i ordinary
steps, from the two separately indexed sequences of successors. -/
def alternatingEndpoint (e : Bool → ℕ → D) (c : Bool) (i : ℕ) : D :=
  if c then e true (i / 2) else e false ((i+1) / 2)

/-- Interleaving the two strict chains gives the chronological split/retain
recurrence with the two original comaximal seeds. -/
theorem recurrence_of_alternating_chains (e y : Bool → ℕ → D)
    (h : ∀ c i, e c i = e c (i+1) * y c i) (hseed : e false 0 - e true 0 = 1) :
    EndpointRecurrence alternatingColour (alternatingEndpoint e)
      (fun i => y (alternatingColour i) (i / 2)) := by
  constructor
  · intro i
    by_cases hi : i % 2 = 1
    · simp only [alternatingColour,hi,decide_true,alternatingEndpoint,ite_true]
      simpa only [show (i+1)/2 = i/2+1 by omega] using h true (i/2)
    · simp only [alternatingColour,decide_eq_false hi,alternatingEndpoint,Bool.false_eq_true,ite_false]
      simpa only [show (i+1)/2 = i/2 by omega, show (i+1+1)/2 = i/2+1 by omega] using h false (i/2)
  · intro c i hc
    cases c
    · have hi : i % 2 = 1 := by simpa [alternatingColour] using hc
      simp only [alternatingEndpoint,Bool.false_eq_true,ite_false]
      congr 1
      omega
    · have hi : i % 2 ≠ 1 := by simpa [alternatingColour] using hc
      simp only [alternatingEndpoint,ite_true]
      congr 1
      omega
  · exact hseed

namespace EndpointRecurrence

variable {colour : ℕ → Bool} {e : Bool → ℕ → D} {y : ℕ → D}
    (T : EndpointRecurrence colour e y)

include T

theorem endpoint_dvd_earlier (c : Bool) {i j : ℕ} (h : i ≤ j) : e c j ∣ e c i := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    refine dvd_trans ?_ ih
    by_cases hc : c = colour j
    · rw [hc]
      exact ⟨y j,T.split j⟩
    · rw [T.retain c j hc]

theorem ratio_dvd_endpoint (j : ℕ) : y j ∣ e (colour j) j := by
  rw [T.split j]
  exact dvd_mul_left ..

/-- Two zero ratios at the same geometric point lie on the same seed divisor. -/
theorem same_colour_of_ratio_zeros (f : D →+* Ω) {i j : ℕ}
    (hi : f (y i) = 0) (hj : f (y j) = 0) : colour i = colour j := by
  have hs (n : ℕ) (h : f (y n) = 0) : f (e (colour n) 0) = 0 := by
    obtain ⟨b,hb⟩ := (T.ratio_dvd_endpoint n).trans (T.endpoint_dvd_earlier _ (Nat.zero_le n))
    rw [hb, map_mul, h, zero_mul]
  have hdiff := congrArg f T.seeds
  rw [map_sub, map_one] at hdiff
  have h₁ := hs i hi
  have h₂ := hs j hj
  cases ci : colour i <;> cases cj : colour j <;> simp_all

/-- If a zero ratio has nonzero successor, no later ratio can vanish,
including those on the other colour. -/
theorem later_ratio_nonzero (f : D →+* Ω) {i j : ℕ} (hij : i < j)
    (hi : f (y i) = 0) (hnew : f (e (colour i) (i+1)) ≠ 0) : f (y j) ≠ 0 := by
  intro hj
  have hc := T.same_colour_of_ratio_zeros f hi hj
  have hd := (T.ratio_dvd_endpoint j).trans (T.endpoint_dvd_earlier _ hij)
  obtain ⟨a,ha⟩ := hd
  apply hnew
  rw [hc,ha,map_mul,hj,zero_mul]

/-- With at most s simultaneous zeros of the two coordinates, at most s+1
ordinary ratios vanish at one geometric point. -/
theorem ratio_zero_card_le (f : D →+* Ω) (I : Finset ℕ) {s : ℕ}
    (hcoll : (I.filter (fun i => f (y i) = 0 ∧ f (e (colour i) (i+1)) = 0)).card ≤ s) :
    (I.filter (fun i => f (y i) = 0)).card ≤ s+1 := by
  classical
  let both := I.filter (fun i => f (y i) = 0 ∧ f (e (colour i) (i+1)) = 0)
  let zeros := I.filter (fun i => f (y i) = 0)
  let simple := zeros \ both
  have hmem {i : ℕ} (hi : i ∈ simple) : f (y i) = 0 ∧ f (e (colour i) (i+1)) ≠ 0 := by
    obtain ⟨hz,hb⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hI,h0⟩ := Finset.mem_filter.mp hz
    exact ⟨h0,fun h => hb (Finset.mem_filter.mpr ⟨hI,h0,h⟩)⟩
  have hone : simple.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi₀,hi'⟩ := hmem hi
    obtain ⟨hj₀,hj'⟩ := hmem hj
    exact le_antisymm (le_of_not_gt fun h => T.later_ratio_nonzero f h hj₀ hj' hi₀)
      (le_of_not_gt fun h => T.later_ratio_nonzero f h hi₀ hi' hj₀)
  have hsub : zeros ⊆ both ∪ simple := by
    intro i hi
    by_cases hb : i ∈ both
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hb⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  exact hle.trans (Nat.add_le_add hcoll hone)

/-- Of s+2 disjoint scalar-weighted blocks of ratios, at least one is
nonzero at a given geometric point. Scalars may have different images
under the second point used in a comparison. -/
theorem exists_nonzero_block {k : Type*} [Field k] [Algebra k D]
    (f : D →+* Ω) {s R : ℕ} (b : Fin (s+2) → BoundedRatioBlock k R)
    (hdis : Pairwise fun i j => Disjoint (b i).support (b j).support)
    (hcoll : ∀ I : Finset ℕ, (I.filter
      (fun i => f (y i) = 0 ∧ f (e (colour i) (i+1)) = 0)).card ≤ s) :
    ∃ j, f ((b j).value y) ≠ 0 := by
  classical
  let I := Finset.univ.biUnion (fun j => (b j).support)
  let Z := I.filter (fun i => f (y i) = 0)
  have hZ := T.ratio_zero_card_le f I (hcoll I)
  by_contra! h
  have hex (j : Fin (s+2)) : ∃ i ∈ (b j).support, f (y i) = 0 := by
    by_contra! hn
    apply (show f ((b j).value y) ≠ 0 from ?_) (h j)
    change f (algebraMap k D (b j).scalar * ∏ i ∈ (b j).support, y i ^ (b j).exponent i) ≠ 0
    rw [map_mul, map_prod]
    refine mul_ne_zero ((map_ne_zero (f.comp (algebraMap k D))).mpr (b j).scalar_ne) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hn i hi)
  choose pick hin hz using hex
  let g (j : Fin (s+2)) : Z := ⟨pick j,Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hin j⟩,hz j⟩⟩
  have inj : Function.Injective g := by
    intro a b he
    by_contra hne
    have eq : pick a = pick b := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (hdis hne) (hin a) (eq ▸ hin b)
  have hle : s + 2 ≤ Z.card := by simpa using Fintype.card_le_of_injective g inj
  change Z.card ≤ s+1 at hZ
  omega

end EndpointRecurrence

open Filter Polynomial
open scoped Polynomial

/-- Finite-stage data supplied by a pair of protected points. The shared
coordinate field contains both images of the final constants. The generator
slots belong to the finite stage, over its prime ring. -/
structure ProtectedPair {k : Type*} [Field k] [Algebra k D] (A : Subring D)
    (f g : D →+* Ω) (i : ℕ) (t : D) where
  K : Subfield Ω
  φ : A →ₐ[ℤ] K
  ψ : A →ₐ[ℤ] K
  eval₁ : ∀ x : A, (φ x : Ω) = f x
  eval₂ : ∀ x : A, (ψ x : Ω) = g x
  constants₁ : ∀ a : k, f (algebraMap k D a) ∈ K
  constants₂ : ∀ a : k, g (algebraMap k D a) ∈ K
  slots : Finset ℕ
  generators : ℕ → A
  generate : Algebra.adjoin ℤ (generators '' (slots : Set ℕ)) = ⊤
  m : ℕ
  M : ℕ
  H : ℕ
  markerBound : 6 ≤ H
  slotBound : ∀ j ∈ slots, 6 < j ∧ j ≤ H
  low₁ : K[X]
  low₂ : K[X]
  lowDegree₁ : low₁.natDegree ≤ 3
  lowDegree₂ : low₂.natDegree ≤ 3
  c₁ : K
  c₂ : K
  degree : f t ≠ 0 → i * (m+H) < (minpoly K (f t)).natDegree
  equation₁ : f t ^ M + aeval (f t) (MixedSeparation.ratioTail m slots (φ ∘ generators) low₁ c₁) = 0
  equation₂ : g t ^ M + aeval (g t) (MixedSeparation.ratioTail m slots (ψ ∘ generators) low₂ c₂) = 0

/-- The last ratio of a nonzero block identifies the two maps on the
whole protected old stage. Earlier ratios and the two possibly distinct
evaluations of the block scalar lie in the common coordinate field. -/
theorem ProtectedPair.agree_of_block {k : Type*} [Field k] [Algebra k D]
    {A : Subring D} {f g : D →+* Ω} {bound : ℕ} (y : ℕ → D) (b : BoundedRatioBlock k bound)
    (P : ProtectedPair (k := k) A f g (b.support.max' b.nonempty) (y (b.support.max' b.nonempty)))
    (hprior : ∀ j < b.support.max' b.nonempty, y j ∈ A) (hbound : bound ≤ b.support.max' b.nonempty)
    (hnz : f (b.value y) ≠ 0) (heq : f (b.value y) = g (b.value y)) :
    f.comp A.subtype = g.comp A.subtype := by
  classical
  let i := b.support.max' b.nonempty
  let d := b.exponent i
  let a := ∏ j ∈ b.support.erase i, y j ^ b.exponent j
  have hi : i ∈ b.support := Finset.max'_mem ..
  have ha : a ∈ A := A.prod_mem fun j hj => A.pow_mem
    (hprior j (lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_erase.mp hj).2)
      (Finset.mem_erase.mp hj).1)) _
  let w₁ : P.K := ⟨f (algebraMap k D b.scalar),P.constants₁ _⟩ * P.φ ⟨a,ha⟩
  let w₂ : P.K := ⟨g (algebraMap k D b.scalar),P.constants₂ _⟩ * P.ψ ⟨a,ha⟩
  have hrepr : b.value y = (algebraMap k D b.scalar * a) * y i ^ d := by
    rw [BoundedRatioBlock.value, CharTwoCounterexample.ratioBlock,
      ← Finset.prod_erase_mul _ _ hi, mul_assoc]
  have h₁ : f (b.value y) = (w₁ : Ω) * f (y i) ^ d := by
    rw [hrepr, map_mul, map_mul, map_pow]
    change _ = (f (algebraMap k D b.scalar) * (P.φ ⟨a,ha⟩ : Ω)) * _
    rw [P.eval₁]
  have h₂ : g (b.value y) = (w₂ : Ω) * g (y i) ^ d := by
    rw [hrepr, map_mul, map_mul, map_pow]
    change _ = (g (algebraMap k D b.scalar) * (P.ψ ⟨a,ha⟩ : Ω)) * _
    rw [P.eval₂]
  have hd := b.bounded i hi
  have hnon : (w₁ : Ω) * f (y i) ^ d ≠ 0 := h₁ ▸ hnz
  have hratio : f (y i) ≠ 0 := fun h => hnon (by rw [h, zero_pow hd.1.ne', mul_zero])
  obtain ⟨_, hφ⟩ := MixedSeparation.protected_points_agree (w := w₁) (w' := w₂) P.φ P.ψ P.slots P.generators P.generate
    P.markerBound P.slotBound P.lowDegree₁ P.lowDegree₂ P.c₁ P.c₂ hd.1 (hd.2.trans hbound)
    hnon (h₁.symm.trans (heq.trans h₂)) (P.degree hratio) P.equation₁ P.equation₂
  ext x
  exact (P.eval₁ x).symm.trans ((congrArg (fun v : A →ₐ[ℤ] P.K => (v x : Ω)) hφ).trans (P.eval₂ x))

/-- An infinite disjoint family separates two points after both are protected
at all sufficiently late stages. For each proposed unequal pair, s+2 new
blocks suffice to find one with nonzero common value. -/
theorem separating_two_endpoint_blocks {k : Type*} [Field k] [Algebra k D]
    (A : ℕ → Subring D) (hmono : Monotone A) (hcover : ∀ x : D, ∃ i, x ∈ A i)
    (colour : ℕ → Bool) (e : Bool → ℕ → D) (y : ℕ → D) (T : EndpointRecurrence colour e y)
    (hprior : ∀ j i, j < i → y j ∈ A i) {s bound : ℕ} (b : ℕ → BoundedRatioBlock k bound)
    (hdis : Pairwise fun i j => Disjoint (b i).support (b j).support)
    (f g : D →+* Ω)
    (hcoll : ∀ I : Finset ℕ, (I.filter
      (fun i => f (y i) = 0 ∧ f (e (colour i) (i+1)) = 0)).card ≤ s)
    (hprotect : ∀ᶠ i in atTop, Nonempty (ProtectedPair (k := k) (A i) f g i (y i)))
    (hagree : ∀ j, f ((b j).value y) = g ((b j).value y)) : f = g := by
  classical
  by_contra hfg
  have hlate := ((eventually_ne_restrictions A hmono hcover hfg).and hprotect).and (eventually_ge_atTop bound)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlate
  let last (j : ℕ) := (b j).support.max' (b j).nonempty
  have hlast (j : ℕ) : last j ∈ (b j).support := Finset.max'_mem ..
  have hinj : Function.Injective last := by
    intro a b h
    by_contra hne
    exact Finset.disjoint_left.mp (hdis hne) (hlast a) (h ▸ hlast b)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hinj.nat_tendsto_atTop.eventually (eventually_ge_atTop N))
  let sel (j : Fin (s+2)) := J+j.val
  have hs : Function.Injective sel := fun a b h => Fin.ext (Nat.add_left_cancel h)
  obtain ⟨j,hj⟩ := T.exists_nonzero_block f (fun j => b (sel j)) (fun _ _ h => hdis (hs.ne h)) hcoll
  have hJN := hJ (sel j) (Nat.le_add_right ..)
  obtain ⟨⟨hne,⟨P⟩⟩,hbound⟩ := hN (last (sel j)) hJN
  exact hne (P.agree_of_block y (b (sel j)) (fun i hi => hprior i _ hi) hbound hj (hagree _))

/-- Over finite stage constants the ring generated by the initial blocks
is itself a finite projection. Relations amongst the chosen blocks are
permitted. -/
theorem finite_over_prime_block_ring (p : ℕ) [Fact p.Prime] (k : Type*)
    [Field k] [Finite k] [Algebra (ZMod p) k] [Algebra k D] [Algebra.FiniteType k D]
    {ι : Type*} (a : ι → D) (hfin : Module.Finite (Algebra.adjoin k (Set.range a)) D) :
    Module.Finite (Subring.closure (Set.range a)) D := by
  have : Algebra.FiniteType ℤ D := Algebra.FiniteType.trans (R := ℤ) (S := k) (A := D) inferInstance inferInstance
  exact Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨integral_block_closure_of_algebraic_constants p k (Set.range a) inferInstance,
      Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ D⟩

/-- An integral tower over an initial finite stage is integral over the
images of its block algebra, even when the block family is dependent. -/
theorem integral_over_images_of_stage_blocks {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra k D] [Algebra A D] [IsScalarTower k A D] [Algebra.IsIntegral A D]
    {ι : Type*} (a : ι → A) (hfin : Module.Finite (Algebra.adjoin k (Set.range a)) A) :
    Algebra.IsIntegral (Algebra.adjoin k (Set.range (fun i => algebraMap A D (a i)))) D := by
  let B := Algebra.adjoin k (Set.range a)
  let C := Algebra.adjoin k (Set.range (fun i => algebraMap A D (a i)))
  let j := IsScalarTower.toAlgHom k A D
  have hBC : B ≤ C.comap j := by
    apply Algebra.adjoin_le_iff.mpr
    rintro x ⟨i,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  let ι := (j.comp B.val).codRestrict C fun x => hBC x.property
  have h₁ : (algebraMap B A).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have h₂ : (algebraMap A D).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have h : ((algebraMap C D).comp ι.toRingHom).IsIntegral :=
    RingHom.IsIntegral.trans (algebraMap B A) (algebraMap A D) h₁ h₂
  exact algebraMap_isIntegral_iff.mp (RingHom.IsIntegral.tower_top _ _ h)

/-- Two-colour Frobenius return inside a subring containing the disjoint
blocks. The finite anchor consists of s+2 block values in a common stage.
All other inputs are the point collision bound and the protected-stage
degree and generator data used in the consecutive-slot comparison. -/
theorem pow_mem_of_two_endpoint_projection (p : ℕ) [Fact p.Prime] [CharP D p]
    {k A : Type*} [Field k] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    [CommRing A] [Algebra k A] [Algebra k D] [Algebra A D] [IsScalarTower k A D]
    [Algebra.IsIntegral A D] (stages : ℕ → Subring D) (hmono : Monotone stages)
    (hcover : ∀ x : D, ∃ i, x ∈ stages i)
    (colour : ℕ → Bool) (e : Bool → ℕ → D) (y : ℕ → D) (T : EndpointRecurrence colour e y)
    (hprior : ∀ j i, j < i → y j ∈ stages i) {s bound : ℕ} (b : ℕ → BoundedRatioBlock k bound)
    (hdis : Pairwise fun i j => Disjoint (b i).support (b j).support)
    (a : Fin (s+2) → A) (hfin : Module.Finite (Algebra.adjoin k (Set.range a)) A)
    (hmem : ∀ i, ∃ n, algebraMap A D (a i) = (b n).value y)
    (hcoll : ∀ (f : D →+* AlgebraicClosure (ZMod p)) (I : Finset ℕ), (I.filter
      (fun i => f (y i) = 0 ∧ f (e (colour i) (i+1)) = 0)).card ≤ s)
    (hprotect : ∀ f g : D →+* AlgebraicClosure (ZMod p), ∀ᶠ i in atTop,
      Nonempty (ProtectedPair (k := k) (stages i) f g i (y i)))
    (S : Subring D) (hS : ∀ n, (b n).value y ∈ S) (x : D) :
    ∃ n : ℕ, x ^ (p ^ n) ∈ S := by
  classical
  let initial (i : Fin (s+2)) := algebraMap A D (a i)
  let W := Finset.univ.image initial
  let G := Set.range (fun n => (b n).value y)
  have hW : (W : Set D) = Set.range initial := by simp [W]
  apply pow_mem_of_projection_over_algebraic_constants p k W G _ _ _ S _ x
  · rw [hW]
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn⟩ := hmem i
    exact ⟨n,hn.symm⟩
  · rw [hW]
    exact integral_over_images_of_stage_blocks a hfin
  · intro f g hagree
    exact separating_two_endpoint_blocks stages hmono hcover colour e y T hprior b hdis f g
      (hcoll f) (hprotect f g) (fun n => hagree _ (Set.mem_range_self n))
  · rintro _ ⟨n,rfl⟩
    exact hS n

/-- The two-endpoint finite-stage criteria imply individual Frobenius return
for every subring with a strict chain, using the fixed-top small-divisor
classification to extract the family of disjoint bounded blocks. -/
theorem elementwise_return_of_two_endpoint_stages (p : ℕ) [Fact p.Prime]
    [IsDomain D] [CharP D p] [Algebra (ZMod p) D]
    {k : Type*} [Field k] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] [Algebra k D]
    (stages : ℕ → Subring D) (hmono : Monotone stages) (hcover : ∀ x : D, ∃ i, x ∈ stages i)
    (colour : ℕ → Bool) (e : Bool → ℕ → D) (y : ℕ → D) (T : EndpointRecurrence colour e y)
    (hprior : ∀ j i, j < i → y j ∈ stages i) (s : ℕ)
    (hcoll : ∀ (f : D →+* AlgebraicClosure (ZMod p)) (I : Finset ℕ), (I.filter
      (fun i => f (y i) = 0 ∧ f (e (colour i) (i+1)) = 0)).card ≤ s)
    (hprotect : ∀ f g : D →+* AlgebraicClosure (ZMod p), ∀ᶠ i in atTop,
      Nonempty (ProtectedPair (k := k) (stages i) f g i (y i)))
    (L : NonnegativeAdditiveLength D)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (ht : ∀ i, 0 < L.degree (y i))
    (hsmall : ∀ f : D, f ≠ 0 → 0 < L.degree f → HasSmallBlockDivisors L k y f)
    (hproj : ∀ {R : ℕ} (b : ℕ → BoundedRatioBlock k R), BoundedRatioBlock.Ordered b →
       ∃ A : Subalgebra k D, Algebra.IsIntegral A D ∧ ∃ a : Fin (s+2) → A,
         Module.Finite (Algebra.adjoin k (Set.range a)) A ∧ ∀ i, (a i : D) = (b i).value y)
    (S : Subring D) (hbad : ¬ WfDvdMonoid S) (x : D) : ∃ n : ℕ, x ^ (p ^ n) ∈ S := by
  apply elementwise_return_of_ordered_blocks (k := k) p L y hconst ht hsmall _ _ S hbad x
  · intro R b ho
    obtain ⟨A,hA,a,ha,he⟩ := hproj b ho
    refine ⟨s+2, integral_block_closure_of_algebraic_constants p k _ ?_⟩
    have h := integral_over_images_of_stage_blocks a ha (D := D)
    change Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i : Fin (s+2) => (b i).value y)) D
    have he' : (fun i => algebraMap A D (a i)) = (fun i : Fin (s+2) => (b i).value y) := funext he
    rwa [he'] at h
  · intro R b ho f g hagree
    exact separating_two_endpoint_blocks stages hmono hcover colour e y T hprior b
      (fun _ _ h => ho.disjoint h) f g (hcoll f) (hprotect f g) hagree

/-- A finite prefix of blocks already detects the restrictions of geometric
points to any prescribed finitely generated old subring. Elementwise
Frobenius return gives a finite expression for each generator's power;
one common cutoff works for the entire finite list of generators. -/
theorem finite_prefix_detects_old_stage (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (block : ℕ → D) (old : Finset D)
    (hreturn : ∀ x ∈ old, ∃ a : ℕ, x ^ (p^a) ∈ Subring.closure (Set.range block)) :
    ∃ N : ℕ, ∀ f g : D →+* Ω, (∀ i < N, f (block i) = g (block i)) →
      ∀ x ∈ Subring.closure (old : Set D), f x = g x := by
  classical
  let C (n : ℕ) := Subring.closure (block '' (Finset.range n : Set ℕ))
  have hC : Monotone C := fun _ _ h => Subring.closure_mono
    (Set.image_mono (Finset.range_mono h))
  have hu : Subring.closure (Set.range block) ≤ ⨆ n, C n := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (le_iSup C (i+1)) (Subring.subset_closure ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩)
  have hfinite (x : old) : ∃ n a : ℕ, (x : D) ^ (p^a) ∈ C n := by
    obtain ⟨a,ha⟩ := hreturn x x.property
    obtain ⟨n,hn⟩ := (Subring.mem_iSup_of_directed hC.directed_le).mp (hu ha)
    exact ⟨n,a,hn⟩
  choose n a h using hfinite
  let N := Finset.univ.sup n
  refine ⟨N, ?_⟩
  intro f g hfg
  have hc : C N ≤ f.eqLocus g := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hfg i (Finset.mem_range.mp hi)
  suffices hh : Subring.closure (old : Set D) ≤ f.eqLocus g from fun _ hx => hh hx
  apply Subring.closure_le.mpr
  intro x hx
  let u : old := ⟨x,hx⟩
  have hp : f (x ^ (p^a u)) = g (x ^ (p^a u)) :=
    hc (hC (Finset.le_sup (f := n) (Finset.mem_univ u)) (h u))
  exact iterateFrobenius_inj Ω p (a u) (by simpa only [iterateFrobenius_def, map_pow] using hp)

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointProjection
