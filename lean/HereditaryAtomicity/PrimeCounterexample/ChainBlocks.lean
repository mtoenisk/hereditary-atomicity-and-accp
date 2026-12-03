import HereditaryAtomicity.CharTwoCounterexample.DisjointRatios
import HereditaryAtomicity.PrimeCounterexample.DivisorFloor
import HereditaryAtomicity.PrimeCounterexample.RadicialBlocks

/-!
# Frobenius return from a strict chain

The positive ratios in a strict chain divide its first term. Their total
length is bounded by the length of that term. Small-divisor presentations
therefore give actual chain ratios on strictly ordered finite supports.
The finite projection and the geometric point test apply to these ratios
with their original scalars and exponents.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Filter
open CharTwoCounterexample (ratioBlock exists_ordered_support_subsequence)

variable {k D : Type*} [Field k] [CommRing D] [IsDomain D] [Algebra k D]

/-- A scalar-weighted product with a nonempty support and bounded positive exponents. -/
structure BoundedRatioBlock (k : Type*) [Field k] (R : ℕ) where
  support : Finset ℕ
  exponent : ℕ → ℕ
  scalar : k
  nonempty : support.Nonempty
  scalar_ne : scalar ≠ 0
  bounded : ∀ j ∈ support, 0 < exponent j ∧ exponent j ≤ R

/-- The element represented by a block of ordinary coordinates. -/
def BoundedRatioBlock.value {R : ℕ} (b : BoundedRatioBlock k R) (t : ℕ → D) : D :=
  ratioBlock t b.support b.exponent b.scalar

/-- The entire support of each block precedes the support of each later block. -/
def BoundedRatioBlock.Ordered {R : ℕ} (b : ℕ → BoundedRatioBlock k R) : Prop :=
  ∀ a d, a < d → ∀ i ∈ (b a).support, ∀ j ∈ (b d).support, i < j

theorem BoundedRatioBlock.Ordered.disjoint {R : ℕ} {b : ℕ → BoundedRatioBlock k R}
    (h : BoundedRatioBlock.Ordered b) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (b i).support (b j).support := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (lt_irrefl x) (h i j hlt x hi x hj)
  · exact (lt_irrefl x) (h j i hgt x hj x hi)

/-- The bound on exponents and the cutoff can depend on the fixed dividend. -/
def HasSmallBlockDivisors (L : NonnegativeAdditiveLength D) (k : Type*) [Field k] [Algebra k D]
    (t : ℕ → D) (f : D) : Prop :=
  ∃ (R : ℕ) (ε : ℝ), 0 < ε ∧ ∀ y : D, y ∣ f → 0 < L.degree y → L.degree y < ε →
    ∃ (s : Finset ℕ) (e : ℕ → ℕ) (c : k), c ≠ 0 ∧ y = ratioBlock t s e c ∧
      ∀ j ∈ s, 0 < e j ∧ e j ≤ R

omit [IsDomain D] in
private theorem BoundedRatioBlock.coord_dvd {R : ℕ} (b : BoundedRatioBlock k R)
    (t : ℕ → D) {j : ℕ} (hj : j ∈ b.support) : t j ∣ b.value t :=
  (dvd_pow_self _ (b.bounded j hj).1.ne').trans
    ((Finset.dvd_prod_of_mem (fun i => t i ^ b.exponent i) hj).trans (dvd_mul_left ..))

/-- Extract blocks equal to actual chain ratios. Each retained coordinate
divides its block, so its positive length bounds from below the cost of
every occurrence, even when all exponents have a common factor. -/
theorem exists_ordered_blocks_of_chain (L : NonnegativeAdditiveLength D) (t x a : ℕ → D)
    (ht : ∀ j, 0 < L.degree (t j)) (hx : ∀ n, x n ≠ 0)
    (ha : ∀ n, 0 < L.degree (a n)) (hstep : ∀ n, x n = x (n + 1) * a n)
    (hdiv : HasSmallBlockDivisors L k t (x 0)) :
    ∃ (R : ℕ) (b : ℕ → BoundedRatioBlock k R) (φ : ℕ → ℕ),
      StrictMono φ ∧ BoundedRatioBlock.Ordered b ∧ ∀ n, (b n).value t = a (φ n) := by
  classical
  have ha0 (n : ℕ) : a n ≠ 0 := right_ne_zero_of_mul (hstep n ▸ hx n)
  have hdvd (n : ℕ) : x n ∣ x 0 := by
    induction n with
    | zero => exact dvd_rfl
    | succ n ih => exact Dvd.dvd.trans ⟨a n, hstep n⟩ ih
  have hrec (n : ℕ) : L.degree (x n) = L.degree (x (n+1)) + L.degree (a n) :=
    (congrArg L.degree (hstep n)).trans (L.map_mul _ _ (hx _) (ha0 _))
  have hbudget (N : ℕ) : (∑ i ∈ Finset.range N, L.degree (a i)) + L.degree (x N) =
      L.degree (x 0) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ]; linarith [hrec N]
  have hsum : Summable (fun n => L.degree (a n)) :=
    summable_of_sum_range_le (fun n => (ha n).le) (fun N => by
      linarith only [hbudget N, L.nonneg (x N) (hx N)])
  obtain ⟨R, ε, hε, hsmall⟩ := hdiv
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually_lt_const hε)
  have hblock (n : ℕ) : ∃ b : BoundedRatioBlock k R, b.value t = a (n + N) := by
    let m := n + N
    have hd : a m ∣ x 0 := (show a m ∣ x m from
      ⟨x (m+1), (hstep m).trans (mul_comm ..)⟩).trans (hdvd m)
    obtain ⟨s, e, c, hc, heq, he⟩ := hsmall (a m) hd (ha m) (hN m (by dsimp [m]; omega))
    have hs : s.Nonempty := by
      by_contra! hempty
      have hec : a m = algebraMap k D c := by simpa [ratioBlock, hempty] using heq
      exact (ha m).ne' ((congrArg L.degree hec).trans
        (L.map_unit _ ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k D))))
    exact ⟨⟨s, e, c, hs, hc, he⟩, heq.symm⟩
  choose b hb using hblock
  have hcost (n j : ℕ) (hj : j ∈ (b n).support) : L.degree (t j) ≤ L.degree (a (n+N)) := by
    obtain ⟨z, hz⟩ := (b n).coord_dvd t hj
    rw [hb] at hz
    obtain ⟨ht0, hz0⟩ := mul_ne_zero_iff.mp (hz ▸ ha0 (n+N))
    rw [hz, L.map_mul _ _ ht0 hz0]
    exact le_add_of_nonneg_right (L.nonneg z hz0)
  have hescape (B : ℕ) : ∀ᶠ n in atTop, ∀ j ∈ (b n).support, B < j := by
    have hcut (j : ℕ) : ∀ᶠ n in atTop, L.degree (a (n+N)) < L.degree (t j) := by
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually_lt_const (ht j))
      exact eventually_atTop.mpr ⟨M, fun n hn => hM _ (by omega)⟩
    have hall := (Finset.eventually_all (Finset.range (B+1))).mpr fun j _ => hcut j
    filter_upwards [hall] with n hn j hj
    by_contra! hle
    exact (hn j (Finset.mem_range.mpr (by omega))).not_ge (hcost n j hj)
  obtain ⟨ψ, hψ, _, horder⟩ := exists_ordered_support_subsequence (fun n => (b n).support)
    hescape (P := fun _ => True) (Eventually.of_forall (fun _ => trivial)).frequently
  exact ⟨R, b ∘ ψ, fun n => ψ n + N, fun _ _ h => Nat.add_lt_add_right (hψ h) N,
    horder, fun n => hb (ψ n)⟩

/-- The ring of any selected finite prefix of blocks, over the prime subring. -/
def BoundedRatioBlock.prefixRing {R : ℕ} (b : ℕ → BoundedRatioBlock k R) (t : ℕ → D)
    (r : ℕ) : Subring D := Subring.closure (Set.range (fun i : Fin r => (b i).value t))

/-- Every non-ACCP subring contains an individual Frobenius power of every
ambient element. The finite projection chooses how many initial blocks to use,
and the geometric comparison uses the entire ordered family. -/
theorem elementwise_return_of_ordered_blocks
    (p : ℕ) [Fact p.Prime] [CharP D p] [Algebra (ZMod p) D]
    (L : NonnegativeAdditiveLength D) (t : ℕ → D)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (ht : ∀ j, 0 < L.degree (t j))
    (hsmall : ∀ f : D, f ≠ 0 → 0 < L.degree f → HasSmallBlockDivisors L k t f)
    (hproj : ∀ {R : ℕ} (b : ℕ → BoundedRatioBlock k R), BoundedRatioBlock.Ordered b →
      ∃ r : ℕ, Algebra.IsIntegral (BoundedRatioBlock.prefixRing b t r) D)
    (hsep : ∀ {R : ℕ} (b : ℕ → BoundedRatioBlock k R), BoundedRatioBlock.Ordered b →
      ∀ f g : D →+* AlgebraicClosure (ZMod p),
        (∀ n, f ((b n).value t) = g ((b n).value t)) → f = g)
    (S : Subring D) (hbad : ¬ WfDvdMonoid S) (v : D) :
    ∃ h : ℕ, v ^ (p ^ h) ∈ S := by
  classical
  obtain ⟨x, a, hx, ha, hstep⟩ := Factorization.not_wfDvdMonoid_iff_exists_nonunit_chain.mp hbad
  have hxD (n : ℕ) : (x n : D) ≠ 0 := fun h => hx n (Subtype.ext h)
  have hrec (n : ℕ) : (x n : D) = (x (n+1) : D) * (a n : D) := congrArg Subtype.val (hstep n)
  have haD (n : ℕ) : (a n : D) ≠ 0 := right_ne_zero_of_mul (hrec n ▸ hxD n)
  have hpos (n : ℕ) : 0 < L.degree (a n : D) := by
    apply lt_of_le_of_ne (L.nonneg _ (haD n))
    intro hz
    exact ha n (subring_isUnit_of_integral S _ (fun h => haD n (congrArg Subtype.val h))
      (hconst _ (haD n) hz.symm))
  have htop : 0 < L.degree (x 0 : D) := by
    rw [hrec 0, L.map_mul _ _ (hxD _) (haD _)]
    exact add_pos_of_nonneg_of_pos (L.nonneg _ (hxD _)) (hpos _)
  obtain ⟨R, b, φ, _, ho, hb⟩ := exists_ordered_blocks_of_chain L t (fun n => (x n : D))
    (fun n => (a n : D)) ht hxD hpos hrec (hsmall _ (hxD _) htop)
  obtain ⟨r, hr⟩ := hproj b ho
  let W := Finset.univ.image (fun i : Fin r => (b i).value t)
  let G := Set.range (fun n => (b n).value t)
  have hWG : (W : Set D) ⊆ G := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i, rfl⟩
  have : Algebra.IsIntegral (Subring.closure (W : Set D)) D := by
    have hW : (W : Set D) = Set.range (fun i : Fin r => (b i).value t) := by
      ext z
      change z ∈ Finset.univ.image _ ↔ ∃ i : Fin r, (b i).value t = z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [hW]
    exact hr
  obtain ⟨h, hh⟩ := exists_pow_mem_closure_of_separating_blocks p W G hWG
    (fun f g heq => hsep b ho f g (fun n => heq _ ⟨n, rfl⟩)) v
  have hsub : Subring.closure G ≤ S := by
    apply Subring.closure_le.mpr
    rintro z ⟨n, rfl⟩
    change (b n).value t ∈ S
    rw [hb n]
    exact (a (φ n)).property
  exact ⟨h, hsub hh⟩

end HereditaryAtomicity.PrimeCounterexample
