import HereditaryAtomicity.CharTwoCounterexample.Specialization
import HereditaryAtomicity.CharTwoCounterexample.OrdinaryCover
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Residue degrees of protected sheets

At a polynomial place of the parameter line, arithmetic Frobenius raises each
reduced sheet value to the cardinality of the base residue field. Passing to a
label of residue degree `s` replaces the permutation by its `s`th power. A full
return cycle on distinct nonzero sheets determines their exact residue degree.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open Polynomial

/-- The return times of an algebraic element under arithmetic Frobenius are
exactly the multiples of its residue degree, including return time zero. -/
theorem residueDegree_dvd_iff_frobenius_return {k Ω : Type*} [Field k] [Finite k]
    [Field Ω] [Algebra k Ω] {x : Ω} (hx : IsIntegral k x) (n : ℕ) :
    (minpoly k x).natDegree ∣ n ↔ x ^ (Nat.card k ^ n) = x := by
  rw [(minpoly.irreducible hx).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
    minpoly.dvd_iff]
  simp [sub_eq_zero]

section LabelFields

variable {K L ι : Type*} [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]

/-- The degree of a finite coordinate field divides exactly the common Frobenius
return times of any family generating it. -/
theorem labelDegree_dvd_iff_frobenius_return (a : ι → L)
    (hgen : IntermediateField.adjoin K (Set.range a) = ⊤) (n : ℕ) :
    Module.finrank K L ∣ n ↔ ∀ j, a j ^ (Nat.card K ^ n) = a j := by
  classical
  let _ := Fintype.ofFinite K
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hpow (x : L) : (φ ^ n) x = x ^ (Nat.card K ^ n) := by
    simp only [φ, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card]
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L, orderOf_dvd_iff_pow_eq_one]
  change φ ^ n = 1 ↔ _
  constructor
  · intro h j
    rw [← hpow, h, AlgEquiv.one_apply]
  · intro h
    ext x
    have hx : x ∈ IntermediateField.adjoin K (Set.range a) := hgen ▸ trivial
    change (φ ^ n) x = x
    refine IntermediateField.adjoin_induction K (p := fun y _ ↦ (φ ^ n) y = y)
      ?_ (fun r ↦ (φ ^ n).commutes r) ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact (hpow _).trans (h j)
    · intro u v _ _ hu hv
      simp [map_add, hu, hv]
    · intro u _ hu
      simp [map_inv₀, hu]
    · intro u v _ _ hu hv
      simp [map_mul, hu, hv]

/-- Coordinate returns can be checked in the common geometric field. -/
theorem labelDegree_dvd_iff_embedded_frobenius_return {Ω : Type*} [Field Ω] [Algebra K Ω]
    (e : L →ₐ[K] Ω) (a : ι → L) (hgen : IntermediateField.adjoin K (Set.range a) = ⊤)
    (n : ℕ) :
    Module.finrank K L ∣ n ↔ ∀ j, e (a j) ^ (Nat.card K ^ n) = e (a j) := by
  rw [labelDegree_dvd_iff_frobenius_return a hgen]
  constructor
  · intro h j
    rw [← map_pow, h j]
  · intro h j
    apply e.injective
    rw [map_pow]
    exact h j

/-- The actual orbit length of a label is the degree of its generated coordinate
field whenever labels are distinguished by their coordinates. -/
theorem label_minimalPeriod_eq_finrank {I Ω : Type*} [Field Ω] [Algebra K Ω]
    (p : I → I) (coords : I → ι → Ω) (hcoords : Function.Injective coords)
    (haction : ∀ i j, coords (p i) j = coords i j ^ Nat.card K)
    (i : I) (e : L →ₐ[K] Ω) (a : ι → L) (hi : ∀ j, coords i j = e (a j))
    (hgen : IntermediateField.adjoin K (Set.range a) = ⊤) :
    Function.minimalPeriod p i = Module.finrank K L := by
  have hiter (n : ℕ) (t : I) (j : ι) :
      coords (p^[n] t) j = coords t j ^ (Nat.card K ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', haction, ih, ← pow_mul, Nat.pow_succ]
  have hdiv (n : ℕ) : Function.minimalPeriod p i ∣ n ↔ Module.finrank K L ∣ n := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd,
      labelDegree_dvd_iff_embedded_frobenius_return e a hgen]
    change (p^[n] i = i) ↔ _
    constructor
    · intro h j
      rw [← hi j, ← hiter n i j, h]
    · intro h
      apply hcoords
      funext j
      rw [hiter, hi, h j]
  exact Nat.dvd_antisymm ((hdiv _).mpr dvd_rfl) ((hdiv _).mp dvd_rfl)

end LabelFields

/-- The transitive first returns supplied by the arithmetic group give a
single cycle on each labelled fibre. -/
theorem isCycleOn_fiber_of_transitive_returns {X I : Type*}
    (f : X → I) (u : Equiv.Perm X) (p : Equiv.Perm I)
    (hu : ∀ x, f (u x) = p (f x))
    (hreturn : ∀ i x y, f x = i → f y = i →
      ∃ n : ℕ, (u ^ (Function.minimalPeriod p i * n)) x = y) (i : I) :
    (u ^ Function.minimalPeriod p i).IsCycleOn {x | f x = i} := by
  let r := Function.minimalPeriod p i
  have hequiv : Function.Semiconj f u p := hu
  have move (x : X) : f ((u ^ r) x) = (p ^ r) (f x) := by
    simpa only [← u.iterate_eq_pow, ← p.iterate_eq_pow] using hequiv.iterate_right r x
  have hfixed : (p ^ r) i = i := by
    simpa only [p.iterate_eq_pow] using (Function.isPeriodicPt_minimalPeriod p i).eq
  constructor
  · apply (u ^ r).bijOn
    intro x
    change f ((u ^ r) x) = i ↔ f x = i
    rw [move]
    simpa only [hfixed] using ((p ^ r).injective.eq_iff (a := f x) (b := i))
  · intro x hx y hy
    obtain ⟨n, hn⟩ := hreturn i x y hx hy
    exact ⟨(n : ℤ), by simpa only [zpow_natCast, ← pow_mul] using hn⟩

/-- A parameter place of degree one modulo the constant-field degree leaves
each protected label orbit's length unchanged. -/
theorem label_period_pow_of_modEq_one {I : Type*} (p : Equiv.Perm I) (i : I)
    {n h : ℕ} (hn : 0 < n) (hcong : n ≡ 1 [MOD h])
    (hdiv : Function.minimalPeriod p i ∣ h) :
    Function.minimalPeriod (p ^ n) i = Function.minimalPeriod p i := by
  have hgcd : Nat.gcd (Function.minimalPeriod p i) n = 1 := by
    rw [Nat.gcd_comm]
    simpa using (hcong.of_dvd hdiv).gcd_eq
  rw [← p.iterate_eq_pow, Function.minimalPeriod_iterate_eq_div_gcd hn.ne', hgcd, Nat.div_one]

/-- Every prescribed representative of the Frobenius conjugacy class occurs at
an unramified prime over the same parameter place. -/
theorem IsFrobeniusPlace.exists_prime_with_frobenius {k S : Type*} [Field k]
    [CommRing S] [Algebra k[X] S] {g : S ≃ₐ[k[X]] S} {P : k[X]}
    (h : IsFrobeniusPlace S g P) :
    ∃ Q : PrimeSpectrum S, Q.asIdeal.under k[X] = Ideal.span {P} ∧
      Algebra.IsUnramifiedAt k[X] Q.asIdeal ∧ g.toAlgHom.IsArithFrobAt Q.asIdeal := by
  obtain ⟨_, _, Q, hQ, hu, σ, hc, hf⟩ := h
  obtain ⟨τ, rfl⟩ := isConj_iff.mp hc
  let Q' := PrimeSpectrum.comap τ.toRingHom Q
  have hfix : Q'.asIdeal.under k[X] = Q.asIdeal.under k[X] := by
    ext x
    change τ (algebraMap k[X] S x) ∈ Q.asIdeal ↔ algebraMap k[X] S x ∈ Q.asIdeal
    rw [τ.commutes]
  let : Algebra.IsUnramifiedAt k[X] Q.asIdeal := hu
  refine ⟨Q', hfix.trans hQ, ?_, ?_⟩
  · exact Algebra.FormallyUnramified.of_equiv
      (Localization.localAlgEquiv Q'.asIdeal Q.asIdeal τ rfl).symm
  · intro x
    change τ (g x - x ^ Nat.card (k[X] ⧸ Q'.asIdeal.under k[X])) ∈ Q.asIdeal
    rw [map_sub, map_pow, hfix]
    have hx := hf (τ x)
    change τ (g (τ.symm (τ x))) - (τ x) ^ Nat.card (k[X] ⧸ Q.asIdeal.under k[X])
      ∈ Q.asIdeal at hx
    rwa [τ.symm_apply_apply] at hx

attribute [local instance] RingHom.ker_isPrime in
/-- An unramified point of an affine twist satisfying the semilinear Frobenius
identity gives a prescribed-class place on the parameter line. The base
polynomial is the actual minimal polynomial of its parameter value. -/
theorem isFrobeniusPlace_of_semilinear_point
    {k S Ω : Type*} [Field k] [Finite k] [CommRing S] [Algebra k[X] S]
    [Field Ω] [Algebra k Ω] (g : S ≃ₐ[k[X]] S) (value : S →+* Ω)
    (α : Ω) (hint : IsIntegral k α)
    (hbase : ∀ f : k[X], value (algebraMap k[X] S f) = aeval α f)
    (hunram : Algebra.IsUnramifiedAt k[X] (RingHom.ker value))
    (hpoint : ∀ z : S, value (g z) = value z ^ (Nat.card k ^ (minpoly k α).natDegree)) :
    IsFrobeniusPlace S g (minpoly k α) := by
  let Q : PrimeSpectrum S := ⟨RingHom.ker value, RingHom.ker_isPrime value⟩
  have hQ : Q.asIdeal.under k[X] = Ideal.span {minpoly k α} := by
    ext f
    change value (algebraMap k[X] S f) = 0 ↔ _
    rw [hbase, Ideal.mem_span_singleton, minpoly.dvd_iff]
  have hQcard : Nat.card (k[X] ⧸ Q.asIdeal.under k[X]) =
      Nat.card k ^ (minpoly k α).natDegree := by
    rw [hQ]
    let E := k[X] ⧸ Ideal.span {minpoly k α}
    have hdeg : Module.finrank k E = (minpoly k α).natDegree := finrank_quotient_span_eq_natDegree
    have : Module.Finite k E := Module.finite_of_finrank_pos (hdeg ▸ minpoly.natDegree_pos hint)
    exact (Module.natCard_eq_pow_finrank (K := k) (V := E)).trans (congrArg (Nat.card k ^ ·) hdeg)
  refine ⟨minpoly.monic hint, minpoly.irreducible hint, Q, hQ, hunram, g, IsConj.refl g, ?_⟩
  intro z
  change value (g z - z ^ Nat.card (k[X] ⧸ Q.asIdeal.under k[X])) = 0
  rw [map_sub, map_pow, hQcard, hpoint, sub_self]

section Sheets

variable {L Ω J : Type*} [Field L] [Field Ω] [Algebra L Ω]
  {P : L[X]} {s : Finset J} {v : J → Ω}

/-- Reducing the integral linear factors of a generic fibre gives the split
product used for its specialized polynomial over the residue field. -/
theorem split_sheets_after_reduction {S : Type*} [CommRing S] (reduce : S →+* Ω)
    (F : S[X]) (sheets : J → S) (hgeneric : F = ∏ j ∈ s, (X - C (sheets j)))
    (hspecialize : P.map (algebraMap L Ω) = F.map reduce) :
    P.map (algebraMap L Ω) = ∏ j ∈ s, (X - C (reduce (sheets j))) := by
  rw [hspecialize, hgeneric, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]

/-- A separable fibre identifies its finite list of sheets with distinct values. -/
theorem sheetValues_injOn_of_split (hsep : P.Separable)
    (hsplit : P.map (algebraMap L Ω) = ∏ j ∈ s, (X - C (v j))) :
    Set.InjOn v s := by
  have h := hsep.map (f := algebraMap L Ω)
  rw [hsplit] at h
  exact fun _ hx _ hy ↦ separable_prod_X_sub_C_iff'.mp h _ hx _ hy

/-- Each labelled coordinate specializes the polynomial to zero. -/
theorem aeval_sheetValue_eq_zero
    (hsplit : P.map (algebraMap L Ω) = ∏ j ∈ s, (X - C (v j))) {j : J} (hj : j ∈ s) :
    aeval (v j) P = 0 := by
  rw [← eval_map_algebraMap, hsplit, eval_prod]
  exact Finset.prod_eq_zero hj (by simp)

/-- The number of labelled sheets is the degree of the fibre polynomial. -/
theorem card_sheets_eq_natDegree
    (hsplit : P.map (algebraMap L Ω) = ∏ j ∈ s, (X - C (v j))) :
    s.card = P.natDegree := by
  rw [← natDegree_map (f := algebraMap L Ω), hsplit, natDegree_finsetProd_X_sub_C_eq_card]

/-- One labelled sheet of full residue degree proves irreducibility of the entire
specialized monic polynomial. -/
theorem eq_minpoly_and_irreducible_of_full_sheet_degree (hm : P.Monic)
    (hsplit : P.map (algebraMap L Ω) = ∏ j ∈ s, (X - C (v j))) {j : J} (hj : j ∈ s)
    (hdegree : (minpoly L (v j)).natDegree = s.card) :
    P = minpoly L (v j) ∧ Irreducible P := by
  have hz := aeval_sheetValue_eq_zero hsplit hj
  have hi : IsIntegral L (v j) := ⟨P, hm, hz⟩
  have heq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
    (minpoly.dvd L (v j) hz) (hdegree.trans (card_sheets_eq_natDegree hsplit)).symm.le
  exact ⟨heq, heq ▸ minpoly.irreducible hi⟩

end Sheets

section Frobenius

variable {k S : Type*} [Field k] [CommRing S] [Algebra k[X] S]
variable {Ω : Type*} [Field Ω] {ι : Type*}

/-- Powers of a permutation lifted from the chosen arithmetic Frobenius agree
after reduction with repeated powers of the actual base residue cardinality. -/
theorem reduce_sheet_frobenius_pow
    {Q : Ideal S} {σ : S ≃ₐ[k[X]] S} (hσ : σ.toAlgHom.IsArithFrobAt Q)
    (reduce : S →+* Ω) (hker : Q ≤ RingHom.ker reduce)
    (sheets : ι → S) (u : Equiv.Perm ι) (hact : ∀ j, σ (sheets j) = sheets (u j))
    (n : ℕ) (j : ι) :
    reduce (sheets ((u ^ n) j)) = reduce (sheets j) ^ (Nat.card (k[X] ⧸ Q.under k[X]) ^ n) := by
  have step (i : ι) : reduce (sheets (u i)) =
      reduce (sheets i) ^ Nat.card (k[X] ⧸ Q.under k[X]) := by
    rw [← hact]
    have hf : reduce (σ (sheets i) - sheets i ^ Nat.card (k[X] ⧸ Q.under k[X])) = 0 :=
      hker (hσ (sheets i))
    simpa only [map_sub, map_pow, sub_eq_zero] using hf
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' u, Equiv.Perm.mul_apply, step, ih, ← pow_mul, pow_succ]

/-- The base parameter has residue field `AdjoinRoot P`; `L` is the finite residue
field including the label's coordinates. Its relative degree gives exactly the
number of iterations required before Frobenius returns to that label. -/
theorem residueDegree_eq_of_frobenius_cycle
    (P : k[X]) [Fact (Irreducible P)]
    {L : Type*} [Field L] [Finite L] [Algebra (AdjoinRoot P) L]
    [FiniteDimensional (AdjoinRoot P) L] [Algebra L Ω]
    {Q : Ideal S} (hQ : Q.under k[X] = Ideal.span {P})
    {σ : S ≃ₐ[k[X]] S} (hσ : σ.toAlgHom.IsArithFrobAt Q)
    (reduce : S →+* Ω) (hker : Q ≤ RingHom.ker reduce)
    (sheets : ι → S) (u : Equiv.Perm ι) (hact : ∀ j, σ (sheets j) = sheets (u j))
    (fibre : Finset ι)
    (hcycle : (u ^ Module.finrank (AdjoinRoot P) L).IsCycleOn (fibre : Set ι))
    (hinj : Set.InjOn (fun j ↦ reduce (sheets j)) fibre)
    {j : ι} (hj : j ∈ fibre) (hint : IsIntegral L (reduce (sheets j))) :
    (minpoly L (reduce (sheets j))).natDegree = fibre.card := by
  let s := Module.finrank (AdjoinRoot P) L
  have hcard : Nat.card L = Nat.card (k[X] ⧸ Q.under k[X]) ^ s := by
    rw [hQ]
    exact Module.natCard_eq_pow_finrank (K := AdjoinRoot P)
  have returns (n : ℕ) : (minpoly L (reduce (sheets j))).natDegree ∣ n ↔ fibre.card ∣ n := by
    rw [residueDegree_dvd_iff_frobenius_return hint, ← hcycle.pow_apply_eq hj]
    have hv := reduce_sheet_frobenius_pow hσ reduce hker sheets u hact (s * n) j
    rw [pow_mul u s n, pow_mul _ s n, ← hcard] at hv
    rw [← hv]
    exact ⟨fun heq ↦ hinj (hcycle.1.mapsTo.perm_pow n hj) hj heq,
      fun heq ↦ congrArg (fun i ↦ reduce (sheets i)) heq⟩
  exact Nat.dvd_antisymm ((returns _).mpr dvd_rfl) ((returns _).mp dvd_rfl)

/-- A return cycle at the chosen arithmetic Frobenius prime makes the full
specialized sheet polynomial irreducible over the label's residue field.
Separability supplies distinct reductions of the sheets. -/
theorem irreducible_of_arithFrobAt_sheet_cycle
    (P : k[X]) [Fact (Irreducible P)]
    {L : Type*} [Field L] [Finite L] [Algebra (AdjoinRoot P) L]
    [FiniteDimensional (AdjoinRoot P) L] [Algebra L Ω]
    {Q : Ideal S} (hQ : Q.under k[X] = Ideal.span {P})
    {σ : S ≃ₐ[k[X]] S} (hσ : σ.toAlgHom.IsArithFrobAt Q)
    (reduce : S →+* Ω) (hker : Q ≤ RingHom.ker reduce)
    (sheets : ι → S) (u : Equiv.Perm ι) (hact : ∀ j, σ (sheets j) = sheets (u j))
    (fibre : Finset ι)
    (hcycle : (u ^ Module.finrank (AdjoinRoot P) L).IsCycleOn (fibre : Set ι))
    (F : L[X]) (hmonic : F.Monic) (hpos : 0 < F.natDegree) (hsep : F.Separable)
    (hsplit : F.map (algebraMap L Ω) = ∏ j ∈ fibre, (X - C (reduce (sheets j)))) :
    Irreducible F := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp ((card_sheets_eq_natDegree hsplit).symm ▸ hpos)
  have hz := aeval_sheetValue_eq_zero hsplit hj
  have hdeg := residueDegree_eq_of_frobenius_cycle P hQ hσ reduce hker sheets u hact fibre
    hcycle (sheetValues_injOn_of_split hsep hsplit) hj ⟨F, hmonic, hz⟩
  exact (eq_minpoly_and_irreducible_of_full_sheet_degree hmonic hsplit hj hdeg).2

end Frobenius

open scoped IntermediateField in
/-- Enlarging the label field to the common field of protected coordinates
costs at most its extension degree. In particular `[L:K] * iH < d_T` gives
the strict degree bound over that common field used in block recovery. -/
theorem residueDegree_bound_over_common_field
    {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [FiniteDimensional K L]
    {r : Ω} (hr : IsIntegral K r) {bound : ℕ}
    (hlarge : Module.finrank K L * bound < (minpoly K r).natDegree) :
    bound < (minpoly L r).natDegree := by
  let T := L⟮r⟯
  have hrL : IsIntegral L r := hr.tower_top
  let : Module.Finite L T := IntermediateField.adjoin.finiteDimensional hrL
  let : Module.Finite K T := Module.Finite.trans L T
  let v : T := IntermediateField.AdjoinSimple.gen L r
  have hmin : minpoly K r = minpoly K v :=
    minpoly.algHom_eq (T.val.restrictScalars K) T.val.injective v
  by_contra! hsmall
  apply hlarge.not_ge
  calc
    (minpoly K r).natDegree = (minpoly K v).natDegree := congrArg natDegree hmin
    _ ≤ Module.finrank K T := minpoly.natDegree_le v
    _ = Module.finrank K L * Module.finrank L T := (Module.finrank_mul_finrank K L T).symm
    _ ≤ Module.finrank K L * bound :=
      Nat.mul_le_mul_left _ ((IntermediateField.adjoin.finrank hrL).le.trans hsmall)

namespace OrdinaryCover

variable {L : Type*} [Field L]

open Classical in
/-- The polynomial for the nonzero sheets at a protected label. The zero-endpoint
case removes its distinguished linear factor. -/
noncomputable def nonzeroSheetPolynomial (slots : Finset ℕ) (h : ℕ → L)
    (β η α : L) (ℓ : ℕ) (e : L) : L[X] :=
  if e = 0 then (phi slots h β η α ℓ).divX else phi slots h β η α ℓ - C e

open Classical in
/-- The two fibre degrees for the ordinary cover: the full degree away from the endpoint
zeros and one fewer at an endpoint zero. -/
theorem nonzeroSheetPolynomial_isMonicOfDegree (slots : Finset ℕ) (h : ℕ → L)
    (β η α : L) (ℓ : ℕ) (e : L) (H : ℕ) (h8 : 8 ≤ H)
    (hslots : ∀ j ∈ slots, slotDegree j ≤ H) (hM : H < 2 * ℓ + 1) :
    (nonzeroSheetPolynomial slots h β η α ℓ e).IsMonicOfDegree
      (if e = 0 then 2 * ℓ else 2 * ℓ + 1) := by
  classical
  by_cases he : e = 0
  · have hphi : (phi slots h β η α ℓ).IsMonicOfDegree (2 * ℓ + 1) := by
      simpa only [C_0, sub_zero] using
        cover_isMonicOfDegree slots h β η α ℓ 0 H h8 hslots hM
    simp only [nonzeroSheetPolynomial, ite_eq_left he]
    exact ⟨by rw [natDegree_divX_eq_natDegree_tsub_one, hphi.natDegree_eq]; omega,
      monic_X.of_mul_monic_left ((X_mul_endpoint slots h β η α ℓ).symm ▸ hphi.monic)⟩
  · simpa only [nonzeroSheetPolynomial, ite_eq_right he] using
      cover_isMonicOfDegree slots h β η α ℓ e H h8 hslots hM

/-- A nonzero solution of the specialized ordinary equation lies on its
nonzero-sheet polynomial, including at an endpoint zero. -/
theorem aeval_nonzeroSheetPolynomial_of_solution
    {Ω : Type*} [Field Ω] [Algebra L Ω] (slots : Finset ℕ) (h : ℕ → L)
    (β η α : L) (ℓ : ℕ) (e : L) {r : Ω} (hr : r ≠ 0)
    (hsol : aeval r (phi slots h β η α ℓ) = algebraMap L Ω e) :
    aeval r (nonzeroSheetPolynomial slots h β η α ℓ e) = 0 := by
  classical
  by_cases he : e = 0
  · simp only [nonzeroSheetPolynomial, ite_eq_left he]
    rw [he, map_zero, ← X_mul_endpoint slots h β η α ℓ, map_mul, aeval_X] at hsol
    exact (mul_eq_zero.mp hsol).resolve_left hr
  · simp only [nonzeroSheetPolynomial, ite_eq_right he, map_sub, aeval_C, hsol, sub_self]

open Classical in
/-- Specialize the ordinary cover at one protected label and one parameter
prime. Every nonzero solution has degree `M` when the old endpoint is nonzero
and `M-1` when it vanishes. The label residue field may properly extend the
parameter residue field. -/
theorem nonzero_solution_degree_of_arithFrobAt
    {k S Ω ι : Type*} [Field k] [CommRing S] [Algebra k[X] S]
    [Field Ω] [Finite L] [Algebra L Ω]
    (P : k[X]) [Fact (Irreducible P)] [Algebra (AdjoinRoot P) L]
    [FiniteDimensional (AdjoinRoot P) L]
    {Q : Ideal S} (hQ : Q.under k[X] = Ideal.span {P})
    {σ : S ≃ₐ[k[X]] S} (hσ : σ.toAlgHom.IsArithFrobAt Q)
    (reduce : S →+* Ω) (hker : Q ≤ RingHom.ker reduce)
    (sheets : ι → S) (u : Equiv.Perm ι) (hact : ∀ j, σ (sheets j) = sheets (u j))
    (fibre : Finset ι)
    (hcycle : (u ^ Module.finrank (AdjoinRoot P) L).IsCycleOn (fibre : Set ι))
    (slots : Finset ℕ) (h : ℕ → L) (β η α : L) (ℓ : ℕ) (e : L) (H : ℕ)
    (h8 : 8 ≤ H) (hslots : ∀ j ∈ slots, slotDegree j ≤ H) (hM : H < 2 * ℓ + 1)
    (hsep : (nonzeroSheetPolynomial slots h β η α ℓ e).Separable)
    (hsplit : (nonzeroSheetPolynomial slots h β η α ℓ e).map (algebraMap L Ω) =
      ∏ j ∈ fibre, (X - C (reduce (sheets j))))
    {r : Ω} (hr : r ≠ 0)
    (hsol : aeval r (phi slots h β η α ℓ) = algebraMap L Ω e) :
    (minpoly L r).natDegree = (if e = 0 then 2 * ℓ else 2 * ℓ + 1) := by
  classical
  have hdeg := nonzeroSheetPolynomial_isMonicOfDegree slots h β η α ℓ e H h8 hslots hM
  have hpos : 0 < (nonzeroSheetPolynomial slots h β η α ℓ e).natDegree := by
    rw [hdeg.natDegree_eq]
    split <;> omega
  have hirr := irreducible_of_arithFrobAt_sheet_cycle P hQ hσ reduce hker sheets u hact fibre
    hcycle _ hdeg.monic hpos hsep hsplit
  have hz := aeval_nonzeroSheetPolynomial_of_solution slots h β η α ℓ e hr hsol
  rw [← minpoly.eq_of_irreducible_of_monic hirr hz hdeg.monic]
  exact hdeg.natDegree_eq

open Classical in
/-- A conjugacy class at a closed parameter place suffices. Choose an unramified
lift carrying the desired representative, reduce the split sheets there, and read
off exact degrees in the protected label's own residue field. -/
theorem nonzero_solution_degree_of_frobenius_place
    {k S Ω ι : Type*} [Field k] [CommRing S] [Algebra k[X] S]
    [Field Ω] [Finite L] [Algebra L Ω]
    (P : k[X]) [Fact (Irreducible P)] [Algebra (AdjoinRoot P) L]
    [FiniteDimensional (AdjoinRoot P) L]
    (g : S ≃ₐ[k[X]] S) (hp : IsFrobeniusPlace S g P)
    (sheets : ι → S) (u : Equiv.Perm ι) (hact : ∀ j, g (sheets j) = sheets (u j))
    (fibre : Finset ι)
    (hcycle : (u ^ Module.finrank (AdjoinRoot P) L).IsCycleOn (fibre : Set ι))
    (slots : Finset ℕ) (h : ℕ → L) (β η α : L) (ℓ : ℕ) (e : L) (H : ℕ)
    (h8 : 8 ≤ H) (hslots : ∀ j ∈ slots, slotDegree j ≤ H) (hM : H < 2 * ℓ + 1)
    (hsep : (nonzeroSheetPolynomial slots h β η α ℓ e).Separable)
    (hspecialize : ∀ Q : PrimeSpectrum S, Q.asIdeal.under k[X] = Ideal.span {P} →
      Algebra.IsUnramifiedAt k[X] Q.asIdeal → g.toAlgHom.IsArithFrobAt Q.asIdeal →
      ∃ reduce : S →+* Ω, Q.asIdeal ≤ RingHom.ker reduce ∧
        (nonzeroSheetPolynomial slots h β η α ℓ e).map (algebraMap L Ω) =
          ∏ j ∈ fibre, (X - C (reduce (sheets j))))
    {r : Ω} (hr : r ≠ 0) (hsol : aeval r (phi slots h β η α ℓ) = algebraMap L Ω e) :
    (minpoly L r).natDegree = (if e = 0 then 2 * ℓ else 2 * ℓ + 1) := by
  obtain ⟨Q, hQ, hu, hf⟩ := hp.exists_prime_with_frobenius
  obtain ⟨red, hker, hsplit⟩ := hspecialize Q hQ hu hf
  exact nonzero_solution_degree_of_arithFrobAt P hQ hf red hker sheets u hact fibre hcycle
    slots h β η α ℓ e H h8 hslots hM hsep hsplit hr hsol

end OrdinaryCover

end HereditaryAtomicity.CharTwoCounterexample
