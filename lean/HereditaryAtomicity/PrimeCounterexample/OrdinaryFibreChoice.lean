import HereditaryAtomicity.PrimeCounterexample.AffineFibreChoice
import HereditaryAtomicity.PrimeCounterexample.FibreInterpolation
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreParameters

/-!
# Interpolating the ordinary-step polynomials

At a zero of the old endpoint, the ratio coordinate satisfies the degree-`n`
polynomial on the new endpoint-zero branch. At every other protected point
it satisfies the degree-`m+n` eliminant. One tuple of functions in the
interpolation space gives all the free coefficients in both cases.
-/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial
open scoped Classical

/-- The polynomial of the ordinary fibre on its nonvanishing ratio locus. -/
noncomputable def ordinarySpecialization {R : Type*} [CommRing R]
    (e : R) (F : R[X]) (m n : ℕ) : R[X] :=
  if e = 0 then X ^ n + F else OrdinaryPresentation.ratioEliminant e 0 F m n

/-- The lower-order polynomial in the ordinary relation, with each free
coefficient the characteristic power of its interpolation parameter. -/
noncomputable def ordinaryCorrection {A : Type*} [CommRing A] (p : ℕ) {b : ℕ}
    (θ : Fin b → A) : A[X] := 1 + X * ofFn b (fun j => θ j ^ p)

theorem map_fibre_free_coefficients {R S : Type*} [Semiring R] [Semiring S]
    {b : ℕ} (φ : R →+* S) (c : Fin b → R) :
    (ofFn b c).map φ = ofFn b (fun i => φ (c i)) := by
  ext i
  rw [coeff_map]
  by_cases hi : i < b
  · simp [hi]
  · simp [Nat.le_of_not_gt hi]

theorem map_ordinaryCorrection {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) (p : ℕ) {b : ℕ} (θ : Fin b → A) :
    (ordinaryCorrection p θ).map φ = 1 + X * ofFn b (fun j => φ (θ j ^ p)) := by
  simp only [ordinaryCorrection, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_mul, map_X, map_fibre_free_coefficients]

private theorem ordinarySpecialization_injective {k : Type*} [Field k]
    (e : k) (m n b : ℕ) : Function.Injective (fun c : Fin b → k =>
      ordinarySpecialization e (1 + X * ofFn b c) m n) := by
  by_cases he : e = 0
  · simpa only [ordinarySpecialization, ite_eq_left he, OrdinaryPresentation.endpointZeroPolynomial,
      map_zero, sub_zero] using endpoint_zero_fibre_coefficients_injective (k := k) n b
  · simpa only [ordinarySpecialization, ite_eq_right he] using
      nonzero_fibre_coefficients_injective e m n b

/-- Any specified tuple of admissible fibre polynomials has a unique lift of
its free coefficients to the chosen interpolation space. The same global
polynomial is reduced at every label, regardless of the endpoint value. -/
theorem existsUnique_ordinary_interpolation
    {A V ι : Type*} [CommRing A] {k : ι → Type*} [∀ i, Field (k i)]
    (ρ : (i : ι) → A →+* k i) (lift : V → A) (p : ℕ)
    (hV : Function.Bijective (fun v : V => fun i => ρ i ((lift v) ^ p)))
    (e : A) (m n b : ℕ) (f : (i : ι) → (k i)[X])
    (hc : ∃ c : (i : ι) → Fin b → k i, ∀ i, f i =
      ordinarySpecialization (ρ i e) (1 + X * ofFn b (c i)) m n) :
    ∃! θ : Fin b → V, ∀ i, f i = ordinarySpecialization (ρ i e)
      ((ordinaryCorrection p (fun j => lift (θ j))).map (ρ i)) m n := by
  obtain ⟨c, hc⟩ := hc
  choose θ hθ using fun j => hV.surjective (fun i => c i j)
  have hparam (i : ι) :
      (fun j => ρ i (lift (θ j) ^ p)) = c i := funext fun j => congrFun (hθ j) i
  refine ⟨θ, fun i => ?_, ?_⟩
  · rw [map_ordinaryCorrection, hparam, hc]
  · intro η hη
    funext j
    apply hV.injective
    funext i
    have hsame := ((hη i).symm.trans (hc i))
    rw [map_ordinaryCorrection] at hsame
    have heq := ordinarySpecialization_injective (ρ i e) m n b hsame
    exact (congrFun heq j).trans (congrFun (hθ j) i).symm

/-- Free ordinary coefficient blocks at protected closed points giving simultaneous
irreducibility and separation at distinct geometric points. -/
theorem exists_ordinary_fibres_separating_points
    (p : ℕ) [Fact p.Prime] {A ι : Type*} [CommRing A] [Algebra (ZMod p) A]
    [Algebra.FiniteType (ZMod p) A] [Fintype ι] (I : ι ↪ Ideal A)
    (hI : ∀ i, (I i).IsMaximal) (hsu : ∀ i, ClosedPointHsuEstimate p (I i) (hI i))
    (e : A) {m n : ℕ} (hm : 0 < m) (hsize : 32 * (m + 1) ≤ m + n)
    (twists : Finset (AlgebraicClosure (ZMod p))ˣ) (htwist : ∀ x ∈ twists, x ^ p ∈ twists)
    (hinv : ∀ x ∈ twists, x⁻¹ ∈ twists)
    (hgrowth : (4 : ℝ) * (↑(m+n) : ℝ) ^ 2 * twists.card *
      (↑(∑ i, Module.finrank (ZMod p) (A ⧸ I i)) : ℝ) < (2 : ℝ) ^ (13 * (↑(m+n) : ℝ) / 32)) :
    let b := n - ((m + n + 31) / 32)
    ∃ f : (i : ι) → (A ⧸ I i)[X],
      (∃ c : (i : ι) → Fin b → (A ⧸ I i), ∀ i, f i = ordinarySpecialization
        (Ideal.Quotient.mk (I i) e) (1 + (X : (A ⧸ I i)[X]) * ofFn (R := A ⧸ I i) b (c i)) m n) ∧
      (∀ i, (f i).Monic ∧ (f i).natDegree =
        (if Ideal.Quotient.mk (I i) e = 0 then n else m + n) ∧ Irreducible (f i)) ∧
      (∀ i (φ : A →+* AlgebraicClosure (ZMod p)) (hφ : RingHom.ker φ = I i) y,
        ((f i).map (pointResidueHom φ hφ)).IsRoot y → y ≠ 0) ∧
      ∀ i j (φ ψ : A →+* AlgebraicClosure (ZMod p))
        (hφ : RingHom.ker φ = I i) (hψ : RingHom.ker ψ = I j), φ ≠ ψ →
        ∀ a b : AlgebraicClosure (ZMod p),
          ((f i).map (pointResidueHom φ hφ)).IsRoot a →
          ((f j).map (pointResidueHom ψ hψ)).IsRoot b →
          b / a ∉ Units.val '' (twists : Set (AlgebraicClosure (ZMod p))ˣ) := by
  classical
  let b := n - ((m + n + 31) / 32)
  let l := n - 1 - b
  let r (i : ι) := Ideal.Quotient.mk (I i) e
  let N (i : ι) := if r i = 0 then n else m + n
  let h (i : ι) := if r i = 0 then 1 else m + 1
  let bottom (i : ι) (j : Fin (h i)) : A ⧸ I i :=
    if r i = 0 then 1 else ((X : (A ⧸ I i)[X]) ^ m + C ((r i) ^ m) : (A ⧸ I i)[X]).coeff j.val
  obtain ⟨_, hb, _, hwin, _⟩ := ordinary_fibre_coefficient_window hm hsize
  change b < n at hb
  change 16 * (l + (m + 1)) ≤ m + n at hwin
  have hpos (i : ι) : 0 < h i := by dsimp only [h]; split <;> omega
  have hunit (i : ι) : bottom i ⟨0, hpos i⟩ ≠ 0 := by
    let _ : (I i).IsMaximal := hI i
    let _ : Field (A ⧸ I i) := Ideal.Quotient.field (I i)
    by_cases he : r i = 0
    · simp [bottom, he]
    · simp only [bottom, ite_eq_right he, coeff_add, coeff_X_pow, ite_eq_right hm.ne,
        zero_add, coeff_C_zero]
      exact pow_ne_zero _ he
  obtain ⟨f, hclass, hnonzero, hsep⟩ := exists_affine_fibres_separating_points p I hI hsu
    (M := m + n) (m := m) N (fun _ => l) h
    (fun i => by dsimp only [N]; split <;> omega)
    (fun i => by dsimp only [N]; split <;> omega) hsize hpos
    (fun i => by dsimp only [h]; split <;> omega)
    (fun _ _ => 0) bottom hunit twists htwist hinv hgrowth
  have hrepr (i : ι) : ∃ c : Fin b → (A ⧸ I i), f i = ordinarySpecialization (r i)
      (1 + (X : (A ⧸ I i)[X]) * ofFn (R := A ⧸ I i) b c) m n := by
    let _ : (I i).IsMaximal := hI i
    let _ : Field (A ⧸ I i) := Ideal.Quotient.field (I i)
    let _ : Module.Finite (ZMod p) (A ⧸ I i) := finite_of_finite_type_of_isJacobsonRing (ZMod p) _
    let _ : Finite (A ⧸ I i) := Module.finite_of_finite (ZMod p)
    let _ : Fintype (A ⧸ I i) := Fintype.ofFinite _
    obtain ⟨hmon, hdeg, hirr, htop, hbot⟩ := hclass i
    by_cases he : r i = 0
    · have hzero : f i ∈ prescribedIrreducibles n (fun _ : Fin l => 0)
          (fun _ : Fin 1 => (1 : A ⧸ I i)) := by
        have hh : h i = 1 := by simp [h, he]
        apply mem_prescribedIrreducibles.mpr
        refine ⟨hmon, by simpa only [N, ite_eq_left he] using hdeg, hirr, ?_, ?_⟩
        · intro j
          simpa only [N, ite_eq_left he] using htop j
        · intro j
          simpa only [bottom, ite_eq_left he] using hbot ⟨j.val, by rw [hh]; exact j.isLt⟩
      simpa only [ordinarySpecialization, ite_eq_left he, OrdinaryPresentation.endpointZeroPolynomial,
        map_zero, sub_zero] using ((mem_endpoint_zero_fibre_class hb (f i)).mp hzero).2
    · have hne : f i ∈ prescribedIrreducibles (m + n) (fun _ : Fin l => 0)
          (fun j : Fin (m+1) => ((X : (A ⧸ I i)[X]) ^ m + C ((r i)^m) : (A ⧸ I i)[X]).coeff j.val) := by
        have hh : h i = m + 1 := by simp [h, he]
        apply mem_prescribedIrreducibles.mpr
        refine ⟨hmon, by simpa only [N, ite_eq_right he] using hdeg, hirr, ?_, ?_⟩
        · intro j
          simpa only [N, ite_eq_right he] using htop j
        · intro j
          simpa only [bottom, ite_eq_right he] using hbot ⟨j.val, by rw [hh]; exact j.isLt⟩
      simpa only [ordinarySpecialization, ite_eq_right he] using
        ((mem_nonzero_fibre_class hb (r i) (f i)).mp hne).2
  choose c hc using hrepr
  exact ⟨f, ⟨c, hc⟩, fun i => ⟨(hclass i).1, (hclass i).2.1, (hclass i).2.2.1⟩, hnonzero, hsep⟩


/-- The ordinary fibre choice with a common tuple of global interpolation
parameters. One interpolation space may be fixed before the exponents or
fibre polynomials are chosen. -/
theorem exists_ordinary_fibres_with_global_parameters
    (p : ℕ) [Fact p.Prime] {A ι : Type*} [CommRing A] [Algebra (ZMod p) A]
    [Algebra.FiniteType (ZMod p) A] [Fintype ι] (I : ι ↪ Ideal A)
    (hI : ∀ i, (I i).IsMaximal) (hsu : ∀ i, ClosedPointHsuEstimate p (I i) (hI i))
    (V : Submodule (ZMod p) A)
    (hV : Function.Bijective (fun v : V => fun i => Ideal.Quotient.mk (I i) ((v : A) ^ p)))
    (e : A) {m n : ℕ} (hm : 0 < m) (hsize : 32 * (m + 1) ≤ m + n)
    (twists : Finset (AlgebraicClosure (ZMod p))ˣ) (htwist : ∀ x ∈ twists, x ^ p ∈ twists)
    (hinv : ∀ x ∈ twists, x⁻¹ ∈ twists)
    (hgrowth : (4 : ℝ) * (↑(m + n) : ℝ) ^ 2 * twists.card *
      (↑(∑ i, Module.finrank (ZMod p) (A ⧸ I i)) : ℝ) <
        (2 : ℝ) ^ (13 * (↑(m + n) : ℝ) / 32)) :
    let b := n - ((m + n + 31) / 32)
    ∃ f : (i : ι) → (A ⧸ I i)[X],
      (∃! θ : Fin b → V, ∀ i, f i = ordinarySpecialization (Ideal.Quotient.mk (I i) e)
        ((ordinaryCorrection p (fun j => (θ j : A))).map (Ideal.Quotient.mk (I i))) m n) ∧
      (∀ i, (f i).Monic ∧ (f i).natDegree =
        (if Ideal.Quotient.mk (I i) e = 0 then n else m + n) ∧ Irreducible (f i)) ∧
      (∀ i (φ : A →+* AlgebraicClosure (ZMod p)) (hφ : RingHom.ker φ = I i) y,
        ((f i).map (pointResidueHom φ hφ)).IsRoot y → y ≠ 0) ∧
      ∀ i j (φ ψ : A →+* AlgebraicClosure (ZMod p))
        (hφ : RingHom.ker φ = I i) (hψ : RingHom.ker ψ = I j), φ ≠ ψ →
        ∀ y z : AlgebraicClosure (ZMod p),
          ((f i).map (pointResidueHom φ hφ)).IsRoot y →
          ((f j).map (pointResidueHom ψ hψ)).IsRoot z →
          z / y ∉ Units.val '' (twists : Set (AlgebraicClosure (ZMod p))ˣ) := by
  let (i : ι) : (I i).IsMaximal := hI i
  let (i : ι) : Field (A ⧸ I i) := Ideal.Quotient.field (I i)
  obtain ⟨f, hc, hvalid, hnz, hratio⟩ :=
    exists_ordinary_fibres_separating_points p I hI hsu e hm hsize twists htwist hinv hgrowth
  exact ⟨f, existsUnique_ordinary_interpolation (fun i => Ideal.Quotient.mk (I i))
    (fun v : V => (v : A)) p hV e m n _ f hc, hvalid, hnz, hratio⟩

end HereditaryAtomicity.PrimeCounterexample
