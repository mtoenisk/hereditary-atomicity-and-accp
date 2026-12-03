import HereditaryAtomicity.PrimeCounterexample.OrdinarySmooth

/-! # Ordinary steps on normalized pure inputs

The old endpoint and all old coefficient slots have zero differential.
The single weighted pure-coordinate slot supplies the horizontal direction
of the Jacobian. Its ratio derivative survives on every nonzero-ratio
sheet where the pure coordinate has a simple jet.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation

open Polynomial
open scoped TensorProduct

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

private theorem pure_exists_derivation_of_not_critical [Algebra.FormallySmooth k A]
    {α : A →ₐ[k] AlgebraicClosure k} {e : A} (h : ¬ CriticalAt α e) :
    ∃ d : Derivation k A A, α (d e) ≠ 0 := by
  let := α.toRingHom.toAlgebra
  exact (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) e).mp h

private theorem pure_not_critical_of_derivation (α : A →ₐ[k] AlgebraicClosure k)
    (d : Derivation k A A) {a : A} (hd : α (d a) ≠ 0) : ¬ CriticalAt α a := by
  let := α.toRingHom.toAlgebra
  change algebraMap A (AlgebraicClosure k) (d a) ≠ 0 at hd
  intro hcrit
  let l := d.liftKaehlerDifferential
  have hz := congrArg (fun z => TensorProduct.rid A (AlgebraicClosure k)
    (l.lTensor (AlgebraicClosure k) z)) hcrit
  exact hd (by simpa [Algebra.smul_def, l] using hz)

private theorem pure_point_aeval {S K : Type*} [CommRing S] [Field K] [Algebra A S]
    (φ : S →+* K) (F : A[X]) (t : S) :
    φ (F.aeval t) = (F.map (φ.comp (algebraMap A S))).eval (φ t) := by
  have h := map_aeval_eq_aeval_map (ψ := φ) (φ := φ.comp (algebraMap A S))
    (by ext; simp) F t
  exact h

/-- A point of the two-relation zero locus induces a solution of the
ordinary equations over its residue field. -/
private theorem pure_point_solves {K : Type*} [Field K]
    (φ : MvPolynomial (Fin 2) A →+* K) (e w : A) (F : A[X]) (m n : ℕ)
    (h₀ : φ (relation e w F m n 0) = 0) (h₁ : φ (relation e w F m n 1) = 0) :
    let α := φ.comp (algebraMap A _)
    let x := φ (MvPolynomial.X 0)
    let y := φ (MvPolynomial.X 1)
    x * y = α e ∧ x ^ m + y ^ n + (F.map α).eval y = α w := by
  change φ (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C e) = 0 at h₀
  change φ (MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ n +
    F.aeval (MvPolynomial.X 1) - MvPolynomial.C w) = 0 at h₁
  rw [map_sub, sub_eq_zero, map_mul] at h₀
  rw [map_sub, sub_eq_zero, map_add, map_add, map_pow, map_pow, pure_point_aeval] at h₁
  exact ⟨h₀, h₁⟩


/-- The designated pure-coordinate slot contributes exactly its
horizontal derivative times the specified ratio monomial. -/
theorem horizontalDerivation_pure_slot (d : Derivation k A A) (e w U : A) (G : A[X])
    (m n s : ℕ) (hG : ∀ i, d (G.coeff i)=0) (hw : d w=0) :
    horizontalDerivation d (relation e w (G+C U*X^s) m n 1) =
      MvPolynomial.C (d U) * MvPolynomial.X (1 : Fin 2)^s := by
  have he : relation e w (G+C U*X^s) m n 1 =
      relation e w G m n 1 + MvPolynomial.C U*MvPolynomial.X (1 : Fin 2)^s := by
    simp [relation]
    ring
  rw [he,map_add,horizontalDerivation_relation_one d e w G m n hG hw,zero_add]
  simp [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,mul_comm]

/-- Smoothness of the actual ordinary presentation over the normalized
pure input. Relative critical fibres only need protection over old zeros
and critical points of the weighted pure coordinate. -/
theorem smooth_of_protected_pure_slot [Algebra.Smooth k A] (p : ℕ) [CharP A p]
    (e w U : A) (G₀ : A[X]) (s : ℕ) {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (hmc : (m : k) ≠ 0) (hG : ∀ i, ∃ a : A, G₀.coeff i=a^p)
    (he : ∀ d : Derivation k A A, d e=0) (hw : ∀ d : Derivation k A A, d w=0)
    (hzero : ∀ α : A →ₐ[k] AlgebraicClosure k, α e=0 →
      α w-((G₀+C U*X^s).map α.toRingHom).eval 0≠0 ∧
        (X^n+(G₀+C U*X^s).map α.toRingHom-C (α w)).Separable)
    (hcrit : ∀ α : A →ₐ[k] AlgebraicClosure k, α e≠0 → CriticalAt α U →
      (ratioEliminant (α e) (α w) ((G₀+C U*X^s).map α.toRingHom) m n).Separable) :
    Algebra.Smooth k (Ring e w (G₀+C U*X^s) m n) := by
  let F := G₀+C U*X^s
  let S := MvPolynomial (Fin 2) A
  have : Algebra.Smooth k S :=
    ⟨Algebra.FormallySmooth.comp k A S, Algebra.FinitePresentation.mvPolynomial_of_finitePresentation _⟩
  let f := relation e w F m n 0
  let g := relation e w F m n 1
  have hr : Set.range (relation e w F m n) = {f, g} :=
    Matrix.range_cons_cons_empty _ _ ![]
  change Algebra.Smooth k (S ⧸ Ideal.span (Set.range (relation e w F m n)))
  rw [hr]
  apply smooth_quotient_pair_of_geometric_minors
  intro φ hf hg
  let α := φ.comp (IsScalarTower.toAlgHom k A S)
  let x := φ (MvPolynomial.X 0)
  let y := φ (MvPolynomial.X 1)
  let G := F.map α.toRingHom
  obtain ⟨hxy, hrel⟩ := pure_point_solves φ.toRingHom e w F m n hf hg
  change x * y = α e at hxy
  change x ^ m + y ^ n + G.eval y = α w at hrel
  have hmc' : (m : AlgebraicClosure k) ≠ 0 := by
    simpa using (algebraMap k (AlgebraicClosure k)).injective.ne hmc
  have hvertical (hv : verticalMinor G m n x y ≠ 0) :
      ∃ d d' : Derivation k S S, φ (jacobianMinor f g d d') ≠ 0 := by
    refine ⟨verticalDerivation k 0, verticalDerivation k 1, ?_⟩
    convert hv using 1
    simp only [f, g, jacobianMinor, verticalDerivation_zero_relation_zero k e w F m n,
      verticalDerivation_zero_relation_one k e w F m n, verticalDerivation_one_relation_zero k e w F m n,
      verticalDerivation_one_relation_one k e w F m n, map_add, map_mul, map_pow, map_sub, map_natCast]
    have hder := pure_point_aeval φ.toRingHom F.derivative (MvPolynomial.X 1)
    change φ (F.derivative.aeval (MvPolynomial.X 1)) = (F.derivative.map α.toRingHom).eval y at hder
    rw [hder, ← derivative_map]
    change y * (_ + _) - x * (_ * x ^ (m - 1)) = verticalMinor G m n x y
    rw [verticalMinor, mul_left_comm x, ← pow_succ', Nat.sub_add_cancel hm]
  by_cases hz : α e = 0
  · obtain ⟨hc, hs⟩ := hzero α hz
    exact hvertical (verticalMinor_ne_zero_of_zero (α w) G hm hn hmc' (hxy.trans hz) hrel hc hs)
  by_cases hc : CriticalAt α U
  · exact hvertical (verticalMinor_ne_zero_of_separable _ _ G hm hxy hrel (hcrit α hz hc))
  obtain ⟨d, hd⟩ := pure_exists_derivation_of_not_critical hc
  have hy : y ≠ 0 := fun h => hz (by simpa [h] using hxy.symm)
  refine ⟨verticalDerivation k 0,horizontalDerivation d,?_⟩
  simp only [f,g,jacobianMinor,verticalDerivation_zero_relation_zero k e w F m n,
    horizontalDerivation_relation_zero d e w F m n,he d,map_zero,neg_zero,zero_mul,sub_zero,
    F,horizontalDerivation_pure_slot d e w U G₀ m n s
      (derivation_coeff_eq_zero_of_powers p d G₀ hG) (hw d),map_mul,map_pow]
  exact mul_ne_zero hy (mul_ne_zero hd (pow_ne_zero _ hy))

/-- At every nonzero-ratio sheet above a simple pure jet the ratio
is itself a separating coordinate. The explicit tangent derivation
evaluates there to a nonzero multiple of the old pure derivative. -/
theorem ratio_not_critical_of_pure_slot [Algebra.FormallySmooth k A]
    (p : ℕ) [CharP A p] (e w U : A) (G : A[X]) (m n s : ℕ)
    (hG : ∀ i, ∃ a : A, G.coeff i=a^p)
    (he : ∀ d : Derivation k A A, d e=0) (hw : ∀ d : Derivation k A A, d w=0)
    (β : Ring e w (G+C U*X^s) m n →ₐ[k] AlgebraicClosure k)
    (hy : β (ratio e w (G+C U*X^s) m n) ≠ 0)
    (hU : ¬ CriticalAt (β.comp (IsScalarTower.toAlgHom k A _)) U) :
    ¬ CriticalAt β (ratio e w (G+C U*X^s) m n) := by
  let F := G+C U*X^s
  let S := MvPolynomial (Fin 2) A
  let J := Ideal.span (Set.range (relation e w F m n))
  let φ := β.comp (Ideal.Quotient.mkₐ k J)
  let α := β.comp (IsScalarTower.toAlgHom k A _)
  let y := φ (MvPolynomial.X 1)
  obtain ⟨d,hd⟩ := pure_exists_derivation_of_not_critical hU
  let f := relation e w F m n 0
  let g := relation e w F m n 1
  let h := horizontalDerivation d
  let u : Derivation k S S := verticalDerivation k 0
  let v : Derivation k S S := verticalDerivation k 1
  let t := tangentDerivation f g h u v
  have ht (i : Fin 2) : t (relation e w F m n i)=0 := by
    fin_cases i
    · exact tangentDerivation_f f g h u v
    · exact tangentDerivation_g f g h u v
  obtain ⟨D,hD⟩ := exists_quotient_derivation_of_generators (relation e w F m n) t ht
  have huy : u (MvPolynomial.X 1) = 0 := MvPolynomial.pderiv_X_of_ne (by decide)
  have hvy : v (MvPolynomial.X 1) = 1 := MvPolynomial.pderiv_X_self 1
  apply pure_not_critical_of_derivation β D
  rw [ratio,hD]
  change φ (t (MvPolynomial.X 1)) ≠ 0
  simp only [t,tangentDerivation,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,h,
    horizontalDerivation_X,huy,hvy,mul_zero,mul_one,sub_zero,zero_sub,
    jacobianMinor,show u f=MvPolynomial.X 1 from verticalDerivation_zero_relation_zero k e w F m n,
    show horizontalDerivation d f= -MvPolynomial.C (d e) from horizontalDerivation_relation_zero d e w F m n,
    he d,map_zero,neg_zero,zero_mul,
    show horizontalDerivation d g=MvPolynomial.C (d U)*MvPolynomial.X 1^s from
      horizontalDerivation_pure_slot d e w U G m n s (derivation_coeff_eq_zero_of_powers p d G hG) (hw d),
    map_neg,map_mul,map_pow,neg_ne_zero]
  exact mul_ne_zero hy (mul_ne_zero hd (pow_ne_zero _ hy))

end HereditaryAtomicity.PrimeCounterexample.OrdinaryPresentation
