import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierPointMap
import HereditaryAtomicity.PrimeCounterexample.HayesAffinePoints

/-! # Naturality and the universal point of the affine Hayes coordinate ring -/

namespace HereditaryAtomicity.PrimeCounterexample

universe u v w

namespace ArtinSchreierStage

variable {A : Type u} [CommRing A]

/-- The restriction to the initial ring and the ordered list of coordinate elements inside
the terminal ring of a chain. These are defined independently of any target algebra. -/
noncomputable def chainGenerators (s : ArtinSchreierStage A) (q : ℕ) (c : A) (n : ℕ) :
    (s.ring →+* (s.chain q c n).ring) × (Fin n → (s.chain q c n).ring) := by
  induction n generalizing s with
  | zero => exact (RingHom.id _, Fin.elim0)
  | succ n ih =>
    let t := s.next q c
    let p := ih t
    exact (p.1.comp (AdjoinRoot.of (artinSchreierPolynomial q (algebraMap A s.ring c * s.last))),
      Fin.cons (α := fun _ => (t.chain q c n).ring) (p.1 t.last) p.2)

/-- The forward point equivalence restricts the homomorphism and evaluates it on every
actual root in the tower. -/
theorem chainHomEquiv_values {S : Type v} [CommRing S] [Algebra A S]
    (s : ArtinSchreierStage A) (q : ℕ) (c : A) (n : ℕ) (f : (s.chain q c n).ring →ₐ[A] S) :
    (((s.chainHomEquiv q c n) f).1.toRingHom, ((s.chainHomEquiv q c n) f).2.val) =
      (f.toRingHom.comp (s.chainGenerators q c n).1, f ∘ (s.chainGenerators q c n).2) := by
  induction n generalizing s with
  | zero => exact Prod.ext rfl (_root_.funext fun i => Fin.elim0 i)
  | succ n ih =>
    let t := s.next q c
    let j := AdjoinRoot.of (artinSchreierPolynomial q (algebraMap A s.ring c * s.last))
    let prepend (p : (t.ring →+* S) × (Fin n → S)) :=
      (p.1.comp j, Fin.cons (α := fun _ => S) (p.1 t.last) p.2)
    have h := congrArg prepend (ih t f)
    refine h.trans (Prod.ext rfl ?_)
    exact (Fin.comp_cons (f : _ → S) ((t.chainGenerators q c n).1 t.last)
      (t.chainGenerators q c n).2).symm

end ArtinSchreierStage

/-- The Laurent parameter, the top roots after inclusion in the full tower, and the
bottom roots in the full affine coordinate ring. -/
noncomputable def hayesAffineGenerators (k : Type u) [Field k] (q l r : ℕ) :
    let R := HayesAffineCoordinateRing k q l r
    Rˣ × (Fin l → R) × (Fin r → R) := by
  let A := LaurentPolynomial k
  let R := HayesAffineCoordinateRing k q l r
  let c : A := LaurentPolynomial.T (q-1 : ℕ)
  let d : A := LaurentPolynomial.T (-((q-1 : ℕ) : ℤ))
  let base := ArtinSchreierStage.initial A
  let top := base.chain q c l
  let lower := top.restart.chainGenerators q d r
  exact (Units.map (algebraMap A R).toMonoidHom ((LaurentPolynomial.isUnit_T (R := k) 1).unit),
    lower.1 ∘ (base.chainGenerators q c l).2, lower.2)

theorem hayesAffineFixedBaseHomEquiv_values (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra (LaurentPolynomial k) S] (q l r : ℕ)
    (f : HayesAffineCoordinateRing k q l r →ₐ[LaurentPolynomial k] S) :
    let p := hayesAffineFixedBaseHomEquiv k S q l r f
    (p.1.val, p.2.val) =
      (f ∘ (hayesAffineGenerators k q l r).2.1, f ∘ (hayesAffineGenerators k q l r).2.2) := by
  let A := LaurentPolynomial k
  let c : A := LaurentPolynomial.T (q-1 : ℕ)
  let d : A := LaurentPolynomial.T (-((q-1 : ℕ) : ℤ))
  let base := ArtinSchreierStage.initial A
  let top := base.chain q c l
  let g := ((top.restart.chainHomEquiv q d r) f).1
  have hb := top.restart.chainHomEquiv_values q d r f
  have ht := base.chainHomEquiv_values q c l g
  apply Prod.ext
  · funext i
    exact (congrFun (congrArg Prod.snd ht) i).trans
      (DFunLike.congr_fun (congrArg Prod.fst hb) ((base.chainGenerators q c l).2 i))
  · have hbot := congrArg Prod.snd hb
    exact hbot

/-- The whole forward equivalence evaluates the displayed generators. In particular,
the Laurent coordinate and the root coordinates are functorial without any choice of roots. -/
theorem hayesAffineHomEquivOfTower_values (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra k S] (q l r : ℕ) [Algebra k (HayesAffineCoordinateRing k q l r)]
    [IsScalarTower k (LaurentPolynomial k) (HayesAffineCoordinateRing k q l r)]
    (f : HayesAffineCoordinateRing k q l r →ₐ[k] S) :
    (hayesAffineHomEquivOfTower k S q l r f).val =
      (Units.map f.toRingHom.toMonoidHom (hayesAffineGenerators k q l r).1,
       f ∘ (hayesAffineGenerators k q l r).2.1, f ∘ (hayesAffineGenerators k q l r).2.2) := by
  let A := LaurentPolynomial k
  let R := HayesAffineCoordinateRing k q l r
  let g := f.comp (IsScalarTower.toAlgHom k A R)
  let e := laurentAlgHomUnitEquiv k S
  let x := e g
  have hg : g = laurentPointAlgHom k S x := (e.symm_apply_apply g).symm
  let _ : Algebra A S := (laurentPointAlgHom k S x).toRingHom.toAlgebra
  let fA : R →ₐ[A] S := { __ := f.toRingHom, commutes' := fun a => DFunLike.congr_fun hg a }
  apply Prod.ext
  · exact Units.ext rfl
  · exact hayesAffineFixedBaseHomEquiv_values k S q l r fA

/-- The universal property commutes with every target algebra homomorphism. -/
theorem hayesAffineHomEquiv_natural (k : Type u) [Field k]
    {S : Type v} [CommRing S] [Algebra k S] {T : Type w} [CommRing T] [Algebra k T]
    (ψ : S →ₐ[k] T) (q l r : ℕ) :
    let _ := hayesAffineBaseAlgebra k q l r
    ∀ f : HayesAffineCoordinateRing k q l r →ₐ[k] S,
      hayesAffineHomEquiv k T q l r (ψ.comp f) =
        hayesArtinSchreierPointsMap ψ.toRingHom (hayesAffineHomEquiv k S q l r f) := by
  let _ := hayesAffineBaseAlgebra k q l r
  let _ : IsScalarTower k (LaurentPolynomial k) (HayesAffineCoordinateRing k q l r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  intro _ f
  apply Subtype.ext
  let p := hayesAffineHomEquivOfTower k S q l r f
  change (hayesAffineHomEquivOfTower k T q l r (ψ.comp f)).val =
    (Units.map ψ.toRingHom.toMonoidHom p.val.1, ψ ∘ p.val.2.1, ψ ∘ p.val.2.2)
  dsimp only [p]
  rw [hayesAffineHomEquivOfTower_values, hayesAffineHomEquivOfTower_values]
  exact Prod.ext (Units.ext rfl) (Prod.ext rfl rfl)

/-- The universal point is the tuple corresponding to the identity endomorphism. -/
noncomputable def hayesUniversalArtinSchreierPoint (k : Type u) [Field k] (q l r : ℕ) :
    HayesArtinSchreierPoints (HayesAffineCoordinateRing k q l r) q l r := by
  let _ := hayesAffineBaseAlgebra k q l r
  exact hayesAffineHomEquiv k _ q l r (AlgHom.id k _)

theorem hayesUniversalArtinSchreierPoint_val (k : Type u) [Field k] (q l r : ℕ) :
    (hayesUniversalArtinSchreierPoint k q l r).val = hayesAffineGenerators k q l r := by
  let _ := hayesAffineBaseAlgebra k q l r
  let _ : IsScalarTower k (LaurentPolynomial k) (HayesAffineCoordinateRing k q l r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact hayesAffineHomEquivOfTower_values k _ q l r (AlgHom.id k _)

/-- Evaluation of the universal point recovers the point of any algebra map. -/
theorem hayesAffineHomEquiv_eq_map_universal (k : Type u) [Field k]
    {S : Type v} [CommRing S] [Algebra k S] (q l r : ℕ) :
    let _ := hayesAffineBaseAlgebra k q l r
    ∀ f : HayesAffineCoordinateRing k q l r →ₐ[k] S,
      hayesAffineHomEquiv k S q l r f =
        hayesArtinSchreierPointsMap f.toRingHom (hayesUniversalArtinSchreierPoint k q l r) := by
  let _ := hayesAffineBaseAlgebra k q l r
  intro _ f
  simpa only [AlgHom.comp_id, hayesUniversalArtinSchreierPoint] using hayesAffineHomEquiv_natural k f q l r (AlgHom.id k _)

end HereditaryAtomicity.PrimeCounterexample
