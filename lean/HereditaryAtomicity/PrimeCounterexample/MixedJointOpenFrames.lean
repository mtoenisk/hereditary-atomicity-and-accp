import HereditaryAtomicity.PrimeCounterexample.MixedComponentFrameCoordinates
import HereditaryAtomicity.PrimeCounterexample.MixedProductDiscriminant
import HereditaryAtomicity.PrimeCounterexample.MixedTaggedBaseRationalPoints

/-! # The joint discriminant open inside the squarefree cubic chart

The geometric product excludes collisions between different arithmetic factors.
Its nonzero derivative resultant implies squarefreeness of each descended
factor over the rational parameter field. Restricting any family of root frames
to this smaller open gives an injection into the arithmetic twist.
-/

namespace HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists

open Polynomial MixedSpecialization MixedProductDiscriminant MixedTaggedBaseRationalPoints
open scoped Polynomial
noncomputable section

variable {F E Ω I J : Type*} [Field F] [Fintype F] [Field E] [Field Ω] [Algebra F Ω] [Algebra E Ω]
  [Fintype I] [Fintype J]

/-- Identify the four indexed coordinates with the cubic parameter tuple. -/
def tupleCubic : (Fin 4 → F) ≃ Parameters F where
  toFun a := (a 0, a 1, a 2, a 3)
  invFun := coordinates
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

variable (O : I → F[X][X]) (H : J → (MvPolynomial (Fin 4) E)[X])

/-- The principal open for a family of geometric factors in four parameters. -/
abbrev jointParameter := parameter (MvPolynomial.X (3 : Fin 4)) H

omit [Fintype F] [Fintype I] in
/-- Every descended specialization dividing the geometric product on the open
is squarefree over the rational field. -/
theorem squarefree_of_jointOpen (hm : ∀ j, (H j).Monic) (a : OpenTuple F Ω (jointParameter H))
    (hd : ∀ i, (((O i).eval (polynomial (tupleCubic a.val))).map (algebraMap F Ω)) ∣
      (∏ j, H j).map (MvPolynomial.aeval (R := E) (fun v => algebraMap F Ω (a.val v))).toRingHom) :
    (tupleCubic a.val).2.2.2 ≠ 0 ∧ ∀ i, ((O i).eval (polynomial (tupleCubic a.val))).Separable := by
  let f := (MvPolynomial.aeval (R := E) (fun v => algebraMap F Ω (a.val v))).toRingHom
  let Q := ∏ j, H j
  have hz : f (MvPolynomial.X (3 : Fin 4)) * f (Q.resultant Q.derivative) ≠ 0 := by
    rw [← map_mul]; exact a.property
  have ha : f (MvPolynomial.X (3 : Fin 4)) = algebraMap F Ω (a.val 3) := MvPolynomial.aeval_X _ _
  refine ⟨fun h => (left_ne_zero_of_mul hz) (ha.trans ((congrArg (algebraMap F Ω) h).trans (map_zero _))), ?_⟩
  intro i
  apply (separable_map (algebraMap F Ω)).mp
  have hQ := MixedOrderedRootAlgebra.separable_map_of_resultant_unit
    (monic_prod_of_monic _ _ (fun j _ => hm j)) f (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hz))
  exact hQ.of_dvd (hd i)

/-- Membership of a squarefree cubic in the geometric joint open. -/
abbrev onJointOpen (c : SquarefreeCubics O) :=
  MvPolynomial.aeval (R := E) (fun v => algebraMap F Ω (coordinates c.val v)) (jointParameter H) ≠ 0

variable (hm : ∀ j, (H j).Monic)
  (hd : ∀ (a : OpenTuple F Ω (jointParameter H)) i,
    (((O i).eval (polynomial (tupleCubic a.val))).map (algebraMap F Ω)) ∣
      (∏ j, H j).map (MvPolynomial.aeval (R := E) (fun v => algebraMap F Ω (a.val v))).toRingHom)

/-- The original tuple on the geometric joint open, with its induced arithmetic
squarefree-cubic structure. -/
def jointOpenCubic (a : OpenTuple F Ω (jointParameter H)) : SquarefreeCubics O :=
  ⟨tupleCubic a.val, squarefree_of_jointOpen O H hm a (hd a)⟩

/-- The smaller geometric open is exactly the subtype of the squarefree chart
where the joint parameter evaluates nonzero. -/
def jointOpenCubicEquiv :
    OpenTuple F Ω (jointParameter H) ≃ {c : SquarefreeCubics O // onJointOpen (Ω := Ω) O H c} where
  toFun a := ⟨jointOpenCubic O H hm hd a, by
    change MvPolynomial.aeval (R := E) (fun v => algebraMap F Ω (tupleCubic.symm (tupleCubic a.val) v))
      (jointParameter H) ≠ 0
    rw [tupleCubic.symm_apply_apply]; exact a.property⟩
  invFun c := ⟨coordinates c.val.val, c.property⟩
  left_inv a := Subtype.ext (tupleCubic.symm_apply_apply a.val)
  right_inv _ := rfl

/-- The full frame family restricted to the geometric open has its base cubic
and every sheet unchanged by the comparison with the arithmetic twist. -/
def jointOpenFramesEquiv (T : SquarefreeCubics O → Type*) :
    ((a : OpenTuple F Ω (jointParameter H)) × T (jointOpenCubic O H hm hd a)) ≃
      {z : (c : SquarefreeCubics O) × T c // onJointOpen (Ω := Ω) O H z.1} :=
  (Equiv.sigmaCongrLeft (β := fun c => T c.val) (jointOpenCubicEquiv O H hm hd)).trans
    (Equiv.subtypeSigmaEquiv T _).symm

/-- In particular, the restriction injects into the total family of arithmetic
frames. This applies directly to the fibres of factorCubicTwist. -/
def jointOpenFramesEmbedding (T : SquarefreeCubics O → Type*) :
    ((a : OpenTuple F Ω (jointParameter H)) × T (jointOpenCubic O H hm hd a)) ↪
      ((c : SquarefreeCubics O) × T c) :=
  (jointOpenFramesEquiv O H hm hd T).toEmbedding.trans (Function.Embedding.subtype _)

variable [Fintype Ω] (L : I → Type*) [∀ i, Field (L i)] [∀ i, Finite (L i)]
  [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)] [∀ i, IsGalois F (L i)]
  [∀ i, Algebra (L i) Ω] [∀ i, IsScalarTower F (L i) Ω]

variable (G : (i : I) → (L i)[X][X]) (d : I → ℕ)
    (hdiv : ∀ (a : OpenTuple F Ω (jointParameter H)) i,
      ((((orbitPolynomial F (G i)).eval (polynomial (tupleCubic a.val)))).map (algebraMap F Ω)) ∣
        (∏ j, H j).map (MvPolynomial.aeval (R := E) (fun v => algebraMap F Ω (a.val v))).toRingHom)
    (hΩ : ∀ (c : SquarefreeCubics (fun i => orbitPolynomial F (G i))) (i : I),
      (((orbitPolynomial F (G i)).eval (polynomial c.val)).map (algebraMap F Ω)).Splits)

/-- The geometric frame points on the joint open are exactly the corresponding
open subset of the original arithmetic twist. -/
def jointOpenOrbitEquiv :
    ((a : OpenTuple F Ω (jointParameter H)) ×
      factorCubicFibre L Ω G d (jointOpenCubic _ H hm hdiv a)) ≃
      {z : orbitCubicTwist (K := F) L G d // onJointOpen (Ω := Ω) _ H z.1} :=
  (jointOpenFramesEquiv _ H hm hdiv (factorCubicFibre L Ω G d)).trans
    ((orbitCubicTwistEquivFactorRoots L Ω G d hΩ).symm.subtypeEquiv (fun _ => Iff.rfl))

/-- The independent geometric factor frames over the joint open embed in the
actual arithmetic orbit twist over all squarefree cubics. -/
def jointOpenOrbitEmbedding :
    ((a : OpenTuple F Ω (jointParameter H)) ×
      factorCubicFibre L Ω G d (jointOpenCubic _ H hm hdiv a)) ↪ orbitCubicTwist (K := F) L G d :=
  (jointOpenFramesEmbedding _ H hm hdiv (factorCubicFibre L Ω G d)).trans
    (orbitCubicTwistEquivFactorRoots L Ω G d hΩ).symm.toEmbedding

end
end HereditaryAtomicity.PrimeCounterexample.MixedChebotarevTwists
