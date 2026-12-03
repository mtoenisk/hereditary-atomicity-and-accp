import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeConstruction
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointRunReservation
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointModelEquation
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointNativeLength

/-! # The protected sheet over the actual final-constant coordinate ring -/

noncomputable section
set_option maxHeartbeats 1000000
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open MixedAdaptiveTower MixedPoints MixedCommonImage MixedGeometricSeed
  MixedDivisorDegree IdealEndpointGap IdealEndpointGluing IdealEndpointFibreDegrees
  MixedSpecialization MixedOrdinary
open scoped MixedPrimeAlgebra TensorProduct Polynomial
attribute [local instance] FractionRing.liftAlgebra

variable {p d ℓ b : ℕ} [Fact p.Prime] {hl : 0<ℓ} {hb : 1<b} {hℓb : ℓ≤b}
local notation "ι₀" => Option (Fin d)
local notation "Ω₀" => ConstantClosure p
local notation "U₀" => U p d
local instance nativeSheetsInstance1 : Algebra Ω₀ U₀ := (ambientConstants ι₀ Ω₀).toAlgebra
variable {ρ : Type} [Fintype ρ] {a : ρ → ring p d ℓ b hl}
    {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}
    (W : FairRun hl hb hℓb a ha (onlineRequests p d hl hb))
local notation "V" => W.run
local notation "K∞" => FinalConstants p W.run.C
local instance nativeSheetsInstance2 : Algebra K∞ U₀ := ((V).unionRing.subtype.comp (V).scalar).toAlgebra
local instance nativeSheetsInstance3 (i : ℕ) : Algebra ((V).state i).base.k ((V).ring i) := ((V).state i).base.coefficientAlgebra

local instance nativeSheetsStateAlgebra (i : ℕ) : Algebra ((V).state i).base.k ((V).state i).base.A :=
  ((V).state i).base.coefficientAlgebra

private theorem tensor_model_of_equal_ranges
    {k T L J U : Type*} [Field k] [Field T] [Field L] [Field J] [Field U]
    [Algebra k T] [Algebra T U] [Algebra k U] [Algebra L U] [IsScalarTower k T U]
    [Algebra.IsIntegral k T] (A : Subring U) [Algebra k A] [IsScalarTower k A U]
    [IsDomain (T ⊗[k] A)] (a : J →+* T) (b : J →+* L)
    (coincide : ∀ t, algebraMap T U (a t) = algebraMap L U (b t))
    (ranges : Set.range (algebraMap T U) = Set.range (algebraMap L U)) :
    ∃ e : (T ⊗[k] A) ≃+* MixedCommonImage.Stage L A,
      (∀ z : A, e (1 ⊗ₜ[k] z) = oldMap L A z) ∧
      ∀ t : J, e (a t ⊗ₜ[k] (1 : A)) = algebraMap L (MixedCommonImage.Stage L A) (b t) := by
  let C := MixedCommonImage.Stage T A
  let D := MixedCommonImage.Stage L A
  have same : C.toSubring = D.toSubring := by
    rw [stage_toSubring_eq_coefficientRing, stage_toSubring_eq_coefficientRing]
    simp only [coefficientRing, ranges]
  let j := stageEquiv T k A
  let e := j.toRingEquiv.trans (RingEquiv.subringCongr same)
  refine ⟨e, fun z => Subtype.ext (stageEquiv_one_tmul T k A z), fun t => Subtype.ext ?_⟩
  change MixedGeometricImage.geometricMap (l := T) (IsScalarTower.toAlgHom k A U)
    (a t ⊗ₜ[k] (1 : A)) = algebraMap L U (b t)
  simpa only [MixedGeometricImage.geometricMap, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    map_one, mul_one] using coincide t

theorem FairRun.tail_equiv (i : ℕ) :
    let K := ((V).state i).base.k
    let T := (V).tailConstants i
    let A := (V).ring i
    let D := MixedCommonImage.Stage K∞ A
    ∃ e : (T ⊗[K] A) ≃+* D,
      (∀ z : A, e (1 ⊗ₜ[K] z)=oldMap K∞ A z) ∧
        ∀ t : ((V).round i).selected.K, e ((algebraMap ((V).round i).selected.K T t) ⊗ₜ[K] (1 : A)) =
          algebraMap K∞ D (toFinal p (V).C i t) := by
  let Z := (V).state i
  let K := Z.base.k
  let T := (V).tailConstants i
  let A := (V).ring i
  let alKU : Algebra K U₀ := Z.base.ambientAlgebra
  let := Z.base.ambientTower
  let := Z.base.coefficientTower
  let alTU : Algebra T U₀ := ((algebraMap Ω₀ U₀).comp T.val.toRingHom).toAlgebra
  let alKT : Algebra K T := inferInstance
  let : SMul K T := alKT.toSMul
  let : SMul T U₀ := alTU.toSMul
  let : SMul K U₀ := alKU.toSMul
  let alKA : Algebra K A := Z.base.coefficientAlgebra
  let : SMul K A := alKA.toSMul
  have : IsScalarTower K A U₀ := IsScalarTower.of_algebraMap_eq (R := K) (S := A) (A := U₀) fun _ => rfl
  have : IsScalarTower K T Ω₀ := IsScalarTower.of_algebraMap_eq (R := K) (S := T) (A := Ω₀) fun _ => rfl
  have : IsScalarTower K T U₀ := IsScalarTower.of_algebraMap_eq (R := K) (S := T) (A := U₀) fun _ => rfl
  have : Algebra.IsIntegral K Ω₀ := Algebra.IsIntegral.tower_top (ZMod p)
  have : Algebra.IsIntegral K T := Algebra.IsIntegral.of_injective (IsScalarTower.toAlgHom K T Ω₀)
    (IsScalarTower.toAlgHom K T Ω₀).injective
  let := absoluteAlgebra hl ((V).state i)
  let := absoluteFaithful hl ((V).state i)
  have : IsDomain (Ω₀ ⊗[K] A) := (W.geometric i).integral
  have : IsDomain (T ⊗[K] A) := intermediate_domain K T Ω₀ A
  have hr : Set.range (algebraMap T U₀) = Set.range (algebraMap K∞ U₀) := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨⟨t.val,?_⟩,rfl⟩
      rw [←(V).tailConstants_final i]
      exact t.property
    · rintro ⟨t,rfl⟩
      refine ⟨⟨t.val,?_⟩,rfl⟩
      exact (show t.val ∈ (T.restrictScalars (ZMod p)) by rw [(V).tailConstants_final i]; exact t.property)
  exact tensor_model_of_equal_ranges A (algebraMap ((V).round i).selected.K T)
    (toFinal p (V).C i) (fun _ => rfl) hr

private theorem transport_tagged_tail {k l A D ι : Type*} [Field k] [Field l] [CommRing A] [CommRing D]
    [Algebra k A] [Algebra l D] [Fintype ι] (h : A →+* D) (c : k →+* l)
    (hc : ∀ x, h (algebraMap k A x) = algebraMap l D (c x))
    (tags : ι → A) (values : ι → D) (ht : ∀ j, h (tags j) = values j) (slot : ι → ℕ)
    (x y z w : k) :
    (taggedTail tags slot x y z w).map h = taggedTail values slot (c x) (c y) (c z) (c w) := by
  simp only [taggedTail,cubic,Polynomial.map_add,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,hc,ht]

private theorem transport_residue_tests {A L : Type*} [CommRing A] [Field L]
    (π : A →+* L) {h h' w w' : A} {F F' : A[X]} {m n q : ℕ}
    (hh : h = h') (hw : w = w') (hF : F = F') :
    ResidueTests π h w F m n q → ResidueTests π h' w' F' m n q := by
  subst h' w' F'
  exact id

theorem FairRun.registered_sheets (i : ℕ) (P : Ideal (MixedCommonImage.Stage K∞ ((V).ring i)))
    [P.IsPrime] (height : P.height ≤ 1)
    (hit : ∃ f ∈ registeredEquations hl hb ((V).state i), f≠0 ∧ oldMap K∞ ((V).ring i) f ∈ P) :
    let Y := ((V).round i).selected
    let B := ((V).round i).B
    let t := oldMap K∞ ((V).ring i)
    ResidueTests (algebraMap _ P.ResidueField) (t ((V).state i).base.endpoint) (t B.P.w)
      (Y.modelTail K∞ (toFinal p (V).C i)) B.weights.m B.weights.n ((V).round i).q := by
  let := finite_type p d ℓ b hl hb
  obtain ⟨e,raw,constants⟩ := W.tail_equiv i
  obtain ⟨f,hf,hn,contains⟩ := hit
  have tests := (V).finalResidueTests_on_model i (registeredEquations hl hb ((V).state i))
    (W.selection i).1 e P height ⟨f,hf,hn,(raw f).symm ▸ contains⟩
  let Y := ((V).round i).selected
  let B := ((V).round i).B
  let A := (V).tailConstants i ⊗[((V).state i).base.k] ((V).state i).base.A
  let D := MixedCommonImage.Stage K∞ ((V).ring i)
  let t := (Algebra.TensorProduct.includeRight : ((V).state i).base.A →ₐ[((V).state i).base.k] A).toRingHom
  let m := oldMap K∞ ((V).ring i)
  let c := toFinal p (V).C i
  have ht (x : ((V).state i).base.A) : e (t x) = m x := raw x
  let : CommRing A := Algebra.TensorProduct.instCommRing
  let : NonAssocSemiring A := inferInstance
  let φ : A →+* D := RingEquiv.toRingHom (R := A) (S := D) e
  let : Algebra Y.K A := Algebra.TensorProduct.leftAlgebra (R := ((V).state i).base.k)
    (S := Y.K) (A := (V).tailConstants i) (B := ((V).state i).base.A)
  let F := taggedTail (fun j : B.T.slots => t (B.T.a j)) Subtype.val
    Y.coeff.1 Y.coeff.2.1 Y.coeff.2.2.1 Y.coeff.2.2.2
  have eqF : F.map φ = Y.modelTail K∞ c :=
    transport_tagged_tail (k := Y.K) (l := K∞) (A := A) (D := D) (ι := B.T.slots)
      φ c constants (fun j : B.T.slots => t (B.T.a j))
      (fun j : B.T.slots => m (B.T.a j)) (fun j => ht (B.T.a j)) Subtype.val
      Y.coeff.1 Y.coeff.2.1 Y.coeff.2.2.1 Y.coeff.2.2.2
  exact transport_residue_tests (algebraMap D P.ResidueField)
    (m := B.weights.m) (n := B.weights.n) (q := ((V).round i).q)
    (ht ((V).state i).base.endpoint) (ht B.P.w) eqF tests

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
