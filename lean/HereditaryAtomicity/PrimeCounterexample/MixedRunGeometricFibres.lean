import HereditaryAtomicity.PrimeCounterexample.MixedPrimeAlgebra
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricRealization
import HereditaryAtomicity.PrimeCounterexample.MixedMovingProjection
import HereditaryAtomicity.PrimeCounterexample.MixedRunFibres
import HereditaryAtomicity.PrimeCounterexample.OrdinaryLocalDescent

/-! # Arithmetic endpoint and ratio points from the selected geometric model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open MixedOrdinarySuccessor MixedEndpoints OrdinaryPresentation CharTwoCounterexample
open scoped MixedPrimeAlgebra

variable {p s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
    [CharP U p] [Algebra (ZMod p) U] {S : Subring U} {u : Fin s → S}
    {i : ℕ} {Z : State p S i} {B : Prepared Z u}
    {H : MvPolynomial (Fin 4) (ConstantClosure p)} (Y : Selected B H)

local notation "Ω" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω Z.A

/-- Lift each old arithmetic point after extending its constants to the
geometric old stage. Restrict both coordinate-zero points along the actual
embedding of the chosen arithmetic component. -/
theorem Selected.zero_lifts_of_geometric_model
    (step : B.modelData.ArithmeticStep Y.geometricCubic)
    (P : Z.A →+* Ω) (hp : P Z.endpoint = 0) :
    (∃ F : Y.A →+* Ω, F.comp (Subring.inclusion Y.inc) = P ∧ F Y.x = 0) ∧
    (∃ F : Y.A →+* Ω, F.comp (Subring.inclusion Y.inc) = P ∧ F Y.y = 0) := by
  let D := B.modelData
  let c := Y.geometricCubic
  let T := Algebra.adjoin G ({(Y.x : U),(Y.y : U)} : Set U)
  let := IsScalarTower.of_algebraMap_eq
    (R := ZMod p) (S := Ω) (A := U) fun z =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) U)
      ((algebraMap Ω U).comp (algebraMap (ZMod p) Ω))) z
  let := IsScalarTower.of_algebraMap_eq
    (R := ZMod p) (S := Z.A) (A := U) fun z =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) U)
      ((algebraMap Z.A U).comp (algebraMap (ZMod p) Z.A))) z
  let j := MixedCommonImage.oldMap Ω Z.A
  have hj : j.IsIntegral := MixedMovingProjection.oldMap_isIntegral (k := ZMod p) (l := Ω) Z.A
  obtain ⟨Q,hQ⟩ := exists_extend_geometric_point_of_isIntegral j
    (fun _ _ h => Subtype.ext (congrArg (fun a : G => (a : U)) h)) hj P
  obtain ⟨E,hx,hy⟩ := step.realization (Y.x : U) (Y.y : U) Y.split Y.geometric_relation
  have hi : Y.A ≤ T.toSubring := by
    rw [Y.generated, Subring.closure_le]
    rintro v ((hv | ⟨w,rfl⟩) | hv)
    · exact T.algebraMap_mem (j ⟨v,hv⟩)
    · exact T.algebraMap_mem (algebraMap Ω G w.val)
    · exact Algebra.subset_adjoin hv
  let incl := Subring.inclusion hi
  have he (z : Z.A) : incl (Subring.inclusion Y.inc z) = E (algebraMap G _ (j z)) :=
    (E.commutes (j z)).symm
  have hdeg : (D.tail c).natDegree < D.n :=
    MixedIncidence.taggedTail_natDegree_lt D.tag D.slot c B.six (fun j => B.bound j j.property)
  obtain ⟨⟨V,hV,hVX⟩,⟨W,hW,hWY⟩⟩ :=
    exists_zero_point_extensions Q D.e (D.b^D.N) (D.tail c)
      (Nat.zero_lt_of_lt B.weights.m_large) hdeg ((RingHom.congr_fun hQ Z.endpoint).trans hp)
  let restrict (F : D.Next c →+* Ω) := (F.comp E.symm.toRingEquiv.toRingHom).comp incl
  have old (F : D.Next c →+* Ω) (hF : F.comp (algebraMap G _) = Q) :
      (restrict F).comp (Subring.inclusion Y.inc) = P := by
    apply RingHom.ext
    intro z
    change F (E.symm (incl (Subring.inclusion Y.inc z))) = P z
    rw [he, E.symm_apply_apply]
    exact (RingHom.congr_fun hF (j z)).trans (RingHom.congr_fun hQ z)
  refine ⟨⟨restrict V,old V hV,?_⟩,⟨restrict W,old W hW,?_⟩⟩
  · change V (E.symm (incl Y.x)) = 0
    rw [← (Subtype.ext hx : E _ = incl Y.x),E.symm_apply_apply]
    exact hVX
  · change W (E.symm (incl Y.y)) = 0
    rw [← (Subtype.ext hy : E _ = incl Y.y),E.symm_apply_apply]
    exact hWY

variable {ρ : Type*} [Fintype ρ] {a : ρ → S}
  {ha : Algebra.adjoin ℤ (Set.range a) = ⊤}

theorem Run.ordinaryFibres_of_models (V : Run (p := p) (u := u) (a := a) (ha := ha))
    (h : ∀ i, (V.round i).prep.modelData.ArithmeticStep (V.round i).chosen.geometricCubic) :
    V.OrdinaryFibres :=
  ⟨fun i P hp => ((V.round i).chosen.zero_lifts_of_geometric_model (h i) P hp).1,
   fun i P hp => ((V.round i).chosen.zero_lifts_of_geometric_model (h i) P hp).2⟩

end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
