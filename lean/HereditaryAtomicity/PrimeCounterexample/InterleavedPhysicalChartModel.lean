import HereditaryAtomicity.PrimeCounterexample.InterleavedNormalizedChartModel
import HereditaryAtomicity.PrimeCounterexample.InterleavedPhysicalRegistration
import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalRound

/-! # The actual chronological signed pair as a normalized ordinary field model -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField OrdinaryPresentation
open scoped Polynomial IntermediateField

private theorem rawImage_of_signedFieldModel {A B E Ω : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Field E] [Algebra A E] [Algebra B E] [Field Ω] [Algebra A Ω] {e w : A} {F : A[X]} {m n : ℕ}
    {x y : E} (M : SignedFieldModel (B := B) e w F m n x y) (j : E →ₐ[A] Ω) (O : Set Ω)
    (chart : ∃ f : Ring e w F m n →ₐ[A] Ω, Function.Injective f ∧
      f (endpoint e w F m n)=j x ∧ f (ratio e w F m n)=j y ∧ ∀ t : Ω, t∈O ↔ t∈f.range) :
    Function.Injective M.raw ∧ ∀ t : Ω, t∈O ↔ ∃ g, j (M.raw g)=t := by
  obtain ⟨f,inj,hx,hy,image⟩ := chart
  have eq : j.comp M.raw=f := by
    apply OrdinaryPresentation.hom_ext
    · exact (congrArg j M.rawX).trans hx.symm
    · exact (congrArg j M.rawY).trans hy.symm
  refine ⟨fun a b h => inj ((DFunLike.congr_fun eq a).symm.trans ((congrArg j h).trans (DFunLike.congr_fun eq b))),?_⟩
  intro a
  rw [image]
  exact ⟨fun ⟨g,hg⟩ => ⟨g,(DFunLike.congr_fun eq g).trans hg⟩,
    fun ⟨g,hg⟩ => ⟨g,(DFunLike.congr_fun eq g).symm.trans hg⟩⟩

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω] [CharP Ω p]
    [Algebra (ZMod p)[X] Ω] [Algebra C[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω] [IsScalarTower C[X] (RatFunc C) Ω]

variable {i : ℕ} {S T : PhysicalStage p C Ω} {old : PhysicalHistory S i} {next : PhysicalHistory T (i+1)}
    (Q : ChronologicalRound i S T old next)
private local instance : Fintype Q.constants := Q.finite

local notation "A" => Q.before.raw
local notation "K" => Q.before.fields.arithmetic
local notation "B" => integralClosure (ZMod p)[X] K
local notation "yΩ" => ((Q.y:Q.ordinary.fields.arithmetic):Ω)
local notation "xΩ" => ((Q.x:Q.ordinary.fields.arithmetic):Ω)
local notation "E" => K⟮yΩ⟯
local notation "F₀" => Q.protectedChoice.lower
local notation "m₀" => Q.protectedChoice.choice.m
local notation "n₀" => Q.protectedChoice.choice.n

def ChronologicalRound.chartX : E :=
  ⟨xΩ,Q.arithmetic_field.le (Q.x:Q.ordinary.fields.arithmetic).property⟩

def ChronologicalRound.chartY : E := ⟨yΩ,mem_adjoin_simple_self K yΩ⟩

set_option maxHeartbeats 900000 in
/-- The two concrete ordinary presentations on this round share their
upper field, both coordinates and the designated arithmetic normalization. -/
def ChronologicalRound.registeredChartModel :
    letI := Q.before.rawToNormalization.toRingHom.toAlgebra
    letI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    SignedFieldModel («B» := B) ((old.map Q.pure.inclusion).e (Fin.last i)) 0 F₀ m₀ n₀ Q.chartX Q.chartY := by
  letI := Q.before.rawToNormalization.toRingHom.toAlgebra
  letI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ := Q.chart
  letI : FiniteDimensional (RatFunc (ZMod p)) K := Q.before.finiteArithmetic
  letI : FiniteDimensional K E := Module.finite_of_finrank_pos (Q.arithmetic_degree ▸ Q.protectedChoice.choice.prime.pos)
  letI : FiniteDimensional (RatFunc (ZMod p)) E := Module.Finite.trans K E
  letI : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) E :=
    IsScalarTower.of_algebraMap_eq fun f =>
      congrArg (algebraMap K E) (IsScalarTower.algebraMap_apply (ZMod p)[X] (RatFunc (ZMod p)) K f)
  obtain ⟨ded,frac⟩ := finiteSeedNormalization p E
  letI : IsDedekindDomain (integralClosure (ZMod p)[X] E) := ded
  letI : IsFractionRing (integralClosure (ZMod p)[X] E) E := frac
  have he : φ.old=algebraMap A B ((old.map Q.pure.inclusion).e (Fin.last i)) := Subtype.ext (Subtype.ext φ.old_value)
  have hf : φ.polynomial=(F₀).map (algebraMap A B) := by
    apply Polynomial.map_injective (algebraMap B Ω) (fun a b h => Subtype.ext (Subtype.ext h))
    rw [φ.polynomial_value,Polynomial.map_map]
    rfl
  let M := signedFieldModelOfNormalization φ.ring φ.normalized ((old.map Q.pure.inclusion).e (Fin.last i)) 0 F₀ m₀ n₀ φ.old 0 φ.polynomial
    he (map_zero (algebraMap A B)).symm hf φ.signed
  have ex : (φ.signed (endpoint φ.old 0 φ.polynomial m₀ n₀):E)=Q.chartX := Subtype.ext φ.endpoint
  have ey : (φ.signed (ratio φ.old 0 φ.polynomial m₀ n₀):E)=Q.chartY := Subtype.ext φ.ratio
  exact ex ▸ ey ▸ M

set_option maxHeartbeats 700000 in
/-- This is the raw chart whose image was retained by the chronological
move. Thus the field-model map is injective and its image in the common
ambient field is precisely the physical ordinary affine order. -/
theorem ChronologicalRound.registeredRawImage :
    letI := Q.before.rawToNormalization.toRingHom.toAlgebra
    letI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    Function.Injective Q.registeredChartModel.raw ∧ ∀ a : Ω, a ∈ Q.ordinary.order ↔
      ∃ g, ((Q.registeredChartModel.raw g:E):Ω)=a := by
  let := Q.before.rawToNormalization.toRingHom.toAlgebra
  let : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact rawImage_of_signedFieldModel Q.registeredChartModel ((E).val.restrictScalars A)
    (Q.ordinary.order : Set Ω) Q.raw_chart

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
