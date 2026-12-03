import HereditaryAtomicity.PrimeCounterexample.NonnormalPhysicalModel
import HereditaryAtomicity.CharTwoCounterexample.StageUnion

/-! # Selecting the old affine order of a finite tuple -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IsDedekindDomain CharTwoCounterexample StageUnion
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (ZMod p)[X] Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc C) Ω]
    [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) Ω]

/-- A single numbered old raw order contains every entry of the tuple.
The representatives carry their original ambient values. -/
theorem exists_tuple_stage (stage : ℕ → PhysicalStage p C Ω) (A : ℕ →o Subalgebra (ZMod p)[X] Ω)
    (values : ∀ i,A i=(stage i).order) (S : Subring Ω) (inside : S≤(ring A).toSubring) (F : Finset S) :
    ∃ n,∃ entry : S → (stage n).raw, ∀ f∈F,((entry f:(stage n).fields.arithmetic):Ω)=(f:Ω) := by
  classical
  let inc := Subring.inclusion inside
  obtain ⟨n,all⟩ := exists_stage A (F.image inc)
  have pre (f : S) (hf : f∈F) : ∃ a : (stage n).raw, ((a:(stage n).fields.arithmetic):Ω)=(f:Ω) := by
    have h := all (inc f) (Finset.mem_image_of_mem inc hf)
    rw [values n] at h
    obtain ⟨a,ha,eq⟩ := h
    exact ⟨⟨a,ha⟩,eq⟩
  refine ⟨n,fun f => if hf : f∈F then (pre f hf).choose else 0,?_⟩
  intro f hf
  simpa only [dite_eq_left hf] using (pre f hf).choose_spec

/-- The original raw stalk contains the normalization at every zero
of any old endpoint dividing the designated seed. -/
theorem PhysicalStage.old_tuple_stalk (S : PhysicalStage p C Ω) (e : S.raw)
    (divides : e ∣ algebraMap (ZMod p)[X] S.raw X) (M : MaximalSpectrum S.raw) (he : e∈M.asIdeal) :
    (integralClosure (ZMod p)[X] S.fields.arithmetic).toSubring ≤
      (LocalSubring.ofPrime S.raw.toSubring M.asIdeal).toSubring := by
  let A := S.raw
  let K := S.fields.arithmetic
  let V : Subring K := (LocalSubring.ofPrime A.toSubring M.asIdeal).toSubring
  let : IsFractionRing A.toSubring K := S.fractionRaw
  let : Algebra V K := V.subtype.toAlgebra
  let : IsFractionRing V K := isFractionRing_of_subring_le A.toSubring V (LocalSubring.le_ofPrime ..)
  let : Algebra (ZMod p)[X] V := ((algebraMap A.toSubring V).comp (algebraMap (ZMod p)[X] A)).toAlgebra
  let : IsScalarTower (ZMod p)[X] V K := .of_algebraMap_eq fun _ => rfl
  let : IsIntegrallyClosed V := S.markedNormal M (M.asIdeal.mem_of_dvd divides he)
  intro a ha
  obtain ⟨x,hx⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed V)
    ((show IsIntegral (ZMod p)[X] a from ha).tower_top (A := V))
  exact hx ▸ x.property

/-- A positive nonunit endpoint supplies an actual nonempty height-one
zero locus of its original arithmetic normalization. -/
theorem normalizedEndpointZeros_nonempty {B : Type*} [CommRing B] [IsDedekindDomain B]
    (e : B) (he : e≠0) (hu : ¬IsUnit e) : (normalizedEndpointZeros e).Nonempty := by
  obtain ⟨M,hm,hem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hu)
  have hM : M≠⊥ := fun h => he (Ideal.mem_bot.mp (h ▸ hem))
  exact ⟨⟨M,hm.isPrime,hM⟩,hem⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
