import HereditaryAtomicity.PrimeCounterexample.NonnormalPureLocal
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorPartialNormalization

/-! # Marked local normality of the actual weighted pure order -/

namespace HereditaryAtomicity.PrimeCounterexample

open CommonDivisorCover
open scoped IntermediateField

/-- A simultaneous simple jet on the raw old DVR and an invertible
weight give full local normality in the chosen pure successor. All old
denominators remain regular at a specified prime lying over their
marked point. -/
theorem normalized_elements_in_weighted_pure_stalk {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) (A : Subring K) [IsFractionRing A K]
    (w b : A) (u : Ω) (hu : u^(p^d)=algebraMap K Ω (w:K))
    (D : Subring K⟮u⟯) (i : A →+* D) (hi : ∀ a : A,(i a:K⟮u⟯)=algebraMap K K⟮u⟯ (a:K))
    (P : Ideal A) [P.IsPrime] (Q : Ideal D) [Q.IsPrime] (hover : P=Q.comap i)
    [IsDiscreteValuationRing (LocalSubring.ofPrime A P).toSubring]
    (hw : Prime (algebraMap A (LocalSubring.ofPrime A P).toSubring w))
    (hb : IsUnit (algebraMap A (LocalSubring.ofPrime A P).toSubring b))
    (hraw : algebraMap K K⟮u⟯ (b:K)*IntermediateField.AdjoinSimple.gen K u ∈ D)
    (a : K⟮u⟯) (ha : IsIntegral A a) : a ∈ (LocalSubring.ofPrime D Q).toSubring := by
  let E := K⟮u⟯
  let V := (LocalSubring.ofPrime A P).toSubring
  let U := (LocalSubring.ofPrime D Q).toSubring
  let : IsFractionRing V K := isFractionRing_of_subring_le A V (LocalSubring.le_ofPrime A P)
  let : Algebra V E := ((algebraMap K E).comp (algebraMap V K)).toAlgebra
  let : IsScalarTower A V E := .of_algebraMap_eq fun _ => rfl
  have hVU (t : V) : algebraMap V E t ∈ U := by
    obtain ⟨s,hs,hst⟩ := (mem_stalk_iff A P).mp t.property
    apply (mem_stalk_iff D Q).mpr
    refine ⟨i s,fun h => hs (show s ∈ P by rw [hover]; exact h),?_⟩
    change (i s:E)*algebraMap K E (t:K) ∈ D
    rw [hi,← map_mul,← hi (⟨_,hst⟩ : A)]
    exact (i ⟨_,hst⟩).property
  let U' : Subalgebra V E := { U with algebraMap_mem' := hVU }
  have hn := weighted_pure_simple_zero_order (E := Ω) p d (algebraMap A V w) hw hb.unit u hu
  have hgen : Algebra.adjoin V {algebraMap V E (hb.unit:V)*IntermediateField.AdjoinSimple.gen K u} ≤ U' := by
    apply Algebra.adjoin_le
    rintro _ ⟨rfl⟩
    apply LocalSubring.le_ofPrime D Q
    rw [hb.unit_spec]
    change algebraMap K E (b:K)*IntermediateField.AdjoinSimple.gen K u ∈ D
    exact hraw
  rw [hn] at hgen
  exact hgen ha.tower_top

end HereditaryAtomicity.PrimeCounterexample
