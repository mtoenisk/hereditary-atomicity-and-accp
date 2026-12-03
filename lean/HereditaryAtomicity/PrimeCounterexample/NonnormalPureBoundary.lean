import HereditaryAtomicity.PrimeCounterexample.NonnormalPureGap
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureTower

/-! # The actual pure-step boundary and its weighted pole gap -/

namespace HereditaryAtomicity.PrimeCounterexample

open scoped WithZero

variable {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]

/-- The entire pure root field carries the old boundary via Frobenius.
The discrete scale on the old field is multiplied by the pure degree. -/
def rootFieldPowerMap (F : Subfield Ω) (d : ℕ) :
    F.comap (iterateFrobenius Ω p d) →+* F :=
  ((iterateFrobenius Ω p d).comp (F.comap (iterateFrobenius Ω p d)).subtype).codRestrict F
    (fun x => x.property)

theorem rootFieldPowerMap_bijective [PerfectRing Ω p] (F : Subfield Ω) (d : ℕ) :
    Function.Bijective (rootFieldPowerMap p F d) := by
  refine ⟨(rootFieldPowerMap p F d).injective,?_⟩
  intro a
  obtain ⟨x,hx⟩ := (iterateFrobeniusEquiv Ω p d).surjective (a : Ω)
  change x^(p^d)=(a : Ω) at hx
  have hF : x^(p^d) ∈ F := hx ▸ a.property
  exact ⟨⟨x,hF⟩,Subtype.ext hx⟩

/-- On any actual subring of old elements the affine gap from the pure
step holds for the valuation pulled back from the old normalized field.
Prime-to-p pole of w supplies the unit class modulo every pure depth. -/
theorem weighted_gap_on_entire_root_field (F : Subfield Ω) (d : ℕ)
    (A : Subring (F.comap (iterateFrobenius Ω p d)))
    (hold : ∀ a : A, ((a : F.comap (iterateFrobenius Ω p d)) : Ω) ∈ F)
    (v : Valuation F ℤᵐ⁰)
    (hpos : ∀ a : A, a≠0 → 0≤(v ⟨_,hold a⟩).log)
    (b w : A) (hb : b≠0) (hw : w≠0)
    (hprim : ¬p ∣ (v ⟨_,hold w⟩).log.natAbs)
    (u : F.comap (iterateFrobenius Ω p d)) (hu : u^(p^d)=w)
    {x : F.comap (iterateFrobenius Ω p d)}
    (hx : x ∈ Algebra.adjoin A {(b : F.comap (iterateFrobenius Ω p d))*u}) (hnew : x ∉ A) :
    (v ⟨_,hold b⟩).log*(p^d : ℕ)+(v ⟨_,hold w⟩).log ≤
      ((v.comap (rootFieldPowerMap p F d)) x).log := by
  let old (a : A) := (v ⟨_,hold a⟩).log
  let v' := v.comap (rootFieldPowerMap p F d)
  have hs (a : A) : (v' a).log=old a*(p^d : ℕ) := by
    have he : rootFieldPowerMap p F d (a : F.comap (iterateFrobenius Ω p d)) =
        (⟨_,hold a⟩ : F)^(p^d) := Subtype.ext rfl
    change (v (rootFieldPowerMap p F d a)).log=_
    rw [he,map_pow,WithZero.log_pow,Int.nsmul_eq_mul,mul_comm]
  have hc : (old w).natAbs.Coprime (p^d) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hprim).symm.pow_right d
  have hunit := (ZMod.isUnit_iff_coprime (old w).natAbs (p^d)).mpr hc
  have he : ((old w).natAbs : ℤ)=old w := Int.natAbs_of_nonneg (hpos w hw)
  have hunit' : IsUnit (old w : ZMod (p^d)) := by
    rw [← he,Int.cast_natCast]
    exact hunit
  exact weighted_root_pole_gap A (pow_pos (Fact.out : p.Prime).pos _) b w hb hw u hu v' old
    (fun a _ => hs a) hpos hunit' hx hnew

end HereditaryAtomicity.PrimeCounterexample
