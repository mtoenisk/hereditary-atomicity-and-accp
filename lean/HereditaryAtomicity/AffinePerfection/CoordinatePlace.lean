import HereditaryAtomicity.CharP.ArithmeticBase

/-!
# The valuation centered at the coordinate origin

A valuation ring containing the coefficient field and having the coordinate
in its maximal ideal induces the coordinate-adic valuation on the rational
function field.
-/

noncomputable section

namespace HereditaryAtomicity.AffinePerfection

open scoped Polynomial
open HereditaryAtomicity.CharP

/-- A valuation containing the constants and centered at the coordinate origin
restricts to the ordinary arithmetic base DVR. -/
theorem comap_eq_arithmeticBase_of_X_mem_nonunits {k P : Type*} [Field k] [Field P]
    [Algebra (RatFunc k) P] [Algebra k P] [IsScalarTower k (RatFunc k) P]
    (W : ValuationSubring P) (hk : ∀ c : k, algebraMap k P c ∈ W)
    (hX : algebraMap (RatFunc k) P RatFunc.X ∈ W.nonunits) :
    W.comap (algebraMap (RatFunc k) P) = arithmeticBase k := by
  let j := algebraMap (RatFunc k) P
  let x : W := ⟨j RatFunc.X, ValuationSubring.nonunits_subset hX⟩
  let : Algebra k W := ((algebraMap k P).codRestrict W.toSubring hk).toAlgebra
  let : Algebra k[X] W := (Polynomial.aeval x).toRingHom.toAlgebra
  let : IsScalarTower k k[X] W := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k W c = Polynomial.aeval x (Polynomial.C c)
    simp
  have hpoly : W.subtype.comp (algebraMap k[X] W) = j.comp (algebraMap k[X] (RatFunc k)) := by
    apply Polynomial.ringHom_ext
    · intro c
      change ((Polynomial.aeval x (Polynomial.C c) : W) : P) = _
      rw [Polynomial.aeval_C]
      change algebraMap k P c = j (algebraMap k[X] (RatFunc k) (Polynomial.C c))
      exact IsScalarTower.algebraMap_apply k (RatFunc k) P c
    · change ((Polynomial.aeval x Polynomial.X : W) : P) = j _
      simp [x]
  have hxM : algebraMap k[X] W Polynomial.X ∈ IsLocalRing.maximalIdeal W := by
    change Polynomial.aeval x Polynomial.X ∈ _
    rw [Polynomial.aeval_X]
    exact W.coe_mem_nonunits_iff.mp hX
  symm
  apply (arithmeticBase k).eq_of_le_of_ne_top
  · intro a ha
    obtain ⟨f, g, hg, rfl⟩ := (mem_arithmeticBase_iff k a).mp ha
    change j _ ∈ W
    rw [map_mul, map_inv₀]
    have hf := RingHom.congr_fun hpoly f
    have hg' := RingHom.congr_fun hpoly g
    simp only [RingHom.comp_apply] at hf hg'
    rw [← hf, ← hg']
    apply W.toSubring.mul_mem (algebraMap k[X] W f).property
    by_contra h
    have hm : algebraMap k[X] W g ∈ IsLocalRing.maximalIdeal W :=
      W.coe_mem_nonunits_iff.mp (W.mem_nonunits_iff_or.mpr (Or.inr h))
    exact polynomial_image_not_mem_of_constantCoeff_ne_zero k W _ hxM g hg hm
  · intro htop
    have hx : (RatFunc.X : RatFunc k)⁻¹ ∈ W.comap j := by
      rw [show W.comap j = ⊤ from htop]
      trivial
    have hx' : (j RatFunc.X)⁻¹ ∈ W := by
      change j _ ∈ W at hx
      rwa [map_inv₀] at hx
    exact (W.mem_nonunits_iff_or.mp hX).elim
      (fun h => RatFunc.X_ne_zero ((map_eq_zero j).mp h)) (fun h => h hx')

end HereditaryAtomicity.AffinePerfection
