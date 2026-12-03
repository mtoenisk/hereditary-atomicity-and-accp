import HereditaryAtomicity.AffinePerfection.RegularMarksOpen
import HereditaryAtomicity.AffinePerfection.NoetherChart
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.Height

namespace HereditaryAtomicity.AffinePerfection

/-- In an integral extension with going-down, each prime has the same height
as its contraction. Incomparability gives strict contraction, and going-down
lifts every strict step below the chosen prime. -/
theorem prime_height_eq_under_of_goingDown_integral
    (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [Algebra.HasGoingDown R S] (Q : Ideal S) [Q.IsPrime] :
    Q.height = (Q.under R).height := by
  let π := PrimeSpectrum.comap (algebraMap R S)
  let p : PrimeSpectrum S := ⟨Q, inferInstance⟩
  change p.asIdeal.height = (π p).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  apply Order.height_eq_of_strictMono π
  · intro a a' h
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := a.asIdeal) (J := a'.asIdeal) h
  · intro a b h
    obtain ⟨q, hqa, hq, hqb⟩ := Ideal.exists_ideal_lt_liesOver_of_lt
      (p := b.asIdeal) (q := a.asIdeal.under R) a.asIdeal h
    exact ⟨⟨q, hq⟩, hqa, PrimeSpectrum.ext hqb.over.symm⟩

/-- Every rational point of affine space has height equal to its number of coordinates. -/
theorem polynomial_rationalPoint_height {k σ : Type*} [Field k] [Fintype σ]
    (x : MvPolynomial σ k →ₐ[k] k) :
    (RingHom.ker x.toRingHom).height = Fintype.card σ := by
  have : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime _
  have : IsRegularLocalRing (affinePointLocalRing x) := regularLocalRing_of_standardSmooth_point x
  have h := ringKrullDim_affinePointLocalRing_eq_tangent x
  rw [finrank_polynomial_point_tangent x,
    IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker x.toRingHom)
      (affinePointLocalRing x)] at h
  exact WithBot.coe_injective h

/-- In an integral affine algebra every rational point has height the
transcendence degree of its function field over the ground field. -/
theorem rationalPoint_height_eq_functionField_trdeg {k A : Type*} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (x : A →ₐ[k] k) :
    (RingHom.ker x.toRingHom).height = (Algebra.trdeg k (FractionRing A)).toNat := by
  obtain ⟨n, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin n) k
  let : Algebra P A := g.toRingHom.toAlgebra
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hg
  let : Module.Finite P A := hfinite
  let : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime _
  have : Algebra.IsAlgebraic A (FractionRing A) := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  have hb := ((IsTranscendenceBasis.mvPolynomial (Fin n) k).algebraMap_comp
      (A := A)).algebraMap_comp (A := FractionRing A)
  have hn := congrArg Cardinal.toNat hb.lift_cardinalMk_eq_trdeg
  have hn' : n = (Algebra.trdeg k (FractionRing A)).toNat := by simpa using hn
  rw [← hn', prime_height_eq_under_of_goingDown_integral P]
  have heq : (RingHom.ker x.toRingHom).under P = RingHom.ker (x.comp g).toRingHom := by
    ext a
    rfl
  rw [heq]
  simpa using polynomial_rationalPoint_height (x.comp g)

end HereditaryAtomicity.AffinePerfection
