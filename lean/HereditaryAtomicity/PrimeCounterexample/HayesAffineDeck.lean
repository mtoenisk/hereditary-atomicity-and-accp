import HereditaryAtomicity.PrimeCounterexample.HayesAffineNaturality
import HereditaryAtomicity.PrimeCounterexample.HayesDeckAction
import HereditaryAtomicity.PrimeCounterexample.HayesAffineKummer

/-! # Deck automorphisms of the affine Hayes coordinate algebra -/

namespace HereditaryAtomicity.PrimeCounterexample

noncomputable section

open scoped Polynomial

universe u v w

local instance (priority := 1100) affineDeckChartScalars (K : Type v) [Field K] (q l r : ℕ) :
    Algebra K (HayesAffineCoordinateRing K q l r) := hayesAffineBaseAlgebra K q l r

local instance (priority := 900) affineDeckOriginalScalars (k : Type u) [Field k] (K : Type v)
    [Field K] [Algebra k K] (q l r : ℕ) : Algebra k (HayesAffineCoordinateRing K q l r) :=
  ((algebraMap K (HayesAffineCoordinateRing K q l r)).comp (algebraMap k K)).toAlgebra

local instance affineDeckScalarTower (k : Type u) [Field k] (K : Type v) [Field K] [Algebra k K]
    (q l r : ℕ) : IsScalarTower k K (HayesAffineCoordinateRing K q l r) :=
  IsScalarTower.of_algebraMap_eq' rfl

variable {k : Type u} [Field k] [Fintype k] (K : Type v) [Field K] [Algebra k K] {l r : ℕ}

local notation "𝓡" => HayesAffineCoordinateRing K (Fintype.card k) l r

/-- Pull back translation by an element of the original finite Hayes group along the
universal point. The field of coefficients `K` can be any extension of `k`. -/
def hayesAffineDeckEnd (a : HayesClassGroup k l r) : 𝓡 →ₐ[K] 𝓡 :=
  (hayesAffineHomEquiv K 𝓡 (Fintype.card k) l r).symm
    (hayesDeckPoint a (hayesUniversalArtinSchreierPoint K (Fintype.card k) l r))

theorem hayesAffineDeckEnd_universal (a : HayesClassGroup k l r) :
    hayesAffineHomEquiv K 𝓡 (Fintype.card k) l r (hayesAffineDeckEnd K a) =
      hayesDeckPoint a (hayesUniversalArtinSchreierPoint K (Fintype.card k) l r) :=
  (hayesAffineHomEquiv K 𝓡 (Fintype.card k) l r).apply_symm_apply _

theorem hayesAffineDeckEnd_comp_point {S : Type w} [CommRing S] [Algebra K S]
    [Algebra k S] [IsScalarTower k K S] (a : HayesClassGroup k l r) (f : 𝓡 →ₐ[K] S) :
    hayesAffineHomEquiv K S (Fintype.card k) l r (f.comp (hayesAffineDeckEnd K a)) =
      hayesDeckPoint a (hayesAffineHomEquiv K S (Fintype.card k) l r f) := by
  let u := hayesUniversalArtinSchreierPoint K (Fintype.card k) l r
  rw [hayesAffineHomEquiv_natural, hayesAffineDeckEnd_universal]
  calc
    _ = hayesDeckPoint a (hayesArtinSchreierPointsMap f.toRingHom u) :=
      hayesDeckPoint_map (f.restrictScalars k) a u
    _ = _ := congrArg (hayesDeckPoint a) (hayesAffineHomEquiv_eq_map_universal K _ l r f).symm

theorem hayesAffineDeckEnd_one :
    hayesAffineDeckEnd K (1 : HayesClassGroup k l r) = AlgHom.id K 𝓡 := by
  apply (hayesAffineHomEquiv K 𝓡 (Fintype.card k) l r).injective
  change hayesAffineHomEquiv K 𝓡 (Fintype.card k) l r (hayesAffineDeckEnd K 1) =
    hayesUniversalArtinSchreierPoint K (Fintype.card k) l r
  rw [hayesAffineDeckEnd_universal, hayesDeckPoint_one]

/-- Pullback reverses the order of translations. -/
theorem hayesAffineDeckEnd_mul (a b : HayesClassGroup k l r) :
    hayesAffineDeckEnd K (a*b) = (hayesAffineDeckEnd K b).comp (hayesAffineDeckEnd K a) := by
  apply (hayesAffineHomEquiv K 𝓡 (Fintype.card k) l r).injective
  rw [hayesAffineDeckEnd_comp_point, hayesAffineDeckEnd_universal, hayesAffineDeckEnd_universal, hayesDeckPoint_mul]

/-- Translation on the affine coordinate ring, inverted by the inverse Hayes class. -/
def hayesAffineDeckAut (a : HayesClassGroup k l r) : 𝓡 ≃ₐ[K] 𝓡 :=
  AlgEquiv.ofAlgHom (hayesAffineDeckEnd K a) (hayesAffineDeckEnd K a⁻¹)
    (by rw [← hayesAffineDeckEnd_mul, inv_mul_cancel, hayesAffineDeckEnd_one])
    (by rw [← hayesAffineDeckEnd_mul, mul_inv_cancel, hayesAffineDeckEnd_one])

theorem hayesAffineDeckAut_comp_point {S : Type w} [CommRing S] [Algebra K S]
    [Algebra k S] [IsScalarTower k K S] (a : HayesClassGroup k l r) (f : 𝓡 →ₐ[K] S) :
    hayesAffineHomEquiv K S (Fintype.card k) l r (f.comp (hayesAffineDeckAut K a).toAlgHom) =
      hayesDeckPoint a (hayesAffineHomEquiv K S (Fintype.card k) l r f) :=
  hayesAffineDeckEnd_comp_point K a f

/-- Since the Hayes group is commutative, pullback gives a group homomorphism to
the automorphism group of the coordinate ring. -/
def hayesAffineDeckHom (l r : ℕ) : HayesClassGroup k l r →*
    (HayesAffineCoordinateRing K (Fintype.card k) l r ≃ₐ[K] HayesAffineCoordinateRing K (Fintype.card k) l r) where
  toFun := hayesAffineDeckAut K
  map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun (hayesAffineDeckEnd_one (k := k) K (l := l) (r := r)) x
  map_mul' a b := by
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun ((congrArg (hayesAffineDeckEnd K) (mul_comm a b)).trans
      (hayesAffineDeckEnd_mul K b a)) x

/-- The Laurent generator transforms by the constant component of the given rational class. -/
theorem hayesAffineDeckAut_laurent_unit (a : HayesClassGroup k l r) :
    Units.map (hayesAffineDeckAut K a).toAlgHom.toRingHom.toMonoidHom
        (hayesAffineGenerators K (Fintype.card k) l r).1 =
      Units.map (algebraMap k 𝓡).toMonoidHom (hayesDeckConstant k l r a) *
        (hayesAffineGenerators K (Fintype.card k) l r).1 := by
  let u := hayesUniversalArtinSchreierPoint K (Fintype.card k) l r
  have he : hayesArtinSchreierPointsMap (hayesAffineDeckEnd K a).toRingHom u = hayesDeckPoint a u :=
    (hayesAffineHomEquiv_eq_map_universal K (Fintype.card k) l r (hayesAffineDeckEnd K a)).symm.trans
      (hayesAffineDeckEnd_universal K a)
  have hx := congrArg (fun z : HayesArtinSchreierPoints 𝓡 (Fintype.card k) l r => z.val.1) he
  change Units.map (hayesAffineDeckEnd K a).toRingHom.toMonoidHom u.val.1 =
    Units.map (algebraMap k 𝓡).toMonoidHom (hayesDeckConstant k l r a) * u.val.1 at hx
  change Units.map (hayesAffineDeckEnd K a).toRingHom.toMonoidHom
    (hayesAffineGenerators K (Fintype.card k) l r).1 = _
  simpa only [u, hayesUniversalArtinSchreierPoint_val] using hx

theorem hayesAffineDeckAut_laurent_pow (a : HayesClassGroup k l r) :
    hayesAffineDeckAut K a (((hayesAffineGenerators K (Fintype.card k) l r).1 : 𝓡) ^ (Fintype.card k - 1)) =
      ((hayesAffineGenerators K (Fintype.card k) l r).1 : 𝓡) ^ (Fintype.card k - 1) := by
  let x := (hayesAffineGenerators K (Fintype.card k) l r).1
  let d := Units.map (algebraMap k 𝓡).toMonoidHom (hayesDeckConstant k l r a)
  have hd : d ^ (Fintype.card k - 1) = 1 := by
    change (Units.map _ _) ^ _ = _
    rw [← map_pow, hayesDeckConstant_pow, map_one]
  have hx : hayesAffineDeckAut K a (x : 𝓡) = (d : 𝓡) * x :=
    congrArg Units.val (hayesAffineDeckAut_laurent_unit K a)
  change hayesAffineDeckAut K a ((x : 𝓡) ^ _) = _
  rw [map_pow, hx, mul_pow, ← Units.val_pow_eq_pow_val, hd, Units.val_one, one_mul]

theorem hayesAffineDeckAut_fixes_parameter (a : HayesClassGroup k l r) :
    hayesAffineDeckAut K a (HayesKummerChart.affineMap K (Fintype.card k) l r (HayesKummerChart.parameter K)) =
      HayesKummerChart.affineMap K (Fintype.card k) l r (HayesKummerChart.parameter K) := by
  have hT : algebraMap (LaurentPolynomial K) 𝓡 (LaurentPolynomial.T ((Fintype.card k - 1 : ℕ) : ℤ)) =
      ((hayesAffineGenerators K (Fintype.card k) l r).1 : 𝓡) ^ (Fintype.card k - 1) := by
    change _ = (algebraMap (LaurentPolynomial K) 𝓡 (LaurentPolynomial.T 1)) ^ _
    rw [← map_pow, LaurentPolynomial.T_pow, mul_one]
  rw [HayesKummerChart.affineMap_parameter, map_neg, hT, hayesAffineDeckAut_laurent_pow]

/-- Every deck transformation fixes the entire invariant punctured line pointwise. -/
theorem hayesAffineDeckAut_fixes_affineMap (a : HayesClassGroup k l r) (b : HayesKummerChart.Base K) :
    hayesAffineDeckAut K a (HayesKummerChart.affineMap K (Fintype.card k) l r b) =
      HayesKummerChart.affineMap K (Fintype.card k) l r b := by
  let e := hayesAffineDeckAut K a
  let g := HayesKummerChart.affineMap K (Fintype.card k) l r
  have he : e.toAlgHom.toRingHom.comp g = g := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : K[X]))
    apply Polynomial.ringHom_ext
    · intro c
      have hc : g (algebraMap K[X] (HayesKummerChart.Base K) (Polynomial.C c)) = algebraMap K 𝓡 c := by
        change algebraMap (LaurentPolynomial K) 𝓡 (HayesKummerChart.puncturedMap K _ _) = _
        rw [HayesKummerChart.puncturedMap_base, HayesKummerChart.polynomialMap_C,
          LaurentPolynomial.C_eq_algebraMap]
        rfl
      change e (g (algebraMap K[X] (HayesKummerChart.Base K) (Polynomial.C c))) =
        g (algebraMap K[X] (HayesKummerChart.Base K) (Polynomial.C c))
      rw [hc, e.commutes]
    · exact hayesAffineDeckAut_fixes_parameter K a
  exact DFunLike.congr_fun he b

/-- The same ring automorphism as an automorphism of the cover over its invariant base. -/
def hayesAffineDeckAutOverBase (a : HayesClassGroup k l r) :
    let _ := (HayesKummerChart.affineMap K (Fintype.card k) l r).toAlgebra
    𝓡 ≃ₐ[HayesKummerChart.Base K] 𝓡 := by
  let _ := (HayesKummerChart.affineMap K (Fintype.card k) l r).toAlgebra
  exact { (hayesAffineDeckAut K a).toRingEquiv with
    commutes' := fun b => hayesAffineDeckAut_fixes_affineMap K a b }

end

end HereditaryAtomicity.PrimeCounterexample
