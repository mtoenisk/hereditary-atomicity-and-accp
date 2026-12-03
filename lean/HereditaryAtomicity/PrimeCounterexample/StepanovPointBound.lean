import HereditaryAtomicity.PrimeCounterexample.StepanovCurveBound
import HereditaryAtomicity.PrimeCounterexample.StepanovAffinePoints

/-! # A square-root upper bound for evaluations of a normal affine curve -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.StepanovAffinePoints

open FunctionField FunctionField.Chart IsDedekindDomain
open scoped Polynomial RatFunc

/-- Maps from a finite-type algebra to a finite algebra are determined by
their values on finitely many generators. -/
theorem finite_algHom_of_finite_target (k A E : Type*) [CommRing k] [CommRing A] [Algebra k A]
    [CommRing E] [Algebra k E] [Algebra.FiniteType k A] [Finite E] : Finite (A →ₐ[k] E) := by
  classical
  obtain ⟨n, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  apply Finite.of_injective (fun (f : A →ₐ[k] E) (i : Fin n) => f (F (MvPolynomial.X i)))
  intro f g h
  have heq : f.comp F = g.comp F := MvPolynomial.algHom_ext fun i => congrFun h i
  ext a
  obtain ⟨b, rfl⟩ := hF a
  exact DFunLike.congr_fun heq b

variable (k K : Type*) [Field k] [Fintype k] [Field K] [Algebra k K]
    [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
local instance stepanovPointBoundRatFuncDecEq : DecidableEq k⟮X⟯ := Classical.decEq _

omit [Algebra k K] [IsScalarTower k k[X] K] [Fintype k] in
/-- A point defined over a finite extension has residue degree dividing the
extension degree. -/
theorem degree_finitePlace_dvd {E : Type*} [Field E] [Algebra k E] [Finite E]
    (f : ringOfIntegers k K →ₐ[k] E) : placeDegree k K (finitePlace k K f) ∣ Module.finrank k E := by
  let P := pointPrime (ringOfIntegers_transcendental k K) f
  let : Field (ringOfIntegers k K ⧸ P.asIdeal) := Ideal.Quotient.field _
  apply FiniteField.nonempty_algHom_iff_finrank_dvd.mp
  exact ⟨Ideal.Quotient.liftₐ P.asIdeal f (fun _ h => h)⟩

/-- For the given separable function field and any rational place, the number
of points on its integral affine model satisfies the Bombieri–Stepanov bound
over every sufficiently large square field extension. -/
theorem exists_affine_point_bound (p : ℕ) [Fact p.Prime] [CharP K p]
    (P₀ : PlaceA k K) (h₀ : placeDegree k K P₀ = 1) :
    ∃ g : ℕ, ∀ (E : Type*) [Field E] [Algebra k E] [Finite E] (e : ℕ),
      Fintype.card k ^ Module.finrank k E = p^e*p^e → g^2 + 3*g + 1 < p^e →
      Nat.card (ringOfIntegers k K →ₐ[k] E) ≤ p^e*p^e + (2*g+1)*p^e := by
  classical
  obtain ⟨g, H⟩ := BombieriStepanov.exists_weighted_place_bound k K p P₀ h₀
  refine ⟨g, ?_⟩
  intro E _ _ _ e hcard he
  let B := ringOfIntegers k K
  let : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  let : Finite (B →ₐ[k] E) := finite_algHom_of_finite_target k B E
  let : Fintype (B →ₐ[k] E) := Fintype.ofFinite _
  let T : Finset (B →ₐ[k] E) := Finset.univ
  have H' := H e _ hcard he (T.image (finitePlace k K)) (by
    intro P hP
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hP
    exact degree_finitePlace_dvd k K f)
  simpa only [Nat.card_eq_fintype_card, T, Finset.card_univ] using (affine_card_le_places k K T).trans H'

end HereditaryAtomicity.PrimeCounterexample.StepanovAffinePoints
