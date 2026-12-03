import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSuccessorGeometry
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointCubicSmooth

/-! # The open set realizing all geometric invariants of the ordinary successor

The cubic-open equation is chosen before the finite-field specialization
and before the generic ratio. A specialization satisfying its residue tests
then supplies the complete smooth, normal and marked finite stage.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing

open AffinePerfection Polynomial MixedIncidence MixedOrdinary IdealEndpointFibreDegrees
open scoped Polynomial

/-- A single nonzero polynomial certifies the geometric successor for all
remaining choices of coefficients and of a root of the correct degree. -/
theorem exists_realized_geometry_open {k S R A E ι : Type*} [Field k] [Field E]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing R] [Algebra R A]
    [CommRing S] [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    [Algebra S A] [Module.Finite S A] [Module.Flat S A]
    [Algebra k A] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
    [Algebra S E] [IsScalarTower S A E] [Algebra.FinitePresentation k A] [Fintype ι]
    (hinj : Function.Injective (algebraMap A E)) (hinf : ¬ Module.Finite k A)
    (hold : ∀ P : PrimeSpectrum A, P.asIdeal.height ≤ 1 → Algebra.IsSmoothAt k P.asIdeal)
    (I : Ideal R) (J : Ideal A) {t : R} {u H : A} (W : A) {r m n q ℓ : ℕ}
    (hr : r ≠ 0) (hseed : I^r = Ideal.span {t}) (ht : algebraMap R A t ≠ 0)
    (hred : (I.map (algebraMap R A)).IsRadical)
    (hu : u ≠ 0) (hprefix : I.map (algebraMap R A) = Ideal.span {u} * J)
    (hm : 0 < m) (heq : m = ℓ*q) (hp : J^ℓ = Ideal.span {H}) (hH : H ≠ 0)
    (a : ι → A) (ha : Algebra.adjoin k (Set.range a) = ⊤)
    (slot : ι → ℕ) (hslot : Function.Injective slot) (hpos : ∀ j, 0 < slot j) :
    ∃ Δ : Parameters k, Δ ≠ 0 ∧ ∀ c : Fin 4 → k, MvPolynomial.eval c Δ ≠ 0 →
      let F := taggedTail a slot (c 0) (c 1) (c 2) (c 3)
      ∀ y : E, y ≠ 0 → F.natDegree < n → (eliminant H W F m n q).aeval y = 0 →
        LinearIndependent A (fun i : Fin (m+n) => y^i.val) →
        (∀ P : HeightOnePoint A, algebraMap R A t ∈ P.val.asIdeal →
          let f := algebraMap A P.val.asIdeal.ResidueField
          (f H = 0 → f W - (F.map f).coeff 0 ≠ 0 ∧ (m : P.val.asIdeal.ResidueField) ≠ 0) ∧
            (protectedPolynomial (f H) (f H) (f W) (F.map f) m n q).Separable) →
        RealizedGeometry (k := k) I J y u H ℓ (m+n) := by
  obtain ⟨Δ,hΔ,hsmooth⟩ := IdealEndpointCubicOpen.exists_smooth_extension_open (E := E)
    hinf hold J H W m n q hm a ha slot hslot hpos
  refine ⟨Δ,hΔ,?_⟩
  intro c hc
  dsimp only
  intro y hy hF he hi hprotect
  exact realizedGeometry S I J hinj hold hr hseed ht hred hu hprefix hm heq hy hp hH hF he hi
    hprotect (hsmooth c hc y hy hF he hi)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointGluing
