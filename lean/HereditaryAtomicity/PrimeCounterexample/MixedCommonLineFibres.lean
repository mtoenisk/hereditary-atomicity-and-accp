import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineTangencies
import HereditaryAtomicity.PrimeCounterexample.MixedCommonLineTriple
import HereditaryAtomicity.PrimeCounterexample.MixedSimpleTangency

/-! # Isolated double roots in fibres of the common generic vertical line -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical

open Polynomial
open scoped Polynomial

variable {k L I : Type*} [Field k] [Field L] [Algebra k L]

/-- The section cut out by varying only the constant term of one fixed cubic. -/
def commonFibre (U : k[X]) (r : ℕ) (b : Fin 3 → L) (c : L) : L[X] :=
  U.map (algebraMap k L) + X^r * MixedOrdinary.cubic c (b 0) (b 1) (b 2)

private theorem exact_double {P : L[X]} {a : L} (h₀ : P.eval a = 0)
    (h₁ : P.derivative.eval a = 0) (h₂ : (hasseDeriv 2 P).eval a ≠ 0) :
    P.rootMultiplicity a = 2 := by
  have hn : P ≠ 0 := fun hz => h₂ (by simp [hz])
  have htwo : 2 ≤ P.rootMultiplicity a := (one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨h₀,h₁⟩
  obtain ⟨R,hR⟩ := (le_rootMultiplicity_iff hn).mp htwo
  rw [hR, MixedSimpleTangency.second_jet] at h₂
  have hR0 : R ≠ 0 := fun hz => h₂ (by simp [hz])
  rw [hR,mul_comm,rootMultiplicity_mul_X_sub_C_pow hR0,rootMultiplicity_eq_zero h₂,zero_add]

/-- For each label some fibre on the same line has one double root on that
label, with all its other roots simple and every other factor separable. -/
theorem exists_isolated_common_fibre [IsAlgClosed L] (b : Fin 3 → L)
    (hb : AlgebraicIndependent k b) (U : I → k[X]) (r : I → ℕ)
    (hprim : ∀ i, 0 < r i → (U i).eval 0 ≠ 0)
    (hdist : Pairwise fun i j => U i*X^(r j) - U j*X^(r i) ≠ 0) (i₀ : I) :
    ∃ c a : L, a ≠ 0 ∧ (commonFibre (U i₀) (r i₀) b c).rootMultiplicity a = 2 ∧
      (∀ x ≠ a, (commonFibre (U i₀) (r i₀) b c).rootMultiplicity x ≤ 1) ∧
      ∀ j ≠ i₀, (commonFibre (U j) (r j) b c).Separable := by
  let φ : MvPolynomial (Fin 3) k →+* L := (MvPolynomial.aeval b).toRingHom
  have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.mp hb
  have hconst : φ.comp MvPolynomial.C = algebraMap k L :=
    RingHom.ext fun x => MvPolynomial.aeval_C _ _
  obtain ⟨a,c,ha,h₀,h₁⟩ := exists_generic_branch φ hφ (U i₀) (r i₀)
  let W := MixedOrdinary.cubic c (b 0) (b 1) (b 2)
  let D (i : I) : k[X] := X^(r i)
  let P (i : I) := (U i).map (algebraMap k L) + (D i).map (algebraMap k L)*W
  have hP (i : I) : P i = commonFibre (U i) (r i) b c := by simp [P,D,W,commonFibre]
  have hparam : C c + MixedOrdinary.cubic 0 (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))
        (φ (MvPolynomial.X 2)) = W := by
    simp [W,φ,MixedOrdinary.cubic,add_assoc]
  have hh : (P i₀).eval a = 0 := by simpa only [hconst,hparam,P,D,Polynomial.map_pow,
    Polynomial.map_X] using h₀
  have hh' : (P i₀).derivative.eval a = 0 := by simpa only [hconst,hparam,P,D,
    Polynomial.map_pow,Polynomial.map_X] using h₁
  have hnonpole (i : I) (x : L) (hx : (P i).eval x = 0) : aeval x (D i) ≠ 0 := by
    dsimp only [D]
    rw [map_pow, aeval_X]
    intro he
    by_cases hr : r i = 0
    · simp [hr] at he
    have hx0 := (pow_eq_zero_iff hr).mp he
    subst x
    have hu : algebraMap k L ((U i).eval 0) = 0 := by
      simpa only [P, D, Polynomial.map_pow, Polynomial.map_X, eval_add, eval_mul, eval_pow,
        eval_X, zero_pow hr, zero_mul, add_zero, eval_zero_map] using hx
    exact (map_ne_zero_iff (algebraMap k L) (algebraMap k L).injective).mpr
      (hprim i (Nat.pos_of_ne_zero hr)) hu
  have hD := hnonpole i₀ a hh
  have h₂ := hasse_two_ne_zero_of_contact hb c a (U i₀) (D i₀) hD hh hh'
  have hdouble : (P i₀).rootMultiplicity a = 2 := exact_double hh hh' h₂
  have hloc (j : I) (x : L) (hx : (P j).eval x = 0) (hx' : (P j).derivative.eval x = 0) :
      a = x := eq_of_two_nonpole_contacts hb c a x (U i₀) (D i₀) (U j) (D j)
    hD (hnonpole j x hx) hh hh' hx hx'
  refine ⟨c,a,ha,(hP i₀) ▸ hdouble,?_,?_⟩
  · intro x hxa
    rw [← hP]
    by_contra! hx
    have hne : P i₀ ≠ 0 := fun hz => by simp [hz] at hdouble
    obtain ⟨hu,hu'⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).mp hx
    exact hxa (hloc i₀ x hu hu').symm
  · intro j hj
    rw [← hP,separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := L) L]
    intro x
    simp only [coe_aeval_eq_eval]
    by_contra! he
    have hj₀ : (P j).eval a = 0 := by rw [hloc j x he.1 he.2]; exact he.1
    exact no_coincident_graph_at_contact hb c a (U i₀) (D i₀) (U j) (D j)
      hD (hdist hj.symm) hh hh' hj₀

end HereditaryAtomicity.PrimeCounterexample.MixedCommonLineCritical
