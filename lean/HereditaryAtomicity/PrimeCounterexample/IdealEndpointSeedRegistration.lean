import HereditaryAtomicity.PrimeCounterexample.IdealEndpointStart
import HereditaryAtomicity.PrimeCounterexample.MixedDivisorMarking

/-! # Arithmetic divisors and both nonzero members of the marked pair -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed

open IdealEndpointSeed Polynomial MixedGeometricSeed MixedAdaptiveTower
open scoped Polynomial MixedPrimeAlgebra Classical

variable {p d ℓ b : ℕ} [Fact p.Prime] (hl : 0 < ℓ) (hb : 1 < b)
local notation "S₀" => ring p d ℓ b hl
local instance registrationAmbientAlgebra : Algebra (ConstantClosure p) (U p d) := (ambientConstants (Option (Fin d)) (ConstantClosure p)).toAlgebra
local notation "T₀" => MvPolynomial (Option (Fin d)) (ZMod p)

include hl hb in
private theorem nonzero_root (R : Type*) [CommRing R] [Nontrivial R] :
    s R ℓ b ≠ 0 := by
  have hdeg : 0 < (equation R ℓ b).degree := by
    rw [equation, degree_X_pow_sub_C hl]
    exact_mod_cast hl
  have inj := AdjoinRoot.of.injective_of_monic_of_degree_pos (equation_monic R hl) hdeg
  intro hz
  have rel := relation R ℓ b
  rw [hz,zero_pow hl.ne'] at rel
  have e : AdjoinRoot.of (equation R ℓ b) (X^b - X) = AdjoinRoot.of _ 0 := by
    rw [map_sub,map_pow,map_zero]
    exact rel.symm
  have c := congrArg (fun f : R[X] => f.coeff 1) (inj e)
  simp [coeff_sub,coeff_X_pow,hb.ne] at c

/-- The second generator remains nonzero at every dimension, including the
one-variable polynomial projection. -/
theorem root_ne : root p d ℓ b hl hb ≠ 0 :=
  (map_ne_zero_iff _ (equiv p d ℓ b hl hb).injective).mpr
    (nonzero_root hl hb (Parameters (Fin d) (ZMod p)))

/-- Enumerate every prime-field polynomial and reserve index zero for the
distinguished parameter. -/
def equations (p d : ℕ) [Fact p.Prime] : ℕ → MvPolynomial (Option (Fin d)) (ZMod p) := by
  let T := MvPolynomial (Option (Fin d)) (ZMod p)
  letI : Countable T := AddMonoidAlgebra.coeff_injective.countable
  exact fun n => n.casesOn (MvPolynomial.X none) (exists_surjective_nat T).choose

theorem equations_zero (p d : ℕ) [Fact p.Prime] :
    equations p d 0 = MvPolynomial.X none := rfl

theorem equations_surjective (p d : ℕ) [Fact p.Prime] :
    Function.Surjective (equations p d) := by
  let T := MvPolynomial (Option (Fin d)) (ZMod p)
  let : Countable T := AddMonoidAlgebra.coeff_injective.countable
  intro f
  obtain ⟨n,hn⟩ := (exists_surjective_nat T).choose_spec f
  exact ⟨n+1,hn⟩

def seedPolynomial : T₀ →+* S₀ :=
  (equiv p d ℓ b hl hb).toRingHom.comp (algebraMap T₀ (Coordinates (Fin d) (ZMod p) ℓ b))

theorem seedPolynomial_parameter : seedPolynomial (d := d) hl hb (MvPolynomial.X none) =
    parameter p d ℓ b hl hb :=
  congrArg (equiv p d ℓ b hl hb) coordinate_algebraMap_X_none

theorem seedPolynomial_injective : Function.Injective (seedPolynomial (p := p) (d := d) hl hb) := by
  intro x y he
  have h := congrArg (fun z : S₀ => (z : U p d)) he
  change Embedded.embed _ _ _ _ _ (algebraMap T₀ (Coordinates _ _ ℓ b) x) =
    Embedded.embed _ _ _ _ _ (algebraMap T₀ (Coordinates _ _ ℓ b) y) at h
  rw [Embedded.embed_polynomial,Embedded.embed_polynomial] at h
  exact seedMap_injective _ _ h

variable {i : ℕ}
variable (Z : IdealEndpointAdaptiveTower.Stage p (ring p d ℓ b hl) ℓ i)

/-- The arithmetic requests cover the entire initial segment of the enumeration,
including the parameter at round zero. -/
def registeredEquations : Finset Z.base.A := by
  classical
  exact (Finset.range (i+1)).image fun n => Subring.inclusion Z.base.inc (seedPolynomial (p := p) (d := d) (ℓ := ℓ) (b := b) hl hb (equations p d n))

theorem polynomial_registered {n : ℕ} (hn : n ≤ i) :
    Subring.inclusion Z.base.inc (seedPolynomial (p := p) (d := d) (ℓ := ℓ) (b := b) hl hb (equations p d n)) ∈
      registeredEquations hl hb Z :=
  Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),rfl⟩

theorem parameter_registered : Subring.inclusion Z.base.inc (parameter p d ℓ b hl hb) ∈
    registeredEquations hl hb Z := by
  simpa only [equations_zero,seedPolynomial_parameter] using
    polynomial_registered hl hb Z (Nat.zero_le i)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.MarkedSeed
