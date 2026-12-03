import HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
import HereditaryAtomicity.PrimeCounterexample.MixedCommonImage

/-! # Geometric data of the selected arithmetic generators

The old endpoint, retained coordinates, finite generator slots and transverse
equation have their specified images in the literal geometric stage.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower

open scoped Polynomial WithZero Classical
open MixedRoundPreparation IsDedekindDomain
open MixedOrdinarySuccessor

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {i d : ℕ} (Z : State p S i) (u : Fin d → S)

local notation "Ω" => ConstantClosure p
local notation "G" => MixedCommonImage.Stage Ω Z.A

def geometricEndpoint : G := MixedCommonImage.oldMap Ω Z.A Z.endpoint

def geometricRetained (j : Fin d) : G := MixedCommonImage.oldMap Ω Z.A (Subring.inclusion Z.inc (u j))

def geometricData (T : Tags Z.A) (θ : Z.k) (N m n : ℕ) : Data G T.slots :=
  ⟨geometricEndpoint Z,MixedOrdinary.transverse (θ : Ω) (geometricRetained Z u),
    fun j => MixedCommonImage.oldMap Ω Z.A (T.a j),Subtype.val,N,m,n⟩

theorem geometricTags_generate (T : Tags Z.A) (θ : Z.k) (N m n : ℕ) :
    Algebra.adjoin Ω (Set.range (geometricData Z u T θ N m n).tag) = ⊤ := by
  apply MixedCommonImage.tags_generate Ω Z.A (fun j : T.slots => T.a j)
  have he : Set.range (fun j : T.slots => T.a j) = T.a '' (T.slots : Set ℕ) := by
    ext x
    exact ⟨fun ⟨j,h⟩ => ⟨j,j.property,h⟩, fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩
  rw [he,T.generate]

theorem geometric_rhs (T : Tags Z.A) (θ : Z.k) (N m n : ℕ) :
    ((geometricData Z u T θ N m n).b ^ N : G) = MixedCommonImage.oldMap Ω Z.A (rhs Z u θ N) := by
  let j := MixedCommonImage.oldMap Ω Z.A
  have hc (c : Z.k) : j (oldConstant Z c) = algebraMap Ω G c.val := rfl
  change (∑ t : Fin d, algebraMap Ω G ((θ : Ω) ^ (t : ℕ)) * geometricRetained Z u t) ^ N =
    j ((∑ t : Fin d, oldConstant Z (θ ^ (t : ℕ)) * Subring.inclusion Z.inc (u t)) ^ N)
  rw [map_pow j,map_sum j]
  apply congrArg (· ^ N)
  apply Finset.sum_congr rfl
  intro t _
  rw [map_mul j,hc]
  exact congrArg (fun b : Ω => algebraMap Ω G b * geometricRetained Z u t)
    (map_pow Z.k.val θ (t : ℕ)).symm


end HereditaryAtomicity.PrimeCounterexample.MixedAdaptiveTower
