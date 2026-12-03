import HereditaryAtomicity.PrimeCounterexample.MixedPointSchedule
import HereditaryAtomicity.PrimeCounterexample.TransverseCollisions
import HereditaryAtomicity.PrimeCounterexample.OrdinaryFibreParameters

/-!
# Data fixed before a mixed ordinary successor

Finite old affine generators are given distinct exponent slots above six.
The seed point list and its lifts are computed on the current subring.
The parameter bounds make room for those labels and all earlier ordinary
rounds before any extension of constants or any cubic is chosen.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedRoundPreparation

open Module IntermediateField Polynomial
open scoped Polynomial Classical
open MixedPoints TwoEndpointProjection

structure Tags (A : Type*) [CommRing A] where
  slots : Finset ℕ
  a : ℕ → A
  generate : Algebra.adjoin ℤ (a '' (slots : Set ℕ)) = ⊤
  positive : ∀ j ∈ slots, 6 < j

def Tags.height {A : Type*} [CommRing A] (T : Tags A) := max 6 (T.slots.sup id)

theorem Tags.le_height {A : Type*} [CommRing A] (T : Tags A) (j : ℕ) (hj : j ∈ T.slots) :
    j ≤ T.height := (Finset.le_sup (f := id) hj).trans (le_max_right _ _)

theorem exists_tags (A : Type*) [CommRing A] [Algebra.FiniteType ℤ A] : Nonempty (Tags A) := by
  classical
  obtain ⟨W,hW⟩ := Algebra.FiniteType.out (R := ℤ) (A := A)
  let pos (x : W) := ((Fintype.equivFin W) x).val + 7
  have hinj : Function.Injective pos := fun _ _ h =>
    (Fintype.equivFin W).injective (Fin.ext (Nat.add_right_cancel h))
  let a : ℕ → A := Function.extend pos Subtype.val (fun _ => 0)
  have ha (x : W) : a (pos x) = x.val := hinj.extend_apply _ _ _
  let slots := Finset.univ.image pos
  refine ⟨⟨slots,a,?_,?_⟩⟩
  · have he : a '' (slots : Set ℕ) = (W : Set A) := by
      ext x
      constructor
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
        exact (ha v).symm ▸ v.property
      · intro hx
        let v : W := ⟨x,hx⟩
        exact ⟨pos v,Finset.mem_image_of_mem _ (Finset.mem_univ _),ha v⟩
    rwa [he]
  · intro j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    dsimp [pos]
    omega

theorem finiteType_of_inclusion {U : Type*} [CommRing U] {S A : Subring U}
    (h : S ≤ A) [Algebra.FiniteType ℤ S] (hf : (Subring.inclusion h).Finite) :
    Algebra.FiniteType ℤ A := by
  let := (Subring.inclusion h).toAlgebra
  let : Module.Finite S A := hf
  exact Algebra.FiniteType.trans (R := ℤ) (S := S) (A := A) inferInstance inferInstance

variable (p : ℕ) [Fact p.Prime]
local notation "Ω" => AlgebraicClosure (ZMod p)

theorem finite_marks {U ρ : Type*} [CommRing U] [Fintype ρ] {S A : Subring U}
    (j : S ≤ A) (hf : (Subring.inclusion j).Finite) (a : ρ → S)
    (hgen : Algebra.adjoin ℤ (Set.range a) = ⊤) (i : ℕ) :
    {v : A →+* Ω | ∀ l, v (Subring.inclusion j (a l)) ∈ seedValues p i}.Finite := by
  let hM := finite_points_with_generator_values a hgen (seedValues p i)
  apply (hM.biUnion (fun u _ => finite_point_lifts (Subring.inclusion j) hf u)).subset
  intro v hv
  exact Set.mem_iUnion.mpr ⟨v.comp (Subring.inclusion j),Set.mem_iUnion.mpr ⟨hv,rfl⟩⟩

def stageMarks {U ρ : Type*} [CommRing U] [Fintype ρ] {S A : Subring U}
    (j : S ≤ A) (hf : (Subring.inclusion j).Finite) (a : ρ → S)
    (hgen : Algebra.adjoin ℤ (Set.range a) = ⊤) (i : ℕ) : Finset (A →+* Ω) :=
  (finite_marks p j hf a hgen i).toFinset

/-- Numerical margins for finite projections and weighted separation, in integer form. K is the
old generator bound, P the old discrete endpoint pole, E the common old
coordinate-field degree, and R the largest previous m. -/
structure Weights (p i K H P E R extra : ℕ) where
  N : ℕ
  m : ℕ
  n : ℕ
  positive : 0 < N
  generator : 8*K ≤ N
  m_large : 8*(K+H+N+1) < m
  shallow : 16*N < m
  decreases : 16*N*R < m
  tame : ¬ p ∣ m
  n_large : m ≤ n
  slotBound : H < n
  residueBound : E*(i*(m+H)) < n
  extraBound : extra < n
  primeTotal : (m+n).Prime
  degreeChar : m+n ≠ p
  ramification : m*P < m+n
  loss : 2^(i+4)*m < m+n

theorem exists_weights (i K H P E R extra : ℕ) : Nonempty (Weights p i K H P E R extra) := by
  let N := 8*(K+1)
  obtain ⟨m,hm,htame,-⟩ := exists_pristine_pole_order (Fact.out : p.Prime)
    (8*(K+H+N+1) + 16*N + 16*N*R + 1) 0
  obtain ⟨M,hM,hprime⟩ := Nat.exists_infinite_primes
    (2*m + H + E*(i*(m+H)) + extra + p + m*P + 2^(i+4)*m + 1)
  let n := M-m
  have heq : m+n = M := by dsimp [n]; omega
  refine ⟨⟨N,m,n,by dsimp [N]; omega, by dsimp [N]; omega,
    by omega,by omega,by omega,htame,?_,?_,?_,?_,heq ▸ hprime,?_,?_,?_⟩⟩ <;> dsimp [n] <;> omega

omit [Fact p.Prime] in
/-- Combine the mixed Newton side, selected by its successive exponent
bounds, with the explicit numerical requirements of a protected round.
The second lower bound is computed after the first exponent is fixed. -/
theorem exists_weights_with (i K H P E R extra N : ℕ) (hN : 0 < N) (hK : 8*K ≤ N)
    (Good : ℕ → ℕ → Prop)
    (available : ∀ firstMin : ℕ, ∃ m, firstMin < m ∧ ∀ secondMin loss : ℕ,
      ∃ n, secondMin < n ∧ loss*m < m+n ∧ (¬ p ∣ m) ∧
        (m+n).Prime ∧ m+n ≠ p ∧ Good m n) :
    ∃ W : Weights p i K H P E R extra, W.N = N ∧ Good W.m W.n := by
  obtain ⟨m,hm,next⟩ := available (8*(K+H+N+1)+16*N+16*N*R)
  obtain ⟨n,hn,hloss,ht,hprime,hchar,hgood⟩ :=
    next (m+H+E*(i*(m+H))+extra+m*P) (2^(i+4))
  exact ⟨⟨N,m,n,hN,hK,by omega,by omega,by omega,ht,by omega,by omega,by omega,
    by omega,hprime,hchar,by omega,hloss⟩,rfl,hgood⟩

/-- The mathematical data from a completed round, indexed only by time. -/
structure Past (L : Type*) where
  θ : L
  c : L
  N : ℕ
  m : ℕ

/-- Extend a finite history to a lookup on natural numbers for the
transverse-exclusion formula. Values strictly beyond the current index are
irrelevant to that formula. -/
def lookup {β : Type*} {i : ℕ} (v : Fin i → β) (next : β) (j : ℕ) : β :=
  if h : j < i then v ⟨j,h⟩ else next

@[simp] theorem lookup_old {β : Type*} {i : ℕ} (v : Fin i → β) (next : β) (j : Fin i) :
    lookup v next j = v j := by simp [lookup,j.isLt]

@[simp] theorem lookup_new {β : Type*} {i : ℕ} (v : Fin i → β) (next : β) :
    lookup v next i = next := by simp [lookup]

variable {L : Type*} [Field L]

theorem finite_exclusions {i : ℕ} (s : ℕ) (v : Fin i → Past L) (θ : L) (N : ℕ)
    (hi : Function.Injective (fun l => (v l).θ)) (hN : ∀ l, 0 < (v l).N) :
    (excludedTransverseValues (s := s) (lookup (fun l => (v l).θ) θ)
      (lookup (fun l => (v l).N) N) (lookup (fun l => (v l).c) 0) i).Finite := by
  apply finite_excludedTransverseValues
  · intro a ha b hb he
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    exact congrArg Fin.val (hi (a₁ := ⟨a,ha'⟩) (a₂ := ⟨b,hb'⟩) (by simpa [lookup,ha',hb'] using he))
  · intro j hj
    simpa [lookup,hj] using hN ⟨j,hj⟩

/-- The excluded parameter set uses precisely the past c values, and the
past and current θ and N values. This permits applying each recorded
avoidance certificate to the eventually constructed sequence. -/
theorem exclusions_congr {s i : ℕ} {θ θ' c c' : ℕ → L} {N N' : ℕ → ℕ}
    (hθ : ∀ j ≤ i, θ j = θ' j) (hN : ∀ j ≤ i, N j = N' j)
    (hc : ∀ j < i, c j = c' j) :
    excludedTransverseValues (s := s) θ N c i = excludedTransverseValues (s := s) θ' N' c' i := by
  unfold excludedTransverseValues
  congr 1
  funext a
  rw [hθ i le_rfl,hN i le_rfl]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  apply forall_congr'
  intro l
  rw [hθ _ (a l).isLt.le,hN _ (a l).isLt.le,hc _ (a l).isLt]

end HereditaryAtomicity.PrimeCounterexample.MixedRoundPreparation
