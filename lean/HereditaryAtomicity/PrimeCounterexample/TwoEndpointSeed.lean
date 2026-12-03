import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSteps
import HereditaryAtomicity.PrimeCounterexample.MixedSeedOrdinary
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion

/-! # The two protected divisors and the first ordinary round on a polynomial seed -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

open Polynomial MixedGeometricSeed OrdinaryPresentation
open scoped Polynomial TensorProduct

variable {k l : Type*} [Field k] [Field l] (s : ℕ) (c : k →+* l)

/-- The seed ideals are prime in the embedded arithmetic ring. Their fibres
are the transverse affine spaces even when the common overfield is larger. -/
theorem seed_endpoint_prime (b : Bool) :
    (Ideal.span {(seed s c).endpoint b}).IsPrime := by
  let a : k := if b then 1 else 0
  let E := seedEquiv (Fin (s+1)) c
  let I : Ideal (Seed (k := k) s) := Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a}
  let : I.IsPrime := fibre_prime s a
  have h := Ideal.map_isPrime_of_equiv E (I := I)
  change (Ideal.span {(E (MvPolynomial.X 0 - MvPolynomial.C a))}).IsPrime
  simpa only [I,Ideal.map_span,Set.image_singleton] using h

/-- The two translated coordinates are nonzero and their zero fibres have
geometric points over any chosen extension of the seed constants. -/
theorem seed_endpoint_point {F : Type*} [Field F] (d : k →+* F) (b : Bool) :
    (seed s c).endpoint b ≠ 0 ∧ ∃ P : (seed s c).ring →+* F, P ((seed s c).endpoint b) = 0 := by
  let a : k := if b then 1 else 0
  let E := seedEquiv (Fin (s+1)) c
  let v := MvPolynomial.X (0 : Fin (s+1)) - MvPolynomial.C a
  change E v ≠ 0 ∧ ∃ P : (seed s c).ring →+* F, P (E v) = 0
  have hd : v.totalDegree = 1 := by
    dsimp only [v]
    rw [sub_eq_add_neg,← map_neg,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact MvPolynomial.totalDegree_X _
    · simp
  refine ⟨(map_ne_zero_iff E E.injective).mpr (fun h => by simp [h] at hd),?_⟩
  let ev := MvPolynomial.eval₂Hom d (fun _ : Fin (s+1) => d a)
  refine ⟨ev.comp E.symm.toRingHom,?_⟩
  change ev (E.symm (E v)) = 0
  rw [E.symm_apply_apply]
  simp [ev,v]

private theorem ordinary_at_endpoint {Ω F C : Type*} [Field Ω] [Field F] [IsAlgClosed F] [CommRing C]
    (A : Stage Ω) (b : Bool) (i : A.ring →+* C) (hinj : Function.Injective i) (hint : i.IsIntegral)
    (e w : C) (he : i (A.endpoint b) = e) (G : C[X]) {m n : ℕ} (hm : 0 < m) (hG : G.natDegree < n)
    (g : Ring e w G m n →+* Ω) (hg : Function.Injective g)
    (hgi : (g.comp (algebraMap C _)).comp i = A.ring.subtype) :
    Ordinary F A (Stage.image g (fun c => if c = b then endpoint e w G m n
      else algebraMap C _ (i (A.endpoint c))) (ratio e w G m n)) b := by
  subst e
  exact ordinary_image A b i hinj hint w G hm hG g hg hgi

/-- Choose arbitrarily large admissible exponents and perform the ordinary step
on either initial endpoint as a literal extension in the common ambient field. -/
theorem exists_first_ordinary (p : ℕ) (hp : p.Prime) (H : ℕ) (b : Bool)
    (w : Seed (k := k) s) (G : (Seed (k := k) s)[X]) (F : Type*) [Field F] [IsAlgClosed F] :
    ∃ (m n : ℕ) (T : Stage (Ambient (Fin (s+1)) l)), H < m ∧ H < n ∧ ¬p ∣ m ∧
      p ≠ m+n ∧ (m+n).Prime ∧ Ordinary F (seed s c) T b ∧
      ∃ g : Ring (MvPolynomial.X 0 - MvPolynomial.C (if b then (1 : k) else 0)) w G m n →+*
        Ambient (Fin (s+1)) l, Function.Injective g ∧ g.range = T.ring ∧
        g (endpoint _ w G m n) = T.endpoint b ∧ g (ratio _ w G m n) = T.ratio := by
  let a : k := if b then 1 else 0
  let A := seed s c
  let E := seedEquiv (Fin (s+1)) c
  let i : A.ring →+* Seed (k := k) s := E.symm.toRingHom
  let e : Seed (k := k) s := MvPolynomial.X 0 - MvPolynomial.C a
  have he : i (A.endpoint b) = e := E.symm_apply_apply e
  obtain ⟨m,n,hm,hn,hpm,hp',hM,hG,hdeg⟩ := exists_ordinary_exponents hp H w G
  obtain ⟨g,hg,hgi,-⟩ := ordinary_embedding c (0 : Fin (s+1)) a w G (by omega : 0 < m) hG hM hdeg
  let U := Ring e w G m n
  let j := algebraMap (Seed (k := k) s) U
  have hcomm : (g.comp j).comp i = A.ring.subtype := by
    ext z
    exact (RingHom.congr_fun hgi (i z)).trans (congrArg Subtype.val (E.apply_symm_apply z))
  have hstep := ordinary_at_endpoint (F := F) A b i E.symm.injective
    (i.isIntegral_of_surjective E.symm.surjective) e w he G (by omega : 0 < m) hG g hg hcomm
  let T := Stage.image g (fun d => if d = b then endpoint e w G m n else j (i (A.endpoint d))) (ratio e w G m n)
  refine ⟨m,n,T,hm,hn,hpm,hp',hM,hstep,g,hg,rfl,?_,rfl⟩
  change g _ = g (if b = b then _ else _)
  rw [ite_eq_left rfl]

/-- A factor of either protected seed remains radical at any flat stage.
Only the residue fibre at the generic point of that particular seed divisor
needs to be reduced. -/
theorem endpoint_radical_of_protected_fibre {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.Flat A B] (e : A) (v : B) [hP : (Ideal.span {e}).IsPrime]
    [IsReduced ((Ideal.span {e}).ResidueField ⊗[A] B)] (he : algebraMap A B e ≠ 0)
    (hdiv : v ∣ algebraMap A B e) : IsRadical v := by
  have h := IdealEndpointUnion.map_prime_isRadical_of_reduced_generic_fibre (B := B) (Ideal.span {e})
  rw [Ideal.map_span, Set.image_singleton, ← isRadical_iff_span_singleton] at h
  exact h.of_dvd he hdiv

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower
