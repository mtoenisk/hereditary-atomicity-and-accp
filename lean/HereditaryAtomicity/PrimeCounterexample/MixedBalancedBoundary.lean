import HereditaryAtomicity.PrimeCounterexample.MixedBalancedBranch
import HereditaryAtomicity.CharTwoCounterexample.InfinityTower

/-! # Uniqueness of the mixed boundary through a tower of normalizations -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedBalanced

open HereditaryAtomicity.CharTwoCounterexample

/-- A change of normalized field realization preserves uniqueness of
the full set of primes over the given boundary. -/
theorem subsingleton_primesOver_of_equiv {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (P : Ideal A) (e : B ≃ₐ[A] C)
    (h : (P.primesOver B).Subsingleton) : (P.primesOver C).Subsingleton := by
  have aux (q : Ideal C) (hq : q ∈ P.primesOver C) : q.comap e.toRingHom ∈ P.primesOver B := by
    let := hq.1
    let := hq.2
    refine ⟨Ideal.comap_isPrime _ _, ⟨?_⟩⟩
    ext a
    change a ∈ P ↔ e (algebraMap A B a) ∈ q
    rw [e.commutes]
    exact Ideal.mem_of_liesOver q P a
  intro a ha b hb
  exact (Ideal.comap_injective_of_surjective e.toRingHom e.surjective) (h (aux _ ha) (aux _ hb))

/-- Two successive unique prolongations give uniqueness over the
original prime, even with inseparable residue extensions. -/
theorem subsingleton_primesOver_tower {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (P : Ideal A) (q : P.primesOver B)
    (h₁ : ∀ r : P.primesOver B, r = q) (h₂ : (q.val.primesOver C).Subsingleton) :
    (P.primesOver C).Subsingleton := by
  have aux (r : Ideal C) (hr : r ∈ P.primesOver C) : r ∈ q.val.primesOver C := by
    let := hr.1
    let := hr.2
    have h := congrArg Subtype.val (h₁ ⟨r.under B, Ideal.comap_isPrime _ _, inferInstance⟩)
    exact ⟨hr.1, ⟨h.symm⟩⟩
  exact fun _ ha _ hb => h₂ (aux _ ha) (aux _ hb)

/-- The relative prime singled out in a chosen full-degree branch
also gives the unique prime in the intrinsic realization of that field. -/
theorem relative_unique_of_field_equiv {V K E L : Type*} [CommRing V] [Field K] [Field E] [Field L]
    [Algebra V K] [Algebra K E] [Algebra K L] (P : Ideal V) (F : E ≃ₐ[K] L)
    (h : letI := ((algebraMap K E).comp (algebraMap V K)).toAlgebra
      (P.primesOver (integralClosure V E)).Subsingleton) :
    letI := ((algebraMap K L).comp (algebraMap V K)).toAlgebra
    (P.primesOver (integralClosure V L)).Subsingleton := by
  let : Algebra V E := ((algebraMap K E).comp (algebraMap V K)).toAlgebra
  let : Algebra V L := ((algebraMap K L).comp (algebraMap V K)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := V) (S := K) (A := E) fun _ => rfl
  have := IsScalarTower.of_algebraMap_eq (R := V) (S := K) (A := L) fun _ => rfl
  exact subsingleton_primesOver_of_equiv P (F.restrictScalars V).mapIntegralClosure h

/-- Normalize the old boundary in the new field and contract along the
tower. This retains uniqueness in the normalization of the *original*
hyperplane DVR. -/
theorem absolute_unique_of_relative {V W L : Type*} [CommRing V] [CommRing W] [Field L]
    [Algebra V W] [Algebra W L] [Algebra V L] [IsScalarTower V W L] [Algebra.IsIntegral V W]
    (P : Ideal V) (q : P.primesOver W) (hq : ∀ t : P.primesOver W, t = q)
    (h : (q.val.primesOver (integralClosure W L)).Subsingleton) :
    (P.primesOver (integralClosure V L)).Subsingleton := by
  let X := integralClosure W L
  let : Algebra V X := (X.restrictScalars V).algebra
  have := IsScalarTower.of_algebraMap_eq (R := V) (S := W) (A := X) fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply V W L c)
  let e := Subalgebra.equivOfEq (X.restrictScalars V) (integralClosure V L)
    (InfinityTower.integralClosure_restrictScalars V W L)
  have h' : (P.primesOver X).Subsingleton := subsingleton_primesOver_tower (C := X) P q hq h
  exact subsingleton_primesOver_of_equiv P e h'

end HereditaryAtomicity.PrimeCounterexample.MixedBalanced
