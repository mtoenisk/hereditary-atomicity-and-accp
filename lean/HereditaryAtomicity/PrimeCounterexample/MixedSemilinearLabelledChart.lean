import HereditaryAtomicity.PrimeCounterexample.MixedLabelledRootAlgebra
import HereditaryAtomicity.PrimeCounterexample.MixedFiniteFieldTwist

/-! # Semilinear action on a simultaneous ordered-root algebra -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSemilinearLabelledChart

open Polynomial MixedLabelledRootAlgebra
open scoped Polynomial

variable {K R J : Type*} [CommRing K] [CommRing R] [Algebra K R] (P : J → R[X])

/-- An individual geometric sheet, with its factor index. -/
abbrev Sheet := Σ j, Fin (P j).natDegree

def root (s : Sheet P) : Chart P := coord P ⟨s.1, .inl s.2⟩

theorem eval_root (s : Sheet P) : aeval (root P s) (P s.1) = 0 := by
  obtain ⟨j, i⟩ := s
  have h := congrArg (includeFactor P j) (MixedOrderedRootAlgebra.aeval_root (P j) i)
  simpa only [← Polynomial.aeval_algHom_apply, map_zero, includeFactor_coord, root] using h

theorem unit_diff (j : J) (a b : Fin (P j).natDegree) (hne : a ≠ b) :
    IsUnit (root P ⟨j,a⟩ - root P ⟨j,b⟩) := by
  have h := IsUnit.of_mul_eq_one _ (MixedOrderedRootAlgebra.difference_mul_inv (P j) ⟨(a,b), hne⟩)
  simpa only [map_sub, includeFactor_coord, root] using h.map (includeFactor P j)

variable {B : Type*} [CommRing B]

/-- The total chart admits arbitrary specializations of its coefficient ring. -/
def liftAt (c : R →+* B) (x : Sheet P → B) (hr : ∀ s, (P s.1).eval₂ c (x s) = 0)
    (hu : ∀ j a b, a ≠ b → IsUnit (x ⟨j,a⟩ - x ⟨j,b⟩)) : Chart P →+* B :=
  let : Algebra R B := c.toAlgebra
  (lift P fun j => MixedOrderedRootAlgebra.liftUnits (fun a => x ⟨j,a⟩)
    (fun a => hr ⟨j,a⟩) (fun u => hu j u.val.1 u.val.2 u.property)).toRingHom

theorem liftAt_base (c : R →+* B) (x : Sheet P → B) (hr hu) (t : R) :
    liftAt P c x hr hu (algebraMap R (Chart P) t) = c t := by
  let : Algebra R B := c.toAlgebra
  exact AlgHom.commutes _ _

theorem liftAt_root (c : R →+* B) (x : Sheet P → B) (hr hu) (s : Sheet P) :
    liftAt P c x hr hu (root P s) = x s := by
  let : Algebra R B := c.toAlgebra
  obtain ⟨j,a⟩ := s
  simp [liftAt, root]
  apply MixedOrderedRootAlgebra.liftUnits_root

theorem total_ext {f g : Chart P →+* B} (hc : ∀ a, f (algebraMap R (Chart P) a) =
    g (algebraMap R (Chart P) a)) (hx : ∀ s, f (root P s) = g (root P s)) : f = g := by
  let : Algebra R B := (f.comp (algebraMap R (Chart P))).toAlgebra
  let f' : Chart P →ₐ[R] B := { f with commutes' := fun _ => rfl }
  let g' : Chart P →ₐ[R] B := { g with commutes' := fun a => (hc a).symm }
  suffices he : f' = g' from congrArg AlgHom.toRingHom he
  apply point_ext
  intro j
  apply MixedOrderedRootAlgebra.point_ext
  intro i
  change f (includeFactor P j _) = g (includeFactor P j _)
  rw [includeFactor_coord]
  exact hx ⟨j,i⟩

variable {P}

/-- The coefficient action permutes the conjugate factors and bijectively
renumbers the sheets over each of them. -/
structure Transport (P : J → R[X]) (φ : R ≃ₐ[K] R) where
  label : J → J
  sheet : ∀ j, Fin (P j).natDegree ↪ Fin (P (label j)).natDegree
  factor : ∀ j, (P j).map φ.toRingHom = P (label j)

namespace Transport

variable {φ : R ≃ₐ[K] R} (T : Transport P φ)

def nextSheet (s : Sheet P) : Sheet P := ⟨T.label s.1, T.sheet s.1 s.2⟩

def ringHom : Chart P →+* Chart P :=
  liftAt P ((algebraMap R (Chart P)).comp φ.toRingHom) (root P ∘ T.nextSheet)
    (fun s => by
      change (P s.1).eval₂ ((algebraMap R (Chart P)).comp φ.toRingHom) (root P (T.nextSheet s)) = 0
      rw [← eval₂_map, T.factor]
      exact eval_root P (T.nextSheet s))
    (fun j a b hab => unit_diff P _ _ _ ((T.sheet j).injective.ne hab))

theorem ringHom_base (t : R) : T.ringHom (algebraMap R (Chart P) t) =
    algebraMap R (Chart P) (φ t) := liftAt_base _ _ _ _ _ _

theorem ringHom_root (s : Sheet P) : T.ringHom (root P s) = root P (T.nextSheet s) :=
  liftAt_root _ _ _ _ _ _

variable [kchart : Algebra K (Chart P)]
    [tower : @IsScalarTower K R (Chart P) (Algebra.toSMul)
      (inferInstance : Algebra R (Chart P)).toSMul kchart.toSMul]

include tower in
def endomorphism : Chart P →ₐ[K] Chart P where
  __ := T.ringHom
  commutes' t := by
    change T.ringHom ((algebraMap K (Chart P)) t) = (algebraMap K (Chart P)) t
    have h := @IsScalarTower.algebraMap_apply K R (Chart P) _ _ _ _ _ _ tower t
    rw [h, ringHom_base, φ.commutes]

theorem endomorphism_period {n : ℕ} (hc : φ ^ n = 1)
    (hs : T.nextSheet^[n] = id) : T.endomorphism ^ n = 1 := by
  apply AlgHom.coe_ringHom_injective
  apply total_ext
  · intro a
    have comm : Function.Semiconj (algebraMap R (Chart P)) φ T.endomorphism :=
      fun t => (T.ringHom_base t).symm
    have h := comm.iterate_right n a
    rw [← AlgEquiv.coe_pow, hc] at h
    change (T.endomorphism ^ n) ((algebraMap R (Chart P)) a) = (algebraMap R (Chart P)) a
    rw [AlgHom.coe_pow]
    exact h.symm
  · intro s
    have comm : Function.Semiconj (root P) T.nextSheet T.endomorphism :=
      fun z => (T.ringHom_root z).symm
    have h := comm.iterate_right n s
    rw [hs] at h
    change (T.endomorphism ^ n) (root P s) = root P s
    rw [AlgHom.coe_pow]
    exact h.symm

/-- A periodic coefficient/sheet transport defines an actual chart automorphism. -/
def automorphism (n : ℕ) (hc : φ ^ (n+1) = 1) (hs : T.nextSheet^[n+1] = id) :
    Chart P ≃ₐ[K] Chart P :=
  AlgEquiv.ofAlgHom T.endomorphism (T.endomorphism ^ n)
    (by change T.endomorphism * T.endomorphism ^ n = 1
        rw [← pow_succ', T.endomorphism_period hc hs])
    (by change T.endomorphism ^ n * T.endomorphism = 1
        rw [← pow_succ, T.endomorphism_period hc hs])

def periodicEquiv {M : ℕ} (hM : 0 < M) (hc : φ ^ M = 1) (hs : T.nextSheet^[M] = id) :
    Chart P ≃ₐ[K] Chart P :=
  T.automorphism (M-1) (by rwa [Nat.sub_add_cancel hM]) (by rwa [Nat.sub_add_cancel hM])

theorem periodicEquiv_pow {M : ℕ} (hM : 0 < M) (hc : φ ^ M = 1) (hs : T.nextSheet^[M] = id) :
    T.periodicEquiv hM hc hs ^ M = 1 := by
  ext x
  change (T.periodicEquiv hM hc hs ^ M) x = x
  rw [AlgEquiv.coe_pow]
  have h := DFunLike.congr_fun (T.endomorphism_period hc hs) x
  rw [AlgHom.coe_pow] at h
  exact h

end Transport
end HereditaryAtomicity.PrimeCounterexample.MixedSemilinearLabelledChart
