import HereditaryAtomicity.PrimeCounterexample.MixedSemilinearLabelledChart

/-! # Parameters and root coordinates of a point on the labelled chart -/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.MixedSemilinearLabelledChart

open Polynomial MixedLabelledRootAlgebra

variable {E R J Ω : Type*} [CommRing E] [CommRing R] [Algebra E R]
  [Field Ω] [Algebra E Ω] (P : J → R[X])
  [echart : Algebra E (Chart P)]
    [tower : @IsScalarTower E R (Chart P) (Algebra.toSMul)
      (inferInstance : Algebra R (Chart P)).toSMul echart.toSMul]

def parameterOf (f : Chart P →ₐ[E] Ω) : R →ₐ[E] Ω :=
  f.comp (IsScalarTower.toAlgHom E R (Chart P))

/-- Coordinates at a parameter are distinct roots of each assigned conjugate factor. -/
abbrev RootValues (c : R →ₐ[E] Ω) :=
  {x : Sheet P → Ω // (∀ s, (P s.1).eval₂ c.toRingHom (x s) = 0) ∧
    ∀ j, Function.Injective (fun a => x ⟨j,a⟩)}

private def ofValues (c : R →ₐ[E] Ω) (x : RootValues P c) : Chart P →ₐ[E] Ω where
  __ := liftAt P c.toRingHom x.val x.property.1 fun j _ _ h =>
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((x.property.2 j).ne h))
  commutes' t := by
    rw [IsScalarTower.algebraMap_apply E R (Chart P)]
    exact (liftAt_base P c.toRingHom x.val x.property.1 _ (algebraMap E R t)).trans (c.commutes t)

private theorem ofValues_base (c : R →ₐ[E] Ω) (x : RootValues P c) (t : R) :
    ofValues P c x (algebraMap R (Chart P) t) = c t :=
  liftAt_base P c.toRingHom x.val x.property.1 (fun j _ _ h =>
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((x.property.2 j).ne h))) t

private theorem ofValues_root (c : R →ₐ[E] Ω) (x : RootValues P c) (s : Sheet P) :
    ofValues P c x (root P s) = x.val s :=
  liftAt_root P c.toRingHom x.val x.property.1 (fun j _ _ h =>
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((x.property.2 j).ne h))) s

private def coordinates (f : Chart P →ₐ[E] Ω) : (c : R →ₐ[E] Ω) × RootValues P c :=
  ⟨parameterOf P f, ⟨fun s => f (root P s), fun s => by
    have h := congrArg f (eval_root P s)
    change f ((P s.1).eval₂ (algebraMap R (Chart P)) (root P s)) = _ at h
    change f.toRingHom ((P s.1).eval₂ (algebraMap R (Chart P)) (root P s)) = f.toRingHom 0 at h
    rw [hom_eval₂, map_zero] at h
    exact h,
    fun j a b h => by
      by_contra hab
      have hu := (unit_diff P j a b hab).map f
      change f (root P ⟨j,a⟩) = f (root P ⟨j,b⟩) at h
      rw [map_sub, h, sub_self] at hu
      exact not_isUnit_zero hu⟩⟩
def parameterRootEquiv : (Chart P →ₐ[E] Ω) ≃ (c : R →ₐ[E] Ω) × RootValues P c where
  toFun := coordinates P
  invFun z := ofValues P z.1 z.2
  left_inv f := by
    apply AlgHom.coe_ringHom_injective
    apply total_ext
    · intro t
      exact ofValues_base P (coordinates P f).1 (coordinates P f).2 t
    · intro s
      exact ofValues_root P (coordinates P f).1 (coordinates P f).2 s
  right_inv z := by
    obtain ⟨c,x⟩ := z
    have hc : parameterOf P (ofValues P c x) = c := AlgHom.ext (ofValues_base P c x)
    apply Sigma.ext hc
    apply (Subtype.heq_iff_coe_eq (by
      intro a
      change ((∀ s, (P s.1).eval₂ (parameterOf P (ofValues P c x)).toRingHom (a s) = 0) ∧ _) ↔ _
      rw [hc])).mpr
    funext s
    exact ofValues_root P c x s

/-- On a total chart the Frobenius condition is tested on all parameters
and on the root entries. The inverse differences are uniquely determined. -/
theorem equivariant_iff_values (f : Chart P →ₐ[E] Ω) (τ : Chart P →+* Chart P)
    (β : R →+* R) (s : Sheet P → Sheet P) (G : Ω →+* Ω)
    (hβ : ∀ t, τ (algebraMap R (Chart P) t) = algebraMap R (Chart P) (β t))
    (hs : ∀ a, τ (root P a) = root P (s a)) :
    (∀ a, f (τ a) = G (f a)) ↔
      (∀ t, parameterOf P f (β t) = G (parameterOf P f t)) ∧
      (∀ a, f (root P (s a)) = G (f (root P a))) := by
  constructor
  · intro h
    exact ⟨fun t => (congrArg f (hβ t)).symm.trans (h _),
      fun a => (congrArg f (hs a)).symm.trans (h _)⟩
  · rintro ⟨hb, ha⟩
    have hh : f.toRingHom.comp τ = G.comp f.toRingHom :=
      total_ext P (fun t => (congrArg f (hβ t)).trans (hb t))
        (fun a => (congrArg f (hs a)).trans (ha a))
    exact DFunLike.congr_fun hh

abbrev FrobeniusCoordinates (β : R →+* R) (s : Sheet P → Sheet P) (G : Ω →+* Ω) :=
  {z : (c : R →ₐ[E] Ω) × RootValues P c //
    (∀ t, z.1 (β t) = G (z.1 t)) ∧ (∀ a, z.2.val (s a) = G (z.2.val a))}

/-- Direct coefficient and sheet equations for the affine fixed-point locus. -/
def frobeniusCoordinatesEquiv (τ : Chart P →+* Chart P)
    (β : R →+* R) (s : Sheet P → Sheet P) (G : Ω →+* Ω)
    (hβ : ∀ t, τ (algebraMap R (Chart P) t) = algebraMap R (Chart P) (β t))
    (hs : ∀ a, τ (root P a) = root P (s a)) :
    {f : Chart P →ₐ[E] Ω // ∀ a, f (τ a) = G (f a)} ≃
      FrobeniusCoordinates (E := E) P β s G :=
  Equiv.subtypeEquiv (parameterRootEquiv P) fun f => equivariant_iff_values P f τ β s G hβ hs

end HereditaryAtomicity.PrimeCounterexample.MixedSemilinearLabelledChart
