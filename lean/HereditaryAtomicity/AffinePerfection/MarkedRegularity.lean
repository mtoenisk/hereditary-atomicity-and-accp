import HereditaryAtomicity.AffinePerfection.QuotientTangents
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Regularity at the marked intersections

The affine cotangent space at a closed point agrees with the cotangent space
of its local ring. At a rational point their dimensions over the ground field
and the residue field coincide. Independent differentials and Krull's height
theorem then give a regular local ring on the actual complete intersection.
Adding a transverse boundary equation gives a regular section of codimension
one there, as required for the marked intersections.
-/

open Module IsLocalRing

namespace HereditaryAtomicity.AffinePerfection

/-- The cotangent space of a closed point is unchanged on passage to its local ring. -/
noncomputable def localCotangentEquiv {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (M : Ideal A) [M.IsMaximal] (B : Type*) [CommRing B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] [IsLocalization.AtPrime B M] [IsLocalRing B] :
    M.Cotangent ≃ₗ[k] CotangentSpace B := by
  have hle : M ≤ (maximalIdeal B).comap (algebraMap A B) :=
    (IsLocalization.AtPrime.under_maximalIdeal B M).symm.le
  let C := Ideal.mapCotangent M (maximalIdeal B) (IsScalarTower.toAlgHom k A B) hle
  apply LinearEquiv.ofBijective C
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨z, rfl⟩ := M.toCotangent_surjective z
    change (maximalIdeal B).toCotangent ⟨algebraMap A B z, _⟩ = 0 at hz
    have H := ((maximalIdeal B).toCotangent_eq_zero _).mp hz
    change (z : A) ∈ (maximalIdeal B ^ 2).under A at H
    rw [IsLocalization.AtPrime.under_maximalIdeal_pow M B] at H
    exact (M.toCotangent_eq_zero z).mpr H
  · intro z
    obtain ⟨z, rfl⟩ := (maximalIdeal B).toCotangent_surjective z
    let E := IsLocalization.AtPrime.equivQuotMaximalIdealPow M B 2
    obtain ⟨a, ha⟩ := E.surjective (Ideal.Quotient.mk (maximalIdeal B ^ 2) z)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk (maximalIdeal B ^ 2) (algebraMap A B a) = _ at ha
    have ha₂ := Ideal.Quotient.eq.mp ha
    have ha' := (maximalIdeal B).add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) ha₂) z.property
    rw [sub_add_cancel] at ha'
    change a ∈ (maximalIdeal B).under A at ha'
    rw [IsLocalization.AtPrime.under_maximalIdeal B M] at ha'
    refine ⟨M.toCotangent ⟨a, ha'⟩, ?_⟩
    exact ((maximalIdeal B).toCotangent_eq).mpr ha₂

/-- The embedding dimension of the local ring at a rational point is the
dimension over the ground field of its affine cotangent space. -/
theorem local_spanFinrank_eq_of_rational_point {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [IsNoetherianRing A] (M : Ideal A) [M.IsMaximal]
    (hrat : Function.Surjective (algebraMap k (A ⧸ M)))
    (B : Type*) [CommRing B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] [IsLocalization.AtPrime B M] [IsLocalRing B] :
    (maximalIdeal B).spanFinrank = finrank k M.Cotangent := by
  let : IsNoetherianRing B := IsLocalization.isNoetherianRing M.primeCompl B inferInstance
  have hs : Function.Surjective (algebraMap k (ResidueField B)) := by
    intro t
    obtain ⟨u, hu⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdeal M B).surjective t
    obtain ⟨a, rfl⟩ := hrat u
    refine ⟨a, ?_⟩
    change Ideal.Quotient.mk _ (algebraMap A B (algebraMap k A a)) = t at hu
    rwa [← IsScalarTower.algebraMap_apply k A B] at hu
  let : IsScalarTower k (ResidueField B) (CotangentSpace B) := IsScalarTower.of_algebraMap_smul <|
    fun c z => by
      rw [IsScalarTower.algebraMap_apply k B (ResidueField B),
        IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  have h1 : finrank k (ResidueField B) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨(algebraMap k _).injective, hs⟩
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    (localCotangentEquiv (k := k) M B).finrank_eq]
  simpa only [h1, one_mul] using Module.finrank_mul_finrank k (ResidueField B) (CotangentSpace B)

/-- A slice cut out by `c` equations through a marked prime is regular there
if its embedding dimension is at most `r` and the ambient height is at least
`r + c`. The quotient prime then has height exactly `r`. -/
theorem regularLocalRing_slice_of_spanFinrank_le {A : Type*} [CommRing A] [IsNoetherianRing A]
    (M : Ideal A) [M.IsPrime] {c r : ℕ} (f : Fin c → A) (hf : ∀ i, f i ∈ M)
    (m : Ideal (A ⧸ Ideal.span (Set.range f))) [m.IsPrime]
    (hm : M.map (Ideal.Quotient.mk (Ideal.span (Set.range f))) = m)
    (hambient : (r + c : ℕ) ≤ M.height)
    (hmarked : (maximalIdeal (Localization.AtPrime m)).spanFinrank ≤ r) :
    IsRegularLocalRing (Localization.AtPrime m) ∧ m.height = r := by
  let I := Ideal.span (Set.range f)
  have hI : I ≤ M := Ideal.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hf i
  have hc : I.spanFinrank ≤ c := by
    apply (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)).trans
    simpa using (Set.ncard_image_le (s := Set.univ) (f := f))
  have hheight := Ideal.height_le_height_add_spanFinrank_of_le hI
  change M.height ≤ (M.map (Ideal.Quotient.mk (Ideal.span (Set.range f)))).height + I.spanFinrank at hheight
  rw [hm] at hheight
  have hr : (r : ℕ∞) ≤ m.height := by
    apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top c)).mp
    calc
      (r : ℕ∞) + c ≤ M.height := by simpa using hambient
      _ ≤ m.height + I.spanFinrank := hheight
      _ ≤ m.height + c := by gcongr
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
  have hreg : IsRegularLocalRing (Localization.AtPrime m) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hdim]
    have hle : ((maximalIdeal (Localization.AtPrime m)).spanFinrank : ℕ∞) ≤ r := by
      exact_mod_cast hmarked
    exact WithBot.coe_le_coe.mpr (hle.trans hr)
  refine ⟨hreg, le_antisymm ?_ hr⟩
  apply WithBot.coe_le_coe.mp
  rw [← hdim, ← hreg.spanFinrank_maximalIdeal]
  exact_mod_cast hmarked

/-- The given rational point factors through the common zero scheme of the equations. -/
noncomputable def markedQuotientPoint {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    (x : A →ₐ[k] k) (f : ι → A) (hf : ∀ i, f i ∈ RingHom.ker x.toRingHom) :
    (A ⧸ Ideal.span (Set.range f)) →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ x (show Ideal.span (Set.range f) ≤ RingHom.ker x.toRingHom from
    Ideal.span_le.mpr fun _ ⟨i, h⟩ => h ▸ hf i)

local instance rationalPointKernel_isMaximal {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (x : A →ₐ[k] k) : (RingHom.ker x.toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun t => ⟨algebraMap k A t, x.commutes t⟩

/-- The local ring of an affine algebra at a specified rational point. -/
abbrev affinePointLocalRing {k A : Type*} [Field k] [CommRing A] [Algebra k A] (x : A →ₐ[k] k) :=
  Localization.AtPrime (RingHom.ker x.toRingHom)

private theorem surjective_quotient_of_point {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (x : A →ₐ[k] k) : Function.Surjective (algebraMap k (A ⧸ RingHom.ker x.toRingHom)) := by
  intro t
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨x a, Ideal.Quotient.eq.mpr ?_⟩
  change x (algebraMap k A (x a) - a) = 0
  simp

/-- At a regular rational point the dimension of the actual local ring equals
the dimension of its affine tangent space over the ground field. -/
theorem ringKrullDim_affinePointLocalRing_eq_tangent
    {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (x : A →ₐ[k] k) [IsRegularLocalRing (affinePointLocalRing x)] :
    ringKrullDim (affinePointLocalRing x) = finrank k (Dual k (RingHom.ker x.toRingHom).Cotangent) := by
  let M := RingHom.ker x.toRingHom
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let : FiniteDimensional k M.Cotangent := finiteDimensional_cotangent_of_maximal M
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, Subspace.dual_finrank_eq,
    local_spanFinrank_eq_of_rational_point M (surjective_quotient_of_point x)]

/-- Independent differential equations through a regular rational point cut
out a regular local ring of the predicted dimension on their actual common
zero scheme. The ambient ring may be singular away from the marked point. -/
theorem regularLocalRing_of_independent_tangent_equations
    {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {c : ℕ}
    (x : A →ₐ[k] k) [IsRegularLocalRing (affinePointLocalRing x)]
    (f : Fin c → A) (hf : ∀ i, f i ∈ RingHom.ker x.toRingHom)
    (Q : Dual k (RingHom.ker x.toRingHom).Cotangent →ₗ[k] (Fin c → k))
    (hQ : Function.Surjective Q)
    (hjets : ∀ i δ, δ ((RingHom.ker x.toRingHom).toCotangent ⟨f i, hf i⟩) = Q δ i) :
    IsRegularLocalRing (affinePointLocalRing (markedQuotientPoint x f hf)) ∧
      (RingHom.ker (markedQuotientPoint x f hf).toRingHom).height = finrank k Q.ker := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let M := RingHom.ker x.toRingHom
  let y := markedQuotientPoint x f hf
  let m := RingHom.ker y.toRingHom
  let : M.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun t =>
    ⟨algebraMap k A t, x.commutes t⟩
  let : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun t =>
    ⟨algebraMap k _ t, y.commutes t⟩
  let : FiniteDimensional k M.Cotangent := finiteDimensional_cotangent_of_maximal M
  let : FiniteDimensional k m.Cotangent := finiteDimensional_cotangent_of_maximal m
  have hm : M.map (Ideal.Quotient.mk (Ideal.span (Set.range f))) = m :=
    (Ideal.ker_quotient_lift x.toRingHom _).symm
  have hdim := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hQ, finrank_top, Module.finrank_pi, Fintype.card_fin,
    Subspace.dual_finrank_eq] at hdim
  have hamb := IsRegularLocalRing.spanFinrank_maximalIdeal (R := Localization.AtPrime M)
  rw [local_spanFinrank_eq_of_rational_point M (surjective_quotient_of_point x),
    IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M)] at hamb
  have hs : (finrank k M.Cotangent : ℕ∞) = M.height := WithBot.coe_injective hamb
  apply regularLocalRing_slice_of_spanFinrank_le M f hf m hm
  · rw [add_comm, hdim]
    exact hs.le
  · rw [local_spanFinrank_eq_of_rational_point m (surjective_quotient_of_point y),
      ← Subspace.dual_finrank_eq (K := k) (V := m.Cotangent), ← hm]
    exact (finrank_closedTangent_eq_ker x f hf Q hjets).le

/-- Appending a boundary differential which is surjective on the section
tangent plane gives a full independent tuple of equations. -/
private theorem surjective_append_boundary {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c : ℕ} (Q : V →ₗ[k] (Fin c → k)) (b : V →ₗ[k] k) (hQ : Function.Surjective Q)
    (hb : Function.Surjective (b.domRestrict Q.ker)) :
    Function.Surjective (LinearMap.pi (Fin.snoc (α := fun _ => V →ₗ[k] k)
      (fun i => (LinearMap.proj i).comp Q) b)) := by
  intro z
  obtain ⟨v, hv⟩ := hQ (Fin.init z)
  obtain ⟨u, hu⟩ := hb (z (Fin.last c) - b v)
  change b (u : V) = _ at hu
  refine ⟨v + u, funext fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    simp only [LinearMap.pi_apply, Fin.snoc_last, map_add, hu, add_sub_cancel]
  | cast i =>
    simp only [LinearMap.pi_apply, Fin.snoc_castSucc, LinearMap.comp_apply,
      map_add, show Q (u : V) = 0 from u.property, Pi.zero_apply, add_zero, LinearMap.proj_apply, hv]
    rfl

/-- A transverse local boundary equation cuts the actual regular marked
intersection in a regular scheme of codimension one at the marked point. -/
theorem regularLocalRing_of_transverse_boundary_equation
    {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {c : ℕ}
    (x : A →ₐ[k] k) [IsRegularLocalRing (affinePointLocalRing x)]
    (f : Fin c → A) (hf : ∀ i, f i ∈ RingHom.ker x.toRingHom)
    (Q : Dual k (RingHom.ker x.toRingHom).Cotangent →ₗ[k] (Fin c → k)) (hQ : Function.Surjective Q)
    (hjets : ∀ i δ, δ ((RingHom.ker x.toRingHom).toCotangent ⟨f i, hf i⟩) = Q δ i)
    (t : A) (ht : t ∈ RingHom.ker x.toRingHom)
    (b : Dual k (Dual k (RingHom.ker x.toRingHom).Cotangent))
    (hbt : ∀ δ, δ ((RingHom.ker x.toRingHom).toCotangent ⟨t, ht⟩) = b δ)
    (hb : Function.Surjective (b.domRestrict Q.ker)) :
    ∃ hg : ∀ i, Fin.snoc (α := fun _ => A) f t i ∈ RingHom.ker x.toRingHom,
      IsRegularLocalRing (affinePointLocalRing (markedQuotientPoint x f hf)) ∧
      IsRegularLocalRing (affinePointLocalRing (markedQuotientPoint x (Fin.snoc f t) hg)) ∧
      (RingHom.ker (markedQuotientPoint x (Fin.snoc f t) hg).toRingHom).height + 1 =
        (RingHom.ker (markedQuotientPoint x f hf).toRingHom).height := by
  let M := RingHom.ker x.toRingHom
  let : FiniteDimensional k M.Cotangent := finiteDimensional_cotangent_of_maximal M
  let rows : Fin c → Dual k M.Cotangent →ₗ[k] k := fun i => (LinearMap.proj i).comp Q
  let P := LinearMap.pi (Fin.snoc (α := fun _ => Dual k M.Cotangent →ₗ[k] k) rows b)
  have hP : Function.Surjective P := surjective_append_boundary Q b hQ hb
  have hg (i : Fin (c + 1)) : Fin.snoc (α := fun _ => A) f t i ∈ M := by
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using ht
    | cast i => simpa only [Fin.snoc_castSucc] using hf i
  have hdiff (i : Fin (c + 1)) (δ : Dual k M.Cotangent) :
      δ (M.toCotangent ⟨Fin.snoc (α := fun _ => A) f t i, hg i⟩) = P δ i := by
    induction i using Fin.lastCases with
    | last =>
      change _ = (Fin.snoc (α := fun _ => Dual k M.Cotangent →ₗ[k] k) rows b (Fin.last c)) δ
      rw [Fin.snoc_last (α := fun _ => Dual k M.Cotangent →ₗ[k] k) b rows]
      simpa only [Fin.snoc_last] using hbt δ
    | cast i =>
      change _ = (Fin.snoc (α := fun _ => Dual k M.Cotangent →ₗ[k] k) rows b i.castSucc) δ
      rw [Fin.snoc_castSucc (α := fun _ => Dual k M.Cotangent →ₗ[k] k) b rows i]
      simpa only [Fin.snoc_castSucc, rows, LinearMap.comp_apply, LinearMap.proj_apply, M]
        using hjets i δ
  obtain ⟨reg, height⟩ := regularLocalRing_of_independent_tangent_equations x f hf Q hQ hjets
  obtain ⟨reg', height'⟩ := regularLocalRing_of_independent_tangent_equations x (Fin.snoc f t) hg
    P hP hdiff
  refine ⟨hg, reg, reg', ?_⟩
  rw [height, height']
  have d := Q.finrank_range_add_finrank_ker
  have d' := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hQ, finrank_top, Module.finrank_pi, Fintype.card_fin] at d
  rw [LinearMap.range_eq_top.mpr hP, finrank_top, Module.finrank_pi, Fintype.card_fin] at d'
  change c + finrank k Q.ker = finrank k (Dual k M.Cotangent) at d
  exact_mod_cast (show finrank k P.ker + 1 = finrank k Q.ker by omega)

end HereditaryAtomicity.AffinePerfection
