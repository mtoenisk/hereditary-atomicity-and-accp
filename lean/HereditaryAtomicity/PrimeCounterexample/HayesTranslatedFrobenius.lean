import HereditaryAtomicity.PrimeCounterexample.HayesTranslatedPoints
import HereditaryAtomicity.PrimeCounterexample.HayesDeckCoordinates
import HereditaryAtomicity.PrimeCounterexample.HayesDeckAction

namespace HereditaryAtomicity.PrimeCounterexample

/-- Coefficient change commutes with the normalization of both chain vectors. -/
theorem hayesNormalizedCoordinates_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (l r : ℕ) (h : HayesClassGroup K l r) :
    hayesNormalizedCoordinates L l r (hayesClassMap φ l r h) =
      (Units.map φ.toMonoidHom (hayesNormalizedCoordinates K l r h).1,
        φ ∘ (hayesNormalizedCoordinates K l r h).2.1,
        φ ∘ (hayesNormalizedCoordinates K l r h).2.2) := by
  let b := hayesClassMap φ l r h
  change ((hayesClassCoordinates L l r b).2.1, (hayesClassCoordinates L l r b).1,
    fun i => ((hayesClassCoordinates L l r b).2.1 : L)⁻¹ * (hayesClassCoordinates L l r b).2.2 i) = _
  rw [show hayesClassCoordinates L l r b = _ from hayesClassCoordinates_map φ l r h]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change (φ ((hayesClassCoordinates K l r h).2.1 : K))⁻¹ * φ ((hayesClassCoordinates K l r h).2.2 i) =
    φ (((hayesClassCoordinates K l r h).2.1 : K)⁻¹ * (hayesClassCoordinates K l r h).2.2 i)
  rw [_root_.map_mul, map_inv₀]

private theorem sigmaSubtype_ext {α β : Type*} {P : α → β → Prop}
    {s t : (i : α) × {x : β // P i x}} (hi : s.1 = t.1) (hx : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨i, x⟩
  rcases t with ⟨j, y⟩
  change i = j at hi
  subst j
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hx))

/-- Normalized coefficients inject each translated Lang incidence fibre into the
corresponding Frobenius-fixed locus of the affine curve. -/
theorem hayesTranslatedLangPointCount_le_deck_fixed (k F : Type*) [Field k] [Fintype k]
    [Field F] [Fintype F] [Algebra k F] {N : ℕ} (hcard : Fintype.card F = Fintype.card k ^ N)
    (l r : ℕ) (a : Additive (HayesClassGroup k l r)) :
    let Z := {z : HayesArtinSchreierPoints (AlgebraicClosure F) (Fintype.card k) l r //
      hayesArtinSchreierPointsMap (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)).toRingHom z =
        hayesDeckPoint (k := k) a.toMul z}
    Finite Z → hayesTranslatedLangPointCount k F N l r a ≤ Nat.card Z := by
  classical
  intro Z hfin
  let Ω := AlgebraicClosure F
  let q := Fintype.card k
  let φ := (FiniteField.frobeniusAlgHom k Ω).toRingHom
  let ψ := (FiniteField.frobeniusAlgHom F Ω).toRingHom
  let σ := hayesClassMap φ l r
  let θ := hayesClassMap (algebraMap k Ω) l r
  let γ := Units.map (algebraMap F Ω).toMonoidHom
  let e := hayesNormalizedCoordinates Ω l r
  let A := HayesArtinSchreierPoints Ω q l r
  let I := (t : Fˣ) × {h : HayesClassGroup Ω l r // σ^[N] h = θ a.toMul * h ∧
    langHom σ h = hayesLinearPointClass l r (γ t)}
  have hpow : φ ^ N = ψ := by
    ext z
    change (fun y : Ω => y ^ Fintype.card k)^[N] z = z ^ Fintype.card F
    rw [pow_iterate, hcard]
  have criterion := hayesLinear_lang_iff_artinSchreier (Fintype.card_pos (α := k)).ne'
    φ (fun _ => rfl) l r
  have hc (s : I) := (criterion (γ s.1) (e s.2.val)).mp (by
    change langHom σ (e.symm (e s.2.val)) = _
    rw [e.symm_apply_apply]
    exact s.2.property.2)
  let z (s : I) : A := ⟨e s.2.val, by
    simpa only [Units.val_inv_eq_inv_val] using (hc s).2⟩
  let toPoint (s : I) : Z := ⟨z s, by
    apply Subtype.ext
    have h := congrArg e s.2.property.1
    change hayesNormalizedCoordinates Ω l r ((hayesClassMap φ l r)^[N] s.2.val) =
      hayesNormalizedCoordinates Ω l r ((hayesClassMap (algebraMap k Ω) l r a.toMul) * s.2.val) at h
    rw [iterate_hayesClassMap_apply, hpow, hayesNormalizedCoordinates_map,
      hayesNormalizedCoordinates_deck_mul] at h
    exact h⟩
  have inj : Function.Injective toPoint := by
    intro s t he
    have he' : e s.2.val = e t.2.val := congrArg (fun y : Z => y.val.val) he
    have ht : γ s.1 = γ t.1 :=
      (hc s).1.trans ((congrArg (fun b => hayesArtinSchreierBasePoint q b.1) he').trans (hc t).1.symm)
    exact sigmaSubtype_ext (Units.ext ((algebraMap F Ω).injective (congrArg Units.val ht)))
      (e.injective he')
  exact Nat.card_le_card_of_injective toPoint inj

end HereditaryAtomicity.PrimeCounterexample
