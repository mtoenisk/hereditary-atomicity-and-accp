import HereditaryAtomicity.PrimeCounterexample.TwoEndpointSteps
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointBalancedRadical

/-!
# Radical ideals at an embedded balanced successor

The scheduler realizes the factor cover as the range of an injective ring map
into the common field. The inclusion from the previous stage carries every
radical ideal to a radical ideal in that range. The same factor presentation
also computes radical extension after changing the base.
-/

noncomputable section
open scoped TensorProduct
namespace HereditaryAtomicity.PrimeCounterexample.BalancedCover

open CharTwoCounterexample

private theorem radical_transport {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (i : R →+* S) (j : R →+* T) (e : S ≃+* T) (he : e.toRingHom.comp i = j)
    (I : Ideal R) (hI : (I.map i).IsRadical) : (I.map j).IsRadical := by
  rw [← he, ← Ideal.map_map]
  change ((I.map i).map (e : S →+* T)).IsRadical
  rw [Ideal.map_comap_of_equiv e]
  exact hI.comap _

private theorem radical_tensor_of_equiv {R S C D : Type*} [CommRing R] [CommRing S]
    [CommRing C] [CommRing D] [Algebra R S] [Algebra R C] [Algebra S D]
    (e : D ≃ₐ[S] S ⊗[R] C) (J : Ideal S) (hJ : (J.map (algebraMap S D)).IsRadical) :
    (J.map (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S) (B := C))).IsRadical := by
  let j := Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S) (B := C)
  have he : e.toRingEquiv.toRingHom.comp (algebraMap S D) = j := by
    apply RingHom.ext
    intro a
    exact e.commutes a
  exact radical_transport (algebraMap S D) j e.toRingEquiv he J hJ

/-- The presentation over the changed base transports through the tensor comparison. -/
theorem map_isRadical_baseChange {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    (p : ℕ) [Fact p.Prime] [CharP A' p] (f : A) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hpm : ¬p ∣ m) (hsum : p ∣ m+n)
    (J : Ideal A') (hJ : J.IsRadical) :
    (J.map (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := A')
      (B := FactorCover.Ring f m n))).IsRadical :=
  radical_tensor_of_equiv (R := A) (S := A') (C := FactorCover.Ring f m n)
    (D := FactorCover.Ring (algebraMap A A' f) m n) (FactorCover.baseChangeEquiv A' f m n).symm J
    (map_isRadical p (algebraMap A A' f) hm hn hpm hsum J hJ)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- An arbitrary radical ideal after changing constants remains radical after the balanced
step, along the canonical tensor of the old affine algebra map. -/
theorem map_isRadical_change_constants {k l A : Type*} [CommRing k] [CommRing l] [CommRing A]
    [Algebra k l] [Algebra k A] (p : ℕ) [Fact p.Prime] [CharP (l ⊗[k] A) p]
    (f : A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hpm : ¬p ∣ m) (hsum : p ∣ m+n)
    (J : Ideal (l ⊗[k] A)) (hJ : J.IsRadical) :
    (J.map ((Algebra.TensorProduct.lTensor (S := l) l
      (IsScalarTower.toAlgHom k A (FactorCover.Ring f m n))).toRingHom)).IsRadical := by
  let B := FactorCover.Ring f m n
  let e := Algebra.IsPushout.cancelBaseChangeAlg k l A (l ⊗[k] A) B
  let j := Algebra.TensorProduct.lTensor (S := l) l (IsScalarTower.toAlgHom k A B)
  apply radical_transport (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := l ⊗[k] A) (B := B))
    j.toRingHom e.toRingEquiv
  · apply RingHom.ext
    intro x
    have h := DFunLike.congr_fun (Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor
      (R := k) (S := l) (A := A) (C := B)) x
    change e.symm (j x) = x ⊗ₜ[A] (1 : B) at h
    change e (x ⊗ₜ[A] (1 : B)) = j x
    rw [← h, e.apply_symm_apply]
  · exact map_isRadical_baseChange p f hm hn hpm hsum J hJ

/-- Transport to the actual embedded subring, along its inclusion. -/
theorem radical_stage_of_model {Ω : Type*} [Field Ω] {A B : Subring Ω} (hle : A ≤ B)
    {C : Type*} [CommRing C] [Algebra A C] (g : C →+* Ω) (hg : Function.Injective g)
    (hbase : g.comp (algebraMap A C) = A.subtype) (hB : B = g.range)
    (J : Ideal A) (hJ : (J.map (algebraMap A C)).IsRadical) :
    (J.map (Subring.inclusion hle)).IsRadical := by
  subst B
  let e := RingEquiv.ofBijective g.rangeRestrict ⟨fun _ _ h => hg (congrArg Subtype.val h),
    g.rangeRestrict_surjective⟩
  exact radical_transport (algebraMap A C) (Subring.inclusion hle) e
    (RingHom.ext fun a => Subtype.ext (RingHom.congr_fun hbase a)) J hJ

/-- Radical extension in the embedded subring supplied by a balanced factor cover. -/
theorem map_isRadical_stage {Ω : Type*} [Field Ω] {A B : Subring Ω} (hle : A ≤ B)
    (p : ℕ) [Fact p.Prime] [CharP A p] (f : A) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hpm : ¬p ∣ m) (hsum : p ∣ m+n)
    (g : FactorCover.Ring f m n →+* Ω) (hg : Function.Injective g)
    (hbase : g.comp (algebraMap A _) = A.subtype) (hB : B = g.range)
    (J : Ideal A) (hJ : J.IsRadical) : (J.map (Subring.inclusion hle)).IsRadical :=
  radical_stage_of_model hle g hg hbase hB J (map_isRadical p f hm hn hpm hsum J hJ)

end HereditaryAtomicity.PrimeCounterexample.BalancedCover

namespace HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower

open CharTwoCounterexample BalancedCover

/-- The balanced step realizes both named children and a finite inclusion preserving all
radical ideals in the same embedded ring. -/
theorem balanced_image_children_radical {Ω F : Type*} [Field Ω] [Field F] [IsAlgClosed F]
    (A : Stage Ω) (w : A.ring) (p : ℕ) [Fact p.Prime] [CharP A.ring p] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hpm : ¬p ∣ m) (hsum : p ∣ m+n)
    (g : FactorCover.Ring w m n →+* Ω) (hg : Function.Injective g)
    (hbase : g.comp (algebraMap A.ring _) = A.ring.subtype) :
    let j := algebraMap A.ring (FactorCover.Ring w m n)
    let T := Stage.image g (fun b => j (A.endpoint b)) (j A.ratio)
    ∃ h : Preparation A T, (Subring.inclusion h.le).Finite ∧ Children F p A T h.le w ∧
      ∀ J : Ideal A.ring, J.IsRadical → (J.map (Subring.inclusion h.le)).IsRadical := by
  intro j T
  obtain ⟨h, hc⟩ := balanced_image_children (F := F) A w p hm hn hpm hsum g hg hbase
  refine ⟨h, ?_, hc, fun J hJ => map_isRadical_stage h.le p w hm hn hpm hsum g hg hbase rfl J hJ⟩
  have : Module.Finite A.ring (FactorCover.Ring w m n) := FactorCover.finite w m n hm hn
  have hf : (g.rangeRestrict.comp j).Finite :=
    (RingHom.Finite.of_surjective _ g.rangeRestrict_surjective).comp
      (RingHom.finite_algebraMap.mpr inferInstance)
  have he : Subring.inclusion h.le = g.rangeRestrict.comp j := RingHom.ext fun z =>
    Subtype.ext (RingHom.congr_fun hbase z).symm
  exact he ▸ hf

end HereditaryAtomicity.PrimeCounterexample.TwoEndpointTower
