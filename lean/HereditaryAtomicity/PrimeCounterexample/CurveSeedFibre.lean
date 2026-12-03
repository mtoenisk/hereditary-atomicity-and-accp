import HereditaryAtomicity.PrimeCounterexample.CurveScheduledSurvival
import HereditaryAtomicity.PrimeCounterexample.CurveOrdinaryProtected
import HereditaryAtomicity.PrimeCounterexample.BirationalWitness
import Mathlib.RingTheory.Unramified.Field

/-! # Propagating a reduced closed fibre

A finite reduced quotient of an affine curve is a product of fields. Its
defining ideal is the product of its distinct maximal ideals. Each ordinary
step must keep the corresponding residue fibres reduced. Balanced étale
steps preserve every reduced closed fibre.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample.CurveSchedule

/-- A reduced Artinian fibre remains reduced if the pullback of each of its
closed points is reduced. Only the maximal ideals over this fibre are tested. -/
theorem radical_map_of_artinian_closed_fibres {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) [IsArtinianRing (A ⧸ I)] (hI : I.IsRadical) (f : A →+* B)
    (h : ∀ P : Ideal A, P.IsMaximal → I ≤ P → (P.map f).IsRadical) : (I.map f).IsRadical := by
  classical
  let C := A ⧸ I
  let π := Ideal.Quotient.mk I
  have : IsReduced C := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  let := Fintype.ofFinite (MaximalSpectrum C)
  let J (P : MaximalSpectrum C) := P.asIdeal.comap π
  have hmax (P : MaximalSpectrum C) : (J P).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
  have hcop : Pairwise (fun P Q => IsCoprime (J P) (J Q)) := by
    intro P Q hne
    exact Ideal.isCoprime_iff_sup_eq.mpr ((hmax P).coprime_of_ne (hmax Q) (fun he =>
      hne (MaximalSpectrum.ext (Ideal.comap_injective_of_surjective π Ideal.Quotient.mk_surjective he))))
  have hprod : (∏ P : MaximalSpectrum C, J P) = I := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun P _ Q _ h => hcop h)]
    simp only [Finset.mem_univ, iInf_pos]
    change (⨅ P : MaximalSpectrum C, P.asIdeal.comap π) = I
    rw [← Ideal.comap_iInf, ← IsArtinianRing.nilradical_eq_iInf, nilradical_eq_zero]
    exact Ideal.mk_ker
  let F := Ideal.mapHom f
  rw [← hprod]
  change (F (∏ P : MaximalSpectrum C, J P)).IsRadical
  rw [map_prod, Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun P _ Q _ h => (hcop h).map F)]
  apply Ideal.isRadical_iInf
  intro P
  apply Ideal.isRadical_iInf
  intro _
  apply h _ (hmax P)
  intro a ha
  change π a ∈ P.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact P.asIdeal.zero_mem

variable {p : ℕ} [Fact p.Prime]

/-- Each embedded balanced repair keeps every maximal fibre reduced. -/
theorem Stage.PresentedRepair.radical_maximal {S U : Stage (CurveSeed.Ring p) (CommonField p) p}
    {w : CommonField p} (H : S.PresentedRepair U w) (hle : S.ring ≤ U.ring)
    (P : Ideal S.ring) [P.IsMaximal] : (P.map (Subalgebra.inclusion hle).toRingHom).IsRadical := by
  obtain ⟨a,m,n,f,_,hm,hn,hp,hd,hfix⟩ := H
  let B := CharTwoCounterexample.FactorCover.Ring a.val m n
  let : CharP S.ring p := S.ring.val.toRingHom.charP Subtype.val_injective p
  have : Algebra.Etale S.ring B := BalancedCover.etale p _ hm hn hp hd
  have hr := Algebra.FormallyUnramified.isRadical_map_isMaximal S.ring B P
  have heq : (Subalgebra.inclusion hle).toRingHom = f.toRingHom.comp (algebraMap S.ring B) :=
    RingHom.ext fun b => Subtype.ext (hfix b).symm
  rw [heq, ← Ideal.map_map]
  exact (Ideal.comap_symm (I := P.map (algebraMap S.ring B)) f.toRingEquiv) ▸
    hr.comap (f := f.toRingEquiv.symm)

end HereditaryAtomicity.PrimeCounterexample.CurveSchedule
