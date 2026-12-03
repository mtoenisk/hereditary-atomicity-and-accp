import HereditaryAtomicity.PrimeCounterexample.HayesAffineTower
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-! # Localization of the upper Hayes coordinate chain

Inverting the polynomial parameter before adjoining the upper coordinates gives
the same algebra as inverting it after all adjunctions. The identification
takes the last polynomial coordinate to the last Laurent coordinate.
-/

noncomputable section

namespace HereditaryAtomicity.PrimeCounterexample

open Algebra Polynomial
open scoped TensorProduct Polynomial

namespace ArtinSchreierStage

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- A comparison of coordinate stages over a change of coefficients. -/
structure BaseChange (s : ArtinSchreierStage A) (t : ArtinSchreierStage B) where
  equiv : B ⊗[A] s.ring ≃ₐ[B] t.ring
  last_eq : equiv (1 ⊗ₜ[A] s.last) = t.last

namespace BaseChange

variable {s : ArtinSchreierStage A} {t : ArtinSchreierStage B}

def initial (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    BaseChange (ArtinSchreierStage.initial A) (ArtinSchreierStage.initial B) where
  equiv := Algebra.TensorProduct.rid A B B
  last_eq := by change Algebra.TensorProduct.rid A B B (1 ⊗ₜ[A] 1) = 1; simp

private theorem map_additive_equation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (q : ℕ) (a : R) :
    (artinSchreierPolynomial q a).map f = artinSchreierPolynomial q (f a) := by
  simp only [artinSchreierPolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]

/-- The identification commutes with adjoining the next root, even when the
coordinate algebra has several components. -/
def next (b : BaseChange s t) (q : ℕ) (c : A) (d : B) (hd : algebraMap A B c = d) :
    BaseChange (s.next q c) (t.next q d) := by
  let f := artinSchreierPolynomial q (algebraMap A s.ring c * s.last)
  let g := artinSchreierPolynomial q (algebraMap B t.ring d * t.last)
  let i : s.ring →ₐ[A] B ⊗[A] s.ring := TensorProduct.includeRight
  let f' := f.map i.toRingHom
  have hc : b.equiv (i (algebraMap A s.ring c)) = algebraMap B t.ring d := by
    change b.equiv (1 ⊗ₜ[A] algebraMap A s.ring c) = _
    rw [← TensorProduct.tmul_one_eq_one_tmul, ← hd]
    exact b.equiv.commutes _
  have hfg : f'.map b.equiv.toRingHom = g := by
    dsimp only [f', f, g]
    rw [map_additive_equation, map_additive_equation, i.toRingHom.map_mul, b.equiv.toRingHom.map_mul]
    exact congrArg₂ (fun x y => artinSchreierPolynomial q (x * y)) hc b.last_eq
  let e₁ := AdjoinRoot.tensorAlgEquiv (R := A) (T := B) f f' rfl
  have hass : Associated (f'.map b.equiv.toRingHom) g := hfg ▸ Associated.refl g
  let e₂ := AdjoinRoot.mapAlgEquiv b.equiv f' g hass
  refine ⟨e₁.trans e₂, ?_⟩
  change e₂ (e₁ (1 ⊗ₜ[A] AdjoinRoot.root f)) = AdjoinRoot.root g
  rw [AdjoinRoot.tensorAlgEquiv_root]
  exact (congrFun (AdjoinRoot.coe_mapAlgEquiv b.equiv f' g hass) (AdjoinRoot.root f')).trans
    (AdjoinRoot.map_root b.equiv.toRingHom f' g hass.symm.dvd)

/-- Base change of an entire coordinate chain retains its last generator. -/
def chain (b : BaseChange s t) (q : ℕ) (c : A) (d : B) (hd : algebraMap A B c = d)
    (n : ℕ) : BaseChange (s.chain q c n) (t.chain q d n) := by
  induction n with
  | zero => exact b
  | succ n ih =>
    rw [show s.chain q c (n+1) = (s.chain q c n).next q c from Function.iterate_succ_apply' ..,
      show t.chain q d (n+1) = (t.chain q d n).next q d from Function.iterate_succ_apply' ..]
    exact ih.next q c d hd

/-- The map taking a polynomial-stage element into its coefficient extension. -/
def map (b : BaseChange s t) : s.ring →+* t.ring :=
  b.equiv.toRingHom.comp TensorProduct.includeRight.toRingHom

theorem map_last (b : BaseChange s t) : b.map s.last = t.last := b.last_eq

theorem map_base (b : BaseChange s t) (c : A) :
    b.map (algebraMap A s.ring c) = algebraMap B t.ring (algebraMap A B c) := by
  change b.equiv (1 ⊗ₜ[A] algebraMap A s.ring c) = _
  rw [← TensorProduct.tmul_one_eq_one_tmul]
  exact b.equiv.commutes _

attribute [local instance] TensorProduct.rightAlgebra in
/-- Localizing the coefficient algebra induces the same localization on
the affine coordinate algebra. -/
theorem away (b : BaseChange s t) (x : A) [IsLocalization.Away x B] :
    let := b.map.toAlgebra
    IsLocalization.Away (algebraMap A s.ring x) t.ring := by
  let := b.map.toAlgebra
  let e : B ⊗[A] s.ring ≃ₐ[s.ring] t.ring :=
    { b.equiv.toRingEquiv with commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv _ e

end BaseChange
end ArtinSchreierStage

namespace HayesTopLocalization

universe u
variable (k : Type u) [Field k]

abbrev polynomialStage (q i : ℕ) :=
  (ArtinSchreierStage.initial k[X]).chain q (X ^ (q-1)) i

abbrev laurentStage (q i : ℕ) :=
  (ArtinSchreierStage.initial (LaurentPolynomial k)).chain q (LaurentPolynomial.T ((q-1 : ℕ) : ℤ)) i

/-- Comparison for the actual Laurent coefficient of the upper chain. -/
def comparison (q i : ℕ) : ArtinSchreierStage.BaseChange (polynomialStage k q i) (laurentStage k q i) :=
  (ArtinSchreierStage.BaseChange.initial k[X] (LaurentPolynomial k)).chain q _ _
    (Polynomial.toLaurent_X_pow (q-1)) i

/-- The embedding of a localized ring into a field already containing the
polynomial-stage ring, and its formula on all unlocalized elements. -/
private theorem exists_field_map {R S F : Type*} [CommRing R] [CommRing S] [Field F]
    [Algebra R S] (x : R) [IsLocalization.Away x S] (f : R →+* F)
    (hf : Function.Injective f) (hx : x ≠ 0) :
    ∃ g : S →+* F, Function.Injective g ∧ ∀ a : R, g (algebraMap R S a) = f a := by
  have hu : IsUnit (f x) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hf).mpr hx)
  let g : S →+* F := IsLocalization.Away.lift x hu
  have hbase (a : R) : g (algebraMap R S a) = f a := IsLocalization.Away.lift_eq _ hu a
  refine ⟨g, IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers x) S g ?_, hbase⟩
  intro y hy
  have : y = 0 := hf (by rw [← hbase, hy, map_zero])
  simp [this]

/-- If the polynomial-stage model embeds in a field, the Laurent-stage
model embeds there with the same parameter and the same last coordinate. -/
theorem exists_embedding {q i : ℕ} {F : Type*} [Field F]
    (f : (polynomialStage k q i).ring →+* F) (hf : Function.Injective f)
    (hz : algebraMap k[X] (polynomialStage k q i).ring X ≠ 0) :
    ∃ g : (laurentStage k q i).ring →+* F, Function.Injective g ∧
      (∀ a, g ((comparison k q i).map a) = f a) ∧
      g (laurentStage k q i).last = f (polynomialStage k q i).last ∧
      ∀ c : k[X], g (algebraMap (LaurentPolynomial k) _ (Polynomial.toLaurent c)) =
        f (algebraMap k[X] _ c) := by
  let b := comparison k q i
  let := b.map.toAlgebra
  let := b.away (X : k[X])
  obtain ⟨g,hg,ha⟩ := exists_field_map (S := (laurentStage k q i).ring)
    (algebraMap k[X] (polynomialStage k q i).ring X) f hf hz
  refine ⟨g,hg,ha,?_,?_⟩
  · exact (congrArg g b.map_last.symm).trans (ha _)
  · intro c
    exact (congrArg g (b.map_base c).symm).trans (ha _)

/-- In a field the negative Laurent monomial is forced by the image of its
positive counterpart. -/
theorem negative_parameter {q i : ℕ} {F : Type*} [Field F]
    (g : (laurentStage k q i).ring →+* F) (f : (polynomialStage k q i).ring →+* F)
    (h : ∀ c : k[X], g (algebraMap (LaurentPolynomial k) _ (Polynomial.toLaurent c)) =
      f (algebraMap k[X] _ c)) (n : ℕ) :
    g (algebraMap (LaurentPolynomial k) _ (LaurentPolynomial.T (-(n : ℤ)))) =
      (f (algebraMap k[X] _ (X ^ n)))⁻¹ := by
  rw [← h, Polynomial.toLaurent_X_pow]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, map_one, map_one]

/-- A domain polynomial-stage model embeds its punctured stage in its own
fraction field. Finite freeness over the polynomial line keeps X nonzero. -/
theorem exists_fraction_embedding {p e i : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e)
    [IsDomain (polynomialStage k (p^e) i).ring] :
    let S := polynomialStage k (p^e) i
    let T := laurentStage k (p^e) i
    ∃ g : T.ring →+* FractionRing S.ring, Function.Injective g ∧
      g T.last = algebraMap S.ring _ S.last ∧
      g (algebraMap (LaurentPolynomial k) _ (LaurentPolynomial.T (-(((p^e)-1 : ℕ) : ℤ)))) =
        (algebraMap S.ring _ (algebraMap k[X] S.ring (X ^ ((p^e)-1))))⁻¹ := by
  let S := polynomialStage k (p^e) i
  let s := ArtinSchreierStage.initial k[X]
  have : CharP s.ring p := inferInstanceAs (CharP k[X] p)
  have : Module.Finite k[X] s.ring := inferInstanceAs (Module.Finite k[X] k[X])
  have : Module.Free k[X] s.ring := inferInstanceAs (Module.Free k[X] k[X])
  have : Algebra.Etale k[X] s.ring := inferInstanceAs (Algebra.Etale k[X] k[X])
  have h := s.chain_properties (p := p) he (X ^ ((p^e)-1)) i
  let : Module.Free k[X] S.ring := h.2.2.1
  have hx : algebraMap k[X] S.ring X ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] S.ring)).mpr X_ne_zero
  obtain ⟨g, hg, _, hlast, hbase⟩ := exists_embedding k (q := p^e) (i := i)
    (algebraMap S.ring (FractionRing S.ring)) (IsFractionRing.injective S.ring _) hx
  exact ⟨g, hg, hlast, negative_parameter k g _ hbase _⟩

end HayesTopLocalization
end HereditaryAtomicity.PrimeCounterexample
