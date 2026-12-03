import HereditaryAtomicity.CharTwoCounterexample.StageUnion
import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.Field

/-! # Marked ideals on the increasing union of affine stages

An equation witnessing membership in an extended seed ideal uses finitely many
coefficients. Consequently cofinal reducedness of its stage fibres gives
reducedness of its fibre in the union. The principal-power identity gives an
invertible ideal there, and the ordinary-step equations telescope there too.
-/

namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion

open CharTwoCounterexample.StageUnion
open scoped nonZeroDivisors TensorProduct

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

private theorem push_mem {B C : Subalgebra R K} (h : B ≤ C)
    (I : Ideal R) {x : B} (hx : x ∈ I.map (algebraMap R B)) :
    Subalgebra.inclusion h x ∈ I.map (algebraMap R C) := by
  have hh := Ideal.mem_map_of_mem (Subalgebra.inclusion h).toRingHom hx
  rw [Ideal.map_map] at hh
  exact hh

variable (A : ℕ →o Subalgebra R K)

/-- Membership in the extension of any seed ideal already holds at a finite
stage. The seed ideal itself need not be finitely generated. -/
theorem mem_map_at_stage_iff (I : Ideal R) (z : ring A) :
    z ∈ I.map (algebraMap R (ring A)) ↔
      ∃ i, ∃ x : A i, x ∈ I.map (algebraMap R (A i)) ∧ inclusion A i x = z := by
  classical
  refine ⟨?_, ?_⟩
  · intro hz
    change z ∈ Ideal.span (algebraMap R (ring A) '' (I : Set R)) at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨0, algebraMap R _ a, Ideal.mem_map_of_mem _ ha, rfl⟩
    | zero => exact ⟨0, 0, Ideal.zero_mem _, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, x', hx', rfl⟩ := hx
      obtain ⟨j, y', hy', rfl⟩ := hy
      let f := Subalgebra.inclusion (A.monotone (Nat.le_max_left i j))
      let g := Subalgebra.inclusion (A.monotone (Nat.le_max_right i j))
      exact ⟨max i j, f x' + g y', Ideal.add_mem _
        (push_mem _ I hx') (push_mem _ I hy'), rfl⟩
    | smul c x _ hx =>
      obtain ⟨i, x', hx', rfl⟩ := hx
      obtain ⟨j, hj⟩ := (mem_ring A).mp c.property
      let c' : A (max i j) := ⟨(c : K), A.monotone (Nat.le_max_right i j) hj⟩
      let f := Subalgebra.inclusion (A.monotone (Nat.le_max_left i j))
      exact ⟨max i j, c' * f x', Ideal.mul_mem_left _ c' (push_mem _ I hx'), rfl⟩
  · rintro ⟨i, x, hx, rfl⟩
    exact push_mem _ I hx

/-- Reducedness on cofinally many finite stages suffices for the ideal in
the union to be radical. -/
theorem map_isRadical_of_cofinal (I : Ideal R)
    (hred : ∀ i, ∃ j ≥ i, (I.map (algebraMap R (A j))).IsRadical) :
    (I.map (algebraMap R (ring A))).IsRadical := by
  rintro x ⟨n, hn⟩
  obtain ⟨i, a, ha, hae⟩ := (mem_map_at_stage_iff A I _).mp hn
  obtain ⟨j, hj⟩ := (mem_ring A).mp x.property
  obtain ⟨l, hl, hrad⟩ := hred (max i j)
  let b : A l := ⟨(x : K), A.monotone ((Nat.le_max_right i j).trans hl) hj⟩
  let f := Subalgebra.inclusion (A.monotone ((Nat.le_max_left i j).trans hl))
  have he : f a = b ^ n := Subtype.ext (congrArg (fun x : ring A => (x : K)) hae)
  have hm : f a ∈ I.map (algebraMap R (A l)) := push_mem _ I ha
  exact (mem_map_at_stage_iff A I _).mpr ⟨l, b, hrad ⟨n, he ▸ hm⟩, rfl⟩

/-- At a flat stage it suffices to protect the generic fibre over the
marked prime. Tensoring the embedding of its quotient into its residue
field embeds the whole marked quotient in that generic fibre. -/
theorem map_prime_isRadical_of_reduced_generic_fibre {B : Type*} [CommRing B]
    [Algebra R B] [Module.Flat R B] (I : Ideal R) [I.IsPrime]
    [IsReduced (I.ResidueField ⊗[R] B)] :
    (I.map (algebraMap R B)).IsRadical := by
  let f := IsScalarTower.toAlgHom R (R ⧸ I) I.ResidueField
  let g := Algebra.TensorProduct.map f (AlgHom.id R B)
  have hg : Function.Injective g := by
    change Function.Injective (LinearMap.rTensor B f.toLinearMap)
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (R ⧸ I) I.ResidueField)
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr <|
    isReduced_of_injective (g.toRingHom.comp e.toRingHom) (hg.comp e.injective)

/-- Finite formally unramified fibres over the generic marked point are
reduced. On flat stages this protects the whole pullback of the seed divisor. -/
theorem map_prime_isRadical_of_unramified_generic_fibre {B : Type*} [CommRing B]
    [Algebra R B] [Module.Flat R B] (I : Ideal R) [I.IsPrime]
    [Algebra.EssFiniteType I.ResidueField (I.ResidueField ⊗[R] B)]
    [Algebra.FormallyUnramified I.ResidueField (I.ResidueField ⊗[R] B)] :
    (I.map (algebraMap R B)).IsRadical := by
  let := Algebra.FormallyUnramified.isReduced_of_field I.ResidueField (I.ResidueField ⊗[R] B)
  exact map_prime_isRadical_of_reduced_generic_fibre I

/-- The residual fields of the old generic fibre index the sheets which need
to be protected in one further round. Reducedness of their pullbacks implies
reducedness of the entire new generic fibre. -/
theorem isReduced_of_artinian_residue_fibres {C D : Type*} [CommRing C] [CommRing D]
    [IsArtinianRing C] [IsReduced C] (f : C →+* D)
    (hred : ∀ P : MaximalSpectrum C, (P.asIdeal.map f).IsRadical) : IsReduced D := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum C)
  have hcop : Pairwise (fun P Q : MaximalSpectrum C => IsCoprime P.asIdeal Q.asIdeal) := by
    intro P Q hPQ
    exact Ideal.isCoprime_iff_sup_eq.mpr (P.isMaximal.coprime_of_ne Q.isMaximal
      (fun h => hPQ (MaximalSpectrum.ext h)))
  let F := Ideal.mapHom f
  have hprod : (∏ P : MaximalSpectrum C, P.asIdeal) = ⊥ := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun _ _ _ _ h => hcop h)]
    simpa using (IsArtinianRing.nilradical_eq_iInf (R := C)).symm
  apply Ideal.isRadical_bot_iff.mp
  rw [← Ideal.map_bot (f := f), ← hprod]
  change (F (∏ P : MaximalSpectrum C, P.asIdeal)).IsRadical
  rw [map_prod, Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun _ _ _ _ h => (hcop h).map F)]
  apply Ideal.isRadical_iInf
  intro P
  apply Ideal.isRadical_iInf
  intro _
  exact hred P

/-- A fixed seed prime remains radical in the union if the finite flat
stages have reduced generic seed fibre at round zero and every component
above its generic point has reduced pullback in the next round. All
maximal ideals in this test lie in finite algebras over the residue field. -/
theorem radical_union_of_protected_residue_fibres (I : Ideal R) [I.IsPrime]
    [∀ i, Module.Flat R (A i)] [∀ i, Module.Finite R (A i)]
    (hzero : IsReduced (I.ResidueField ⊗[R] A 0))
    (hstep : ∀ i (P : MaximalSpectrum (I.ResidueField ⊗[R] A i)),
      (P.asIdeal.map (Algebra.TensorProduct.map (AlgHom.id R I.ResidueField)
        (Subalgebra.inclusion (A.monotone (Nat.le_succ i)))).toRingHom).IsRadical) :
    (I.map (algebraMap R (ring A))).IsRadical := by
  have hred (i : ℕ) : IsReduced (I.ResidueField ⊗[R] A i) := by
    induction i with
    | zero => exact hzero
    | succ i ih =>
      let := IsArtinianRing.of_finite I.ResidueField (I.ResidueField ⊗[R] A i)
      exact isReduced_of_artinian_residue_fibres _ (hstep i)
  apply map_isRadical_of_cofinal A I
  intro i
  let := hred i
  exact ⟨i, le_rfl, map_prime_isRadical_of_reduced_generic_fibre I⟩

/-- A principal nonzero power of a seed ideal gives a unit fractional ideal
in any extension in which the power generator survives. -/
theorem invertible_map_of_principal_pow {D : Type*} [CommRing D] [IsDomain D]
    (f : R →+* D) (I : Ideal R) {l : ℕ} (hl : l ≠ 0)
    {H : R} (hne : f H ≠ 0) (hpow : I ^ l = Ideal.span {H}) :
    IsUnit ((I.map f : Ideal D) : FractionalIdeal D⁰ (FractionRing D)) := by
  apply (isUnit_pow_iff hl).mp
  rw [← FractionalIdeal.coeIdeal_pow, ← Ideal.map_pow, hpow, Ideal.map_span, Set.image_singleton]
  exact (FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing D)).mp
    (FractionalIdeal.coe_ideal_span_singleton_mul_inv _ hne)

/-- The actual ideal of the seed has both properties in the union once
its zero divisor stays reduced at cofinally many stages. -/
theorem marked_union {S : Type*} [CommRing S] [IsDomain S] {l b : ℕ}
    [Algebra (IdealEndpointSeed.Seed S l b) K]
    (B : ℕ →o Subalgebra (IdealEndpointSeed.Seed S l b) K) (hl : 0 < l) (hb : l ≤ b)
    (hinj : Function.Injective (algebraMap (IdealEndpointSeed.Seed S l b) K))
    (hred : ∀ i, ∃ j ≥ i, ((IdealEndpointSeed.markedIdeal S l b).map
      (algebraMap _ (B j))).IsRadical) :
    let J := (IdealEndpointSeed.markedIdeal S l b).map (algebraMap _ (ring B))
    J.IsRadical ∧ IsUnit (J : FractionalIdeal (ring B)⁰ (FractionRing (ring B))) := by
  refine ⟨map_isRadical_of_cofinal B _ hred,
    invertible_map_of_principal_pow _ _ hl.ne' ?_ (IdealEndpointSeed.markedIdeal_pow S hl hb)⟩
  intro h
  apply IdealEndpointSeed.t_ne_zero S hl
  apply hinj
  exact (congrArg (fun z : ring B => (z : K)) h).trans (map_zero _).symm

/-- Push the one-step equation into the union for each evolving ideal. -/
theorem ideal_step_in_union (J : ∀ i, Ideal (A i)) (y : ∀ i, A (i+1))
    (step : ∀ i, (J i).map (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom =
      Ideal.span {y i} * J (i+1)) (i : ℕ) :
    (J i).map (inclusion A i).toRingHom =
      Ideal.span {inclusion A (i+1) (y i)} * (J (i+1)).map (inclusion A (i+1)).toRingHom := by
  have h := congrArg (Ideal.map (inclusion A (i+1)).toRingHom) (step i)
  have hcomp : (inclusion A (i+1)).toRingHom.comp
      (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom = (inclusion A i).toRingHom :=
    RingHom.ext fun _ => rfl
  rw [Ideal.map_map, hcomp, Ideal.map_mul, Ideal.map_span, Set.image_singleton] at h
  exact h.trans (congrArg (fun z : ring A =>
    Ideal.span {z} * (J (i+1)).map (inclusion A (i+1)).toRingHom)
    (show (inclusion A (i+1)).toRingHom (y i) = inclusion A (i+1) (y i) from rfl))

/-- Every prefix of ordinary ratios divides the whole marked seed ideal;
the exact residual ideal is the marked ideal of the last stage. -/
theorem prefix_ideal_in_union (J : ∀ i, Ideal (A i)) (y : ∀ i, A (i+1))
    (step : ∀ i, (J i).map (Subalgebra.inclusion (A.monotone (Nat.le_succ i))).toRingHom =
      Ideal.span {y i} * J (i+1)) (n : ℕ) :
    (J 0).map (inclusion A 0).toRingHom =
      Ideal.span {∏ i ∈ Finset.range n, inclusion A (i+1) (y i)} *
        (J n).map (inclusion A n).toRingHom := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [ih, ideal_step_in_union A J y step n]
    rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, Finset.prod_range_succ]

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointUnion
