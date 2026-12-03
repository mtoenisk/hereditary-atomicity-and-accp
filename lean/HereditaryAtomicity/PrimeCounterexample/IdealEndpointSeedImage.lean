import HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeedDegree
import HereditaryAtomicity.PrimeCounterexample.MixedGeometricImage

/-! # A common embedded seed for the marked tower

Choose one root for s in the geometric polynomial ambient field. The same
root embeds every arithmetic constant model and the geometric seed itself.
-/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed.Embedded

open Polynomial MixedGeometricSeed
open scoped Polynomial IdealEndpointSeed

/-- The marked exponent and the Frobenius degree exist in every positive
characteristic, with the numerical lower bound used for the ideal floor. -/
theorem exists_parameters (p : ℕ) (hp : p.Prime) :
    ∃ ℓ a : ℕ, ℓ.Prime ∧ 101 < ℓ ∧ ℓ ≠ p ∧ 0 < a ∧ ℓ < p^a ∧ (p^a).Coprime ℓ := by
  obtain ⟨ℓ,hℓ,hprime⟩ := Nat.exists_infinite_primes (max 102 (p+1))
  have hlt : p < ℓ := (Nat.le_max_right 102 (p+1)).trans hℓ
  have h₁ : 101 < ℓ := (Nat.le_max_left 102 (p+1)).trans hℓ
  refine ⟨ℓ,ℓ,hprime,h₁,hlt.ne',hprime.pos,?_,?_⟩
  · exact ℓ.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  · exact (Nat.coprime_pow_left_iff hprime.pos p ℓ).mpr ((Nat.coprime_primes hp hprime).mpr hlt.ne)

variable (σ : Type*) {k Ω : Type*} [Field k] [Field Ω]

abbrev AmbientField := Ambient (Option σ) Ω

/-- The single ambient element serving as t in every field of definition. -/
def parameter (Ω : Type*) [Field Ω] : Ambient (Option σ) Ω :=
  seedMap (Option σ) (RingHom.id Ω) (MvPolynomial.X none)

def coefficients (c : k →+* Ω) : (Parameters σ k)[X] →+* Ambient (Option σ) Ω :=
  (seedMap (Option σ) c).comp (MvPolynomial.optionEquivLeft k σ).symm.toRingHom

@[simp] theorem coefficients_X (c : k →+* Ω) : coefficients σ c X = parameter σ Ω := by
  simp [coefficients,parameter,seedMap]

@[simp] theorem coefficients_scalar (c : k →+* Ω) (a : k) :
    coefficients σ c (C (MvPolynomial.C a)) = ambientConstants (Option σ) Ω (c a) := by
  change seedMap (Option σ) c ((MvPolynomial.optionEquivLeft k σ).symm (C (MvPolynomial.C a))) = _
  rw [MvPolynomial.optionEquivLeft_symm_C_C,seedMap_constants]

/-- A root chosen once over the absolute constants. -/
def root (Ω : Type*) [Field Ω] (ℓ b : ℕ) (hl : 0 < ℓ) : Ambient (Option σ) Ω :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (parameter σ Ω ^ b - parameter σ Ω) hl)

theorem root_power (Ω : Type*) [Field Ω] {ℓ b : ℕ} (hl : 0 < ℓ) :
    root σ Ω ℓ b hl ^ ℓ = parameter σ Ω ^ b - parameter σ Ω :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ hl)

variable {ℓ b : ℕ}

/-- The arithmetic and all geometric stages use the very same s. -/
def embed (c : k →+* Ω) (ℓ b : ℕ) (hl : 0 < ℓ) :
    Coordinates σ k ℓ b →+* Ambient (Option σ) Ω :=
  AdjoinRoot.lift (coefficients σ c) (root σ Ω ℓ b hl) (by
    rw [equation,eval₂_sub,eval₂_X_pow,eval₂_C,map_sub,map_pow,coefficients_X,root_power,sub_self])

theorem embed_t (c : k →+* Ω) (hl : 0 < ℓ) :
    embed σ c ℓ b hl (t (Parameters σ k) ℓ b) = parameter σ Ω := by
  simp [t,embed,AdjoinRoot.lift_of]

theorem embed_s (c : k →+* Ω) (hl : 0 < ℓ) :
    embed σ c ℓ b hl (s (Parameters σ k) ℓ b) = root σ Ω ℓ b hl := by
  simp [s,embed,AdjoinRoot.lift_root]

theorem embed_polynomial (c : k →+* Ω) (hl : 0 < ℓ) (a : MvPolynomial (Option σ) k) :
    embed σ c ℓ b hl (algebraMap _ (Coordinates σ k ℓ b) a) = seedMap (Option σ) c a := by
  rw [coordinate_algebraMap_apply]
  simp [embed,AdjoinRoot.lift_of,coefficients]

/-- The coefficient ring injects by algebraic independence. The marked seed
is integral over it and a domain, hence the kernel on the whole seed vanishes. -/
theorem embed_injective (c : k →+* Ω) (hl : 0 < ℓ) (hb : 1 < b) :
    Function.Injective (embed σ c ℓ b hl) := by
  let A := MvPolynomial (Option σ) k
  let B := Coordinates σ k ℓ b
  let : IsDomain B := seed_domain (Parameters σ k) hl hb
  let : Module.Finite A B := (coordinate_finite_free (σ := σ) (k := k) (b := b) hl).1
  let g := embed σ c ℓ b hl
  apply (RingHom.injective_iff_ker_eq_bot g).mpr
  apply Ideal.eq_bot_of_under_eq_bot (R := A)
  change RingHom.ker (g.comp (algebraMap A B)) = ⊥
  have hc : g.comp (algebraMap A B) = seedMap (Option σ) c :=
    RingHom.ext (embed_polynomial σ c hl)
  rw [hc]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (seedMap_injective (Option σ) c)

def model (c : k →+* Ω) (ℓ b : ℕ) (hl : 0 < ℓ) : Subring (Ambient (Option σ) Ω) :=
  (embed σ c ℓ b hl).range

def equiv (c : k →+* Ω) (hl : 0 < ℓ) (hb : 1 < b) :
    Coordinates σ k ℓ b ≃+* model σ c ℓ b hl :=
  RingEquiv.ofBijective (embed σ c ℓ b hl).rangeRestrict
    ⟨fun _ _ h => embed_injective σ c hl hb (congrArg Subtype.val h),
      (embed σ c ℓ b hl).rangeRestrict_surjective⟩

theorem model_normal [Finite σ] {p a : ℕ} [Fact p.Prime] [CharP k p] (c : k →+* Ω)
    (hl : 0 < ℓ) (ha : 0 < a) : IsIntegrallyClosed (model σ c ℓ (p^a) hl) := by
  let hd := coordinate_normalDomain (σ := σ) (k := k) hl ha
  let : IsDomain (Coordinates σ k ℓ (p^a)) := hd.1
  let : IsIntegrallyClosed (Coordinates σ k ℓ (p^a)) := hd.2
  exact IsIntegrallyClosed.of_equiv (equiv σ c hl (one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'))

/-- All scalar coefficient changes leave the images of t and s fixed. -/
theorem model_generators (c : k →+* Ω) (hl : 0 < ℓ) :
    model σ c ℓ b hl = Subring.closure
      ((seedMap (Option σ) c).range ∪ {root σ Ω ℓ b hl} : Set (Ambient (Option σ) Ω)) := by
  let M := Subring.closure ((seedMap (Option σ) c).range ∪ {root σ Ω ℓ b hl} : Set _)
  have coeff (v : (Parameters σ k)[X]) : coefficients σ c v ∈ M :=
    Subring.subset_closure (Or.inl ⟨(MvPolynomial.optionEquivLeft k σ).symm v,rfl⟩)
  have hs : root σ Ω ℓ b hl ∈ M := Subring.subset_closure (Or.inr rfl)
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.mk _ g) ∈ M
    rw [AdjoinRoot.lift_mk]
    induction g using Polynomial.induction_on' with
    | add f g hf hg => rw [eval₂_add]; exact M.add_mem hf hg
    | monomial n a => simpa only [eval₂_monomial] using M.mul_mem (coeff a) (M.pow_mem hs n)
  · apply Subring.closure_le.mpr
    rintro z (⟨v,rfl⟩ | rfl)
    · exact ⟨algebraMap _ (Coordinates σ k ℓ b) v,embed_polynomial σ c hl v⟩
    · exact ⟨s (Parameters σ k) ℓ b,embed_s σ c hl⟩

theorem model_mono {l : Type*} [Field l] (c : k →+* l) (d : l →+* Ω) (hl : 0 < ℓ) :
    model σ (d.comp c) ℓ b hl ≤ model σ d ℓ b hl := by
  rw [model_generators,model_generators]
  exact Subring.closure_mono (Set.union_subset_union_left _ (seedRange_mono (Option σ) c d))


/-- The full seed over an enlarged field is obtained from the same arithmetic
seed by adjoining only the larger constants. This also treats infinite fields. -/
theorem model_change_constants {l : Type*} [Field l] (c : k →+* l) (d : l →+* Ω) (hl : 0 < ℓ) :
    Subring.closure ((model σ (d.comp c) ℓ b hl : Set (Ambient (Option σ) Ω)) ∪
      Set.range ((ambientConstants (Option σ) Ω).comp d)) = model σ d ℓ b hl := by
  let A := model σ (d.comp c) ℓ b hl
  let B := model σ d ℓ b hl
  let T := Subring.closure ((A : Set (Ambient (Option σ) Ω)) ∪ Set.range ((ambientConstants (Option σ) Ω).comp d))
  have coord (v : MvPolynomial (Option σ) k) : seedMap (Option σ) (d.comp c) v ∈ A :=
    ⟨algebraMap _ (Coordinates σ k ℓ b) v,embed_polynomial σ _ hl _⟩
  apply le_antisymm
  · apply Subring.closure_le.mpr
    rintro z (hz | ⟨v,rfl⟩)
    · exact model_mono σ c d hl hz
    · exact ⟨algebraMap _ (Coordinates σ l ℓ b) (MvPolynomial.C v),
        (embed_polynomial σ d hl _).trans (seedMap_constants _ _ _ v)⟩
  · rw [model_generators]
    apply Subring.closure_le.mpr
    rintro _ (⟨g,rfl⟩ | rfl)
    · change seedMap (Option σ) d g ∈ T
      induction g using MvPolynomial.induction_on with
      | C a =>
        rw [seedMap_constants]
        exact Subring.subset_closure (Or.inr ⟨a,rfl⟩)
      | add f g hf hg => rw [map_add]; exact T.add_mem hf hg
      | mul_X f i ih =>
        rw [map_mul]
        apply T.mul_mem ih
        apply Subring.subset_closure
        apply Or.inl
        convert coord (MvPolynomial.X i) using 1
        simp [seedMap]
    · exact Subring.subset_closure (Or.inl ⟨s (Parameters σ k) ℓ b,embed_s σ _ hl⟩)

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointSeed.Embedded
