import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundaryAdjoin
import HereditaryAtomicity.PrimeCounterexample.NonnormalArithmeticBoundarySeedPure
import HereditaryAtomicity.PrimeCounterexample.NonnormalPairedFrobenius

/-! # Arithmetic boundary along actual inclusions of embedded fields -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open scoped RatFunc IntermediateField WithZero
open IntermediateField

variable {p : ℕ} [Fact p.Prime]
variable {Ω : Type*} [Field Ω] [Algebra (ZMod p) Ω] [Algebra (RatFunc (ZMod p)) Ω] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) Ω]
    {A B : IntermediateField (RatFunc (ZMod p)) Ω}

/-- Arithmetic norm, leading residue and normalization on one embedded field. -/
structure EmbeddedArithmeticBoundary (A : IntermediateField (RatFunc (ZMod p)) Ω) (v : Valuation A ℤᵐ⁰)
    (s : ℚ) : Prop where
  norm : RealizesSeedNorm (k := (ZMod p)) v
  residue : ∀ a : A, v a=1 → ∃ c : ZMod p, v (a-algebraMap (ZMod p) A c)<1
  scale : s=8/(Module.finrank (RatFunc (ZMod p)) A : ℚ)

variable {v : Valuation A ℤᵐ⁰} {w : Valuation B ℤᵐ⁰} {s t : ℚ}

theorem EmbeddedArithmeticBoundary.cancel (h : EmbeddedArithmeticBoundary A v s) {x y : A}
    (hy : y≠0) (hxy : v x=v y) : ∃ c : ZMod p, v (x-algebraMap (ZMod p) A c*y)<v x :=
  cancel_of_rational_residue v h.residue hy hxy

/-- The stage weight computes exactly eight times the normalized pole size
of its image in the common field. -/
theorem EmbeddedArithmeticBoundary.weighted_log [FiniteDimensional (RatFunc (ZMod p)) A]
    (h : EmbeddedArithmeticBoundary A v s) (a : A) (ha : a≠0) :
    s*(v a).log=8*seedPoleSize (k := ZMod p) (a:Ω) := by
  rw [h.scale,seedPoleSize_eq_normalized_log A v h.norm a ha]
  ring

private theorem scale_of_degree [Algebra A B] [IsScalarTower (RatFunc (ZMod p)) A B] {n : ℕ}
    (hd : Module.finrank A B=n) (hs : t=s/n) (h : EmbeddedArithmeticBoundary A v s) :
    t=8/(Module.finrank (RatFunc (ZMod p)) B : ℚ) := by
  rw [hs,h.scale,div_div,← Module.finrank_mul_finrank (RatFunc (ZMod p)) A B,hd,Nat.cast_mul]

/-- Transport across the actual separable generated field, even when its
selected embedded carrier has a different scalar API. -/
theorem EmbeddedArithmeticBoundary.separableStep [FiniteDimensional (RatFunc (ZMod p)) A] [FiniteDimensional (RatFunc (ZMod p)) B]
    (h : EmbeddedArithmeticBoundary A v s) (hv : Function.Surjective v) (hw : Function.Surjective w)
    (inc : A.toSubfield≤B.toSubfield) (u : Ω) (field : B.toSubfield=A⟮u⟯.toSubfield)
    (sep : Algebra.IsSeparable A A⟮u⟯) {n : ℕ} (degree : Module.finrank A A⟮u⟯=n)
    (scale : t=s/n) (ram : ∀ a : A,w (Subfield.inclusion inc a)=(v a)^n) :
    EmbeddedArithmeticBoundary B w t := by
  let := (Subfield.inclusion inc).toAlgebra
  have : IsScalarTower (RatFunc (ZMod p)) A B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (ZMod p) A B := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional A B := Module.Finite.of_restrictScalars_finite (RatFunc (ZMod p)) _ _
  let e := arithmeticAdjoinEquiv inc u field
  have : Algebra.IsSeparable A B := .of_algHom A A⟮u⟯ e.toAlgHom
  have hd := e.toLinearEquiv.finrank_eq.trans degree
  have res (a : A) : w (algebraMap A B a)=(v a)^Module.finrank A B := hd.symm ▸ ram a
  exact ⟨realizesSeedNorm_of_scaled_separable _ _ hv hw res h.norm,
    rational_residue_of_scaled_separable _ _ hv hw res h.residue,scale_of_degree hd scale h⟩

/-- The chosen pure carrier is the entire root field, so the arithmetic
boundary propagates under the power pullback on the same two fields. -/
theorem EmbeddedArithmeticBoundary.pureStep [CharP Ω p] [FiniteDimensional (RatFunc (ZMod p)) A] [FiniteDimensional (RatFunc (ZMod p)) B]
    (h : EmbeddedArithmeticBoundary A v s) (d : ℕ) (u : Ω) (field : B.toSubfield=A⟮u⟯.toSubfield)
    (roots : B.toSubfield=(geometricRootField p A d).toSubfield) (degree : Module.finrank A A⟮u⟯=p^d)
    (scale : t=s/(p^d:ℕ)) (ram : ∀ (a : A) (b : B),(a:Ω)=(b:Ω) → w b=(v a)^(p^d)) :
    EmbeddedArithmeticBoundary B w t := by
  have inc : A.toSubfield≤B.toSubfield :=
    fun a ha => field.ge (A⟮u⟯.algebraMap_mem (⟨a,ha⟩ : A))
  let := (Subfield.inclusion inc).toAlgebra
  have : IsScalarTower (RatFunc (ZMod p)) A B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (ZMod p) A B := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional A B := Module.Finite.of_restrictScalars_finite (RatFunc (ZMod p)) _ _
  have hd := (arithmeticAdjoinEquiv inc u field).toLinearEquiv.finrank_eq.trans degree
  have res (a : A) : w (algebraMap A B a)=(v a)^(p^d) := ram a _ rfl
  have power (a : B) : ∃ b : A,algebraMap A B b=a^(p^d) := by
    have mem := roots.le a.property
    exact ⟨⟨(a:Ω)^(p^d),mem⟩,rfl⟩
  exact ⟨realizesSeedNorm_of_scaled_pure p d hd _ _ res power h.norm,
    rational_residue_of_scaled_pure p d _ _ (pow_ne_zero d (Fact.out : p.Prime).ne_zero) res power h.residue,
    scale_of_degree hd scale h⟩

/-- Size equality on the old field recovers its exact full ramification
when the scales differ by the field degree. -/
theorem valuation_eq_pow_of_weighted_log {α β : Type*} [Field α] [Field β] (v : Valuation α ℤᵐ⁰)
    (w : Valuation β ℤᵐ⁰) {s t : ℚ} (hs : 0<s) {n : ℕ} (hn : n≠0) (ht : t=s/n)
    {a : α} {b : β} (zero : a=0 ↔ b=0) (size : t*(w b).log=s*(v a).log) :
    w b=(v a)^n := by
  by_cases ha : a=0
  · simp [zero.mp ha,ha,hn]
  have hb := w.ne_zero_iff.mpr (mt zero.mpr ha)
  have hq : (n:ℚ)≠0 := by exact_mod_cast hn
  rw [ht,div_mul_eq_mul_div] at size
  have eq := (div_eq_iff hq).mp size
  have hlog : ((w b).log:ℚ)=(n:ℚ)*(v a).log := by
    apply mul_left_cancel₀ hs.ne'
    rw [eq]
    ring
  have he : (w b).log=n*(v a).log := by exact_mod_cast hlog
  rw [← WithZero.exp_log hb,← WithZero.exp_log (pow_ne_zero n (v.ne_zero_iff.mpr ha)),
    WithZero.log_pow,Int.nsmul_eq_mul,he]

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
