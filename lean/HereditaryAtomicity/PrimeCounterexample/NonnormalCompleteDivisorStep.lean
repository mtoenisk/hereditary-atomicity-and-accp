import HereditaryAtomicity.PrimeCounterexample.InterleavedDivisorBounds

/-! # Descent across the pure, ordinary and inserted parts of a complete round -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

variable {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω]

/-- A size gap and old-field contraction hold for disjoint reasons on a
singular order. Together they return a small divisor and its cofactor. -/
structure RawGap (A B : Subalgebra R Ω) (size : Ω → ℝ) : Prop where
  le : A ≤ B
  small : ∀ g : B, size (g:Ω)<1 → (g:Ω)∈A
  contract : ∀ x : Ω, x ∈ Subfield.closure (A:Set Ω) → x ∈ B → x ∈ A

namespace RawGap

variable {A B C : Subalgebra R Ω} {size : Ω→ℝ}

theorem refl (A : Subalgebra R Ω) (size : Ω→ℝ) : RawGap A A size :=
  ⟨le_rfl,fun g _ => g.property,fun _ _ H => H⟩

theorem trans (g : RawGap A B size) (h : RawGap B C size) : RawGap A C size :=
  ⟨g.le.trans h.le,fun f hf => g.small ⟨f,h.small f hf⟩ hf,
    fun x hx hC => g.contract x hx (h.contract x (Subfield.closure_mono g.le hx) hC)⟩

theorem reflects_dvd (h : RawGap A B size) {f g : A}
    (hd : Subalgebra.inclusion h.le g ∣ Subalgebra.inclusion h.le f) : g∣f := by
  obtain ⟨c,he⟩ := hd
  have eq : (f:Ω)=(g:Ω)*(c:Ω) := congrArg Subtype.val he
  by_cases zero : (g:Ω)=0
  · exact ⟨0,Subtype.ext (by simpa only [zero,zero_mul,Subalgebra.coe_mul,Subalgebra.coe_zero] using eq)⟩
  have quot : (c:Ω)=(f:Ω)/(g:Ω) := (eq_div_iff zero).mpr ((mul_comm ..).trans eq.symm)
  have old := h.contract c (quot ▸ (Subfield.closure (A:Set Ω)).div_mem
    (Subfield.subset_closure f.property) (Subfield.subset_closure g.property)) c.property
  exact ⟨⟨c,old⟩,Subtype.ext eq⟩

end RawGap

/-- The signed ordinary computation before the finite batch. The power is
left unrestricted until it can be read on the switched normalized sheet. -/
def RawOrdinaryScalar {P O : Subalgebra R Ω} (inc : P≤O) (size : Ω→ℝ) (f : P) (y : O) : Prop :=
  ∀ g : O, g∣Subalgebra.inclusion inc f → size (g:Ω)<1 →
    ∃ (b : P) (a : ℕ), b∣f ∧ (g:Ω)=(b:Ω)*(y:Ω)^a

/-- Compress the full pure step and *every* inserted step about the one
signed ratio. First descend the divisor through the batch, then descend its
scalar through the pure step. Both cofactors remain in their old orders. -/
theorem complete_round_scalar {A P O T : Subalgebra R Ω} {size : Ω→ℝ}
    (pure : RawGap A P size) (inc : P≤O) (batch : RawGap O T size)
    (f : A) (hf : f≠0) (y : O)
    (mono : ∀ b g : O, g≠0 → b∣g → size (b:Ω)≤size (g:Ω))
    (scalar : RawOrdinaryScalar inc size (Subalgebra.inclusion pure.le f) y) :
    RawOrdinaryScalar ((pure.le.trans inc).trans batch.le) size f (Subalgebra.inclusion batch.le y) := by
  intro g hg hs
  let g₀ : O := ⟨g,batch.small g hs⟩
  let f₀ := Subalgebra.inclusion (pure.le.trans inc) f
  have hd : g₀∣f₀ := batch.reflects_dvd hg
  obtain ⟨b,a,hb,eq⟩ := scalar g₀ hd hs
  have hgn := ne_zero_of_dvd_ne_zero ((map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr hf : f₀≠0) hd
  have hbg : Subalgebra.inclusion inc b∣g₀ := ⟨y^a,Subtype.ext eq⟩
  let old : A := ⟨b,pure.small b ((mono _ _ hgn hbg).trans_lt hs)⟩
  exact ⟨old,a,pure.reflects_dvd hb,eq⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
