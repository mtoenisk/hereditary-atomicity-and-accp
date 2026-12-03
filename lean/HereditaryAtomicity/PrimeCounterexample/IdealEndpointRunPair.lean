import HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveRepairs

/-! # The original pair in the marked arithmetic run -/

noncomputable section
namespace HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run

open MixedAdaptiveTower Factorization IdealEndpointPair
open scoped Classical nonZeroDivisors

variable {p ℓ s : ℕ} [Fact p.Prime] {U : Type*} [Field U] [Algebra (ConstantClosure p) U]
variable {S : Subring U} {u : Fin s → S} {hℓ : 0 < ℓ} (V : IdealEndpointAdaptiveTower.Run p u hℓ)

/-- The original marked ideal remains an invertible fractional ideal of the
actual union by its nonzero principal power at stage zero. -/
theorem invertible_zero : IsUnit (V.residual 0 : FractionalIdeal V.unionRing⁰ (FractionRing V.unionRing)) :=
  IdealEndpointUnion.invertible_map_of_principal_pow (V.intoUnion 0) (V.state 0).J hℓ.ne'
    (fun h => (V.state 0).base.nonzero (congrArg Subtype.val h)) (V.state 0).power

private theorem ideal_until (I : Ideal (V.ring 0)) (z : V.unionRing) :
    z ∈ I.map (V.intoUnion 0) ↔ ∃ i, ∃ a : V.ring i, V.intoUnion i a = z ∧
      a ∈ I.map (Subring.inclusion (V.increasing (Nat.zero_le i))) := by
  let step {i j : ℕ} (h : i ≤ j) := Subring.inclusion (V.increasing h)
  have push {i j : ℕ} (h : i ≤ j) {a : V.ring i} (ha : a ∈ I.map (step (Nat.zero_le i))) :
      step h a ∈ I.map (step (Nat.zero_le j)) := by
    have hmap := Ideal.mem_map_of_mem (step h) ha
    rw [Ideal.map_map] at hmap
    exact hmap
  constructor
  · intro hz
    change z ∈ Ideal.span (V.intoUnion 0 '' (I : Set (V.ring 0))) at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,ha,rfl⟩ := hz
      exact ⟨0,a,rfl,Ideal.mem_map_of_mem (step (Nat.zero_le 0)) ha⟩
    | zero => exact ⟨0,0,rfl,Ideal.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨i,a,rfl,ha⟩ := hx
      obtain ⟨j,b,rfl,hb⟩ := hy
      let f := step (Nat.le_max_left i j)
      let g := step (Nat.le_max_right i j)
      exact ⟨max i j,f a+g b,rfl,(I.map _).add_mem (push (Nat.le_max_left i j) ha) (push (Nat.le_max_right i j) hb)⟩
    | smul c x _ hx =>
      obtain ⟨i,a,rfl,ha⟩ := hx
      obtain ⟨j,hj⟩ := (Subring.mem_iSup_of_directed V.increasing.directed_le).mp c.property
      let b : V.ring (max i j) := ⟨c,V.increasing (Nat.le_max_right i j) hj⟩
      exact ⟨max i j,b * step (Nat.le_max_left i j) a,rfl,
        Ideal.mul_mem_left _ b (push (Nat.le_max_left i j) ha)⟩
  · rintro ⟨i,a,rfl,ha⟩
    have hm := Ideal.mem_map_of_mem (V.intoUnion i) ha
    rw [Ideal.map_map] at hm
    exact hm

/-- Cofinal reducedness on the arithmetic affine models gives reducedness of
the original seed ideal in the union. -/
theorem radical_zero (hred : ∀ i, ∃ j ≥ i,
    ((V.state 0).J.map (Subring.inclusion (V.increasing (Nat.zero_le j)))).IsRadical) :
    (V.residual 0).IsRadical := by
  let I : Ideal (V.ring 0) := (V.state 0).J
  rintro x ⟨n,hn⟩
  obtain ⟨i,a,hae,ha⟩ := (V.ideal_until I (x^n)).mp hn
  obtain ⟨j,hj⟩ := (Subring.mem_iSup_of_directed V.increasing.directed_le).mp x.property
  obtain ⟨l,hl,hr⟩ := hred (max i j)
  let b : V.ring l := ⟨x,V.increasing ((Nat.le_max_right i j).trans hl) hj⟩
  let f := Subring.inclusion (V.increasing ((Nat.le_max_left i j).trans hl))
  have hm := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_map (I := I) (Subring.inclusion (V.increasing (Nat.zero_le i))) f] at hm
  have hpow : f a = b ^ n := Subtype.ext (congrArg (fun w : V.unionRing => (w : U)) hae)
  apply (V.ideal_until I x).mpr
  exact ⟨l,b,rfl,hr ⟨n,hpow ▸ hm⟩⟩

/-- Every nonzero scalar multiple of a squarefree ratio product is a common
divisor. Marked small-divisor descent supplies the converse and both strict
residual chains on the same interleaved arithmetic run. -/
theorem bad_pair (t s : V.ring 0) (ht : t ≠ 0) (hs : s ≠ 0) (hgen : (V.state 0).J = Ideal.span {t,s})
    (hred : ∀ i, ∃ j ≥ i, ((V.state 0).J.map (Subring.inclusion (V.increasing (Nat.zero_le j)))).IsRadical)
    (hunit : ∀ i, ¬IsUnit (V.ratio i))
    (hdesc : ∀ d : V.unionRing, d ∣ V.intoUnion 0 t → d ∣ V.intoUnion 0 s →
      ∃ I : Finset ℕ, ∃ a : ℕ → ℕ, Associated d (∏ i ∈ I, V.ratio i ^ a i)) :
    let T := V.intoUnion 0 t
    let S := V.intoUnion 0 s
    BadResidualPair T S ∧ (∀ d, ¬IsMaximalCommonDivisor ({T,S} : Finset V.unionRing) d) ∧
      ¬IsStronglyAtomicDomain V.unionRing ∧ ¬IsWeakACCP V.unionRing := by
  have h : V.residual 0 = Ideal.span {V.intoUnion 0 t,V.intoUnion 0 s} := by
    unfold residual
    rw [hgen]
    change (Ideal.span ({t,s} : Set (V.ring 0))).map (V.intoUnion 0) = _
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  dsimp only
  have pair := bad_seed_pair (t := V.intoUnion 0 t) (s := V.intoUnion 0 s)
    ((map_ne_zero_iff (V.intoUnion 0) (Subring.inclusion_injective _)).mpr ht)
    ((map_ne_zero_iff (V.intoUnion 0) (Subring.inclusion_injective _)).mpr hs) V.ratio V.residual h
    (V.radical_zero hred) V.invertible_zero hunit V.residual_step hdesc
  refine ⟨pair.1,?_,pair.2.2⟩
  intro d hd
  apply pair.2.1 d
  convert hd using 1
  ext x
  simp

end HereditaryAtomicity.PrimeCounterexample.IdealEndpointAdaptiveTower.Run
