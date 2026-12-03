import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Invariant.Basic

/-!
# The inertia orbits of a finite cover

For an ordinary cover the source curve gives an intermediate extension inside the normal
closure. Its sheets are the left cosets of the subgroup fixing that extension.
The point under the translated prime determines the decomposition orbit of a
sheet. Its ramification index counts the elements of the corresponding inertia
orbit, including in residue characteristic two.
-/

namespace HereditaryAtomicity.CharTwoCounterexample

open MulAction

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The left action of the stabilizer of a point on sheets agrees, after
inverting representatives, with the action fixing the intermediate field on lifts. -/
theorem coset_mem_stabilizer_orbit_iff (H : Subgroup G) (Q : Y) (g g' : G) :
    (g' : G ⧸ H) ∈ orbit (stabilizer G Q) (g : G ⧸ H) ↔
      g'⁻¹ • Q ∈ orbit H (g⁻¹ • Q) := by
  constructor
  · rintro ⟨δ, hδ⟩
    change (((δ : G) * g : G) : G ⧸ H) = (g' : G ⧸ H) at hδ
    have hh : g'⁻¹ * ((δ : G) * g) ∈ H := QuotientGroup.eq.mp hδ.symm
    refine ⟨⟨_, hh⟩, ?_⟩
    change (g'⁻¹ * ((δ : G) * g)) • (g⁻¹ • Q) = g'⁻¹ • Q
    simp [mul_smul, mem_stabilizer_iff.mp δ.property]
  · rintro ⟨h, hh⟩
    change (h : G) • (g⁻¹ • Q) = g'⁻¹ • Q at hh
    have hδ : g' * ((h : G) * g⁻¹) ∈ stabilizer G Q := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hh, smul_inv_smul]
    refine ⟨⟨_, hδ⟩, ?_⟩
    change ((g' * ((h : G) * g⁻¹) * g : G) : G ⧸ H) = (g' : G ⧸ H)
    apply QuotientGroup.eq.mpr
    simp [mul_assoc]

/-- The lift in the closed normal extension determines a map from sheets
to orbits of lifts over the intermediate field. -/
def sheetToLiftOrbit (H : Subgroup G) (Q : Y) :
    G ⧸ H → orbitRel.Quotient H Y :=
  Quotient.lift (fun g : G => Quotient.mk (orbitRel H Y) (g⁻¹ • Q)) <| by
    intro a b hab
    apply Quotient.sound
    apply (coset_mem_stabilizer_orbit_iff H Q b a).mp
    have heq : (a : G ⧸ H) = (b : G ⧸ H) := Quotient.sound hab
    rw [heq]
    exact mem_orbit_self _

/-- The fibres of the map from sheets to intermediate lifts are precisely
the orbits under the decomposition subgroup of the chosen prime. -/
theorem sheetToLiftOrbit_eq_iff (H : Subgroup G) (Q : Y) (s t : G ⧸ H) :
    sheetToLiftOrbit H Q s = sheetToLiftOrbit H Q t ↔
      s ∈ orbit (stabilizer G Q) t := by
  induction s, t using Quotient.inductionOn₂ with
  | _ a b =>
    change (Quotient.mk (orbitRel H Y) (a⁻¹ • Q) =
      Quotient.mk (orbitRel H Y) (b⁻¹ • Q)) ↔ _
    exact Quotient.eq.trans (coset_mem_stabilizer_orbit_iff H Q b a).symm

/-- Conjugating a subgroup and translating the base sheet gives equivalent orbits. -/
def conjugatedOrbitEquiv (g : G) (D : Subgroup G) (a : X) :
    orbit D a ≃ orbit (D.map (MulAut.conj g).toMonoidHom) (g • a) where
  toFun b := ⟨g • b.val, by
    obtain ⟨δ, hδ⟩ := b.property
    refine ⟨⟨(MulAut.conj g) (δ : G), ⟨δ, δ.property, rfl⟩⟩, ?_⟩
    change (g * (δ : G) * g⁻¹) • (g • a) = g • b.val
    simp [mul_smul, ← hδ, Subgroup.smul_def]⟩
  invFun c := ⟨g⁻¹ • c.val, by
    obtain ⟨δ, hδ⟩ := c.property
    obtain ⟨d, hd, heq⟩ := δ.property
    refine ⟨⟨d, hd⟩, ?_⟩
    change d • a = g⁻¹ • c.val
    rw [← hδ]
    change d • a = g⁻¹ • ((δ : G) • (g • a))
    rw [← heq]
    simp [MulAut.conj_apply, mul_smul]⟩
  left_inv b := Subtype.ext (inv_smul_smul g b.val)
  right_inv c := Subtype.ext (smul_inv_smul g c.val)

/-- The orbit length at any sheet can be computed at the identity sheet by
transporting the prime upstairs. -/
theorem card_stabilizer_orbit_coset (H : Subgroup G) (Q : Y) (g : G) :
    Nat.card (orbit (stabilizer G Q) (g : G ⧸ H)) =
      Nat.card (orbit (stabilizer G (g⁻¹ • Q)) ((1 : G) : G ⧸ H)) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  simpa only [Quotient.smul_mk, smul_eq_mul, inv_mul_cancel] using
    Nat.card_congr (conjugatedOrbitEquiv g⁻¹ (stabilizer G Q) (g : G ⧸ H))

open scoped Pointwise in
/-- For inertia itself, transport a sheet to the identity coset and carry its
prime in the opposite direction. This applies even to wild ramification. -/
theorem card_inertia_orbit_coset {S : Type*} [CommRing S] [MulSemiringAction G S]
    (H : Subgroup G) (P : Ideal S) (g : G) :
    Nat.card (orbit (P.inertia G) (g : G ⧸ H)) =
      Nat.card (orbit ((g⁻¹ • P).inertia G) ((1 : G) : G ⧸ H)) := by
  rw [Ideal.inertia_smul, ← MulEquiv.toMonoidHom_eq_coe]
  simpa only [Quotient.smul_mk, smul_eq_mul, inv_mul_cancel] using
    Nat.card_congr (conjugatedOrbitEquiv g⁻¹ (P.inertia G) (g : G ⧸ H))

open scoped Pointwise in
/-- The actual intermediate prime is the contraction of the translated prime
of the normal closure. Its fibres on sheets are decomposition-group orbits. -/
theorem coset_mem_stabilizer_orbit_iff_under_eq
    {S : Type*} [CommRing S] [MulSemiringAction G S]
    (H : Subgroup G) [Finite H] (A : Type*) [CommRing A] [Algebra A S]
    [Algebra.IsInvariant A S H] [SMulCommClass H A S]
    (P : Ideal S) [P.IsPrime] (g g' : G) :
    (g' : G ⧸ H) ∈ orbit (stabilizer G P) (g : G ⧸ H) ↔
      (g'⁻¹ • P).under A = (g⁻¹ • P).under A := by
  rw [coset_mem_stabilizer_orbit_iff]
  constructor
  · rintro ⟨h, hh⟩
    rw [← hh]
    exact (g⁻¹ • P).under_smul A h
  · intro h
    obtain ⟨δ, heq⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A S H
      (g⁻¹ • P) (g'⁻¹ • P) h.symm
    exact ⟨δ, heq.symm⟩

open scoped Pointwise

/-- A ramified point of an intermediate affine curve supplies a nonidentity
inertia element in the Galois closure, acting trivially on every residue. -/
theorem exists_nontrivial_inertia_of_ramified_subextension
    (R B C G : Type*) [CommRing R] [IsDomain R] [CommRing B] [CommRing C] [IsDomain C]
    [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
    [Module.Finite R C] [Module.Flat R C] [Module.Flat B C]
    [Group G] [Finite G] [MulSemiringAction G C] [IsGaloisGroup G R C]
    (p : Ideal R) (P : Ideal B) (Q : Ideal C) [p.IsPrime] [Q.IsPrime]
    [Q.LiesOver P] [Q.LiesOver p] [Algebra.HasSeparableResidueFieldsAt R C p]
    (hram : 1 < P.ramificationIdx R) :
    ∃ σ : G, σ ≠ 1 ∧ σ ∈ Q.inertia G ∧
      ∀ x : C, Ideal.Quotient.mk Q (σ • x) = Ideal.Quotient.mk Q x := by
  have hcard : Nat.card (Q.inertia G) = Q.ramificationIdx R :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := G) p Q).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx p Q G)
  let := Fintype.ofFinite (Q.inertia G)
  have hnt : Nontrivial (Q.inertia G) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hcard]
    exact hram.trans_le (Ideal.ramificationIdx_below_le (R := R) P Q))
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Q.inertia G)
  refine ⟨σ, fun he => hσ (Subtype.ext he), σ.property, ?_⟩
  intro x
  exact Ideal.Quotient.eq.mpr (σ.property x)

/-- The extension of residue fields at any point over a geometric base
point in an integral extension has degree one. -/
theorem inertiaDeg_eq_one_of_geometric_point {R C : Type*} [CommRing R] [CommRing C]
    [Algebra R C] [Algebra.IsIntegral R C] (p : Ideal R) (Q : Ideal C)
    [p.IsPrime] [Q.IsPrime] [Q.LiesOver p] [IsAlgClosed p.ResidueField] :
    Q.inertiaDeg R = 1 := by
  let := Localization.AtPrime.algebraOfLiesOver p Q
  rw [Ideal.inertiaDeg_eq p Q, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- At a geometric point the residue extension has degree one, and its prime
stabilizer acts by inertia. -/
theorem inertia_eq_stabilizer_of_residue_degree_one
    (R C G : Type*) [CommRing R] [CommRing C] [Algebra R C]
    [Group G] [Finite G] [MulSemiringAction G C] [IsGaloisGroup G R C]
    (p : Ideal R) (Q : Ideal C) [p.IsPrime] [Q.IsPrime] [Q.LiesOver p]
    [Algebra.HasSeparableResidueFieldsAt R C p] (hf : Q.inertiaDeg R = 1) :
    Q.inertia G = MulAction.stabilizer G Q := by
  apply Subgroup.eq_of_le_of_card_ge (Ideal.inertia_le_stabilizer Q)
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank p Q, hf, mul_one]

/-- The order of the inertia orbit of the identity sheet of G/H is the
ramification index of the intermediate point. The two Galois group actions
are on the same normalization C, over the base and over the intermediate ring. -/
theorem card_inertia_orbit_identity_sheet
    (R B C G : Type*) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [CommRing C] [IsDomain C] [Algebra R B] [Algebra R C] [Algebra B C]
    [IsScalarTower R B C] [Module.Finite R C] [Module.Flat R C]
    [Module.Finite B C] [Module.Flat B C] [Group G] [Finite G]
    [MulSemiringAction G C] [IsGaloisGroup G R C]
    (H : Subgroup G) [IsGaloisGroup H B C]
    (p : Ideal R) (P : Ideal B) (Q : Ideal C) [p.IsPrime] [P.IsPrime] [Q.IsPrime]
    [Q.LiesOver p] [Q.LiesOver P] [Algebra.HasSeparableResidueFieldsAt R C p]
    [Algebra.HasSeparableResidueFieldsAt B C P] :
    Nat.card (MulAction.orbit (Q.inertia G) ((1 : G) : G ⧸ H)) = P.ramificationIdx R := by
  let I := Q.inertia G
  let x : G ⧸ H := (1 : G)
  have hstab : MulAction.stabilizer I x = H.subgroupOf I := by
    ext σ
    change (σ.val • x = x) ↔ σ.val ∈ H
    simpa only [x, MulAction.stabilizer_quotient] using
      (MulAction.mem_stabilizer_iff (G := G) (g := σ.val) (a := x)).symm
  let swap : (H.subgroupOf I) ≃ (Q.inertia H) :=
    { toFun := fun σ => ⟨⟨σ.val.val, σ.property⟩, σ.val.property⟩
      invFun := fun τ => ⟨⟨τ.val.val, τ.property⟩, τ.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrel : Nat.card (MulAction.stabilizer I x) = Q.ramificationIdx B := by
    rw [hstab, Nat.card_congr swap, Ideal.card_inertia_eq_ramificationIdxIn (G := H) P Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q H]
  have horb := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup I x)
  rw [Nat.card_prod, hrel] at horb
  have habs : Nat.card I = Q.ramificationIdx R :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G := G) p Q).trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx p Q G)
  rw [habs, Ideal.ramificationIdx_tower (R := R) P Q] at horb
  exact Nat.eq_of_mul_eq_mul_right (Q.ramificationIdx_pos B) horb

/-- At a geometric base point, equality of the intermediate primes detects the
inertia orbits of arbitrary sheets. -/
theorem geometric_inertia_orbit_iff_under_eq
    (R B C G : Type*) [CommRing R] [CommRing B] [CommRing C]
    [Algebra R C] [Algebra.IsIntegral R C] [Algebra B C]
    [Group G] [Finite G] [MulSemiringAction G C] [IsGaloisGroup G R C]
    (H : Subgroup G) [IsGaloisGroup H B C] (p : Ideal R) (Q : Ideal C)
    [p.IsPrime] [Q.IsPrime] [Q.LiesOver p] [IsAlgClosed p.ResidueField]
    (g g' : G) :
    (g' : G ⧸ H) ∈ MulAction.orbit (Q.inertia G) (g : G ⧸ H) ↔
      (g'⁻¹ • Q).under B = (g⁻¹ • Q).under B := by
  rw [inertia_eq_stabilizer_of_residue_degree_one R C G p Q
    (inertiaDeg_eq_one_of_geometric_point p Q)]
  exact coset_mem_stabilizer_orbit_iff_under_eq H B Q g g'

/-- At any sheet of the intermediate cover, the absolute inertia orbit has
size equal to the ramification index of the corresponding intermediate prime. -/
theorem card_inertia_orbit_sheet
    (R B C G : Type*) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [CommRing C] [IsDomain C] [Algebra R B] [Algebra R C] [Algebra B C]
    [IsScalarTower R B C] [Module.Finite R C] [Module.Flat R C]
    [Module.Finite B C] [Module.Flat B C] [Group G] [Finite G]
    [MulSemiringAction G C] [IsGaloisGroup G R C]
    (H : Subgroup G) [IsGaloisGroup H B C]
    (p : Ideal R) (Q : Ideal C) [p.IsPrime] [Q.IsPrime] [Q.LiesOver p]
    [Algebra.HasSeparableResidueFieldsAt R C p] (g : G) :
    Nat.card (MulAction.orbit (Q.inertia G) (g : G ⧸ H)) =
      ((g⁻¹ • Q).under B).ramificationIdx R := by
  let Q' : Ideal C := g⁻¹ • Q
  let P := Q'.under B
  have : P.LiesOver p := Ideal.LiesOver.tower_bot Q' P p
  have : Algebra.HasSeparableResidueFieldsAt B C P :=
    Algebra.HasSeparableResidueFieldsAt.tower_top (C := C) p P
  rw [card_inertia_orbit_coset H Q g]
  exact card_inertia_orbit_identity_sheet R B C G H p P Q'

end HereditaryAtomicity.CharTwoCounterexample
