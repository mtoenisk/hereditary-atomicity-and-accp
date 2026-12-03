import HereditaryAtomicity.PrimeCounterexample.HayesAffineTower
import HereditaryAtomicity.PrimeCounterexample.ArtinSchreierChains

/-! # Points of the actual affine coordinate algebra -/

namespace HereditaryAtomicity.PrimeCounterexample

open Polynomial

universe u v

section Successor

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]

/-- A map out of a single Artin–Schreier adjunction consists of its restriction and the
image of the newly adjoined root. Only the smaller base `A` acts on the target. -/
noncomputable def artinSchreierRelativeHomEquiv (q : ℕ) (a : R) :
    (AdjoinRoot (artinSchreierPolynomial q a) →ₐ[A] S) ≃
      (σ : R →ₐ[A] S) × {y : S // y^q-y = σ a} := by
  let f := artinSchreierPolynomial q a
  have hroot : AdjoinRoot.root f ^ q - AdjoinRoot.root f = AdjoinRoot.of f a := by
    have h := AdjoinRoot.mk_self (f := f)
    change AdjoinRoot.mk f (X ^ q - X - C a) = 0 at h
    simpa only [_root_.map_sub, _root_.map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] using h
  let P := {p : (R →ₐ[A] S) × S // p.2^q-p.2 = p.1 a}
  let restrict (h : AdjoinRoot f →ₐ[A] S) : P :=
    ⟨(h.comp (AdjoinRoot.ofAlgHom A f), h (AdjoinRoot.root f)), by
      simpa only [_root_.map_sub, _root_.map_pow, AlgHom.comp_apply, AdjoinRoot.coe_ofAlgHom]
        using congrArg h hroot⟩
  have eval_zero (p : P) : f.eval₂ p.val.1.toRingHom p.val.2 = 0 := by
    change (X ^ q - X - C a : R[X]).eval₂ p.val.1.toRingHom p.val.2 = 0
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    exact p.property
  let e : (AdjoinRoot f →ₐ[A] S) ≃ P :=
    { toFun := restrict
      invFun := fun p => AdjoinRoot.liftAlgHom f p.val.1 p.val.2 (eval_zero p)
      left_inv := by
        intro h
        let p := restrict h
        apply AdjoinRoot.algHom_ext'
        · exact AlgHom.ext fun x => AdjoinRoot.liftAlgHom_of f p.val.1 p.val.2 (eval_zero p) x
        · exact AdjoinRoot.liftAlgHom_root f p.val.1 p.val.2 (eval_zero p)
      right_inv := fun p => Subtype.ext (Prod.ext
        (AlgHom.ext fun x => AdjoinRoot.liftAlgHom_of f p.val.1 p.val.2 (eval_zero p) x)
        (AdjoinRoot.liftAlgHom_root f p.val.1 p.val.2 (eval_zero p))) }
  exact e.trans
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun p => ⟨(p.1,p.2.val), p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Successor

/-- Chain solutions with an arbitrary initial coordinate, used when removing the first
adjunction of a chain. The affine curve uses initial coordinate one at both ends. -/
def ArtinSchreierChainFrom {S : Type*} [CommRing S] (q : ℕ) (c z : S) (n : ℕ) :=
  {v : Fin n → S // ∀ i : Fin n, v i ^ q - v i = c * Fin.cons (α := fun _ => S) z v i.castSucc}

/-- Changing equal parameters preserves the coefficient tuple definitionally. -/
def artinSchreierChainCongr {S : Type*} [CommRing S] {q n : ℕ} {c c' z z' : S}
    (hc : c = c') (hz : z = z') : ArtinSchreierChainFrom q c z n ≃ ArtinSchreierChainFrom q c' z' n :=
  { toFun := fun u => ⟨u.val, by cases hc; cases hz; exact u.property⟩
    invFun := fun u => ⟨u.val, by cases hc; cases hz; exact u.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem cons_chain_iff {S : Type*} [CommRing S] {n : ℕ} (q : ℕ) (c z y : S) (v : Fin n → S) :
    (∀ j : Fin (n+1), (Fin.cons (α := fun _ => S) y v j)^q - Fin.cons (α := fun _ => S) y v j = c * Fin.cons (α := fun _ => S) z (Fin.cons (α := fun _ => S) y v) j.castSucc) ↔
      y^q-y = c*z ∧ ∀ i : Fin n, v i ^ q-v i = c * Fin.cons (α := fun _ => S) y v i.castSucc := by
  have hs (i : Fin n) : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  have hz : (0 : Fin (n+1)).castSucc = 0 := Fin.ext rfl
  rw [Fin.forall_fin_succ]
  simp only [hs, hz, Fin.cons_zero, Fin.cons_succ]

private noncomputable def consChainEquiv {S : Type*} [CommRing S] (q : ℕ) (c z : S) (n : ℕ) :
    ((y : {y : S // y^q-y=c*z}) × ArtinSchreierChainFrom q c y.val n) ≃
      ArtinSchreierChainFrom q c z (n+1) := by
  let ins (p : (y : {y : S // y^q-y=c*z}) × ArtinSchreierChainFrom q c y.val n) :
      ArtinSchreierChainFrom q c z (n+1) :=
    ⟨Fin.cons (α := fun _ => S) p.1.val p.2.val, (cons_chain_iff q c z _ _).mpr ⟨p.1.property,p.2.property⟩⟩
  refine Equiv.ofBijective ins ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy⟩, ⟨v, hv⟩⟩ ⟨⟨y', hy'⟩, ⟨v', hv'⟩⟩ h
    have he : Fin.cons (α := fun _ => S) y v = Fin.cons (α := fun _ => S) y' v' := congrArg Subtype.val h
    have hy₀ : y = y' := by simpa only [Fin.cons_zero] using congrFun he 0
    have hev : v = v' := by
      funext i
      simpa only [Fin.cons_succ] using congrFun he i.succ
    subst y'
    subst v'
    rfl
  · rintro ⟨v, hv⟩
    have h := (cons_chain_iff q c z (v 0) (Fin.tail v)).mp (by
      simpa only [Fin.cons_self_tail] using hv)
    exact ⟨⟨⟨v 0, h.1⟩, Fin.tail v, h.2⟩, Subtype.ext (Fin.cons_self_tail _)⟩

namespace ArtinSchreierStage

variable {A : Type u} [CommRing A] {S : Type v} [CommRing S] [Algebra A S]

noncomputable def nextHomEquiv (s : ArtinSchreierStage A) (q : ℕ) (c : A) :
    ((s.next q c).ring →ₐ[A] S) ≃ (σ : s.ring →ₐ[A] S) ×
      {y : S // y^q-y = algebraMap A S c * σ s.last} :=
  (artinSchreierRelativeHomEquiv q (algebraMap A s.ring c * s.last)).trans
    (Equiv.sigmaCongrRight fun σ => Equiv.subtypeEquivRight fun _ => by rw [map_mul, σ.commutes])

/-- The initial stage map and the ordered list of root images represent maps out of the
actual iterated adjunction. This works for any commutative target algebra. -/
noncomputable def chainHomEquiv (s : ArtinSchreierStage A) (q : ℕ) (c : A) (n : ℕ) :
    ((s.chain q c n).ring →ₐ[A] S) ≃ (σ : s.ring →ₐ[A] S) ×
      ArtinSchreierChainFrom q (algebraMap A S c) (σ s.last) n := by
  induction n generalizing s with
  | zero =>
    exact { toFun := fun σ => ⟨σ, Fin.elim0, fun i => Fin.elim0 i⟩
            invFun := Sigma.fst
            left_inv := fun _ => rfl
            right_inv := fun ⟨_, _⟩ => Sigma.ext rfl (heq_of_eq (Subtype.ext (_root_.funext fun i => Fin.elim0 i))) }
  | succ n ih =>
    have hstep : s.chain q c (n+1) = (s.next q c).chain q c n := Function.iterate_succ_apply ..
    rw [hstep]
    let b := algebraMap A S c
    let E (σ : s.ring →ₐ[A] S) := {y : S // y^q-y = b * σ s.last}
    calc
      _ ≃ (h : (s.next q c).ring →ₐ[A] S) × ArtinSchreierChainFrom q b (h (s.next q c).last) n := ih _
      _ ≃ (p : (σ : s.ring →ₐ[A] S) × E σ) × ArtinSchreierChainFrom q b p.2.val n :=
        (Equiv.sigmaCongrRight fun h => artinSchreierChainCongr (q := q) (n := n) rfl
          (show h (s.next q c).last = ((s.nextHomEquiv q c) h).2.val from rfl)).trans
          (Equiv.sigmaCongrLeft (β := fun p => ArtinSchreierChainFrom q b p.2.val n) (s.nextHomEquiv q c))
      _ ≃ (σ : s.ring →ₐ[A] S) × (y : E σ) × ArtinSchreierChainFrom q b y.val n :=
        Equiv.sigmaAssoc (fun (σ : s.ring →ₐ[A] S) (y : E σ) => ArtinSchreierChainFrom q b y.val n)
      _ ≃ _ := Equiv.sigmaCongrRight fun σ => consChainEquiv q b (σ s.last) n

end ArtinSchreierStage

section Curve

/-- For a fixed Laurent-algebra structure on the target, the two chains are independent. -/
noncomputable def hayesAffineFixedBaseHomEquiv (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra (LaurentPolynomial k) S] (q l r : ℕ) :
    (HayesAffineCoordinateRing k q l r →ₐ[LaurentPolynomial k] S) ≃
      ArtinSchreierChainFrom q (algebraMap (LaurentPolynomial k) S (LaurentPolynomial.T (q-1 : ℕ))) 1 l ×
      ArtinSchreierChainFrom q (algebraMap (LaurentPolynomial k) S (LaurentPolynomial.T (-((q-1 : ℕ) : ℤ)))) 1 r := by
  let A := LaurentPolynomial k
  let c : A := LaurentPolynomial.T (q-1 : ℕ)
  let d : A := LaurentPolynomial.T (-((q-1 : ℕ) : ℤ))
  let base := ArtinSchreierStage.initial A
  let top := base.chain q c l
  let U := ArtinSchreierChainFrom q (algebraMap A S c) 1 l
  let V := ArtinSchreierChainFrom q (algebraMap A S d) 1 r
  letI : Unique (A →ₐ[A] S) := ⟨⟨Algebra.ofId A S⟩, fun _ => Subsingleton.elim _ _⟩
  have eu : (top.ring →ₐ[A] S) ≃ U :=
    (base.chainHomEquiv q c l).trans <|
      (Equiv.sigmaEquivProdOfEquiv (β := U) fun h => artinSchreierChainCongr rfl (map_one h)).trans
        (Equiv.uniqueProd U (A →ₐ[A] S))
  exact (top.restart.chainHomEquiv q d r).trans <|
    (Equiv.sigmaEquivProdOfEquiv (β := V) fun h => artinSchreierChainCongr rfl (map_one h)).trans
      (eu.prodCongr (Equiv.refl V))

/-- Laurent evaluation at a unit, as an algebra homomorphism. -/
noncomputable def laurentPointAlgHom (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S]
    (x : Sˣ) : LaurentPolynomial k →ₐ[k] S where
  __ := LaurentPolynomial.eval₂ (algebraMap k S) x
  commutes' a := by
    change LaurentPolynomial.eval₂ (algebraMap k S) x (algebraMap k (LaurentPolynomial k) a) = _
    rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.eval₂_C]

/-- Evaluation gives all maps out of the Laurent base, and the parameter is recovered at `T`. -/
noncomputable def laurentAlgHomUnitEquiv (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S] :
    (LaurentPolynomial k →ₐ[k] S) ≃ Sˣ := by
  let unitOf (h : LaurentPolynomial k →ₐ[k] S) := ((LaurentPolynomial.isUnit_T (R := k) 1).map h).unit
  refine { toFun := unitOf, invFun := laurentPointAlgHom k S, left_inv := ?_, right_inv := ?_ }
  · intro h
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
    apply Polynomial.ringHom_ext
    · intro a
      change laurentPointAlgHom k S (unitOf h) (algebraMap k[X] (LaurentPolynomial k) (C a)) =
        h (algebraMap k[X] (LaurentPolynomial k) (C a))
      rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap,
        (laurentPointAlgHom k S (unitOf h)).commutes, h.commutes]
    · change laurentPointAlgHom k S (unitOf h) (algebraMap k[X] (LaurentPolynomial k) X) =
        h (algebraMap k[X] (LaurentPolynomial k) X)
      rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
      change LaurentPolynomial.eval₂ (algebraMap k S) (unitOf h) (LaurentPolynomial.T 1) = ((unitOf h : Sˣ) : S)
      rw [LaurentPolynomial.eval₂_T, zpow_one]
  · intro x
    apply Units.ext
    change LaurentPolynomial.eval₂ (algebraMap k S) x (LaurentPolynomial.T 1) = (x : S)
    rw [LaurentPolynomial.eval₂_T, zpow_one]

/-- Maps in a fibre of restriction are exactly algebra maps for the induced target action. -/
noncomputable abbrev affineHomAbove {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (R : Type*) [CommRing R] [Algebra A R] {S : Type*} [CommRing S] [Algebra k S] (g : A →ₐ[k] S) :=
  let _ : Algebra A S := g.toRingHom.toAlgebra
  R →ₐ[A] S

/-- Reindex a fibre of scalar restriction while preserving the underlying ring map. -/
noncomputable def affineHomAboveCongr {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (R : Type*) [CommRing R] [Algebra A R] {S : Type*} [CommRing S] [Algebra k S]
    {g h : A →ₐ[k] S} (e : g = h) : affineHomAbove R g ≃ affineHomAbove R h := by
  let lift {g h : A →ₐ[k] S} (he : g = h) (φ : affineHomAbove R g) : affineHomAbove R h := by
    let _ : Algebra A S := g.toRingHom.toAlgebra
    let ψ : R →+* S := φ.toRingHom
    have hc (a : A) : ψ (algebraMap A R a) = g a := φ.commutes a
    let _ : Algebra A S := h.toRingHom.toAlgebra
    change R →ₐ[A] S
    exact { __ := ψ, commutes' := fun a => (hc a).trans (DFunLike.congr_fun he a) }
  refine ⟨lift e, lift e.symm, ?_, ?_⟩
  · let _ : Algebra A S := g.toRingHom.toAlgebra
    exact fun f => AlgHom.ext fun _ => rfl
  · let _ : Algebra A S := h.toRingHom.toAlgebra
    exact fun f => AlgHom.ext fun _ => rfl

private noncomputable def restrictionFibreEquiv {k A R S : Type*} [CommRing k] [CommRing A]
    [CommRing R] [CommRing S] [Algebra k A] [Algebra A R] [Algebra k R] [IsScalarTower k A R]
    [Algebra k S] (g : A →ₐ[k] S) :
    {h : R →ₐ[k] S // h.comp (IsScalarTower.toAlgHom k A R) = g} ≃ affineHomAbove R g := by
  let _ : Algebra A S := g.toRingHom.toAlgebra
  refine
    { toFun := fun h => { __ := h.val.toRingHom, commutes' := fun a => DFunLike.congr_fun h.property a }
      invFun := fun f => ⟨f.restrictScalars k, AlgHom.ext fun a => f.commutes a⟩
      left_inv := fun _ => Subtype.ext (AlgHom.ext fun _ => rfl)
      right_inv := fun _ => AlgHom.ext fun _ => rfl }

private noncomputable def laurentFibreChainEquiv (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra k S] (q l r : ℕ) (x : Sˣ) :
    affineHomAbove (HayesAffineCoordinateRing k q l r) (laurentPointAlgHom k S x) ≃
      ArtinSchreierChainFrom q ((x : S)^(q-1)) 1 l ×
      ArtinSchreierChainFrom q (((x⁻¹ : Sˣ) : S)^(q-1)) 1 r := by
  let A := LaurentPolynomial k
  let _ : Algebra A S := (laurentPointAlgHom k S x).toRingHom.toAlgebra
  have hc : algebraMap A S (LaurentPolynomial.T (q-1 : ℕ)) = (x : S)^(q-1) :=
    LaurentPolynomial.eval₂_T_n (algebraMap k S) x _
  have hd : algebraMap A S (LaurentPolynomial.T (-((q-1 : ℕ) : ℤ))) = ((x⁻¹ : Sˣ) : S)^(q-1) :=
    LaurentPolynomial.eval₂_T_neg_n (algebraMap k S) x _
  exact (hayesAffineFixedBaseHomEquiv k S q l r).trans
    ((artinSchreierChainCongr hc rfl).prodCongr (artinSchreierChainCongr hd rfl))

private def sigmaChainsPointsEquiv (S : Type*) [CommRing S] (q l r : ℕ) :
    ((x : Sˣ) × ArtinSchreierChainFrom q ((x : S)^(q-1)) 1 l ×
      ArtinSchreierChainFrom q (((x⁻¹ : Sˣ) : S)^(q-1)) 1 r) ≃ HayesArtinSchreierPoints S q l r where
  toFun := fun ⟨x, u, v⟩ => ⟨(x,u.val,v.val), u.property, v.property⟩
  invFun := fun p => ⟨p.val.1, ⟨p.val.2.1,p.property.1⟩, ⟨p.val.2.2,p.property.2⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Every `k`-algebra map from the affine coordinate ring is given by one Laurent unit
and two chains in the target ring. No field or reducedness hypothesis on `S` is needed. -/
noncomputable def hayesAffineHomEquivOfTower (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra k S] (q l r : ℕ) [Algebra k (HayesAffineCoordinateRing k q l r)]
    [IsScalarTower k (LaurentPolynomial k) (HayesAffineCoordinateRing k q l r)] :
    (HayesAffineCoordinateRing k q l r →ₐ[k] S) ≃ HayesArtinSchreierPoints S q l r := by
  let A := LaurentPolynomial k
  let R := HayesAffineCoordinateRing k q l r
  let res (h : R →ₐ[k] S) := h.comp (IsScalarTower.toAlgHom k A R)
  let e := laurentAlgHomUnitEquiv k S
  calc
    _ ≃ (g : A →ₐ[k] S) × {h : R →ₐ[k] S // res h = g} := (Equiv.sigmaFiberEquiv res).symm
    _ ≃ (g : A →ₐ[k] S) × affineHomAbove R g := Equiv.sigmaCongrRight fun g => restrictionFibreEquiv g
    _ ≃ (x : Sˣ) × affineHomAbove R (e.symm x) :=
      Equiv.sigmaCongr e (fun g => affineHomAboveCongr R (e.symm_apply_apply g).symm)
    _ ≃ (x : Sˣ) × ArtinSchreierChainFrom q ((x : S)^(q-1)) 1 l ×
          ArtinSchreierChainFrom q (((x⁻¹ : Sˣ) : S)^(q-1)) 1 r :=
      Equiv.sigmaCongrRight fun x => laurentFibreChainEquiv k S q l r x
    _ ≃ _ := sigmaChainsPointsEquiv S q l r

/-- The universal property with the canonical scalar action on the bundled coordinate ring. -/
noncomputable def hayesAffineHomEquiv (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra k S] (q l r : ℕ) :
    let _ := hayesAffineBaseAlgebra k q l r
    (HayesAffineCoordinateRing k q l r →ₐ[k] S) ≃ HayesArtinSchreierPoints S q l r := by
  let _ := hayesAffineBaseAlgebra k q l r
  let _ : IsScalarTower k (LaurentPolynomial k) (HayesAffineCoordinateRing k q l r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact hayesAffineHomEquivOfTower k S q l r

end Curve

end HereditaryAtomicity.PrimeCounterexample
