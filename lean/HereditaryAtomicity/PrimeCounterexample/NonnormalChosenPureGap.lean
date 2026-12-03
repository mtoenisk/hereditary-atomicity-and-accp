import HereditaryAtomicity.PrimeCounterexample.NonnormalEmbeddedOrders
import HereditaryAtomicity.PrimeCounterexample.NonnormalPureBoundary

/-! # Gap on the raw weighted order in its literal chosen field -/

namespace HereditaryAtomicity.PrimeCounterexample

open scoped WithZero IntermediateField

/-- Read the gap directly on the literal raw subalgebra of the new field.
The bound uses the two actual old orders, so the weight can be increased
to dominate the absolute small-divisor cutoff at any stage. -/
theorem weighted_chosen_order_gap {R K E : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra R E] [Algebra K E] [IsScalarTower R K E]
    (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (A : Subalgebra R K)
    (v : Valuation K ℤᵐ⁰) (ν : Valuation E ℤᵐ⁰)
    (hv : ∀ t : K,ν (algebraMap K E t)=(v t)^(p^d))
    (hpos : ∀ t : A,0≤(v t).log) (b w : A) (hb : b≠0) (hw : w≠0)
    (hprime : ¬(p:ℤ) ∣ (v w).log) (u : E) (hu : u^(p^d)=algebraMap K E (w:K)) {a : E}
    (ha : a ∈ Algebra.adjoin A {algebraMap K E (b:K)*u})
    (hne : ¬∃ c : A,algebraMap K E (c:K)=a) :
    (v b).log*(p^d:ℕ)+(v w).log≤(ν a).log := by
  let B := (A.map (IsScalarTower.toAlgHom R K E)).toSubring
  let b' : B := ⟨algebraMap K E (b:K),⟨b,b.property,rfl⟩⟩
  let w' : B := ⟨algebraMap K E (w:K),⟨w,w.property,rfl⟩⟩
  let f := IsScalarTower.toAlgHom R K E
  let eq : A ≃ₐ[R] A.map f := Subalgebra.equivMapOfInjective A f f.injective
  let old (z : B) := (v ((eq.symm z):K)).log
  have hres (z : B) : (ν (z:E)).log=old z*(p^d:ℕ) := by
    have H : algebraMap K E ((eq.symm z):K)=(z:E) := congrArg Subtype.val (eq.apply_symm_apply z)
    rw [← H,hv,WithZero.log_pow,Int.nsmul_eq_mul,mul_comm]
  have old' (c : A) : old (eq c)=(v (c:K)).log := by simp [old]
  have hoW : old w'=(v (w:K)).log := old' w
  have hoB : old b'=(v (b:K)).log := old' b
  let Q := p^d
  have hc : (v w).log.natAbs.Coprime Q := ((hp.out.coprime_iff_not_dvd.mpr (by
    simpa only [← Int.natCast_dvd_natCast,Int.natAbs_of_nonneg (hpos w)] using hprime)).symm.pow_right d)
  have hunit := (ZMod.isUnit_iff_coprime (v w).log.natAbs Q).mpr hc
  have H : (((v w).log.natAbs:ℤ):ZMod Q)=((v w).log:ZMod Q) := by rw [Int.natAbs_of_nonneg (hpos w)]
  have prim : IsUnit (old w' : ZMod Q) := by rwa [hoW,← H,Int.cast_natCast]
  have mem : a ∈ Algebra.adjoin B {(b':E)*u} := by
    clear hne
    induction ha using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap c => exact (Algebra.adjoin B {(b':E)*u}).algebraMap_mem (eq c)
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | mul _ _ _ _ hx hy => exact mul_mem hx hy
  have nz (c : A) (h : c≠0) : eq c≠0 := (map_ne_zero_iff _ eq.injective).mpr h
  have gap := weighted_root_pole_gap B (pow_pos hp.out.pos _) b' w' (nz b hb) (nz w hw) u hu ν old
    (fun t _ => hres t) (fun t _ => hpos (eq.symm t)) prim mem (by
      rintro ⟨c,hc,he⟩
      exact hne ⟨⟨c,hc⟩,he⟩)
  simpa only [hoB,hoW] using gap

end HereditaryAtomicity.PrimeCounterexample
