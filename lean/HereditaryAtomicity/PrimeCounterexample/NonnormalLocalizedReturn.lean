import HereditaryAtomicity.PrimeCounterexample.NonnormalTangentRecovery
import HereditaryAtomicity.PrimeCounterexample.NonnormalBlockCoordinate
import HereditaryAtomicity.PrimeCounterexample.NonnormalBlockPowerField
import HereditaryAtomicity.PrimeCounterexample.CommonDivisorPartialNormalization

/-! # Recovering marked stalks without a global normalization hypothesis -/

namespace HereditaryAtomicity.PrimeCounterexample

open CommonDivisorCover Polynomial OrdinaryPresentation
open scoped Polynomial

local instance pointKerPrime {A Ω : Type*} [CommRing A] [Field Ω] (β : A →+* Ω) :
    (RingHom.ker β).IsPrime := RingHom.ker_isPrime β

/-- Root extraction at a prescribed prime retains the actual nonzero
tangent of the block, so its unramified stalk test applies at that same
prime. -/
theorem CommonDivisorCover.RawRequest.noncritical_terminal_root {k A : Type*}
    [Field k] [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP A p] {i : ℕ}
    (a : RawRequest i) (y : ℕ → A) (β : A →ₐ[k] AlgebraicClosure k)
    (hroot : ∀ j < i,∃ u : A,u^(p*a.rootPower p)=y j)
    (hv : β (a.block y)≠0) (hy : ¬CriticalAt β (y i)) :
    ∃ g : A,g^a.rootPower p=a.block y ∧ ¬CriticalAt β g := by
  let := β.toRingHom.toAlgebra
  obtain ⟨D,hD⟩ := (noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) _).mp hy
  obtain ⟨l,hl,hcop,t,ht⟩ := a.exists_terminal_root p y hroot
  refine ⟨t^p*y i^l,ht,(noncritical_iff_exists_derivation (k := k) (K := AlgebraicClosure k) _).mpr ⟨D,?_⟩⟩
  have hprod : β (t^p*y i^l)≠0 := fun hz => hv (by
    rw [← ht,map_pow,hz,zero_pow (show a.rootPower p≠0 from (pow_pos hp.out.pos _).ne')])
  rw [map_mul,map_pow,map_pow] at hprod
  have hl' : (l : AlgebraicClosure k)≠0 := fun hz => hcop ((CharP.cast_eq_zero_iff _ p l).mp hz)
  have hy' : β (y i)≠0 := fun hz => right_ne_zero_of_mul hprod (by rw [hz,zero_pow hl.ne'])
  simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,CharP.cast_eq_zero A p,
    zero_mul,mul_zero,add_zero,map_mul,map_pow,map_natCast]
  exact mul_ne_zero (left_ne_zero_of_mul hprod) (mul_ne_zero hl' (mul_ne_zero (pow_ne_zero _ hy') hD))

/-- At most one ordinary ratio can vanish along a fixed prime of the
actual union. Once the zero-ratio sheet is selected, all later endpoints
and ratios at that prime are nonzero. -/
theorem later_ratios_avoid_prime {D : Type*} [CommRing D] (P : Ideal D) [P.IsPrime]
    (e y : ℕ → D) (hprod : ∀ i,e (i+1)*y i=e i)
    (hsheet : ∀ i,y i ∈ P → e (i+1) ∉ P) {i : ℕ} (hi : y i ∈ P)
    {j : ℕ} (hj : i<j) : y j ∉ P := by
  have he : e j ∉ P := by
    induction j, hj using Nat.le_induction with
    | base => exact hsheet i hi
    | succ j _ ih => exact fun h => ih (hprod j ▸ P.mul_mem_right _ h)
  exact fun h => he (hprod j ▸ P.mul_mem_left _ h)

/-- Among ordered disjoint chain blocks, every block after the first
one meeting a vanishing ratio is nonzero at that same prime. -/
theorem late_blocks_avoid_prime {k D : Type*} [Field k] [CommRing D] (P : Ideal D) [P.IsPrime]
    (e y : ℕ → D) (hprod : ∀ i,e (i+1)*y i=e i)
    (hsheet : ∀ i,y i ∈ P → e (i+1) ∉ P) {R : ℕ}
    (b : ℕ → BoundedRatioBlock k R) (hb : BoundedRatioBlock.Ordered b) :
    ∃ t : ℕ,∀ j ≥ t,∀ i ∈ (b j).support,y i ∉ P := by
  by_cases h : ∃ t i,i ∈ (b t).support ∧ y i ∈ P
  · obtain ⟨t,i,hit,hi⟩ := h
    exact ⟨t+1,fun j hj l hl => later_ratios_avoid_prime P e y hprod hsheet hi
      (hb t j hj i hit l hl)⟩
  · exact ⟨0,fun j _ i hi hy => h ⟨j,i,hi,hy⟩⟩

/-- Pointwise Frobenius return passes to the actual localizations at a
prime and its contraction. Numerator and denominator may return at
different depths. -/
theorem stalk_frobenius_return {Ω : Type*} [Field Ω] (S D : Subring Ω) (hSD : S≤D)
    (p : ℕ) [Fact p.Prime] (hret : ∀ x ∈ D,∃ n : ℕ,x^(p^n) ∈ S)
    (Q : Ideal D) [Q.IsPrime] (P : Ideal S) [P.IsPrime]
    (hover : P=Q.comap (Subring.inclusion hSD)) {x : Ω}
    (hx : x ∈ (LocalSubring.ofPrime D Q).toSubring) :
    ∃ n : ℕ,x^(p^n) ∈ (LocalSubring.ofPrime S P).toSubring := by
  obtain ⟨b,hb,hbx⟩ := (mem_stalk_iff D Q).mp hx
  obtain ⟨i,hi⟩ := hret _ b.property
  obtain ⟨j,hj⟩ := hret _ hbx
  have h₁ : (b:Ω)^(p^(i+j)) ∈ S := by
    rw [pow_add,pow_mul]
    exact S.pow_mem hi _
  have h₂ : ((b:Ω)*x)^(p^(i+j)) ∈ S := by
    rw [Nat.add_comm i j,pow_add,pow_mul]
    exact S.pow_mem hj _
  let s : S := ⟨_,h₁⟩
  refine ⟨i+j,(mem_stalk_iff S P).mpr ⟨s,?_,?_⟩⟩
  · intro hs
    rw [hover] at hs
    exact hb ((inferInstance : Q.IsPrime).mem_of_pow_mem _ (show b^(p^(i+j)) ∈ Q from hs))
  · simpa only [s,mul_pow] using h₂

/-- A finite-type normalized block algebra can be incomparable with the
raw affine union. Its image in the normalized marked stalk suffices:
the return of its local units gives a denominator inverse in the chain
subring stalk and hence recovers every normalized element. -/
theorem stage_mem_of_local_unit_return {R B Ω : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.FiniteType R B] [Field Ω] (p : ℕ) [Fact p.Prime] [CharP B p]
    (j : B →+* Ω) (hj : Function.Injective j) (U : Subring Ω) (q : Ideal B) [q.IsMaximal]
    [Finite (B ⧸ q)] [Algebra.IsUnramifiedAt R q]
    (hR : ∀ r : R,j (algebraMap R B r) ∈ U)
    (hret : ∀ b : B,∃ n : ℕ,(j b)^(p^n) ∈ U)
    (hinv : ∀ b : B,b ∉ q → ∃ n : ℕ,((j b)⁻¹)^(p^n) ∈ U) :
    ∀ b : B,j b ∈ U := by
  let C : Subalgebra R B := { U.comap j with algebraMap_mem' := hR }
  let : Algebra.FiniteType C B := .of_restrictScalars_finiteType R C B
  obtain ⟨d,hd⟩ := exists_uniform_frobenius_return (R := C) (B := B) p (fun b => by
    obtain ⟨n,hn⟩ := hret b
    exact ⟨n,⟨b^(p^n),by change j (b^(p^n)) ∈ U; rwa [map_pow]⟩,rfl⟩)
  have hsub : blockFrobeniusOrder R B p d≤C := by
    apply Algebra.adjoin_le
    rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := hd b
    change b^(p^d) ∈ C
    rw [←ha]
    exact a.property
  obtain ⟨c,hc,hclear⟩ := exists_marked_block_denominator (R := R) p d q
  have hcu : j (c : B) ∈ U := hsub c.property
  obtain ⟨n,hn⟩ := hinv c hc
  intro b
  have hz : j (c:B)≠0 := fun h => hc ((hj (h.trans j.map_zero.symm)) ▸ q.zero_mem)
  have hnpos := pow_pos (Fact.out : p.Prime).pos n
  have hci : (j (c:B))⁻¹ ∈ U := by
    have hpow := U.mul_mem (U.pow_mem hcu (p^n-1)) hn
    have hid : j (c:B)^(p^n-1)*((j (c:B))⁻¹)^(p^n)=(j (c:B))⁻¹ := by
      rw [inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hz)]
      rw [show j (c:B)^(p^n) = j (c:B) * j (c:B)^(p^n-1) from
        (mul_pow_sub_one hnpos.ne' (j (c:B))).symm,← mul_assoc,inv_mul_cancel₀ hz,one_mul]
    exact hid ▸ hpow
  have hm : j (c:B)*j b ∈ U := (map_mul j _ _) ▸ (show j ((c:B)*b) ∈ U from hsub (hclear b))
  simpa only [← mul_assoc,inv_mul_cancel₀ hz,one_mul] using U.mul_mem hci hm

/-- At a compatible point, a returned block with nonzero differential
recovers its whole normalized power-field stage inside the raw chain
subring stalk, even when this normalization has no global power
containment in the affine union. -/
theorem normalized_block_stage_in_chain_stalk {k B Ω : Type*} [Field k] [PerfectField k]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.Smooth k B]
    [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime] [CharP B p]
    (S D : Subring Ω) (hSD : S≤D) (hret : ∀ x ∈ D,∃ n : ℕ,x^(p^n) ∈ S)
    (Q : Ideal D) [Q.IsPrime] (P : Ideal S) [P.IsPrime] (hover : P=Q.comap (Subring.inclusion hSD))
    (j : B →ₐ[k] Ω) (hj : Function.Injective j) (β : B →ₐ[k] AlgebraicClosure k)
    [Finite (B ⧸ RingHom.ker β.toRingHom)] [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker β.toRingHom))]
    (h : B) (hh : j h ∈ S) (hc : ¬CriticalAt β h)
    (hconst : ∀ c : k,algebraMap k Ω c ∈ S)
    (hreg : ∀ b : B,j b ∈ (LocalSubring.ofPrime D Q).toSubring)
    (hcenter : ∀ b : B, (⟨j b,hreg b⟩ : (LocalSubring.ofPrime D Q).toSubring) ∈
      IsLocalRing.maximalIdeal _ → β b=0) :
    ∀ b : B,j b ∈ (LocalSubring.ofPrime S P).toSubring := by
  let q := RingHom.ker β.toRingHom
  let T := (LocalSubring.ofPrime D Q).toSubring
  let U := (LocalSubring.ofPrime S P).toSubring
  let f : k[X] →ₐ[k] B := aeval h
  let := f.toRingHom.toAlgebra
  let : IsScalarTower k k[X] B := .of_algebraMap_eq' f.comp_algebraMap.symm
  let : Algebra.FiniteType k[X] B := .of_restrictScalars_finiteType k k[X] B
  let : q.IsMaximal := by
    let := β.toRingHom.toAlgebra
    let : IsScalarTower k B (AlgebraicClosure k) := .of_algebraMap_eq' β.comp_algebraMap.symm
    let := Algebra.IsIntegral.tower_top (S := B) (T := AlgebraicClosure k) k
    exact Algebra.ker_algebraMap_isMaximal_of_isIntegral B (AlgebraicClosure k)
  let : Algebra.IsUnramifiedAt k[X] q := isUnramifiedAt_closed_block_of_noncritical β h rfl hc
  apply stage_mem_of_local_unit_return (R := k[X]) p j.toRingHom hj U q
  · intro r
    apply LocalSubring.le_ofPrime S P
    change j (aeval h r) ∈ S
    induction r using Polynomial.induction_on' with
    | add a b HA HB => simpa only [map_add] using S.add_mem HA HB
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow,j.commutes]
      exact S.mul_mem (hconst c) (S.pow_mem hh n)
  · exact fun b => stalk_frobenius_return S D hSD p hret Q P hover (hreg b)
  · intro b hb
    have hunit : IsUnit (⟨j b,hreg b⟩ : T) := IsLocalRing.notMem_maximalIdeal.mp
      (fun H => hb (hcenter b H))
    exact stalk_frobenius_return S D hSD p hret Q P hover (Submonoid.inv_mem_of_isUnit hunit)

end HereditaryAtomicity.PrimeCounterexample
