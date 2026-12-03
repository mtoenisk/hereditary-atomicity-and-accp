import HereditaryAtomicity.PrimeCounterexample.NonnormalPoweredOrder
import HereditaryAtomicity.PrimeCounterexample.NonnormalRawCoverAssembly

/-! # Serving one request on the literal partially normalized cover -/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

open Polynomial IntermediateField
open scoped Polynomial IntermediateField

/-- The powered order in the chosen root field itself serves the
request. Its field, both raw coordinates, the conductor saturation,
old-field contraction and the size gap all refer to this one choice. -/
theorem exists_firing_order_in_chosen_field {k K Ω : Type*} [Field k] [Field K] [Field Ω]
    [Algebra k[X] K] [Algebra k[X] Ω] [Algebra K Ω] [IsScalarTower k[X] K Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP Ω p]
    (A : Subalgebra k[X] K) [IsFractionRing A K] [Module.Finite k[X] A]
    (hold : partialOrder A (integralClosure k[X] K)≤A) {i : ℕ} (a : RawRequest i)
    (e h : A) (he : e≠0) (t g : K) (s m n : ℕ)
    (ht : t^a.rootPower p=(e:K)^a.power) (hg : g^a.rootPower p=(h:K))
    (u w : Ω) (huw : u*w=algebraMap K Ω t)
    (hs : u^m+w^n=algebraMap K Ω (1+g^(p^s)-g))
    (hm : 0<m) (hn : 0<n) (hpL : p<m+n) (hL : (m+n).Prime)
    (hnQ : p^a.returnDepth ∣ n)
    [Algebra.IsSeparable K K⟮u⟯] (hdeg : Module.finrank K K⟮u⟯=m+n)
    [Algebra k[X] K⟮u⟯] [IsScalarTower k[X] K K⟮u⟯] [IsScalarTower k[X] K⟮u⟯ Ω]
    [FaithfulSMul k[X] K⟮u⟯] [Module.Finite k[X] (integralClosure k[X] K⟮u⟯)]
    (small : K⟮u⟯ → Prop)
    (hgap : ∀ b : K⟮u⟯, IsIntegral k[X] (b:Ω) → small b → (b:Ω) ∈ (algebraMap K Ω).range) :
    ∃ D : Subalgebra k[X] K⟮u⟯, Module.Finite k[X] D ∧ IsFractionRing D K⟮u⟯ ∧
      (∀ M : MaximalSpectrum D,algebraMap k[X] D X ∈ M.asIdeal →
        IsIntegrallyClosed (LocalSubring.ofPrime D.toSubring M.asIdeal).toSubring) ∧
      (∀ t : K,algebraMap K K⟮u⟯ t ∈ D ↔ t ∈ A) ∧
      (∀ b : D,small (b:K⟮u⟯) → ∃ c : A,algebraMap K K⟮u⟯ c=(b:K⟮u⟯)) ∧
      ∃ row : ChosenRootRow p ((D.map (IsScalarTower.toAlgHom k[X] K⟮u⟯ Ω)).toSubring)
        (algebraMap K Ω (e:K)) (algebraMap K Ω (h:K)) a,
        row.X=u ∧ row.Y=w ∧ row.Y ∈ K⟮u⟯ ∧ row.T=algebraMap K Ω t ∧ row.g=algebraMap K Ω g ∧
          row.s=s ∧ row.m=m ∧ row.n=n := by
  let E := K⟮u⟯
  let x := AdjoinSimple.gen K u
  let : FiniteDimensional K E := Module.finite_of_finrank_pos (hdeg ▸ hL.pos)
  have ht₀ : t≠0 := fun ht₀ => pow_ne_zero _ (show (e:K)≠0 from fun h => he (Subtype.ext h))
    (ht.symm.trans (by rw [ht₀]; exact zero_pow (pow_pos hp.out.pos _).ne'))
  have hu : u≠0 := left_ne_zero_of_mul (huw.trans_ne ((map_ne_zero_iff _ (algebraMap K Ω).injective).mpr ht₀))
  let y : E := algebraMap K E t/x
  have hy : (y:Ω)=w := by
    change algebraMap K Ω t / u=w
    exact (div_eq_iff hu).mpr (huw.symm.trans (mul_comm ..))
  have hgen : K⟮x,y⟯=⊤ := by
    apply top_unique
    have hx : K⟮x⟯=(⊤ : IntermediateField K E) := by
      apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map,IntermediateField.fieldRange_val]
      rfl
    rw [← hx]
    exact IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin K _ (Set.mem_insert ..))
  have h₁ : x*y=algebraMap K E t := Subtype.ext (by change u*(y:Ω)=algebraMap K Ω t; rwa [hy])
  have h₂ : x^m+y^n=1+(algebraMap K E g)^(p^s)-algebraMap K E g := Subtype.ext (by
    change u^m+(y:Ω)^n=1+(algebraMap K Ω g)^(p^s)-algebraMap K Ω g
    simpa only [hy,map_add,map_sub,map_one,map_pow] using hs)
  have h₃ : (algebraMap K E t)^a.rootPower p=algebraMap A E (e^a.power) := by
    rw [← map_pow,ht,IsScalarTower.algebraMap_apply A K E]
    rfl
  have h₄ : (algebraMap K E g)^a.rootPower p=algebraMap A E h := by
    rw [← map_pow,hg,IsScalarTower.algebraMap_apply A K E]
    rfl
  obtain ⟨hxD,hyD,_,_,hfin,hfrac,hnorm,hcon⟩ := powered_partial_order (K := K) p A
    (e^a.power) h (padicValNat p (a.exponent i)) s m n (pow_ne_zero _ he) hm hn h₃ h₄ h₁ h₂ hgen hdeg hold
  let B := x^a.rootPower p
  let C := y^a.rootPower p
  let W := (Algebra.adjoin A ({B,C} : Set E)).restrictScalars k[X]
  let D := partialOrder W (integralClosure k[X] E)
  let j := IsScalarTower.toAlgHom k[X] E Ω
  refine ⟨D,hfin,hfrac,hnorm,hcon,?_,⟨{
    X := u, Y := w, T := algebraMap K Ω t, g := algebraMap K Ω g
    s := s, m := m, n := n, endpoint_root := ?_, block_root := ?_, product := huw, relation := ?_
    X_mem := ?_, Y_mem := ?_, prime_degree := hL, large_degree := hpL, n_pos := hn, return_dvd := hnQ },
    rfl,rfl,hy ▸ y.property,rfl,rfl,rfl,rfl,rfl⟩⟩
  · intro b hb
    have hi : IsIntegral k[X] (b:E) := b.property.1
    obtain ⟨c,hc⟩ := hgap b ((isIntegral_algHom_iff j j.injective).mpr hi) hb
    have hc' : algebraMap K E c=(b:E) := Subtype.ext hc
    exact ⟨⟨c,(hcon c).mp (hc' ▸ b.property)⟩,hc'⟩
  · rw [← map_pow,ht,map_pow]
  · rw [← map_pow,hg]
  · simpa only [map_add,map_sub,map_one,map_pow] using hs
  · exact ⟨B,hxD,rfl⟩
  · exact ⟨C,hyD,by change (y:Ω)^a.rootPower p=w^a.rootPower p; rw [hy]⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
