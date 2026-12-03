import HereditaryAtomicity.PrimeCounterexample.CommonDivisorCoverOrders
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.FieldTheory.Finite.Extension
import Factorization.PrincipalChainAt

/-! # The finite requests for common-divisor covers

At stage `i` the list runs over all older endpoints, both positive exponents
up to `i`, and all blocks ending in the ratio of stage `i`. A fixed tuple
selects its power and Frobenius return before choosing a sufficiently late
block from its strict chain.
-/

namespace HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover

/-- Zero entries omit a stage from the block; the terminal entry is positive. -/
abbrev RawRequest (i : ℕ) :=
  Fin i × Fin i × Fin i × {e : Fin (i+1) → Fin (i+1) // e (Fin.last i) ≠ 0}

namespace RawRequest

def old {i : ℕ} (a : RawRequest i) := a.1.val
def power {i : ℕ} (a : RawRequest i) := a.2.1.val + 1
def returnDepth {i : ℕ} (a : RawRequest i) := a.2.2.1.val + 1
def exponent {i : ℕ} (a : RawRequest i) (j : ℕ) : ℕ :=
  if hj : j < i+1 then (a.2.2.2.val ⟨j,hj⟩).val else 0

def block {i : ℕ} (a : RawRequest i) {D : Type*} [CommMonoid D] (y : ℕ → D) : D :=
  ∏ j ∈ Finset.range (i+1), y j ^ a.exponent j

/-- The terminal inseparable multiplicity is read from the actual exponent. -/
def rootPower (p : ℕ) {i : ℕ} (a : RawRequest i) := p ^ padicValNat p (a.exponent i)

theorem terminal_pos {i : ℕ} (a : RawRequest i) : 0 < a.exponent i := by
  rw [exponent,dite_eq_left (Nat.lt_succ_self _),Nat.pos_iff_ne_zero]
  intro h
  apply a.2.2.2.property
  exact Fin.ext h

theorem rootPower_dvd_terminal (p : ℕ) {i : ℕ} (a : RawRequest i) :
    a.rootPower p ∣ a.exponent i := pow_padicValNat_dvd

end RawRequest

/-- Each ordinary stage has a genuinely finite list, independently of its
coefficient field and of the set of subrings that will use it. -/
noncomputable def finiteRequests (i : ℕ) : Finset (RawRequest i) := Finset.univ

variable {k : Type*} [Field k] {D : Type*} [CommRing D] [Algebra k D]

/-- The final ordinary ratio occurring in this block. -/
def blockTerminal {R : ℕ} (b : BoundedRatioBlock k R) := b.support.max' b.nonempty

private theorem terminal_strictMono {R : ℕ} {b : ℕ → BoundedRatioBlock k R}
    (h : BoundedRatioBlock.Ordered b) : StrictMono (fun j => blockTerminal (b j)) :=
  fun i j hij => h i j hij _ ((b i).support.max'_mem _) _ ((b j).support.max'_mem _)

/-- The finite list encodes the entire unscaled block and the three chosen
parameters once the terminal stage bounds them. -/
theorem exists_request_for_block {R : ℕ} (b : BoundedRatioBlock k R) (y : ℕ → D)
    {N k₀ d : ℕ} (hN : N < blockTerminal b) (hk₀ : 0 < k₀) (hk : k₀ ≤ blockTerminal b)
    (hd₀ : 0 < d) (hd : d ≤ blockTerminal b) (hR : R ≤ blockTerminal b) :
    ∃ a ∈ finiteRequests (blockTerminal b), a.old = N ∧ a.power = k₀ ∧ a.returnDepth = d ∧
      a.exponent (blockTerminal b) = b.exponent (blockTerminal b) ∧
      b.value y = algebraMap k D b.scalar * a.block y := by
  classical
  let i := blockTerminal b
  let E (j : Fin (i+1)) : Fin (i+1) :=
    if h : j.val ∈ b.support then ⟨b.exponent j.val, Nat.lt_succ_of_le ((b.bounded _ h).2.trans hR)⟩
    else 0
  have hlast : i ∈ b.support := b.support.max'_mem _
  have hterm : E (Fin.last i) ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    change (E (Fin.last i)).val = 0 at h'
    have he : b.exponent i = 0 := by simpa only [E,Fin.val_last,dite_eq_left hlast] using h'
    exact (b.bounded _ hlast).1.ne' he
  let a : RawRequest i := (⟨N,hN⟩,⟨k₀-1,by omega⟩,⟨d-1,by omega⟩,⟨E,hterm⟩)
  have he (j : ℕ) (hj : j < i+1) :
      a.exponent j = if j ∈ b.support then b.exponent j else 0 := by
    by_cases h : j ∈ b.support <;> simp [RawRequest.exponent,a,E,h,hj]
  have hsub : b.support ⊆ Finset.range (i+1) := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (b.support.le_max' _ hj))
  refine ⟨a, Finset.mem_univ _, rfl, Nat.sub_add_cancel hk₀, Nat.sub_add_cancel hd₀, ?_, ?_⟩
  · rw [he i (Nat.lt_succ_self _),ite_eq_left hlast]
  · unfold BoundedRatioBlock.value CharTwoCounterexample.ratioBlock RawRequest.block
    congr 1
    calc
      _ = ∏ j ∈ b.support, y j ^ a.exponent j := Finset.prod_congr rfl
        (fun j hj => by rw [he j (Finset.mem_range.mp (hsub hj)),ite_eq_left hj])
      _ = _ := Finset.prod_subset hsub (fun j hj hnot => by
        rw [he j (Finset.mem_range.mp hj),ite_eq_right hnot,pow_zero])

/-- After a single choice of endpoint power and return depth, arbitrarily
late blocks of every ordered bounded family occur on their own terminal
stage's list. -/
theorem exists_late_request {R : ℕ} (b : ℕ → BoundedRatioBlock k R)
    (h : BoundedRatioBlock.Ordered b) (y : ℕ → D) (N k₀ d cutoff : ℕ)
    (hk : 0 < k₀) (hd : 0 < d) :
    ∃ j ≥ cutoff, ∃ i ≥ cutoff, ∃ a ∈ finiteRequests i,
      a.old = N ∧ a.power = k₀ ∧ a.returnDepth = d ∧
        a.exponent i = (b j).exponent i ∧ i ∈ (b j).support ∧
        (b j).value y = algebraMap k D (b j).scalar * a.block y := by
  let j := cutoff + N + k₀ + d + R + 1
  have hij : j ≤ blockTerminal (b j) := (terminal_strictMono h).id_le j
  obtain ⟨a,ha,hN,hk',hd',hl,he⟩ := exists_request_for_block (b j) y
    (N := N) (k₀ := k₀) (d := d) (by have hje : j = cutoff+N+k₀+d+R+1 := rfl; omega)
    hk (by have hje : j = cutoff+N+k₀+d+R+1 := rfl; omega) hd (by have hje : j = cutoff+N+k₀+d+R+1 := rfl; omega) (by have hje : j = cutoff+N+k₀+d+R+1 := rfl; omega)
  exact ⟨j, by dsimp [j]; omega, blockTerminal (b j), by have hje : j = cutoff+N+k₀+d+R+1 := rfl; omega,
    a,ha,hN,hk',hd',hl,(b j).support.max'_mem _,he⟩

/-- A marked lift bounds the terminal inseparable multiplicity independently
of its ramification index. Thus the gate on the pole of the chosen root
is open for the very request encoded by the late block. -/
theorem exists_firing_request {R : ℕ} (p : ℕ) (hp : 0 < p)
    (b : ℕ → BoundedRatioBlock k R) (hb : BoundedRatioBlock.Ordered b) (y : ℕ → D)
    (N d cutoff : ℕ) (hd : 0 < d) (ord z : ℕ) (hz : 0 < z)
    (endpointSize : ℚ) (he : 7 < endpointSize)
    (hlift : ∀ j ≥ cutoff, ∃ e : ℕ, 0 < e ∧
      (b j).exponent (blockTerminal (b j)) * (e*z) ≤ e*ord) :
    ∃ j ≥ cutoff, ∃ i ≥ cutoff, ∃ a ∈ finiteRequests i,
      a.old = N ∧ a.power = ord/z ∧ a.returnDepth = d ∧
      i ∈ (b j).support ∧ (b j).value y = algebraMap k D (b j).scalar * a.block y ∧
      a.rootPower p ≤ a.power ∧ 6 < (a.power : ℚ) * endpointSize / (a.rootPower p : ℚ) := by
  have hbound (j : ℕ) (hj : cutoff ≤ j) :
      (b j).exponent (blockTerminal (b j)) ≤ ord/z := by
    obtain ⟨e,he',hv⟩ := hlift j hj
    rw [Nat.mul_left_comm] at hv
    exact (Nat.le_div_iff_mul_le hz).mpr (Nat.le_of_mul_le_mul_left hv he')
  have hpos : 0 < ord/z := ((b cutoff).bounded _ ((b cutoff).support.max'_mem _)).1.trans_le
    (hbound cutoff le_rfl)
  let j := cutoff + N + ord/z + d + R + 1
  let i := blockTerminal (b j)
  have hi : j ≤ i := (terminal_strictMono hb).id_le j
  have hj : cutoff ≤ j := by dsimp [j]; omega
  obtain ⟨a,ha,hN,hk,hd',hl,hblock⟩ := exists_request_for_block (b j) y
    (N := N) (k₀ := ord/z) (d := d) (by change N < i; dsimp [j] at hi; omega)
    hpos (by change ord/z ≤ i; dsimp [j] at hi; omega) hd
    (by change d ≤ i; dsimp [j] at hi; omega) (by change R ≤ i; dsimp [j] at hi; omega)
  have hr : a.rootPower p ≤ a.power := by
    rw [hk]
    exact ((Nat.le_of_dvd a.terminal_pos (a.rootPower_dvd_terminal p)).trans_eq hl).trans (hbound j hj)
  have hr' : 0 < (a.rootPower p : ℚ) := by
    exact_mod_cast (pow_pos hp _ : 0 < a.rootPower p)
  refine ⟨j,hj,i,hj.trans hi,a,ha,hN,hk,hd',(b j).support.max'_mem _,hblock,hr,?_⟩
  apply (lt_div_iff₀ hr').mpr
  calc
    (6 : ℚ) * (a.rootPower p : ℚ) < endpointSize * (a.rootPower p : ℚ) :=
      mul_lt_mul_of_pos_right (by linarith) hr'
    _ ≤ endpointSize * (a.power : ℚ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by linarith)
    _ = _ := mul_comm _ _

/-- For algebraic constants, membership of a single Frobenius power already
implies membership of the original constant in the selected subring. -/
theorem constant_mem_of_power_return (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    (S : Subring D) {x : k} (hx : IsIntegral (ZMod p) x) {d : ℕ}
    (hpow : (algebraMap k D x)^(p^d) ∈ S) : algebraMap k D x ∈ S := by
  let n := (minpoly (ZMod p) x).natDegree
  let t := n*(d+1)
  have hn : 0 < n := minpoly.natDegree_pos hx
  have hdt : d ≤ t := by
    have := Nat.le_mul_of_pos_left (d+1) hn
    omega
  have hdvd := (minpoly.irreducible hx).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
    (show n ∣ t from dvd_mul_right _ _)
  have hfix : x^(p^t) = x := by
    have h := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval (ZMod p) x)
    simpa [Nat.card_zmod,sub_eq_zero] using h
  have he : (algebraMap k D x)^(p^t) ∈ S := by
    replace hpow := S.pow_mem hpow (p^(t-d))
    rwa [← pow_mul,← pow_add,Nat.add_sub_of_le hdt] at hpow
  simpa only [← map_pow,hfix] using he

/-- The Frobenius exponent is fixed from the chosen endpoint before the
stage of the block is selected. This produces the unscaled scheduled block
inside the same subring, together with the required old power. -/
theorem exists_firing_request_in_subring {R : ℕ} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    [Algebra.IsAlgebraic (ZMod p) k] (S : Subring D) (e₀ : D)
    (hreturn : ∀ x : D, ∃ d : ℕ, x^(p^d) ∈ S)
    (b : ℕ → BoundedRatioBlock k R) (hb : BoundedRatioBlock.Ordered b) (y : ℕ → D)
    (hbS : ∀ j, (b j).value y ∈ S) (N cutoff ord z : ℕ) (hz : 0 < z)
    (endpointSize : ℚ) (he : 7 < endpointSize)
    (hlift : ∀ j ≥ cutoff, ∃ e : ℕ, 0 < e ∧
      (b j).exponent (blockTerminal (b j)) * (e*z) ≤ e*ord) :
    ∃ d : ℕ, 0 < d ∧ (e₀^(ord/z))^(p^d) ∈ S ∧
      ∀ cutoff' ≥ cutoff, ∃ i ≥ cutoff', ∃ a ∈ finiteRequests i,
        a.old = N ∧ a.power = ord/z ∧ a.returnDepth = d ∧ a.block y ∈ S ∧
          a.rootPower p ≤ a.power ∧ 6 < (a.power : ℚ)*endpointSize/(a.rootPower p : ℚ) := by
  obtain ⟨d,hd⟩ := hreturn (e₀^(ord/z))
  refine ⟨d+1,Nat.succ_pos _,by simpa [pow_succ,pow_mul] using S.pow_mem hd p,?_⟩
  intro cutoff' hcut
  obtain ⟨j,_,i,hi,a,ha,hN,hk,hd',_,hblock,hr,hfire⟩ := exists_firing_request p
    (Fact.out : p.Prime).pos b hb y N (d+1) cutoff' (Nat.succ_pos _) ord z hz endpointSize he
    (fun j hj => hlift j (hcut.trans hj))
  have hc : algebraMap k D (b j).scalar⁻¹ ∈ S := by
    obtain ⟨q,hq⟩ := hreturn (algebraMap k D (b j).scalar⁻¹)
    exact constant_mem_of_power_return p S (Algebra.IsAlgebraic.isAlgebraic _).isIntegral hq
  have h := S.mul_mem hc (hbS j)
  rw [hblock,← mul_assoc,← map_mul,inv_mul_cancel₀ (b j).scalar_ne,map_one,one_mul] at h
  exact ⟨i,hi,a,ha,hN,hk,hd',h,hr,hfire⟩

/-- The block family is extracted from a strict chain starting at the
specified minimizing tuple entry. Each block lies in this subring and
divides that same entry in the ambient ring. -/
theorem exists_ordered_dividing_blocks [IsDomain D] (p : ℕ) [Fact p.Prime] [CharP D p]
    [Algebra (ZMod p) D] (S : Subring D) (f : S) (hf : Factorization.HasStrictPrincipalIdealChainAt f)
    (L : NonnegativeAdditiveLength D) (y : ℕ → D)
    (hy : ∀ i, 0 < L.degree (y i))
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (hsmall : HasSmallBlockDivisors L k y f) :
    ∃ R : ℕ, ∃ b : ℕ → BoundedRatioBlock k R, BoundedRatioBlock.Ordered b ∧
      ∀ j, (b j).value y ∈ S ∧ (b j).value y ∣ (f : D) := by
  classical
  obtain ⟨x,hinit,hx,hmono⟩ := hf
  have hstep n := (Ideal.span_singleton_lt_span_singleton.mp (hmono (Nat.lt_succ_self n))).2
  choose a ha hxa using hstep
  have hxD (n) : (x n : D) ≠ 0 := fun h => hx n (Subtype.ext h)
  have hrec (n) : (x n : D) = (x (n+1) : D) * (a n : D) := congrArg Subtype.val (hxa n)
  have haD (n) : (a n : D) ≠ 0 := right_ne_zero_of_mul (hrec n ▸ hxD n)
  have hpos (n) : 0 < L.degree (a n : D) := by
    apply lt_of_le_of_ne (L.nonneg _ (haD n))
    intro he
    exact ha n (subring_isUnit_of_integral S _ (fun h => haD n (congrArg Subtype.val h))
      (hconst _ (haD n) he.symm))
  have hsmall' : HasSmallBlockDivisors L k y (x 0 : D) := hinit ▸ hsmall
  obtain ⟨R,b,φ,_,hb,hrat⟩ := exists_ordered_blocks_of_chain L y (fun n => (x n : D))
    (fun n => (a n : D)) hy hxD hpos hrec hsmall'
  have hdiv (n : ℕ) : (x n : D) ∣ (x 0 : D) := by
    induction n with
    | zero => exact dvd_rfl
    | succ n ih => exact Dvd.dvd.trans ⟨a n,hrec n⟩ ih
  refine ⟨R,b,hb,fun j => ?_⟩
  rw [hrat,← hinit]
  exact ⟨(a (φ j)).property,(show (a (φ j) : D) ∣ (x (φ j) : D) from
    ⟨x (φ j+1),(hrec _).trans (mul_comm ..)⟩).trans (hdiv _)⟩

/-- Select the common endpoint power for the entire tuple before choosing
its minimizing chain, and choose its return depth before selecting a firing
stage. The last inequality is preserved under all later ramification. -/
theorem exists_common_firing_stage {κ : Type*} [IsDomain D] (p : ℕ) [Fact p.Prime]
    [CharP D p] [Algebra (ZMod p) D] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    (S : Subring D) (F : Finset S) (hF : F.Nonempty)
    (hchain : ∀ f ∈ F, Factorization.HasStrictPrincipalIdealChainAt f)
    (P : Set κ) (hP : P.Nonempty) (ord : S → κ → ℕ) (z : κ → ℕ) (hz : ∀ v ∈ P, 0 < z v)
    (e₀ : D) (N : ℕ) (L : NonnegativeAdditiveLength D) (y : ℕ → D)
    (hy : ∀ i, 0 < L.degree (y i)) (endpointSize : ℚ) (he : 7 < endpointSize)
    (hconst : ∀ x : D, x ≠ 0 → L.degree x = 0 → IsIntegral (ZMod p) x)
    (hsmall : ∀ f ∈ F, HasSmallBlockDivisors L k y (f : D))
    (hreturn : ∀ x : D, ∃ d : ℕ, x^(p^d) ∈ S)
    (hlift : ∀ f ∈ F, ∀ v ∈ P, ∀ {R : ℕ} (b : ℕ → BoundedRatioBlock k R),
      BoundedRatioBlock.Ordered b → (∀ j, (b j).value y ∣ (f : D)) →
      ∃ cut : ℕ, ∀ j ≥ cut, ∃ e : ℕ, 0 < e ∧
        (b j).exponent (blockTerminal (b j))*(e*z v) ≤ e*ord f v) :
    ∃ k₀ : ℕ, (∀ f ∈ F, ∀ v ∈ P, k₀*z v ≤ ord f v) ∧
      ∃ f₀ ∈ F, ∃ v₀ ∈ P, (∀ e : ℕ, 0<e → e*ord f₀ v₀-e*(k₀*z v₀) < e*z v₀) ∧
        ∃ d : ℕ, 0<d ∧ (e₀^k₀)^(p^d) ∈ S ∧
          ∀ cut, ∃ i ≥ cut, ∃ a ∈ finiteRequests i,
            a.old=N ∧ a.power=k₀ ∧ a.returnDepth=d ∧ a.block y ∈ S ∧
            a.rootPower p ≤ k₀ ∧ 6 < (k₀ : ℚ)*endpointSize/(a.rootPower p : ℚ) := by
  obtain ⟨k₀,hall,f₀,hf,v₀,hv,hres,_,hram⟩ :=
    exists_endpoint_exponent (F : Set S) P hF hP ord z hz
  have hfloor : ord f₀ v₀ / z v₀ = k₀ := by
    apply Nat.div_eq_of_lt_le
    · exact hall _ hf _ hv
    · have hh := hall _ hf _ hv
      rw [Nat.add_one_mul]
      omega
  obtain ⟨R,b,hb,hbS⟩ := exists_ordered_dividing_blocks (k := k) p S f₀ (hchain f₀ hf)
    L y hy hconst (hsmall f₀ hf)
  obtain ⟨cut,hcut⟩ := hlift f₀ hf v₀ hv b hb (fun j => (hbS j).2)
  obtain ⟨d,hd,hpow,hserve⟩ := exists_firing_request_in_subring p S e₀ hreturn b hb y
    (fun j => (hbS j).1) N cut (ord f₀ v₀) (z v₀) (hz _ hv) endpointSize he hcut
  rw [hfloor] at hpow hserve
  refine ⟨k₀,hall,f₀,hf,v₀,hv,hram,d,hd,hpow,?_⟩
  intro limit
  obtain ⟨i,hi,a,ha,hN,hk,hdepth,hmem,hroot,hpole⟩ := hserve (max cut limit) (le_max_left ..)
  exact ⟨i,(le_max_right ..).trans hi,a,ha,hN,hk,hdepth,hmem,hk ▸ hroot,hk ▸ hpole⟩

end HereditaryAtomicity.PrimeCounterexample.CommonDivisorCover
