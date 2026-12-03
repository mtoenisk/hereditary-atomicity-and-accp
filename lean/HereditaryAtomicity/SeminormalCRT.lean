import HereditaryAtomicity.Subintegral

/-!
# Semilocal residue representatives in subintegral extensions

The residue-field isomorphism gives one representative at each maximal ideal.
The Chinese remainder theorem combines those finitely many representatives,
giving the actual inclusion of every subintegral intermediate algebra in R+Jac B.
-/

noncomputable section
namespace HereditaryAtomicity

/-- Subintegrality supplies actual base-ring representatives at every maximal
ideal of the extension, without a locality assumption. -/
theorem IsSubintegral.exists_residue_representative_at
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (h : IsSubintegral (algebraMap R S)) (q : Ideal S) [q.IsMaximal] (x : S) :
    ∃ r : R, x - algebraMap R S r ∈ q := by
  let q' : PrimeSpectrum S := ⟨q, inferInstance⟩
  let p := q.comap (algebraMap R S)
  let : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ h.isIntegral _
  obtain ⟨y, hy⟩ := (h.residue_bijective q').surjective (algebraMap S q.ResidueField x)
  obtain ⟨r, hr⟩ := p.algebraMap_residueField_surjective y
  refine ⟨r, ?_⟩
  apply (Ideal.algebraMap_residueField_eq_zero (I := q)).mp
  rw [map_sub]
  rw [← Ideal.ResidueField.map_algebraMap p q (algebraMap R S) rfl r, hr, hy]
  exact sub_self _

/-- The representative over a fixed base maximal ideal works at every prime
above it, by the actual injectivity of the spectral map. -/
theorem IsSubintegral.exists_residue_representative_fiber
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (h : IsSubintegral (algebraMap R S)) (M : MaximalSpectrum R) (x : S) :
    ∃ r : R, ∀ Q : Ideal S, Q.IsPrime → Q.comap (algebraMap R S) = M.asIdeal →
      x - algebraMap R S r ∈ Q := by
  let : Algebra.IsIntegral R S := algebraMap_isIntegral_iff.mp h.isIntegral
  obtain ⟨q, hq⟩ := h.spectrum_bijective.surjective
    (⟨M.asIdeal, M.isMaximal.isPrime⟩ : PrimeSpectrum R)
  have hqm : q.asIdeal.under R = M.asIdeal := congrArg PrimeSpectrum.asIdeal hq
  let : q.asIdeal.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under q.asIdeal
    (hqm.symm ▸ M.isMaximal)
  obtain ⟨r, hr⟩ := h.exists_residue_representative_at q.asIdeal x
  refine ⟨r, ?_⟩
  intro Q hQ hQM
  have heq : (⟨Q, hQ⟩ : PrimeSpectrum S) = q := by
    apply h.spectrum_bijective.injective
    apply PrimeSpectrum.ext
    exact hQM.trans hqm.symm
  have hQq : Q = q.asIdeal := congrArg PrimeSpectrum.asIdeal heq
  rw [hQq]
  exact hr

/-- Over a semilocal base, every actual subintegral intermediate algebra lies
in the Jacobson residue pullback. No dimension or finite-normalization assumption. -/
theorem semilocal_subintegral_le_jacobsonExtension
    (R : Type*) [CommRing R] [Finite (MaximalSpectrum R)]
    {B : Type*} [CommRing B] [Algebra R B] [Nontrivial B] [Algebra.IsIntegral R B]
    (C : Subalgebra R B) (hC : IsSubintegral (algebraMap R C)) :
    C ≤ jacobsonExtension R := by
  classical
  let : Algebra.IsIntegral C B := Algebra.IsIntegral.tower_top (R := R)
  intro x hx
  choose r hr using fun M : MaximalSpectrum R =>
    hC.exists_residue_representative_fiber M (⟨x, hx⟩ : C)
  have hcop : Pairwise (fun M N : MaximalSpectrum R => IsCoprime M.asIdeal N.asIdeal) := by
    intro M N hMN
    exact Ideal.isCoprime_of_isMaximal (fun h => hMN (MaximalSpectrum.ext h))
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hcop r
  refine ⟨a, Ideal.mem_sInf.mpr ?_⟩
  rintro P ⟨_, hP⟩
  let : P.IsMaximal := hP
  let Q := P.comap (algebraMap C B)
  let : Q.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
    (algebraMap_isIntegral_iff.mpr inferInstance) P
  let M : MaximalSpectrum R := ⟨Q.comap (algebraMap R C),
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hC.isIntegral Q⟩
  have hxr : (⟨x, hx⟩ : C) - algebraMap R C (r M) ∈ Q :=
    hr M Q (inferInstance : Q.IsPrime) rfl
  have hra : algebraMap R C (a - r M) ∈ Q := ha M
  have hxa : (⟨x, hx⟩ : C) - algebraMap R C a ∈ Q := by
    convert Q.sub_mem hxr hra using 1
    rw [map_sub]
    ring
  exact hxa

/-- The true subintegral closure is contained in the semilocal Jacobson pullback. -/
theorem semilocal_seminormalization_le_jacobsonExtension
    (R : Type*) [CommRing R] [Finite (MaximalSpectrum R)]
    {B : Type*} [CommRing B] [Algebra R B] [Nontrivial B] [Algebra.IsIntegral R B] :
    seminormalization R B ≤ jacobsonExtension R :=
  sSup_le fun C hC => semilocal_subintegral_le_jacobsonExtension R C hC

end HereditaryAtomicity
