import Compression
import ShearModes

/-!
# The cost of deleting coordinates

Extend each eigenvector of a principal block by zero. Its image splits
orthogonally into the retained eigenvalue times the vector and the
discarded component. Parseval's identity in each discarded row bounds
the total squared norm of those components.
-/

noncomputable section
namespace SpectralGap
open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} {U : Matrix ι ι ℝ} {p : ι → ℝ}

private lemma col_unit (hu : Uᵀ * U = 1) (i : ι) : ∑ j, (U j i)^2 = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hu
  simpa [Matrix.mul_apply, sq] using h

omit [Fintype κ] in
private lemma row_parseval (W : Matrix κ ι ℝ) (hu : Uᵀ * U = 1) (j : κ) :
    ∑ i, ((W * U) j i)^2 = ∑ i, (W j i)^2 := by
  have h : (W * U) * (W * U)ᵀ = W * Wᵀ := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc W U, mul_eq_one_comm.mp hu,
      Matrix.mul_one]
  have he := congrArg (fun M : Matrix κ κ ℝ => M j j) h
  simpa only [Matrix.mul_apply, transpose_apply, sq] using he

omit [DecidableEq ι] in
private lemma lifted_column (i : ι) (r : ι ⊕ κ) :
    (A *ᵥ Sum.elim (fun j => U j i) (fun _ => 0)) r =
      ∑ j, A r (Sum.inl j) * U j i := by
  rw [mulVec_apply, dotProduct, Fintype.sum_sum_type]
  simp

/-- A direct estimate for an arbitrary orthonormal eigenbasis of the
retained block. The constant R bounds the squared row norm. -/
theorem leakage_bound {R : ℝ}
    (hl : ∀ x : ι ⊕ κ → ℝ, 100 * ∑ j, (x j)^2 ≤ ∑ j, ((A *ᵥ x) j)^2)
    (hr : ∀ j : κ, ∑ k, (A (Sum.inr j) k)^2 ≤ R)
    (hu : Uᵀ * U = 1) (he : A.toBlocks₁₁ * U = U * diagonal p) :
    ∃ loss : ι → ℝ, (∀ i, 0 ≤ loss i) ∧ (∀ i, 100 ≤ (p i)^2 + loss i) ∧
      ∑ i, loss i ≤ (Fintype.card κ : ℝ) * R := by
  let loss := fun i => ∑ j, ((A.toBlocks₂₁ * U) j i)^2
  refine ⟨loss, fun i => sum_nonneg (fun j _ => sq_nonneg _), ?_, ?_⟩
  · intro i
    let x : ι ⊕ κ → ℝ := Sum.elim (fun j => U j i) (fun _ => 0)
    have hx : ∑ j, (x j)^2 = 1 := by
      rw [Fintype.sum_sum_type]
      simp [x, col_unit hu i]
    have hy (j : ι) : (A *ᵥ x) (Sum.inl j) = U j i * p i := by
      unfold x
      rw [lifted_column]
      change (A.toBlocks₁₁ * U) j i = _
      rw [he, mul_diagonal]
    have hz (j : κ) : (A *ᵥ x) (Sum.inr j) = (A.toBlocks₂₁ * U) j i := lifted_column i _
    have h := hl x
    rw [hx, mul_one, Fintype.sum_sum_type] at h
    simp only [hy, hz, mul_pow, ← Finset.sum_mul, col_unit hu i, one_mul] at h
    exact h
  · unfold loss
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : κ, R := by
        refine sum_le_sum (fun j _ => ?_)
        rw [row_parseval A.toBlocks₂₁ hu j]
        have hh := hr j
        rw [Fintype.sum_sum_type] at hh
        exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans hh
      _ = _ := by simp

theorem leakage {B : ℝ}
    (hl : ∀ x : ι ⊕ κ → ℝ, 100 * ∑ j, (x j)^2 ≤ ∑ j, ((A *ᵥ x) j)^2)
    (hr : ∀ j : κ, ∑ k, (A (Sum.inr j) k)^2 ≤ B^2)
    (hu : Uᵀ * U = 1) (he : A.toBlocks₁₁ * U = U * diagonal p) :
    ∃ loss : ι → ℝ, (∀ i, 0 ≤ loss i) ∧ (∀ i, 100 ≤ (p i)^2 + loss i) ∧
      ∑ i, loss i ≤ (Fintype.card κ : ℝ) * B^2 :=
  leakage_bound hl hr hu he

/-- A positive semidefinite compression with unit diagonal has nonnegative
eigenvalues whose sum is the number of retained coordinates. -/
theorem retained_spectrum {M : Matrix ι ι ℝ} {m : ι → ℝ}
    (hm : M.PosSemidef) (hdiag : ∀ i, M i i = 1) (hu : Uᵀ * U = 1)
    (he : M * U = U * diagonal m) :
    (∀ i, 0 ≤ m i) ∧ ∑ i, m i = (Fintype.card ι : ℝ) := by
  have h : Uᴴ * M * U = diagonal m := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, he, ← Matrix.mul_assoc,
      hu, Matrix.one_mul]
  have hp := hm.conjTranspose_mul_mul_same U
  rw [h, posSemidef_diagonal_iff] at hp
  refine ⟨hp, ?_⟩
  rw [← trace_diagonal, ← h, trace_mul_comm, ← Matrix.mul_assoc,
    conjTranspose_eq_transpose_of_trivial, mul_eq_one_comm.mp hu, Matrix.one_mul]
  simp [Matrix.trace, hdiag]

/-- The compression estimate with no loss variables left in the hypotheses. -/
theorem leakage_gap {R : ℝ} {M V : Matrix ι ι ℝ} {m : ι → ℝ}
    (hl : ∀ x : ι ⊕ κ → ℝ, 100 * ∑ j, (x j)^2 ≤ ∑ j, ((A *ᵥ x) j)^2)
    (hr : ∀ j : κ, ∑ k, (A (Sum.inr j) k)^2 ≤ R)
    (hc : (Fintype.card κ : ℝ) * R ≤ (Fintype.card ι : ℝ) * 10)
    (hu : Uᵀ * U = 1) (he : A.toBlocks₁₁ * U = U * diagonal p)
    (hm : M.PosSemidef) (hdiag : ∀ i, M i i = 1)
    (hv : Vᵀ * V = 1) (hf : M * V = V * diagonal m)
    (H : ℝ → ℝ) (hb : ∀ y, 1 ≤ y → Real.log y / 2 ≤ H y ∧ H y ≤ Real.log y / 2 + 1) :
    3 * (Fintype.card ι : ℝ) / 10 ≤
      (∑ i, H (1 + p i ^ 2)) - ∑ i, H (1 + m i ^ 2) := by
  obtain ⟨loss, h₁, h₂, h₃⟩ := leakage_bound hl hr hu he
  obtain ⟨h₄,h₅⟩ := retained_spectrum hm hdiag hv hf
  exact compressed_gap p m loss h₁ h₂ (h₃.trans hc) h₄ h₅.le H hb

private lemma spectral_basis {M : Matrix ι ι ℝ} (hm : M.IsHermitian) :
    ∃ (U : Matrix ι ι ℝ) (p : ι → ℝ), Uᵀ * U = 1 ∧ M * U = U * diagonal p := by
  let W := hm.eigenvectorUnitary
  have hu := Unitary.coe_star_mul_self W
  refine ⟨W, hm.eigenvalues, ?_, ?_⟩
  · rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
  · have ht : M = (W : Matrix ι ι ℝ) * diagonal hm.eigenvalues * star (W : Matrix ι ι ℝ) := by
      simpa [W, Unitary.conjStarAlgAut_apply] using hm.spectral_theorem
    conv_lhs => rw [ht]
    rw [Matrix.mul_assoc _ (star (W : Matrix ι ι ℝ)), hu, Matrix.mul_one]

/-- The physical half-system spectrum, counted with multiplicities,
can be read from an orthogonal diagonalization of the coupling. -/
theorem half_spectral_sum {M : Matrix ι ι ℝ} (hu : Uᵀ * U = 1)
    (he : M * U = U * diagonal p) (H : ℝ → ℝ) :
    ((shearModes (doubleShear M) (leftHalf ι)).map H).sum = ∑ i, H (1 + p i ^ 2) := by
  have hh : (1 + M^2) * U = U * diagonal (fun i => 1 + p i ^ 2) := by
    rw [Matrix.add_mul, Matrix.one_mul, pow_two, Matrix.mul_assoc M M, he,
      ← Matrix.mul_assoc M U, he, Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [← diagonal_add, diagonal_one, Matrix.mul_add, Matrix.mul_one, pow_two]
  have hc : (1 + M^2).charpoly = (diagonal fun i => 1 + p i ^ 2).charpoly := by
    calc
      _ = ((1 + M^2) * U * Uᵀ).charpoly := by
        rw [Matrix.mul_assoc, mul_eq_one_comm.mp hu, Matrix.mul_one]
      _ = _ := by rw [hh, charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hr : (∏ i, (Polynomial.X - Polynomial.C (1+p i^2))).roots =
      (univ : Finset ι).val.map (fun i => 1+p i^2) := by
    simpa only [Multiset.map_map, Function.comp_def, Finset.prod] using
      Polynomial.roots_multiset_prod_X_sub_C
        ((univ : Finset ι).val.map (fun i => 1+p i^2))
  rw [left_half_modes, hc, charpoly_diagonal, hr, Multiset.map_map]
  rfl

/-- A direct entropy bound for the retained half-system spectra.
The two original operators may be expressed on different bases. -/
theorem shear_leakage_gap {R : ℝ} {M : Matrix ι ι ℝ}
    (ha : A.IsSymm)
    (hl : ∀ x : ι ⊕ κ → ℝ, 100 * ∑ j, (x j)^2 ≤ ∑ j, ((A *ᵥ x) j)^2)
    (hr : ∀ j : κ, ∑ k, (A (Sum.inr j) k)^2 ≤ R)
    (hc : (Fintype.card κ : ℝ) * R ≤ (Fintype.card ι : ℝ) * 10)
    (hm : M.PosSemidef) (hdiag : ∀ i, M i i = 1)
    (H : ℝ → ℝ) (hb : ∀ y, 1 ≤ y → Real.log y / 2 ≤ H y ∧ H y ≤ Real.log y / 2 + 1) :
    3 * (Fintype.card ι : ℝ) / 10 ≤
      ((shearModes (doubleShear A.toBlocks₁₁) (leftHalf ι)).map H).sum -
        ((shearModes (doubleShear M) (leftHalf ι)).map H).sum := by
  have ha' : A.toBlocks₁₁.IsHermitian := isHermitian_iff_isSymm.mpr (ha.submatrix Sum.inl)
  obtain ⟨U,p,hu,he⟩ := spectral_basis ha'
  obtain ⟨V,m,hv,hf⟩ := spectral_basis hm.isHermitian
  rw [half_spectral_sum hu he, half_spectral_sum hv hf]
  exact leakage_gap hl hr hc hu he hm hdiag hv hf H hb

end SpectralGap
end

#print axioms SpectralGap.leakage
#print axioms SpectralGap.retained_spectrum
#print axioms SpectralGap.leakage_gap
#print axioms SpectralGap.half_spectral_sum
#print axioms SpectralGap.shear_leakage_gap
