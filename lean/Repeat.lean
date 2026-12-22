import Skew

/-!
# Independent copies on a repeated cut

The same set of sites in all copies carries a restriction of the precision
and its inverse to two block diagonal matrices. Their determinants are powers
of the original principal determinants, so the spectral order-two entropy
is additive. The empty cut and zero copies are included.
-/

noncomputable section
open Matrix Finset
namespace GaussianLoops.Tilt

variable {ι : Type*}

/-- The second coordinate labels the independent copy. -/
def copies (n : ℕ) (K : Matrix ι ι ℝ) : Matrix (ι × Fin n) (ι × Fin n) ℝ :=
  Matrix.blockDiagonal (fun _ : Fin n => K)

/-- Select the same sites in each copy. -/
def repeatedCut (n : ℕ) (A : Finset ι) : Finset (ι × Fin n) :=
  A ×ˢ (univ : Finset (Fin n))

variable [Fintype ι] {M : Matrix ι ι ℝ}

theorem copies_pos (n : ℕ) (hk : M.PosDef) : (copies n M).PosDef := by
  rw [copies, ← Matrix.kronecker_one]
  exact hk.kronecker PosDef.one

variable [DecidableEq ι]

theorem copies_det (n : ℕ) (K : Matrix ι ι ℝ) : (copies n K).det = K.det ^ n := by
  rw [copies, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- This also holds with the zero inverse convention for singular matrices. -/
theorem copies_inv (n : ℕ) (K : Matrix ι ι ℝ) : (copies n K)⁻¹ = copies n K⁻¹ := by
  by_cases h : IsUnit K.det
  · apply Matrix.inv_eq_right_inv
    rw [copies, copies, ← Matrix.blockDiagonal_mul]
    simp only [Matrix.mul_nonsing_inv K h]
    exact Matrix.blockDiagonal_one
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    have hs : ¬IsUnit (copies (n+1) K).det := by
      rw [copies_det, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at h
      simp [h]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hs,
      Matrix.nonsing_inv_apply_not_isUnit _ h]
    exact Matrix.blockDiagonal_zero.symm

private def cutIndex (n : ℕ) (A : Finset ι) : (↥A × Fin n) ≃ ↥(repeatedCut n A) where
  toFun p := ⟨(p.1.val, p.2), Finset.mem_product.mpr ⟨p.1.property, mem_univ p.2⟩⟩
  invFun q := (⟨q.val.1, (Finset.mem_product.mp q.property).1⟩, q.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] in
/-- Principal determinants multiply on a repeated cut. -/
theorem copies_restrict_det (n : ℕ) (K : Matrix ι ι ℝ) (A : Finset ι) :
    ((copies n K).submatrix (Subtype.val : ↥(repeatedCut n A) → ι × Fin n) Subtype.val).det =
      (K.submatrix (Subtype.val : ↥A → ι) Subtype.val).det ^ n := by
  rw [← Matrix.det_submatrix_equiv_self (cutIndex n A), ← copies_det]
  rfl

/-- Independent repetitions multiply the second Rényi entropy by n. -/
theorem copies_entropy (n : ℕ) (hk : M.PosDef) (A : Finset ι) :
    -Real.log (moment₂ (copies n M) (repeatedCut n A)) =
      (n : ℝ) * (-Real.log (moment₂ M A)) := by
  have hp := copies_pos n hk
  rw [log_moment₂ hp, log_moment₂ hk, modes, modes,
    ← Matrix.det_eq_prod_roots_charpoly_of_splits (modes_spec hp _).1,
    ← Matrix.det_eq_prod_roots_charpoly_of_splits (modes_spec hk _).1,
    modeMatrix, modeMatrix, Matrix.det_mul, Matrix.det_mul, copies_inv,
    copies_restrict_det, copies_restrict_det, ← mul_pow, Real.log_pow, mul_div_assoc]

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.copies_pos
#print axioms GaussianLoops.Tilt.copies_inv
#print axioms GaussianLoops.Tilt.copies_entropy
