import Skew

/-!
# Entropy on the tilted transversal

The tilted coupling is a symmetric involution. Its compression to the
first sites has factor 24/25, so at coupling 5/6 the compressed coupling
is exactly cycleT (1/2). The remaining scalar factor from inversion
cancels in the difference of the two entropies.
-/

noncomputable section
open Matrix Finset
namespace GaussianLoops.Tilt

variable {m : ℕ} {S : Mat m}

theorem tilt_symm (S : Mat m) : (tilt S)ᴴ = tilt S := by
  rw [conjTranspose_eq_transpose_of_trivial, tilt, fromBlocks_transpose]
  simp only [transpose_neg, transpose_sub, transpose_smul, transpose_add, transpose_transpose,
    add_comm Sᵀ S]

theorem tilt_square (hs : S * Sᵀ = 1) : tilt S * tilt S = 1 := by
  have hh : Sᵀ * S = 1 := mul_eq_one_comm.mp hs
  rw [tilt, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;>
    simp only [neg_mul, mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, hs, hh] <;>
    module

theorem pos (m : ℕ) {s : ℝ} (hs : s^2 = 1) : (K m s).PosDef := by
  have he : K m s = (11/72 : ℝ) • (1 : Full m) +
      (1/2 : ℝ) • ((K m s)ᴴ * K m s) := by
    rw [K, P, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, tilt_symm,
      star_trivial, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, tilt_square (shiftCycle_orthogonal m hs)]
    module
  rw [he]
  exact (PosDef.one.smul (by norm_num : (0:ℝ) < 11/72)).add_posSemidef
    ((posSemidef_conjTranspose_mul_self _).smul (by norm_num))

theorem inv (m : ℕ) {s : ℝ} (hs : s^2 = 1) :
    (K m s)⁻¹ = (36/11 : ℝ) • (1 + (5/6 : ℝ) • P m s) := by
  apply Matrix.inv_eq_right_inv
  rw [K, P, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, tilt_square (shiftCycle_orthogonal m hs)]
  module

private def index (m : ℕ) : Fin m ≃ ↥(first m) where
  toFun i := ⟨Sum.inl i, by simp [first, RingExample.first]⟩
  invFun i := Sum.elim id id i.val
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    obtain ⟨j, _, h⟩ := mem_image.mp i.property
    change Sum.inl (Sum.elim id id i.val) = i.val
    rw [← h]
    rfl

private theorem mode_det (m : ℕ) {s : ℝ} (hs : s^2 = 1) :
    (modeMatrix (K m s) (first m)).det =
      (36/11 : ℝ)^m * cycleDet (shiftCycle m s) (1/2) := by
  have h₁ (T : Full m) :
      (T.submatrix (Subtype.val : ↥(first m) → V m) Subtype.val).det =
        T.toBlocks₁₁.det :=
    (det_submatrix_equiv_self (index m) _).symm
  rw [modeMatrix, det_mul, h₁, h₁, ← det_mul, inv m hs]
  have h₂ : ((36/11 : ℝ) • (1 + (5/6 : ℝ) • P m s)).toBlocks₁₁ =
      (36/11 : ℝ) • (1 + cycleT (1/2) • cycleR (shiftCycle m s)) := by
    ext i j
    simp [toBlocks₁₁, P, tilt, Matrix.one_apply, cycleR, cycleT]
    ring
  have h₃ : (K m s).toBlocks₁₁ = 1 - cycleT (1/2) • cycleR (shiftCycle m s) := by
    ext i j
    simp [K, toBlocks₁₁, P, tilt, Matrix.one_apply, cycleR, cycleT]
    ring
  rw [h₂, h₃, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two,
    ← pow_two, det_smul, Fintype.card_fin, cycleDet]
  congr 2
  module

private theorem transversal (hm : 2 ≤ m) (he : Even m) (s : ℝ) (hs : s^2 = 1) :
    -Real.log (moment₂ (K m s) (first m)) =
      Real.log ((36/11 : ℝ)^m) / 2 + Real.log (cycleDet (shiftCycle m s) (1/2)) / 2 := by
  have hp := pos m hs
  have hz := cycle_det_pos he (shiftCycle_orthogonal m hs) (shiftCycle_charpoly hm s) hs
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  rw [log_moment₂ hp, modes, ← det_eq_prod_roots_charpoly_of_splits (modes_spec hp _).1,
    mode_det m hs, Real.log_mul (by positivity) hz.ne', add_div]

/-- Exact entropy difference on the m-site transversal. -/
theorem gap {m : ℕ} (hm : 4 ≤ m) (he : Even m) :
    -Real.log (moment₂ (K m (-1)) (first m)) - (-Real.log (moment₂ (K m 1) (first m))) =
      2 * Real.log ((1 + (1/2 : ℝ)^m)/(1 - (1/2 : ℝ)^m)) := by
  have h : 2 ≤ m := by omega
  have hn := shiftCycle_orthogonal m (by norm_num : (-1 : ℝ)^2 = 1)
  have hp := shiftCycle_orthogonal m (by norm_num : (1 : ℝ)^2 = 1)
  rw [transversal h he (-1) (by norm_num), transversal h he 1 (by norm_num),
    add_sub_add_left_eq_sub]
  exact cycle_log_det_gap he hp (shiftCycle_charpoly h 1) hn (shiftCycle_charpoly h (-1))
    (by norm_num) (by norm_num)

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.pos
#print axioms GaussianLoops.Tilt.inv
#print axioms GaussianLoops.Tilt.gap
