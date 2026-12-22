import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A signed cycle determinant

For a real orthogonal matrix S with characteristic polynomial X^m − σ,
the determinant of the quadratic expression in its symmetric part factors
at r and at −r. Even m makes the two factors equal. The final entropy
difference compares the two choices of the sign σ.
-/

noncomputable section
namespace GaussianLoops
open Matrix Polynomial

variable {m : ℕ} {S P N : Matrix (Fin m) (Fin m) ℝ} {r σ : ℝ}

/-- The symmetric part of the signed shift. -/
def cycleR (S : Matrix (Fin m) (Fin m) ℝ) := (1/2 : ℝ) • (S + Sᵀ)

/-- The coupling in terms of the attenuation per step. -/
def cycleT (r : ℝ) := 2*r / (1+r^2)

/-- The determinant entering the signed-cycle comparison. -/
def cycleDet (S : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) :=
  (1 - (cycleT r)^2 • (cycleR S)^2).det

/-- Evaluating the characteristic polynomial at the reciprocal of r. -/
theorem cycle_linear_det (hc : S.charpoly = X^m - C σ) (hr : r ≠ 0) :
    (1 - r • S).det = 1 - σ * r^m := by
  have he : 1 - r • S = r • (Matrix.scalar (Fin m) r⁻¹ - S) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_sub,
      smul_smul, mul_inv_cancel₀ hr, one_smul]
  rw [he, det_smul, Fintype.card_fin, ← Matrix.eval_charpoly, hc,
    eval_sub, eval_pow, eval_X, eval_C, inv_pow, mul_sub,
    mul_inv_cancel₀ (pow_ne_zero _ hr), mul_comm]

/-- One factor of the quadratic determinant. The same formula with −r
gives the other factor. -/
theorem cycle_factor (ho : S * Sᵀ = 1) (r : ℝ) :
    1 - cycleT r • cycleR S =
      (1 + r^2)⁻¹ • ((1 - r • S) * (1 - r • S)ᵀ) := by
  rw [transpose_sub, transpose_one, transpose_smul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ho]
  ext i j
  simp only [cycleT, cycleR, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hd : 1 + r^2 ≠ 0 := by positivity
  field_simp
  ring

theorem cycle_factor_det (ho : S * Sᵀ = 1) (hc : S.charpoly = X^m - C σ) (hr : r ≠ 0) :
    (1 - cycleT r • cycleR S).det = (1 - σ * r^m)^2 / (1 + r^2)^m := by
  rw [cycle_factor ho, det_smul, Fintype.card_fin, det_mul, det_transpose,
    cycle_linear_det hc hr, inv_pow, div_eq_mul_inv, sq (1 - σ * r^m), mul_comm]

private lemma cycle_quadratic (S : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) :
    1 - (cycleT r)^2 • (cycleR S)^2 =
      (1 - cycleT r • cycleR S) * (1 - cycleT (-r) • cycleR S) := by
  have ht : cycleT (-r) = -cycleT r := by simp [cycleT, neg_div]
  rw [ht, neg_smul, sub_neg_eq_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sq (cycleT r), sq (cycleR S), ← sub_sub, add_sub_cancel_right]

/-- Without a parity restriction the two linear factors may differ. -/
theorem cycle_det_general (ho : S * Sᵀ = 1) (hc : S.charpoly = X^m - C σ) (hr : r ≠ 0) :
    cycleDet S r = (1 - σ * r^m)^2 / (1 + r^2)^m *
      ((1 - σ * (-r)^m)^2 / (1 + r^2)^m) := by
  rw [cycleDet, cycle_quadratic, det_mul, cycle_factor_det ho hc hr,
      cycle_factor_det ho hc (neg_ne_zero.mpr hr), neg_sq]

/-- For even length both linear determinants contribute the same square.
The identity holds for every nonzero r and needs no extra condition on σ. -/
theorem cycle_det_even (hm : Even m) (ho : S * Sᵀ = 1)
    (hc : S.charpoly = X^m - C σ) (hr : r ≠ 0) :
    cycleDet S r = (1 - σ * r^m)^4 / (1 + r^2)^(2*m) := by
  rw [cycle_det_general ho hc hr, hm.neg_pow, ← sq, div_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm m 2]

/-- The determinants are positive in the physical parameter range, for
either sign, so the logarithms in the comparison are well-defined. -/
theorem cycle_det_pos (hm : Even m) (ho : S * Sᵀ = 1)
    (hc : S.charpoly = X^m - C σ) (hs : σ^2 = 1) (hr : 0 < r) (hr' : r < 1) :
    0 < cycleDet S r := by
  rw [cycle_det_even hm ho hc hr.ne']
  have ha : 0 < 1 - σ * r^m := by
    rcases sq_eq_one_iff.mp hs with h | h
    · subst σ
      have hm0 : m ≠ 0 := by
        intro hz
        subst m
        rw [pow_zero, map_one, sub_self] at hc
        exact (Matrix.charpoly_monic S).ne_zero hc
      rw [one_mul]
      exact sub_pos.mpr (pow_lt_one₀ hr.le hr' hm0)
    · rw [h, neg_one_mul, sub_neg_eq_add]
      positivity
  positivity

/-- Entropy difference of cycles with negative and positive signs,
respectively. The two orthogonality and characteristic-polynomial
identities are the only inputs concerning the shifts. -/
theorem cycle_entropy_gap (hm : Even m)
    (hp : P * Pᵀ = 1) (hcp : P.charpoly = X^m - C (1 : ℝ))
    (hn : N * Nᵀ = 1) (hcn : N.charpoly = X^m - C (-1 : ℝ))
    (hr : 0 < r) :
    Real.log (cycleDet N r / cycleDet P r) / 2 =
      2 * Real.log ((1 + r^m) / (1 - r^m)) := by
  rw [cycle_det_even hm hn hcn hr.ne', cycle_det_even hm hp hcp hr.ne',
    neg_one_mul, sub_neg_eq_add, one_mul, div_div_div_cancel_right₀ (by positivity),
    ← div_pow, Real.log_pow]
  norm_num
  ring

/-- The equivalent difference of the two log determinants with the
usual factor one half. -/
theorem cycle_log_det_gap (hm : Even m)
    (hp : P * Pᵀ = 1) (hcp : P.charpoly = X^m - C (1 : ℝ))
    (hn : N * Nᵀ = 1) (hcn : N.charpoly = X^m - C (-1 : ℝ))
    (hr : 0 < r) (hr' : r < 1) :
    Real.log (cycleDet N r) / 2 - Real.log (cycleDet P r) / 2 =
      2 * Real.log ((1 + r^m) / (1 - r^m)) := by
  have hP := cycle_det_pos hm hp hcp (by norm_num) hr hr'
  have hN := cycle_det_pos hm hn hcn (by norm_num) hr hr'
  rw [← sub_div, ← Real.log_div hN.ne' hP.ne', cycle_entropy_gap hm hp hcp hn hcn hr]

end GaussianLoops
end

#print axioms GaussianLoops.cycle_factor
#print axioms GaussianLoops.cycle_det_general
#print axioms GaussianLoops.cycle_det_even
#print axioms GaussianLoops.cycle_det_pos
#print axioms GaussianLoops.cycle_entropy_gap
#print axioms GaussianLoops.cycle_log_det_gap
