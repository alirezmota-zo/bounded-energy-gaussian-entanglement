import ParityGap
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Entropy after deleting basis vectors
The leakage of an eigenvector of a compression is the squared norm of the
discarded component after applying the original operator. -/
noncomputable section
namespace SpectralGap
open Finset GaussianLoops.Fluctuation GaussianLoops.Tilt

private lemma log101 : 4 ≤ Real.log 101 := by
  apply (Real.le_log_iff_exp_le (by norm_num)).2
  rw [show (4:ℝ) = (20:ℕ)*(1/5:ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) 20).trans
      (by norm_num)

lemma retained_lower (x e : ℝ) (he : 0 ≤ e) (hx : 100 ≤ x^2 + e) :
    2 - e/50 ≤ Real.log (1 + x^2) / 2 := by
  by_cases h : 100 ≤ x^2
  · linarith [log101, Real.log_le_log (by norm_num : (0:ℝ) < 101)
      (show 101 ≤ 1 + x^2 by linarith)]
  have ht : 0 ≤ x^2 / 100 := by positivity
  have hh : 0 ≤ 1 - x^2/100 := by linarith
  have H := strictConcaveOn_log_Ioi.concaveOn.2
    (show (101:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    ht hh (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at H
  rw [show x^2/100*101 + (1-x^2/100)*1 = 1+x^2 by ring] at H
  linarith [mul_le_mul_of_nonneg_left log101 ht]

theorem compressed_gap {ι : Type*} [Fintype ι]
    (p m loss : ι → ℝ) (h₁ : ∀ i, 0 ≤ loss i) (h₂ : ∀ i, 100 ≤ p i ^ 2 + loss i)
    (h₃ : ∑ i, loss i ≤ (Fintype.card ι : ℝ) * 10)
    (h₄ : ∀ i, 0 ≤ m i) (h₅ : ∑ i, m i ≤ (Fintype.card ι : ℝ))
    (H : ℝ → ℝ) (hb : ∀ y, 1 ≤ y → Real.log y / 2 ≤ H y ∧ H y ≤ Real.log y / 2 + 1) :
    3 * (Fintype.card ι : ℝ) / 10 ≤
      (∑ i, H (1 + p i ^ 2)) - ∑ i, H (1 + m i ^ 2) := by
  have hP : (∑ i, (2 - loss i / 50)) ≤ ∑ i, H (1 + p i ^ 2) := by
    exact sum_le_sum fun i _ => (retained_lower _ _ (h₁ i) (h₂ i)).trans
      (hb _ (le_add_of_nonneg_right (sq_nonneg _))).1
  have hM : ∑ i, H (1 + m i ^ 2) ≤ ∑ i, (m i / 2 + 1) := by
    refine sum_le_sum fun i _ => (hb _ (le_add_of_nonneg_right (sq_nonneg _))).2.trans ?_
    linarith [log_square_bound _ (h₄ i)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ← sum_div] at hP
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← sum_div] at hM
  linarith

end SpectralGap
#print axioms SpectralGap.compressed_gap
