import ShiftCycle
import CycleFactor
import Extremes
import Mathlib.Tactic.Module

/-!
# Gaussian ring on two labelled sites per pair
The two copies of Fin m index the first and second sites of every pair.
We derive the entropy gap on the transversal of first sites.
-/

noncomputable section
open Matrix Finset
namespace GaussianLoops.RingExample

abbrev V (m : ℕ) := Fin m ⊕ Fin m
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev Full (m : ℕ) := Matrix (V m) (V m) ℝ
variable {m : ℕ} {S : Mat m} {r t : ℝ}

def anti (S : Mat m) := (1/2 : ℝ) • (S - Sᵀ)

def paired (S : Mat m) : Full m :=
  fromBlocks (cycleR S) (-anti S) (anti S) (-cycleR S)

def prec (S : Mat m) (t : ℝ) : Full m := 1 - t • paired S

theorem paired_symm (S : Mat m) : (paired S)ᴴ = paired S := by
  rw [conjTranspose_eq_transpose_of_trivial, paired, fromBlocks_transpose]
  have h : (anti S)ᵀ = -anti S := by
    rw [anti, transpose_smul, transpose_sub, transpose_transpose, ← neg_sub S, smul_neg]
  have h' : (cycleR S)ᵀ = cycleR S := by
    rw [cycleR, transpose_smul, transpose_add, transpose_transpose, add_comm]
  rw [transpose_neg, transpose_neg, h, h', neg_neg]

theorem paired_square (hs : S * Sᵀ = 1) : paired S * paired S = 1 := by
  have hh : Sᵀ * S = 1 := mul_eq_one_comm.mp hs
  have h : cycleR S * cycleR S - anti S * anti S = 1 := by
    simp only [cycleR, anti, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, hs, hh]
    module
  have hc : cycleR S * anti S = anti S * cycleR S := by
    simp only [cycleR, anti, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, hs, hh]
    module
  rw [paired, fromBlocks_multiply, ← fromBlocks_one]
  simp only [neg_mul, mul_neg, neg_neg, hc, add_neg_cancel, neg_add_cancel]
  congr 1
  linear_combination (norm := module) h

theorem prec_pos (hs : S * Sᵀ = 1) (ht : 0 < 1 - t^2) : (prec S t).PosDef := by
  have he : prec S t = ((1-t^2)/2) • (1 : Full m) +
      (1/2 : ℝ) • ((prec S t)ᴴ * prec S t) := by
    rw [prec, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, paired_symm,
      star_trivial, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, paired_square hs]
    module
  rw [he]
  exact (PosDef.one.smul (half_pos ht)).add_posSemidef
    ((posSemidef_conjTranspose_mul_self _).smul (by norm_num))

theorem prec_inv (hs : S * Sᵀ = 1) (ht : 0 < 1 - t^2) :
    (prec S t)⁻¹ = (1-t^2)⁻¹ • (1 + t • paired S) := by
  apply Matrix.inv_eq_right_inv
  rw [prec, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, paired_square hs, smul_smul, ← pow_two,
    add_comm (t • paired S), add_sub_add_right_eq_sub,
    show (1 : Full m) - t^2 • 1 = (1-t^2) • (1 : Full m) by module,
    inv_smul_smul₀ ht.ne']

def first (m : ℕ) : Finset (V m) := univ.image Sum.inl

private def index (m : ℕ) : Fin m ≃ ↥(first m) where
  toFun i := ⟨Sum.inl i, by simp [first]⟩
  invFun i := Sum.elim id id i.val
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    obtain ⟨j, _, h⟩ := mem_image.mp i.property
    change Sum.inl (Sum.elim id id i.val) = i.val
    rw [← h]
    rfl

private theorem mode_det (hs : S * Sᵀ = 1) (ht : 0 < 1 - t^2) :
    (modeMatrix (prec S t) (first m)).det =
      ((1-t^2)⁻¹)^m * (1 - t^2 • (cycleR S)^2).det := by
  have h₁ (T : Full m) :
      (T.submatrix (Subtype.val : ↥(first m) → V m) Subtype.val).det =
        T.toBlocks₁₁.det :=
    (det_submatrix_equiv_self (index m) _).symm
  rw [modeMatrix, det_mul, h₁, h₁, ← det_mul, prec_inv hs ht]
  have h₂ : ((1 - t^2)⁻¹ • (1 + t • paired S)).toBlocks₁₁ =
      (1-t^2)⁻¹ • (1 + t • cycleR S) := by
    ext i j
    simp [toBlocks₁₁, paired, Matrix.one_apply]
  have h₃ : (prec S t).toBlocks₁₁ = 1 - t • cycleR S := by
    ext i j
    simp [prec, toBlocks₁₁, paired, Matrix.one_apply]
  rw [h₂, h₃, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two,
    ← pow_two, det_smul, Fintype.card_fin]
  congr 2
  module

private lemma valid (hr : 0 < r) (hr' : r < 1) : 0 < 1 - (cycleT r)^2 := by
  have h : cycleT r < 1 := by
    rw [cycleT, div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr')]
  have ht : 0 < cycleT r := by unfold cycleT; positivity
  nlinarith

private theorem transversal (hm : 2 ≤ m) (he : Even m) (hr : 0 < r) (hr' : r < 1)
    (σ : ℝ) (hs : σ^2 = 1) :
    -Real.log (moment₂ (prec (shiftCycle m σ) (cycleT r)) (first m)) =
      Real.log (((1 - (cycleT r)^2)⁻¹)^m) / 2 + Real.log (cycleDet (shiftCycle m σ) r) / 2 := by
  have ho := shiftCycle_orthogonal m hs
  have ht := valid hr hr'
  have hp := prec_pos ho ht
  have hz := cycle_det_pos he ho (shiftCycle_charpoly hm σ) hs hr hr'
  unfold cycleDet at hz ⊢
  rw [log_moment₂ hp, modes, ← det_eq_prod_roots_charpoly_of_splits (modes_spec hp _).1,
    mode_det ho ht, Real.log_mul (pow_ne_zero _ (inv_ne_zero ht.ne')) hz.ne', add_div]

/-- Exact gap of the actual spectral Rényi-2 entropies on the first-site
transversal of two positive definite 2m-site rings. -/
theorem ring_entropy (hm : 4 ≤ m) (he : Even m) (hr : 0 < r) (hr' : r < 1) :
    let N := prec (shiftCycle m (-1)) (cycleT r)
    let P := prec (shiftCycle m 1) (cycleT r)
    N.PosDef ∧ P.PosDef ∧
      -Real.log (moment₂ N (first m)) - (-Real.log (moment₂ P (first m))) =
        2 * Real.log ((1 + r^m)/(1 - r^m)) := by
  dsimp only
  have h : 2 ≤ m := by omega
  have hn := shiftCycle_orthogonal m (by norm_num : (-1:ℝ)^2 = 1)
  have hp := shiftCycle_orthogonal m (by norm_num : (1:ℝ)^2 = 1)
  refine ⟨prec_pos hn (valid hr hr'), prec_pos hp (valid hr hr'), ?_⟩
  rw [transversal h he hr hr' (-1) (by norm_num), transversal h he hr hr' 1 (by norm_num),
    add_sub_add_left_eq_sub]
  exact cycle_log_det_gap he hp (shiftCycle_charpoly h 1) hn (shiftCycle_charpoly h (-1)) hr hr'

end GaussianLoops.RingExample
end
#print axioms GaussianLoops.RingExample.ring_entropy
