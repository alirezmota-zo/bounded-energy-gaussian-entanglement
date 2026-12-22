import Marginals

/-! # A cyclic shift with a signed closing edge -/
noncomputable section
namespace GaussianLoops
open Matrix Polynomial Finset

/-- Send each basis vector to its successor and the last to σ times the first. -/
def shiftCycle (m : ℕ) (σ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i.val = 0 ∧ j.val + 1 = m then σ else if j.val + 1 = i.val then 1 else 0

theorem shiftCycle_orthogonal (m : ℕ) {σ : ℝ} (hs : σ^2 = 1) :
    shiftCycle m σ * (shiftCycle m σ)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [transpose_apply]
  by_cases hi : i.val = 0
  · let k : Fin m := ⟨m-1, by omega⟩
    have hk : k.val + 1 = m := by unfold k; simp; omega
    rw [Finset.sum_eq_single k]
    · by_cases hij : i = j
      · subst j
        simp [shiftCycle, hi, hk, ← pow_two, hs]
      · have hj : j.val ≠ 0 := by omega
        simp [shiftCycle, hi, hk, hj, hij, show m ≠ j.val by omega]
    · intro b _ hb
      simp [shiftCycle, hi, show b.val + 1 ≠ m by omega]
    · simp
  · let k : Fin m := ⟨i.val-1, by omega⟩
    have hk : k.val + 1 = i.val := by unfold k; simp; omega
    rw [Finset.sum_eq_single k]
    · simp [shiftCycle, hi, hk, show i.val ≠ m by omega, Fin.ext_iff]
    · intro b _ hb
      simp [shiftCycle, hi, show b.val + 1 ≠ i.val by omega]
    · simp

theorem shiftCycle_charpoly {m : ℕ} (hm : 2 ≤ m) (σ : ℝ) :
    (shiftCycle m σ).charpoly = X^m - C σ := by
  cases m with
  | zero => omega
  | succ n =>
    let M := charmatrix (shiftCycle (n+1) σ)
    have h0 : (M.submatrix Fin.succ Fin.succ).det = X^n := by
      rw [det_of_isLowerTriangular]
      · simp [M, charmatrix_apply_eq, shiftCycle]
      · intro i j h
        change i < j at h
        rw [submatrix_apply]
        unfold M
        rw [charmatrix_apply_ne _ _ _ (by simp [Fin.ext_iff]; omega)]
        simp [shiftCycle, show j.val + 1 ≠ i.val by omega]
    have h1 : (M.submatrix Fin.succ Fin.castSucc).det = (-1)^n := by
      rw [det_of_isUpperTriangular]
      · have hdiag (i : Fin n) : M i.succ i.castSucc = -1 := by
          unfold M
          rw [charmatrix_apply_ne _ _ _ (by
            intro he
            have hv := congrArg Fin.val he
            simp at hv)]
          simp [shiftCycle]
        simp [hdiag]
      · intro i j h
        change j < i at h
        rw [submatrix_apply]
        unfold M
        rw [charmatrix_apply_ne _ _ _ (by
          intro he
          have hv := congrArg Fin.val he
          simp at hv
          omega)]
        simp [shiftCycle, show j.val ≠ i.val by omega]
    have hz : (0 : Fin (n+1)) ≠ Fin.last n := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
      omega
    have ha : M 0 0 = X := by
      simp [M, charmatrix_apply_eq, shiftCycle, show n ≠ 0 by omega]
    have hb : M 0 (Fin.last n) = -C σ := by
      unfold M
      rw [charmatrix_apply_ne _ _ _ hz]
      simp [shiftCycle]
    change M.det = _
    rw [det_succ_row_zero, ← Finset.sum_subset (Finset.subset_univ {0, Fin.last n})]
    · rw [sum_pair hz, ha, hb, Fin.succAbove_zero, Fin.succAbove_last, h0, h1,
        Fin.val_zero, Fin.val_last, pow_zero, one_mul, pow_succ]
      have hsq : (-1 : ℝ[X])^n * (-1)^n = 1 := by rw [← mul_pow]; simp
      linear_combination -C σ * hsq
    · intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      have hmj : M 0 j = 0 := by
        unfold M
        rw [charmatrix_apply_ne _ _ _ (Ne.symm hj.1)]
        simp [shiftCycle, show j.val ≠ n from fun h => hj.2 (Fin.ext h)]
      rw [hmj, mul_zero, zero_mul]

end GaussianLoops
end

#print axioms GaussianLoops.shiftCycle_orthogonal
#print axioms GaussianLoops.shiftCycle_charpoly
