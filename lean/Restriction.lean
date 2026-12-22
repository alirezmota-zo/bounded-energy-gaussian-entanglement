import Bridge
import GroupGap

/-!
# Restricting a twisted compression to its two sign sectors

For an orthonormal family U orthogonal to its sign twist, rescaling
the restriction to the positive sector by √2 again gives an
orthonormal family. The negative-sector compression is positive
semidefinite if its multiplier is nonnegative there.
-/

noncomputable section
namespace SpectralGap
open Finset Matrix GaussianLoops.Fluctuation

variable {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]

omit [DecidableEq X] in
private lemma positive_sector_sum (σ : X → ℝ) (hσ : ∀ x, σ x = 1 ∨ σ x = -1)
    (F : X → ℝ) :
    (∑ x : {x // σ x = 1}, 2 * F x.val) = ∑ x, (1 + σ x) * F x := by
  rw [← Finset.sum_subtype (univ.filter (fun x => σ x = 1)) (by simp)
    (fun x => 2 * F x), Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  rcases hσ x with h | h <;> norm_num [h]

omit [DecidableEq X] in
theorem restriction (σ f : X → ℝ) (U : V → X → ℝ)
    (hσ : ∀ x, σ x = 1 ∨ σ x = -1)
    (hu : ∀ i j, ∑ x, U i x * U j x = if i = j then 1 else 0)
    (hcross : ∀ i j, ∑ x, U i x * (σ x * U j x) = 0)
    (P Q : Matrix V V ℝ)
    (hp : ∀ i j, P i j = ∑ x, U i x * U j x * f x)
    (hq : ∀ i j, Q i j = ∑ x, U i x * (σ x * U j x) * f x)
    (hnon : ∀ x, σ x = -1 → 0 ≤ f x) :
    (P-Q).PosSemidef ∧
      ∃ Y : V → {x // σ x = 1} → ℝ,
        (∀ i j, ∑ x, Y i x * Y j x = if i = j then 1 else 0) ∧
        (∀ i j, (P+Q) i j = ∑ x, Y i x * Y j x * f x.val) := by
  constructor
  · let A : Matrix V X ℝ := Matrix.of fun i x => U i x * Real.sqrt ((1 - σ x)*f x)
    have hpos (x : X) : 0 ≤ (1 - σ x)*f x := by
      rcases hσ x with h | h
      · simp [h]
      · rw [h]
        exact mul_nonneg (by norm_num) (hnon x h)
    have he : P-Q = A*Aᴴ := by
      ext i j
      rw [Matrix.sub_apply, hp, hq, ← sum_sub_distrib, Matrix.mul_apply]
      apply sum_congr rfl
      intro x _
      simp only [A, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
      linear_combination -(U i x * U j x) * Real.sq_sqrt (hpos x)
    rw [he]
    exact posSemidef_self_mul_conjTranspose A
  · let Y : V → {x // σ x = 1} → ℝ := fun i x => Real.sqrt 2 * U i x.val
    have hy (i j : V) (x : {x // σ x = 1}) :
        Y i x * Y j x = 2 * (U i x.val * U j x.val) := by
      unfold Y
      linear_combination U i x.val * U j x.val * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    refine ⟨Y, ?_, ?_⟩
    · intro i j
      simp_rw [hy]
      rw [positive_sector_sum σ hσ (fun x => U i x * U j x), ← hu i j]
      conv_rhs => rw [← add_zero (∑ x, U i x * U j x), ← hcross i j, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    · intro i j
      simp_rw [hy, mul_assoc (2:ℝ)]
      rw [Matrix.add_apply, hp, hq, ← sum_add_distrib,
        positive_sector_sum σ hσ (fun x => U i x * U j x * f x)]
      exact sum_congr rfl fun _ _ => by ring

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Any nonempty product of independent orthogonal-group coordinates
is equally split between the two determinant sectors. -/
theorem word_sector_card {m p : ℕ} (hm : 4 ≤ m) (hp : 0 < p) :
    Fintype.card {x : Fin p → OG m // ogSign (word (List.finRange p) x) = 1} * 2 =
      Fintype.card (Fin p → OG m) := by
  let c : Fin p := ⟨0,hp⟩
  have hg : ∑ g : OG m, ogSign g = 0 := by
    simpa using small_orthogonality (k := 0) (m := m) (by omega) (fun _ => 0)
      (fun _ => 1) (fun _ _ _ => rfl)
  let σ := fun x : Fin p → OG m => ogSign (word (List.finRange p) x)
  have hσ (x : Fin p → OG m) : σ x = 1 ∨ σ x = -1 := sq_eq_one_iff.mp (sign_sq _)
  have hz : ∑ x, σ x = 0 := by
    have h := slice (List.finRange p) (List.nodup_finRange p) c (by simp)
      (@ogSign m) (fun _ _ => 1) 0
    simp only [prod_const_one, one_mul, zero_mul] at h
    apply h
    intro a b
    exact (Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight b)) _
      ogSign (fun _ => rfl)).trans hg
  have hcount := positive_sector_sum σ hσ (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, sum_add_distrib, hz, add_zero, card_univ] at hcount
  exact_mod_cast hcount

end SpectralGap
end

#print axioms SpectralGap.restriction
#print axioms SpectralGap.word_sector_card
