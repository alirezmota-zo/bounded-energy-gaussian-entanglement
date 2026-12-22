import Skew

/-!
# Invisibility of the closing sign on a broken ring

A set of fewer than m sites skips at least one pair k. Flip both coordinates
of every pair strictly below k. This changes the closing edge and leaves all
other edges of the observed path unchanged.
-/

noncomputable section
namespace GaussianLoops.Tilt
open Matrix Finset

variable {m : ℕ}

private def pairIndex : V m → Fin m := Sum.elim id id

private def flip (k i : Fin m) : ℝ := if i.val < k.val then -1 else 1

private theorem flip_sq (k i : Fin m) : flip k i * flip k i = 1 := by
  unfold flip
  split <;> norm_num

private theorem shift_flip (k i j : Fin m) (hi : i ≠ k) (hj : j ≠ k) :
    shiftCycle m (-1) i j = flip k i * shiftCycle m 1 i j * flip k j := by
  by_cases he : i.val = 0 ∧ j.val + 1 = m
  · have h₁ : i.val < k.val := by omega
    have h₂ : ¬j.val < k.val := by omega
    rw [shiftCycle, shiftCycle, ite_eq_left he, ite_eq_left he, flip, flip,
      ite_eq_left h₁, ite_eq_right h₂, mul_one, mul_one]
  by_cases h : j.val + 1 = i.val
  · have hf : flip k i = flip k j := by
      simp only [flip, show i.val < k.val ↔ j.val < k.val by omega]
    rw [shiftCycle, shiftCycle, ite_eq_right he, ite_eq_right he, ite_eq_left h,
      mul_one, hf, flip_sq]
  simp [shiftCycle, he, h]

private theorem tilt_flip (k : Fin m) (i j : V m)
    (hi : pairIndex i ≠ k) (hj : pairIndex j ≠ k) :
    P m (-1) i j = flip k (pairIndex i) * P m 1 i j * flip k (pairIndex j) := by
  have h₁ := shift_flip k _ _ hi hj
  have h₂ := shift_flip k _ _ hj hi
  cases i <;> cases j <;>
    simp only [pairIndex, Sum.elim_inl, Sum.elim_inr, id_eq] at h₁ h₂ ⊢ <;>
    simp only [P, tilt, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, transpose_apply, h₁, h₂] <;> ring

theorem blind (hm : 4 ≤ m) (A : Finset (V m)) (ha : A.card < m) :
    ∃ d : V m → ℝ, (∀ i, d i * d i = 1) ∧
      ∀ i ∈ A, ∀ j ∈ A, P m (-1) i j = d i * P m 1 i j * d j := by
  have _ := hm  -- The local argument also works for smaller rings.
  have h : ∃ k : Fin m, k ∉ A.image pairIndex := by
    by_contra! h
    have hs : (univ : Finset (Fin m)) ⊆ A.image pairIndex := fun k _ => h k
    have hc := (card_le_card hs).trans card_image_le
    rw [card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨k, hk⟩ := h
  have miss (i : V m) (hi : i ∈ A) : pairIndex i ≠ k :=
    fun he => hk (mem_image.mpr ⟨i, hi, he⟩)
  exact ⟨fun i => flip k (pairIndex i), fun i => flip_sq k _,
    fun i hi j hj => tilt_flip k i j (miss i hi) (miss j hj)⟩

/-- The same site signs work for the precision and the covariance blocks. -/
theorem blind_K (hm : 4 ≤ m) (A : Finset (V m)) (ha : A.card < m)
    (hi : ∀ s : ℝ, s^2 = 1 → (K m s)⁻¹ =
      (36/11 : ℝ) • (1 + (5/6 : ℝ) • P m s)) :
    ∃ d : V m → ℝ, (∀ i, d i * d i = 1) ∧
      ∀ i ∈ A, ∀ j ∈ A,
        K m (-1) i j = d i * K m 1 i j * d j ∧
        (K m (-1))⁻¹ i j = d i * (K m 1)⁻¹ i j * d j := by
  obtain ⟨d, hd, h⟩ := blind hm A ha
  refine ⟨d, hd, fun i hi' j hj => ?_⟩
  have he : (1 : Full m) i j = d i * (1 : Full m) i j * d j := by
    by_cases h' : i = j
    · subst j
      simp [hd]
    simp [h']
  rw [hi (-1) (by norm_num), hi 1 (by norm_num)]
  simp only [K, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    h i hi' j hj]
  constructor
  · linear_combination he
  · linear_combination (36/11 : ℝ) * he

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.blind
#print axioms GaussianLoops.Tilt.blind_K
