import Marginals
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Extremal second Rényi entropy at fixed total excess

The sum of y − 1 over the squared normal modes controls their product.
The lower estimate retains only the constant and linear terms in the
product. For the upper estimate we sum the tangent inequality for log
at the common arithmetic mean.

For a positive definite precision the block matrix with diagonal blocks
K⁻¹ and K and both off-diagonal blocks equal to the identity is positive
semidefinite. Restricting both copies to a cut and taking a Schur
complement proves the lower bound of one on every squared mode.
-/

noncomputable section
namespace GaussianLoops
open Matrix Finset

section Scalar
variable {s : Multiset ℝ}

private theorem total_nonneg (hs : ∀ y ∈ s, 1 ≤ y) :
    0 ≤ (s.map (fun y => y - 1)).sum := by
  apply Multiset.sum_nonneg
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
  exact sub_nonneg.mpr (hs y hy)

private theorem product_lower (hs : ∀ y ∈ s, 1 ≤ y) :
    1 + (s.map (fun y => y - 1)).sum ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons y s ih =>
    have hy := hs y (Multiset.mem_cons_self y s)
    have ht : ∀ x ∈ s, 1 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    have hm := mul_le_mul_of_nonneg_left (ih ht) (zero_le_one.trans hy)
    linarith only [hm, mul_nonneg (sub_nonneg.mpr hy) (total_nonneg ht)]

private theorem product_upper (hs : ∀ y ∈ s, 1 ≤ y) (hr : 0 < s.card) :
    s.prod ≤ (1 + (s.map (fun y => y - 1)).sum / (s.card : ℝ)) ^ s.card := by
  let T := (s.map (fun y => y - 1)).sum
  let a := 1 + T / (s.card : ℝ)
  have ht : 0 ≤ T := total_nonneg hs
  have hr' : 0 < (s.card : ℝ) := by exact_mod_cast hr
  have ha : 0 < a := by unfold a; positivity
  have hp : ∀ y ∈ s, 0 < y := fun y hy => zero_lt_one.trans_le (hs y hy)
  have htangent := Multiset.sum_map_le_sum_map (s := s) Real.log
    (fun y => Real.log a + (y - 1) / a - (a - 1) / a) (by
      intro y hy
      have h := Real.log_le_sub_one_of_pos (div_pos (hp y hy) ha)
      rw [Real.log_div (hp y hy).ne' ha.ne'] at h
      rw [show Real.log a + (y - 1)/a - (a - 1)/a =
        Real.log a + (y/a - 1) by field_simp; ring]
      linarith)
  rw [Multiset.sum_map_sub, Multiset.sum_map_add, Multiset.sum_map_div,
    Multiset.map_const', Multiset.map_const', Multiset.sum_replicate, Multiset.sum_replicate,
    nsmul_eq_mul, nsmul_eq_mul] at htangent
  change s.prod ≤ a ^ s.card
  rw [← Real.log_le_log_iff (Multiset.prod_pos hp) (pow_pos ha _), Real.log_pow,
    Real.log_multiset_prod (fun y hy => (hp y hy).ne')]
  have hcancel : (s.card : ℝ) * ((a - 1) / a) = T / a := by
    rw [show a - 1 = T / (s.card : ℝ) by unfold a; ring]
    field_simp
  rw [hcancel] at htangent
  exact htangent.trans_eq (add_sub_cancel_right _ _)

/-- Product bounds with multiplicities and a prescribed total excess. -/
theorem spectral_product_bounds (hs : ∀ y ∈ s, 1 ≤ y) (hr : 0 < s.card) :
    let T := (s.map (fun y => y - 1)).sum
    1 + T ≤ s.prod ∧ s.prod ≤ (1 + T / (s.card : ℝ)) ^ s.card :=
  ⟨product_lower hs, product_upper hs hr⟩

/-- The entropy bounds for any nonempty multiset of squared modes. -/
theorem spectral_log_bounds (hs : ∀ y ∈ s, 1 ≤ y) (hr : 0 < s.card) :
    let T := (s.map (fun y => y - 1)).sum
    Real.log (1 + T) / 2 ≤ Real.log s.prod / 2 ∧
    Real.log s.prod / 2 ≤ (s.card : ℝ) / 2 * Real.log (1 + T / (s.card : ℝ)) := by
  intro T
  obtain ⟨hl, hu⟩ := spectral_product_bounds hs hr
  have ht : 0 < 1 + T := add_pos_of_pos_of_nonneg zero_lt_one (total_nonneg hs)
  have h₁ := Real.log_le_log ht hl
  have h₂ := Real.log_le_log (ht.trans_le hl) hu
  rw [Real.log_pow] at h₂
  constructor <;> linarith

private theorem log_inv_sqrt_product (hs : ∀ y ∈ s, 1 ≤ y) :
    -Real.log (s.map (fun y => 1 / Real.sqrt y)).prod = Real.log s.prod / 2 := by
  have hp : ∀ y ∈ s, 0 < y := fun y hy => zero_lt_one.trans_le (hs y hy)
  rw [Real.log_multiset_prod (by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
        exact (one_div_pos.mpr (Real.sqrt_pos_of_pos (hp y hy))).ne'),
      Real.log_multiset_prod (fun y hy => (hp y hy).ne'), Multiset.map_map,
      ← Multiset.sum_map_div, ← Multiset.sum_map_neg]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro y hy
  simp [Real.log_sqrt (hp y hy).le]

end Scalar

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

/-- Compression of the inverse and inversion of the compression differ
by a positive semidefinite matrix. -/
theorem compression_gap (hk : K.PosDef) (A : Finset ι) :
    (K.submatrix (Subtype.val : ↥A → ι) Subtype.val -
      ((K⁻¹).submatrix (Subtype.val : ↥A → ι) Subtype.val)⁻¹).PosSemidef := by
  let := hk.isUnit.invertible
  have h : (fromBlocks K⁻¹ (1 : Matrix ι ι ℝ) 1 K).PosSemidef := by
    simpa using (hk.fromBlocks₂₂ K⁻¹ (1 : Matrix ι ι ℝ)).mpr (by
      simp
      exact PosSemidef.zero)
  let e : ↥A → ι := Subtype.val
  let M := (K⁻¹).submatrix e e
  let N := K.submatrix e e
  have hm : M.PosDef := hk.inv.submatrix Subtype.val_injective
  let := hm.isUnit.invertible
  have he : (fromBlocks K⁻¹ (1 : Matrix ι ι ℝ) 1 K).submatrix (Sum.map e e) (Sum.map e e) =
      fromBlocks M (1 : Matrix ↥A ↥A ℝ) 1 N := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j)
    · rfl
    · exact congrArg (fun T : Matrix ↥A ↥A ℝ => T i j) (submatrix_one e Subtype.val_injective)
    · exact congrArg (fun T : Matrix ↥A ↥A ℝ => T i j) (submatrix_one e Subtype.val_injective)
    · rfl
  have hp := h.submatrix (Sum.map e e)
  rw [he] at hp
  simpa using (hm.fromBlocks₁₁ (1 : Matrix ↥A ↥A ℝ) N).mp (by simpa using hp)

private theorem product_root_ge_one {M N : Matrix ι ι ℝ} (hm : M.PosDef)
    (hgap : (N - M⁻¹).PosSemidef) {y : ℝ} (hy : y ∈ (M * N).charpoly.roots) :
    1 ≤ y := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at hy
  obtain ⟨x, hx⟩ := hy.exists_hasEigenvector
  have he : (M * N) *ᵥ x = y • x := hx.apply_eq_smul
  have hv : N *ᵥ x = y • (M⁻¹ *ᵥ x) := by
    rw [← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hm.det_pos.ne'), Matrix.one_mul]
  have h := hgap.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, hv, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact sub_nonneg.mp h)
    (hm.inv.dotProduct_mulVec_pos hx.2)

theorem modes_ge_one (hk : K.PosDef) (A : Finset ι) : ∀ y ∈ modes K A, 1 ≤ y :=
  fun _ hy => product_root_ge_one (hk.inv.submatrix Subtype.val_injective)
    (compression_gap hk A) hy

theorem log_moment₂ (hk : K.PosDef) (A : Finset ι) :
    -Real.log (moment₂ K A) = Real.log (modes K A).prod / 2 :=
  log_inv_sqrt_product (modes_ge_one hk A)

/-- Order-two entropy bounds for every positive definite real precision.
The interaction may have either sign. -/
theorem entropy₂_bounds (hk : K.PosDef) {A : Finset ι} (ha : A.Nonempty) :
    Real.log (1 + excess K A) / 2 ≤ -Real.log (moment₂ K A) ∧
    -Real.log (moment₂ K A) ≤ (A.card : ℝ) / 2 * Real.log (1 + excess K A / (A.card : ℝ)) := by
  have hr : 0 < (modes K A).card := by rw [modes_card hk]; exact Finset.card_pos.mpr ha
  have h := spectral_log_bounds (modes_ge_one hk A) hr
  dsimp only at h
  rw [modes_card hk] at h
  rw [log_moment₂ hk]
  exact h

private theorem remove_vacuum {s : Multiset ℝ} (hs : ∀ y ∈ s, 1 ≤ y) :
    (s.filter (1 < ·)).prod = s.prod ∧
    ((s.filter (1 < ·)).map (fun y => y - 1)).sum = (s.map (fun y => y - 1)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons y s ih =>
    obtain ⟨hp, ht⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    rcases (hs y (Multiset.mem_cons_self y s)).eq_or_lt with hy | hy
    · subst y
      simp [hp, ht]
    · rw [Multiset.filter_cons_of_pos s hy]
      simp [hp, ht]

/-- Counting only modes above the vacuum gives a sharper upper bound
when the remaining modes are known to be trivial. -/
theorem entropy₂_active_bounds (hk : K.PosDef) {A : Finset ι}
    (hr : 0 < ((modes K A).filter (1 < ·)).card) :
    let r := ((modes K A).filter (1 < ·)).card
    Real.log (1 + excess K A) / 2 ≤ -Real.log (moment₂ K A) ∧
    -Real.log (moment₂ K A) ≤ (r : ℝ) / 2 * Real.log (1 + excess K A / (r : ℝ)) := by
  have hs := modes_ge_one hk A
  have h := spectral_log_bounds (fun y hy => hs y (Multiset.mem_filter.mp hy).1) hr
  obtain ⟨hp, ht⟩ := remove_vacuum hs
  dsimp only at h
  rw [hp, ht] at h
  rw [log_moment₂ hk]
  exact h

end Matrix
end GaussianLoops
end

#print axioms GaussianLoops.spectral_product_bounds
#print axioms GaussianLoops.spectral_log_bounds
#print axioms GaussianLoops.modes_ge_one
#print axioms GaussianLoops.entropy₂_bounds
#print axioms GaussianLoops.entropy₂_active_bounds
