import LocalSwitch
import Mathlib.Tactic.Linarith

/-!
# Row estimates after restriction to two orthonormal families

For each retained index i, the coefficients of f Uᵢ in the two families
are a row of P and a row of Q. Bessel's inequality controls their combined
energy. Disjoint support makes this the energy of either signed row.
-/

namespace SpectralGap
open Matrix Finset

variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]

/-- Bessel's inequality from the nonnegativity of the squared residual. -/
private theorem bessel_row (D : Matrix V X ℝ) (hd : D * Dᵀ = 1) (a : X → ℝ) :
    ∑ j, ((D *ᵥ a) j)^2 ≤ ∑ x, (a x)^2 := by
  let b := D *ᵥ a
  let y := Dᵀ *ᵥ b
  have hy : D *ᵥ y = b := by
    rw [show y = Dᵀ *ᵥ b by rfl, mulVec_mulVec, hd, one_mulVec]
  have h₁ : a ⬝ᵥ y = b ⬝ᵥ b := by
    rw [show y = Dᵀ *ᵥ b by rfl, dotProduct_mulVec, vecMul_transpose]
  have h₂ : y ⬝ᵥ y = b ⬝ᵥ b := by
    calc
      _ = y ⬝ᵥ (Dᵀ *ᵥ b) := rfl
      _ = _ := by rw [dotProduct_mulVec, vecMul_transpose, hy]
  have h : 0 ≤ (a-y) ⬝ᵥ (a-y) := sum_nonneg fun x _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y a, h₁, h₂,
    sub_self, sub_zero] at h
  simpa only [dotProduct, b, sq] using sub_nonneg.mp h

/-- An orthonormal family and a second one orthogonal to it may be used
together in Bessel's inequality. -/
theorem pair_bessel (U W : V → X → ℝ)
    (hu : ∀ i j, ∑ x, U i x * U j x = if i = j then 1 else 0)
    (hw : ∀ i j, ∑ x, W i x * W j x = if i = j then 1 else 0)
    (huw : ∀ i j, ∑ x, U i x * W j x = 0) (a : X → ℝ) :
    (∑ j, (∑ x, U j x * a x)^2) + (∑ j, (∑ x, W j x * a x)^2) ≤
      ∑ x, (a x)^2 := by
  let D : Matrix (V ⊕ V) X ℝ := Matrix.of (Sum.elim U W)
  have hd : D * Dᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [D, hu, hw, huw]
    simpa only [mul_comm] using huw j i
  have h := bessel_row D hd a
  rw [Fintype.sum_sum_type] at h
  exact h

/-- The projections of each vector f Uᵢ onto the retained rows of the two
sheets have total squared norm at most its full squared norm. -/
theorem projected_row (U W : V → X → ℝ) (P Q : Matrix V V ℝ) (f : X → ℝ)
    (hu : ∀ i j, ∑ x, U i x * U j x = if i = j then 1 else 0)
    (hw : ∀ i j, ∑ x, W i x * W j x = if i = j then 1 else 0)
    (huw : ∀ i j, ∑ x, U i x * W j x = 0)
    (hp : ∀ i j, P i j = ∑ x, U i x * U j x * f x)
    (hq : ∀ i j, (Q i j)^2 = (∑ x, U i x * W j x * f x)^2)
    (i : V) :
    (∑ j, (P i j)^2) + (∑ j, (Q i j)^2) ≤ ∑ x, (U i x)^2 * (f x)^2 := by
  have h₁ (j : V) : P i j = ∑ x, U j x * (U i x * f x) := by
    rw [hp]
    apply sum_congr rfl
    intro x _
    ring
  have h₂ (j : V) : (Q i j)^2 = (∑ x, W j x * (U i x * f x))^2 := by
    rw [hq]
    congr 1
    apply sum_congr rfl
    intro x _
    ring
  simpa only [h₁, h₂, mul_pow] using
    (pair_bessel U W hu hw huw (fun x => U i x * f x))

/-- Allow a choice of sign for each reflected column of Q. -/
theorem row_estimate_signed (U W : V → X → ℝ) (P Q : Matrix V V ℝ) (f : X → ℝ)
    (hu : ∀ i j, ∑ x, U i x * U j x = if i = j then 1 else 0)
    (hw : ∀ i j, ∑ x, W i x * W j x = if i = j then 1 else 0)
    (huw : ∀ i j, ∑ x, U i x * W j x = 0)
    (hp : ∀ i j, P i j = ∑ x, U i x * U j x * f x)
    (hq : ∀ i j, (Q i j)^2 = (∑ x, U i x * W j x * f x)^2)
    (hdis : ∀ i j, P i j * Q i j = 0)
    (henergy : ∀ i, ∑ x, (U i x)^2 * (f x)^2 ≤ 1321) (i : V) :
    (∑ j, ((P+Q) i j)^2 ≤ 1321) ∧ (∑ j, ((P-Q) i j)^2 ≤ 1321) := by
  have h := (projected_row U W P Q f hu hw huw hp hq i).trans (henergy i)
  rw [← Finset.sum_add_distrib] at h
  constructor <;> apply le_trans _ h <;> apply sum_le_sum <;> intro j hj <;>
    simp only [Matrix.add_apply, Matrix.sub_apply] <;> nlinarith only [hdis i j]

/-- The same bound with the entries of Q given directly by projection. -/
theorem row_estimate (U W : V → X → ℝ) (P Q : Matrix V V ℝ) (f : X → ℝ)
    (hu : ∀ i j, ∑ x, U i x * U j x = if i = j then 1 else 0)
    (hw : ∀ i j, ∑ x, W i x * W j x = if i = j then 1 else 0)
    (huw : ∀ i j, ∑ x, U i x * W j x = 0)
    (hp : ∀ i j, P i j = ∑ x, U i x * U j x * f x)
    (hq : ∀ i j, Q i j = ∑ x, U i x * W j x * f x)
    (hdis : ∀ i j, P i j * Q i j = 0)
    (henergy : ∀ i, ∑ x, (U i x)^2 * (f x)^2 ≤ 1321) (i : V) :
    (∑ j, ((P+Q) i j)^2 ≤ 1321) ∧ (∑ j, ((P-Q) i j)^2 ≤ 1321) :=
  row_estimate_signed U W P Q f hu hw huw hp (fun i j => by rw [hq]) hdis henergy i

variable {C : Type*} {h : V → C → ℤ}

omit [Fintype V] [DecidableEq V] in
/-- Separation of the heights forces disjoint support and a zero
diagonal on the reflected block. -/
theorem band_disjoint (P Q : Matrix V V ℝ) (good : ∀ i : V, ∃ c, 1 < |h i c|)
    (hP : ∀ i j, P i j ≠ 0 → ∀ c, |h i c - h j c| ≤ 1)
    (hQ : ∀ i j, Q i j ≠ 0 → ∀ c, |h i c + h j c| ≤ 1) :
    (∀ i j, P i j * Q i j = 0) ∧ ∀ i, Q i i = 0 := by
  constructor
  · intro i j
    obtain ⟨c,hc⟩ := good i
    rw [lt_abs] at hc
    by_contra hn
    have hp := abs_le.mp (hP i j (left_ne_zero_of_mul hn) c)
    have hq := abs_le.mp (hQ i j (right_ne_zero_of_mul hn) c)
    omega
  · intro i
    obtain ⟨c,hc⟩ := good i
    rw [lt_abs] at hc
    by_contra hn
    have hq := abs_le.mp (hQ i i hn c)
    omega

/-- The row estimate specialized to the height bounds for the lift,
including the signed column convention and the reflected diagonal. -/
theorem band_row_estimate (U W : V → X → ℝ) (P Q : Matrix V V ℝ)
    (f : X → ℝ) (sgn : V → ℝ) (hs : ∀ j, (sgn j)^2 = 1)
    (hu : ∀ i j, ∑ x, U i x * U j x = if i = j then 1 else 0)
    (hw : ∀ i j, ∑ x, W i x * W j x = if i = j then 1 else 0)
    (huw : ∀ i j, ∑ x, U i x * W j x = 0)
    (hp : ∀ i j, P i j = ∑ x, U i x * U j x * f x)
    (hq : ∀ i j, Q i j = sgn j * ∑ x, U i x * W j x * f x)
    (good : ∀ i : V, ∃ c, 1 < |h i c|)
    (hP : ∀ i j, P i j ≠ 0 → ∀ c, |h i c - h j c| ≤ 1)
    (hQ : ∀ i j, Q i j ≠ 0 → ∀ c, |h i c + h j c| ≤ 1)
    (henergy : ∀ i, ∑ x, (U i x)^2 * (f x)^2 ≤ 1321) (i : V) :
    Q i i = 0 ∧ (∑ j, ((P+Q) i j)^2 ≤ 1321) ∧ (∑ j, ((P-Q) i j)^2 ≤ 1321) := by
  obtain ⟨hdis,hzero⟩ := band_disjoint P Q good hP hQ
  exact ⟨hzero i, row_estimate_signed U W P Q f hu hw huw hp
    (fun i j => by rw [hq, mul_pow, hs, one_mul]) hdis henergy i⟩

end SpectralGap

#print axioms SpectralGap.pair_bessel
#print axioms SpectralGap.row_estimate
#print axioms SpectralGap.band_row_estimate
