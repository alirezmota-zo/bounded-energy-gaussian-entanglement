import LocalSwitch
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Squared shear modes under local switching

For a real symmetric shear B the squared modes on s are the eigenvalues
of I + (B²)ₛ − Bₛ². The principal block is taken after squaring in the
middle term. Both compressions are conjugated by the same local signs.
The algebraic identities below do not require symmetry.
-/

noncomputable section
namespace SpectralGap
open Matrix Finset

variable {V C : Type*} [Fintype V] [DecidableEq V] {h : V → C → ℤ}

/-- Squared-mode matrix of a restricted shear. -/
def shearMode (B : Matrix V V ℝ) (s : Finset V) : Matrix ↥s ↥s ℝ :=
  1 + (B^2).submatrix Subtype.val Subtype.val -
    (B.submatrix Subtype.val Subtype.val)^2

/-- Squared mode values with spectral multiplicities. -/
def shearModes (B : Matrix V V ℝ) (s : Finset V) :=
  (shearMode B s).charpoly.roots

private lemma conjugate_mode {D X Y : Matrix V V ℝ} (hd : D*D = 1) :
    1 + D*Y*D - (D*X*D)^2 = D * (1 + Y - X^2) * D := by
  have he : (D*X*D)^2 = D * X^2 * D := by
    rw [pow_two, Matrix.mul_assoc (D*X), ← Matrix.mul_assoc D (D*X), ← Matrix.mul_assoc D D,
      hd, Matrix.one_mul, pow_two]
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.add_mul, hd]

/-- Switching one-step and two-step entries by the same signs
gives equality of the full characteristic polynomials. -/
theorem switch_charpoly (s : Finset V) (B H : Matrix V V ℝ)
    (d : V → ℝ) (hd : ∀ i, d i * d i = 1)
    (he : ∀ i ∈ s, ∀ j ∈ s,
      B i j = d i * H i j * d j ∧ (B^2) i j = d i * (H^2) i j * d j) :
    (shearMode B s).charpoly = (shearMode H s).charpoly := by
  let D : Matrix ↥s ↥s ℝ := diagonal fun i => d i.val
  have dd : D * D = 1 := by simp [D, diagonal_mul_diagonal, hd]
  have h₁ : B.submatrix (Subtype.val : ↥s → V) (Subtype.val : ↥s → V) =
      D * H.submatrix Subtype.val Subtype.val * D := by
    ext i j
    unfold D
    rw [mul_diagonal, diagonal_mul]
    exact (he i.val i.property j.val j.property).1
  have h₂ : (B^2).submatrix (Subtype.val : ↥s → V) (Subtype.val : ↥s → V) =
      D * (H^2).submatrix Subtype.val Subtype.val * D := by
    ext i j
    unfold D
    rw [mul_diagonal, diagonal_mul]
    exact (he i.val i.property j.val j.property).2
  rw [shearMode, h₁, h₂, conjugate_mode dd, charpoly_mul_comm, ← Matrix.mul_assoc, dd,
    Matrix.one_mul, shearMode]

theorem local_charpoly (s : Finset V)
    (good : ∀ i ∈ s, ∃ c, 2*(s.card : ℤ)+2 < |h i c|)
    (P Q : Matrix V V ℝ)
    (hP : ∀ i j, P i j ≠ 0 → ∀ c, |h i c - h j c| ≤ 1)
    (hQ : ∀ i j, Q i j ≠ 0 → ∀ c, |h i c + h j c| ≤ 1) :
    (shearMode (P-Q) s).charpoly = (shearMode (P+Q) s).charpoly := by
  obtain ⟨d,hd,he⟩ := local_switch s good P Q hP hQ
  exact switch_charpoly s _ _ d hd he

/-- Off-diagonal coupling of two copies of the label set. -/
def doubleShear (M : Matrix V V ℝ) : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  fromBlocks 0 M M 0

omit [Fintype V] [DecidableEq V] in
theorem doubleShear_symm {M : Matrix V V ℝ} (hM : M.IsSymm) : (doubleShear M).IsSymm := by
  rw [Matrix.IsSymm, doubleShear, fromBlocks_transpose, transpose_zero, hM.eq]

theorem doubleShear_square (M : Matrix V V ℝ) :
    doubleShear M ^ 2 = fromBlocks (M^2) 0 0 (M^2) := by
  simp [doubleShear, pow_two, fromBlocks_multiply]

def leftHalf (V : Type*) [Fintype V] [DecidableEq V] : Finset (V ⊕ V) :=
  univ.image Sum.inl

def leftIndex (V : Type*) [Fintype V] [DecidableEq V] : V ≃ ↥(leftHalf V) where
  toFun i := ⟨Sum.inl i, by simp [leftHalf]⟩
  invFun i := Sum.elim id id i.val
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    obtain ⟨j, _, h⟩ := mem_image.mp i.property
    change Sum.inl (Sum.elim id id i.val) = i.val
    rw [← h]
    rfl

/-- With the natural indexing on the first half, the mode matrix is I + M². -/
theorem left_half_mode (M : Matrix V V ℝ) :
    (shearMode (doubleShear M) (leftHalf V)).submatrix (leftIndex V) (leftIndex V) = 1 + M^2 := by
  have h₀ : (doubleShear M).submatrix (Subtype.val : ↥(leftHalf V) → V ⊕ V)
      (Subtype.val : ↥(leftHalf V) → V ⊕ V) = 0 := by
    ext i j
    obtain ⟨a, _, ha⟩ := mem_image.mp i.property
    obtain ⟨b, _, hb⟩ := mem_image.mp j.property
    rw [submatrix_apply, ← ha, ← hb]
    rfl
  rw [shearMode, h₀, pow_two (0 : Matrix ↥(leftHalf V) ↥(leftHalf V) ℝ), Matrix.zero_mul,
    sub_zero, doubleShear, pow_two, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, submatrix_add, Pi.add_apply,
    submatrix_one _ (leftIndex V).injective]
  rw [pow_two]
  rfl

theorem left_half_charpoly (M : Matrix V V ℝ) :
    (shearMode (doubleShear M) (leftHalf V)).charpoly = (1 + M^2).charpoly := by
  rw [← charpoly_reindex (leftIndex V).symm, reindex_apply, Equiv.symm_symm, left_half_mode]

theorem left_half_modes (M : Matrix V V ℝ) :
    shearModes (doubleShear M) (leftHalf V) = (1 + M^2).charpoly.roots := by
  rw [shearModes, left_half_charpoly]

omit [Fintype V] [DecidableEq V] in
private lemma double_entry (M : Matrix V V ℝ) (i j : V ⊕ V)
    (he : doubleShear M i j ≠ 0) :
    M (Sum.elim id id i) (Sum.elim id id j) ≠ 0 := by
  cases i <;> cases j <;> simp [doubleShear] at he ⊢ <;> exact he

/-- Each physical copy carries the heights of its original label. Thus
the switching conclusion applies to any small set in the doubled system,
including ones that contain both copies of a label. -/
theorem double_local_charpoly (s : Finset (V ⊕ V))
    (good : ∀ i : V, ∃ c, 2*(s.card : ℤ)+2 < |h i c|)
    (P Q : Matrix V V ℝ)
    (hP : ∀ i j, P i j ≠ 0 → ∀ c, |h i c - h j c| ≤ 1)
    (hQ : ∀ i j, Q i j ≠ 0 → ∀ c, |h i c + h j c| ≤ 1) :
    (shearMode (doubleShear (P-Q)) s).charpoly =
      (shearMode (doubleShear (P+Q)) s).charpoly := by
  have hm : doubleShear (P-Q) = doubleShear P - doubleShear Q := by
    ext i j
    cases i <;> cases j <;> simp [doubleShear]
  have hp : doubleShear (P+Q) = doubleShear P + doubleShear Q := by
    ext i j
    cases i <;> cases j <;> simp [doubleShear]
  rw [hm, hp]
  exact local_charpoly (h := fun i => h (Sum.elim id id i)) s
    (fun i _ => good _) _ _ (fun i j hij => hP _ _ (double_entry P i j hij))
      (fun i j hij => hQ _ _ (double_entry Q i j hij))

theorem double_local_modes {k : ℕ}
    (good : ∀ i : V, ∃ c, 2*(k : ℤ)+2 < |h i c|)
    (P Q : Matrix V V ℝ)
    (hP : ∀ i j, P i j ≠ 0 → ∀ c, |h i c - h j c| ≤ 1)
    (hQ : ∀ i j, Q i j ≠ 0 → ∀ c, |h i c + h j c| ≤ 1)
    (s : Finset (V ⊕ V)) (hs : s.card ≤ k) :
    shearModes (doubleShear (P-Q)) s = shearModes (doubleShear (P+Q)) s := by
  have hg (i : V) : ∃ c, 2*(s.card : ℤ)+2 < |h i c| := by
    obtain ⟨c,hc⟩ := good i
    exact ⟨c, by omega⟩
  rw [shearModes, shearModes, double_local_charpoly s hg P Q hP hQ]

end SpectralGap
end

#print axioms SpectralGap.switch_charpoly
#print axioms SpectralGap.local_charpoly
#print axioms SpectralGap.left_half_mode
#print axioms SpectralGap.left_half_charpoly
#print axioms SpectralGap.double_local_modes
