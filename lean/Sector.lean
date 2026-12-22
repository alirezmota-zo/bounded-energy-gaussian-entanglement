import Leakage

/-!
# A direct compression bound on a finite sector

The columns of W are the retained eigenvectors in the original spectral
coordinates. The complementary projection Q = I − W Wᵀ has trace equal
to the codimension. Two orthogonal decompositions estimate the squared
norm lost to this complement, without choosing a basis for it.
-/

noncomputable section
namespace SpectralGap
open Matrix Finset

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

private def complement (W : Matrix X ι ℝ) := 1 - W * Wᵀ

omit [DecidableEq ι] [Fintype X] in
private lemma complement_symm (W : Matrix X ι ℝ) : (complement W)ᵀ = complement W := by
  rw [complement, transpose_sub, transpose_one, transpose_mul, transpose_transpose]

private lemma complement_proj {W : Matrix X ι ℝ} (hw : Wᵀ * W = 1) :
    (complement W)ᵀ * complement W = complement W := by
  rw [complement_symm, complement, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc W Wᵀ W, hw,
    Matrix.mul_one, sub_self, sub_zero]

private lemma split_gram {W : Matrix X ι ℝ} (hw : Wᵀ * W = 1)
    {J : Type*} (B : Matrix X J ℝ) :
    (complement W * B)ᵀ * (complement W * B) =
      Bᵀ * B - (Wᵀ * B)ᵀ * (Wᵀ * B) := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (complement W)ᵀ,
    complement_proj hw, complement, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

private lemma split_col {W : Matrix X ι ℝ} (hw : Wᵀ * W = 1)
    {J : Type*} (B : Matrix X J ℝ) (j : J) :
    ∑ x, ((complement W * B) x j)^2 = ∑ x, (B x j)^2 - ∑ i, ((Wᵀ * B) i j)^2 := by
  have h := congrArg (fun M : Matrix J J ℝ => M j j) (split_gram hw B)
  simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, sq] at h ⊢
  exact h

private lemma bessel_right {W : Matrix X ι ℝ} (hw : Wᵀ * W = 1)
    (B : Matrix X X ℝ) (x : X) :
    ∑ i, ((B * W) x i)^2 ≤ ∑ y, (B x y)^2 := by
  have hp : 0 ≤ ∑ j, ((complement W * Bᵀ) j x)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  rw [split_col hw, ← transpose_mul] at hp
  simpa only [transpose_apply] using sub_nonneg.mp hp

private lemma complement_size {W : Matrix X ι ℝ} (hw : Wᵀ * W = 1) :
    ∑ x, ∑ y, (complement W x y)^2 =
      (Fintype.card X : ℝ) - (Fintype.card ι : ℝ) := by
  have hh : (complement W)ᵀ * complement W = complement W := complement_proj hw
  have ht := congrArg Matrix.trace hh
  have h : (complement W).trace = (Fintype.card X : ℝ) - (Fintype.card ι : ℝ) := by
    rw [complement, trace_sub, trace_mul_comm, hw, trace_one, trace_one]
  rw [← h, ← ht, sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]

/-- Leakage bound using the retained isometry in the original spectral basis. -/
theorem sector_loss {W : Matrix X ι ℝ} {p : ι → ℝ} {f : X → ℝ} {R : ℝ}
    (hw : Wᵀ * W = 1) (hp : Wᵀ * (diagonal f * W) = diagonal p)
    (hs : ∀ x, 100 ≤ (f x)^2 ∧ (f x)^2 ≤ R) :
    ∃ loss : ι → ℝ, (∀ i, 0 ≤ loss i) ∧ (∀ i, 100 ≤ (p i)^2 + loss i) ∧
      ∑ i, loss i ≤ ((Fintype.card X : ℝ) - Fintype.card ι) * R := by
  let loss := fun i => ∑ x, ((complement W * (diagonal f * W)) x i)^2
  refine ⟨loss, fun _ => sum_nonneg (fun _ _ => sq_nonneg _), ?_, ?_⟩
  · intro i
    have hi : ∑ x, (W x i)^2 = 1 := by
      have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hw
      simpa [Matrix.mul_apply, sq] using h
    have hg : 100 ≤ ∑ x, ((diagonal f * W) x i)^2 := by
      calc
        100 = ∑ x, 100 * (W x i)^2 := by rw [← Finset.mul_sum, hi, mul_one]
        _ ≤ _ := by
          apply sum_le_sum
          intro x _
          rw [diagonal_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hs x).1 (sq_nonneg _)
    have hd : ∑ j, (diagonal p j i)^2 = (p i)^2 := by
      rw [sum_eq_single i]
      · rw [diagonal_apply_eq]
      · intro j _ hj
        simp [hj]
      · simp
    unfold loss
    rw [split_col hw, hp, hd]
    linarith
  · unfold loss
    simp only [← Matrix.mul_assoc]
    rw [sum_comm, ← complement_size hw, Finset.sum_mul]
    apply sum_le_sum
    intro x _
    apply (bessel_right hw (complement W * diagonal f) x).trans
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro y _
    rw [mul_diagonal, mul_pow]
    exact mul_le_mul_of_nonneg_left (hs y).2 (sq_nonneg _)

private lemma diagonalize_sector {M : Matrix ι ι ℝ} (hm : M.IsHermitian) :
    ∃ (V : Matrix ι ι ℝ) (p : ι → ℝ), Vᵀ * V = 1 ∧ M * V = V * diagonal p := by
  let W := hm.eigenvectorUnitary
  have hu := Unitary.coe_star_mul_self W
  refine ⟨W, hm.eigenvalues, ?_, ?_⟩
  · rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
  · have ht : M = (W : Matrix ι ι ℝ) * diagonal hm.eigenvalues * star (W : Matrix ι ι ℝ) := by
      simpa [W, Unitary.conjStarAlgAut_apply] using hm.spectral_theorem
    conv_lhs => rw [ht]
    rw [Matrix.mul_assoc _ (star (W : Matrix ι ι ℝ)), hu, Matrix.mul_one]

/-- Compression from an orthonormal list, directly in the original
sector coordinates. No basis completion or auxiliary loss assumptions
are needed. -/
theorem sector_gap (U : ι → X → ℝ) (f : X → ℝ) {R : ℝ}
    (hU : ∀ i j, ∑ x, U i x * U j x = if i=j then 1 else 0)
    (hs : ∀ x, 100 ≤ (f x)^2 ∧ (f x)^2 ≤ R)
    (hsize : ((Fintype.card X : ℝ) - Fintype.card ι) * R ≤ (Fintype.card ι : ℝ) * 10)
    (M N : Matrix ι ι ℝ)
    (he : ∀ i j, M i j = ∑ x, U i x * U j x * f x)
    (hn : N.PosSemidef) (hdiag : ∀ i, N i i = 1)
    (H : ℝ → ℝ) (hb : ∀ y, 1 ≤ y → Real.log y / 2 ≤ H y ∧ H y ≤ Real.log y / 2 + 1) :
    3 * (Fintype.card ι : ℝ) / 10 ≤
      ((shearModes (doubleShear M) (leftHalf ι)).map H).sum -
      ((shearModes (doubleShear N) (leftHalf ι)).map H).sum := by
  let D : Matrix ι X ℝ := Matrix.of U
  have hd : D * Dᵀ = 1 := by
    ext i j
    simpa [D, Matrix.mul_apply, Matrix.one_apply] using hU i j
  have hm : M = D * diagonal f * Dᵀ := by
    ext i j
    rw [he, Matrix.mul_apply]
    refine sum_congr rfl (fun x _ => ?_)
    rw [mul_diagonal, transpose_apply]
    change U i x * U j x * f x = U i x * f x * U j x
    ring
  have ha : M.IsHermitian := by
    rw [isHermitian_iff_isSymm, Matrix.IsSymm, hm, transpose_mul, transpose_mul,
      diagonal_transpose, transpose_transpose, Matrix.mul_assoc]
  obtain ⟨V,p,hv,hp⟩ := diagonalize_sector ha
  obtain ⟨Z,m,hz,hz'⟩ := diagonalize_sector hn.isHermitian
  let W := Dᵀ * V
  have hw : Wᵀ * W = 1 := by
    rw [show W = Dᵀ * V from rfl, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc Vᵀ, hd, Matrix.mul_one, hv]
  have hc : Wᵀ * (diagonal f * W) = diagonal p := by
    calc
      _ = Vᵀ * (M * V) := by
        unfold W
        rw [hm, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hp, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  obtain ⟨loss,h₁,h₂,h₃⟩ := sector_loss hw hc hs
  obtain ⟨h₄,h₅⟩ := retained_spectrum hn hdiag hz hz'
  rw [half_spectral_sum hv hp, half_spectral_sum hz hz']
  exact compressed_gap p m loss h₁ h₂ (h₃.trans hsize) h₄ h₅.le H hb

end SpectralGap
end

#print axioms SpectralGap.sector_loss
#print axioms SpectralGap.sector_gap
