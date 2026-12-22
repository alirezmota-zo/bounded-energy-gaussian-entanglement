import Network

/-! # Local spectra, energy, and recognition of the macroscopic cut

All energy and entropy functions use vacuum covariance I.  A site has mean
occupation (K_ii + G_ii - 2)/4.  The graph is recovered from singleton
and pair spectra, so any permutation matching all spectra must preserve it.
-/
noncomputable section
open Matrix Finset
namespace GaussianLoops.Tilt

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}

def occupation (M : Matrix ι ι ℝ) (i : ι) := (M i i + M⁻¹ i i - 2)/4

def entropy (M : Matrix ι ι ℝ) (A : Finset ι) := -Real.log (moment₂ M A)

/-- Change of signs on one subarray preserves all squared normal modes. -/
theorem signs_modes {M N : Matrix ι ι ℝ} (A : Finset ι)
    (d : ι → ℝ) (hd : ∀ i, d i * d i = 1)
    (h : ∀ i ∈ A, ∀ j ∈ A, M i j = d i * N i j * d j ∧
      M⁻¹ i j = d i * N⁻¹ i j * d j) :
    modes M A = modes N A := by
  let D : Matrix ↥A ↥A ℝ := diagonal (fun i => d i.val)
  have dd : D * D = 1 := by simp [D, diagonal_mul_diagonal, hd]
  have eq : modeMatrix M A = D * modeMatrix N A * D := by
    ext i j
    simp only [D, mul_diagonal, diagonal_mul]
    simp only [modeMatrix, Matrix.mul_apply, submatrix_apply,
      Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro k _
    rw [(h i i.property k k.property).2, (h k k.property j j.property).1]
    linear_combination d i * N⁻¹ i k * N k j * d j * hd k
  rw [modes, modes, eq, charpoly_mul_comm, ← Matrix.mul_assoc, dd, one_mul]

theorem small {U : V m → FM n}
    (hi : ∀ s : ℝ, s^2 = 1 → (state U s)⁻¹ = mix U (K m s)⁻¹)
    (hm : 4 ≤ m) (A : Finset (Site m n)) (ha : A.card < m) :
    modes (state U (-1)) A = modes (state U 1) A := by
  obtain ⟨d, hd, h⟩ := blind_K hm (A.image Prod.fst) (lt_of_le_of_lt card_image_le ha)
    (fun _ hs => inv m hs)
  apply signs_modes A (fun i => d i.1) (fun i => hd i.1)
  intro i hi' j hj
  obtain ⟨hk, hg⟩ := h i.1 (mem_image_of_mem _ hi') j.1 (mem_image_of_mem _ hj)
  rw [hi (-1) (by norm_num), hi 1 (by norm_num)]
  simp only [state, mix, hk, hg]
  constructor <;> ring

theorem pzero (hm : 4 ≤ m) (s : ℝ) (i : V m) : P m s i i = 0 := by
  cases i with
  | inl i | inr i =>
    simp [P, tilt, shiftCycle, show ¬(i.val = 0 ∧ i.val+1 = m) by omega]

theorem energy {U : V m → FM n} (ho : ortho U) (hm : 4 ≤ m) {s : ℝ} (hs : s^2 = 1)
    (hi : (state U s)⁻¹ = mix U (K m s)⁻¹) (i : Site m n) :
    occupation (state U s) i = 25/44 := by
  rw [occupation, hi, inv m hs]
  norm_num [state, mix, K, ho i.1, pzero hm]

theorem mix_one (U : V m → FM n) (ho : ortho U) (i j : Site m n) (h : i ≠ j) :
    mix U 1 i j = 0 := by
  rcases i with ⟨x, a⟩
  rcases j with ⟨y, b⟩
  by_cases e : x = y
  · subst y
    simp_all [mix, ho x]
  · simp [mix, e]

theorem edge {U : V m → FM n} (ho : ortho U) (hm : 4 ≤ m) {s : ℝ} (hs : s^2 = 1)
    (hi : (state U s)⁻¹ = mix U (K m s)⁻¹) (i j : Site m n) :
    interaction (state U s) i j = (25/11 : ℝ) * (mix U (P m s) i j)^2 := by
  by_cases h : i = j
  · subst j
    simp [interaction, mix, pzero hm]
  have hz := mix_one U ho i j h
  rw [interaction, ite_eq_right h, hi, inv m hs]
  simp only [mix] at hz
  simp only [state, K, mix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sub_mul, hz, zero_sub, mul_assoc (36/11 : ℝ), add_mul, hz, zero_add]
  ring

theorem edge_of_spectra {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef)
    (e : Equiv.Perm ι) (h : ∀ A : Finset ι, A.card ≤ 2 → modes M A = modes N (A.map e.toEmbedding))
    (i j : ι) : interaction M i j = interaction N (e i) (e j) := by
  by_cases hij : i = j
  · subst j
    simp [interaction]
  have single (i : ι) : excess M {i} = excess N {e i} := by
    simp [excess, h {i} (by simp)]
  have pair : excess M {i,j} = excess N {e i,e j} := by
    simp [excess, h {i,j} (by simp [hij])]
  rw [interaction_polarization hM hij, interaction_polarization hN (e.injective.ne hij),
    single, single, pair]

end GaussianLoops.Tilt
end
#print axioms GaussianLoops.Tilt.small
#print axioms GaussianLoops.Tilt.energy
#print axioms GaussianLoops.Tilt.edge
#print axioms GaussianLoops.Tilt.edge_of_spectra
