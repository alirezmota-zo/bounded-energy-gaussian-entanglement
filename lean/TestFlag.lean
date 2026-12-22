import GroupGap

/-!
# The one-coordinate degree filtration and the signed band

A test of degree j reads the images of j fixed vectors. A function in the
j-th filtered space is a linear combination of such tests. The positive
grades correspond to successive layers, their determinant twists receive
negative grades, and the common orthogonal complement receives grade zero.
-/

noncomputable section
namespace GaussianLoops.Fluctuation
open Finset Matrix
variable {m i j r : ℕ} {u v : OG m → ℝ}

/-- Each generator can choose its own tuple of vectors. -/
def imageTests (m j : ℕ) : Set (OG m → ℝ) :=
  {f | ∃ x : Fin j → Vec m, ∀ g h : OG m,
    (∀ i, g.val *ᵥ x i = h.val *ᵥ x i) → f g = f h}

def testFlag (m j : ℕ) : Submodule ℝ (OG m → ℝ) :=
  Submodule.span ℝ (imageTests m j)

theorem constant_mem (m j : ℕ) (c : ℝ) :
    (fun _ : OG m => c) ∈ testFlag m j :=
  Submodule.subset_span ⟨fun _ => 0, fun _ _ _ => rfl⟩

theorem testFlag_mono (m : ℕ) (h : i ≤ j) : testFlag m i ≤ testFlag m j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  apply Submodule.span_le.mpr
  rintro f ⟨x,hx⟩
  apply Submodule.subset_span
  refine ⟨Fin.append x (fun _ : Fin k => 0), ?_⟩
  intro g h he
  exact hx g h (fun n => by simpa only [Fin.append_left] using he (Fin.castAdd k n))

theorem testFlag_mul (hu : u ∈ testFlag m i) (hv : v ∈ testFlag m j) :
    u*v ∈ testFlag m (i+j) := by
  refine Submodule.span_induction₂ (p := fun f g _ _ => f*g ∈ testFlag m (i+j))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
  · rintro f g ⟨x,hx⟩ ⟨y,hy⟩
    apply Submodule.subset_span
    refine ⟨Fin.append x y, ?_⟩
    intro a b he
    have hf := hx a b (fun n => by simpa only [Fin.append_left] using he (Fin.castAdd j n))
    have hg := hy a b (fun n => by simpa only [Fin.append_right] using he (Fin.natAdd i n))
    exact congrArg₂ (· * ·) hf hg
  · intro _ _; rw [zero_mul]; exact Submodule.zero_mem _
  · intro _ _; rw [mul_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ _ _ h k; rw [add_mul]; exact Submodule.add_mem _ h k
  · intro _ _ _ _ _ _ h k; rw [mul_add]; exact Submodule.add_mem _ h k
  · intro c _ _ _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  · intro c _ _ _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

def twist (u : OG m → ℝ) : OG m → ℝ := fun g => ogSign g * u g

theorem twist_twice (u : OG m → ℝ) : twist (twist u) = u := by
  ext g
  rw [twist, twist, ← mul_assoc, ← pow_two, sign_sq, one_mul]

theorem twist_sum_zero (h : 2*j < m) (hu : u ∈ testFlag m j) :
    ∑ g, twist u g = 0 := by
  refine Submodule.span_induction (p := fun f _ => ∑ g, twist f g = 0) ?_ ?_ ?_ ?_ hu
  · rintro f ⟨x,hx⟩
    exact small_orthogonality h x f hx
  · simp [twist]
  · intro f g _ _ hf hg
    simp only [twist, Pi.add_apply, mul_add, sum_add_distrib] at *
    rw [hf,hg,zero_add]
  · intro c f _ hf
    simp only [twist, Pi.smul_apply, smul_eq_mul, mul_left_comm (ogSign _) c, ← mul_sum] at *
    rw [hf,mul_zero]

/-- Untwisted and determinant-twisted filtered spaces are orthogonal. -/
theorem flag_orthogonal (h : 2*(i+j) < m)
    (hu : u ∈ testFlag m i) (hv : v ∈ testFlag m j) :
    ∑ g, u g * twist v g = 0 := by
  simpa only [twist, Pi.mul_apply, mul_left_comm (ogSign _)] using
    twist_sum_zero h (testFlag_mul hu hv)

def translateScore (a b : OG m) : OG m → ℝ := fun g => score (a*g*b)

theorem translate_mem (a b : OG m) : translateScore a b ∈ testFlag m 1 := by
  let t (x : Vec m) (g : OG m) : ℝ :=
    if a.val *ᵥ (g.val *ᵥ (b.val *ᵥ x)) = x then 1 else 0
  have he : translateScore a b = (∑ x, t x) - (fun _ => (11:ℝ)) := by
    ext g
    rw [Pi.sub_apply, Finset.sum_apply]
    exact score_translate a g b
  rw [he]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ ?_) (constant_mem _ _ _)
  intro x _
  apply Submodule.subset_span
  refine ⟨fun _ => b.val *ᵥ x, ?_⟩
  intro g h eq
  unfold t
  rw [eq 0]

/-- A translated score raises the degree by at most one. -/
theorem translate_raise (hu : u ∈ testFlag m i) (a b : OG m) :
    u * translateScore a b ∈ testFlag m (i+1) :=
  testFlag_mul hu (translate_mem a b)

structure FlagLayer (i : ℕ) (u : OG m → ℝ) : Prop where
  mem : u ∈ testFlag m i
  perp : ∀ j, j < i → ∀ v ∈ testFlag m j, ∑ g, u g * v g = 0

def Remainder (r : ℕ) (u : OG m → ℝ) : Prop :=
  ∀ j, j < r → ∀ v ∈ testFlag m j, (∑ g, u g * v g) = 0 ∧ (∑ g, u g * twist v g) = 0

/-- A permissible label for a single row in any adapted basis. -/
inductive Adapted (m r : ℕ) : ℤ → (OG m → ℝ) → Prop where
  | pos {i : ℕ} {u : OG m → ℝ} (hi : i < r) (hu : FlagLayer i u) :
      Adapted m r ((r:ℤ) - i) u
  | neg {i : ℕ} {u : OG m → ℝ} (hi : i < r) (hu : FlagLayer i u) :
      Adapted m r ((i:ℤ) - r) (twist u)
  | mid {u : OG m → ℝ} (hu : Remainder r u) : Adapted m r 0 u

theorem Adapted.flip {s : ℤ} (h : Adapted m r s u) : Adapted m r (-s) (twist u) := by
  cases h with
  | pos hi hu =>
    rw [neg_sub]
    exact .neg hi hu
  | neg hi hu =>
    rw [twist_twice, neg_sub]
    exact .pos hi hu
  | mid hu =>
    rw [neg_zero]
    apply Adapted.mid
    intro j hj v hv
    obtain ⟨h₁,h₂⟩ := hu j hj v hv
    constructor
    · rw [← h₂]
      exact sum_congr rfl fun g _ => by simp only [twist]; ring
    · rw [← h₁]
      exact sum_congr rfl fun g _ => by
        rw [twist,twist,mul_mul_mul_comm (ogSign g) (u g) (ogSign g), ← pow_two, sign_sq, one_mul]

theorem testFlag_zero (hu : u ∈ testFlag m 0) (a b : OG m) : u a = u b := by
  refine Submodule.span_induction (p := fun f _ => f a = f b) ?_ rfl ?_ ?_ hu
  · rintro f ⟨x,hx⟩
    exact hx a b (fun n => Fin.elim0 n)
  · intro f g _ _ hf hg
    exact congrArg₂ (· + ·) hf hg
  · intro c f _ hf
    exact congrArg (c • ·) hf

/-- The extreme grades supply a flat coordinate whenever a row is normalized. -/
theorem Adapted.flat {s : ℤ} (h : Adapted m r s u) (hr : 0 < r)
    (hs : |s| = (r:ℤ)) (hn : ∑ g, u g ^ 2 = 1) (a : OG m) :
    u a ^ 2 = (Fintype.card (OG m) : ℝ)⁻¹ := by
  have hc (b : OG m) : u b ^ 2 = u a ^ 2 := by
    cases h with
    | @pos j v hj hv =>
      rw [abs_of_pos (by omega)] at hs
      have : j = 0 := by omega
      subst j
      rw [testFlag_zero hv.mem b a]
    | @neg j v hj hv =>
      rw [abs_of_neg (by omega)] at hs
      have : j = 0 := by omega
      subst j
      simp only [twist,mul_pow,sign_sq,testFlag_zero hv.mem b a]
    | mid hu => rw [abs_zero] at hs; omega
  have he : (∑ _ : OG m, u a ^ 2) = 1 := (sum_congr rfl (fun g _ => (hc g).symm)).trans hn
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact (eq_inv_of_mul_eq_one_right he)

private def entry (u v : OG m → ℝ) (a b : OG m) :=
  ∑ g, u g * v g * score (a*g*b)

private theorem entry_swap (u v : OG m → ℝ) (a b : OG m) :
    entry u v a b = entry v u a b := by
  unfold entry
  exact sum_congr rfl fun g _ => by rw [mul_comm (u g)]

private theorem entry_twists (u v : OG m → ℝ) (a b : OG m) :
    entry (twist u) (twist v) a b = entry u v a b := by
  unfold entry
  apply sum_congr rfl
  intro g _
  rw [twist,twist,mul_mul_mul_comm (ogSign g) (u g) (ogSign g), ← pow_two, sign_sq, one_mul]

private theorem entry_lower (hu : FlagLayer i u) (hv : FlagLayer j v)
    (h : j+1 < i) (a b : OG m) : entry u v a b = 0 := by
  simpa only [entry,Pi.mul_apply,translateScore,mul_assoc] using
    hu.perp _ h _ (translate_raise hv.mem a b)

private theorem entry_same (hu : FlagLayer i u) (hv : FlagLayer j v)
    (h : i+1 < j ∨ j+1 < i) (a b : OG m) : entry u v a b = 0 := by
  rcases h with h|h
  · rw [entry_swap]; exact entry_lower hv hu h a b
  exact entry_lower hu hv h a b

private theorem entry_opposite (hu : FlagLayer i u) (hv : FlagLayer j v)
    (h : 2*(i+1+j) < m) (a b : OG m) : entry u (twist v) a b = 0 := by
  rw [show entry u (twist v) a b =
      ∑ g, (u * translateScore a b) g * twist v g from
        sum_congr rfl fun g _ => mul_right_comm _ _ _]
  exact flag_orthogonal h (translate_raise hu.mem a b) hv.mem

private theorem entry_mid (hu : Remainder r u) (hv : FlagLayer j v)
    (h : j+1 < r) (a b : OG m) : entry u v a b = 0 ∧ entry u (twist v) a b = 0 := by
  simpa only [entry,twist,Pi.mul_apply,translateScore,mul_assoc] using
    hu _ h _ (translate_raise hv.mem a b)

/-- All score translates are simultaneously banded on the signed grades. -/
theorem band_entry {s t : ℤ} (hm : 4*r+2 < m)
    (hu : Adapted m r s u) (hv : Adapted m r t v) (h : 1 < |s-t|) (a b : OG m) :
    ∑ g, u g * v g * score (a*g*b) = 0 := by
  change entry u v a b = 0
  rw [lt_abs] at h
  cases hu with
  | pos hi hu =>
    cases hv with
    | pos hj hv => exact entry_same hu hv (by omega) a b
    | neg hj hv => exact entry_opposite hu hv (by omega) a b
    | mid hv => rw [entry_swap]; exact (entry_mid hv hu (by omega) a b).1
  | neg hi hu =>
    cases hv with
    | pos hj hv => rw [entry_swap]; exact entry_opposite hv hu (by omega) a b
    | neg hj hv => rw [entry_twists]; exact entry_same hu hv (by omega) a b
    | mid hv => rw [entry_swap]; exact (entry_mid hv hu (by omega) a b).2
  | mid hu =>
    cases hv with
    | pos hj hv => exact (entry_mid hu hv (by omega) a b).1
    | neg hj hv => exact (entry_mid hu hv (by omega) a b).2
    | mid hv => omega

theorem adapted_band {I : Type*} (hm : 4*r+2 < m) (z : I → ℤ) (v : I → OG m → ℝ)
    (hv : ∀ i, Adapted m r (z i) (v i)) :
    ∀ i j, 1 < |z i-z j| → ∀ a b : OG m, ∑ g, v i g * v j g * score (a*g*b) = 0 :=
  fun i j => band_entry hm (hv i) (hv j)

end GaussianLoops.Fluctuation
end

#print axioms GaussianLoops.Fluctuation.testFlag_mono
#print axioms GaussianLoops.Fluctuation.flag_orthogonal
#print axioms GaussianLoops.Fluctuation.translate_raise
#print axioms GaussianLoops.Fluctuation.Adapted.flip
#print axioms GaussianLoops.Fluctuation.Adapted.flat
#print axioms GaussianLoops.Fluctuation.adapted_band
