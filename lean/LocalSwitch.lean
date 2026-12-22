import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Local switching of two sheets

Each vertex carries a family of integer heights. A gap in the occupied
absolute heights separates the outer vertices, where one coordinate
determines the signs, from a strictly smaller problem. Applying the
switch to paths of length one and two controls both the matrix and
the principal block of its full square.
-/

namespace SpectralGap
open Finset Matrix

variable {V C : Type*} {h : V → C → ℤ}

def Near (h : V → C → ℤ) (i j : V) : Prop := ∀ c, |h i c - h j c| ≤ 2

def Across (h : V → C → ℤ) (i j : V) : Prop := ∀ c, |h i c + h j c| ≤ 2

private lemma empty_band (s : Finset V) (f : V → ℤ) :
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ 2*(s.card : ℤ) ∧
      ∀ i ∈ s, |f i| ≤ t ∨ t+2 < |f i| := by
  let g := fun i => ((f i).natAbs + 1) / 2
  have hc : (s.image g).card < (Icc 1 (s.card+1)).card := by
    rw [Nat.card_Icc]
    have : (s.image g).card ≤ s.card := card_image_le
    omega
  obtain ⟨k, hk, hgap⟩ := exists_mem_notMem_of_card_lt_card hc
  rw [mem_Icc] at hk
  refine ⟨2*((k:ℤ)-1), by omega, by omega, ?_⟩
  intro i hi
  have hne : ((f i).natAbs + 1) / 2 ≠ k :=
    fun he => hgap (mem_image.mpr ⟨i,hi,he⟩)
  rw [← Int.natCast_natAbs]
  omega

private def patch (t x : ℤ) (a : ℝ) : ℝ :=
  if t < x then 1 else if x < -t then -1 else a

private lemma patch_eq {t x y : ℤ} {a b : ℝ} (ht : 0 ≤ t)
    (hx : |x| ≤ t ∨ t+2 < |x|) (hy : |y| ≤ t ∨ t+2 < |y|)
    (hne : |x-y| ≤ 2) (he : |x| ≤ t → |y| ≤ t → a = b) :
    patch t x a = patch t y b := by
  simp only [abs_le, lt_abs] at hx hy hne he
  unfold patch
  split_ifs <;> first | rfl | omega | exact he (by constructor <;> omega) (by constructor <;> omega)

private lemma patch_opp {t y : ℤ} (ht : 0 ≤ t) (b : ℝ) :
    patch t (-y) (-b) = -patch t y b := by
  unfold patch
  split_ifs <;> first | rfl | omega | norm_num

/-- A common choice of signs handles both kinds of adjacency on a small set. -/
theorem local_sheet (s : Finset V) (good : ∀ i ∈ s, ∃ c, 2*(s.card : ℤ)+2 < |h i c|) :
    ∃ d : V → ℝ, (∀ i, d i * d i = 1) ∧ ∀ i ∈ s, ∀ j ∈ s,
      (Near h i j → d i = d j) ∧ (Across h i j → d i = -d j) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · exact ⟨fun _ => 1, by simp, by simp⟩
    obtain ⟨c, hc⟩ := good v hv
    obtain ⟨t, ht, hu, hgap⟩ := empty_band s (fun i => h i c)
    let u := s.filter fun i => |h i c| ≤ t
    have hsub : u ⊂ s := by
      refine ⟨filter_subset _ _, ?_⟩
      intro hbad
      have hh : |h v c| ≤ t := (mem_filter.mp (hbad hv)).2
      omega
    have hg : ∀ i ∈ u, ∃ c, 2*(u.card : ℤ)+2 < |h i c| := by
      intro i hi
      obtain ⟨c', hc'⟩ := good i (hsub.1 hi)
      have hh := Finset.card_lt_card hsub
      exact ⟨c', by omega⟩
    obtain ⟨d, hd, he⟩ := ih u hsub hg
    refine ⟨fun i => patch t (h i c) (d i), ?_, ?_⟩
    · intro i
      simp only [patch]
      split_ifs <;> simp [hd]
    intro i hi j hj
    constructor
    · intro hn
      exact patch_eq ht (hgap i hi) (hgap j hj) (hn c) fun h₁ h₂ =>
        (he i (mem_filter.mpr ⟨hi,h₁⟩) j (mem_filter.mpr ⟨hj,h₂⟩)).1 hn
    · intro ha
      rw [← patch_opp ht (y := h j c)]
      apply patch_eq ht (hgap i hi) (by simpa using hgap j hj) (by simpa using ha c)
      intro h₁ h₂
      rw [abs_neg] at h₂
      exact (he i (mem_filter.mpr ⟨hi,h₁⟩) j (mem_filter.mpr ⟨hj,h₂⟩)).2 ha

private lemma switch_pair {a b p q : ℝ} (hb : b * b = 1)
    (hp : p ≠ 0 → a = b) (hq : q ≠ 0 → a = -b) :
    p - q = a * (p+q) * b := by
  have hu : a * b * p = p := by
    by_cases h : p = 0
    · simp [h]
    rw [hp h, hb, one_mul]
  have hv : a * b * q = -q := by
    by_cases h : q = 0
    · simp [h]
    rw [hq h, neg_mul, hb, neg_one_mul]
  rw [show a * (p+q) * b = a*b*p + a*b*q by ring, hu, hv, sub_eq_add_neg]

private lemma switch_path {a b p q u v : ℝ} (hb : b * b = 1)
    (h₁ : p ≠ 0 → u ≠ 0 → a = b) (h₂ : q ≠ 0 → v ≠ 0 → a = b)
    (h₃ : p ≠ 0 → v ≠ 0 → a = -b) (h₄ : q ≠ 0 → u ≠ 0 → a = -b) :
    (p-q)*(u-v) = a * ((p+q)*(u+v)) * b := by
  rw [show (p-q)*(u-v) = (p*u + q*v) - (p*v + q*u) by ring,
      show (p+q)*(u+v) = (p*u + q*v) + (p*v + q*u) by ring]
  refine switch_pair hb (fun hp => ?_) (fun hq => ?_)
  · by_cases h : p*u = 0
    · rw [h, zero_add] at hp
      exact h₂ (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)
    exact h₁ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
  · by_cases h : p*v = 0
    · rw [h, zero_add] at hq
      exact h₄ (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)
    exact h₃ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

/-- A single local diagonal sign matrix conjugates the restrictions
of the two matrices and the restrictions of their full squares. The
intermediate vertex of a two-step path need not belong to the set. -/
theorem local_switch [Fintype V] [DecidableEq V] (s : Finset V)
    (good : ∀ i ∈ s, ∃ c, 2*(s.card : ℤ)+2 < |h i c|)
    (P Q : Matrix V V ℝ)
    (hP : ∀ i j, P i j ≠ 0 → ∀ c, |h i c - h j c| ≤ 1)
    (hQ : ∀ i j, Q i j ≠ 0 → ∀ c, |h i c + h j c| ≤ 1) :
    ∃ d : V → ℝ, (∀ i, d i * d i = 1) ∧ ∀ i ∈ s, ∀ j ∈ s,
      (P-Q) i j = d i * (P+Q) i j * d j ∧
      ((P-Q)^2) i j = d i * ((P+Q)^2) i j * d j := by
  obtain ⟨d, hd, he⟩ := local_sheet s good
  refine ⟨d, hd, fun i hi j hj => ?_⟩
  obtain ⟨hn, ha⟩ := he i hi j hj
  constructor
  · apply switch_pair (hd j)
    · exact fun hp => hn fun c => (hP i j hp c).trans (by decide)
    · exact fun hq => ha fun c => (hQ i j hq c).trans (by decide)
  rw [pow_two, pow_two, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.add_apply, Matrix.sub_apply]
  apply switch_path (hd j)
  · intro hp hu
    apply hn
    intro c
    have h₁ := abs_le.mp (hP i k hp c)
    have h₂ := abs_le.mp (hP k j hu c)
    rw [abs_le]
    omega
  · intro hq hv
    apply hn
    intro c
    have h₁ := abs_le.mp (hQ i k hq c)
    have h₂ := abs_le.mp (hQ k j hv c)
    rw [abs_le]
    omega
  · intro hp hv
    apply ha
    intro c
    have h₁ := abs_le.mp (hP i k hp c)
    have h₂ := abs_le.mp (hQ k j hv c)
    rw [abs_le]
    omega
  · intro hq hu
    apply ha
    intro c
    have h₁ := abs_le.mp (hQ i k hq c)
    have h₂ := abs_le.mp (hP k j hu c)
    rw [abs_le]
    omega

end SpectralGap

#print axioms SpectralGap.local_sheet
#print axioms SpectralGap.local_switch
