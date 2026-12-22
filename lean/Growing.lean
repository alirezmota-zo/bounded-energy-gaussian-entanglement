import Existence
import AdaptedBasis
import Bridge
import TestFlag
import Leakage
import RowEstimate
import CubeBounds
import VonUpper

/-!
# A finite-matrix certificate for the energy construction

The input data describe representatives of paired tensor basis rows and the
full positive-sector completion. We keep the completion and its spectral
bounds explicit. The construction of these inputs is given in the paper.
-/
noncomputable section
namespace SpectralGap
open Matrix Finset GaussianLoops.Fluctuation GaussianLoops.Tilt

variable {V I J C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [Fintype C] {m k a : ℕ}

theorem retained_pair
    (hk : 2*(k:ℤ)+2 < a) (hm : 4*a+2 < m)
    (l : List I) (hl : l.Nodup) (hc : ∀ c, c ∈ l)
    (v : J → OG m → ℝ) (z : J → ℤ)
    (hv : ∀ i, Adapted m a (z i) (v i)) (hn : ∀ i, ∑ g, v i g ^ 2 = 1)
    (u w : V → I → J) (flip : ∀ i c, z (w i c) = -z (u i c))
    (sgn : V → ℝ) (hs : ∀ j, (sgn j)^2 = 1)
    (good : ∀ i, ∃ c, |z (u i c)| = a)
    (hu : ∀ i j, ∑ x, wave v (u i) x * wave v (u j) x = if i = j then 1 else 0)
    (hw : ∀ i j, ∑ x, wave v (w i) x * wave v (w j) x = if i = j then 1 else 0)
    (huw : ∀ i j, ∑ x, wave v (u i) x * wave v (w j) x = 0)
    (P Q : Matrix V V ℝ)
    (hp : ∀ i j, P i j = coeff l score v (u i) (u j))
    (hq : ∀ i j, Q i j = sgn j * coeff l score v (u i) (w j))
    (A : Matrix (V ⊕ C) (V ⊕ C) ℝ) (R : ℝ)
    (hA : A.IsSymm) (hb : A.toBlocks₁₁ = P+Q)
    (hlow : ∀ x : V ⊕ C → ℝ, 100 * ∑ j, (x j)^2 ≤ ∑ j, ((A *ᵥ x) j)^2)
    (hr : ∀ j : C, ∑ t, (A (Sum.inr j) t)^2 ≤ R)
    (hsize : (Fintype.card C : ℝ) * R ≤ (Fintype.card V : ℝ) * 10)
    (hps : (P-Q).PosSemidef) :
    (∀ i, (∑ j, ((P+Q) i j)^2 ≤ 1321) ∧ (∑ j, ((P-Q) i j)^2 ≤ 1321)) ∧
    (∀ S : Finset (V ⊕ V), S.card ≤ k → shearModes (doubleShear (P-Q)) S =
                         shearModes (doubleShear (P+Q)) S) ∧
    (∀ H : ℝ → ℝ, (∀ y, 1 ≤ y → Real.log y / 2 ≤ H y ∧ H y ≤ Real.log y / 2 + 1) →
      3 * (Fintype.card V : ℝ) / 10 ≤
      ((shearModes (doubleShear (P+Q)) (leftHalf V)).map H).sum -
      ((shearModes (doubleShear (P-Q)) (leftHalf V)).map H).sum) := by
  have band := adapted_band hm z v hv
  have ha : 0 < a := by omega
  have moments (i : V) :
      P i i = 1 ∧ ∑ x, wave v (u i) x ^ 2 * score (word l x)^2 ≤ 1321 := by
    obtain ⟨c, he⟩ := good i
    rw [hp]
    exact flat_moments (by omega) l hl c (hc c) v (u i) (fun t => hn _)
      ((hv _).flat ha he (hn _))
  have hP (i j : V) (h : P i j ≠ 0) (c : I) : |z (u i c) - z (u j c)| ≤ 1 := by
    by_contra! hh
    rw [hp] at h
    exact h (lifted_band l hl c (hc c) score v (u i) (u j) (band _ _ hh))
  have hQ (i j : V) (h : Q i j ≠ 0) (c : I) : |z (u i c) + z (u j c)| ≤ 1 := by
    by_contra! hh
    have he : 1 < |z (u i c) - z (w j c)| := by rwa [flip, sub_neg_eq_add]
    rw [hq] at h
    exact h (mul_eq_zero_of_right _ (lifted_band l hl c (hc c) score v (u i) (w j) (band _ _ he)))
  have high (i : V) : ∃ c, 2*(k:ℤ)+2 < |z (u i c)| := by
    obtain ⟨c,he⟩ := good i
    exact ⟨c, by omega⟩
  have rows := band_row_estimate (h := fun i c => z (u i c))
    (fun i => wave v (u i)) (fun i => wave v (w i)) P Q
    (fun x => score (word l x)) sgn hs hu hw huw hp hq
    (fun i => by obtain ⟨c,he⟩ := high i; exact ⟨c, by omega⟩)
    hP hQ (fun i => (moments i).2)
  refine ⟨fun i => (rows i).2, double_local_modes (h := fun i c => z (u i c))
    high P Q hP hQ, ?_⟩
  intro H hf
  have diag (i : V) : (P-Q) i i = 1 := by
    rw [Matrix.sub_apply, (moments i).1, (rows i).1, sub_zero]
  simpa only [hb] using shear_leakage_gap hA hlow hr hsize hps diag H hf

end SpectralGap
end
#print axioms SpectralGap.retained_pair
