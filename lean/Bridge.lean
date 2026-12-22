import ProductLift
import ShearModes
import GroupGap
import ParityGap

/-! # From a one-coordinate flag to all small Gaussian modes -/
noncomputable section
namespace SpectralGap
open Finset Matrix GaussianLoops.Fluctuation

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem two_moments {m : ℕ} (hm : 4 ≤ m) :
    (∑ g : OG m, score g) = (Fintype.card (OG m) : ℝ) ∧
    (∑ g : OG m, score g ^ 2) ≤ (Fintype.card (OG m) : ℝ) * 1321 := by
  have hf : (∑ g : OG m, (11:ℝ)^fixedDim g.val) = (Fintype.card (OG m) : ℝ) * 12 := by
    exact_mod_cast fixed_first_moment hm
  constructor
  · unfold score
    rw [sum_sub_distrib,hf,sum_const,nsmul_eq_mul,card_univ]
    ring
  · exact energy_sum univ (fun g : OG m => fixedDim g.val)
      (by rw [card_univ]; exact hf)
      (by rw [card_univ]; exact_mod_cast fixed_second_moment hm)

variable {G I J V : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
variable [Fintype V] [DecidableEq V]

def coeff (l : List I) (f : G → ℝ) (v : J → G → ℝ) (u w : I → J) :=
    ∑ x : I → G, wave v u x * wave v w x * f (word l x)

theorem local_lift {k : ℕ} (l : List I) (hl : l.Nodup) (hc : ∀ c, c ∈ l)
    (f : G → ℝ) (v : J → G → ℝ) (z : J → ℤ)
    (orth : ∀ i j, 1 < |z i - z j| → ∀ a b : G, ∑ g, v i g * v j g * f (a*g*b) = 0)
    (u w : V → I → J) (flip : ∀ i c, z (w i c) = -z (u i c))
    (sgn : V → ℝ) (good : ∀ i, ∃ c, 2*(k:ℤ)+2 < |z (u i c)|) :
    let P : Matrix V V ℝ := Matrix.of fun i j => coeff l f v (u i) (u j)
    let Q : Matrix V V ℝ := Matrix.of fun i j => sgn j * coeff l f v (u i) (w j)
    ∀ s : Finset (V ⊕ V), s.card ≤ k →
      shearModes (doubleShear (P-Q)) s = shearModes (doubleShear (P+Q)) s := by
  intro P Q
  apply double_local_modes (h := fun i c => z (u i c)) good
  · intro i j h c
    by_contra! hh
    exact h (lifted_band l hl c (hc c) f v (u i) (u j) (orth _ _ hh))
  · intro i j h c
    by_contra! hh
    have he : 1 < |z (u i c) - z (w j c)| := by rwa [flip, sub_neg_eq_add]
    exact h (mul_eq_zero_of_right _ (lifted_band l hl c (hc c) f v (u i) (w j) (orth _ _ he)))

theorem flat_moments {m : ℕ} (hm : 4 ≤ m)
    (l : List I) (hl : l.Nodup) (c : I) (hc : c ∈ l)
    (v : J → OG m → ℝ) (u : I → J) (hv : ∀ i, ∑ g, v (u i) g ^ 2 = 1)
    (flat : ∀ g, v (u c) g ^ 2 = (Fintype.card (OG m) : ℝ)⁻¹) :
    coeff l score v u u = 1 ∧
    ∑ x : I → OG m, wave v u x ^ 2 * score (word l x)^2 ≤ 1321 := by
  obtain ⟨ha,hb⟩ := two_moments hm
  have hpos : 0 < (Fintype.card (OG m) : ℝ) := by positivity
  constructor
  · have H := slice l hl c hc score (fun i g => v (u i) g ^ 2) 1
    simp only [hv, prod_const_one, one_mul] at H
    simp only [coeff, ← sq, wave, ← prod_pow]
    apply H
    intro a b
    simp only [flat, ← mul_sum]
    have hs : ∑ g : OG m, score (a*g*b) = ∑ g : OG m, score g :=
      Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight b)) _ _ (fun _ => rfl)
    rw [hs, ha, inv_mul_cancel₀ hpos.ne']
  · rw [lifted_energy l hl c hc score v u hv flat, inv_mul_le_iff₀ hpos]
    exact hb

end SpectralGap
end
#print axioms SpectralGap.local_lift
#print axioms SpectralGap.flat_moments
