import Representatives
import TensorRows
import Restriction
import Sector

/-!
# An unconditional growing-cutoff existence theorem
For arbitrary k we construct symmetric shear matrices with bounded
squared norms in every row, identical modes on all sets of size ≤ k,
and extensive entropy differences on the left half for both entropies.
-/
noncomputable section
namespace SpectralGap
open Matrix Finset GaussianLoops.Fluctuation GaussianLoops.Tilt

private lemma row_double {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (h : ∀ i, ∑ j, (M i j)^2 ≤ 1321) (i : V ⊕ V) :
    doubleShear M i i = 0 ∧ ∑ j, (doubleShear M i j)^2 ≤ 1321 := by
  cases i with
  | inl x => simpa [doubleShear,Fintype.sum_sum_type] using h x
  | inr x => simpa [doubleShear,Fintype.sum_sum_type] using h x

abbrev Sites (D : ℕ) := Fin D ⊕ Fin D

def gapOnHalf {D : ℕ} (P N : Matrix (Sites D) (Sites D) ℝ) (H : ℝ → ℝ) :=
  ((shearModes P (leftHalf (Fin D))).map H).sum -
    ((shearModes N (leftHalf (Fin D))).map H).sum

theorem growing_cutoff (k : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ P N : Matrix (Sites D) (Sites D) ℝ,
      P.IsSymm ∧ N.IsSymm ∧
      (∀ i, P i i = 0 ∧ ∑ j, (P i j)^2 / 4 ≤ 1321/4) ∧
      (∀ i, N i i = 0 ∧ ∑ j, (N i j)^2 / 4 ≤ 1321/4) ∧
      (∀ S : Finset (Sites D), S.card ≤ k → shearModes P S = shearModes N S) ∧
      3 * (Fintype.card (Sites D) : ℝ) / 20 ≤ gapOnHalf P N thermal ∧
      3 * (Fintype.card (Sites D) : ℝ) / 20 ≤ gapOnHalf P N (fun y => Real.log y/2) := by
  classical
  let a := 2*k+3
  let m := 4*a+4
  have ha : 0 < a := by unfold a; omega
  have hk : 2*(k:ℤ)+2 < (a:ℤ) := by unfold a; omega
  have hm : 4*a+2 < m := by unfold m; omega
  have hm' : 4 ≤ m := by unfold m; omega
  have hev : Even m := by rw [Nat.even_iff]; unfold m; omega
  have hR : 0 < cap m := by unfold cap; positivity
  obtain ⟨J,inst,dec,⟨B⟩⟩ := adapted_basis_exists hm
  obtain ⟨p,D,hp,hD,hsize,u,hi,hj,good⟩ := representatives ha B hR
  obtain ⟨U,P,Q,hu,huw,hP,hQ,hd,hr,hs⟩ := tensor_rows hk hm B u hi hj good
  obtain ⟨hn,Y,hy,hM⟩ := restriction signs value U sign_cases hu huw P Q hP hQ (value_minus hev)
  let X := {x : samples p m // signs x = 1}
  have hx : (Fintype.card X : ℝ) = (Fintype.card (samples p m) : ℝ)/2 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast word_sector_card hm' hp
  have hsize' : ((Fintype.card X : ℝ) - Fintype.card (Fin D)) * cap m ≤
      (Fintype.card (Fin D) : ℝ)*10 := by rwa [hx,Fintype.card_fin]
  have plus : (P+Q).IsSymm := by
    ext i j
    rw [transpose_apply, hM, hM]
    apply sum_congr rfl
    intro x _
    ring
  have hgap (H : ℝ → ℝ) (h : ∀ y, 1 ≤ y → Real.log y/2 ≤ H y ∧ H y ≤ Real.log y/2+1) :
      3 * (Fintype.card (Sites D) : ℝ) / 20 ≤
      gapOnHalf (doubleShear (P+Q)) (doubleShear (P-Q)) H := by
    have hw := SpectralGap.sector_gap Y (fun x => value x.val) hy
      (fun x => value_plus hev x.val x.property) hsize' (P+Q) (P-Q) hM hn hd H h
    rw [show Fintype.card (Sites D) = _ from Fintype.card_sum, Nat.cast_add]
    unfold gapOnHalf
    linarith
  refine ⟨D,hD,_,_,doubleShear_symm plus,
    doubleShear_symm (isHermitian_iff_isSymm.mp hn.isHermitian),?_,?_,
    (fun S hS => (hs S hS).symm), hgap thermal thermal_bounds,
    hgap _ (fun _ _ => ⟨le_rfl,by linarith⟩)⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := row_double (P+Q) (fun i => (hr i).1) i
    rw [← sum_div]
    exact ⟨h₁,div_le_div_of_nonneg_right h₂ (by norm_num)⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := row_double (P-Q) (fun i => (hr i).2) i
    rw [← sum_div]
    exact ⟨h₁,div_le_div_of_nonneg_right h₂ (by norm_num)⟩

end SpectralGap
end
#print axioms SpectralGap.growing_cutoff
