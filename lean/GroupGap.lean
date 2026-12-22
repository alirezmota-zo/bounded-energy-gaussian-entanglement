import OrbitCounts
import ParityGap

/-!
# A bounded second moment with a macroscopic determinant bias

On an even-dimensional orthogonal group, a right multiplication that fixes
a test vector interchanges the two determinant sectors. Thus the conditional
mean of the fixed-vector count agrees with the unconditional mean.
-/

noncomputable section
namespace GaussianLoops.Fluctuation
open Matrix Finset GaussianLoops.Tilt
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable {m k : ℕ}

def ogSign (g : OG m) : ℝ := if g.val.det = 1 then 1 else -1
def score (g : OG m) : ℝ := 11 ^ fixedDim g.val - 11
def sector (m : ℕ) (d : Eleven) := (univ : Finset (OG m)).filter (fun g => g.val.det = d)

theorem det_cases (g : OG m) : g.val.det = 1 ∨ g.val.det = -1 := by
  rw [det_rank_parity _ ((Matrix.mem_orthogonalGroup_iff _ _).mp g.property)]
  rcases Nat.even_or_odd (g.val - 1).rank with h|h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

theorem det_comp (g h : OG m) : (g*h).val.det = g.val.det * h.val.det :=
  Matrix.det_mul _ _

theorem sign_mul (g h : OG m) : ogSign (g*h) = ogSign g * ogSign h := by
  have hne : (-1 : Eleven) ≠ 1 := by decide
  rcases det_cases g with hg | hg <;> rcases det_cases h with hh | hh <;>
    simp [ogSign, hg, hh, hne]

theorem sign_sq (g : OG m) : (ogSign g) ^ 2 = 1 := by
  unfold ogSign
  split <;> norm_num

/-- Every two-sided translate is a sum of one-vector tests and a constant. -/
theorem score_translate (a g b : OG m) :
    score (a*g*b) =
      (∑ x : Vec m, if a.val *ᵥ (g.val *ᵥ (b.val *ᵥ x)) = x then (1:ℝ) else 0) - 11 := by
  have he : 11 ^ fixedDim (a*g*b).val =
      ∑ x : Vec m, if (a*g*b).val *ᵥ x = x then (1:ℕ) else 0 := by
    rw [← fixed_count_eleven (a*g*b).val, Fintype.card_subtype, ← sum_filter]
    simp
  have ht := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at ht
  unfold score
  simp only [Submonoid.coe_mul, ht]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem small_orthogonality (hk : 2*k < m) (x : Fin k → Vec m) (f : OG m → ℝ)
    (hf : ∀ g h : OG m, (∀ i, g.val *ᵥ x i = h.val *ᵥ x i) → f g = f h) :
    ∑ g : OG m, ogSign g * f g = 0 := by
  obtain ⟨r,hr,hrx⟩ := reflection_exists hk x
  have hs : ogSign r = -1 := by simp [ogSign, hr, show (-1:Eleven) ≠ 1 by decide]
  have H : (∑ g : OG m, ogSign g * f g) = ∑ g : OG m, -(ogSign g * f g) := by
    refine Fintype.sum_equiv (Equiv.mulRight r) _ _ ?_
    intro g
    change ogSign g * f g = -(ogSign (g*r) * f (g*r))
    have he : f (g*r) = f g := by
      apply hf
      intro i
      change (g.val * r.val) *ᵥ x i = _
      rw [← Matrix.mulVec_mulVec, hrx]
    rw [he,sign_mul,hs]
    ring
  rw [sum_neg_distrib] at H
  linarith

private theorem balanced_sum {R : Type*} [AddCommMonoid R] (hm : 4 ≤ m)
    (x : Vec m) (f : Vec m → R) :
    ∑ g ∈ sector m 1, f (g.val *ᵥ x) = ∑ g ∈ sector m (-1), f (g.val *ᵥ x) := by
  obtain ⟨r,hr,hrx⟩ := reflection_exists (k := 1) (m := m) (by omega) (fun _ => x)
  simp only [sector, sum_filter]
  refine Fintype.sum_equiv (Equiv.mulRight r) _ _ ?_
  intro g
  change (if g.val.det = 1 then f (g.val *ᵥ x) else 0) =
    if (g*r).val.det = -1 then f ((g.val * r.val) *ᵥ x) else 0
  rw [← Matrix.mulVec_mulVec, hrx 0, det_comp, hr, mul_neg_one]
  simp only [neg_inj]

theorem sector_balance (hm : 4 ≤ m) : (sector m 1).card = (sector m (-1)).card := by
  simpa using balanced_sum hm 0 (fun _ => (1:ℕ))

theorem sector_add (m : ℕ) {R : Type*} [AddCommMonoid R] (f : OG m → R) :
    ∑ g ∈ sector m 1, f g + ∑ g ∈ sector m (-1), f g = ∑ g, f g := by
  simp only [sector, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  have hne : (-1 : Eleven) ≠ 1 := by decide
  rcases det_cases g with h|h <;> simp [h, hne, Ne.symm hne]

theorem sector_card (hm : 4 ≤ m) :
    (sector m 1).card + (sector m 1).card = Fintype.card (OG m) := by
  simpa [sector_balance hm] using sector_add m (fun _ => (1:ℕ))

theorem sector_first_moment (hm : 4 ≤ m) :
    ∑ g ∈ sector m (-1), 11 ^ fixedDim g.val = (sector m (-1)).card * 12 := by
  have he (g : OG m) : 11 ^ fixedDim g.val =
      ∑ x : Vec m, if g.val *ᵥ x = x then (1:ℕ) else 0 := by
    rw [← fixed_count_eleven g.val, Fintype.card_subtype, ← sum_filter]
    simp
  have h : (∑ g ∈ sector m 1, 11 ^ fixedDim g.val) =
      ∑ g ∈ sector m (-1), (11:ℕ) ^ fixedDim g.val := by
    simp_rw [he]
    rw [sum_comm,sum_comm (s := sector m (-1))]
    exact sum_congr rfl fun x _ => balanced_sum hm x (fun y => if y = x then (1:ℕ) else 0)
  have hs := sector_add m (fun g => (11:ℕ) ^ fixedDim g.val)
  rw [h, fixed_first_moment hm, ← sector_card hm, sector_balance hm] at hs
  omega

theorem group_energy (hm : 4 ≤ m) :
    ∑ g : OG m, score g ^ 2 ≤ (Fintype.card (OG m) : ℝ) * 1321 := by
  have h := energy_sum (univ : Finset (OG m)) (fun g => fixedDim g.val)
  rw [card_univ] at h
  exact h (by exact_mod_cast fixed_first_moment hm) (by exact_mod_cast fixed_second_moment hm)

theorem sector_gap (hm : 4 ≤ m) (he : Even m) (H : ℝ → ℝ)
    (hb : ∀ y, 1 ≤ y → Real.log y / 2 ≤ H y ∧ H y ≤ Real.log y / 2 + 1) :
    (sector m 1).card / (2:ℝ) ≤ (∑ g ∈ sector m 1, H (1 + score g ^ 2)) -
      ∑ g ∈ sector m (-1), H (1 + score g ^ 2) := by
  have hp (g : OG m) := fixed_parity (g := g.val) (by rwa [Fintype.card_fin])
    ((Matrix.mem_orthogonalGroup_iff _ _).mp g.property)
  apply parity_gap _ _ (fun g : OG m => fixedDim g.val) _ _ (sector_balance hm) _ H hb
  · exact fun g hg => (hp g).1.mp (mem_filter.mp hg).2
  · exact fun g hg => (hp g).2.mp (mem_filter.mp hg).2
  · exact_mod_cast sector_first_moment hm

theorem group_gap (hm : 4 ≤ m) (he : Even m) (H : ℝ → ℝ)
    (hb : ∀ y, 1 ≤ y → Real.log y / 2 ≤ H y ∧ H y ≤ Real.log y / 2 + 1) :
    (Fintype.card (OG m) : ℝ) / 4 ≤ ∑ g : OG m, ogSign g * H (1 + score g ^ 2) := by
  rw [← sector_add]
  have hp (g : OG m) (hg : g ∈ sector m 1) : ogSign g = 1 := by simp [ogSign, (mem_filter.mp hg).2]
  have hn (g : OG m) (hg : g ∈ sector m (-1)) : ogSign g = -1 := by
    simp [ogSign, (mem_filter.mp hg).2, show (-1:Eleven) ≠ 1 by decide]
  have hpos : (∑ g ∈ sector m 1, ogSign g * H (1 + score g ^ 2)) =
      ∑ g ∈ sector m 1, H (1 + score g ^ 2) :=
    sum_congr rfl fun g hg => by rw [hp g hg, one_mul]
  have hneg : (∑ g ∈ sector m (-1), ogSign g * H (1 + score g ^ 2)) =
      ∑ g ∈ sector m (-1), -H (1 + score g ^ 2) :=
    sum_congr rfl fun g hg => by rw [hn g hg, neg_one_mul]
  rw [hpos,hneg,sum_neg_distrib,← sub_eq_add_neg,← sector_card hm,Nat.cast_add]
  linarith [sector_gap hm he H hb]

theorem group_thermal (hm : 4 ≤ m) (he : Even m) :
    (Fintype.card (OG m) : ℝ) / 4 ≤ ∑ g : OG m, ogSign g * thermal (1 + score g ^ 2) :=
  group_gap hm he thermal thermal_bounds

theorem group_renyi_two (hm : 4 ≤ m) (he : Even m) :
    (Fintype.card (OG m) : ℝ) / 4 ≤ ∑ g : OG m, ogSign g * (Real.log (1 + score g ^ 2) / 2) :=
  group_gap hm he (fun y => Real.log y / 2) (fun y _ => ⟨le_rfl, by linarith⟩)

end GaussianLoops.Fluctuation
end

#print axioms GaussianLoops.Fluctuation.score_translate
#print axioms GaussianLoops.Fluctuation.small_orthogonality
#print axioms GaussianLoops.Fluctuation.sector_first_moment
#print axioms GaussianLoops.Fluctuation.group_energy
#print axioms GaussianLoops.Fluctuation.group_thermal
#print axioms GaussianLoops.Fluctuation.group_renyi_two
