import EntropyBound

/-! # A finite-group product lift
Translate orthogonality in one coordinate forces bandedness in every
coordinate, while a single flat factor fixes the diagonal of the square.
-/
noncomputable section
namespace SpectralGap
open Finset
variable {G I J : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

def word (l : List I) (x : I → G) := (l.map x).prod
def wave (v : J → G → ℝ) (u : I → J) (x : I → G) := ∏ i, v (u i) (x i)

theorem slice (l : List I) (hl : l.Nodup) (c : I) (hc : c ∈ l)
    (f : G → ℝ) (w : I → G → ℝ) (a : ℝ)
    (hs : ∀ b d : G, ∑ g, w c g * f (b*g*d) = a * ∑ g, w c g) :
    ∑ x : I → G, (∏ i, w i (x i)) * f (word l x) = a * ∏ i, ∑ g, w i g := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hc
  rw [List.nodup_append] at hl
  let e := Equiv.piSplitAt c (fun _ => G)
  rw [Fintype.prod_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm
    (fun x : I → G => a * ∏ i, w i (x i)), Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_comm, sum_comm (f := fun g z => a * ∏ i, w i (e.symm (g,z) i))]
  apply sum_congr rfl
  intro z _
  let y := e.symm (1,z)
  have he (g : G) (i : I) (hi : i ≠ c) : e.symm (g,z) i = y i := by
    simp [e, y, Equiv.piSplitAt_symm_apply, hi]
  have hw (g : G) : word (p ++ c :: q) (e.symm (g,z)) = word p y * g * word q y := by
    have hp : p.map (e.symm (g,z)) = p.map y :=
      List.map_congr_left fun i hi => he g i (hl.2.2 i hi c (by simp))
    have hq : q.map (e.symm (g,z)) = q.map y := by
      refine List.map_congr_left fun i hi => he g i ?_
      exact fun h => (List.nodup_cons.mp hl.2.1).1 (h ▸ hi)
    simp only [word, List.map_append, List.map_cons, hp, hq, List.prod_append, List.prod_cons]
    simp [e,Equiv.piSplitAt_symm_apply,mul_assoc]
  let B := ∏ i ∈ univ.erase c, w i (y i)
  have hb (g : G) : (∏ i, w i (e.symm (g,z) i)) = B * w c g := by
    rw [← prod_erase_mul _ _ (mem_univ c)]
    apply congrArg₂ (· * ·)
    · exact prod_congr rfl fun i hi => by rw [he g i (mem_erase.mp hi).1]
    · simp [e,Equiv.piSplitAt_symm_apply]
  simp_rw [hw,hb]
  simp_rw [mul_assoc B]
  rw [← mul_sum, hs, ← mul_sum, ← mul_sum]
  ring

theorem lifted_band (l : List I) (hl : l.Nodup) (c : I) (hc : c ∈ l)
    (f : G → ℝ) (v : J → G → ℝ) (u u' : I → J)
    (hs : ∀ b d : G, ∑ g, v (u c) g * v (u' c) g * f (b*g*d) = 0) :
    ∑ x : I → G, wave v u x * wave v u' x * f (word l x) = 0 := by
  simp only [wave, ← prod_mul_distrib]
  exact (slice l hl c hc f (fun i g => v (u i) g * v (u' i) g) 0
    (fun b d => by rw [zero_mul]; exact hs b d)).trans (zero_mul _)

theorem lifted_energy (l : List I) (hl : l.Nodup) (c : I) (hc : c ∈ l)
    (f : G → ℝ) (v : J → G → ℝ) (u : I → J)
    (hv : ∀ i, ∑ g, v (u i) g ^ 2 = 1)
    (hflat : ∀ g, v (u c) g ^ 2 = (Fintype.card G : ℝ)⁻¹) :
    ∑ x : I → G, wave v u x ^ 2 * f (word l x)^2 =
    (Fintype.card G : ℝ)⁻¹ * ∑ g, f g ^ 2 := by
  simp only [wave, ← prod_pow]
  have H := slice l hl c hc (fun g => f g ^ 2) (fun i g => v (u i) g ^ 2)
    ((Fintype.card G : ℝ)⁻¹ * ∑ g, f g ^ 2)
  simp only [hv, prod_const_one, mul_one] at H
  refine H (fun b d => ?_)
  simp only [hflat, ← mul_sum]
  congr 1
  exact Fintype.sum_equiv ((Equiv.mulLeft b).trans (Equiv.mulRight d))
    _ (fun g => f g ^ 2) (fun _ => rfl)
end SpectralGap

#print axioms SpectralGap.lifted_band
#print axioms SpectralGap.lifted_energy
