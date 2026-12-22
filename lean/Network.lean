import TiltGap
import Repeat
import Blind

/-! # Mixing the unobserved half of the cut across copies -/
noncomputable section
open Matrix Finset
namespace GaussianLoops.Tilt

abbrev Site (m n : ℕ) := V m × Fin n
abbrev FM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {m n : ℕ}

/-- One orthogonal mixing matrix for each type and layer. -/
def mix (U : V m → FM n) (M : Full m) : Matrix (Site m n) (Site m n) ℝ :=
  fun i j => M i.1 j.1 * (U i.1 * (U j.1)ᵀ) i.2 j.2

def state (U : V m → FM n) (s : ℝ) := mix U (K m s)
def half (m n : ℕ) := repeatedCut n (first m)
def ortho (U : V m → FM n) := ∀ i, U i * (U i)ᵀ = 1

def house (n : ℕ) : FM n :=
  fun i j => (if i = j then 1 else 0) - 2 / (n : ℝ)

def weave (m n : ℕ) : V m → FM n :=
  Sum.elim (fun _ => 1) (fun j => if Even j.val then house n else 1)

end GaussianLoops.Tilt
end
