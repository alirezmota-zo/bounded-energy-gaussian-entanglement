import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace GaussianLoops

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Off-diagonal interaction of a precision matrix and its inverse. -/
def interaction (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then 0 else -K i j * K⁻¹ i j

end GaussianLoops
end
