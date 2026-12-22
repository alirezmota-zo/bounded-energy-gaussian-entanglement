import RingEntropy

noncomputable section
open Matrix Finset
namespace GaussianLoops.Tilt

abbrev V (m : ℕ) := Fin m ⊕ Fin m
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev Full (m : ℕ) := Matrix (V m) (V m) ℝ
variable {m : ℕ}

def tilt (S : Mat m) : Full m :=
  fromBlocks ((12/25 : ℝ) • (S + Sᵀ)) ((16/25 : ℝ) • S - (9/25 : ℝ) • Sᵀ)
    ((16/25 : ℝ) • Sᵀ - (9/25 : ℝ) • S) (-((12/25 : ℝ) • (S + Sᵀ)))

def P (m : ℕ) (s : ℝ) := tilt (shiftCycle m s)
def K (m : ℕ) (s : ℝ) : Full m := 1 - (5/6 : ℝ) • P m s
abbrev first (m : ℕ) := RingExample.first m

end GaussianLoops.Tilt
end
