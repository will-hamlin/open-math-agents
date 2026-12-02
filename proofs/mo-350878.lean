import OMAStatements.S_mo_350878
import Mathlib

-- Problem: mo-350878. Refutes OMA.S_mo_350878.main.

namespace OMA.S_mo_350878
open scoped InnerProductSpace
theorem disproof : ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : H →L[ℂ] H),
    (∀ t : ℝ, 0 < t →
      ‖NormedSpace.exp ((-(t : ℂ)) • G) *
        NormedSpace.exp ((-(t : ℂ)) • G.adjoint)‖ < 1) ↔
    (∀ (z : ℂ) (v : H), v ≠ 0 → (G + G.adjoint) v = z • v → 0 ≤ z.re)) := by
  intro h
  have hr : ∀ (z : ℂ) (v : ℂ), v ≠ 0 →
      ((0 : ℂ →L[ℂ] ℂ) + (0 : ℂ →L[ℂ] ℂ).adjoint) v = z • v → 0 ≤ z.re := by
    intro z v hv hz
    simp only [map_zero, add_zero, ContinuousLinearMap.zero_apply] at hz
    have : z = 0 := by
      rcases smul_eq_zero.mp hz.symm with h1 | h1
      · exact h1
      · exact absurd h1 hv
    simp [this]
  have := (h ℂ 0).mpr hr 1 one_pos
  simp only [smul_zero, map_zero, NormedSpace.exp_zero, mul_one] at this
  rw [norm_one] at this
  exact lt_irrefl _ this

end OMA.S_mo_350878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := OMA.S_mo_350878.disproof
