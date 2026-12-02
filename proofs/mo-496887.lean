import OMAStatements.S_mo_496887
import Mathlib

-- Problem: mo-496887. Refutes OMA.S_mo_496887.main.

namespace OMA.S_mo_496887
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable def dρ : Qubits 1 → ℂ := fun x => if x.1.val = x.2.val then 1/2 else 0

lemma marg_eq : marginal (diagonal dρ) = diagonal (fun _ => (1/2 : ℂ)) := by
  ext a a'
  simp only [marginal, diagonal_apply, Fin.sum_univ_two, Prod.mk.injEq, dρ]
  have ha : a.val < 2 := a.isLt
  have ha' : a'.val < 2 := a'.isLt
  by_cases h : a = a'
  · subst h
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h0 <;> simp [h0]
  · simp [h]

lemma expect_zero (i : Fin 3) : expectation (diagonal dρ) i = 0 := by
  simp only [expectation, trace, diag, diagonal_mul, of_apply, if_true, dρ,
    Fintype.sum_prod_type]
  have : (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} := by decide
  rw [this]
  fin_cases i <;> simp [pauli]

theorem disproof : ¬ (∀ (k : ℕ) (ρ : Matrix (Qubits k) (Qubits k) ℂ),
    ρ.PosSemidef → ρ.trace = 1 → (marginal ρ).PosDef →
    Real.sqrt (∑ i : Fin 3, ‖expectation ρ i‖ ^ 2) < ‖marginal ρ‖ →
    ρ.PosDef) := by
  intro h
  have hpsd : (diagonal dρ).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro x; unfold dρ; split_ifs
    · exact div_nonneg zero_le_one zero_le_two
    · exact le_rfl
  have htr : (diagonal dρ).trace = 1 := by
    rw [trace_diagonal, Fintype.sum_prod_type]
    have : (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} := by decide
    rw [this]
    simp [dρ]; norm_num
  have hpd : (marginal (diagonal dρ)).PosDef := by
    rw [marg_eq, posDef_diagonal_iff]; intro; norm_num
  have hlt : Real.sqrt (∑ i : Fin 3, ‖expectation (diagonal dρ) i‖ ^ 2)
      < ‖marginal (diagonal dρ)‖ := by
    simp only [expect_zero, norm_zero]
    norm_num
    rw [marg_eq]
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp at this
  have hρ := h 1 (diagonal dρ) hpsd htr hpd hlt
  have := hρ.diag_pos (i := ((0 : Fin (2^1)), (1 : Fin 2)))
  simp [dρ] at this

end OMA.S_mo_496887

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := OMA.S_mo_496887.disproof
