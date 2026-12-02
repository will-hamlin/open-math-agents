import OMAStatements.S_oeis_a340063
import Mathlib

-- Problem: oeis-a340063. Refutes OMA.S_oeis_a340063.main.

namespace OMA.S_oeis_a340063

theorem disproof :
    ¬ (∃ a : ℕ → ℕ, IsA340063 a ∧ Function.Injective a ∧ Set.range a = Set.Ioi 1) := by
  rintro ⟨a, ⟨_, _, h1, _⟩, _, hr⟩
  have h : (1:ℕ) ∈ Set.range a := ⟨1, h1⟩
  rw [hr] at h
  simp at h

end OMA.S_oeis_a340063

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340063.main) := OMA.S_oeis_a340063.disproof
