import OMAStatements.S_oeis_a102379
import Mathlib

-- Problem: oeis-a102379. Refutes OMA.S_oeis_a102379.main.

open Finset
namespace OMA.S_oeis_a102379

lemma treeCount_one : treeCount 1 = 0 := by
  rw [treeCount]; simp

lemma treeCount_two : treeCount 2 = 1 := by
  rw [treeCount]; simp [treeCount_one]

lemma treeCount_three : treeCount 3 = 2 := by
  rw [treeCount]; simp [treeCount_one, treeCount_two]

lemma log2_six : Nat.log2 6 = 2 := by
  rw [Nat.log2_eq_log_two]; decide

lemma fixedCount_six : fixedCount 6 = 0 := by
  unfold fixedCount
  rw [log2_six]
  decide +kernel

theorem disproof : ¬ (fixedCount 1 = 1 ∧
    ∀ n, 1 < n →
      fixedCount (2*n) = 2 * treeCount n ∧ fixedCount (2*n+1) = 2 * treeCount n) := by
  intro h
  have := (h.2 3 (by norm_num)).1
  rw [show 2 * 3 = 6 by rfl, fixedCount_six, treeCount_three] at this
  omega

end OMA.S_oeis_a102379

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a102379.main) := OMA.S_oeis_a102379.disproof
