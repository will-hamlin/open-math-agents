import OMAStatements.S_oeis_a092363
import Mathlib

-- Problem: oeis-a092363. Refutes OMA.S_oeis_a092363.main.

namespace OMA.S_oeis_a092363
lemma rootDistance_nonneg (n k : ℕ) : 0 ≤ rootDistance n k := by
  unfold rootDistance
  simp only
  apply le_min
  · have := Int.floor_le ((n : ℝ) ^ (1 / (k : ℝ))); linarith
  · have := Int.le_ceil ((n : ℝ) ^ (1 / (k : ℝ))); linarith

lemma rootDistance_sq (m : ℕ) : rootDistance (m ^ 2) 2 = 0 := by
  unfold rootDistance
  have h : ((m ^ 2 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = (m : ℝ) := by
    rw [one_div]
    push_cast
    have := Real.pow_rpow_inv_natCast (x := (m : ℝ)) (n := 2) (by positivity) (by norm_num)
    simpa using this
  simp only [h, Int.floor_natCast, Int.ceil_natCast]
  simp

lemma a_sq {a : ℕ → ℕ} (hg : givesSequence a) (m : ℕ) (hm : 2 ≤ m) : a (m ^ 2) = 2 := by
  have hn : 2 ≤ m ^ 2 := by nlinarith
  obtain ⟨h1, _, h3⟩ := hg (m ^ 2) hn
  obtain ⟨hle, himp⟩ := h3 2 le_rfl hn
  have h0 := rootDistance_sq m
  have hnn := rootDistance_nonneg (m ^ 2) (a (m ^ 2))
  have : a (m ^ 2) ≤ 2 := himp (by linarith)
  omega

theorem disproof : ¬ (∃ a : ℕ → ℕ, givesSequence a ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 1)) := by
  rintro ⟨a, hg, ht⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) < (a n : ℝ) / n :=
    ht (Ioi_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  set m := N + 2 with hm
  have hmN : N ≤ m ^ 2 := by nlinarith
  have h := hN (m ^ 2) hmN
  rw [a_sq hg m (by omega)] at h
  have hm2 : (4 : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
    have : 4 ≤ m ^ 2 := by nlinarith
    exact_mod_cast this
  rw [lt_div_iff₀ (by linarith)] at h
  push_cast at h hm2
  linarith

end OMA.S_oeis_a092363

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092363.main) := OMA.S_oeis_a092363.disproof
