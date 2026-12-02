import OMAStatements.S_mo_157673
import Mathlib

-- Problem: mo-157673. Refutes OMA.S_mo_157673.main.

namespace OMA.S_mo_157673
/-- The proposed order of magnitude in X, with B fixed and constants
allowed to depend on the polynomial and on B. -/
lemma count_le (X : ℝ) : count (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) X 1 ≤ 2 := by
  unfold count
  have hsub : { x : Fin 1 → ℤ | -(X) ≤ (MvPolynomial.eval x (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) : ℤ) ∧
      (MvPolynomial.eval x (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) : ℤ) ≤ X ∧
      (∃ i, (1:ℝ) < |(x i : ℝ)|) ∧ (∀ i, |(x i : ℝ)| ≤ 2 * 1) } ⊆
      ({fun _ => 2, fun _ => -2} : Set (Fin 1 → ℤ)) := by
    rintro x ⟨-, -, ⟨i, hi⟩, hb⟩
    have h0 := hb 0
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    have h1 : (1:ℤ) < |x 0| := by exact_mod_cast hi
    have h2 : |x 0| ≤ (2:ℤ) := by
      have : |((x 0 : ℤ) : ℝ)| ≤ ((2:ℤ):ℝ) := by push_cast; linarith
      exact_mod_cast this
    have : x 0 = 2 ∨ x 0 = -2 := by
      rcases abs_cases (x 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases this with h | h
    · left; funext j; rw [Subsingleton.elim j 0, h]
    · right; funext j; rw [Subsingleton.elim j 0, h]
  calc _ ≤ ({fun _ => 2, fun _ => -2} : Set (Fin 1 → ℤ)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 2 := by
        refine (Set.ncard_insert_le _ _).trans ?_
        simp

theorem disproof : ¬ (∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (B : ℝ),
    0 < n → 0 < F.totalDegree → 0 < B →
    ∃ (c C X₀ : ℝ), 0 < c ∧ 0 < C ∧
      ∀ X ≥ X₀, c * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) ≤ count F X B ∧
        (count F X B : ℝ) ≤ C * X ^ ((n : ℝ) / (F.totalDegree : ℝ))) := by
  intro h
  obtain ⟨c, C, X₀, hc, hC, hX⟩ := h 1 (MvPolynomial.X 0) 1 one_pos
    (by rw [MvPolynomial.totalDegree_X]; norm_num) one_pos
  have hdeg : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ).totalDegree = 1 :=
    MvPolynomial.totalDegree_X _
  set Y := max X₀ (3 / c) with hY
  have h1 := (hX Y (le_max_left _ _)).1
  rw [hdeg] at h1
  simp only [Nat.cast_one, div_one, Real.rpow_one] at h1
  have h2 : (count (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) Y 1 : ℝ) ≤ 2 := by
    exact_mod_cast count_le Y
  have h3 : c * Y ≥ 3 := by
    have : 3 / c ≤ Y := le_max_right _ _
    have := mul_le_mul_of_nonneg_left this hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at this
    linarith
  linarith

end OMA.S_mo_157673

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := OMA.S_mo_157673.disproof
