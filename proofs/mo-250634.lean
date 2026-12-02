import OMAStatements.S_mo_250634
import Mathlib

-- Problem: mo-250634. Refutes OMA.S_mo_250634.main.

namespace OMA.S_mo_250634
open Filter MeasureTheory Set
lemma integral_cos_two_pi :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t)
    (by positivity : (2 * Real.pi) ≠ 0)]
  simp [integral_cos]

lemma avg_ge (N : ℕ) (hN : 0 < N) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1 / (6 * N)) :
    1 / 2 ≤ rotationAverage (fun t => Real.cos (2 * Real.pi * t)) N θ 0 := by
  unfold rotationAverage
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ j ∈ Finset.range N, (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (0 + j * θ)) := by
    intro j hj
    have hj' : (j : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hj
    have hjnn : (0 : ℝ) ≤ j := by positivity
    have hjθ : (j : ℝ) * θ ≤ 1 / 6 := by
      have : (j : ℝ) * θ ≤ N * θ := by nlinarith
      have h2 : (N : ℝ) * θ < 1 / 6 := by
        rw [lt_div_iff₀ (by positivity)] at h1; nlinarith
      linarith
    rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · have := Real.pi_pos; simp; positivity
    · linarith [Real.pi_pos]
    · have := Real.pi_pos; simp; nlinarith
  have hsum := Finset.card_nsmul_le_sum (Finset.range N) _ (1 / 2 : ℝ) hterm
  simp only [Finset.card_range, nsmul_eq_mul] at hsum
  rw [le_div_iff₀ hNr]
  linarith

theorem disproof : ¬ (∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
    ∀ x : ℝ, ∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧
      ∀ N : ℕ, 0 < N →
        ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) 1)),
          |rotationAverage f N θ x - ∫ t in (0 : ℝ)..1, f t| ≤ b N) := by
  intro H
  have hc : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * t)) := by fun_prop
  have hp : Function.Periodic (fun t : ℝ => Real.cos (2 * Real.pi * t)) 1 := by
    intro t
    simp only
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  obtain ⟨b, hb, hbound⟩ := H _ hc hp 0
  obtain ⟨N, hN⟩ := (hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  have hN1 := hN (N + 1) (by omega)
  have hae := hbound (N + 1) (by omega)
  set M : ℕ := N + 1 with hM
  have hMpos : (0 : ℝ) < M := by positivity
  have hsub : Ioo (0 : ℝ) (1 / (6 * M)) ⊆ Icc 0 1 := by
    intro y hy
    refine ⟨hy.1.le, ?_⟩
    have : 1 / (6 * (M : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ M := by simp [hM]
      linarith
    linarith [hy.2]
  have hae2 := ae_restrict_of_ae_restrict_of_subset hsub hae
  have hne : (volume.restrict (Ioo (0 : ℝ) (1 / (6 * M)))) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simp
  have : (ae (volume.restrict (Ioo (0 : ℝ) (1 / (6 * M))))).NeBot := ae_neBot.mpr hne
  obtain ⟨θ, hθ, hθmem⟩ := (hae2.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hav := avg_ge M (by omega) θ hθmem.1 hθmem.2
  rw [integral_cos_two_pi, sub_zero] at hθ
  have := le_abs_self (rotationAverage (fun t => Real.cos (2 * Real.pi * t)) M θ 0)
  linarith

end OMA.S_mo_250634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) := OMA.S_mo_250634.disproof
