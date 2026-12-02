import OMAStatements.S_arxiv_1906_05614
import Mathlib

-- Problem: arxiv-1906.05614. Refutes OMA.S_arxiv_1906_05614.main.

namespace OMA.S_arxiv_1906_05614
open scoped BigOperators
open Filter

def A0 : Matrix (Fin 0) (Fin 2) ℤ := 0

lemma rank_zero_rows {W : Type} [Fintype W] (M : Matrix (Fin 0) W ℤ) : rationalRank M = 0 := by
  unfold rationalRank
  have := Matrix.rank_le_card_height (M.map fun a => (a : ℚ))
  simpa using this

lemma projDim_A0 (W : Finset (Fin 2)) : projectedDimension A0 W = W.card := by
  unfold projectedDimension
  simp only [rank_zero_rows]
  simp

lemma card_two (W : Finset (Fin 2)) (h : 2 ≤ W.card) : W.card = 2 := by
  have := Finset.card_le_univ W
  simp at this
  omega

lemma density_A0 : density A0 = 1 := by
  unfold density
  have : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = ((W.card : ℝ) - 1) / (projectedDimension A0 W - 1)} = {1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [projDim_A0, card_two W hW]; norm_num
    · rintro rfl
      refine ⟨Finset.univ, by simp, ?_⟩
      rw [projDim_A0]; norm_num
  rw [this, csSup_singleton]

lemma asym_A0 : asymmetricDensity A0 A0 = 1 := by
  unfold asymmetricDensity
  rw [density_A0]
  have : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = (W.card : ℝ) / (projectedDimension A0 W - 1 + (1:ℝ)⁻¹)} = {1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [projDim_A0, card_two W hW]; norm_num
    · rintro rfl
      refine ⟨Finset.univ, by simp, ?_⟩
      rw [projDim_A0]; norm_num
  rw [this, csSup_singleton]

lemma rado_A0 : IsRadoMatrix A0 := by
  refine ⟨le_refl _, rank_zero_rows _, ?_, ?_⟩
  · refine ⟨fun j => ⟨j.val + 1, by omega⟩, ?_, fun i => i.elim0⟩
    intro a b h
    simp only [Subtype.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro q _ color
    exact ⟨color ⟨1, by norm_num⟩, fun _ => ⟨1, by norm_num⟩, fun i => i.elim0, fun _ => rfl⟩

lemma not_prop_empty (n : ℕ) :
    ¬ HasAsymmetricRadoProperty (r := 2) (rows := fun _ => 0) (cols := fun _ => 2)
      (fun _ => A0) (∅ : Finset (Fin n)) := by
  intro h
  obtain ⟨i, x, -⟩ := h (fun v => absurd v.2 (Finset.notMem_empty _))
  exact absurd (x 0).2 (Finset.notMem_empty _)

lemma prob_le (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    radoProbability (r := 2) (rows := fun _ => 0) (cols := fun _ => 2) (fun _ => A0) n p
      ≤ 1 - (1 - p) ^ n := by
  classical
  unfold radoProbability
  have htot : ∑ X : Finset (Fin n), p ^ X.card * (1 - p) ^ (n - X.card) = 1 := by
    have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.univ : Finset (Fin n))
    simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
    rw [this]; simp
  have hnn : ∀ X : Finset (Fin n), 0 ≤ p ^ X.card * (1 - p) ^ (n - X.card) := fun X =>
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at htot ⊢
  rw [if_neg (not_prop_empty n)]
  simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at htot ⊢
  have : ∑ X ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (if HasAsymmetricRadoProperty (r := 2) (rows := fun _ => 0) (cols := fun _ => 2)
        (fun _ => A0) X then p ^ X.card * (1 - p) ^ (n - X.card) else 0)
      ≤ ∑ X ∈ Finset.univ.erase (∅ : Finset (Fin n)), p ^ X.card * (1 - p) ^ (n - X.card) := by
    apply Finset.sum_le_sum
    intro X _
    split_ifs
    · exact le_refl _
    · exact hnn X
  linarith

theorem disproof : ¬ (∀ (r : ℕ) (rows cols : Fin (r + 2) → ℕ)
    (A : ∀ i : Fin (r + 2), Matrix (Fin (rows i)) (Fin (cols i)) ℤ),
    (∀ i, IsRadoMatrix (A i)) →
    (∀ i j, i ≤ j → density (A j) ≤ density (A i)) →
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ p : ℕ → Set.Icc (0 : ℝ) 1,
        let exponent := -(asymmetricDensity (A 0) (A 1))⁻¹
        let prob := fun n : ℕ => radoProbability A n (p n).val
        ((∀ᶠ (n : ℕ) in atTop, C * (n : ℝ) ^ exponent ≤ (p n).val) →
          Tendsto prob atTop (nhds 1)) ∧
        ((∀ᶠ (n : ℕ) in atTop, (p n).val ≤ c * (n : ℝ) ^ exponent) →
          Tendsto prob atTop (nhds 0))) := by
  intro h
  obtain ⟨c, C, hc, hcC, h⟩ := h 0 (fun _ => 0) (fun _ => 2) (fun _ => A0)
    (fun _ => rado_A0) (fun _ _ _ => le_refl _)
  have hC : 0 < C := lt_trans hc hcC
  let pf : ℕ → Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨min 1 (C / n), le_min zero_le_one (div_nonneg hC.le (Nat.cast_nonneg _)), min_le_left _ _⟩
  have h1 := (h pf).1
  simp only [asym_A0, inv_one] at h1
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hev : ∀ n : ℕ, N ≤ n → (pf n).val = C / n := by
    intro n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    show min 1 (C / n) = C / n
    rw [min_eq_right]
    rw [div_le_one hpos]; linarith
  have hT := h1 (by
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    rw [hev n hn, Real.rpow_neg_one, div_eq_mul_inv])
  have hlim : Tendsto (fun n : ℕ => 1 - (1 + (-C) / n) ^ n) atTop (nhds (1 - Real.exp (-C))) :=
    tendsto_const_nhds.sub (Real.tendsto_one_add_div_pow_exp (-C))
  have hle : 1 ≤ 1 - Real.exp (-C) := by
    refine le_of_tendsto_of_tendsto hT hlim ?_
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have := prob_le n (pf n).val (pf n).2.1 (pf n).2.2
    rw [hev n hn] at this ⊢
    have e : (1 : ℝ) + -C / n = 1 - C / n := by ring
    rw [e]
    exact this
  have := Real.exp_pos (-C)
  linarith

end OMA.S_arxiv_1906_05614

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_05614.main) := OMA.S_arxiv_1906_05614.disproof
