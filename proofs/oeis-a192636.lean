import OMAStatements.S_oeis_a192636
import Mathlib

-- Problem: oeis-a192636. Refutes OMA.S_oeis_a192636.main.

namespace OMA.S_oeis_a192636
open Filter Topology Asymptotics

lemma powerful_rep (m : ℕ) (hm : Powerful m) : ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ^ 2 * y ^ 3 = m := by
  obtain ⟨h1, h2⟩ := hm
  rcases h2 with h2 | h2
  · exact ⟨1, 1, le_rfl, le_rfl, by simp [h2]⟩
  set x := ∏ p ∈ m.primeFactors, p ^ ((m.factorization p - 3 * (m.factorization p % 2)) / 2)
  set y := ∏ p ∈ m.primeFactors, p ^ (m.factorization p % 2)
  have key : x ^ 2 * y ^ 3 = m := by
    simp only [x, y, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)]
    rw [Finsupp.prod, Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_add]
    congr 1
    have := h2 p hp
    omega
  refine ⟨x, y, ?_, ?_, key⟩
  · rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at key; simp at key; omega
    · exact h
  · rcases Nat.eq_zero_or_pos y with h | h
    · rw [h] at key; simp at key; omega
    · exact h

lemma inv_bound (y r : ℝ) (hy : 0 < y) (hr : 0 ≤ r) (h : 1 ≤ r ^ 2 * y ^ 3) :
    1 / (y * Real.sqrt y) ≤ r := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hss : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  rw [div_le_iff₀ (by positivity)]
  have h2 : (r * (y * Real.sqrt y)) ^ 2 = r ^ 2 * y ^ 3 := by
    rw [mul_pow, mul_pow, hss]; ring
  nlinarith [mul_nonneg hr (mul_nonneg hy.le hs.le)]

noncomputable def S (M : ℕ) : ℝ := ∑ i ∈ Finset.range M, 1 / (((i:ℝ) + 1) * Real.sqrt ((i:ℝ) + 1))

lemma S_nonneg_terms (i : ℕ) : 0 ≤ 1 / (((i:ℝ) + 1) * Real.sqrt ((i:ℝ) + 1)) := by positivity

lemma step (M : ℕ) (hM : 1 ≤ M) :
    1 / (((M:ℝ) + 1) * Real.sqrt ((M:ℝ) + 1)) + 2 / Real.sqrt ((M:ℝ) + 1) ≤ 2 / Real.sqrt M := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hs : 0 < Real.sqrt (M:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have ht : 0 < Real.sqrt ((M:ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : Real.sqrt (M:ℝ) ^ 2 = M := Real.sq_sqrt (by linarith)
  have ht2 : Real.sqrt ((M:ℝ) + 1) ^ 2 = M + 1 := Real.sq_sqrt (by linarith)
  set s := Real.sqrt (M:ℝ) with hs_def
  set t := Real.sqrt ((M:ℝ) + 1) with ht_def
  have e2 : t ^ 2 = s ^ 2 + 1 := by rw [ht2, hs2]
  have key : s * (3 + 2 * s ^ 2) ≤ 2 * t * (s ^ 2 + 1) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 2 * t * (s ^ 2 + 1) := by positivity
    have : (2 * t * (s ^ 2 + 1)) ^ 2 < (s * (3 + 2 * s ^ 2)) ^ 2 :=
      pow_lt_pow_left₀ hc h1 (by norm_num)
    have e : (2 * t * (s ^ 2 + 1)) ^ 2 = 4 * t ^ 2 * (s ^ 2 + 1) ^ 2 := by ring
    rw [e, e2] at this
    nlinarith [sq_nonneg s]
  have hM1 : (M:ℝ) + 1 = t ^ 2 := ht2.symm
  rw [hM1]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hs ht, mul_pos (mul_pos hs ht) ht]

lemma S_tail (M : ℕ) (hM : 9 ≤ M) : S M + 2 / Real.sqrt M ≤ S 9 + 2 / 3 := by
  induction M, hM using Nat.le_induction with
  | base =>
    have : Real.sqrt ((9:ℕ):ℝ) = 3 := by
      rw [show ((9:ℕ):ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [this]
  | succ M hM ih =>
    have := step M (by omega)
    unfold S at *
    rw [Finset.sum_range_succ]
    push_cast
    linarith

lemma S9 : S 9 ≤ 1.9640 := by
  unfold S
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have b : ∀ (i : ℕ) (r : ℝ), 0 ≤ r → 1 ≤ r ^ 2 * ((i:ℝ) + 1) ^ 3 →
      1 / (((i:ℝ) + 1) * Real.sqrt ((i:ℝ) + 1)) ≤ r :=
    fun i r hr h => inv_bound _ r (by positivity) hr h
  have b0 := b 0 1 (by norm_num) (by norm_num)
  have b1 := b 1 0.35356 (by norm_num) (by norm_num)
  have b2 := b 2 0.19246 (by norm_num) (by norm_num)
  have b3 := b 3 0.125 (by norm_num) (by norm_num)
  have b4 := b 4 0.08945 (by norm_num) (by norm_num)
  have b5 := b 5 0.06805 (by norm_num) (by norm_num)
  have b6 := b 6 0.054 (by norm_num) (by norm_num)
  have b7 := b 7 0.0442 (by norm_num) (by norm_num)
  have b8 := b 8 (1/27) (by norm_num) (by norm_num)
  push_cast at b0 b1 b2 b3 b4 b5 b6 b7 b8 ⊢
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 ⊢
  linarith

lemma S_le (M : ℕ) : S M ≤ 2.64 := by
  rcases le_total M 9 with h | h
  · have : S M ≤ S 9 := by
      unfold S
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
        (fun i _ _ => S_nonneg_terms i)
    linarith [S9]
  · have := S_tail M h
    have : 0 ≤ 2 / Real.sqrt M := by positivity
    linarith [S9]

lemma fiber_card (A i : ℕ) :
    (((Finset.range A).filter (fun j => (j + 1) ^ 2 * (i + 1) ^ 3 < A)).card : ℝ) ≤
      Real.sqrt A * (1 / (((i:ℝ) + 1) * Real.sqrt ((i:ℝ) + 1))) := by
  set t := Real.sqrt A * (1 / (((i:ℝ) + 1) * Real.sqrt ((i:ℝ) + 1))) with ht_def
  have ht : 0 ≤ t := by positivity
  have hsub : (Finset.range A).filter (fun j => (j + 1) ^ 2 * (i + 1) ^ 3 < A) ⊆
      Finset.range ⌊t⌋₊ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hlt : ((j:ℝ) + 1) ^ 2 * ((i:ℝ) + 1) ^ 3 < A := by exact_mod_cast hj.2
    have hy : (0:ℝ) < (i:ℝ) + 1 := by positivity
    have hsy : 0 < Real.sqrt ((i:ℝ) + 1) := Real.sqrt_pos.mpr hy
    have hle : ((j:ℝ) + 1) * (((i:ℝ) + 1) * Real.sqrt ((i:ℝ) + 1)) ≤ Real.sqrt A := by
      apply Real.le_sqrt_of_sq_le
      have : (((j:ℝ) + 1) * (((i:ℝ) + 1) * Real.sqrt ((i:ℝ) + 1))) ^ 2 =
          ((j:ℝ) + 1) ^ 2 * ((i:ℝ) + 1) ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hy.le]; ring
      rw [this]; exact hlt.le
    have hjt : (j:ℝ) + 1 ≤ t := by
      rw [ht_def, mul_one_div, le_div_iff₀ (by positivity)]
      exact hle
    have : j + 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast hjt)
    omega
  calc (((Finset.range A).filter (fun j => (j + 1) ^ 2 * (i + 1) ^ 3 < A)).card : ℝ)
      ≤ ((Finset.range ⌊t⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (⌊t⌋₊ : ℝ) := by simp
    _ ≤ t := Nat.floor_le ht

lemma count_bound (A : ℕ) : (Nat.count mem A : ℝ) ≤ 2.64 * Real.sqrt A := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range A).filter mem ⊆ (Finset.range A).biUnion (fun i =>
      ((Finset.range A).filter (fun j => (j + 1) ^ 2 * (i + 1) ^ 3 < A)).image
        (fun j => (j + 1) ^ 2 * (i + 1) ^ 3)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨x, y, hx, hy, hxy⟩ := powerful_rep m hm.2.1
    have hxm : x ≤ m := by
      calc x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
        _ ≤ x ^ 2 * y ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        _ = m := hxy
    have hym : y ≤ m := by
      calc y ≤ y ^ 3 := Nat.le_self_pow (by norm_num) y
        _ ≤ x ^ 2 * y ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
        _ = m := hxy
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    refine ⟨y - 1, by omega, x - 1, ⟨by omega, ?_⟩, ?_⟩
    · rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, hxy]; exact hm.1
    · rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, hxy]
  have h1 : (((Finset.range A).filter mem).card : ℝ) ≤
      ∑ i ∈ Finset.range A, (((Finset.range A).filter
        (fun j => (j + 1) ^ 2 * (i + 1) ^ 3 < A)).card : ℝ) := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ i ∈ Finset.range A, (((Finset.range A).filter (fun j => (j + 1) ^ 2 * (i + 1) ^ 3 < A)).image
        (fun j => (j + 1) ^ 2 * (i + 1) ^ 3)).card ≤
        ∑ i ∈ Finset.range A, ((Finset.range A).filter (fun j => (j + 1) ^ 2 * (i + 1) ^ 3 < A)).card :=
      Finset.sum_le_sum (fun i _ => Finset.card_image_le)
    exact_mod_cast this.trans h2
  have h3 : ∑ i ∈ Finset.range A, (((Finset.range A).filter
        (fun j => (j + 1) ^ 2 * (i + 1) ^ 3 < A)).card : ℝ) ≤ Real.sqrt A * S A := by
    unfold S
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => fiber_card A i)
  have h4 := S_le A
  have h5 : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  nlinarith

theorem disproof : ¬ (∃ k : ℝ, 0.139485 ≤ k ∧ k < 0.139486 ∧
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => k * n ^ 2)) := by
  rintro ⟨k, hk1, hk2, hequiv⟩
  have hb := hequiv.isLittleO.bound (show (0:ℝ) < 0.01 by norm_num)
  rw [eventually_atTop] at hb
  obtain ⟨N, hN⟩ := hb
  set n := max N 1000 with hn_def
  have hnN : N ≤ n + 1 := by omega
  have hn1000 : 1000 ≤ n := le_max_right _ _
  have h := hN (n + 1) hnN
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h
  have hv : 0 ≤ k * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [abs_of_nonneg hv] at h
  have hA : a (n + 1) = Nat.nth mem n := by simp [a]
  rw [hA] at h
  set A := Nat.nth mem n with hA_def
  have hu := abs_le.mp h
  have hn1 : (1000:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1000
  push_cast at hu
  have hApos : (0:ℝ) < A := by
    nlinarith [hu.1]
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0] at hApos; simp at hApos
  have hcount : Nat.count mem A = n := by
    apply Nat.count_nth
    intro hf
    by_contra hc
    push_neg at hc
    exact hA0 ((Nat.nth_eq_zero).mpr (Or.inr ⟨hf, hc⟩))
  have hcb := count_bound A
  rw [hcount] at hcb
  have hsq : (n:ℝ) ^ 2 ≤ 2.64 ^ 2 * A := by
    have h0 : (0:ℝ) ≤ n := by positivity
    have := pow_le_pow_left₀ h0 hcb 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at this
    exact this
  have hup : (A:ℝ) ≤ 1.01 * k * ((n:ℝ) + 1) ^ 2 := by
    nlinarith [hu.2]
  have hk3 : 1.01 * k * ((n:ℝ) + 1) ^ 2 ≤ 1.01 * 0.139486 * ((n:ℝ) + 1) ^ 2 := by
    have : (0:ℝ) ≤ ((n:ℝ) + 1) ^ 2 := by positivity
    nlinarith
  nlinarith

end OMA.S_oeis_a192636

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192636.main) := OMA.S_oeis_a192636.disproof
