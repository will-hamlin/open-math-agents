import OMAStatements.S_arxiv_2405_13756
import Mathlib

-- Problem: arxiv-2405.13756. Refutes OMA.S_arxiv_2405_13756.main.

namespace OMA.S_arxiv_2405_13756
open Polynomial Filter
open scoped BigOperators Topology

noncomputable def A0 : Polynomial ℝ := C (1/4) + C (1/4) * X

noncomputable def G0 : Numerator := [(1, 0, 1), (0, 0, -1)]

lemma A0_eq : A0 = C (1/4) * (X + C 1) := by
  unfold A0; simp only [mul_add, mul_one, ← C_mul]; ring_nf

lemma A0_pow_coeff (m a : ℕ) : (A0 ^ m).coeff a = (1/4 : ℝ) ^ m * (Nat.choose m a : ℝ) := by
  rw [A0_eq, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
  simp

lemma sc_formula (i k : ℕ) : seriesCoeff A0 A0 G0 i (k+1) (k+1) =
    (Nat.choose (2*k+1) k : ℝ) * ((1/4 : ℝ)^(2*k+1) *
      ((∑ a ∈ Finset.range (i+1), Nat.choose (2*k+1) a : ℕ) : ℝ)) -
    (Nat.choose (2*k+2) (k+1) : ℝ) * ((1/4 : ℝ)^(2*k+2) *
      ((∑ a ∈ Finset.range (i+1), Nat.choose (2*k+2) a : ℕ) : ℝ)) := by
  simp only [seriesCoeff, G0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_pos (by omega), if_pos (by omega)]
  have e1 : k + 1 - 1 + (k + 1 - 0) = 2*k+1 := by omega
  have e2 : k + 1 - 0 + (k + 1 - 0) = 2*k+2 := by omega
  have e3 : k + 1 - 1 = k := by omega
  rw [e1, e2, e3, Nat.sub_zero, one_mul, ← pow_add, neg_one_mul, ← pow_add,
    show k + (k+1) = 2*k+1 by ring, show k + 1 + (k+1) = 2*k+2 by ring]
  simp only [coeff_neg, A0_pow_coeff, Finset.sum_neg_distrib, ← Finset.mul_sum, Nat.cast_sum]
  ring

lemma choose_partial (m a : ℕ) :
    (∑ b ∈ Finset.range (a+2), Nat.choose (m+1) b) + Nat.choose m (a+1) =
      2 * ∑ b ∈ Finset.range (a+2), Nat.choose m b := by
  rw [Finset.sum_range_succ' (fun b => Nat.choose (m+1) b),
      Finset.sum_range_succ' (fun b => Nat.choose m b)]
  simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right]
  rw [Finset.sum_range_succ (fun b => Nat.choose m (b+1))]
  rw [Finset.sum_range_succ' (fun b => Nat.choose m b)]
  simp only [Nat.choose_zero_right]
  ring

lemma choose_mid (k : ℕ) : Nat.choose (2*k+2) (k+1) = 2 * Nat.choose (2*k+1) k := by
  rw [show 2*k+2 = (2*k+1)+1 by ring, Nat.choose_succ_succ', Nat.choose_symm_half]; ring

lemma rhs_zero (k : ℕ) : seriesCoeff A0 A0 G0 (2*k+2) (k+1) (k+1) = 0 := by
  rw [sc_formula]
  have h1 : (∑ a ∈ Finset.range (2*k+2+1), Nat.choose (2*k+1) a) = 2^(2*k+1) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), add_zero,
      Nat.sum_range_choose]
  have h2 : (∑ a ∈ Finset.range (2*k+2+1), Nat.choose (2*k+2) a) = 2^(2*k+2) :=
    Nat.sum_range_choose _
  rw [h1, h2, choose_mid]
  push_cast
  have q1 : (1/4 : ℝ)^(2*k+1) * 2^(2*k+1) = (1/2)^(2*k+1) := by rw [← mul_pow]; norm_num
  have q2 : (1/4 : ℝ)^(2*k+2) * 2^(2*k+2) = (1/2)^(2*k+1) * (1/2) := by
    rw [← mul_pow, ← pow_succ]; norm_num
  linear_combination (Nat.choose (2*k+1) k : ℝ) * q1 - 2 * (Nat.choose (2*k+1) k : ℝ) * q2

lemma lhs_pos (k : ℕ) : 0 < seriesCoeff A0 A0 G0 (k+1) (k+1) (k+1) := by
  rw [sc_formula]
  have h := choose_partial (2*k+1) k
  rw [show 2*k+1+1 = 2*k+2 by ring] at h
  have hD : 0 < Nat.choose (2*k+1) (k+1) := Nat.choose_pos (by omega)
  have hC : 0 < Nat.choose (2*k+1) k := Nat.choose_pos (by omega)
  rw [choose_mid]
  set S1 := ∑ b ∈ Finset.range (k+2), Nat.choose (2*k+1) b
  set S2 := ∑ b ∈ Finset.range (k+2), Nat.choose (2*k+2) b
  have hR : (S2 : ℝ) + (Nat.choose (2*k+1) (k+1) : ℝ) = 2 * (S1 : ℝ) := by exact_mod_cast h
  have key : (Nat.choose (2*k+1) k : ℝ) * ((1/4 : ℝ)^(2*k+1) * (S1 : ℝ)) -
      ((2 * Nat.choose (2*k+1) k : ℕ) : ℝ) * ((1/4 : ℝ)^(2*k+2) * (S2 : ℝ)) =
      (Nat.choose (2*k+1) k : ℝ) * (1/4 : ℝ)^(2*k+2) * 2 * (Nat.choose (2*k+1) (k+1) : ℝ) := by
    push_cast
    linear_combination (-(Nat.choose (2*k+1) k : ℝ) * (1/4 : ℝ)^(2*k+1) / 2) * hR
  rw [key]
  have : (0:ℝ) < Nat.choose (2*k+1) (k+1) := by exact_mod_cast hD
  have : (0:ℝ) < Nat.choose (2*k+1) k := by exact_mod_cast hC
  positivity

lemma unique_A0 : uniquePolydiscZero A0 A0 := by
  intro x y z hx hy hz h
  have hev : ∀ w : ℂ, (A0.map Complex.ofRealHom).eval w = 1/4 + 1/4 * w := by
    intro w; simp [A0]
  rw [hev] at h
  have hx2 : x.re^2 + x.im^2 ≤ 1 := by
    have := Complex.sq_norm x; rw [Complex.normSq_apply] at this; nlinarith [norm_nonneg x]
  have hy2 : y.re^2 + y.im^2 ≤ 1 := by
    have := Complex.sq_norm y; rw [Complex.normSq_apply] at this; nlinarith [norm_nonneg y]
  have hz2 : z.re^2 + z.im^2 ≤ 1 := by
    have := Complex.sq_norm z; rw [Complex.normSq_apply] at this; nlinarith [norm_nonneg z]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  set a := x.re; set b := x.im; set c := y.re; set d := y.im; set e := z.re; set f := z.im
  have E1 : (1+a)*(c+e) - b*(d+f) = 4 := by linarith
  have E2 : (1+a)*(d+f) + b*(c+e) = 0 := by linarith
  have P : ((1+a)^2+b^2)*((c+e)^2+(d+f)^2) = 16 := by
    have : ((1+a)*(c+e) - b*(d+f))^2 + ((1+a)*(d+f) + b*(c+e))^2 = 16 := by rw [E1, E2]; norm_num
    nlinarith
  have U4 : (1+a)^2+b^2 ≤ 4 := by nlinarith
  have V4 : (c+e)^2+(d+f)^2 ≤ 4 := by nlinarith [sq_nonneg (c-e), sq_nonneg (d-f)]
  have U0 : 0 ≤ (1+a)^2+b^2 := by positivity
  have V0 : 0 ≤ (c+e)^2+(d+f)^2 := by positivity
  have Ueq : (1+a)^2+b^2 = 4 := by
    generalize (1+a)^2+b^2 = U at *
    generalize (c+e)^2+(d+f)^2 = V at *
    nlinarith [mul_nonneg (sub_nonneg.2 U4) V0, mul_nonneg (sub_nonneg.2 V4) U0]
  have Veq : (c+e)^2+(d+f)^2 = 4 := by
    rw [Ueq] at P; linarith
  have ha1 : 1 ≤ a := by
    linarith [Ueq, hx2, show (1+a)^2+b^2 = 1 + 2*a + (a^2+b^2) by ring]
  have ha : a = 1 := by
    by_contra hne
    have hlt : 1 < a := lt_of_le_of_ne ha1 (Ne.symm hne)
    nlinarith only [hlt, hx2, sq_nonneg b]
  have hb2 : b^2 = 0 := by
    rw [ha] at hx2; exact le_antisymm (by nlinarith only [hx2]) (sq_nonneg _)
  have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.mp hb2
  have hsq : (c-e)^2 + (d-f)^2 ≤ 0 := by nlinarith only [Veq, hy2, hz2]
  have hce2 : (c-e)^2 = 0 := le_antisymm (by nlinarith only [hsq, sq_nonneg (d-f)]) (sq_nonneg _)
  have hdf2 : (d-f)^2 = 0 := le_antisymm (by nlinarith only [hsq, sq_nonneg (c-e)]) (sq_nonneg _)
  have hce : c = e := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hce2)
  have hdf : d = f := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hdf2)
  rw [ha, hb] at E1
  have hc : c = 1 := by linarith [hce]
  have hd2 : d^2 = 0 := by
    rw [hc] at hy2; exact le_antisymm (by nlinarith only [hy2]) (sq_nonneg _)
  have hd : d = 0 := pow_eq_zero_iff two_ne_zero |>.mp hd2
  have he : e = 1 := by linarith [hce]
  have hf : f = 0 := by linarith [hdf]
  refine ⟨Complex.ext (by simp; exact ha) (by simp; exact hb),
    Complex.ext (by simp; exact hc) (by simp; exact hd),
    Complex.ext (by simp; exact he) (by simp; exact hf)⟩

theorem disproof : ¬ (∀ (A B : Polynomial ℝ) (G : Numerator) (i j k s : ℕ),
      0 < i → 0 < j → 0 < k → 0 < s →
      A.eval 1 + B.eval 1 = 1 → uniquePolydiscZero A B →
      (∃ y z : ℝ, A.eval 1 * y + B.eval 1 * z = 1 ∧ evalNumerator G 1 y z ≠ 0) →
      facetDirection A B i j k →
      Asymptotics.IsEquivalent atTop
        (fun n => seriesCoeff A B G (i * n) (j * n) (k * n))
        (fun n => (1 / 2 : ℝ) * seriesCoeff A B G ((i + s) * n) (j * n) (k * n))) := by
  intro H
  have hev1 : A0.eval 1 = 1/2 := by simp [A0]; norm_num
  have hder : A0.derivative.eval 1 = 1/4 := by simp [A0]
  have h := H A0 A0 G0 1 1 1 1 one_pos one_pos one_pos one_pos
    (by rw [hev1]; norm_num) unique_A0
    ⟨0, 2, by rw [hev1]; norm_num, by simp [evalNumerator, G0]⟩
    ⟨2, by norm_num, by rw [hder]; norm_num, by rw [hev1]; norm_num, by rw [hev1]; norm_num⟩
  have hR : (fun n : ℕ => (1 / 2 : ℝ) * seriesCoeff A0 A0 G0 ((1 + 1) * n) (1 * n) (1 * n))
      =ᶠ[atTop] (0 : ℕ → ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show (1+1)*(k+1) = 2*k+2 by ring, one_mul, rhs_zero]; simp
  have h0 := (h.congr_right hR)
  replace h0 := Asymptotics.isEquivalent_zero_iff_eventually_zero.mp h0
  obtain ⟨n, hz, hn⟩ := (h0.and (eventually_ge_atTop 1)).exists
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := lhs_pos k
  simp only [one_mul, Pi.zero_apply] at hz
  rw [hz] at this
  exact lt_irrefl _ this

end OMA.S_arxiv_2405_13756

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_13756.main) := OMA.S_arxiv_2405_13756.disproof
