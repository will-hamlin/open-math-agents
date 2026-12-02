import OMAStatements.S_arxiv_2303_04446
import Mathlib

-- Problem: arxiv-2303.04446. Refutes OMA.S_arxiv_2303_04446.main.

namespace OMA.S_arxiv_2303_04446
open Polynomial

lemma exists_base (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    ∃ B : LinearMap.BilinForm ℝ V, (∀ u v, B u v = B v u) ∧ (∀ v ≠ 0, 0 < B v v) ∧
      ∀ v, 0 ≤ B v v := by
  let e := (Module.finBasis ℝ V).equivFun
  let B : LinearMap.BilinForm ℝ V := ∑ i, (LinearMap.mul ℝ ℝ).compl₁₂
    ((LinearMap.proj i).comp e.toLinearMap) ((LinearMap.proj i).comp e.toLinearMap)
  have hB : ∀ u v, B u v = ∑ i, e u i * e v i := by
    intro u v; simp [B, LinearMap.sum_apply]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro u v; rw [hB, hB]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  · intro v hv
    rw [hB]
    have : e v ≠ 0 := by
      intro h; apply hv; exact e.injective (by rw [h, map_zero])
    obtain ⟨i, hi⟩ := Function.ne_iff.1 this
    apply Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
    exact mul_self_pos.2 hi
  · intro v; rw [hB]; exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)

lemma lyap {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (N : V →ₗ[ℝ] V) (K : ℕ) (hK0 : 0 < K) (hK : N ^ K = 0) :
    ∃ Q : LinearMap.BilinForm ℝ V, (∀ u v, Q u v = Q v u) ∧ (∀ v ≠ 0, 0 < Q v v) ∧
      ∀ v ≠ 0, Q (N v - v) v < 0 := by
  obtain ⟨B, hsym, hpos, hnn⟩ := exists_base V
  let Q : LinearMap.BilinForm ℝ V :=
    ∑ j ∈ Finset.range K, (4:ℝ) ^ j • B.compl₁₂ (N ^ j) (N ^ j)
  have hQ : ∀ u v, Q u v = ∑ j ∈ Finset.range K, (4:ℝ) ^ j * B ((N ^ j) u) ((N ^ j) v) := by
    intro u v; simp [Q, LinearMap.sum_apply]
  have hcs : ∀ a b : V, 2 * B a b ≤ B a a + B b b := by
    intro a b
    have := hnn (a - b)
    simp only [map_sub, LinearMap.sub_apply] at this
    rw [hsym b a] at this
    linarith
  have hQpos : ∀ v ≠ 0, 0 < Q v v := by
    intro v hv
    rw [hQ]
    apply Finset.sum_pos' (fun j _ => mul_nonneg (by positivity) (hnn _))
    refine ⟨0, Finset.mem_range.2 hK0, ?_⟩
    simpa using hpos v hv
  refine ⟨Q, ?_, hQpos, ?_⟩
  · intro u v; rw [hQ, hQ]
    exact Finset.sum_congr rfl (fun j _ => by rw [hsym])
  · intro v hv
    set b : ℕ → ℝ := fun j => B ((N ^ j) v) ((N ^ j) v) with hbdef
    have hbK : b K = 0 := by simp [hbdef, hK]
    have hQv : Q v v = ∑ j ∈ Finset.range K, (4:ℝ) ^ j * b j := hQ v v
    have hNv : Q (N v) v ≤ ∑ j ∈ Finset.range K, (4:ℝ) ^ j * ((b j + b (j+1)) / 2) := by
      rw [hQ]
      apply Finset.sum_le_sum
      intro j _
      have e1 : (N ^ j) (N v) = (N ^ (j+1)) v := by
        rw [pow_succ, Module.End.mul_apply]
      rw [e1]
      have := hcs ((N ^ (j+1)) v) ((N ^ j) v)
      have h4 : (0:ℝ) ≤ 4 ^ j := by positivity
      simp only [hbdef]
      nlinarith
    have hsplit : ∑ j ∈ Finset.range K, (4:ℝ) ^ j * ((b j + b (j+1)) / 2)
        = (1/2) * ∑ j ∈ Finset.range K, (4:ℝ) ^ j * b j
          + (1/8) * ∑ j ∈ Finset.range K, (4:ℝ) ^ (j+1) * b (j+1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; rw [pow_succ]; ring
    have hshift : ∑ j ∈ Finset.range K, (4:ℝ) ^ (j+1) * b (j+1)
        = ∑ j ∈ Finset.range K, (4:ℝ) ^ j * b j - b 0 := by
      have h1 := Finset.sum_range_succ' (fun j => (4:ℝ) ^ j * b j) K
      have h2 := Finset.sum_range_succ (fun j => (4:ℝ) ^ j * b j) K
      rw [hbK] at h2
      simp only [pow_zero, one_mul] at h1
      linarith
    have hb0 : 0 ≤ b 0 := hnn _
    have hQp := hQpos v hv
    have hsub : Q (N v - v) v = Q (N v) v - Q v v := by
      simp only [map_sub, LinearMap.sub_apply]
    rw [hsub]
    rw [hsplit, hshift, ← hQv] at hNv
    nlinarith

noncomputable def S0 : System :=
  { diffusion := 1, reaction := -1, length := 1, sensor := 0, a := -1,
    b := -(Real.sqrt 2 * Real.tanh (Real.sqrt 2)), c := 1 }

lemma growing : GrowingMode S0 := by
  set s := Real.sqrt 2 with hs
  have hs0 : 0 < s := by positivity
  have hss : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs0
  have hch : 0 < Real.cosh s := Real.cosh_pos s
  let z : ℝ → ℝ := fun t => Real.sinh (s * (1 - t)) / Real.sinh s
  have hd1 : ∀ t, HasDerivAt z (-(s * Real.cosh (s * (1 - t))) / Real.sinh s) t := by
    intro t
    have h := ((((hasDerivAt_id t).const_sub 1).const_mul s).sinh).div_const (Real.sinh s)
    exact h.congr_deriv (by simp only [id]; ring)
  have hdz : deriv z = fun t => -(s * Real.cosh (s * (1 - t))) / Real.sinh s :=
    funext fun t => (hd1 t).deriv
  have hd2 : ∀ t, HasDerivAt (fun t => -(s * Real.cosh (s * (1 - t))) / Real.sinh s)
      (s * s * Real.sinh (s * (1 - t)) / Real.sinh s) t := by
    intro t
    have h := (((((hasDerivAt_id t).const_sub 1).const_mul s).cosh).const_mul s).neg.div_const
      (Real.sinh s)
    exact h.congr_deriv (by simp only [id]; ring)
  have hddz : deriv (deriv z) = fun t => s * s * Real.sinh (s * (1 - t)) / Real.sinh s := by
    rw [hdz]; exact funext fun t => (hd2 t).deriv
  refine ⟨1, 1, z, one_pos, ?_, Or.inl one_ne_zero, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simp [z, S0, hsh.ne']
  · simp [z, S0]
  · rw [hdz]
    simp only [S0, Real.tanh_eq_sinh_div_cosh, ← hs, sub_zero, mul_one]
    field_simp
    rw [sq, hss]; norm_num
  · intro t _
    rw [hddz]
    simp only [S0, z]
    rw [hss]; ring

noncomputable def Nmap (n : ℕ) : States n →ₗ[ℝ] States n := generator S0 n + LinearMap.id

lemma Nmap_fst (n : ℕ) (v : States n) :
    (Nmap n v).1 = S0.b * ((v.2 : Polynomial ℝ).derivative).eval 0 := by
  simp [Nmap, generator, diff, S0]

lemma Nmap_snd (n : ℕ) (v : States n) :
    ((Nmap n v).2 : Polynomial ℝ) = (v.2 : Polynomial ℝ).derivative.derivative := by
  simp [Nmap, generator, diff, S0]

lemma Nmap_pow (n k : ℕ) (v : States n) :
    (((Nmap n ^ k) v).2 : Polynomial ℝ) = derivative^[2 * k] (v.2 : Polynomial ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nmap_snd, ih]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma natDeg_lt (n : ℕ) (p : degreeLT ℝ n) (m : ℕ) (hm : n ≤ m) :
    derivative^[m] (p : Polynomial ℝ) = 0 := by
  by_cases hp : (p : Polynomial ℝ) = 0
  · rw [hp]; simp
  · apply iterate_derivative_eq_zero
    have := (natDegree_lt_iff_degree_lt hp).2 (mem_degreeLT.1 p.property)
    omega

lemma Nmap_nil (n : ℕ) : Nmap n ^ (n + 1) = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [pow_succ', Module.End.mul_apply, LinearMap.zero_apply]
  apply Prod.ext
  · rw [Nmap_fst, Nmap_pow, ← Function.iterate_succ_apply' derivative]
    rw [natDeg_lt n v.2 _ (by omega)]
    simp
  · apply Subtype.ext
    rw [Nmap_snd, Nmap_pow, ← Function.iterate_succ_apply' derivative,
      ← Function.iterate_succ_apply' derivative, natDeg_lt n v.2 _ (by omega)]
    rfl

lemma feasible (n : ℕ) : Feasible S0 n := by
  obtain ⟨Q, h1, h2, h3⟩ := lyap (Nmap n) (n + 1) (by omega) (Nmap_nil n)
  refine ⟨Q, h1, h2, fun v hv _ => ?_⟩
  have : generator S0 n v = Nmap n v - v := by simp [Nmap]
  rw [this]; exact h3 v hv

theorem disproof : ¬ (∀ S : System, 0 < S.diffusion → 0 < S.length → 0 ≤ S.sensor →
    S.sensor ≤ S.length → GrowingMode S → ∃ n > 0, ¬ Feasible S n) := by
  intro h
  obtain ⟨n, _, hn⟩ := h S0 (by simp [S0]) (by simp [S0]) (by simp [S0]) (by simp [S0]) growing
  exact hn (feasible n)

end OMA.S_arxiv_2303_04446

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_04446.main) := OMA.S_arxiv_2303_04446.disproof
