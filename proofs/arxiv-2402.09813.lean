import OMAStatements.S_arxiv_2402_09813
import Mathlib

-- Problem: arxiv-2402.09813. Refutes OMA.S_arxiv_2402_09813.main.

namespace OMA.S_arxiv_2402_09813
open Matrix
open scoped Matrix

def vel : Fin (1 + 1 + 0) → Fin 1 → ℝ := fun k _ => ![1, -1] k
def hess : Fin (1 + 1 + 0) → Matrix (Fin 1) (Fin 1) ℝ := ![!![2], !![-1]]

lemma hess_sum : (∑ k, hess k) = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp [hess, Fin.sum_univ_two, Matrix.sum_apply]; norm_num

lemma proj_eq : equilibriumProjection hess =
    Matrix.of (fun a b => (!![2, 2; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) a.1 b.1) := by
  unfold equilibriumProjection
  rw [hess_sum, inv_one]
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [hess]

lemma R_eq : relaxation (Matrix.of (fun a b => (!![2, 2; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) a.1 b.1)
      : Matrix (KineticIndex 2 1) (KineticIndex 2 1) ℝ) (-1) =
    Matrix.of (fun a b => (!![3, 4; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ) a.1 b.1) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [relaxation, Matrix.one_apply] <;> norm_num

lemma D_eq : (diagonal fun a : KineticIndex 2 1 => vel a.1 0) =
    Matrix.of (fun a b => (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) a.1 b.1) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [vel, Matrix.diagonal_apply]

lemma A_eq : equivalentMatrix vel hess 2 0 =
    Matrix.of (fun a b => (!![9, 12; -6, -9] : Matrix (Fin 2) (Fin 2) ℝ) a.1 b.1) := by
  unfold equivalentMatrix
  simp only []
  rw [proj_eq]
  have h1 : (1 : ℝ) - 2 = -1 := by norm_num
  rw [h1, inv_neg_one, R_eq, D_eq]
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [splitCoefficient, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

def Q : Matrix (KineticIndex 2 1) (KineticIndex 2 1) ℝ :=
  Matrix.of fun a b => (!![2, 3; 3, 5] : Matrix (Fin 2) (Fin 2) ℝ) a.1 b.1

lemma Q_pos : PositiveSymmetric Q := by
  refine ⟨?_, ?_⟩
  · ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Q, Matrix.transpose_apply]
  · intro x hx
    have hx' : x (0, 0) ≠ 0 ∨ x (1, 0) ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      funext ⟨a, i⟩
      fin_cases a <;> fin_cases i <;> simp [h.1, h.2]
    simp [dotProduct, Matrix.mulVec, Q, Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases hx' with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (2 * x (0, 0) + 3 * x (1, 0)), sq_nonneg (x (1,0))]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (2 * x (0, 0) + 3 * x (1, 0))]

lemma hyp : Hyperbolic (equivalentMatrix vel hess 2) := by
  refine ⟨Q, Q_pos, ?_⟩
  intro i
  fin_cases i
  show (Q * equivalentMatrix vel hess 2 0).IsSymm
  rw [A_eq, Matrix.IsSymm]
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

lemma moment : HasMomentBasis vel hess := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; norm_num
  · intro k; fin_cases k <;> rfl
  · intro i k; fin_cases i; fin_cases k <;> simp [vel]
  · intro j hj; fin_cases j <;> simp at hj

theorem disproof : ¬ (∀ (d m c : ℕ), 0 < d → 0 < m →
      ∀ (velocity : Fin (d + 1 + c) → Fin d → ℝ)
        (hessian : Fin (d + 1 + c) → Matrix (Fin m) (Fin m) ℝ),
        HasMomentBasis velocity hessian →
        (∀ k, (hessian k).IsSymm) → PositiveSymmetric (∑ k, hessian k) →
        ∀ ω : ℝ, 1 < ω → ω ≤ 2 →
          (Hyperbolic (equivalentMatrix velocity hessian ω) ↔
            ∀ k, PositiveSymmetric (hessian k))) := by
  intro h
  have hs : ∀ k, (hess k).IsSymm := by
    intro k; fin_cases k <;> (ext i j; fin_cases i; fin_cases j; rfl)
  have hp : PositiveSymmetric (∑ k, hess k) := by
    rw [hess_sum]
    refine ⟨by simp [Matrix.IsSymm], ?_⟩
    intro x hx
    have : x 0 ≠ 0 := fun h0 => hx (funext fun i => by fin_cases i; exact h0)
    simp [dotProduct]; positivity
  have := ((h 1 1 0 (by norm_num) (by norm_num) vel hess moment hs hp 2 (by norm_num) le_rfl).mp hyp) 1
  have h2 := this.2 (fun _ => 1) (by intro h0; have := congrFun h0 0; simp at this)
  simp [hess, dotProduct] at h2
  norm_num at h2

end OMA.S_arxiv_2402_09813

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_09813.main) := OMA.S_arxiv_2402_09813.disproof
