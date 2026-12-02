import OMAStatements.S_mo_124897
import Mathlib

-- Problem: mo-124897. Refutes OMA.S_mo_124897.main.

namespace OMA.S_mo_124897

open Polynomial

lemma coe_der : (⇑(Polynomial.derivative' : Derivation ℂ ℂ[X] ℂ[X])) = ⇑(Polynomial.derivative) := by
  funext f; rfl

lemma mem_filt_iff (k : ℕ) (p : ℂ[X]) :
    p ∈ filt (Polynomial.derivative' : Derivation ℂ ℂ[X] ℂ[X]) k ↔ (⇑derivative)^[k+1] p = 0 := by
  unfold filt
  rw [LinearMap.mem_ker, Module.End.pow_apply]
  rfl

lemma iter_zero_iff (k : ℕ) (p : ℂ[X]) : (⇑derivative)^[k+1] p = 0 ↔ p.natDegree ≤ k := by
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have h2 := congrArg (fun q => coeff q (N - (k+1))) h
    simp only [coeff_iterate_derivative, coeff_zero] at h2
    have e : N - (k+1) + (k+1) = N := by omega
    rw [e, nsmul_eq_mul, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exfalso
      rw [Nat.cast_eq_zero, Nat.descFactorial_eq_zero_iff_lt] at h2
      omega
    · exact h2
  · intro h
    exact iterate_derivative_eq_zero (by omega)

lemma mem_filt_deg (k : ℕ) (p : ℂ[X]) :
    p ∈ filt (Polynomial.derivative' : Derivation ℂ ℂ[X] ℂ[X]) k ↔ p.natDegree ≤ k := by
  rw [mem_filt_iff, iter_zero_iff]

lemma filt_mono {i j : ℕ} (h : i ≤ j) :
    filt (Polynomial.derivative' : Derivation ℂ ℂ[X] ℂ[X]) i ≤ filt Polynomial.derivative' j := by
  intro p hp
  rw [mem_filt_deg] at *
  omega

theorem disproof : ¬ (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsReduced A]
    (D : Derivation ℂ A A), IsLocallyNilpotentDer D →
    ∀ S : ℕ → Submodule ℂ A, IsGradedSubalgebra D S →
      ∃ B : Subalgebra ℂ A, (∀ b ∈ B, D b ∈ B) ∧ ∀ i, grOf D B i = S i) := by
  intro H
  set D : Derivation ℂ ℂ[X] ℂ[X] := Polynomial.derivative' with hD
  have hLN : IsLocallyNilpotentDer D := by
    intro f
    refine ⟨f.natDegree + 1, ?_⟩
    rw [hD, coe_der]
    exact iterate_derivative_eq_zero (by omega)
  let S : ℕ → Submodule ℂ ℂ[X] := fun i => filt D (2 * (i / 2))
  have hS : IsGradedSubalgebra D S := by
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · cases i with
      | zero => exact bot_le
      | succ i => exact filt_mono (by omega)
    · exact filt_mono (by omega)
    · show (1 : ℂ[X]) ∈ filt D (2 * (0/2))
      rw [mem_filt_deg]; simp
    · intro i j a b ha hb
      show a * b ∈ filt D (2 * ((i + j) / 2))
      have ha' := (mem_filt_deg _ _).1 ha
      have hb' := (mem_filt_deg _ _).1 hb
      rw [mem_filt_deg]
      have := natDegree_mul_le (p := a) (q := b)
      omega
  obtain ⟨B, hBD, hB⟩ := H ℂ[X] D hLN S hS
  have hX2 : (X ^ 2 : ℂ[X]) ∈ grOf D B 2 := by
    rw [hB 2]
    show (X ^ 2 : ℂ[X]) ∈ filt D (2 * (2/2))
    rw [mem_filt_deg]; simp
  unfold grOf at hX2
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hX2
  rw [Submodule.mem_inf] at hy
  obtain ⟨hyB, hy2⟩ := hy
  have hz1 : z.natDegree ≤ 1 := (mem_filt_deg _ _).1 hz
  have hy2' : y.natDegree ≤ 2 := (mem_filt_deg _ _).1 hy2
  have hDyB : D y ∈ B := hBD y hyB
  have hDy1 : D y ∈ filt D 1 := by
    rw [mem_filt_deg, hD, Polynomial.derivative'_apply]
    have := natDegree_derivative_le y
    omega
  have hDyG : D y ∈ grOf D B 1 :=
    Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hDyB, hDy1⟩)
  rw [hB 1] at hDyG
  have h0 : D y ∈ filt D 0 := hDyG
  rw [mem_filt_iff, hD, coe_der] at h0
  have hy1 : y ∈ filt D 1 := by
    rw [mem_filt_iff, Function.iterate_succ_apply]
    exact h0
  have hy1' := (mem_filt_deg _ _).1 hy1
  have c := congrArg (fun q => coeff q 2) hyz
  simp only [coeff_add, coeff_X_pow_self] at c
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)] at c
  norm_num at c

end OMA.S_mo_124897

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main) := OMA.S_mo_124897.disproof
