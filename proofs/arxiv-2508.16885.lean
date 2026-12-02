import OMAStatements.S_arxiv_2508_16885
import Mathlib

-- Problem: arxiv-2508.16885. Refutes OMA.S_arxiv_2508_16885.main.

open Polynomial Complex
open scoped BigOperators ComplexConjugate
noncomputable section
namespace OMA.S_arxiv_2508_16885
instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

section Gen
variable (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 7) E]

lemma charP7 : CharP E 7 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 7) E).injective 7

lemma ringChar_ne_two : ringChar E ≠ 2 := by
  have := charP7 E
  rw [ringChar.eq E 7]; norm_num

lemma count_eq :
    (Nat.card {pt : E × E // pt.2 ^ 2 = pt.1 ^ 7 - pt.1} : ℤ) =
      ∑ x : E, (quadraticChar E (x ^ 7 - x) + 1) := by
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun (a b : E) => b ^ 2 = a ^ 7 - a)),
    Fintype.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts (ringChar_ne_two E), Fintype.card_subtype, Set.toFinset_ofPred]

lemma pointCount_eq :
    (pointCount (ZMod 7) E (X ^ 7 - X) : ℤ) =
      ∑ x : E, (quadraticChar E (x ^ 7 - x) + 1) + 1 := by
  have hdeg : (X ^ 7 - X : (ZMod 7)[X]).natDegree = 7 :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod 7) (by norm_num)
  unfold pointCount
  rw [if_pos hdeg]
  have : (Nat.card {pt : E × E // pt.2 ^ 2 =
      ((X ^ 7 - X : (ZMod 7)[X]).map (algebraMap (ZMod 7) E)).eval pt.1}) =
      Nat.card {pt : E × E // pt.2 ^ 2 = pt.1 ^ 7 - pt.1} := by
    simp [Polynomial.map_sub]
  push_cast
  rw [this, count_eq]

lemma roots_card :
    (Finset.univ.filter (fun x : E => x ^ 7 - x = 0)).card = 7 := by
  apply le_antisymm
  · have hne : (X ^ 7 - X : E[X]) ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq E (by norm_num)] at this
      simp at this
    calc (Finset.univ.filter (fun x : E => x ^ 7 - x = 0)).card
        ≤ (X ^ 7 - X : E[X]).roots.toFinset.card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp [Multiset.mem_toFinset, mem_roots hne, hx]
      _ ≤ Multiset.card (X ^ 7 - X : E[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ 7 - X : E[X]).natDegree := card_roots' _
      _ = 7 := FiniteField.X_pow_card_sub_X_natDegree_eq E (by norm_num)
  · calc 7 = (Finset.univ.image (algebraMap (ZMod 7) E)).card := by
          rw [Finset.card_image_of_injective _ (algebraMap (ZMod 7) E).injective]
          simp
      _ ≤ _ := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨z, rfl⟩ := hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← map_pow, ZMod.pow_card, sub_self]

end Gen

lemma sum_F7 : ∑ x : ZMod 7, (quadraticChar (ZMod 7) (x ^ 7 - x) + 1) = 7 := by
  have : ∀ x : ZMod 7, x ^ 7 - x = 0 := fun x => by rw [ZMod.pow_card, sub_self]
  simp only [this, quadraticChar_zero, zero_add, Finset.sum_const, Finset.card_univ, ZMod.card]
  norm_num

lemma sum_E2 (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 7) E]
    (hc : Fintype.card E = 49) :
    ∑ x : E, (quadraticChar E (x ^ 7 - x) + 1) = 91 := by
  have := charP7 E
  have key : ∀ x : E, quadraticChar E (x ^ 7 - x) = if x ^ 7 - x = 0 then 0 else 1 := by
    intro x
    split_ifs with h
    · rw [h, quadraticChar_zero]
    · rw [quadraticChar_one_iff_isSquare h, FiniteField.isSquare_iff (ringChar_ne_two E) h, hc]
      have h7 : (x ^ 7 - x) ^ 7 = -(x ^ 7 - x) := by
        rw [sub_pow_char, ← pow_mul]
        have : x ^ (7 * 7) = x := by
          have := FiniteField.pow_card x; rw [hc] at this; exact this
        rw [this]; ring
      have h6 : (x ^ 7 - x) ^ 6 = -1 := by
        have : (x ^ 7 - x) * ((x ^ 7 - x) ^ 6 + 1) = 0 := by linear_combination h7
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' h
        · linear_combination h'
      show (x ^ 7 - x) ^ 24 = 1
      rw [show 24 = 6 * 4 by rfl, pow_mul, h6]; norm_num
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, hc]
  have hc' := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
    (fun x : E => x ^ 7 - x = 0)
  rw [roots_card E, Finset.card_univ, hc] at hc'
  have : (Finset.univ.filter (fun x : E => ¬ x ^ 7 - x = 0)).card = 42 := by omega
  rw [this]; norm_num

lemma sum_E3 (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 7) E]
    (hc : Fintype.card E = 343) :
    ∑ x : E, (quadraticChar E (x ^ 7 - x) + 1) = 343 := by
  have hneg : quadraticChar E (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, hc]
    norm_num
  have hS : ∑ x : E, quadraticChar E (x ^ 7 - x) = 0 := by
    have h1 : ∑ x : E, quadraticChar E (x ^ 7 - x) =
        ∑ x : E, quadraticChar E ((-x) ^ 7 - (-x)) :=
      (Fintype.sum_equiv (Equiv.neg E) (fun x => quadraticChar E ((-x) ^ 7 - (-x)))
        (fun x => quadraticChar E (x ^ 7 - x)) (fun x => rfl)).symm
    have h2 : ∀ x : E, quadraticChar E ((-x) ^ 7 - (-x)) = - quadraticChar E (x ^ 7 - x) := by
      intro x
      rw [show (-x) ^ 7 - (-x) = (-1) * (x ^ 7 - x) by ring, map_mul, hneg]; ring
    simp_rw [h2, Finset.sum_neg_distrib] at h1
    linarith
  rw [Finset.sum_add_distrib, hS, Finset.sum_const, Finset.card_univ, hc]; norm_num

theorem disproof : ¬ (∀ (F E₂ E₃ : Type) [Field F] [Field E₂] [Field E₃]
      [Finite F] [Finite E₂] [Finite E₃] [Algebra F E₂] [Algebra F E₃]
      (p r e : ℕ),
      p.Prime → Odd p → 0 < r → 0 < e → Nat.card F = p ^ r →
      Nat.card E₂ = (Nat.card F) ^ 2 → Nat.card E₃ = (Nat.card F) ^ 3 →
      ∀ (f : F[X]), f.Separable → (f.natDegree = 7 ∨ f.natDegree = 8) →
      ∀ (w : Fin 3 → ℂ), (∀ i, normSq (w i) = Nat.card F) →
      powerSum w 1 = (Nat.card F : ℂ) + 1 - (pointCount F F f : ℂ) →
      powerSum w 2 = (Nat.card F : ℂ) ^ 2 + 1 - (pointCount F E₂ f : ℂ) →
      powerSum w 3 = (Nat.card F : ℂ) ^ 3 + 1 - (pointCount F E₃ f : ℂ) →
      ∀ (a : Fin 3 → ℤ), Monotone a →
      (∀ i, (a i : ℂ) = -(w i ^ e + (conj (w i)) ^ e)) →
      (∀ i, (p : ℤ) ∣ a i) →
      let extremal : ℤ := (p : ℤ) * r * e
      ¬ ((a 0 = -extremal ∧ a 1 = -extremal) ∨ (a 1 = extremal ∧ a 2 = extremal))) := by
  intro H
  classical
  letI : Fintype (GaloisField 7 2) := Fintype.ofFinite _
  letI : Fintype (GaloisField 7 3) := Fintype.ofFinite _
  have c1 : Nat.card (ZMod 7) = 7 := by simp
  have c2 : Nat.card (GaloisField 7 2) = 49 := by rw [GaloisField.card 7 2 (by norm_num)]; norm_num
  have c3 : Nat.card (GaloisField 7 3) = 343 := by rw [GaloisField.card 7 3 (by norm_num)]; norm_num
  have f2 : Fintype.card (GaloisField 7 2) = 49 := by rw [← Nat.card_eq_fintype_card, c2]
  have f3 : Fintype.card (GaloisField 7 3) = 343 := by rw [← Nat.card_eq_fintype_card, c3]
  have p1 : (pointCount (ZMod 7) (ZMod 7) (X ^ 7 - X) : ℤ) = 8 := by
    rw [pointCount_eq, sum_F7]; norm_num
  have p2 : (pointCount (ZMod 7) (GaloisField 7 2) (X ^ 7 - X) : ℤ) = 92 := by
    rw [pointCount_eq, sum_E2 _ f2]; norm_num
  have p3 : (pointCount (ZMod 7) (GaloisField 7 3) (X ^ 7 - X) : ℤ) = 344 := by
    rw [pointCount_eq, sum_E3 _ f3]; norm_num
  have p1' : pointCount (ZMod 7) (ZMod 7) (X ^ 7 - X) = 8 := by exact_mod_cast p1
  have p2' : pointCount (ZMod 7) (GaloisField 7 2) (X ^ 7 - X) = 92 := by exact_mod_cast p2
  have p3' : pointCount (ZMod 7) (GaloisField 7 3) (X ^ 7 - X) = 344 := by exact_mod_cast p3
  have hs : ((Real.sqrt 7 : ℂ)) ^ 2 = 7 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hconj : conj (I * (Real.sqrt 7 : ℂ)) = -(I * (Real.sqrt 7 : ℂ)) := by
    simp [map_mul, conj_ofReal]
  have hsep : (X ^ 7 - X : (ZMod 7)[X]).Separable := galois_poly_separable 7 7 (dvd_refl 7)
  have hdeg : (X ^ 7 - X : (ZMod 7)[X]).natDegree = 7 :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod 7) (by norm_num)
  have := H (ZMod 7) (GaloisField 7 2) (GaloisField 7 3) 7 1 2 (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by rw [c1]; norm_num) (by rw [c2, c1]; norm_num) (by rw [c3, c1]; norm_num)
    (X ^ 7 - X) hsep (Or.inl hdeg) (fun _ => I * (Real.sqrt 7 : ℂ))
    (by
      intro i
      rw [c1, normSq_mul, normSq_I, normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
      norm_num)
    (by
      simp only [powerSum, hconj, c1, p1', Fin.sum_univ_three]; push_cast; ring)
    (by
      simp only [powerSum, hconj, c1, p2', Fin.sum_univ_three]; push_cast
      ring_nf; rw [I_sq, hs]; ring)
    (by
      simp only [powerSum, hconj, c1, p3', Fin.sum_univ_three]; push_cast; ring)
    (fun _ => 14) (fun _ _ _ => le_refl _)
    (by
      intro i
      simp only [hconj]; push_cast
      ring_nf; rw [I_sq, hs]; ring)
    (fun _ => by norm_num)
  exact this (Or.inr ⟨by norm_num, by norm_num⟩)

end OMA.S_arxiv_2508_16885

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := OMA.S_arxiv_2508_16885.disproof
