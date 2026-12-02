import OMAStatements.S_mo_441514
import Mathlib

-- Problem: mo-441514. Refutes OMA.S_mo_441514.main.

namespace OMA.S_mo_441514
/-- A nontrivial natural section of the evaluation map forces freeness. -/
abbrev WP : Signature := ⟨ZMod 2, fun _ => Unit⟩

lemma wp_ext {X : Type} (a b : WP.Obj X) (h1 : a.1 = b.1) (h2 : a.2 () = b.2 ()) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only at h1 h2
  subst h1
  have : a2 = b2 := funext fun u => by cases u; exact h2
  subst this; rfl

def WM : PolyMonad WP where
  pure x := ⟨(0 : ZMod 2), fun _ => x⟩
  bind a f := ⟨a.1 + (f (a.2 ())).1, fun _ => (f (a.2 ())).2 ()⟩
  pure_bind x f := wp_ext _ _ (by simp) rfl
  bind_pure a := wp_ext _ _ (by simp) rfl
  bind_assoc a f g := wp_ext _ _ (by simp [add_assoc]) rfl
  bind_map a f := by
    obtain ⟨m, g⟩ := a
    exact wp_ext _ _ (show m + (0 : ZMod 2) = m from add_zero m) rfl

def wbeta (X : Type) (v : WP.Obj X) : Term WP X :=
  if v.1 = 0 then .leaf (v.2 ()) else .node v.1 (fun _ => .leaf (v.2 ()))

lemma wm_quine : HasQuine WM := by
  refine ⟨wbeta, ?_, ?_, ?_⟩
  · intro X Y f v
    obtain ⟨m, g⟩ := v
    by_cases hm : m = 0
    · simp [wbeta, Signature.map, hm, Term.subst]
    · simp [wbeta, Signature.map, hm, Term.subst]
  · intro X v
    obtain ⟨m, g⟩ := v
    by_cases hm : m = 0
    · subst hm
      simp only [wbeta, if_true]
      exact wp_ext _ _ rfl rfl
    · simp only [wbeta, hm, if_false, Term.interpret]
      exact wp_ext _ _ (by simp [WM]) rfl
  · refine ⟨Unit, ⟨(0 : ZMod 2), fun _ => ()⟩, ?_⟩
    simp only [wbeta, if_true, Term.lift]
    intro h; cases h

lemma wm_not_free : ¬ IsFree WM := by
  rintro ⟨Q, e, -, -⟩
  have hE : IsEmpty (WP.Obj Empty) := ⟨fun v => (v.2 ()).elim⟩
  have a0 : WP.Obj Unit := ⟨(0 : ZMod 2), fun _ => ()⟩
  have hinj : ∀ a b : WP.Obj Unit, a.1 = b.1 → a = b := fun a b h => wp_ext a b h rfl
  by_cases hS : Nonempty Q.Shape
  · obtain ⟨s⟩ := hS
    have hp : Nonempty (Q.Pos s) := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      exact hE.false ((e Empty).symm (.node s (fun i => (hn.false i).elim)))
    obtain ⟨p⟩ := hp
    let t1 : Term Q Unit := .leaf ()
    let t2 : Term Q Unit := .node s (fun _ => .leaf ())
    let t3 : Term Q Unit := .node s (fun _ => .node s (fun _ => .leaf ()))
    have key : ∀ u v : Term Q Unit, ((e Unit).symm u).1 = ((e Unit).symm v).1 → u = v := by
      intro u v h
      have := hinj _ _ h
      simpa using this
    have h12 : t1 ≠ t2 := by intro h; simp only [t1, t2] at h; cases h
    have h13 : t1 ≠ t3 := by intro h; simp only [t1, t3] at h; cases h
    have h23 : t2 ≠ t3 := by
      intro h
      simp only [t2, t3] at h
      have := congrFun (eq_of_heq (Term.node.inj h).2) p
      cases this
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz ((e Unit).symm t1).1 with h1 | h1 <;>
    rcases hz ((e Unit).symm t2).1 with h2 | h2 <;>
    rcases hz ((e Unit).symm t3).1 with h3 | h3
    all_goals first
      | exact h12 (key _ _ (h1.trans h2.symm))
      | exact h13 (key _ _ (h1.trans h3.symm))
      | exact h23 (key _ _ (h2.trans h3.symm))
  · rw [not_nonempty_iff] at hS
    have hall : ∀ t : Term Q Unit, t = .leaf () := by
      intro t
      cases t with
      | leaf x => rfl
      | node s _ => exact (hS.false s).elim
    have : (⟨(0 : ZMod 2), fun _ => ()⟩ : WP.Obj Unit) = ⟨(1 : ZMod 2), fun _ => ()⟩ :=
      (e Unit).injective ((hall _).trans (hall _).symm)
    have h01 : (0 : ZMod 2) = 1 := congrArg Sigma.fst this
    exact absurd h01 (by decide)

theorem disproof : ¬ (∀ (P : Signature) (M : PolyMonad P), HasQuine M → IsFree M) := by
  intro h
  exact wm_not_free (h WP WM wm_quine)

end OMA.S_mo_441514

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) := OMA.S_mo_441514.disproof
