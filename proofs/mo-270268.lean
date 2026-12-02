import OMAStatements.S_mo_270268
import Mathlib

-- Problem: mo-270268. Refutes OMA.S_mo_270268.main.

namespace OMA.S_mo_270268
open MeasureTheory
theorem disproof : ¬ (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (T : X → X),
    (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) → Continuous T → Ergodic T μ →
    ∃ x : X, Dense (Set.range fun n : ℕ => T^[n] x)) := by
  intro h
  borelize Empty
  have hreg : (0 : Measure Empty).Regular := inferInstance
  have herg : Ergodic (id : Empty → Empty) (0 : Measure Empty) :=
    { toMeasurePreserving := MeasurePreserving.id _
      aeconst_set := fun s _ _ => by
        rw [ae_zero]; exact Filter.EventuallyConst.bot }
  obtain ⟨x, -⟩ := h Empty (0 : Measure Empty) id
    (fun U _ hU => (hU.some).elim) continuous_id herg
  exact x.elim

end OMA.S_mo_270268

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270268.main) := OMA.S_mo_270268.disproof
