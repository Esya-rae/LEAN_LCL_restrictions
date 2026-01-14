import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Init.Prelude
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith
import MyProject.Basic


universe u
namespace LabeledSimpleGraph
namespace SubdivVertex

variable {V : Type u} {k : ℕ} (LG : LabeledSimpleGraph V k)

lemma gadget_vertex_degree_is_3_1
 (LG : LabeledSimpleGraph V k)
 (x : SubdivVertex V LG)
 (e' : LG.G.edgeSet)
 (i' : Fin (LG.label e'))
 (hx : x = mid e' i' 1)
 :   ∃ a b c,
    a ∈ (expandGraph LG).neighborSet x ∧
    b ∈ (expandGraph LG).neighborSet x ∧
    c ∈ (expandGraph LG).neighborSet x ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ y, y ∈ (expandGraph LG).neighborSet x → y = a ∨ y = b ∨ y = c := by

  simp [expandGraph]
  rw [hx]
  let a := SubdivVertex.mid e' i' 0
  have ha: (mid e' i' 1).subdivAdj (mid e' i' 0) := by simp [subdivAdj, gadgetAdj]
  let b := SubdivVertex.mid e' i' 2
  have hb: (mid e' i' 1).subdivAdj (mid e' i' 2) := by simp [subdivAdj, gadgetAdj]
  let c := SubdivVertex.mid e' i' 3
  have hc: (mid e' i' 1).subdivAdj (mid e' i' 3) := by simp [subdivAdj, gadgetAdj]
  use a, ha, b, hb, c, hc
  subst a b c
  simp
  intro y hy
  cases y
  case old vy =>
    by_contra
    simp [subdivAdj] at hy
  case mid ey iy jy =>
    simp [subdivAdj, gadgetAdj] at hy
    rcases hy with ⟨he, hi, hj⟩
    subst he
    have hiy : iy = i' := Fin.eq_of_val_eq hi.symm
    rw [hiy]
    simp
    rcases hj with (h0 | h1 | h2)
    · left
      rw [h0]
    · right
      left
      have hjy: jy = 2 := by exact Fin.eq_of_val_eq h1
      rw [hjy]
    · right
      right
      have hjy: jy = 3 := by exact Fin.eq_of_val_eq h2
      rw [hjy]


end SubdivVertex
end LabeledSimpleGraph
