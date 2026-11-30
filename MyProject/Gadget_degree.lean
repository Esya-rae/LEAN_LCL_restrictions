import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Init.Prelude
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith

import MyProject.Defs
import MyProject.Subdiv_defs

set_option linter.style.header false
set_option linter.style.emptyLine false

universe u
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

lemma gadget_vertex_degree_is_3_2
 (LG : LabeledSimpleGraph V k)
 (x : SubdivVertex V LG)
 (e' : LG.G.edgeSet)
 (i' : Fin (LG.label e'))
 (hx : x = mid e' i' 2)
 :   ∃ a b c,
    a ∈ (expandGraph LG).neighborSet x ∧
    b ∈ (expandGraph LG).neighborSet x ∧
    c ∈ (expandGraph LG).neighborSet x ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ y, y ∈ (expandGraph LG).neighborSet x → y = a ∨ y = b ∨ y = c := by

  simp [expandGraph]
  rw [hx]
  let a := SubdivVertex.mid e' i' 0
  have ha: (mid e' i' 2).subdivAdj (mid e' i' 0) := by simp [subdivAdj, gadgetAdj]
  let b := SubdivVertex.mid e' i' 1
  have hb: (mid e' i' 2).subdivAdj (mid e' i' 1) := by simp [subdivAdj, gadgetAdj]
  let c := SubdivVertex.mid e' i' 4
  have hc: (mid e' i' 2).subdivAdj (mid e' i' 4) := by simp [subdivAdj, gadgetAdj]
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
    rcases hj with ((h1 | h1)| h1)
    · right
      left
      exact Fin.eq_of_val_eq h1
    · right
      right
      exact Fin.eq_of_val_eq h1
    · left
      exact h1


lemma gadget_vertex_degree_is_3_3
 (LG : LabeledSimpleGraph V k)
 (x : SubdivVertex V LG)
 (e' : LG.G.edgeSet)
 (i' : Fin (LG.label e'))
 (hx : x = mid e' i' 3)
 :   ∃ a b c,
    a ∈ (expandGraph LG).neighborSet x ∧
    b ∈ (expandGraph LG).neighborSet x ∧
    c ∈ (expandGraph LG).neighborSet x ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ y, y ∈ (expandGraph LG).neighborSet x → y = a ∨ y = b ∨ y = c := by

  simp [expandGraph]
  rw [hx]
  let a := SubdivVertex.mid e' i' 1
  have ha: (mid e' i' 3).subdivAdj (mid e' i' 1) := by simp [subdivAdj, gadgetAdj]
  let b := SubdivVertex.mid e' i' 4
  have hb: (mid e' i' 3).subdivAdj (mid e' i' 4) := by simp [subdivAdj, gadgetAdj]
  let c := SubdivVertex.mid e' i' 5
  have hc: (mid e' i' 3).subdivAdj (mid e' i' 5) := by simp [subdivAdj, gadgetAdj]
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
    rcases hj with ((h1 | h1)| h1)
    · left
      exact Fin.eq_of_val_eq h1
    · right
      left
      exact Fin.eq_of_val_eq h1
    · right
      right
      exact Fin.eq_of_val_eq h1

lemma gadget_vertex_degree_is_3_4
 (LG : LabeledSimpleGraph V k)
 (x : SubdivVertex V LG)
 (e' : LG.G.edgeSet)
 (i' : Fin (LG.label e'))
 (hx : x = mid e' i' 4)
 :   ∃ a b c,
    a ∈ (expandGraph LG).neighborSet x ∧
    b ∈ (expandGraph LG).neighborSet x ∧
    c ∈ (expandGraph LG).neighborSet x ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ y, y ∈ (expandGraph LG).neighborSet x → y = a ∨ y = b ∨ y = c := by

  simp [expandGraph]
  rw [hx]
  let a := SubdivVertex.mid e' i' 2
  have ha: (mid e' i' 4).subdivAdj (mid e' i' 2) := by simp [subdivAdj, gadgetAdj]
  let b := SubdivVertex.mid e' i' 3
  have hb: (mid e' i' 4).subdivAdj (mid e' i' 3) := by simp [subdivAdj, gadgetAdj]
  let c := SubdivVertex.mid e' i' 5
  have hc: (mid e' i' 4).subdivAdj (mid e' i' 5) := by simp [subdivAdj, gadgetAdj]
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
    rcases hj with (h1 | h1| h1)
    · left
      exact Fin.eq_of_val_eq h1
    · right
      left
      exact Fin.eq_of_val_eq h1
    · right
      right
      exact Fin.eq_of_val_eq h1

lemma gadget_vertex_degree_is_3_0
 (LG : LabeledSimpleGraph V k)
 (x : SubdivVertex V LG)
 (e' : LG.G.edgeSet)
 (i' : Fin (LG.label e'))
 (hx : x = mid e' i' 0)
 :   ∃ a b c,
    a ∈ (expandGraph LG).neighborSet x ∧
    b ∈ (expandGraph LG).neighborSet x ∧
    c ∈ (expandGraph LG).neighborSet x ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ y, y ∈ (expandGraph LG).neighborSet x → y = a ∨ y = b ∨ y = c := by

  simp [expandGraph]
  rw [hx]
  by_cases hi': i'.val = 0
  · let a1 := e'.val.out.1
    let a := SubdivVertex.old (LG := LG) a1
    have ha: (mid e' i' 0).subdivAdj (SubdivVertex.old (LG := LG) a1) := by
      simp [subdivAdj]
      constructor
      · exact hi'
      · rfl
    let b := SubdivVertex.mid e' i' 1
    have hb: (mid e' i' 0).subdivAdj (mid e' i' 1) := by simp [subdivAdj, gadgetAdj]
    let c := SubdivVertex.mid e' i' 2
    have hc: (mid e' i' 0).subdivAdj (mid e' i' 2) := by simp [subdivAdj, gadgetAdj]
    use a, ha, b, hb, c, hc
    subst a b c
    simp
    intro y hy
    cases y
    case old vy =>
      simp
      simp [subdivAdj] at hy
      rcases hy with ⟨hyi, hvy⟩
      exact hvy
    case mid ey iy jy =>
      simp [subdivAdj, gadgetAdj] at hy
      rcases hy with ⟨he, hrest⟩
      subst he
      rcases hrest with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · rw [hi'] at hy1
        contradiction
      · have hiy : iy = i' := by exact Fin.eq_of_val_eq (id (Eq.symm hy1))
        rw [hiy]
        simp
        rcases hy2 with hy2 | hy2
        · left
          exact Fin.eq_of_val_eq hy2
        · right
          exact Fin.eq_of_val_eq hy2
  · have hi'': i'.val - 1 < LG.label e' := by exact Nat.sub_lt_of_lt i'.isLt
    let a := SubdivVertex.mid e' ⟨i'.val - 1, by exact hi''⟩ 5
    have ha: (mid e' i' 0).subdivAdj (mid e' ⟨i'.val - 1, by exact hi''⟩ 5) := by
      simp [subdivAdj]
      left
      grind
    let b := SubdivVertex.mid e' i' 1
    have hb: (mid e' i' 0).subdivAdj (mid e' i' 1) := by simp [subdivAdj, gadgetAdj]
    let c := SubdivVertex.mid e' i' 2
    have hc: (mid e' i' 0).subdivAdj (mid e' i' 2) := by simp [subdivAdj, gadgetAdj]
    use a, ha, b, hb, c, hc
    subst a b c
    simp
    intro y hy
    cases y
    case old vy =>
      by_contra
      simp [subdivAdj] at hy
      rcases hy with ⟨hy1, hy2⟩
      contradiction
    case mid ey iy jy =>
      simp [subdivAdj, gadgetAdj] at hy
      rcases hy with ⟨he, (⟨hi, hj⟩ | ⟨hi, (hj | hj)⟩)⟩
      · subst he
        left
        have hiy: iy = ⟨↑i' - 1, by exact hi''⟩ := by
         exact Fin.eq_of_val_eq (Nat.eq_sub_of_add_eq (symm hi))
        rw [hiy]
        simp
        assumption
      · subst he
        simp
        right; left
        constructor
        · exact Fin.eq_of_val_eq (Eq.symm hi)
        · exact Fin.eq_of_val_eq hj
      · subst he
        simp
        right; right
        constructor
        · exact Fin.eq_of_val_eq (Eq.symm hi)
        · exact Fin.eq_of_val_eq hj

lemma gadget_vertex_degree_is_3_5
 (LG : LabeledSimpleGraph V k)
 (x : SubdivVertex V LG)
 (e' : LG.G.edgeSet)
 (i' : Fin (LG.label e'))
 (hx : x = mid e' i' 5)
 :   ∃ a b c,
    a ∈ (expandGraph LG).neighborSet x ∧
    b ∈ (expandGraph LG).neighborSet x ∧
    c ∈ (expandGraph LG).neighborSet x ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ y, y ∈ (expandGraph LG).neighborSet x → y = a ∨ y = b ∨ y = c := by

  simp [expandGraph]
  rw [hx]
  by_cases hi': i'.val = (LG.label e') - 1
  · let a1 := e'.val.out.2
    let a := SubdivVertex.old (LG := LG) a1
    have ha: (mid e' i' 5).subdivAdj (SubdivVertex.old (LG := LG) a1) := by
      simp [subdivAdj]
      constructor
      · grind
      · rfl
    let b := SubdivVertex.mid e' i' 4
    have hb: (mid e' i' 5).subdivAdj (mid e' i' 4) := by simp [subdivAdj, gadgetAdj]
    let c := SubdivVertex.mid e' i' 3
    have hc: (mid e' i' 5).subdivAdj (mid e' i' 3) := by simp [subdivAdj, gadgetAdj]
    use a, ha, b, hb, c, hc
    subst a b c
    simp
    intro y hy
    cases y
    case old vy =>
      simp
      simp [subdivAdj] at hy
      rcases hy with ⟨hyi, hvy⟩
      exact hvy
    case mid ey iy jy =>
      simp [subdivAdj, gadgetAdj] at hy
      rcases hy with ⟨he, hrest⟩
      subst he
      rcases hrest with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · rw [hi'] at hy1
        grind
      · have hiy : iy = i' := by exact Fin.eq_of_val_eq (id (Eq.symm hy1))
        rw [hiy]
        simp
        rcases hy2 with hy2 | hy2
        · right
          exact Fin.eq_of_val_eq hy2
        · left
          exact Fin.eq_of_val_eq hy2
  · have hi'': i'.val + 1 < LG.label e' := by grind
    let a := SubdivVertex.mid e' ⟨i'.val + 1, by exact hi''⟩ 0
    have ha: (mid e' i' 5).subdivAdj (mid e' ⟨i'.val + 1, by exact hi''⟩ 0) := by
      simp [subdivAdj]
    let b := SubdivVertex.mid e' i' 3
    have hb: (mid e' i' 5).subdivAdj (mid e' i' 3) := by simp [subdivAdj, gadgetAdj]
    let c := SubdivVertex.mid e' i' 4
    have hc: (mid e' i' 5).subdivAdj (mid e' i' 4) := by simp [subdivAdj, gadgetAdj]
    use a, ha, b, hb, c, hc
    subst a b c
    simp
    intro y hy
    cases y
    case old vy =>
      by_contra
      simp [subdivAdj] at hy
      rcases hy with ⟨hy1, hy2⟩
      linarith
    case mid ey iy jy =>
      simp [subdivAdj, gadgetAdj] at hy
      rcases hy with ⟨he, (⟨hi, hj⟩ | ⟨hi, (hj | hj)⟩)⟩
      · subst he
        left
        have hiy: iy = ⟨↑i' + 1, by exact hi''⟩ := by
         exact Fin.eq_mk_iff_val_eq.mpr (Eq.symm hi)
        rw [hiy]
        simp
        assumption
      · subst he
        simp
        right; left
        constructor
        · exact Fin.eq_of_val_eq (Eq.symm hi)
        · exact Fin.eq_of_val_eq hj
      · subst he
        simp
        right; right
        constructor
        · exact Fin.eq_of_val_eq (Eq.symm hi)
        · exact Fin.eq_of_val_eq hj

lemma gadget_vertex_degree_is_3
 (LG : LabeledSimpleGraph V k)
 (x : SubdivVertex V LG)
 (hx : ∃ e : LG.G.edgeSet, origin x = Sum.inr e)
 :   ∃ a b c,
    a ∈ (expandGraph LG).neighborSet x ∧
    b ∈ (expandGraph LG).neighborSet x ∧
    c ∈ (expandGraph LG).neighborSet x ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ y, y ∈ (expandGraph LG).neighborSet x → y = a ∨ y = b ∨ y = c := by
  apply origin_full_exists_of_origin at hx
  rcases hx with ⟨e, i, j, h⟩

  let x' := x
  cases x
  case old v =>
    contradiction
  case mid e' i' j' =>

    match j' with
    | 0 =>
        let x' := mid e' i' 0
        let hx' : x' = mid e' i' 0 := rfl
        exact gadget_vertex_degree_is_3_0 LG x' e' i' hx'
    | 1 =>
        let x' := mid e' i' 1
        let hx' : x' = mid e' i' 1 := rfl
        exact gadget_vertex_degree_is_3_1 LG x' e' i' hx'
    | 2 =>
        let x' := mid e' i' 2
        let hx' : x' = mid e' i' 2 := rfl
        exact gadget_vertex_degree_is_3_2 LG x' e' i' hx'
    | 3 =>
        let x' := mid e' i' 3
        let hx' : x' = mid e' i' 3 := rfl
        exact gadget_vertex_degree_is_3_3 LG x' e' i' hx'
    | 4 =>
        let x' := mid e' i' 4
        let hx' : x' = mid e' i' 4 := rfl
        exact gadget_vertex_degree_is_3_4 LG x' e' i' hx'
    | 5 =>
        let x' := mid e' i' 5
        let hx' : x' = mid e' i' 5 := rfl
        exact gadget_vertex_degree_is_3_5 LG x' e' i' hx'

end SubdivVertex
