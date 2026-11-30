import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Init.Prelude
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Order.MinMax

import MyProject.Defs
import MyProject.Subdiv_defs
import MyProject.Induced_graph
import MyProject.Gadget_degree
set_option linter.style.header false
set_option linter.style.emptyLine false
--set_option linter.style.emptyLine false
universe u

open LabeledSimpleGraph
namespace SubdivVertex
variable {V : Type u} {k : ℕ} (LG : LabeledSimpleGraph V k)

variable {m : ℕ}

/--This is about labelling-/

def labelling_is_dist_2_colouring (LG : LabeledSimpleGraph V k) (l : SubdivVertex V LG → Fin m) :
 Prop :=
  let E := expandGraph LG
  ∀ v u: SubdivVertex V LG,
    (h₁ : E.dist v u ≤ 2) →
    (h₂ : v ≠ u) →
    l v ≠ l u

def labelling_of_neighbours
 (LG : LabeledSimpleGraph V k) (l : SubdivVertex V LG → Fin m) (v : SubdivVertex V LG) :
  Set (Fin m) :=
  let E := expandGraph LG
  (E.neighborSet v).image l


def labelling_is_edge_consistent_in_gball
 (LG : LabeledSimpleGraph V k) (l : SubdivVertex V LG → Fin m) (v : SubdivVertex V LG) (r : ℕ∞) :
 Prop :=
  let Gb := GRBall LG v r
  ∀ u w : Gb.verts,
    l u = l w →
    labelling_of_neighbours LG l u = labelling_of_neighbours LG l w


def labelling_is_edge_consistent
 (LG : LabeledSimpleGraph V k) (l : SubdivVertex V LG → Fin m) (r : ℕ∞) :
 Prop :=
  ∀ v : SubdivVertex V LG,
    labelling_is_edge_consistent_in_gball LG l v r


lemma exist_neighbor_with_same_label
 (LG : LabeledSimpleGraph V k)
 (l : SubdivVertex V LG → Fin k)
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hl2 : labelling_is_edge_consistent LG l r)
 (u1 : (GRBall LG v r).verts) -- first potential vertex
 (u2 : (GRBall LG v r).verts) -- second potential vertex
 (w1 : SubdivVertex V LG)
 (hadjwu1 : (GRBall LG v r).Adj u1 w1)
 (hleq : l u1 = l u2)
 : ∃ w2 : SubdivVertex V LG, (expandGraph LG).Adj u2 w2 ∧ l w1 = l w2 := by

  apply hl2 at hleq
  simp [labelling_of_neighbours] at hleq

  have hu1: w1 ∈ ((expandGraph LG).neighborSet u1) := by
    simp
    exact SimpleGraph.Subgraph.Adj.adj_sub hadjwu1

  have hlu2: l w1 ∈ l '' (expandGraph LG).neighborSet u2 := by
    rw [←hleq]
    exact Set.mem_image_of_mem l hu1

  rcases hlu2 with ⟨w2, hw2, h2⟩
  simp at hw2

  use w2
  constructor
  · assumption
  · exact Eq.symm h2

lemma two_outer_disconnected -- Lemma 5.2
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (hl1 : labelling_is_dist_2_colouring LG l) -- labelling is a dist 2 colouring
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r) -- radius bigger than 1 (I unfortunately need to make this assumption)
 (hl2 : labelling_is_edge_consistent LG l r) -- labelling is edge consistent
 (u1 : (GRBall LG v r).verts) -- first potential vertex
 (u2 : (GRBall LG v r).verts) -- second potential vertex
 (hv : ∃ v' : V, origin v = Sum.inl v') -- v is an original vertex
 (hadj : (GRBall LG v r).Adj u1 u2) -- u1 and u2 are adjacent
 (hlu1 : l u1 ∈ labelling_of_neighbours LG l v) -- label of u1 belongs to colours of neigbours of v
 : l u2 ∉ labelling_of_neighbours LG l v := by

  let E := expandGraph LG
  let GRB := GRBall LG v r
  by_contra hlu2
  --Tim said it should be a lemma
  have hdif: l u2 ≠ l u1 := by
    simp [labelling_is_dist_2_colouring] at hl1
    apply hl1
    · apply le_of_eq_of_le
      · apply SimpleGraph.dist_eq_one_iff_adj.mpr
        apply SimpleGraph.Subgraph.Adj.adj_sub'
        symm
        assumption
      · apply NeZero.one_le
    · apply SimpleGraph.Subgraph.Adj.ne (SimpleGraph.Subgraph.adj_symm (GRBall LG v r) hadj)


  have hl22:= hl2
  simp [labelling_is_edge_consistent, labelling_is_edge_consistent_in_gball] at hl2
  specialize hl2 v

  simp [labelling_of_neighbours] at hlu1
  rcases hlu1 with ⟨w1, hw1, h1⟩

  -- Getting w2
  simp [labelling_of_neighbours] at hlu2
  rcases hlu2 with ⟨w2, hw2, h2⟩


  -- Getting w2' (a vertex with label as u2 attached to w1)

  -- Proof that w1 in GRBall
  have hw1ingb: w1 ∈ GRB.verts := by
    simp [GRB]
    exact adj_in_gball LG v r hr w1 hw1
  have hadjgw1v: GRB.Adj w1 v := by
    have hw22: (expandGraph LG).Adj w1 v := by
      have h_sym := SimpleGraph.adj_symm (expandGraph LG) hw1
      exact (SimpleGraph.adj_congr_of_sym2 (expandGraph LG) rfl).mp (id h_sym)
    simp [GRB]
    constructor
    · exact hw22
    · exact in_gball_xdist_correct LG v r hr ⟨w1, hw1ingb⟩

  have hh:= exist_neighbor_with_same_label LG l v r hl22 u1 ⟨w1, hw1ingb⟩ u2.val hadj (symm h1)
  rcases hh with ⟨w2', hw2', h2'⟩

  -- Getting w3
  have hw2'ingb: w2' ∈ GRB.verts := by sorry

  --Prove that w2 is in GRB and indeed adjacent to v
  have hw2ingb: w2 ∈ GRB.verts := by
    simp [GRB]
    exact adj_in_gball LG v r hr w2 hw2

  have hadjgvw2: GRB.Adj w2 v := by
    have hw22: (expandGraph LG).Adj w2 v := by
      have h_sym := SimpleGraph.adj_symm (expandGraph LG) hw2
      exact (SimpleGraph.adj_congr_of_sym2 (expandGraph LG) rfl).mp (id h_sym)
    simp [GRB]
    constructor
    · exact hw22
    · exact in_gball_xdist_correct LG v r hr ⟨w2, hw2ingb⟩


  have hleqw22': l w2 = l w2' := by grind
  have hh :=
    exist_neighbor_with_same_label LG l v r hl22 ⟨w2, hw2ingb⟩ ⟨w2', hw2'ingb⟩ v hadjgvw2 hleqw22'
  rcases hh with ⟨v', hv', hv2'⟩

  have hneqvw3: v ≠ v' := by sorry

  -- cases on location of w3
  by_cases hadj13: GRB.Adj w1 v'
  · have hadj13': E.Adj w1 v' := by exact SimpleGraph.Subgraph.Adj.adj_sub hadj13
    have hhh: E.dist v v' ≤ 2 := by exact dist_leq_2 LG v w1 v' hw1 hadj13'
    simp [labelling_is_dist_2_colouring] at hl1
    apply hl1 at hhh
    apply hhh at hneqvw3
    contradiction

  · have hvingb: v ∈ GRB.verts := by
     simp [GRB, GRBall]
     have hd: xdist LG v v ≤ 1 := by exact xdist_to_self_leq_one LG v
     simp_all
     exact Std.IsPreorder.le_trans (xdist LG v v) 1 r hd hr

    have hv'ingb: v' ∈ GRB.verts := by sorry
    have hgadjvw1 : GRB.Adj v w1 := by exact SimpleGraph.Subgraph.adj_symm GRB hadjgw1v
    have hh :=
    exist_neighbor_with_same_label LG l v r hl22 ⟨v, hvingb⟩ ⟨v', hv'ingb⟩ w1 hgadjvw1 hv2'
    rcases hh with ⟨w1', hw1', h1'⟩
    have hv'g : ∃ e, origin v' = Sum.inr e := by sorry

    apply gadget_vertex_degree_is_3 at hv'g
    rcases hv'g with ⟨a, b, c, hadja, hadjb, hadjc, hneqab, hneqbc, hneqac, hy⟩
    have hw1'': w1' ∈ E.neighborSet v' := by exact hw1'
    apply hy at hw1''
    have hw2'': w2' ∈ E.neighborSet v' := by exact SimpleGraph.adj_symm E hv'
    apply hy at hw2''
    have hneqw1'w2': w1' ≠ w2' := by grind
    have h_exists :
      ∃ w4 : SubdivVertex V LG,
        w4 ∈ E.neighborSet v' ∧
        w4 ≠ w1' ∧ w4 ≠ w2' :=
      by
        rcases hw1'' with h1 | h1 | h1 <;>
        rcases hw2'' with h2 | h2 | h2 <;>
        grind
    rcases h_exists with ⟨w4, hw4, hneqw1'w4, hneqw2'w4⟩
    have hadjw1'w4: E.Adj w1' w4 := by sorry
    · sorry





lemma original_not_in_triangle -- Lemma 5.9
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (hl1 : labelling_is_dist_2_colouring LG l) -- labelling is a dist 2 colouring
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r)
 (hl2 : labelling_is_edge_consistent LG l r) -- labelling is edge consistent
 (u1 : (GRBall LG v r).verts) -- first potential vertex
 (u2 : (GRBall LG v r).verts) -- second potential vertex
 (u3 : (GRBall LG v r).verts) -- third potential vertex
 (hv : ∃ v' : V, origin v = Sum.inl v') -- v is an original vertex
 (hadj12 : (GRBall LG v r).Adj u1 u2) -- u1 and u2 are adjacent
 (hadj13 : (GRBall LG v r).Adj u1 u3) -- u1 and u3 are adjacent
 (hadj23 : (GRBall LG v r).Adj u2 u3) -- u2 and u3 are adjacent
 : l u1 ≠ l v:= by

-- Assume by contradiction that such a 3-tuple exists. Then by 2nd assumption of Theorem 4.10
-- χ(u2) ∈ χ(N (v)) and χ(u3) ∈ χ(N (v)).
-- W.l.o.g assume χ(u2) = χ(w2) and χ(u3) = χ(w3). However, {u2, u3} ∈ E(G) which by 2nd
-- assumption of Theorem 4.10 implies that there exists a vertex u ∈ N (w2) such that χ(u) = χ(w3),
-- which contradicts Lemma 4.11. Thus, this 3-tuple doesn’t exist.
  by_contra h
  have h' := h
  -- have hl:= hl2
  have hl2'' := hl2
  simp [labelling_is_edge_consistent] at hl2''
  specialize hl2'' v
  simp [labelling_is_edge_consistent_in_gball] at hl2''
  have hl2' := hl2''
  specialize hl2' u1
  have hu1': ↑u1 ∈ (GRBall LG v r).verts := by exact (GRBall LG v r).edge_vert hadj12
  apply hl2' at hu1'
  specialize hu1' v
  have hv' := hv
  rcases hv' with ⟨v', hv'⟩
  have hv1: v ∈ (GRBall LG v r).verts := by
    simp [GRBall, xdist, hv']
    -- Here im proving that xdist between v and v is 0
    -- have hdistv: LG.G.dist v' v' = 0 := by exact SimpleGraph.dist_self
    -- exact le_of_eq_of_le (congrArg Nat.cast hdistv) (zero_le r)
  -- Here proving that there is w2 in neighbourhood of v, s.t. the label is equal to u2
  -- Maybe it makes sence to take it out as separate lemma
  apply hu1' at hv1
  apply hv1 at h
  simp [labelling_of_neighbours] at h
  have hnu2: u2.val ∈ ((expandGraph LG).neighborSet u1) := by
    simp
    exact SimpleGraph.Subgraph.Adj.adj_sub' (GRBall LG v r) u1 u2 hadj12
  have hlu2: l u2 ∈ l '' (expandGraph LG).neighborSet v := by
    rw [← h]
    exact Set.mem_image_of_mem l hnu2
  have hnu3: u3.val ∈ ((expandGraph LG).neighborSet u1) := by
    simp
    exact SimpleGraph.Subgraph.Adj.adj_sub' (GRBall LG v r) u1 u3 hadj13
  have hlu3: l u3 ∈ l '' (expandGraph LG).neighborSet v := by
    rw [← h]
    exact Set.mem_image_of_mem l hnu3
  apply two_outer_disconnected LG l hl1 v r hr hl2 u2 u3 hv hadj23 hlu2 hlu3


lemma not_original_in_triangle -- Trivial from the picture (but not for lean)
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (u : SubdivVertex V LG) -- first potential vertex
 (hu : u ∈ (GRBall LG v r).verts) -- first potential vertex
 (hv : ∃ v' : V, origin v = Sum.inl v') -- v is an original vertex
 (humid : ∃ e : LG.G.edgeSet, origin u = Sum.inr e) -- u1 is not original vertex
 : ∃ u1 u2 : (GRBall LG v r).verts,
 (GRBall LG v r).Adj u u1 ∧ (GRBall LG v r).Adj u u2 ∧ (GRBall LG v r).Adj u1 u2:= by

  let GBR := GRBall LG v r

  apply origin_full_exists_of_origin at humid
  rcases humid with ⟨e, i, j, h⟩

  cases u
  case old w =>
    contradiction
  case mid e' i' j' =>
    match j' with
    | 0 =>
        let x' := mid e' i' 0
        have hx' : x' = mid e' i' 0 := rfl
        have hx'': x'.origin = Sum.inr e' := by exact rfl
        have hgbx': x' ∈ (GRBall LG v r).verts:= by exact hu

        let a := mid e' i' 1
        have ha0: a.origin = Sum.inr e' := by exact rfl
        have ha : a ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' a ha0

        let b := mid e' i' 2
        have hb0: b.origin = Sum.inr e' := by exact rfl
        have hb : b ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' b hb0

        use ⟨a, ha⟩, ⟨b, hb⟩
        constructor
        · simp_all [GRBall]
          simp [GRBall] at ha
          constructor
          · subst a
            simp [expandGraph, subdivAdj, gadgetAdj]
          · assumption
        · constructor
          · simp_all [GRBall]
            constructor
            · subst b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · assumption
          · simp_all [GRBall]
            simp [GRBall] at ha
            simp [GRBall] at hb
            constructor
            · subst a b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · constructor
              · assumption
              · assumption
    | 1 =>
        let x' := mid e' i' 1
        have hx' : x' = mid e' i' 1 := rfl
        have hx'': x'.origin = Sum.inr e' := by exact rfl
        have hgbx': x' ∈ (GRBall LG v r).verts:= by exact hu

        let a := mid e' i' 0
        have ha0: a.origin = Sum.inr e' := by exact rfl
        have ha : a ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' a ha0

        let b := mid e' i' 2
        have hb0: b.origin = Sum.inr e' := by exact rfl
        have hb : b ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' b hb0

        use ⟨a, ha⟩, ⟨b, hb⟩
        constructor
        · simp_all [GRBall]
          simp [GRBall] at ha
          constructor
          · subst a
            simp [expandGraph, subdivAdj, gadgetAdj]
          · assumption
        · constructor
          · simp_all [GRBall]
            constructor
            · subst b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · assumption
          · simp_all [GRBall]
            simp [GRBall] at ha
            simp [GRBall] at hb
            constructor
            · subst a b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · constructor
              · assumption
              · assumption
    | 2 =>
        let x' := mid e' i' 2
        have hx' : x' = mid e' i' 2 := rfl
        have hx'': x'.origin = Sum.inr e' := by exact rfl
        have hgbx': x' ∈ (GRBall LG v r).verts:= by exact hu

        let a := mid e' i' 0
        have ha0: a.origin = Sum.inr e' := by exact rfl
        have ha : a ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' a ha0

        let b := mid e' i' 1
        have hb0: b.origin = Sum.inr e' := by exact rfl
        have hb : b ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' b hb0

        use ⟨a, ha⟩, ⟨b, hb⟩
        constructor
        · simp_all [GRBall]
          simp [GRBall] at ha
          constructor
          · subst a
            simp [expandGraph, subdivAdj, gadgetAdj]
          · assumption
        · constructor
          · simp_all [GRBall]
            constructor
            · subst b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · assumption
          · simp_all [GRBall]
            simp [GRBall] at ha
            simp [GRBall] at hb
            constructor
            · subst a b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · constructor
              · assumption
              · assumption
    | 3 =>
        let x' := mid e' i' 3
        have hx' : x' = mid e' i' 3 := rfl
        have hx'': x'.origin = Sum.inr e' := by exact rfl
        have hgbx': x' ∈ (GRBall LG v r).verts:= by exact hu

        let a := mid e' i' 4
        have ha0: a.origin = Sum.inr e' := by exact rfl
        have ha : a ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' a ha0

        let b := mid e' i' 5
        have hb0: b.origin = Sum.inr e' := by exact rfl
        have hb : b ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' b hb0

        use ⟨a, ha⟩, ⟨b, hb⟩
        constructor
        · simp_all [GRBall]
          simp [GRBall] at ha
          constructor
          · subst a
            simp [expandGraph, subdivAdj, gadgetAdj]
          · assumption
        · constructor
          · simp_all [GRBall]
            constructor
            · subst b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · assumption
          · simp_all [GRBall]
            simp [GRBall] at ha
            simp [GRBall] at hb
            constructor
            · subst a b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · constructor
              · assumption
              · assumption
    | 4 =>
        let x' := mid e' i' 4
        have hx' : x' = mid e' i' 4 := rfl
        have hx'': x'.origin = Sum.inr e' := by exact rfl
        have hgbx': x' ∈ (GRBall LG v r).verts:= by exact hu

        let a := mid e' i' 3
        have ha0: a.origin = Sum.inr e' := by exact rfl
        have ha : a ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' a ha0

        let b := mid e' i' 5
        have hb0: b.origin = Sum.inr e' := by exact rfl
        have hb : b ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' b hb0

        use ⟨a, ha⟩, ⟨b, hb⟩
        constructor
        · simp_all [GRBall]
          simp [GRBall] at ha
          constructor
          · subst a
            simp [expandGraph, subdivAdj, gadgetAdj]
          · assumption
        · constructor
          · simp_all [GRBall]
            constructor
            · subst b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · assumption
          · simp_all [GRBall]
            simp [GRBall] at ha
            simp [GRBall] at hb
            constructor
            · subst a b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · constructor
              · assumption
              · assumption
    | 5 =>
        let x' := mid e' i' 5
        have hx' : x' = mid e' i' 5 := rfl
        have hx'': x'.origin = Sum.inr e' := by exact rfl
        have hgbx': x' ∈ (GRBall LG v r).verts:= by exact hu

        let a := mid e' i' 3
        have ha0: a.origin = Sum.inr e' := by exact rfl
        have ha : a ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' a ha0

        let b := mid e' i' 4
        have hb0: b.origin = Sum.inr e' := by exact rfl
        have hb : b ∈ (GRBall LG v r).verts := by
          exact same_edge_in_gball LG v r x' hgbx' e' hx'' b hb0

        use ⟨a, ha⟩, ⟨b, hb⟩
        constructor
        · simp_all [GRBall]
          simp [GRBall] at ha
          constructor
          · subst a
            simp [expandGraph, subdivAdj, gadgetAdj]
          · assumption
        · constructor
          · simp_all [GRBall]
            constructor
            · subst b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · assumption
          · simp_all [GRBall]
            simp [GRBall] at ha
            simp [GRBall] at hb
            constructor
            · subst a b
              simp [expandGraph, subdivAdj, gadgetAdj]
            · constructor
              · assumption
              · assumption



lemma original_is_original -- corollary 5.10
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (hl1 : labelling_is_dist_2_colouring LG l) -- labelling is a dist 2 colouring
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r)
 (hl2 : labelling_is_edge_consistent LG l r) -- labelling is edge consistent
 (u : (GRBall LG v r).verts) -- first potential vertex
 (hu : ∃ e : LG.G.edgeSet, origin u = Sum.inr e) -- first potential vertex
 (hv : ∃ v' : V, origin v = Sum.inl v') -- v is an original vertex
 : l u ≠ l v:= by

  have h: ∃ u1 u2 : (GRBall LG v r).verts,
  (GRBall LG v r).Adj u u1 ∧ (GRBall LG v r).Adj u u2 ∧ (GRBall LG v r).Adj u1 u2 := by
    apply not_original_in_triangle LG v r u.val u.property hv hu
  rcases h with ⟨u1, u2, hadj1, hadj2, hadj12⟩

  apply original_not_in_triangle LG l hl1 v r hr hl2 u u1 u2 hv hadj1 hadj2 hadj12


lemma other_is_other -- corollary 5.10.2
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (hl1 : labelling_is_dist_2_colouring LG l) -- labelling is a dist 2 colouring
 (u : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r)
 (hl2 : labelling_is_edge_consistent LG l r) -- labelling is edge consistent
 (v : SubdivVertex V LG) -- first potential vertex
 (hv1 : v ∈ (GRBall LG u r).verts) -- v in GRB
 (hv2 : ∃ v' : V, origin v = Sum.inl v') -- v is original
 (hu : ∃ e : LG.G.edgeSet, origin u = Sum.inr e) -- u is an other vertex
 : l u ≠ l v:= by

  have hu': u ∈ (GRBall LG v r).verts := by
    apply gneighbourhood_symmetric LG u r v at hv1
    assumption

  have h: ∃ u1 u2 : (GRBall LG v r).verts,
  (GRBall LG v r).Adj u u1 ∧ (GRBall LG v r).Adj u u2 ∧ (GRBall LG v r).Adj u1 u2 := by
    apply not_original_in_triangle LG v r u hu' hv2 hu
  rcases h with ⟨u1, u2, hadj1, hadj2, hadj12⟩

  apply original_not_in_triangle LG l hl1 v r hr hl2 ⟨u, hu'⟩ u1 u2 hv2 hadj1 hadj2 hadj12


lemma outer_is_outer -- corollary 5.11
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (hl1 : labelling_is_dist_2_colouring LG l) -- labelling is a dist 2 colouring
 (v : SubdivVertex V LG) -- center vertex
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r)
 (hl2 : labelling_is_edge_consistent LG l r) -- labelling is edge consistent
 (hv : ∃ v' : V, origin v = Sum.inl v')
 (w : SubdivVertex V LG)
 (hw : ∃ e : LG.G.edgeSet, origin w = Sum.inr e)
 (hadjvw : (expandGraph LG).Adj v w)
 (u : SubdivVertex V LG) -- potentiall inner vertex
 (huingb: u ∈ (GRBall LG v r).verts) -- potentiall inner vertex
 (hu : ∃ e : LG.G.edgeSet, origin u = Sum.inr e)
 (hu' :¬(is_outer LG u))
 : l u ≠ l w:= by
 have hgbadjvw: (GRBall LG w r).Adj w v := by
   simp [GRBall]
   constructor
   · exact SimpleGraph.adj_symm (expandGraph LG) hadjvw
   · constructor
     · have hwg: w ∈ (GRBall LG w r).verts := by
         exact centre_in_gball LG w r hr hw
       simp [GRBall] at hwg
       exact hwg
     ·  have hadjwv : (expandGraph LG).Adj w v := by
          exact SimpleGraph.adj_symm (expandGraph LG) hadjvw
        have ht: xdist LG w v = 1 := by apply adj_xdist_eq_one LG w v hadjwv
        rw [ht]
        exact hr

 have huingbw: u ∈ (GRBall LG w r).verts := by
   apply outer_inc_grball_of_origin LG v r hv w hw hadjvw u huingb hu


 by_contra h
 have h1: ∃ w2 : SubdivVertex V LG, (expandGraph LG).Adj u w2 ∧ l v = l w2 := by
   exact exist_neighbor_with_same_label LG l w r hl2
    ⟨w, centre_in_gball LG w r hr hw⟩ ⟨u, huingbw⟩ v hgbadjvw (symm h)

 rcases h1 with ⟨u1, ⟨hu1, hu1'⟩⟩
 simp [is_outer] at hu'
 specialize hu' u1
 have hu1'': (expandGraph LG).Adj u1 u := by exact SimpleGraph.adj_symm (expandGraph LG) hu1
 apply hu' at hu1''
 cases u1
 case old u1' =>
   specialize hu1'' u1'
   contradiction
 case mid e' i' j' =>
   have huu: ∃ e, (mid e' i' j').origin = Sum.inr e := by exact Sum.isRight_iff.mp rfl
   have huu': l (mid e' i' j') = l v := by exact Eq.symm hu1'

   have hgv: v ∈ (GRBall LG w r).verts := by
      exact (GRBall LG w r).edge_vert (id (SimpleGraph.Subgraph.adj_symm (GRBall LG w r) hgbadjvw))


   have hu1': (expandGraph LG).Adj (mid e' i' j') u  := by
      exact
       (SimpleGraph.adj_congr_of_sym2 (expandGraph LG) rfl).mp
       ((SimpleGraph.adj_symm (expandGraph LG) hu1))
   have huo': (mid e' i' j').origin = Sum.inr e' := by exact (Sum.getRight_eq_iff rfl).mp rfl
   have huo: u.origin = Sum.inr e' := by
     apply other_adj_same_edge LG  (mid e' i' j') e' huo' u hu hu1'


   have ht: mid e' i' j' ∈ (GRBall LG v r).verts := by
     apply same_edge_in_gball LG v r u huingb e' huo (mid e' i' j') huo'


   apply original_is_original LG l hl1 v r hr hl2 ⟨mid e' i' j', ht⟩ huu hv huu'

-- def ExpandedEdge (LG : LabeledSimpleGraph V k) (e : LG.G.edgeSet) :
-- SimpleGraph.Subgraph (expandGraph LG) :=
-- { verts := { x : SubdivVertex V LG |
--    x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)},

--   Adj := fun u w =>
--     (expandGraph LG).Adj u w ∧
--      u ∈ { x : SubdivVertex V LG |
--         x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)}
--      ∧ w ∈ { x : SubdivVertex V LG |
--         x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)},

--   symm := by
--     intro u w h
--     simp_all
--     rcases h with ⟨h1, hu, hw⟩
--     exact
--       (SimpleGraph.adj_congr_of_sym2 (expandGraph LG) rfl).mp
--         (id (SimpleGraph.adj_symm (expandGraph LG) h1))


--   adj_sub := by
--     intro u w h
--     rcases h with ⟨h1, hu, hw⟩
--     assumption

--   edge_vert := by
--     intro u w h
--     rcases h with ⟨hadj, hu, hw⟩
--     assumption


-- }




lemma inner_dist_g2_original_dist_dif_g2
 (LG : LabeledSimpleGraph V k) -- The graph
 (e : LG.G.edgeSet)
 (v : SubdivVertex V LG) -- center vertex
 (heEv : v ∈ { x : SubdivVertex V LG |
  x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)})
 (hv : ∃ v' : V, origin v = Sum.inl v' ∧ v' ∈ e.val)
 (w : SubdivVertex V LG)
 (heEw : w ∈ { x : SubdivVertex V LG |
  x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)})
 (hw : origin w = Sum.inr e)
 (u : SubdivVertex V LG) -- potentiall inner vertex
 (heEu : u ∈ { x : SubdivVertex V LG |
  x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)})
 (hu : origin u = Sum.inr e)
 (hdist : ((expandGraph LG).induce { x : SubdivVertex V LG |
    x.origin = Sum.inr e ∨
    (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)}).dist ⟨w, heEw⟩ ⟨u, heEu⟩ > 2)
 : 2 < |(((expandGraph LG).induce { x : SubdivVertex V LG | x.origin = Sum.inr e ∨
    (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)}).dist ⟨v, heEv⟩ ⟨w, heEw⟩: ℤ)
    - ((expandGraph LG).induce { x : SubdivVertex V LG | x.origin = Sum.inr e ∨
    (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)}).dist ⟨v, heEv⟩ ⟨w, heEw⟩| := by
  sorry


def X_sub (e : LG.G.edgeSet) : Set (SubdivVertex V LG) :=
    { x | x.origin = Sum.inr e ∨ ∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val }

-- @[simp]
-- theorem length_induce
--  {V : Type u} {G : SimpleGraph V}
--  (s : Set V) {u v : V} (w : G.Walk u v)
--  (hw : ∀ x ∈ w.support, x ∈ s)
--  : (w.induce s hw).length = w.length := by
--   induction w <;> simp [*]

-- lemma adj_induce_eq_sp
--   (X : Set V)
--   (H : SimpleGraph X)
--   (G : SimpleGraph V)
--   (h : G = H.spanningCoe (s := X))
--   (v w : V)
--   (hv : v ∈ X)
--   (hw : w ∈ X)
--   : H.Adj ⟨v, hv⟩ ⟨w, hw⟩ = G.Adj v w := by
--   subst G
--   simp [SimpleGraph.spanningCoe]
--   tauto

-- lemma adj_span_in
--   (X : Set V)
--   (H : SimpleGraph X)
--   (G : SimpleGraph V)
--   (h : G = H.spanningCoe (s := X))
--   (v w : V)
--   (hadj : G.Adj v w)
--   : v ∈ X ∧ w ∈ X := by
--   sorry


-- lemma edist_induce_eq_sp
--   (X : Set V)
--   (H : SimpleGraph X)
--   (G : SimpleGraph V)
--   (h : G = H.spanningCoe (s := X))
--   (v w : V)
--   (hv : v ∈ X)
--   (hw : w ∈ X)
--   : H.edist ⟨v, hv⟩ ⟨w, hw⟩ = G.edist v w := by
--   by_cases hr: G.Reachable v w
--   · -- Prove that if v w are reachable in G, then the edist in H is the same as in G
--     -- G contains all the edges in H and no more edges
--     -- So every walk in G is a walk in H
--     -- Because Adjacency us preserved
--     have hH: ∃ (p : G.Walk v w), ↑p.length = G.edist v w := by
--       exact SimpleGraph.Reachable.exists_walk_length_eq_edist hr
--     rcases hH with ⟨p, hp⟩
--     -- prove that all nodes of the walk p are in X
--     -- prove that walk p is a walk in H
--     let pv := p.support
--     have hh: ∀ x ∈ p.support, x ∈ X := by
--       sorry
--     let ph := p.induce X hh
--     have ha : SimpleGraph.induce X G = H := by
--       rw [h]
--       exact SimpleGraph.induce_spanningCoe
--     have hhh : H.edist ⟨v, hv⟩ ⟨w, hw⟩ ≤ ph.length := by
--       rw [←ha]
--       exact SimpleGraph.Walk.edist_le ph
--     have hpp: p.length = ph.length := by exact Eq.symm (length_induce X p hh)
--     rw [←hpp, hp] at hhh
--     have h2: G.edist v w ≤ H.edist ⟨v, hv⟩ ⟨w, hw⟩ := by sorry
--     grind
--   · sorry


-- lemma edist_induce_eq_sp_2
--   (G: SimpleGraph V)
--   (X: Set V)
--   {eE eE_sp}
--   (heE: eE = SimpleGraph.induce X G)
--   (heE_sp: eE_sp = eE.spanningCoe)
--   (v w : V)
--   (hv: v ∈ X)
--   (hw: w ∈ X)
--   : eE.edist ⟨v, hv⟩ ⟨w, hw⟩ = eE_sp.edist v w := by
--   -- Induced graph is a subgraph of the original graph on Set X
--   -- Spanning Coe is subgraph that contains only the edges of eE
--   simp [SimpleGraph.edist, ]
--   sorry



lemma same_edge_unique_label_inner -- lemma 5.12
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (hl1 : labelling_is_dist_2_colouring LG l) -- labelling is a dist 2 colouring
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r)
 (hl2 : labelling_is_edge_consistent LG l r) -- labelling is edge consistent
 (e : LG.G.edgeSet)
 (w : SubdivVertex V LG)
 (hw : origin w = Sum.inr e)
 (hwi: ¬is_outer LG w)
 (u : SubdivVertex V LG) -- potentiall inner vertex
 (hu : origin u = Sum.inr e)
 (hui: ¬is_outer LG u)
 (hneq: w ≠ u)
 : l w ≠ l u:= by
  by_contra h
  set e_pair := e.val.out with hee
  rcases e_pair with ⟨v1, v2⟩

  let v : SubdivVertex V LG := SubdivVertex.old v1
  have hv : ∃ v', v.origin = Sum.inl v' ∧ v' ∈ e.val := by
    sorry
  let E:= expandGraph LG
  have hE : E = expandGraph LG := by rfl

  let eE := E.induce (X_sub LG e)

  have heEw : w ∈ { x : SubdivVertex V LG |
    x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)} := by
      simp
      left
      exact hw
  have heEu : u ∈ { x : SubdivVertex V LG |
    x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)} := by
      simp
      left
      exact hu
  have heEv : v ∈ { x : SubdivVertex V LG |
    x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)} := by
      simp
      right
      exact hv

  have heE: eE = E.induce { x : SubdivVertex V LG |
    x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)} := by rfl
  by_cases hd: eE.dist ⟨w, heEw⟩ ⟨u, heEu⟩ > 2
  · have hd' := inner_dist_g2_original_dist_dif_g2 LG e v heEv hv w heEw hw u heEu hu hd
    rw [←heE] at hd'
    let P : ℕ → Prop :=
    fun y =>
      ∃ (x : SubdivVertex V LG) (hx : origin x = Sum.inr e)
        (x' : SubdivVertex V LG) (hx' : origin x' = Sum.inr e),
        ¬is_outer LG x ∧
        ¬is_outer LG x' ∧
        x ≠ x' ∧
        max (eE.dist ⟨v, heEv⟩ ⟨x, by grind⟩)
            (eE.dist ⟨v, heEv⟩ ⟨x', by grind⟩) = y ∧
        l x = l x'
    have hnonempty : ∃ y : ℕ, P y := by
      refine ⟨max (eE.dist ⟨v, heEv⟩ ⟨w, by grind⟩)
            (eE.dist ⟨v, heEv⟩ ⟨u, by grind⟩), ?_⟩
      refine ⟨w, hw, u, hu, hwi, hui, hneq, rfl, h⟩
    classical
    let y := Nat.find hnonempty

    have hy : P y := Nat.find_spec hnonempty
    choose x hx x' hx' hx_outer hx'_outer hneq hdist hl using hy
    grind

  · simp at hd
    --maybe fully rewrite just using the fact that distance can be either 0, 1, 2
    -- and that implies issues regardless
    simp [labelling_is_dist_2_colouring] at hl1
    specialize hl1 w u
    let eE_sp : SimpleGraph (SubdivVertex V LG) := eE.spanningCoe
    have hr: eE_sp.Reachable w u := by sorry
    -- have hle : eE_sp.spanningCoe ≤ eE :=
    --   SimpleGraph.Subgraph.spanningCoe_le
    have hsp: eE.dist ⟨w, heEw⟩ ⟨u, heEu⟩ = eE_sp.dist w u := by
      classical
      have hspe: eE.edist ⟨w, heEw⟩ ⟨u, heEu⟩ = eE_sp.edist w u := by
          simp [SimpleGraph.edist]
          sorry
      sorry

      -- simp [SimpleGraph.dist_eq_edist_toNat]

      -- Clean up coercions
      -- simpa using hdist
    have h_le : eE_sp ≤ E := SimpleGraph.spanningCoe_induce_le E (X_sub LG e)
    have hq := SimpleGraph.Reachable.dist_anti h_le hr
    rw [←hsp] at hq
    have hdd: E.dist w u ≤ 2 := by exact Nat.le_trans hq hd
    rw [←hE] at hl1
    apply hl1 at hdd
    apply hdd at hneq
    contradiction



-- lemma inner_dist_g2_original_dist_dif_g2
--  (LG : LabeledSimpleGraph V k) -- The graph
--  (e : LG.G.edgeSet)
--  (v : SubdivVertex V LG) -- center vertex
--  (heEv : v ∈ (X_sub e))
--  (hv : ∃ v' : V, origin v = Sum.inl v' ∧ v' ∈ e.val)
--  (w : SubdivVertex V LG)
--  (heEw : w ∈ (X_sub e))
--  (hw : origin w = Sum.inr e)
--  (u : SubdivVertex V LG) -- potentiall inner vertex
--  (heEu : u ∈ (X_sub e))
--  (hu : origin u = Sum.inr e)
--  (hdist : ((expandGraph LG).induce (X_sub e)).spanningCoe.dist w u > 2)
--  : 2 < |(((expandGraph LG).induce (X_sub e)).spanningCoe.dist v w: ℤ)
--     - ((expandGraph LG).induce (X_sub e)).spanningCoe.dist v u| := by
--   sorry



-- lemma same_edge_unique_label_inner -- lemma 4.17
--  (LG : LabeledSimpleGraph V k) -- The graph
--  (l : SubdivVertex V LG → Fin k) -- The labelling
--  (hl1 : labelling_is_dist_2_colouring LG l) -- labelling is a dist 2 colouring
--  (r : ℕ∞) -- radius of a gball
--  (hr : 1 ≤ r)
--  (hl2 : labelling_is_edge_consistent LG l r) -- labelling is edge consistent
--  (e : LG.G.edgeSet)
--  (w : SubdivVertex V LG)
--  (hw : origin w = Sum.inr e)
--  (hwi: ¬is_outer LG w)
--  (u : SubdivVertex V LG) -- potentiall inner vertex
--  (hu : origin u = Sum.inr e)
--  (hui: ¬is_outer LG u)
--  (hneq: w ≠ u)
--  : l w ≠ l u:= by
--   by_contra h
--   set e_pair := e.val.out with hee
--   rcases e_pair with ⟨v1, v2⟩

--   let v : SubdivVertex V LG := SubdivVertex.old v1
--   have hv : ∃ v', v.origin = Sum.inl v' ∧ v' ∈ e.val := by
--     sorry

--   let E:= expandGraph LG
--   have hE : E = expandGraph LG := by rfl
--   let eE := E.induce (X_sub e)
--   have heE: eE = E.induce (X_sub e) := by rfl
--   let eE_sp : SimpleGraph (SubdivVertex V LG) := eE.spanningCoe
--   have heE_sp: eE_sp = eE.spanningCoe := by rfl

--   have heEw : w ∈ { x : SubdivVertex V LG |
--     x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)} := by
--       simp
--       left
--       exact hw
--   have heEu : u ∈ { x : SubdivVertex V LG |
--     x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)} := by
--       simp
--       left
--       exact hu
--   have heEv : v ∈ { x : SubdivVertex V LG |
--     x.origin = Sum.inr e ∨  (∃ v' : V, origin x = Sum.inl v' ∧ v' ∈ e.val)} := by
--       simp
--       right
--       exact hv

--   by_cases hd: eE_sp.dist w u > 2
--   · have hd' := inner_dist_g2_original_dist_dif_g2 LG e v heEv hv w heEw hw u heEu hu hd
--     rw [←hE, ←heE, ←heE_sp] at hd'
--     let P : ℕ → Prop :=
--     fun y =>
--       ∃ (x : SubdivVertex V LG) (hx : origin x = Sum.inr e)
--         (x' : SubdivVertex V LG) (hx' : origin x' = Sum.inr e),
--         ¬is_outer LG x ∧
--         ¬is_outer LG x' ∧
--         x ≠ x' ∧
--         max (eE_sp.dist v x)
--             (eE_sp.dist v x') = y ∧
--         l x = l x'
--     have hnonempty : ∃ y : ℕ, P y := by
--       refine ⟨max (eE_sp.dist v w)
--             (eE_sp.dist v u), ?_⟩
--       refine ⟨w, hw, u, hu, hwi, hui, hneq, rfl, h⟩
--     classical
--     let y := Nat.find hnonempty

--     have hy : P y := Nat.find_spec hnonempty
--     choose x hx x' hx' hx_outer hx'_outer hneq hdist hl using hy
--     grind

--   · simp at hd
--     --maybe fully rewrite just using the fact that distance can be either 0, 1, 2
--     -- and that implies issues regardless
--     simp [labelling_is_dist_2_colouring] at hl1
--     specialize hl1 w u
--     let eE_sp : SimpleGraph (SubdivVertex V LG) := eE.spanningCoe
--     have hsp: eE.dist ⟨w, heEw⟩ ⟨u, heEu⟩ = eE_sp.dist w u := by
--       simp [eE_sp, eE]
--       -- simp [SimpleGraph.dist, SimpleGraph.edist]
--       sorry

--     have h_le : eE_sp ≤ E := SimpleGraph.spanningCoe_induce_le E (X_sub e)
--     have hr: eE_sp.Reachable w u := by sorry
--     have hq := SimpleGraph.Reachable.dist_anti h_le hr
--     rw [←hsp] at hq
--     have hdd: E.dist w u ≤ 2 := by exact Nat.le_trans hq hd
--     rw [←hE] at hl1
--     apply hl1 at hdd
--     apply hdd at hneq
--     contradiction

lemma unique_label_outer -- lemma 5.13
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (hl1 : labelling_is_dist_2_colouring LG l) -- labelling is a dist 2 colouring
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r)
 (hl2 : labelling_is_edge_consistent LG l r) -- labelling is edge consistent
 (e : LG.G.edgeSet)
 (v : SubdivVertex V LG)
 (hv : ∃ v' : V, origin v = Sum.inl v')
 (w : SubdivVertex V LG)
 (hw : ∃ e : LG.G.edgeSet, origin w = Sum.inr e)
 (hwi: is_outer LG w)
 (hgbw: w ∈ (GRBall LG v r).verts)
 (w' : SubdivVertex V LG) -- potentiall inner vertex
 (hw' : ∃ e : LG.G.edgeSet, origin w' = Sum.inr e)
 (hui: is_outer LG w')
 (hgbw': w' ∈ (GRBall LG v r).verts)
 (hneq: w ≠ w')
 : l w ≠ l w':= by
  by_contra h
  cases w
  case old w =>
    simp [origin] at hw
  case mid e i j =>
    cases w'
    case old w' =>
      simp [origin] at hw'
    case mid e' i' j' =>
      -- let el := LG.label e
      -- let el' := LG.label e'

      sorry






end SubdivVertex
