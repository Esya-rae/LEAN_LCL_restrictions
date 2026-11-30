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

set_option linter.style.header false
set_option linter.style.emptyLine false


universe u

structure LabeledSimpleGraph (V : Type u) (k : ℕ) where
  (G : SimpleGraph V)
  (label : G.edgeSet → Fin k)
  (connected : G.Connected)
  (hlabel:  ∀ e : G.edgeSet, 1 ≤ (label e).val)

namespace LabeledSimpleGraph

variable {V : Type u} {k : ℕ} (LG : LabeledSimpleGraph V k)

lemma dist_adj_leq_add_1_LGG
 (LG : LabeledSimpleGraph V k)
 (v w u : V)
 (hadjwu : LG.G.Adj w u)
 : LG.G.dist v u ≤ LG.G.dist v w + 1 := by
  set E := LG.G
  by_cases hvw : E.Reachable v w
  · -- Case 1: v and w are reachable
    have hwu : E.Reachable w u := hadjwu.reachable
    have hvu : E.Reachable v u := hvw.trans hwu
    -- Use reachability to apply dist_triangle / dist_le_succ_of_adj
    let hwalk : E.Walk w u := (SimpleGraph.Walk.cons hadjwu SimpleGraph.Walk.nil)
    have h: E.dist w u ≤ hwalk.length := by exact SimpleGraph.dist_le hwalk
    have h1: hwalk.length = 1 := by simp [hwalk]
    have h2: E.dist w u ≤ 1 := by simp_all
    calc E.dist v u
      _ ≤ E.dist v w + E.dist w u := by exact SimpleGraph.Reachable.dist_triangle_left hvw u
      _ ≤ E.dist v w + 1         := by gcongr -- NICE?
  · -- Case 2: v and w are NOT reachable
    have hvu : ¬ E.Reachable v u := by
      intro hvu
      have huw : E.Reachable u w := hadjwu.symm.reachable
      exact hvw (hvu.trans huw)
    -- Unreachable distances evaluate to 0
    rw [E.dist_eq_zero_of_not_reachable hvw]
    rw [E.dist_eq_zero_of_not_reachable hvu]
    omega

def edgeLabel {u v : V} (h : LG.G.Adj u v) : Fin k :=
  LG.label ⟨s(u, v),
    by
      -- show that `{u,v}` is an element of the edgeSet
      classical
      have : LG.G.Adj u v := h
      exact LG.G.mem_edgeSet.mpr this⟩

lemma zero_le_edgelabel
 (LG : LabeledSimpleGraph V k)
 (e : LG.G.edgeSet)
 : 0 < (LG.label e).val:= by
  have h1: 1 <= (LG.label e).val := by exact LG.hlabel e
  exact h1


noncomputable def edgeDistance (LG : LabeledSimpleGraph V k) (u w v : V) : ℕ∞ :=
  (min (LG.G.dist u v) (LG.G.dist w v)) + 1

/--This is about dist-/
lemma dist_to_inc_edge_one
 (LG : LabeledSimpleGraph V k)
 (v : V)
 (e : LG.G.edgeSet)
 (hinc : v ∈ e.val)
 : LG.edgeDistance (Quot.out e.val).1 (Quot.out e.val).2 v = 1 := by
  simp [edgeDistance]
  set e_pair := e.val.out with hee
  rcases e_pair with ⟨v1, v2⟩
  have hmem : v = v1 ∨ v = v2 := by
    have he : (↑e : Sym2 V) = Sym2.mk v1 v2 := by
      simpa [← hee] using (Quot.out_eq (↑e : Sym2 V)).symm
    rw [he] at hinc
    simpa using hinc
  cases hmem with
  | inl hv1 =>
      simp_all
  | inr hv2 =>
      simp_all

lemma edge_dist_dif_leq_one
 (LG : LabeledSimpleGraph V k) -- The
 (u w v : V)-- vertices
 (hadj : LG.G.Adj u w)
 : LG.G.dist u v ≤ LG.G.dist w v + 1 := by
  have huw : LG.G.dist u w = 1 := by exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have ht: LG.G.Connected → LG.G.dist u v ≤ LG.G.dist u w + LG.G.dist w v := by
        exact fun a ↦ SimpleGraph.Connected.dist_triangle a
  have hc: LG.G.Connected := by exact LG.connected
  apply ht at hc
  linarith

noncomputable def RBall (v : V) (r : ℕ∞) : SimpleGraph.Subgraph LG.G :=
{
  verts := { x | LG.G.dist v x ≤ r }

  Adj := fun u w =>
    LG.G.Adj u w ∧ LG.edgeDistance u w v ≤ r,

  symm := by
    constructor
    intro u w h
    rcases h with ⟨huw, hdist⟩
    have : LG.G.Adj w u := by symm; exact huw -- LG.G.symm.symm u w huw
    have hdist' : LG.edgeDistance w u v = LG.edgeDistance u w v := by
      classical
      simp [LabeledSimpleGraph.edgeDistance, min_comm]
    exact ⟨this, by simpa [hdist'] using hdist⟩

  adj_sub := by
    intro v_1 v h
    rcases h with ⟨hadj, hdist⟩
    exact hadj

  edge_vert := by
    intro u w h
    rcases h with ⟨hadj, hdist⟩
    by_cases hr: r ≥ 1
    · simp [LabeledSimpleGraph.edgeDistance] at hdist
      simp
      have ht: LG.G.Connected → LG.G.dist v u ≤ LG.G.dist v w + LG.G.dist w u := by
        exact fun a ↦ SimpleGraph.Connected.dist_triangle a
      have hc: LG.G.Connected := by exact LG.connected
      apply ht at hc
      have htt: LG.G.Adj w u:= by exact id (SimpleGraph.adj_symm LG.G hadj)
      rw [←SimpleGraph.dist_eq_one_iff_adj] at htt
      rw [htt] at hc
      have hd: LG.G.dist v u  - 1≤ LG.G.dist v w := by exact Nat.sub_le_of_le_add hc
      have huv: LG.G.dist u v  = LG.G.dist v u := by exact SimpleGraph.dist_comm
      have hwv: LG.G.dist w v  = LG.G.dist v w := by exact SimpleGraph.dist_comm
      rw [←huv]
      rw [hwv] at hdist
      have hg: min (LG.G.dist u v) (LG.G.dist v u - 1) ≤  min (LG.G.dist u v) (LG.G.dist v w):= by
        exact inf_le_inf_left (LG.G.dist u v) hd
      have hh: ↑(min (LG.G.dist u v) (LG.G.dist v w)) + 1 - 1 ≤ r - 1 := by
        exact tsub_le_tsub_right hdist 1
      have hi: ↑(min (LG.G.dist u v) (LG.G.dist v w)) ≤ r - 1 := by exact hh
      have hj: min (LG.G.dist u v) (LG.G.dist v u - 1) ≤ r - 1 := by
        exact le_trans (Nat.cast_le.2 hg) hi
      rw [←huv] at hj
      have hk: min (LG.G.dist u v) (LG.G.dist u v - 1) = LG.G.dist u v - 1 := by
        exact min_eq_right (Nat.sub_le (LG.G.dist u v) 1)
      rw [hk] at hj
      have hl: ↑(LG.G.dist u v) - 1 ≤ r - 1 := by exact hj
      simp at hl
      have hm: r - 1 + 1 = r := by refine tsub_add_cancel_of_le (hr)
      exact le_of_le_of_eq hl hm
    · simp at hr
      by_contra hc
      simp [LabeledSimpleGraph.edgeDistance] at hdist
      rw [hr] at hdist
      let m := min (LG.G.dist u v) (LG.G.dist w v)
      have hm: m ≥ 0 := by exact Nat.zero_le m
      have hm1: m + 1 ≤ 0 := by exact ENat.natCast_le_natCast.mp hdist
      contradiction
}


def LabelingCorrectInRBall (LG : LabeledSimpleGraph V k) (v : V) (r : ℕ∞) : Prop :=
  let G_ball := LG.RBall v r
  ∀ u₁ w₁ u₂ w₂ : V,
    (h₁ : G_ball.Adj u₁ w₁) →
    (h₂ : G_ball.Adj u₂ w₂) →
    LG.edgeLabel (h₁.1) = LG.edgeLabel (h₂.1) →
    Sym2.mk (u₁, w₁) = Sym2.mk (u₂, w₂)


def LabelingCorrectInR (LG : LabeledSimpleGraph V k) (r : ℕ∞) : Prop :=
  ∀ v : V,
    LabelingCorrectInRBall LG v r


end LabeledSimpleGraph
