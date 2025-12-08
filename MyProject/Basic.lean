import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Init.Prelude
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith

universe u

structure LabeledSimpleGraph (V : Type u) (k : ℕ) where
  (G : SimpleGraph V)
  (label : G.edgeSet → Fin k)
  (connected : G.Connected)

namespace LabeledSimpleGraph

variable {V : Type u} {k : ℕ} (LG : LabeledSimpleGraph V k)

def edgeLabel {u v : V} (h : LG.G.Adj u v) : Fin k :=
  LG.label ⟨Sym2.mk (u, v),
    by
      -- show that `{u,v}` is an element of the edgeSet
      classical
      have : LG.G.Adj u v := h
      exact LG.G.mem_edgeSet.mpr this⟩


noncomputable def edgeDistance (LG : LabeledSimpleGraph V k) (u w v : V) : ℕ∞ :=
  (min (LG.G.dist u v) (LG.G.dist w v)) + 1

noncomputable def RBall (v : V) (r : ℕ∞) : SimpleGraph.Subgraph LG.G :=
{
  verts := { x | LG.G.dist v x ≤ r }

  Adj := fun u w =>
    LG.G.Adj u w ∧ LG.edgeDistance u w v ≤ r,

  symm := by
    intro u w h
    rcases h with ⟨huw, hdist⟩
    have : LG.G.Adj w u := LG.G.symm huw
    -- edgeDistance is symmetric in u,w so:
    have hdist' : LG.edgeDistance w u v = LG.edgeDistance u w v := by
      classical
      simp [LabeledSimpleGraph.edgeDistance, min_comm]

    exact ⟨this, by simpa [hdist'] using hdist⟩,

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
      have hr1: r = 0 := by exact ENat.lt_one_iff_eq_zero.mp hr
      by_contra hc
      simp [LabeledSimpleGraph.edgeDistance] at hdist
      rw [hr1] at hdist
      let m := min (LG.G.dist u v) (LG.G.dist w v)
      have hm: m ≥ 0 := by exact Nat.zero_le m
      have hm1: m + 1 ≤ 0 := by exact ENat.coe_le_coe.mp hdist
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


inductive SubdivVertex (V : Type u) (LG : LabeledSimpleGraph V k) where
  | old : V → SubdivVertex V LG
  | mid : (e : LG.G.edgeSet) → Fin (LG.label e) → Nat → SubdivVertex V LG
deriving DecidableEq

namespace SubdivVertex

variable {V : Type u} {LG : LabeledSimpleGraph V k}


def gadgetAdj (a b : Nat) : Bool :=
  (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 2 ∧ (b = 1 ∨ b = 4))
  ∨ (a = 3 ∧ (b = 1 ∨ b = 4)) ∨ (a = 5 ∧ (b = 3 ∨ b = 4))

def subdivAdj : SubdivVertex V LG → SubdivVertex V LG → Prop
| old _, old _ => False

| old v, mid e i j =>
  let (a, b) := e.val.out
  let l :=  LG.label e
  (j = 0 ∧ i.val = 0 ∧ v = a) ∨ (j = 5 ∧ i.val + 1 = l ∧ v = b)

| mid e i j, old v => subdivAdj (old v) (mid e i j)

| mid e i j, mid e' i' j' =>
  (e = e' ∧ ((i.val + 1 = i'.val ∧ j = 5 ∧ j' = 0) ∨ (i.val = i'.val + 1 ∧ j = 0 ∧ j' = 5) ∨
  (i.val = i'.val ∧ (gadgetAdj j j' ∨ gadgetAdj j' j))))


def SubdivideGraph : SimpleGraph (SubdivVertex V LG) :=
{ Adj := subdivAdj,
  symm := by
    intro x y
    -- short proof by case analysis and use of `adj` definition
    cases x
    · cases y
      · simp [subdivAdj]
      · simp [subdivAdj]
    · cases y
      · simp [subdivAdj]
      · simp [subdivAdj, gadgetAdj]
        intro h h1
        constructor
        · tauto
        · cases h1 with
          | inl h2 =>
            rcases h2 with ⟨hp, hq⟩
            right
            left
            tauto
          | inr h1 =>
              cases h1 with
              | inl h2 =>
                left
                tauto
              | inr h2 =>
                right
                right
                rcases h2 with ⟨hp, hq⟩
                constructor
                · tauto
                · cases hq with
                  | inl hq1 =>
                    right
                    tauto
                  | inr hq2 =>
                    left
                    tauto,
  loopless := by
    intro x
    -- `adj x x` is always false by inspection of the cases above
    cases x
    · simp [subdivAdj]
    simp [subdivAdj]
    simp [gadgetAdj]
    constructor
    · intro h
      constructor <;> linarith
    · constructor
      · intro h
        constructor <;> linarith
      · constructor
        · intro h
          constructor <;> linarith
        · intro h
          constructor <;> linarith

}



end SubdivVertex





end LabeledSimpleGraph



-- variable (V : Type) (E : Type) (G : SimpleGraph V E)
-- variable (V' : Type) (E' : Type) (G' : SimpleGraph V' E')

-- structure EdgeLabeling (V : Type) (E : Type) (Γ : E → Type) where
--   graph : Graph V E
--   labeling :  (e : E) → Γ e

-- def Path (G : Graph V E) (v w : V) :=
--   {p : List V // p.head? = some v ∧ p.getLast? = some w ∧
--                   ∀ i, (hi : i.succ < p.length) →
--                   G.Adj (p.get ⟨i, by exact Nat.lt_of_succ_lt hi⟩)
-- (p.get ⟨i.succ, by assumption⟩)}

-- def IsPath {V E : Type} (G : Graph V E) (p : List V) (v w : V) : Prop :=
--   p.length > 0 ∧
--   p.head? = v ∧
--   p.getLast? = w ∧
--   ∀ i, (hi : i.succ < p.length) →
--                   G.Adj (p.get ⟨i, by exact Nat.lt_of_succ_lt hi⟩)
-- (p.get ⟨i.succ, by assumption⟩)

-- def pathLength {V : Type} (p : List V) : Nat :=
--   p.length - 1

-- noncomputable
-- def distance {V E : Type} [DecidableEq V]
--     (G : Graph V E) (v w : V) : Nat :=
--   if h : v = w then
--     0
--   else
--     -- set of lengths of paths from v to w
--     let lengths := {n : Nat | ∃ p, IsPath G p v w ∧ pathLength p = n}
--     -- pick the minimal one using Nat.find
--     Nat.find (by
--       -- need to prove lengths is nonempty
--       -- here we assume there is at least one path; otherwise distance is undefined
--       sorry
--     )

-- noncomputable def edist (u v : V) : ℕ∞ :=
--   ⨅ w : G.Walk u v, w.length
