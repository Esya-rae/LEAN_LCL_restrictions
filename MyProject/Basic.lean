import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Init.Prelude
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Order.MinMax

set_option linter.flexible false
set_option linter.style.emptyLine false
universe u

structure LabeledSimpleGraph (V : Type u) (k : ℕ) where
  (G : SimpleGraph V)
  (label : G.edgeSet → Fin k)
  (connected : G.Connected)
  (hlabel:  ∀ e : G.edgeSet, 1 ≤ (label e).val)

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
  | mid : (e : LG.G.edgeSet) → Fin (LG.label e).val → Fin 6 → SubdivVertex V LG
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

def expandGraph (LG : LabeledSimpleGraph V k) : SimpleGraph (SubdivVertex V LG) :=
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
    cases x
    · simp [subdivAdj]
    simp [subdivAdj]
    simp [gadgetAdj]
    constructor
    · intro h
      constructor <;> simp [h]
    · constructor
      · intro h
        constructor <;> linarith
      · constructor
        · intro h
          constructor <;> linarith
        · intro h
          constructor <;> linarith

}


def origin (x : SubdivVertex V LG) :
  Sum V LG.G.edgeSet :=
match x with
| SubdivVertex.old v     => Sum.inl v
| SubdivVertex.mid e _i _j  => Sum.inr e

noncomputable def xdist (LG : LabeledSimpleGraph V k) (a b : SubdivVertex V LG) : ℕ∞ :=
  match origin a, origin b with
  | Sum.inl a', Sum.inl b' => LG.G.dist a' b'
  | Sum.inl a', Sum.inr e' =>
    -- Calculate the edgeDistance from vertex 'a' to edge 'e'
    let (u, v) := e'.val.out
    LG.edgeDistance u v a'
  | Sum.inr e', Sum.inl b' =>
    -- Calculate the edgeDistance from edge 'e' to vertex 'b'
    let (u, v) := e'.val.out
    LG.edgeDistance u v b'
  | Sum.inr e1, Sum.inr e2 =>
    -- Calculate the edgeDistance from edge 'e1' to vertex 'e2'
    let (u, v) := e1.val.out
    let (a, b) := e2.val.out
    min (LG.edgeDistance u v a) (LG.edgeDistance u v b)

def GRBall (LG : LabeledSimpleGraph V k) (v : SubdivVertex V LG) (r : ℕ∞) :
SimpleGraph.Subgraph (expandGraph LG) :=
{ verts := { x : SubdivVertex V LG | SubdivVertex.xdist LG v x ≤ r },

  Adj := fun u w =>
    let E := expandGraph LG
    E.Adj u w ∧ max (SubdivVertex.xdist LG v u) (SubdivVertex.xdist LG v w) ≤ r,

  symm := by
    intro u w h
    rcases h with ⟨huw, hdist⟩
    have hwu : (expandGraph LG).Adj w u := (expandGraph LG).symm huw
    constructor
    · exact hwu
    · rw [max_comm] -- max is symmetric here.
      exact hdist

  adj_sub := by
    intro u w h
    rcases h with ⟨huw, hdist⟩
    exact huw,

  edge_vert := by
    intro u w h
    rcases h with ⟨hadj, hdist⟩

    let m := max (xdist LG v u) (xdist LG v w)
    have hm : m ≤ r := by exact hdist
    have h1: xdist LG v u ≤ m := by exact le_max_left (xdist LG v u) (xdist LG v w)
    have h2: xdist LG v u ≤ r := by exact Std.IsPreorder.le_trans (xdist LG v u) m r h1 hdist
    simp
    exact h2

}

variable {m : ℕ}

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

  -- I NEED TO THINK ABOUT THE EDGES - edge consistency is easily checkable by my pn verifier

def labelling_is_edge_consistent
 (LG : LabeledSimpleGraph V k) (l : SubdivVertex V LG → Fin m) (r : ℕ∞) :
 Prop :=

  ∀ v : SubdivVertex V LG,
    labelling_is_edge_consistent_in_gball LG l v r

lemma dist_to_inc_edge_one
 (LG : LabeledSimpleGraph V k)
 (v : V)
 (e : LG.G.edgeSet)
 (hinc : v ∈ e.val)
 : LG.edgeDistance (Quot.out e.val).1 (Quot.out e.val).2 v = 1 := by
 simp [edgeDistance]
 let m := ↑(min (LG.G.dist (Quot.out e.val).1 v) (LG.G.dist (Quot.out e.val).2 v))
 sorry -- This is trivial i just dont want



def origin_full (x : SubdivVertex V LG) :
  Sum V (LG.G.edgeSet × Fin k × Fin 6) :=
match x with
| SubdivVertex.old v     => Sum.inl v
| SubdivVertex.mid e i j  => Sum.inr (e, i.castLE (Nat.le_of_lt (LG.label e).isLt), j)


def origin_inc_v
 (LG : LabeledSimpleGraph V k)
 (v : SubdivVertex V LG)
 (x : SubdivVertex V LG)
 : Prop :=
  ∃ v' : V, ∃ e : LG.G.edgeSet, origin v = Sum.inl v' ∧ origin x = Sum.inr e ∧ v' ∈ e.val

def is_outer
 (LG : LabeledSimpleGraph V k)
 (x : SubdivVertex V LG)
 : Prop :=
  ∃ v : SubdivVertex V LG, ∃ v': V,
  (expandGraph LG).Adj v x ∧ origin v = Sum.inl v'

lemma origin_full_exists_of_origin :
  ∀ (x : SubdivVertex V LG),
    (∃ e : LG.G.edgeSet, origin x = Sum.inr e) →
    ∃ (e : LG.G.edgeSet) (i : Fin (LG.label e).val) (j : Fin 6),
      origin_full x = Sum.inr (e, i.castLE (Nat.le_of_lt (LG.label e).isLt), j) :=
by
  intros x hx
  cases x
  -- case old
  case old v =>
    -- origin x = Sum.inl v, contradicts hx
    simp [origin] at hx
  -- case mid
  case mid e i j =>
    -- origin x = Sum.inr e, which matches hx
    use e, i, j
    simp [origin_full]

lemma zero_le_edgelabel
 (LG : LabeledSimpleGraph V k)
 (e : LG.G.edgeSet)
 : 0 < (LG.label e).val:= by
  have h1: 1 <= (LG.label e).val := by exact LG.hlabel e
  exact h1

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



lemma edge_v_in_gball (LG : LabeledSimpleGraph V k)
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r)
 (w : SubdivVertex V LG)
 : (∃ v' : V, ∃ e : LG.G.edgeSet, origin v = Sum.inl v' ∧ origin w = Sum.inr e ∧ v' ∈ e.val)
  → (w ∈ (GRBall LG v r).verts)
  := by
  rintro ⟨v', e, hv', hw, hinc⟩
  simp [GRBall, xdist]
  rw [hv', hw]
  simp
  have h: LG.edgeDistance (Quot.out e.val).1 (Quot.out e.val).2 v' = 1 := by
    exact dist_to_inc_edge_one LG v' e hinc
  exact le_of_eq_of_le h hr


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

lemma dist_leq_2
 (LG : LabeledSimpleGraph V k)
 (v w u : SubdivVertex V LG)
 (hadjvw : (expandGraph LG).Adj v w)
 (hadjwu : (expandGraph LG).Adj w u)
 : (expandGraph LG).dist v u ≤ 2 := by
  classical
  let E := expandGraph LG

  -- build a walk of length 2 from v to u
  let hwalk : E.Walk v u :=
    SimpleGraph.Walk.cons hadjvw
      (SimpleGraph.Walk.cons hadjwu SimpleGraph.Walk.nil)

  -- distance is bounded by the length of any walk
  have h: E.dist v u ≤ hwalk.length := by exact SimpleGraph.dist_le hwalk
  have h1: hwalk.length = 2 := by simp [hwalk]
  exact le_of_le_of_eq h h1



-- lemma dist_leq_4_in_inc_edge
--  (LG : LabeledSimpleGraph V k) -- The graph
--  (v : SubdivVertex V LG) -- centre of a gball
--  (r : ℕ∞) -- radius of a gball
--  (hr : 1 ≤ r) -- radius bigger than 1 (I unfortunately need to make this assumption)
--  (w : SubdivVertex V LG)
--  (hw : (expandGraph LG).dist v w ≤ 4)
--  (hneq : w ≠ v)
--  (v' : V)
--  (hv' : origin v = Sum.inl v')
--  : ∃ e : LG.G.edgeSet, origin w = Sum.inr e ∧ v' ∈ e.val := by
--   sorry -- Very not trivial and i don't want


lemma two_outer_disconnected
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


  -- Getting w2'
  -- Proof that w1 in GRBall
  have hw1ingb: w1 ∈ GRB.verts := by sorry
  have hh:= exist_neighbor_with_same_label LG l v r hl22 u1 ⟨w1, hw1ingb⟩ u2.val hadj (symm h1)
  rcases hh with ⟨w2', hw2', h2'⟩

  -- Getting w3
  have hw2'ingb: w2' ∈ GRB.verts := by sorry
  have hw2ingb: w2 ∈ GRB.verts := by sorry
  have hadjgvw2: GRB.Adj w2 v := by sorry
  have hleqw22': l w2 = l w2' := by sorry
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

  · have hvingb: v ∈ GRB.verts := by sorry
    have hv'ingb: v' ∈ GRB.verts := by sorry
    have hgadjvw1 : GRB.Adj v w1 := by sorry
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





lemma original_not_in_triangle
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


lemma same_edge_in_gball
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (u : SubdivVertex V LG) -- first potential vertex
 (hu : u ∈ (GRBall LG v r).verts) -- first potential vertex
--  (hv : ∃ v' : V, origin v = Sum.inl v') -- v is an original vertex REMOVE
 (e : LG.G.edgeSet)
 (humid : origin u = Sum.inr e) -- u is not original vertex
 (u1 : SubdivVertex V LG) -- second potential vertex
 (hu1 : origin u1 = Sum.inr e) -- u1 belongs to the same edge as u
 : u1 ∈ (GRBall LG v r).verts := by
  cases v
  case old v' =>
    cases u
    case old u =>
      contradiction
    case mid e' i' j' =>
      simp [GRBall, xdist, origin] at hu
      cases u1
      case old u1 =>
        contradiction
      case mid e1 i1 j1 =>
        simp [GRBall, xdist, origin]
        simp_all [origin]
  case mid ev iv jv =>
    cases u
    case old u =>
      contradiction
    case mid e' i' j' =>
      simp [GRBall, xdist, origin] at hu
      cases u1
      case old u1 =>
        contradiction
      case mid e1 i1 j1 =>
        simp [GRBall, xdist, origin]
        simp_all [origin]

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


lemma same_end_in_gball1
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (u : SubdivVertex V LG) -- first potential vertex
 (hu : u ∈ (GRBall LG v r).verts) -- first potential vertex
 (e : LG.G.edgeSet)
 (v' : V)
 (humid : origin u = Sum.inr e) -- u is not original vertex
 (u1 : SubdivVertex V LG) -- second potential vertex
 (hu1 : origin u1 = Sum.inl v') -- u1 is original
 (hu1v : v' ∈ e.val) -- v' is an endpoint of e
 : u1 ∈ (GRBall LG v r).verts := by
  simp [GRBall]
  simp [GRBall] at hu
  cases u
  case old u =>
    contradiction
  case mid e' i' j' =>
    simp [origin] at humid
    cases v
    case old v =>
      simp [xdist, origin] at hu
      rw [humid] at hu
      cases u1
      case old u1 =>
        simp [xdist, origin]
        simp [origin] at hu1
        simp [edgeDistance] at hu
        rw [hu1]
        rcases hu1v with ⟨v2, hv2⟩
        set e_pair := e.val.out with he
        rcases e_pair with ⟨u', u2⟩
        simp_all
        sorry
      case mid e1 i1 j1 =>
        contradiction
    case mid e2 i2 j2 =>
      simp [xdist, origin] at hu
      cases u1
      case old u1 =>
        simp [xdist, origin]
        simp_all [edgeDistance]
        simp [origin] at hu1
        sorry

      case mid e1 i1 j1 =>
        contradiction









-- lemma same_end_in_gball
--  (LG : LabeledSimpleGraph V k) -- The graph
--  (v : SubdivVertex V LG) -- centre of a gball
--  (r : ℕ∞) -- radius of a gball
--  (u : SubdivVertex V LG) -- first potential vertex
--  (hu : u ∈ (GRBall LG v r).verts) -- first potential vertex
--  (e : LG.G.edgeSet)
--  (v' : V)
--  (humid : origin u = Sum.inr e) -- u is not original vertex
--  (u1 : SubdivVertex V LG) -- second potential vertex
--  (hu1 : origin u1 = Sum.inl v') -- u1 is original
--  (hu1v : v' ∈ e.val) -- v' is an endpoint of e
--  : u1 ∈ (GRBall LG v r).verts := by
--   simp [GRBall, xdist]
--   simp [GRBall, xdist] at hu
--   cases u
--   case old u =>
--     contradiction
--   case mid e' i' j' =>
--     simp [origin] at humid
--     cases v
--     case old w =>
--       cases u1
--       case old w1 =>
--         simp [origin, edgeDistance] at hu
--         simp [origin]
--         set e_pair := e.val.out with he
--         rcases e_pair with ⟨u1, u2⟩
--         have hv': v' = u1 ∨ v' = u2 := by sorry
--         rw [humid, ←he] at hu
--         simp at hu
--         simp [origin] at hu1
--         rw [hu1]
--         rcases hv' with hv1 | hv2
--         · rw [hv1]
--           have hd: LG.G.dist w u1 = LG.G.dist u1 w := by exact SimpleGraph.dist_comm
--           rw [hd]
--           by_cases hl: LG.G.dist u1 w ≤ LG.G.dist u2 w
--           · apply min_eq_left at hl
--             rw [hl] at hu
--             have hdd: ↑(LG.G.dist u1 w) + 1 ≤ r → ↑(LG.G.dist u1 w) ≤ r := by
--               exact fun a ↦ le_of_add_le_left hu
--             apply hdd at hu
--             assumption
--           · have hl': LG.G.dist u2 w < LG.G.dist u1 w := by exact Nat.lt_of_not_le hl
--             apply le_of_not_ge at hl
--             apply min_eq_right at hl
--             rw [hl] at hu

--             have h: LG.G.dist u1 w ≤ LG.G.dist u2 w + 1 := by
--             have h' : ↑(LG.G.dist u1 w) ≤ r:= by
--               calc
--               ↑(LG.G.dist u1 w) ≤ ↑(LG.G.dist u2 w) + 1  := by exact_mod_cast h
--               _ ≤ r := hu
--             assumption
--         · sorry



--       case mid e1 i1 j1 =>
--         contradiction
--     case mid e'' i'' j'' =>
--       sorry





lemma not_original_in_triangle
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



lemma original_is_original -- corollary 4.13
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

lemma gneighbourhood_symmetric_old
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of first gball
 (r : ℕ∞) -- radius of a gball
 (u : SubdivVertex V LG) -- centre of the second gball
 (hv : ∃ v' : V, origin v = Sum.inl v')
 (hu : ∃ v' : V, origin u = Sum.inl v')
 : u ∈ (GRBall LG v r).verts → v ∈ (GRBall LG u r).verts := by
 intro h
 simp_all [GRBall, xdist]
 rcases hv with ⟨vv, hv⟩
 rcases hu with ⟨uv, hu⟩
 cases u
 case old u' =>
   cases v
   case old v' =>
    simp_all
    have h': LG.G.dist vv uv = LG.G.dist uv vv := by exact SimpleGraph.dist_comm
    exact le_of_eq_of_le (congrArg Nat.cast (Eq.symm h')) h
   case mid =>
    contradiction
 case mid =>
   contradiction

lemma gneighbourhood_symmetric_mid
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of first gball
 (r : ℕ∞) -- radius of a gball
 (u : SubdivVertex V LG) -- centre of the second gball
 (hv : ∃ e : LG.G.edgeSet, origin v = Sum.inr e)
 (hu : ∃ e : LG.G.edgeSet, origin u = Sum.inr e)
 : u ∈ (GRBall LG v r).verts → v ∈ (GRBall LG u r).verts := by
 intro h
--  simp_all [GRBall, xdist]
 rcases hv with ⟨vv, hv⟩
 rcases hu with ⟨uv, hu⟩
 cases u
 case old u' =>
    contradiction
 case mid ue ui uj=>
   cases v
   case old v' =>
    contradiction
   case mid ve vi vj =>
     simp_all [GRBall, xdist, edgeDistance]
     set u_pair := uv.val.out with hu
     set v_pair := vv.val.out with hv
     rcases u_pair with ⟨u1, u2⟩
     rcases v_pair with ⟨v1, v2⟩
     simp_all
     have h11 : LG.G.dist v1 u1 = LG.G.dist u1 v1 := by exact SimpleGraph.dist_comm
     have h12 : LG.G.dist v1 u2 = LG.G.dist u2 v1 := by exact SimpleGraph.dist_comm
     have h22 : LG.G.dist v2 u2 = LG.G.dist u2 v2 := by exact SimpleGraph.dist_comm
     have h21 : LG.G.dist v2 u1 = LG.G.dist u1 v2 := by exact SimpleGraph.dist_comm
     rw [←h11, ←h12, ←h22, ←h21]
     rcases h with h | h
     · by_cases hl: (LG.G.dist v1 u1) ≤ (LG.G.dist v2 u1)
       ·  apply min_eq_left at hl
          rw [hl] at h
          left
          have hll: ↑(min (LG.G.dist v1 u1) (LG.G.dist v1 u2)) ≤ (LG.G.dist v1 u1) := by
            exact Nat.min_le_left (LG.G.dist v1 u1) (LG.G.dist v1 u2)
          calc
            ↑(min (LG.G.dist v1 u1) (LG.G.dist v1 u2)) + 1
                ≤ ↑(LG.G.dist v1 u1) + 1 := by exact_mod_cast Nat.add_le_add_right hll 1
            _ ≤ r := h
       ·  apply le_of_not_ge at hl
          apply min_eq_right at hl
          rw [hl] at h
          right
          have hll: ↑(min (LG.G.dist v2 u1) (LG.G.dist v2 u2)) ≤ (LG.G.dist v2 u1) := by
            exact Nat.min_le_left (LG.G.dist v2 u1) (LG.G.dist v2 u2)
          calc
            ↑(min (LG.G.dist v2 u1) (LG.G.dist v2 u2)) + 1
                ≤ ↑(LG.G.dist v2 u1) + 1 := by exact_mod_cast Nat.add_le_add_right hll 1
            _ ≤ r := h
     · by_cases hl: (LG.G.dist v1 u2) ≤ (LG.G.dist v2 u2)
       ·  apply min_eq_left at hl
          rw [hl] at h
          left
          have hll: ↑(min (LG.G.dist v1 u1) (LG.G.dist v1 u2)) ≤ (LG.G.dist v1 u2) := by
            exact Nat.min_le_right (LG.G.dist v1 u1) (LG.G.dist v1 u2)
          calc
            ↑(min (LG.G.dist v1 u1) (LG.G.dist v1 u2)) + 1
                ≤ ↑(LG.G.dist v1 u2) + 1 := by exact_mod_cast Nat.add_le_add_right hll 1
            _ ≤ r := h
       ·  apply le_of_not_ge at hl
          apply min_eq_right at hl
          rw [hl] at h
          right
          have hll: ↑(min (LG.G.dist v2 u1) (LG.G.dist v2 u2)) ≤ (LG.G.dist v2 u2) := by
            exact Nat.min_le_right (LG.G.dist v2 u1) (LG.G.dist v2 u2)
          calc
            ↑(min (LG.G.dist v2 u1) (LG.G.dist v2 u2)) + 1
                ≤ ↑(LG.G.dist v2 u2) + 1 := by exact_mod_cast Nat.add_le_add_right hll 1
            _ ≤ r := h









lemma gneighbourhood_symmetric_mid_old
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of first gball
 (r : ℕ∞) -- radius of a gball
 (u : SubdivVertex V LG) -- centre of the second gball
 (hv : ∃ v' : V, origin v = Sum.inl v')
  (hu : ∃ e : LG.G.edgeSet, origin u = Sum.inr e)
 : u ∈ (GRBall LG v r).verts → v ∈ (GRBall LG u r).verts := by
 intro h
 rcases hv with ⟨vv, hv⟩
 rcases hu with ⟨uv, hu⟩
 cases u
 case old u' =>
    contradiction
 case mid e i j=>
   cases v
   case old v' =>
     simp [GRBall, xdist, hu, hv]
     simp [GRBall, xdist, hu, hv] at h
     exact h
   case mid =>
     contradiction



lemma gneighbourhood_symmetric_old_mid
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of first gball
 (r : ℕ∞) -- radius of a gball
 (u : SubdivVertex V LG) -- centre of the second gball
 (hv : ∃ e : LG.G.edgeSet, origin v = Sum.inr e)
 (hu : ∃ v' : V, origin u = Sum.inl v')
 : u ∈ (GRBall LG v r).verts → v ∈ (GRBall LG u r).verts := by
 intro h
 rcases hv with ⟨vv, hv⟩
 rcases hu with ⟨uv, hu⟩
 cases u
 case old u' =>
   cases v
   case old v' =>
    contradiction
   case mid e i j=>
    simp [GRBall, xdist, hu, hv]
    simp [GRBall, xdist, hu, hv] at h
    exact h
 case mid =>
   contradiction


lemma gneighbourhood_symmetric
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of first gball
 (r : ℕ∞) -- radius of a gball
 (u : SubdivVertex V LG) -- centre of the second gball
 : u ∈ (GRBall LG v r).verts → v ∈ (GRBall LG u r).verts := by
 cases u
 case old u' =>
    cases v
    case old v' =>
      apply gneighbourhood_symmetric_old <;> tauto
    case mid ev iv jv =>
      apply gneighbourhood_symmetric_old_mid <;> tauto
 case mid eu iu ju =>
    cases v
    case old v' =>
      apply gneighbourhood_symmetric_mid_old <;> tauto
    case mid ev iv jv =>
      apply gneighbourhood_symmetric_mid <;> tauto


lemma other_is_other -- corollary 4.13.2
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


lemma centre_in_gball
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞)
 (hr : 1 ≤ r)
 (hv : ∃ e : LG.G.edgeSet, origin v = Sum.inr e) -- radius of a gball
 : v ∈ (GRBall LG v r).verts := by
 simp [GRBall, xdist]
 rcases hv with ⟨e, he⟩
 cases v
 case old v' =>
   contradiction
 case mid e' i j =>
    simp [he, edgeDistance]
    exact hr

lemma adj_xdist_eq_one
 (LG : LabeledSimpleGraph V k) -- The graph
 (u v : SubdivVertex V LG) -- vertices
 (hadj : (expandGraph LG).Adj u v) -- u and v are adjacent
 : xdist LG u v = 1 := by
 simp [xdist]
 simp [expandGraph] at hadj
 cases u
 case old u' =>
   cases v
   case old v' =>
     simp [subdivAdj] at hadj
   case mid e i j =>
      simp [origin, edgeDistance]
      simp [subdivAdj] at hadj
      rcases hadj with hadj | hadj
      · left
        left
        rcases hadj with ⟨he, hu, hv⟩
        exact hv.symm
      · right
        left
        rcases hadj with ⟨he, hu, hv⟩
        exact hv.symm
 case mid e i j =>
   cases v
   case old v' =>
      simp [origin, edgeDistance]
      simp [subdivAdj] at hadj
      rcases hadj with hadj | hadj
      · left
        left
        rcases hadj with ⟨he, hu, hv⟩
        exact hv.symm
      · right
        left
        rcases hadj with ⟨he, hu, hv⟩
        exact hv.symm
   case mid e' i' j' =>
      simp [subdivAdj, gadgetAdj] at hadj
      simp [origin, edgeDistance]
      rcases hadj with ⟨hadj, hadj2⟩
      rw [←hadj]
      have h: e.val = e'.val := by exact Subtype.ext_iff.mp hadj
      set e_pair := e.val.out with he
      rcases e_pair with ⟨u1, u2⟩
      simp

lemma outer_is_outer -- corollary 4.14
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (hl1 : labelling_is_dist_2_colouring LG l) -- labelling is a dist 2 colouring
 (w : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r)
 (hl2 : labelling_is_edge_consistent LG l r) -- labelling is edge consistent
 (hw : ∃ e : LG.G.edgeSet, origin w = Sum.inr e)
 (hw' : is_outer LG w)
 (u : SubdivVertex V LG) -- potentiall inner vertex
 (huingb: u ∈ (GRBall LG w r).verts) -- potentiall inner vertex
 (hu : ∃ e : LG.G.edgeSet, origin u = Sum.inr e)
 (hu' :¬(is_outer LG u))
 : l u ≠ l w:= by
 simp [is_outer] at hw'
 rcases hw' with ⟨v, hadjvw, hv⟩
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

 by_contra h
 have h1: ∃ w2 : SubdivVertex V LG, (expandGraph LG).Adj u w2 ∧ l v = l w2 := by
   exact exist_neighbor_with_same_label LG l w r hl2
    ⟨w, centre_in_gball LG w r hr hw⟩ ⟨u, huingb⟩ v hgbadjvw (symm h)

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

   have ht: mid e' i' j' ∈ (GRBall LG v r).verts := by
     sorry -- apply same_edge_in_gball for gball(w) and u mid e' i' j';
     -- then apply same_endge_in_gball for gball(m) and w v


   apply original_is_original LG l hl1 v r hr hl2 ⟨mid e' i' j', ht⟩ huu hv huu'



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
