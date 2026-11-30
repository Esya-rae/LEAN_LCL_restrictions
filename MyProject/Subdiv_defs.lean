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

set_option linter.style.header false
set_option linter.style.emptyLine false

universe u

variable {V : Type u} {k : ℕ} {LG : LabeledSimpleGraph V k}

inductive SubdivVertex (V : Type u) (LG : LabeledSimpleGraph V k) where
  | old : V → SubdivVertex V LG
  | mid : (e : LG.G.edgeSet) → Fin (LG.label e).val → Fin 6 → SubdivVertex V LG
deriving DecidableEq

open LabeledSimpleGraph
namespace SubdivVertex


def gadgetAdj (a b : Nat) : Bool :=
  (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 2 ∧ (b = 1 ∨ b = 4))
  ∨ (a = 3 ∧ (b = 1 ∨ b = 4)) ∨ (a = 5 ∧ (b = 3 ∨ b = 4))

def subdivAdj : SubdivVertex V LG → SubdivVertex V LG → Prop
  --Adj between two original
  | old _, old _ => False
  --Adj between original and not
  | old v, mid e i j =>
    let (a, b) := e.val.out
    let l :=  LG.label e
    (j = 0 ∧ i.val = 0 ∧ v = a) ∨ (j = 5 ∧ i.val + 1 = l ∧ v = b)
  --Adj between not original and original
  | mid e i j, old v => subdivAdj (old v) (mid e i j)
  --Adj between two not original
  | mid e i j, mid e' i' j' =>
    (e = e' ∧ ((i.val + 1 = i'.val ∧ j = 5 ∧ j' = 0) ∨ (i.val = i'.val + 1 ∧ j = 0 ∧ j' = 5) ∨
    (i.val = i'.val ∧ (gadgetAdj j j' ∨ gadgetAdj j' j))))

def expandGraph (LG : LabeledSimpleGraph V k) : SimpleGraph (SubdivVertex V LG) :=
{ Adj := subdivAdj,
  symm := by
    constructor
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
    constructor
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

lemma expandGraph_connected
 (LG : LabeledSimpleGraph V k)
 : (expandGraph LG).Connected :=  by
 simp [expandGraph]
 sorry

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


lemma dist_adj_leq_add_1
 (LG : LabeledSimpleGraph V k)
 (v w u : SubdivVertex V LG)
 (hadjwu : (expandGraph LG).Adj w u)
 : (expandGraph LG).dist v u ≤ (expandGraph LG).dist v w + 1 := by
  set E := expandGraph LG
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


def origin (x : SubdivVertex V LG) :
  Sum V LG.G.edgeSet :=
match x with
| SubdivVertex.old v     => Sum.inl v
| SubdivVertex.mid e _i _j  => Sum.inr e

lemma other_adj_same_edge
 (LG : LabeledSimpleGraph V k) -- The graph
 (w : SubdivVertex V LG)
 (e : LG.G.edgeSet)
 (hw : origin w = Sum.inr e)
 (u : SubdivVertex V LG)
 (hu : ∃ e : LG.G.edgeSet, origin u = Sum.inr e)
 (hadjwu : (expandGraph LG).Adj w u)
 : origin u = Sum.inr e := by
  rcases hu with ⟨e', hu⟩
  cases u
  case old u =>
    contradiction
  case mid eu iu ju =>
    cases w
    case old w =>
      contradiction
    case mid ew iw jw =>
      simp [expandGraph, subdivAdj] at hadjwu
      rcases hadjwu with ⟨heq, hrest⟩
      simp_all [origin]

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

lemma xdist_to_self_leq_one
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- vertex
 : xdist LG v v ≤ 1 := by
 simp [xdist]
 cases hv : v.origin
 case inl a =>
    simp_all
 case inr e =>
   simp_all [edgeDistance]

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



def GRBall (LG : LabeledSimpleGraph V k) (v : SubdivVertex V LG) (r : ℕ∞) :
SimpleGraph.Subgraph (expandGraph LG) :=
{ verts := { x : SubdivVertex V LG | SubdivVertex.xdist LG v x ≤ r },

  Adj := fun u w =>
    let E := expandGraph LG
    E.Adj u w ∧ max (SubdivVertex.xdist LG v u) (SubdivVertex.xdist LG v w) ≤ r,

  symm := by
    constructor
    intro u w h
    rcases h with ⟨huw, hdist⟩
    have hwu : (expandGraph LG).Adj w u := by symm; exact huw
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

lemma in_gball_xdist_correct
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r)
 (w : (GRBall LG v r).verts) -- first potential vertex
 : max (xdist LG v w) (xdist LG v v) ≤ r  := by
 rcases w with ⟨w, hw⟩
 simp [GRBall] at hw
 simp_all
 have hd: xdist LG v v ≤ 1 := by exact xdist_to_self_leq_one LG v
 simp_all
 exact Std.IsPreorder.le_trans (xdist LG v v) 1 r hd hr


/-- I have no clue what it does and why i need it -/
lemma who_knows_1
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r) -- radius bigger than 1 (I unfortunately need to make this assumption)
 (a : V)
 (hv2 : v.origin = Sum.inl a)
 (e : LG.G.edgeSet)
 (heingb : LG.edgeDistance (Quot.out e.val).1 (Quot.out e.val).2 a ≤ r)
 : ↑(LG.G.dist a (Quot.out e.val).1) ≤ r := by
 simp_all [edgeDistance]

 rcases le_total (LG.G.dist (Quot.out e.val).1 a) (LG.G.dist (Quot.out e.val).2 a) with hle | hle
 · -- Case 1: d1 ≤ d2
   rw [min_eq_left hle] at heingb
   -- heingb is now in terms of d1
   have hsym: ↑(LG.G.dist a (Quot.out e.val).1) = ↑(LG.G.dist (Quot.out e.val).1 a) := by exact
     SimpleGraph.dist_comm
   rw [←hsym] at heingb
   have hh: ↑(LG.G.dist (Quot.out e.val).1 a) ≤ ↑(LG.G.dist (Quot.out e.val).1 a) + 1 := by
    exact Nat.le_add_right (LG.G.dist (Quot.out e.val).1 a) 1
   exact le_of_add_le_left heingb

 · -- Case 2: d2 ≤ d1
   rw [min_eq_right hle] at heingb
   -- heingb is now in terms of d2

   have hh: ↑(LG.G.dist a (Quot.out e.val).1) ≤ ↑(LG.G.dist a (Quot.out e.val).2) + 1 := by
    have hadj : LG.G.Adj (Quot.out e.val).2 (Quot.out e.val).1 := by
     sorry
    exact dist_adj_leq_add_1_LGG LG a (Quot.out e.val).2 (Quot.out e.val).1 hadj
   have hh2: ↑(LG.G.dist a (Quot.out e.val).2) = ↑(LG.G.dist (Quot.out e.val).2 a) := by exact
     SimpleGraph.dist_comm
   rw [hh2] at hh
   calc
    ↑(LG.G.dist a (Quot.out e.val).1)
      ≤ ↑(LG.G.dist (Quot.out e.val).2 a + 1) := by norm_cast
    _ = ↑(LG.G.dist (Quot.out e.val).2 a) + (1 : ℕ∞) := by norm_cast
    _ ≤ r := by exact le_of_eq_of_le rfl heingb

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

lemma adj_in_gball
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r) -- radius bigger than 1 (I unfortunately need to make this assumption)
 (w : SubdivVertex V LG) -- another vertex
 (hadj : (expandGraph LG).Adj v w) -- v and w= are adjacent
 : w ∈ (GRBall LG v r).verts := by
 simp [GRBall, xdist]
 cases hv : v.origin
 case inl a =>
    cases hw: w.origin
    case inl b =>
      simp [expandGraph] at hadj
      simp_all [origin]
      cases v <;> cases hv
      cases w <;> cases hw
      simp [subdivAdj] at hadj
    case inr e2 =>
      simp [expandGraph] at hadj
      simp_all [origin]
      cases v <;> cases hv
      cases w <;> cases hw
      simp [subdivAdj] at hadj
      rcases hadj with hadj | hadj
      · rcases hadj with ⟨_, _, hadj⟩
        simp_all [edgeDistance]
      · rcases hadj with ⟨_, _, hadj⟩
        simp_all [edgeDistance]
 case inr e =>
    cases hw: w.origin
    case inl b =>
      simp [expandGraph] at hadj
      simp_all [origin]
      cases v <;> cases hv
      cases w <;> cases hw
      simp [subdivAdj] at hadj
      rcases hadj with hadj | hadj
      · rcases hadj with ⟨_, _, hadj⟩
        simp_all [edgeDistance]
      · rcases hadj with ⟨_, _, hadj⟩
        simp_all [edgeDistance]
    case inr e2 =>
      simp [expandGraph] at hadj
      simp_all [origin]
      cases v <;> cases hv
      cases w <;> cases hw
      simp [subdivAdj] at hadj
      rcases hadj with ⟨hadj, _⟩
      simp_all [edgeDistance]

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

lemma adj_in_same_gball
 (LG : LabeledSimpleGraph V k) -- The graph
 (l : SubdivVertex V LG → Fin k) -- The labelling
 (v : SubdivVertex V LG) -- centre of a gball
 (r : ℕ∞) -- radius of a gball
 (hr : 1 ≤ r) -- radius bigger than 1 (I unfortunately need to make this assumption)
 (hv : ∃ v' : V, origin v = Sum.inl v') -- v is an original vertex
 (w1 : SubdivVertex V LG)
 (w2 : SubdivVertex V LG)
 (hadj : (expandGraph LG).Adj w1 w2)
 (hw1ingb : w1 ∈ (GRBall LG v r).verts)
 (he : ∃ e : LG.G.edgeSet, origin w1 = Sum.inr e)
 : w2 ∈ (GRBall LG v r).verts := by
  simp_all [GRBall, xdist]
  cases hv2 : v.origin
  case inl a =>
    cases hw: w1.origin
    case inl b =>
      simp_all [origin]
    case inr e =>
      simp [expandGraph] at hadj
      simp_all [origin]
      cases v <;> cases hv2
      cases w1 <;> cases hw
      cases hw2 : w2.origin
      case inl c =>
        simp_all [origin]
        cases w2 <;> cases hw2
        simp_all [subdivAdj]
        rcases hadj with hadj | hadj
        · rcases hadj with ⟨_, _, hadj⟩

          simp_all [edgeDistance]
          sorry

        · rcases hadj with ⟨_, _, hadj⟩
          sorry
      case inr e =>
        sorry
  case inr e =>
    sorry

lemma outer_inc_grball_of_origin
 (LG : LabeledSimpleGraph V k) -- The graph
 (v : SubdivVertex V LG) -- center vertex
 (r : ℕ∞) -- radius of a gball
 (hv : ∃ v' : V, origin v = Sum.inl v')
 (w : SubdivVertex V LG)
 (hw : ∃ e : LG.G.edgeSet, origin w = Sum.inr e)
 (hadjvw : (expandGraph LG).Adj v w)
 (u : SubdivVertex V LG) -- potentiall inner vertex
 (huingb : u ∈ (GRBall LG v r).verts) -- potentiall inner vertex
 (hu : ∃ e : LG.G.edgeSet, origin u = Sum.inr e)
 : u ∈ (GRBall LG w r).verts := by
  rcases hw with ⟨e, hw⟩
  rcases hu with ⟨e', hu⟩
  rcases hv with ⟨v', hv⟩
  simp [GRBall, xdist, hw, hu, edgeDistance]
  simp [GRBall, xdist, hu, hv, edgeDistance] at huingb
  cases v
  case old v =>
    cases w
    case old w =>
      contradiction
    case mid ew iw jw =>
      simp [expandGraph, subdivAdj] at hadjvw
      simp_all [origin]
      set e'_pair := e'.val.out with he'
      rcases e'_pair with ⟨u1, u2⟩
      set e_pair := e.val.out with hee
      rcases e_pair with ⟨v11, v22⟩
      simp_all
      rcases hadjvw with he1| he2
      · rcases he1 with ⟨_, _, he⟩
        simp [←he]
        by_cases hl: (LG.G.dist u1 v') ≤ (LG.G.dist u2 v')
        ·   apply min_eq_left at hl
            left
            have hh: LG.G.dist u1 v' = LG.G.dist v' u1 := by exact SimpleGraph.dist_comm
            rw [hl, hh] at huingb
            have hll: min (LG.G.dist v' u1) (LG.G.dist v22 u1) ≤ LG.G.dist v' u1 := by
              exact Nat.min_le_left (LG.G.dist v' u1) (LG.G.dist v22 u1)
            calc
              ↑(min (LG.G.dist v' u1) (LG.G.dist v22 u1)) + 1
              ≤ ↑(LG.G.dist v' u1) + 1 := by exact_mod_cast Nat.add_le_add_right hll 1
              _ ≤ r := by exact le_of_eq_of_le rfl huingb
        · apply le_of_not_ge at hl
          apply min_eq_right at hl

          right
          have hh: LG.G.dist u2 v' = LG.G.dist v' u2 := by exact SimpleGraph.dist_comm
          rw [hl, hh] at huingb

          have hll: min (LG.G.dist v' u2) (LG.G.dist v22 u2) ≤ LG.G.dist v' u2  := by
            exact Nat.min_le_left (LG.G.dist v' u2) (LG.G.dist v22 u2)

          calc
            ↑(min (LG.G.dist v' u2) (LG.G.dist v22 u2)) + 1
            ≤ ↑(LG.G.dist v' u2) + 1 := by exact_mod_cast Nat.add_le_add_right hll 1
            _ ≤ r := by exact le_of_eq_of_le rfl huingb
      · rcases he2 with ⟨_, _, he⟩
        simp [←he]
        by_cases hl: (LG.G.dist u1 v') ≤ (LG.G.dist u2 v')
        ·   apply min_eq_left at hl
            left
            have hh: LG.G.dist u1 v' = LG.G.dist v' u1 := by exact SimpleGraph.dist_comm
            rw [hl, hh] at huingb
            have hll: min (LG.G.dist v11 u1) (LG.G.dist v' u1) ≤ LG.G.dist v' u1 := by
              exact Nat.min_le_right (LG.G.dist v11 u1) (LG.G.dist v' u1)
            calc
              ↑(min (LG.G.dist v11 u1) (LG.G.dist v' u1)) + 1
              ≤ ↑(LG.G.dist v' u1) + 1 := by exact_mod_cast Nat.add_le_add_right hll 1
              _ ≤ r := by exact le_of_eq_of_le rfl huingb
        · apply le_of_not_ge at hl
          apply min_eq_right at hl
          right
          have hh: LG.G.dist u2 v' = LG.G.dist v' u2 := by exact SimpleGraph.dist_comm
          rw [hl, hh] at huingb
          have hll: min (LG.G.dist v11 u2) (LG.G.dist v' u2) ≤ LG.G.dist v' u2  := by
            exact Nat.min_le_right (LG.G.dist v11 u2) (LG.G.dist v' u2)
          calc
            ↑(min (LG.G.dist v11 u2) (LG.G.dist v' u2)) + 1
            ≤ ↑(LG.G.dist v' u2) + 1 := by exact_mod_cast Nat.add_le_add_right hll 1
            _ ≤ r := by exact le_of_eq_of_le rfl huingb
  case mid ev iv jv =>
    contradiction


end SubdivVertex
