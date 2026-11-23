import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.Simplegraph.Walk
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Init.Prelude
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Order.MinMax
import Mathlib.Tactic

universe u

variable {V : Type u}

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

lemma walk_support_in_coe_in_subgraph
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  : ∀ (a a₁ : X) (p: G.Walk a a₁), ∀ x ∈ p.support, x ∈ X := by
    intro a a₁ p x hx
    induction hh : p.length generalizing a a₁ p with
    | zero =>
      rw [←SimpleGraph.Walk.nil_iff_length_eq] at hh
      rw [SimpleGraph.Walk.nil_iff_support_eq] at hh
      have hh: x = a := by grind
      rw [hh]
      grind
    | succ n hi=>
      have this: 0 < p.length := by grind
      rw [←SimpleGraph.Walk.not_nil_iff_lt_length] at this
      rw [SimpleGraph.Walk.not_nil_iff] at this
      rcases this with ⟨u, hu, q, hpq⟩
      have hqtail: q.support = p.support.tail := by grind
      rw [SimpleGraph.Walk.mem_support_iff] at hx
      rcases hx with ha|htail
      · grind
      · rw [←hqtail] at htail
        have hql: q.length = n := by
         calc
         _ = (q.length + 1) - 1 := by grind
         _ = q.support.length - 1 := by rw [←SimpleGraph.Walk.length_support]
         _ = p.support.tail.length - 1 := by rw [hqtail]
         _ = n := by grind
        have hu': G.Adj u (↑a) := by exact
          (SimpleGraph.adj_congr_of_sym2 G rfl).mp (SimpleGraph.adj_symm G hu)
        have hu'₂: H.spanningCoe.Adj u (↑a) := by rwa [h] at hu'
        have hux: u ∈ X := by apply SimpleGraph.Subgraph.mem_of_adj_spanningCoe H hu'₂
        apply hi ⟨u, hux⟩ a₁ q htail hql

#check Walk.ofSupport
#check SimpleGraph.Walk.ofSupport


lemma walk_in_subgraph_eq_walk_in_coe
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  : ∀ (a a₁ : X) (p: H.Walk a a₁), ∃ (q: G.Walk a a₁), q.length = p.length := by
  intro a a₁ p
  let q':= SimpleGraph.Walk.ofSupport p.support

lemma walk_in_coe_eq_walk_in_subgraph
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  : ∀ (a a₁ : X) (p: G.Walk a a₁), ∃ (q: H.Walk a a₁), q.length = p.length := by
  sorry

/--
This lemma claims that edist betwen vertices of a Subgraph is the same as in its SpanningCoe.
-/
lemma edist_induce_eq_sp
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  (v w : V)
  (hv : v ∈ X)
  (hw : w ∈ X)
  : H.edist ⟨v, hv⟩ ⟨w, hw⟩ = G.edist v w := by
  let Sh : Set ℕ∞ :=
    Set.range (fun (p : H.Walk ⟨v, hv⟩ ⟨w, hw⟩) => (p.length : ℕ∞))
  have hSh : H.edist ⟨v, hv⟩ ⟨w, hw⟩ = sInf Sh := by exact SimpleGraph.edist_eq_sInf
  let Sg : Set ℕ∞ :=
    Set.range (fun (p : G.Walk v w) => (p.length : ℕ∞))
  have hSg : G.edist v w = sInf Sg := by exact SimpleGraph.edist_eq_sInf
  have hSh_eq_Sg: Sh = Sg :=
   by
   rw [Set.ext_iff]
   subst Sh Sg
   intro x
   rw [Set.mem_range, Set.mem_range]
   constructor
   · simp only [forall_exists_index]
     intro x_1 hx_1
     rw [←hx_1]
     have ⟨q, hq⟩ :=
      walk_in_subgraph_eq_walk_in_coe X H G h ⟨v, hv⟩ ⟨w, hw⟩ x_1
     exact Exists.intro q (congrArg Nat.cast hq)
   · simp only [forall_exists_index]
     intro x_1 hx_1
     rw [←hx_1]
     have ⟨q, hq⟩ :=
      walk_in_coe_eq_walk_in_subgraph X H G h ⟨v, hv⟩ ⟨w, hw⟩ x_1
     exact Exists.intro q (congrArg Nat.cast hq)
  rw [hSh, hSg, hSh_eq_Sg]




















  -- by_cases hr: G.Reachable v w
  -- · -- Prove that if v w are reachable in G, then the edist in H is the same as in G
  --   -- G contains all the edges in H and no more edges
  --   -- So every walk in G is a walk in H
  --   -- Because Adjacency us preserved
  --   have hH: ∃ (p : G.Walk v w), ↑p.length = G.edist v w := by
  --     exact SimpleGraph.Reachable.exists_walk_length_eq_edist hr
  --   rcases hH with ⟨p, hp⟩

  --   -- prove that all nodes of the walk p are in X
  --   -- prove that walk p is a walk in H
  --   let pv := p.support
  --   have hh: ∀ x ∈ p.support, x ∈ X := by
  --     sorry
  --   let ph := p.induce X hh
  --   have ha : SimpleGraph.induce X G = H := by
  --     rw [h]
  --     exact SimpleGraph.induce_spanningCoe
  --   have hhh : H.edist ⟨v, hv⟩ ⟨w, hw⟩ ≤ ph.length := by
  --     rw [←ha]
  --     exact SimpleGraph.Walk.edist_le ph
  --   have hpp: p.length = ph.length := by sorry --exact Eq.symm (length_induce X p hh)
  --   rw [←hpp, hp] at hhh
  --   have h2: G.edist v w ≤ H.edist ⟨v, hv⟩ ⟨w, hw⟩ := by sorry
  --   grind
  -- · sorry
