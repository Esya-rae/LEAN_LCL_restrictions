import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Init.Prelude
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Order.MinMax
import Mathlib.Tactic

/-! Distance lemmas for Spanning Coe -/

universe u
variable {V : Type u}

lemma adj_induce_eq_sp
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  (v w : V)
  (hv : v ∈ X)
  (hw : w ∈ X)
  : H.Adj ⟨v, hv⟩ ⟨w, hw⟩ = G.Adj v w := by
  subst G
  simp [SimpleGraph.spanningCoe]
  grind only [SimpleGraph.Adj.ne, = SimpleGraph.map_adj']

lemma walk_support_in_coe_in_subgraph
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  : ∀ (a a₁ : X) (p: G.Walk a a₁), ∀ x ∈ p.support, x ∈ X := by
    intro a a₁ p x hx
    induction hh : p.length generalizing a a₁ p with
    | zero =>
      rw [SimpleGraph.Walk.length_eq_zero_iff] at hh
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

#check SimpleGraph.Walk.transfer --didn't work types are different
#check SimpleGraph.Walk.mapLe --didn't work types are different
#check SimpleGraph.Walk.ofSupport --didn't work waaaay too complicated


lemma walk_in_subgraph_eq_walk_in_coe
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  : ∀ (a a₁ : X) (p: H.Walk a a₁), ∃ (q: G.Walk (a : V) (a₁ : V)), q.length = p.length := by
  intro a a₁ p
  induction hh : p.length generalizing a a₁ p with
  | zero =>
    rw [SimpleGraph.Walk.length_eq_zero_iff] at hh
    apply SimpleGraph.Walk.Nil.eq at hh
    simp_all
  | succ n hi =>
    have hpnil: ¬p.Nil := by grind only [SimpleGraph.Walk.length_eq_zero_iff]
    rw [SimpleGraph.Walk.not_nil_iff] at hpnil
    rcases hpnil with ⟨u, hau, p', hp'⟩
    have hhhh: p.length = p'.length + 1 := by
      rw [hp']
      apply SimpleGraph.Walk.length_cons
    have hp'l: p'.length = n:= by grind only
    specialize hi u a₁ p' hp'l
    rcases hi with ⟨q', hq'⟩
    have hgau: G.Adj (a : V) (u : V)  := by
      rwa [adj_induce_eq_sp X H G h a u a.property u.property] at hau
    use SimpleGraph.Walk.cons hgau q'
    simp_all only [SimpleGraph.Walk.length_cons]


lemma walk_in_coe_eq_walk_in_subgraph
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  : ∀ (a a₁ : X) (p: G.Walk a a₁), ∃ (q: H.Walk a a₁), q.length = p.length := by
  intro a a₁ p
  induction hh : p.length generalizing a a₁ p with
  | zero =>
    rw [SimpleGraph.Walk.length_eq_zero_iff] at hh
    apply SimpleGraph.Walk.Nil.eq at hh
    simp_all
    grind only
  | succ n hi =>
    have hpnil: ¬p.Nil := by grind only [SimpleGraph.Walk.length_eq_zero_iff]
    rw [SimpleGraph.Walk.not_nil_iff] at hpnil
    rcases hpnil with ⟨u, hau, p', hp'⟩
    have hhhh: p.length = p'.length + 1 := by
      rw [hp']
      apply SimpleGraph.Walk.length_cons
    have hp'l: p'.length = n:= by grind only
    have hpp': p'.support ⊆ p.support := by
      rw [hp']
      apply SimpleGraph.Walk.support_subset_support_cons p' hau
    have hus': u ∈ p'.support := by exact SimpleGraph.Walk.start_mem_support p'
    have hus: u ∈ p.support := by exact Multiset.mem_coe.mp (hpp' hus')
    have hu: u ∈ X := by apply walk_support_in_coe_in_subgraph X H G h a a₁ p u hus
    specialize hi ⟨u, hu⟩ a₁ p' hp'l
    rcases hi with ⟨q', hq'⟩
    have hhau: H.Adj a ⟨u, hu⟩  := by
      rwa [←adj_induce_eq_sp X H G h a u a.property hu] at hau
    use SimpleGraph.Walk.cons hhau q'
    simp_all only [SimpleGraph.Walk.length_cons]

/--
This lemma claims that edist between vertices of a Subgraph is the same as in its SpanningCoe.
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


#check SimpleGraph.Reachable.exists_isPath
/--
This lemma claims that reachability between vertices of a Subgraph is the same as in its SpanningCoe.
-/
lemma reachability_induce_eq_sp
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  (v w : V)
  (hv : v ∈ X)
  (hw : w ∈ X)
  : H.Reachable ⟨v, hv⟩ ⟨w, hw⟩ = G.Reachable v w := by
  by_cases hrh: H.Reachable ⟨v, hv⟩ ⟨w, hw⟩
  · simp_all
    rw [SimpleGraph.reachable_iff_nonempty_univ] at hrh
    rw [Set.nonempty_def] at hrh
    rcases hrh with ⟨p, hp⟩
    have hq: ∃ (q: G.Walk v w), q.length = p.length := by apply walk_in_subgraph_eq_walk_in_coe X H G h ⟨v, hv⟩ ⟨w, hw⟩ p
    rcases hq with ⟨q, hl⟩
    rw [←h]
    apply SimpleGraph.Walk.reachable q
  · simp_all
    rw [←h]
    by_contra
    rw [SimpleGraph.reachable_iff_nonempty_univ] at this
    rw [Set.nonempty_def] at this
    rcases this with ⟨p, hp⟩
    have hq: ∃ (q: H.Walk ⟨v, hv⟩ ⟨w, hw⟩), q.length = p.length := by apply walk_in_coe_eq_walk_in_subgraph X H G h ⟨v, hv⟩ ⟨w, hw⟩
    rcases hq with ⟨q, hl⟩
    have hrh': H.Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by apply SimpleGraph.Walk.reachable q
    trivial






/--
This lemma claims that dist between vertices of a Subgraph is the same as in its SpanningCoe.
-/
lemma dist_induce_eq_sp
  (X : Set V)
  (H : SimpleGraph X)
  (G : SimpleGraph V)
  (h : G = H.spanningCoe (s := X))
  (v w : V)
  (hv : v ∈ X)
  (hw : w ∈ X)
  : H.dist ⟨v, hv⟩ ⟨w, hw⟩ = G.dist v w := by
  by_cases hrh: H.Reachable ⟨v, hv⟩ ⟨w, hw⟩
  · have hrg: G.Reachable v w := by rwa [←reachability_induce_eq_sp X H G h v w hv hw]
    have hd: (H.dist ⟨v, hv⟩ ⟨w, hw⟩  : ℕ∞) = (G.dist v w : ℕ∞) := by
      calc
        H.dist ⟨v, hv⟩ ⟨w, hw⟩ = H.edist ⟨v, hv⟩ ⟨w, hw⟩
          := SimpleGraph.Reachable.coe_dist_eq_edist hrh
        _ = G.edist v w := edist_induce_eq_sp X H G h v w hv hw
        _ = G.dist v w := (SimpleGraph.Reachable.coe_dist_eq_edist hrg).symm
    rwa [←ENat.natCast_inj]
  · have hrg: ¬G.Reachable v w := by rwa [←reachability_induce_eq_sp X H G h v w hv hw]
    rw [SimpleGraph.dist_eq_zero_of_not_reachable, SimpleGraph.dist_eq_zero_of_not_reachable hrg]
    trivial
