import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

def acyclicEdgeColouring {V : Type} (G : SimpleGraph V) {k : ℕ}
    (f : Sym2 V → Fin k) : Prop :=
  (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → f s(u, v) ≠ f s(u, w)) ∧
  (∀ (v : V) (p : G.Walk v v), p.IsCycle → 3 ≤ (p.edges.map f).toFinset.card)

def wishpool_target_prop : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 ≤ G.maxDegree →
      (∀ (v : V) (p : G.Walk v v), p.IsCycle →
        C * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) ≤ (p.length : ℝ)) →
      ∃ f : Sym2 V → Fin (G.maxDegree + 2), acyclicEdgeColouring G f
