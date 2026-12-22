import ASZProof.Recolouring

namespace ASZ

def VizingBaseColouring : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∃ c : Sym2 V → Fin (G.maxDegree + 1), Proper G c

def HasGirthBound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : ℝ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle →
    C * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) ≤ (p.length : ℝ)

def SuccessfulSampling (C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    2 ≤ G.maxDegree → HasGirthBound G C →
    ∀ (c : Sym2 V → Fin (G.maxDegree + 1)), Proper G c →
      ∃ select : Sym2 V → Bool, Matching G select ∧
        (∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ TypeII c select p) ∧
        (∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ TypeIII c select p)

end ASZ
