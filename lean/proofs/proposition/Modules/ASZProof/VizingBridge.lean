import ASZProof.FrozenReduction
import ASZProof.Vizing

namespace ASZ

theorem vizingBaseColouring : VizingBaseColouring := by
  classical
  intro V _ G _
  obtain ⟨c, hc⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
    (G.colorable_lineGraph_maxDegree_add_one)
  refine ⟨fun e => if he : e ∈ G.edgeSet then c ⟨e, he⟩ else 0, ?_⟩
  intro u v w huv huw hvw heq
  have heuv : s(u, v) ∈ G.edgeSet := huv
  have heuw : s(u, w) ∈ G.edgeSet := huw
  exact hvw (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc u v w huv huw
    (by simpa only [heuv, heuw, dite_true] using heq))

end ASZ
