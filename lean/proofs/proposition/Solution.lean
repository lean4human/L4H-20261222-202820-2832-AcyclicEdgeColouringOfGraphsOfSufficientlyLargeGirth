import Target
import ASZProof.CatalogueCountBridge
import ASZProof.CycleCountEvidence

open SimpleGraph

/-- Formalizes Alon, Sudakov and Zaks, Theorem 4 of Acyclic Edge Colorings of Graphs. -/
theorem wishpool_solution : wishpool_target_prop := by
  have sample : ASZ.SuccessfulSampling 2000 := by
    apply ASZ.sampling_of_catalogue_counts
    · intro V _ _ G _ c hc e
      simpa only [ASZ.BadEvent.incidentOfKind] using ASZ.catalogue_oldCycles_through_card_le hc e
    · intro V _ _ G _ c hc hd hg e n
      have hd' : (2 : ℝ) ≤ G.maxDegree := by exact_mod_cast hd
      have hMin (x : V) (p : G.Walk x x) (hp : p.IsCycle) : 20 ≤ p.length := by
        have hr := hg x p hp
        have hb : (1 / 2 : ℝ) ≤ Real.log (G.maxDegree : ℝ) := by
          have h2 := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
          have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
          exact this.trans (Real.log_le_log (by norm_num) hd')
        have hprod := mul_le_mul hd' hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)
        have hlen : (20 : ℝ) ≤ p.length := by linarith
        exact_mod_cast hlen
      simpa only [ASZ.BadEvent.incidentOfKind] using
        ASZ.catalogue_halfCycles_through_card_le hc hMin e n
  refine ⟨2000, by norm_num, ?_⟩
  intro V _ G _ hd hg
  obtain ⟨c, hc⟩ := ASZ.vizingBaseColouring V G
  obtain ⟨select, hmatching, hII, hIII⟩ := sample V G hd hg c hc
  exact ⟨ASZ.recolour c select, ASZ.recolour_acyclic_of_avoids hc hmatching hII hIII⟩
