-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.StatisticalMechanics.CellularAutomata.RiskCAEndpoint

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ owners cap hV hp hm priority enabled ρ hρ₁ hρ₂
  obtain ⟨x, y, hne, himage⟩ :=
    D5.S3.StatisticalMechanics.CellularAutomata.RiskCAEndpoint.paper_noninjective
      hV hp hm priority enabled ρ hρ₁ hρ₂
  refine ⟨x, y, hne, ?_⟩
  cases enabled <;> exact himage
