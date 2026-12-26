import OMAStatements.S_mo_218130

/- Genus-one Heegaard gluing on torus homology. A meridian column extends to an orientation-reversing integral gluing matrix exactly for primitive slopes. All completions differ by meridian twists. No higher-genus classification or topological realization is proved. -/
open OMA.S_mo_218130

theorem OMA.solution : type_of% @OMA.S_mo_218130.main := by
  intro p q
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨b,-a,by linear_combination -h, ?_⟩
    intro u v e
    refine ⟨a * u + b * v, ?_, ?_⟩
    · linear_combination -u * h - b * e
    · linear_combination -v * h + a * e
  · rintro ⟨r,s,h,_⟩
    exact ⟨-s,r,by linear_combination -h⟩
