import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1_H2_R1

-- Step Erdos813.erdos_813.variants.erdos_hajnal.R1.H1.R1.H2.R1.H2
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1_H2_R1.H2 := by
  intro n G T h1 h2 a b c d x y z hab hax hbx hay hby hcd hcx hdx hcz hdz hyz
  exact h2 x y z hyz (h1 a b y x hab hay hby hax hbx) (h1 c d z x hcd hcz hdz hcx hdx)
