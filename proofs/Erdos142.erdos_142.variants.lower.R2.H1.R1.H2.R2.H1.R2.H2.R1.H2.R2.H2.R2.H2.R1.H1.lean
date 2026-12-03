import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2_H2_R1

/-! Step H1 of this reduction: if more than `N` admissible pairs exist, one of the twelve
classes `p.2 % 12 = r` holds more than `N / 12` of them. The merged reduction module
already proves this hypothesis, as
`OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2_H2_R1.prove_H1`. -/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2_H2_R1.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2_H2_R1.prove_H1
