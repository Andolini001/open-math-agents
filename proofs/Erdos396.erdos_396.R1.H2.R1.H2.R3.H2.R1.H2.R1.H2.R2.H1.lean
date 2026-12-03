import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2

/-! Step H1 of this reduction: the forbidden residue count summed over the bases is
`o(N)`. The merged reduction module proves it as `few_singletons` and re-exports it under
the name `OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2.endpoint_errors`. -/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2.H1 :=
  OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2.endpoint_errors
