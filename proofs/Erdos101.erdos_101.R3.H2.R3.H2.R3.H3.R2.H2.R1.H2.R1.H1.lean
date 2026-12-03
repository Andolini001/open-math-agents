import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1

/-! Step H1 of the four-point cap reduction: under `NonCollinearFor 5`, a four-rich line
spanned by two distinct points of `T` meets `T` in exactly four points.
Upper bound from the five-point non-collinearity, lower bound from four-richness. -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1.H1 := by
  intro T hnc x hx y hy hxy hL4
  have hle :=
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1.FourPointCap.line_pts_card_le_four
      T hnc hx hy hxy
  have hge :=
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1.FourPointCap.four_le_line_pts_card
      T hL4
  omega
