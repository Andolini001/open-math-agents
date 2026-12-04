import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R1
import Mathlib

/-! Successive square factors compose into a single square factor. -/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R1.H2 := by
  intro s hs n
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨q, hq⟩ := hs n
      exact ⟨t * q, by rw [ht, hq]; ring⟩
