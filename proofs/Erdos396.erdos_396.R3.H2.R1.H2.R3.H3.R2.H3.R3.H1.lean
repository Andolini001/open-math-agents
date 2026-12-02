import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3

/-! If `p` is a prime with `p ≤ k + 1` then `p` divides `(k + 1)!`, so the `(k + 1)`-st power of `p`
divides the `(k + 1)`-st power of the factorial and hence any multiple of it. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H1 := by
  intro k t p hp _ht hpk
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) (k + 1)) t
