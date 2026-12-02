import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3

/-! If `p > k + 1` then at most one of the `k + 1` consecutive numbers `n, n - 1, ..., n - k` is
divisible by `p`, so all but at most one term of the sum vanish. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3.H3 := by
  intro k n p m hp hkn hkp hbound
  classical
  set S := (Finset.range (k + 1)).filter (fun i => p ∣ n - i) with hS
  have hsub : S ⊆ Finset.range (k + 1) := Finset.filter_subset _ _
  have hzero : ∀ x ∈ Finset.range (k + 1), x ∉ S → padicValNat p (n - x) = 0 := by
    intro x hx hxS
    refine padicValNat.eq_zero_of_not_dvd ?_
    intro hd
    exact hxS (hS ▸ Finset.mem_filter.mpr ⟨hx, hd⟩)
  have key : ∀ a ∈ S, ∀ b ∈ S, a < b → False := by
    intro a ha b hb hlt
    rw [hS] at ha hb
    obtain ⟨har, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbr, hb'⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_range] at har hbr
    have hdiff : p ∣ (n - a) - (n - b) := Nat.dvd_sub ha' hb'
    have hval : (n - a) - (n - b) = b - a := by omega
    rw [hval] at hdiff
    have hpos : 0 < b - a := by omega
    have hle : p ≤ b - a := Nat.le_of_dvd hpos hdiff
    omega
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key a ha b hb h
    · exact key b hb a ha h
  have hboundS : ∀ i ∈ S, padicValNat p (n - i) ≤ m := by
    intro i hi
    rw [hS] at hi
    obtain ⟨hir, hd⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range] at hir
    exact hbound i (by omega) hd
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      = ∑ i ∈ S, padicValNat p (n - i) := (Finset.sum_subset hsub hzero).symm
    _ ≤ ∑ _i ∈ S, m := Finset.sum_le_sum hboundS
    _ = S.card * m := by simp [Finset.sum_const]
    _ ≤ 1 * m := Nat.mul_le_mul_right m hcard
    _ = m := one_mul m
