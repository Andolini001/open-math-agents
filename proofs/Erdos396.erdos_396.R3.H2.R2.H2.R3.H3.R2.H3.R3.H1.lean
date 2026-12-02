import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3

/-! `p ^ (k + 1)` divides `n + 1` and `p ≤ k + 1`. For `i ≤ k` the two numbers `n - i` and `i + 1`
differ by a multiple of `p ^ (k + 1)`, and the smaller one is below `p ^ (k + 1)`, so they have the
same `p`-adic valuation. The sum is therefore the valuation of `(k + 1)!`, which is at most `k + 1`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3.H1 := by
  intro k n p hp hkn hpk hdvd
  haveI : Fact p.Prime := Fact.mk hp
  have hpp : k + 1 < p ^ (k + 1) := by
    have h1 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le _
    have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    omega
  have hper : ∀ i < k + 1, padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    have hik : i ≤ k := by omega
    set e := padicValNat p (i + 1) with he
    have hpos : 0 < i + 1 := by omega
    have h1 : p ^ e ∣ i + 1 := (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).mpr le_rfl
    have hek : e ≤ k := by
      by_contra h
      have hmono : p ^ (k + 1) ∣ p ^ e := pow_dvd_pow p (by omega)
      have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd hpos (hmono.trans h1)
      omega
    have hdvdN : p ^ e ∣ n + 1 := (pow_dvd_pow p (by omega : e ≤ k + 1)).trans hdvd
    have hni : 0 < n - i := by omega
    have hlow : e ≤ padicValNat p (n - i) := by
      refine (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mp ?_
      have hsub := Nat.dvd_sub hdvdN h1
      rwa [show n + 1 - (i + 1) = n - i by omega] at hsub
    have hhigh : padicValNat p (n - i) ≤ e := by
      by_contra h
      have hge : e + 1 ≤ padicValNat p (n - i) := by omega
      have hd1 : p ^ (e + 1) ∣ n - i := (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mpr hge
      have hd2 : p ^ (e + 1) ∣ n + 1 := (pow_dvd_pow p (by omega : e + 1 ≤ k + 1)).trans hdvd
      have hd3 : p ^ (e + 1) ∣ i + 1 := by
        have hsub := Nat.dvd_sub hd2 hd1
        rwa [show n + 1 - (n - i) = i + 1 by omega] at hsub
      have := (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).mp hd3
      omega
    omega
  have hfact : ∀ m : ℕ, padicValNat p (Nat.factorial m) = ∑ i ∈ Finset.range m, padicValNat p (i + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, padicValNat.mul (by positivity) (Nat.factorial_ne_zero m), ih,
        Finset.sum_range_succ]
      omega
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      = ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) :=
        Finset.sum_congr rfl fun i hi => hper i (by simpa using hi)
    _ = padicValNat p (Nat.factorial (k + 1)) := (hfact (k + 1)).symm
    _ ≤ k + 1 := padicValNat_factorial_le p (k + 1)
