import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2

/-!
# Rank-minimal independent sets

Let `F` be triangle-free on `n` vertices and let `r` be a rank function on its vertices.
An independent set of size `H n` with the least rank sum admits no trade: if a vertex `x`
of the set has a lower-ranked `F`-neighbour `p` with no other neighbour in the set, then
replacing `x` by `p` keeps the set independent and of the same size while lowering the rank
sum.  This proves hypothesis `H1` of the reduction.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.Erdos151Rank

lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk ⊥ (cliqueFree_bot (by norm_num))
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := hnonempty.csSup_mem hfinite
  exact hmem F hF

theorem rank_indep (n : ℕ) (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3)
    (r : Fin n → ℕ) :
    ∃ J : Finset (Fin n), F.IsIndepSet (J : Set (Fin n)) ∧ Erdos151.H n ≤ J.card ∧
      ∀ x ∈ J, ∀ p, F.Adj x p → r p < r x → ∃ q ∈ J, q ≠ x ∧ F.Adj p q := by
  classical
  obtain ⟨J₀, hJ₀ind, hJ₀card⟩ := H_attained F hF
  let T : Finset (Finset (Fin n)) :=
    Finset.univ.powerset.filter (fun J => F.IsIndepSet (J : Set (Fin n)) ∧ J.card = Erdos151.H n)
  have hT : T.Nonempty := by
    refine ⟨J₀, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, hJ₀ind, hJ₀card⟩
  obtain ⟨J, hJT, hmin⟩ := Finset.exists_min_image T (fun J => ∑ x ∈ J, r x) hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hJT
  obtain ⟨-, hind, hcard⟩ := hJT
  refine ⟨J, hind, hcard.ge, ?_⟩
  intro x hx p hxp hr
  by_contra hno
  push Not at hno
  have hpJ : p ∉ J := fun hp => hind hx hp hxp.ne hxp
  let J' := insert p (J.erase x)
  have hind' : F.IsIndepSet (J' : Set (Fin n)) := by
    rw [SimpleGraph.isIndepSet_iff, Set.Pairwise]
    intro a ha b hb hab
    simp only [J', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_diff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | ⟨haJ, hax⟩
    · rcases hb with rfl | ⟨hbJ, hbx⟩
      · exact absurd rfl hab
      · exact hno b hbJ hbx
    · rcases hb with rfl | ⟨hbJ, hbx⟩
      · exact fun h => hno a haJ hax (F.adj_symm h)
      · exact hind haJ hbJ hab
  have hJ'card : J'.card = Erdos151.H n := by
    rw [show J' = insert p (J.erase x) from rfl, Finset.card_insert_of_notMem (by simp [hpJ]),
      Finset.card_erase_add_one hx, hcard]
  have hJ'T : J' ∈ T := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, hind', hJ'card⟩
  have hJ'sum : ∑ y ∈ J', r y = r p + ∑ y ∈ J.erase x, r y := by
    rw [show J' = insert p (J.erase x) from rfl, Finset.sum_insert (by simp [hpJ])]
  have hJsum : ∑ y ∈ J, r y = r x + ∑ y ∈ J.erase x, r y := by
    rw [← Finset.sum_erase_add _ _ hx, Nat.add_comm]
  have hlt : ∑ y ∈ J', r y < ∑ y ∈ J, r y := by
    rw [hJ'sum, hJsum]
    omega
  exact not_lt_of_ge (hmin J' hJ'T) hlt

end OMA.Erdos151Rank

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2.H1 :=
  OMA.Erdos151Rank.rank_indep
