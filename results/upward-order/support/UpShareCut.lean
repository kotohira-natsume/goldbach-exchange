import UpShareRow
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

variable {n D q : ℕ} {U V : Finset ℕ}

theorem W_mono (h : U ⊆ V) (hs : V ⊆ block n) : W U ≤ W V :=
  sum_le_sum_of_subset_of_nonneg h (fun _ hv _ => w_nonneg (block_prime (hs hv)))

theorem W_nonneg (hs : U ⊆ block n) : 0 ≤ W U :=
  sum_nonneg fun _ h => w_nonneg (block_prime (hs h))

theorem total_debit (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n) :
    ∑ q ∈ inside n U, rate n q * w q ≤ ∑ x ∈ U, budget n x := by
  choose! f hf hfar hmore using (fun q hq => feeder_growth ho hn hs (q := q) hq)
  have hfu : ∀ q ∈ inside n U, f q ∈ U :=
    fun q hq => (mem_filter.mp hq).2 (hf q hq)
  rw [← sum_fiberwise_of_maps_to hfu]
  apply sum_le_sum
  intro x hx
  apply row_debit (hs hx)
  intro q hq
  obtain ⟨h,rfl⟩ := mem_filter.mp hq
  exact ⟨hs (mem_filter.mp h).1,hf q h,hfar q h,hmore q h⟩

theorem debit_eq (n : ℕ) (U : Finset ℕ) :
    ∑ q ∈ inside n U, rate n q * w q =
      9*W (inside n U) + 7*W (linked n U) + 128*W (fastLinked n U) := by
  unfold fastLinked linked W
  rw [filter_filter,sum_filter,sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  unfold rate fast
  split_ifs <;> ring

theorem budget_eq (n : ℕ) (U : Finset ℕ) :
    ∑ x ∈ U, budget n x = 8*W U - 4*W (U ∩ sources 3 n) := by
  have hu : U ∩ sources 3 n = U.filter fun x => x ∈ sources 3 n := by ext; simp
  unfold W budget
  rw [hu,sum_filter,mul_sum,mul_sum,sum_sub_distrib]
  simp only [mul_ite,mul_zero]

theorem weighted_cut (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n) :
    W U + 7*W (linked n U) + 128*W (fastLinked n U) + 4*W (U ∩ sources 3 n)
      ≤ 9*W (rim n U) := by
  have h := total_debit ho hn hs
  rw [debit_eq,budget_eq] at h
  have he : W (rim n U) + W (inside n U) = W U :=
    sum_sdiff (filter_subset _ _)
  linarith

theorem linked_pay (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n) :
    W (linked n U) + 16*W (fastLinked n U) + W (U ∩ sources 3 n) / 2 ≤ W (rim n U) := by
  have he : W (rim n U) + W (inside n U) = W U :=
    sum_sdiff (filter_subset _ _)
  have hh : W (linked n U) ≤ W (inside n U) :=
    W_mono (filter_subset _ _) ((filter_subset _ _).trans hs)
  linarith [weighted_cut ho hn hs]

theorem all_active (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n)
    (hu : U ⊆ sources 3 n) :
    36*W (linked n U) ≤ W U := by
  have eq : fastLinked n U = linked n U := by
    apply filter_true_of_mem
    intro q hq x hx _
    exact hu ((mem_filter.mp (mem_filter.mp hq).1).2 hx)
  have hi := weighted_cut ho hn hs
  rw [eq,inter_eq_left.mpr hu] at hi
  have he : W (rim n U) + W (inside n U) = W U :=
    sum_sdiff (filter_subset _ _)
  have hh : W (linked n U) ≤ W (inside n U) :=
    W_mono (filter_subset _ _) ((filter_subset _ _).trans hs)
  linarith

theorem target_inside (hq : q ∈ targets D n) (hi : q ∈ inside n U) :
    q ∈ linked n U := by
  obtain ⟨_,p,e⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hi,p,mem_filter.mpr ⟨(mem_filter.mp e.1).1,edge_row e⟩,e.2.2.2.2.2⟩

theorem target_pay (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n) (D : ℕ) :
    W (targets D n ∩ U) + 16*W (fastLinked n U) + W (U ∩ sources 3 n) / 2
      ≤ 2*W (rim n U) := by
  have hi : targets D n ∩ inside n U ⊆ linked n U :=
    fun _ h => target_inside (mem_inter.mp h).1 (mem_inter.mp h).2
  have h1 := W_mono hi ((filter_subset _ _).trans ((filter_subset _ _).trans hs))
  have h2 : (targets D n ∩ U) \ (targets D n ∩ inside n U) ⊆ rim n U := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_sdiff.mp hq
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun hq' => h' (mem_inter.mpr ⟨(mem_inter.mp h).1,hq'⟩)⟩
  have h3 := W_mono h2 (sdiff_subset.trans hs)
  have eq : W ((targets D n ∩ U) \ (targets D n ∩ inside n U)) +
      W (targets D n ∩ inside n U) = W (targets D n ∩ U) :=
    sum_sdiff (inter_subset_inter Subset.rfl (filter_subset _ _))
  linarith [linked_pay ho hn hs]

#print axioms W_mono
#print axioms W_nonneg
#print axioms total_debit
#print axioms debit_eq
#print axioms budget_eq
#print axioms weighted_cut
#print axioms linked_pay
#print axioms all_active
#print axioms target_inside
#print axioms target_pay
end
end UpwardOrder.Family385
