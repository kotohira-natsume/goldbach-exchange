import UpSharePeak
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def squares (n : ℕ) := n.primeFactors.filter fun p => n.factorization p = 2
def boundary (n : ℕ) := (squares n).filter fun q =>
  q = 3 ∨ q = 13 ∨ shortInput n q

variable {n q D : ℕ} {S T : Finset ℕ}

theorem square_nonneg (hs : S ⊆ squares n) : 0 ≤ W S :=
  sum_nonneg fun _ h => w_nonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp (hs h)).1)

theorem square_mono (h : S ⊆ T) (ht : T ⊆ squares n) : W S ≤ W T :=
  sum_le_sum_of_subset_of_nonneg h fun _ hy _ =>
    w_nonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp (ht hy)).1)

theorem block_square (n : ℕ) : block n ⊆ squares n :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem rim_boundary (hn : n.Perfect) : rim n (block n) ⊆ boundary n := by
  intro q hq
  have hb := (mem_sdiff.mp hq).1
  have hs := (block_square n) hb
  obtain ⟨x,hx,he⟩ := rim_source hq
  refine mem_filter.mpr ⟨hs,Or.inr ?_⟩
  by_cases hz : zone n x
  · have h3 := (zone_class hz).resolve_right he
    subst x
    exact Or.inl (three_destination hz (mem_filter.mp hs).1 (mem_filter.mp hx).2)
  exact Or.inr (input_from_outside hn hx hz)

theorem others_boundary (hn : n.Perfect) : squares n \ block n ⊆ boundary n := by
  intro q hq
  obtain ⟨hs,hne⟩ := mem_sdiff.mp hq
  refine mem_filter.mpr ⟨hs,?_⟩
  have h := (mem_filter.mp hs).1
  obtain ⟨p,hp⟩ := has_feed hn h
  by_cases ha : n.factorization p = 2
  · exact Or.inl ((zone_class ⟨h,(mem_filter.mp hs).2,p,hp,ha⟩).resolve_right hne)
  exact Or.inr (Or.inr ⟨p,hp,Or.inl ha⟩)

theorem rim_plus_others (hn : n.Perfect) :
    W (rim n (block n)) + W (squares n \ block n) ≤ W (boundary n) := by
  have hd : Disjoint (rim n (block n)) (squares n \ block n) :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1)
  have hh := square_mono (union_subset (rim_boundary hn) (others_boundary hn))
    (filter_subset _ _ : boundary n ⊆ squares n)
  unfold W at *
  rwa [sum_union hd] at hh

theorem square_cut (ho : Odd n) (hn : n.Perfect) :
    W (squares n) + 7*W (linked n (block n)) + 128*W (fastLinked n (block n)) +
      4*W (block n ∩ sources 3 n) ≤ 9*W (boundary n) := by
  have hh := weighted_cut ho hn (Subset.rfl : block n ⊆ block n)
  have he : W (squares n \ block n) + W (block n) = W (squares n) :=
    sum_sdiff (block_square n)
  have hpos := square_nonneg (sdiff_subset : squares n \ block n ⊆ squares n)
  linarith [rim_plus_others hn]

theorem marked_square_cut (ho : Odd n) (hn : n.Perfect) (D : ℕ) :
    W (targets D n ∩ squares n) + 16*W (fastLinked n (block n)) +
      W (block n ∩ sources 3 n) / 2 ≤ 2*W (boundary n) := by
  have hsub : (targets D n ∩ squares n) \ (targets D n ∩ block n) ⊆
      squares n \ block n := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_sdiff.mp hq
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun he => h' (mem_inter.mpr ⟨(mem_inter.mp h).1,he⟩)⟩
  have hle := square_mono hsub sdiff_subset
  have he : W ((targets D n ∩ squares n) \ (targets D n ∩ block n)) +
      W (targets D n ∩ block n) = W (targets D n ∩ squares n) :=
    sum_sdiff (inter_subset_inter Subset.rfl (block_square n))
  have hpos := square_nonneg (sdiff_subset : squares n \ block n ⊆ squares n)
  linarith [rim_plus_others hn,target_pay ho hn (Subset.rfl : block n ⊆ block n) D]

theorem marked_cut (ho : Odd n) (hn : n.Perfect) (D : ℕ) :
    W (targets D n) ≤ W (targets D n \ squares n) + 2*W (boundary n) := by
  have h1 := W_nonneg (inter_subset_left : block n ∩ sources 3 n ⊆ block n)
  have hf : fastLinked n (block n) ⊆ block n :=
    (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
  have he : W (targets D n \ squares n) + W (targets D n ∩ squares n) = W (targets D n) :=
    by
      have eq : targets D n \ squares n = targets D n \ (targets D n ∩ squares n) := by
        ext q
        simp only [mem_sdiff,mem_inter]
        tauto
      rw [eq]
      exact sum_sdiff inter_subset_left
  linarith [marked_square_cut ho hn D,W_nonneg hf]

#print axioms square_nonneg
#print axioms square_mono
#print axioms block_square
#print axioms rim_boundary
#print axioms others_boundary
#print axioms rim_plus_others
#print axioms square_cut
#print axioms marked_square_cut
#print axioms marked_cut
end
end UpwardOrder.Family385
