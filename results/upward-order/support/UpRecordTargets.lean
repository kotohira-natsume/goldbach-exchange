import UpRecordTree

/-! A cardinality estimate for the actual target set at every D. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y r u k h b H : ℕ} {Q : Finset ℕ}

variable {f : ℕ → ℕ}

def squareHeads (D n : ℕ) := targets D n ∩ block n

theorem tagged_internal (ho : Odd n) (hf : Forest n f)
    (hq : q ∈ squareHeads D n) (hi : q ∈ inside n (block n)) :
    2*q < f q ∧ (f q ∈ sources 3 n → 6*q < f q) := by
  obtain ⟨ht,hb⟩ := mem_inter.mp hq
  obtain ⟨hh,p,e⟩ := mem_filter.mp ht
  have hp := (mem_filter.mp e.1).1
  have hd := edge_row e
  have hp' := (mem_filter.mp hi).2 (mem_filter.mpr ⟨hp,hd⟩)
  obtain ⟨hx,hdiv,hlt⟩ := hf q hi
  have h := e.2.2.2.2.2
  have hne : p ≠ f q := by omega
  exact ⟨second_far ho hp' hx hh h hne hd hdiv,
    active_far ho hp' hx hh h hne hd hdiv⟩

theorem interface_size (hn : n.Perfect) :
    (rim n (block n)).card + (squares n \ block n).card ≤ (boundary n).card := by
  have hd : Disjoint (rim n (block n)) (squares n \ block n) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (rim_boundary hn) (others_boundary hn))

theorem head_split (D n : ℕ) :
    (targets D n).card ≤ (targets D n \ squares n).card +
      (squares n \ block n).card + (squareHeads D n).card := by
  have hs : targets D n ⊆
      (targets D n \ squares n) ∪ (squares n \ block n) ∪ squareHeads D n := by
    intro q hq
    simp only [mem_union,mem_sdiff,squareHeads,mem_inter]
    tauto
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem target_sum (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    {K : ℕ → ℕ}
    (hw : ∀ x ∈ rim n (block n), ∀ q ∈ squareHeads D n ∩ belowSet n f n x,
      backWithin D n q x (K x)) :
    (targets D n).card ≤ (targets D n \ squares n).card +
      (squares n \ block n).card +
      ∑ x ∈ rim n (block n), score n f (squareHeads D n) n x * K x :=
  (head_split D n).trans (Nat.add_le_add_left
    (forest_count ho hn hf (show squareHeads D n ⊆ block n from inter_subset_right) hw) _)

theorem target_cap (ho : Odd n) (hn : n.Perfect) (hf : Forest n f) (hpos : 0 < b*k)
    (hs : ∀ x ∈ rim n (block n), ∀ a, ScorePath n f (squareHeads D n) x a → a ≤ b)
    (hw : ∀ x ∈ rim n (block n), ∀ q ∈ squareHeads D n ∩ belowSet n f n x,
      backWithin D n q x k) :
    (targets D n).card ≤ (targets D n \ squares n).card + (boundary n).card * (b*k) := by
  have hh := forest_cap ho hn hf (show squareHeads D n ⊆ block n from inter_subset_right) hs hw
  have hc := Nat.mul_le_mul_right (b*k) (interface_size hn)
  rw [add_mul] at hc
  have hcomp := Nat.le_mul_of_pos_right (squares n \ block n).card hpos
  have ht := head_split D n
  omega

/-- Any failure of the cardinality cap exposes a single expensive
descending path or a head with no sufficiently cheap return to its root. -/
theorem target_obstruction (ho : Odd n) (hn : n.Perfect) (hpos : 0 < b*k)
    (h : (targets D n \ squares n).card + (boundary n).card * (b*k) < (targets D n).card) :
    ∃ f, Forest n f ∧
      ((∃ x ∈ rim n (block n), ∃ a, ScorePath n f (squareHeads D n) x a ∧ b < a) ∨
       ∃ x ∈ rim n (block n), ∃ q ∈ squareHeads D n ∩ belowSet n f n x,
         ¬ backWithin D n q x k) := by
  obtain ⟨f,hf⟩ := forest_exists ho hn
  refine ⟨f,hf,?_⟩
  by_contra! bad
  exact (target_cap ho hn hf hpos bad.1 bad.2).not_gt h

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.tagged_internal
#print axioms UpwardOrder.Family385.interface_size
#print axioms UpwardOrder.Family385.head_split
#print axioms UpwardOrder.Family385.target_sum
#print axioms UpwardOrder.Family385.target_cap
#print axioms UpwardOrder.Family385.target_obstruction
