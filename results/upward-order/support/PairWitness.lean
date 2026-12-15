import PairForest
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y z r t b k H : ℕ} {Q S : Finset ℕ} {f : ℕ → ℕ}

theorem parent_in_tree (hf : Forest n f) (hz : z ∈ belowSet n f t x) (hne : z ≠ x) :
    z < f z ∧ f z ∈ belowSet n f t x := by
  induction t generalizing x with
  | zero => exact (hne (mem_singleton.mp hz)).elim
  | succ t ih =>
    rw [belowSet] at hz ⊢
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp ((mem_union.mp hz).resolve_left fun e => hne (mem_singleton.mp e))
    by_cases he : z = y
    · subst y
      exact ⟨(hf z (mem_filter.mp hy).1).2.2,mem_union_left _ (mem_singleton.mpr (mem_filter.mp hy).2)⟩
    obtain ⟨hl,hp⟩ := ih h he
    exact ⟨hl,mem_union_right _ (mem_biUnion.mpr ⟨y,hy,hp⟩)⟩

theorem sibling_disjoint (hf : Forest n f) (hy : y ∈ kids n f x) (hz : z ∈ kids n f x)
    (hne : z ≠ y) (k : ℕ) :
    Disjoint (belowSet n f k y) (belowSet n f k z) := by
  have hyx := (kid_edge hf hy).2.2
  have hzx := (kid_edge hf hz).2.2
  apply disjoint_left.mpr
  intro u hu hv
  suffices ∀ a : ℕ, ∀ w ∈ belowSet n f k y, w ∈ belowSet n f k z → x ≤ w+a → False from
    this x u hu hv (by omega)
  intro a
  induction a with
  | zero =>
    intro w hw _ h
    have := below_le hf hw
    omega
  | succ a ih =>
    intro w hw hv' h
    by_cases e : w = y
    · subst w
      have hl := below_le hf (parent_in_tree hf hv' hne.symm).2
      rw [(mem_filter.mp hy).2] at hl
      omega
    obtain ⟨hl,hp⟩ := parent_in_tree hf hw e
    by_cases e' : w = z
    · subst w
      have hm := below_le hf hp
      rw [(mem_filter.mp hz).2] at hm
      omega
    exact ih (f w) hp (parent_in_tree hf hv' e').2 (by omega)

/-- The selected subtree uses at most one branch at an active vertex,
and at most two branches everywhere else. -/
inductive Pruned (n : ℕ) (f : ℕ → ℕ) (Q : Finset ℕ) : ℕ → Finset ℕ → Prop where
  | leaf (x : ℕ) : Pruned n f Q x (Q ∩ {x})
  | one {x y A} (hy : y ∈ kids n f x) (ha : Pruned n f Q y A) :
      Pruned n f Q x ((Q ∩ {x}) ∪ A)
  | two {x y z A B} (hx : x ∉ sources 3 n) (hy : y ∈ kids n f x) (hz : z ∈ kids n f x)
      (hne : z ≠ y) (ha : Pruned n f Q y A) (hb : Pruned n f Q z B) :
      Pruned n f Q x ((Q ∩ {x}) ∪ (A ∪ B))

theorem root_card (Q : Finset ℕ) (x : ℕ) : (Q ∩ {x}).card = tag Q x := by
  by_cases h : x ∈ Q
  · simp [tag,h]
  · have he : Q ∩ {x} = ∅ := by ext; simp; grind
    simp [tag,h,he]

theorem pair_witness (hf : Forest n f) (Q : Finset ℕ) (k x : ℕ) :
    ∃ A ⊆ Q ∩ belowSet n f k x, Pruned n f Q x A ∧ A.card = pairScore n f Q k x := by
  induction k generalizing x with
  | zero => exact ⟨_,Subset.rfl,.leaf x,root_card Q x⟩
  | succ k ih =>
    let S := kids n f x
    let g := pairScore n f Q k
    have add (A : Finset ℕ) (hA : A ⊆ S.biUnion (fun y => Q ∩ belowSet n f k y)) :
        (Q ∩ {x}) ∪ A ⊆ Q ∩ belowSet n f (k+1) x ∧
        ((Q ∩ {x}) ∪ A).card = tag Q x + A.card := by
      rw [belowSet,inter_union_distrib_left,inter_biUnion]
      refine ⟨union_subset_union Subset.rfl hA,?_⟩
      rw [card_union_of_disjoint,root_card]
      apply disjoint_left.mpr
      intro u hu hv
      obtain rfl := mem_singleton.mp (mem_inter.mp hu).2
      obtain ⟨v,hv,hw⟩ := mem_biUnion.mp (hA hv)
      exact (kid_edge hf hv).2.2.not_ge (below_le hf (mem_inter.mp hw).2)
    rw [pairScore]
    by_cases hs : S.Nonempty
    · obtain ⟨y,hy,hmax⟩ := exists_mem_eq_sup S hs g
      obtain ⟨A,ha,pa,ca⟩ := ih y
      have hA := ha.trans (subset_biUnion_of_mem (fun z => Q ∩ belowSet n f k z) hy)
      by_cases h : bestTwo n x S g = g y
      · exact ⟨_,(add A hA).1,.one hy pa,(add A hA).2.trans
          (congrArg (tag Q x + ·) (ca.trans h.symm))⟩
      have hx : x ∉ sources 3 n := fun hx => h (by rw [bestTwo,ite_eq_left hx,hmax])
      have hm := best_exact g hy hmax hx
      have hn : (S.erase y).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty.mp he,sup_empty,Nat.bot_eq_zero,add_zero] at hm
        exact h hm
      obtain ⟨z,hz,hz'⟩ := exists_mem_eq_sup _ hn g
      obtain ⟨hne,hzs⟩ := mem_erase.mp hz
      obtain ⟨B,hb,pb,cb⟩ := ih z
      have hB := hb.trans (subset_biUnion_of_mem (fun u => Q ∩ belowSet n f k u) hzs)
      obtain ⟨sub,eq⟩ := add _ (union_subset hA hB)
      refine ⟨_,sub,.two hx hy hzs hne pa pb,?_⟩
      have hd := Disjoint.mono (ha.trans inter_subset_right) (hb.trans inter_subset_right)
        (sibling_disjoint hf hy hzs hne k)
      change _ = tag Q x + bestTwo n x S g
      rw [eq,card_union_of_disjoint hd,ca,cb,hm,hz']
    · have he : kids n f x = ∅ := not_nonempty_iff_eq_empty.mp hs
      refine ⟨Q ∩ {x},?_,.leaf x,?_⟩
      · rw [belowSet]; exact inter_subset_inter Subset.rfl subset_union_left
      · simp [root_card,bestTwo,he]

theorem pair_le_card (hf : Forest n f) (Q : Finset ℕ) (k x : ℕ) :
    pairScore n f Q k x ≤ (Q ∩ belowSet n f k x).card := by
  obtain ⟨_,hs,_,he⟩ := pair_witness hf Q k x
  exact he.ge.trans (card_le_card hs)

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.parent_in_tree
#print axioms UpwardOrder.Family385.sibling_disjoint
#print axioms UpwardOrder.Family385.root_card
#print axioms UpwardOrder.Family385.pair_witness
#print axioms UpwardOrder.Family385.pair_le_card
