import UpRecordLayers

/-! Collect square targets over a set of non-square sources. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y r u k h b H : ℕ} {Q : Finset ℕ}

variable {f : ℕ → ℕ} {X : Finset ℕ}

def otherRows (n : ℕ) := n.primeFactors \ squares n

theorem near_origin (hx : x ∈ boundary n) (hbig : 13 < x) :
    ∃ y ∈ otherRows n, ∃ H, x ∈ twoLayers n H y := by
  obtain ⟨hs,h⟩ := mem_filter.mp hx
  have hnear : shortInput n x := h.resolve_left (by omega) |>.resolve_left (by omega)
  obtain ⟨p,hp,hp'⟩ := hnear
  have hpn := (mem_filter.mp hp).1
  by_cases ha : n.factorization p = 2
  · obtain ⟨y,hy,hy'⟩ := hp'.resolve_left (not_not.mpr ha)
    have hyo : y ∈ otherRows n :=
      mem_sdiff.mpr ⟨(mem_filter.mp hy).1,fun h => hy' (mem_filter.mp h).2⟩
    exact ⟨y,hyo,deg y p,mem_filter.mpr ⟨hs,Or.inr ⟨p,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hpn,ha⟩,hy,le_rfl⟩,(mem_filter.mp hp).2⟩⟩⟩
  have hpo : p ∈ otherRows n := mem_sdiff.mpr ⟨hpn,fun h => ha (mem_filter.mp h).2⟩
  exact ⟨p,hpo,deg p x,mem_filter.mpr ⟨hs,Or.inl (mem_filter.mpr ⟨hs,hp,le_rfl⟩)⟩⟩

theorem below_le (hf : Forest n f) (hq : q ∈ belowSet n f k x) : q ≤ x := by
  induction k generalizing x with
  | zero => rw [belowSet,mem_singleton] at hq; exact hq.le
  | succ k ih =>
    rw [belowSet] at hq
    rcases mem_union.mp hq with h|h
    · exact (mem_singleton.mp h).le
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp h
    exact (ih h).trans (kid_edge hf hp).2.2.le

theorem square_origin (hn : n.Perfect) (hf : Forest n f)
    (hq : q ∈ squares n) (hbig : 13 < q) :
    ∃ y ∈ otherRows n, ∃ H, ∃ x ∈ twoLayers n H y, q ∈ belowSet n f n x := by
  by_cases hb : q ∈ block n
  · obtain ⟨x,hx,he⟩ := forest_root hf hb
    obtain ⟨y,hy,H,h⟩ := near_origin (rim_boundary hn hx) (hbig.trans_le (below_le hf he))
    exact ⟨y,hy,H,x,h,below_mono n f x (Nat.sub_le _ _) he⟩
  obtain ⟨y,hy,H,h⟩ := near_origin (others_boundary hn (mem_sdiff.mpr ⟨hq,hb⟩)) hbig
  exact ⟨y,hy,H,q,h,self_below _ _ _ _⟩

theorem any_tree (hn : n.Perfect) (hf : Forest n f) (Q : Finset ℕ) (k x : ℕ) :
    volume (Q ∩ belowSet n f k x) ≤ (x+1)^score n f Q k x := by
  by_cases hx : x ∈ block n
  · exact volume_tree hn hf hx Q k
  have he : kids n f x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h,rfl⟩ := mem_filter.mp hp
    exact hx (hf p h).1
  cases k with
  | zero => rw [belowSet,score,volume_tag]
  | succ k => simp [belowSet,score,he,volume_tag]

/-- Different heads may use different first steps and different returns.
The tree score is computed only for the assigned family Q. -/
theorem anchor_count (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    (hx : x ∈ n.primeFactors) (hH : 0 < H)
    (hr : ∀ q ∈ Q, ∃ r ∈ twoLayers n H x, q ∈ belowSet n f n r)
    (hs : ∀ r ∈ twoLayers n H x, score n f Q n r ≤ b)
    (hw : ∀ q ∈ Q, backWithin D n q x k) :
    Q.card ≤ 3 * indexSum H * b * k := by
  have hsub : Q ⊆ (twoLayers n H x).biUnion (fun r => Q ∩ belowSet n f n r) := by
    intro q hq
    obtain ⟨r,hrr,hd⟩ := hr q hq
    exact mem_biUnion.mpr ⟨r,hrr,mem_inter.mpr ⟨hq,hd⟩⟩
  have hu : volume Q ≤ (x+1)^(3 * indexSum H * b) := by
    refine (prod_le_prod_of_subset_of_one_le (f := fun q => q+1) hsub
      (fun _ _ _ => Nat.succ_pos _)).trans ((volume_join _ _).trans ?_)
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left (two_layer_cap ho hn hx hH) b)
    rw [volume,← prod_pow]
    exact prod_le_prod fun r h => (any_tree hn hf Q n r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (hs r h))
  have hl := pow_card_le_prod Q (fun q => (q+1)^k) (x+1)
    (fun _ hq => shifted_return ho (hw _ hq))
  rw [prod_pow] at hl
  have hu' := Nat.pow_le_pow_left hu k
  rw [← pow_mul] at hu'
  exact (Nat.pow_le_pow_iff_right (Nat.succ_lt_succ
    (Nat.prime_of_mem_primeFactors hx).pos)).mp (hl.trans hu')

/-- Independent of the sizes and exponents of the chosen non-square sources. -/
theorem mixed_count (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    (hX : X ⊆ otherRows n) (hH : 0 < H) {claims : ℕ → Finset ℕ}
    (hcover : ∀ q ∈ targets D n ∩ squares n, 13 < q → ∃ x ∈ X, q ∈ claims x)
    (hr : ∀ x ∈ X, ∀ q ∈ claims x, ∃ r ∈ twoLayers n H x, q ∈ belowSet n f n r)
    (hs : ∀ x ∈ X, ∀ r ∈ twoLayers n H x, score n f (claims x) n r ≤ b)
    (hw : ∀ x ∈ X, ∀ q ∈ claims x, backWithin D n q x k) :
    (targets D n).card ≤ (targets D n \ squares n).card + 3 +
      X.card * (3 * indexSum H * b * k) := by
  let tiny : Finset ℕ := {7,11,13}
  have ht : tiny.card = 3 := by decide
  have hsub : targets D n ⊆ (targets D n \ squares n) ∪ tiny ∪ X.biUnion claims := by
    intro q hq
    by_cases ha : q ∈ squares n
    · by_cases hl : 13 < q
      · exact mem_union_right _ (mem_biUnion.mpr (hcover q (mem_inter.mpr ⟨hq,ha⟩) hl))
      have hh := (mem_filter.mp hq).1
      have hp := Nat.prime_of_mem_primeFactors hh
      have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hh)
      obtain ⟨p,e⟩ := (mem_filter.mp hq).2
      obtain ⟨_,hd,hod⟩ := edge_lengths e hp
      have hdeg := e.2.2.2.1
      have hbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
      have small : ∀ i < 14, Nat.Prime i → i % 2 = 1 → i = 3 ∨ i = 5 ∨ i ∈ tiny :=
        by decide +kernel
      apply mem_union_left
      apply mem_union_right
      have hh' := small q (by omega) hp (Nat.odd_iff.mp hodd)
      have hdodd := Nat.odd_iff.mp hod
      by_contra hne
      have h35 : q = 3 ∨ q = 5 := hh'.imp_right (fun h => h.resolve_right hne)
      have he : deg p q = 3 := by omega
      rw [he] at hd
      omega
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hq,ha⟩))
  have h1 := card_union_le (targets D n \ squares n) tiny
  rw [ht] at h1
  apply (card_le_card hsub).trans
  exact (card_union_le _ _).trans (Nat.add_le_add h1 (card_biUnion_le_card_mul _ _ _
    fun x hx => anchor_count ho hn hf (mem_sdiff.mp (hX hx)).1 hH (hr x hx) (hs x hx) (hw x hx)))

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.near_origin
#print axioms UpwardOrder.Family385.below_le
#print axioms UpwardOrder.Family385.square_origin
#print axioms UpwardOrder.Family385.any_tree
#print axioms UpwardOrder.Family385.anchor_count
#print axioms UpwardOrder.Family385.mixed_count
