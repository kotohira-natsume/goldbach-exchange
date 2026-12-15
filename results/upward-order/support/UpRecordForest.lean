import UpRecordCharge
import UpShareBoundary

/-! A descending forest on all square rows that are 1 modulo 3. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y r u k h b H : ℕ} {Q : Finset ℕ}

variable {f : ℕ → ℕ} {A B : Finset ℕ}

def Forest (n : ℕ) (f : ℕ → ℕ) :=
  ∀ q ∈ inside n (block n), f q ∈ block n ∧ q ∣ row n (f q) ∧ q < f q

theorem forest_exists (ho : Odd n) (hn : n.Perfect) : ∃ f, Forest n f := by
  have hh : ∀ q ∈ inside n (block n),
      ∃ x ∈ block n, q ∣ row n x ∧ q < x := by
    intro q hq
    obtain ⟨x,hx,ht,_⟩ := feeder_growth ho hn (Subset.refl (block n)) hq
    exact ⟨x,(mem_filter.mp hq).2 hx,(mem_filter.mp hx).2,by omega⟩
  choose! f hf using hh
  exact ⟨f,hf⟩

def kids (n : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  (inside n (block n)).filter fun q => f q = x

theorem kid_edge (hf : Forest n f) (hq : q ∈ kids n f x) :
    q ∈ block n ∧ q ∣ row n x ∧ q < x := by
  obtain ⟨h,rfl⟩ := mem_filter.mp hq
  exact ⟨(mem_filter.mp h).1,(hf q h).2⟩

def belowSet (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → Finset ℕ
  | 0, x => {x}
  | t+1, x => {x} ∪ (kids n f x).biUnion (belowSet n f t)

theorem self_below (n : ℕ) (f : ℕ → ℕ) (k x : ℕ) : x ∈ belowSet n f k x := by
  cases k <;> simp [belowSet]

theorem below_mono (n : ℕ) (f : ℕ → ℕ) (x : ℕ) {t : ℕ} (h : k ≤ t) :
    belowSet n f k x ⊆ belowSet n f t x := by
  induction k generalizing t x with
  | zero => rw [belowSet]; exact singleton_subset_iff.mpr (self_below _ _ _ _)
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [belowSet,belowSet]
      apply union_subset_union (Subset.refl _)
      intro q hq
      obtain ⟨p,hp,he⟩ := mem_biUnion.mp hq
      exact mem_biUnion.mpr ⟨p,hp,ih p (by omega : k ≤ t) he⟩

theorem forest_root (hf : Forest n f) {q : ℕ} (hq : q ∈ block n) :
    ∃ x ∈ rim n (block n), q ∈ belowSet n f (n-q) x := by
  by_cases hi : q ∈ inside n (block n)
  · obtain ⟨hx,_,hlt⟩ := hf q hi
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp
      (mem_filter.mp hx).1).2.2) (Nat.dvd_of_mem_primeFactors (mem_filter.mp hx).1)
    obtain ⟨x,hr,he⟩ := forest_root hf hx
    have hstep : ∀ {t z}, f q ∈ belowSet n f t z → q ∈ belowSet n f (t+1) z := by
      intro t
      induction t with
      | zero =>
        intro z h
        rw [belowSet,mem_singleton] at h
        subst z
        rw [belowSet]
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨q,mem_filter.mpr ⟨hi,rfl⟩,self_below _ _ _ _⟩)
      | succ t ih =>
        intro z h
        rw [belowSet] at h ⊢
        rcases mem_union.mp h with h|h
        · obtain rfl := mem_singleton.mp h
          exact mem_union_right _ (mem_biUnion.mpr
            ⟨q,mem_filter.mpr ⟨hi,rfl⟩,self_below _ _ _ _⟩)
        obtain ⟨p,hp,h'⟩ := mem_biUnion.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,ih h'⟩)
    exact ⟨x,hr,below_mono n f x (by omega : n-f q+1 ≤ n-q) (hstep he)⟩
  · exact ⟨q,mem_sdiff.mpr ⟨hq,hi⟩,self_below _ _ _ _⟩
termination_by n-q
decreasing_by omega

theorem volume_union (A B : Finset ℕ) : volume (A ∪ B) ≤ volume A * volume B := by
  have hp := volume_pos (A ∩ B)
  exact (Nat.le_mul_of_pos_right (volume (A ∪ B)) hp).trans
    (prod_union_inter (f := fun q : ℕ => q+1)).le

theorem volume_join (A : Finset ℕ) (g : ℕ → Finset ℕ) :
    volume (A.biUnion g) ≤ ∏ p ∈ A, volume (g p) := by
  induction A using Finset.induction_on with
  | empty => simp [volume]
  | @insert p S hp ih =>
    rw [show (insert p S).biUnion g = g p ∪ S.biUnion g by ext; simp,prod_insert hp]
    exact (volume_union _ _).trans (Nat.mul_le_mul_left _ ih)

def branchCost (n : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  if (kids n f x).card ≤ 1 then 1 else toll n x

theorem branch_cap (hn : n.Perfect) (hf : Forest n f) (hx : x ∈ block n) :
    volume (kids n f x) ≤ (x+1)^branchCost n f x := by
  unfold branchCost
  split
  · next h =>
      have hle := prod_le_pow_card (kids n f x) (fun q => q+1) (x+1)
        (fun _ hq => Nat.add_le_add_right (kid_edge hf hq).2.2.le 1)
      exact hle.trans (Nat.pow_le_pow_right (by omega) h)
  · exact (volume_cap hn hx (fun _ hq => kid_edge hf hq)).le

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.forest_exists
#print axioms UpwardOrder.Family385.kid_edge
#print axioms UpwardOrder.Family385.self_below
#print axioms UpwardOrder.Family385.below_mono
#print axioms UpwardOrder.Family385.forest_root
#print axioms UpwardOrder.Family385.volume_union
#print axioms UpwardOrder.Family385.volume_join
#print axioms UpwardOrder.Family385.branch_cap
