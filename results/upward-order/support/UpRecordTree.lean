import UpRecordForest

/-! A maximum of path costs, with no sum over different branches. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y r u k h b H : ℕ} {Q : Finset ℕ}

variable {f : ℕ → ℕ}

def tag (Q : Finset ℕ) (x : ℕ) : ℕ := if x ∈ Q then 1 else 0

def score (n : ℕ) (f : ℕ → ℕ) (Q : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, x => tag Q x
  | t+1, x => tag Q x + branchCost n f x * (kids n f x).sup (score n f Q t)

theorem volume_tag (Q : Finset ℕ) (x : ℕ) :
    volume (Q ∩ {x}) = (x+1)^tag Q x := by
  by_cases hx : x ∈ Q
  · simp [volume,tag,hx]
  have he : Q ∩ {x} = ∅ := by ext p; simp; grind
  simp [he,volume,tag,hx]

theorem volume_tree (hn : n.Perfect) (hf : Forest n f) (hx : x ∈ block n)
    (Q : Finset ℕ) (k : ℕ) :
    volume (Q ∩ belowSet n f k x) ≤ (x+1)^score n f Q k x := by
  induction k generalizing x with
  | zero => rw [belowSet,score,volume_tag]
  | succ k ih =>
    rw [belowSet,inter_union_distrib_left,inter_biUnion,score,pow_add,← volume_tag,pow_mul]
    refine (volume_union _ _).trans (Nat.mul_le_mul_left _ ?_)
    refine (volume_join _ _).trans ?_
    let s := (kids n f x).sup (score n f Q k)
    calc
      _ ≤ ∏ p ∈ kids n f x, (p+1)^s := by
        apply prod_le_prod
        intro p hp
        exact (ih (kid_edge hf hp).1).trans (Nat.pow_le_pow_right (by omega) (le_sup hp))
      _ = volume (kids n f x)^s := prod_pow _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (branch_cap hn hf hx) s

/-- The recurrence has a witness on one descending path. -/
inductive ScorePath (n : ℕ) (f : ℕ → ℕ) (Q : Finset ℕ) : ℕ → ℕ → Prop where
  | stop (x : ℕ) : ScorePath n f Q x (tag Q x)
  | more {x y a : ℕ} (hy : y ∈ kids n f x) (tail : ScorePath n f Q y a) :
      ScorePath n f Q x (tag Q x + branchCost n f x * a)

theorem score_path (n : ℕ) (f : ℕ → ℕ) (Q : Finset ℕ) (t x : ℕ) :
    ScorePath n f Q x (score n f Q t x) := by
  induction t generalizing x with
  | zero => rw [score]; exact .stop _
  | succ t ih =>
    rw [score]
    by_cases h : (kids n f x).Nonempty
    · obtain ⟨y,hy,he⟩ := exists_mem_eq_sup _ h (score n f Q t)
      rw [he]
      exact .more hy (ih y)
    rw [not_nonempty_iff_eq_empty.mp h]
    simp only [sup_empty,Nat.bot_eq_zero,mul_zero,add_zero]
    exact .stop _

theorem tree_count (ho : Odd n) (hn : n.Perfect) (hf : Forest n f) (hx : x ∈ block n)
    {t : ℕ} (hw : ∀ q ∈ Q ∩ belowSet n f t x, backWithin D n q x k) :
    (Q ∩ belowSet n f t x).card ≤ score n f Q t x * k := by
  have hh := volume_tree hn hf hx Q t
  have hlow := pow_card_le_prod (Q ∩ belowSet n f t x) (fun q => (q+1)^k) (x+1)
    (fun q hq => shifted_return ho (hw q hq))
  rw [prod_pow] at hlow
  have hh' := Nat.pow_le_pow_left hh k
  rw [← pow_mul] at hh'
  have hx1 := block_large hx
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < x+1)).mp (hlow.trans hh')

theorem forest_count (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    (hQ : Q ⊆ block n) {K : ℕ → ℕ}
    (hw : ∀ x ∈ rim n (block n), ∀ q ∈ Q ∩ belowSet n f n x, backWithin D n q x (K x)) :
    Q.card ≤ ∑ x ∈ rim n (block n), score n f Q n x * K x := by
  have hsub : Q ⊆ (rim n (block n)).biUnion (fun x => Q ∩ belowSet n f n x) := by
    intro q hq
    obtain ⟨x,hx,hh⟩ := forest_root hf (hQ hq)
    exact mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨hq,
      below_mono n f x (Nat.sub_le n q) hh⟩⟩
  apply (card_le_card hsub).trans
  exact card_biUnion_le.trans (sum_le_sum fun _ hx =>
    tree_count ho hn hf (mem_sdiff.mp hx).1 (hw _ hx))

theorem forest_cap (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    (hQ : Q ⊆ block n)
    (hs : ∀ x ∈ rim n (block n), ∀ a, ScorePath n f Q x a → a ≤ b)
    (hw : ∀ x ∈ rim n (block n), ∀ q ∈ Q ∩ belowSet n f n x, backWithin D n q x k) :
    Q.card ≤ (rim n (block n)).card * (b*k) := by
  apply (forest_count (K := fun _ => k) ho hn hf hQ hw).trans
  simpa only [sum_const,smul_eq_mul] using sum_le_sum
    (s := rim n (block n)) (f := fun x => score n f Q n x * k)
    (g := fun _ => b*k) fun x hx =>
      Nat.mul_le_mul_right k (hs x hx _ (score_path n f Q n x))

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.volume_tag
#print axioms UpwardOrder.Family385.volume_tree
#print axioms UpwardOrder.Family385.score_path
#print axioms UpwardOrder.Family385.tree_count
#print axioms UpwardOrder.Family385.forest_count
#print axioms UpwardOrder.Family385.forest_cap
