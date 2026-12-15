import UpRecordMixed

/-! A target-sensitive replacement for multiplying the largest branch by two. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y z r t b k H : ℕ} {Q S : Finset ℕ} {f : ℕ → ℕ}

/-- The deleted maximum can tie with the first maximum. The outer sup
also works on the empty set and does not require choosing a tie-break. -/
def bestTwo (n x : ℕ) (S : Finset ℕ) (g : ℕ → ℕ) :=
  if x ∈ sources 3 n then S.sup g else S.sup fun y => g y + (S.erase y).sup g

def pairScore (n : ℕ) (f : ℕ → ℕ) (Q : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, x => tag Q x
  | k+1, x => tag Q x + bestTwo n x (kids n f x) (pairScore n f Q k)

theorem best_exact (g : ℕ → ℕ) (hy : y ∈ S) (he : S.sup g = g y)
    (hx : x ∉ sources 3 n) :
    bestTwo n x S g = g y + (S.erase y).sup g := by
  rw [bestTwo,ite_eq_right hx]
  refine le_antisymm (Finset.sup_le_iff.mpr fun z hz => ?_) (le_sup (f := fun u => g u + (S.erase u).sup g) hy)
  by_cases h : z = y
  · subst z; exact le_rfl
  have ha : g z ≤ (S.erase y).sup g := le_sup (mem_erase.mpr ⟨h,hz⟩)
  have hb : (S.erase z).sup g ≤ g y := by
    rw [← he]; exact Finset.sup_le_iff.mpr fun _ hu => le_sup (mem_of_mem_erase hu)
  omega

theorem pair_le_score (n : ℕ) (f : ℕ → ℕ) (Q : Finset ℕ) (k x : ℕ) :
    pairScore n f Q k x ≤ score n f Q k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pairScore,score]
    apply Nat.add_le_add_left
    let S := kids n f x
    let g := pairScore n f Q k
    let M := S.sup (score n f Q k)
    have hu : ∀ y ∈ S, g y ≤ M := fun y hy => (ih y).trans (le_sup hy)
    change bestTwo n x S g ≤ branchCost n f x * M
    by_cases hx : x ∈ sources 3 n
    · have h : branchCost n f x = 1 := by simp [branchCost,toll,hx]
      rw [bestTwo,ite_eq_left hx,h,one_mul]
      exact Finset.sup_le_iff.mpr hu
    rw [bestTwo,ite_eq_right hx]
    refine Finset.sup_le_iff.mpr fun y hy => ?_
    by_cases hs : S.card ≤ 1
    · have h0 : S.erase y = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hy]; omega)
      have he : branchCost n f x = 1 := ite_eq_left hs
      simpa only [he,one_mul,h0,sup_empty,Nat.bot_eq_zero,add_zero] using hu y hy
    have he : branchCost n f x = 2 := by rw [branchCost,ite_eq_right hs,toll,ite_eq_right hx]
    rw [he,two_mul]
    exact Nat.add_le_add (hu y hy) (Finset.sup_le_iff.mpr fun _ hz => hu _ (mem_of_mem_erase hz))

theorem best_product (hn : n.Perfect) (hf : Forest n f) (g : ℕ → ℕ) (x : ℕ) :
    (∏ y ∈ kids n f x, (y+1)^g y) ≤ (x+1)^bestTwo n x (kids n f x) g := by
  let S := kids n f x
  change (∏ y ∈ S, (y+1)^g y) ≤ (x+1)^bestTwo n x S g
  by_cases hs : S.Nonempty
  · obtain ⟨y,hy,he⟩ := exists_mem_eq_sup S hs g
    have hblock := (hf y (mem_filter.mp hy).1).1
    rw [(mem_filter.mp hy).2] at hblock
    have hv : volume S ≤ (x+1)^toll n x :=
      (volume_cap hn hblock fun _ h => kid_edge hf h).le
    by_cases hx : x ∈ sources 3 n
    · rw [bestTwo,ite_eq_left hx]
      rw [toll,ite_eq_left hx,pow_one] at hv
      apply le_trans _ (Nat.pow_le_pow_left hv (S.sup g))
      rw [volume,← prod_pow]
      exact prod_le_prod fun u hu => Nat.pow_le_pow_right (by omega) (le_sup hu)
    let v := (S.erase y).sup g
    have hle : v ≤ g y := by
      rw [← he]; exact Finset.sup_le_iff.mpr fun _ hu => le_sup (mem_of_mem_erase hu)
    rw [best_exact g hy he hx]
    rw [toll,ite_eq_right hx] at hv
    calc
      _ ≤ (y+1)^(g y-v) * (volume S)^v := by
        rw [volume,← prod_pow,← mul_prod_erase _ _ hy,← mul_prod_erase S (fun u => (u+1)^v) hy,
          ← mul_assoc,← pow_add,Nat.sub_add_cancel hle]
        exact Nat.mul_le_mul_left _ (prod_le_prod fun u hu =>
          Nat.pow_le_pow_right (by omega) (le_sup hu))
      _ ≤ (x+1)^(g y-v) * ((x+1)^2)^v :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ (kid_edge hf hy).2.2.le) _)
          (Nat.pow_le_pow_left hv _)
      _ = (x+1)^(g y + v) := by rw [← pow_mul,← pow_add]; congr 1; omega
  · rw [not_nonempty_iff_eq_empty.mp hs,prod_empty]
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem pair_volume (hn : n.Perfect) (hf : Forest n f) (Q : Finset ℕ) (k x : ℕ) :
    volume (Q ∩ belowSet n f k x) ≤ (x+1)^pairScore n f Q k x := by
  induction k generalizing x with
  | zero => exact (volume_tag Q x).le
  | succ k ih =>
    rw [belowSet,inter_union_distrib_left,inter_biUnion,pairScore,pow_add,← volume_tag]
    refine (volume_union _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (volume_join _ _).trans ((prod_le_prod fun u _ => ih u).trans (best_product hn hf _ _))

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.best_exact
#print axioms UpwardOrder.Family385.pair_le_score
#print axioms UpwardOrder.Family385.best_product
#print axioms UpwardOrder.Family385.pair_volume
