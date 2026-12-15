import Family385Sources

/-! The cost of a return walk only changes at a new maximum. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y r u k h b H : ℕ} {Q : Finset ℕ}

/-- A shift by one absorbs all lower terms of the geometric sum. -/
theorem shifted_rep (hp : 1 < p) (hd : 3 ≤ h) :
    rep p h + 1 ≤ (p+1)^(h-1) := by
  induction h, hd using Nat.le_induction with
  | base =>
    norm_num [rep,sum_range_succ]
    nlinarith
  | succ h hd ih =>
    have he : rep p (h+1) = rep p h + p^h := sum_range_succ _ _
    have ha : p^h ≤ p*(p+1)^(h-1) := by
      have hh := Nat.mul_le_mul_left p (Nat.pow_le_pow_left (Nat.le_succ p) (h-1))
      rwa [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ h)] at hh
    rw [he,show h+1-1 = h-1+1 by omega,pow_succ]
    nlinarith

/-- On an upward step between odd primes the order is at least three,
including when the source is the Euler prime. -/
theorem record_degree (ho : Odd n) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hlt : p < q) :
    3 ≤ deg p q ∧ q+1 ≤ (p+1)^(deg p q-1) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  let : Fact q.Prime := ⟨pq⟩
  have hz : (p : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt pp.pos hlt
  have hpos : 0 < deg p q := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hz)
    (Nat.sub_pos_of_lt pq.one_lt)
  have hpow : (p : ZMod q)^(deg p q) = 1 := pow_orderOf_eq_one _
  have hd : q ∣ p^(deg p q)-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ pp.pos),
      Nat.cast_pow,Nat.cast_one,hpow,sub_self]
  rw [← rep_mul pp.one_lt] at hd
  have hrep := (pq.dvd_mul.mp hd).resolve_right
    (Nat.not_dvd_of_pos_of_lt (by have := pp.one_lt; omega) (by omega))
  have hle := Nat.le_of_dvd (rep_pos p hpos) hrep
  have h3 : 3 ≤ deg p q := by
    by_contra! hh
    have h1 := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have h2 := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    rcases (by omega : deg p q = 1 ∨ deg p q = 2) with h|h <;>
      rw [h] at hle <;> norm_num [rep,sum_range_succ] at hle <;> omega
  exact ⟨h3,(Nat.add_le_add_right hle 1).trans (shifted_rep pp.one_lt h3)⟩

/-- The indices are endpoint, maximum so far, number of marked records
and product of (order - 1) at all remaining records, respectively. -/
inductive RecordWalk (D n q : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | start (hq : q ∈ n.primeFactors) : RecordWalk D n q q q 0 1
  | stay {p r h u y : ℕ} (prev : RecordWalk D n q p r h u)
      (hy : y ∈ n.primeFactors) (step : p ∈ incoming n y) (small : y ≤ r) :
      RecordWalk D n q y r h u
  | mark {p r h u y : ℕ} (prev : RecordWalk D n q p r h u)
      (hy : y ∈ n.primeFactors) (step : edge D n p y) (rise : r < y) :
      RecordWalk D n q y y (h+1) u
  | other {p r h u y : ℕ} (prev : RecordWalk D n q p r h u)
      (hy : y ∈ n.primeFactors) (step : p ∈ incoming n y) (rise : r < y)
      (unmarked : ¬edge D n p y) :
      RecordWalk D n q y y h (u*(deg p y-1))

theorem RecordWalk.next (w : RecordWalk D n q p r h u)
    (hy : y ∈ n.primeFactors) (step : p ∈ incoming n y) :
    ∃ r' h' u', RecordWalk D n q y r' h' u' := by
  rcases le_or_gt y r with hl|hl
  · exact ⟨_,_,_,w.stay hy step hl⟩
  by_cases he : edge D n p y
  · exact ⟨_,_,_,w.mark hy he hl⟩
  · exact ⟨_,_,_,w.other hy step hl he⟩

def recordCost (D h u : ℕ) := (D-1)^h * u

theorem RecordWalk.bound (ho : Odd n) (w : RecordWalk D n q p r h u) :
    p ≤ r ∧ 0 < recordCost D h u ∧ r+1 ≤ (q+1)^recordCost D h u := by
  induction w with
  | start => simp [recordCost]
  | stay _ _ _ hy ih => exact ⟨hy,ih.2⟩
  | @mark p r h u y _ hy step rise ih =>
    obtain ⟨h3,hp⟩ := record_degree ho (mem_filter.mp step.1).1 hy (ih.1.trans_lt rise)
    have hdeg := step.2.2.1
    have he : recordCost D (h+1) u = recordCost D h u * (D-1) := by
      unfold recordCost
      rw [pow_succ]
      ring
    rw [he,pow_mul]
    refine ⟨le_rfl,Nat.mul_pos ih.2.1 (by omega),hp.trans ?_⟩
    exact (Nat.pow_le_pow_left ((Nat.add_le_add_right ih.1 1).trans ih.2.2) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  | @other p r h u y _ hy step rise _ ih =>
    obtain ⟨h3,hp⟩ := record_degree ho (mem_filter.mp step).1 hy (ih.1.trans_lt rise)
    have he : recordCost D h (u*(deg p y-1)) = recordCost D h u * (deg p y-1) :=
      (mul_assoc _ _ _).symm
    rw [he,pow_mul]
    exact ⟨le_rfl,Nat.mul_pos ih.2.1 (by omega),
      hp.trans (Nat.pow_le_pow_left ((Nat.add_le_add_right ih.1 1).trans ih.2.2) _)⟩

def backWithin (D n q x k : ℕ) :=
  ∃ r h u, RecordWalk D n q x r h u ∧ recordCost D h u ≤ k

theorem shifted_return (ho : Odd n) (w : backWithin D n q x k) :
    x+1 ≤ (q+1)^k := by
  obtain ⟨r,h,u,hw,hle⟩ := w
  obtain ⟨hr,_,hg⟩ := hw.bound ho
  exact ((Nat.add_le_add_right hr 1).trans hg).trans (Nat.pow_le_pow_right (by omega) hle)

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.shifted_rep
#print axioms UpwardOrder.Family385.record_degree
#print axioms UpwardOrder.Family385.RecordWalk.next
#print axioms UpwardOrder.Family385.RecordWalk.bound
#print axioms UpwardOrder.Family385.shifted_return
