import UpwardOrder

/-!
Valuation constraints for the short upward edges in an odd perfect number.
The degree and divisibility lemmas do not assume perfection.
-/

namespace UpwardOrder
open Finset
open scoped Classical
noncomputable section

variable {D n p q r : ℕ}

theorem edge_lengths (e : edge D n p q) (hq : q.Prime) :
    deg p q ∣ n.factorization p + 1 ∧ deg p q ∣ q - 1 ∧ Odd (deg p q) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨h, _, _, _, he, hlt⟩ := e
  obtain ⟨hp, _, hd⟩ := mem_filter.mp h
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpow : q ∣ p^(n.factorization p+1) - 1 := by
    rw [Nat.sum_divisors_prime_pow pp] at hd
    simp only [id_eq] at hd
    rw [← geom_sum_mul_of_one_le pp.one_lt.le]
    exact dvd_mul_of_dvd_left hd _
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ pp.pos),
    Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hpow
  have hne : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt pp.pos hlt
  have hl : deg p q ∣ n.factorization p + 1 := orderOf_dvd_of_pow_eq_one hpow
  exact ⟨hl, orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne),
    (show Odd (n.factorization p + 1) by
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff]
      omega).of_dvd_nat hl⟩

theorem targets_empty (hD : D ≤ 2) (n : ℕ) : targets D n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨hq, p, e⟩ := mem_filter.mp h
  have hodd := (edge_lengths e (Nat.prime_of_mem_primeFactors hq)).2.2
  rw [Nat.odd_iff] at hodd
  obtain ⟨_, _, hle, hgt, _⟩ := e
  omega

theorem edge_three (e : edge D n p q) (hq : q.Prime) (hD : D ≤ 4) :
    deg p q = 3 ∧ 3 ∣ n.factorization p + 1 ∧ 3 ∣ q - 1 := by
  obtain ⟨h, h', ho⟩ := edge_lengths e hq
  rw [Nat.odd_iff] at ho
  obtain ⟨_, _, hle, hgt, _⟩ := e
  have he : deg p q = 3 := by omega
  rw [he] at h h'
  exact ⟨he, h, h'⟩

def row (n p : ℕ) := ∑ k ∈ range (n.factorization p + 1), p ^ k

theorem row_dvd_of_dvd_length (hp : p.Prime) (hr : r ∣ p - 1)
    (hl : r ∣ n.factorization p + 1) : r ∣ row n p := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.one_lt.le, Nat.cast_one, sub_eq_zero] at hr
  rw [← ZMod.natCast_eq_zero_iff, row, Nat.cast_sum]
  simp only [Nat.cast_pow, hr, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hl

theorem perfect_rows (hn : n.Perfect) : ∏ p ∈ n.primeFactors, row n p = 2*n := by
  rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.sum_divisors hn.2.ne']
  rfl

/-- A separate copy of r is counted for every row divisible by r. -/
theorem row_count (hn : n.Perfect) (hr : r.Prime) (s : Finset ℕ)
    (hs : s ⊆ n.primeFactors) (h : ∀ p ∈ s, r ∣ row n p) :
    s.card ≤ (2*n).factorization r := by
  apply (hr.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp
  rw [← perfect_rows hn]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (row n) hs)
  simpa only [prod_const] using prod_dvd_prod_of_dvd (fun _ => r) (row n) h

theorem odd_exponent_count (ho : Odd n) (hn : n.Perfect) :
    (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ 1 := by
  have h2 : (2*n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat]
  refine (row_count hn Nat.prime_two _ (filter_subset _ _) ?_).trans h2.le
  intro p hp
  obtain ⟨hm, he⟩ := mem_filter.mp hp
  have hop := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hm)
  rw [Nat.odd_iff] at he hop
  exact row_dvd_of_dvd_length (Nat.prime_of_mem_primeFactors hm) (by omega) (by omega)

def aligned (n r : ℕ) := n.primeFactors.filter fun p =>
  r ∣ p - 1 ∧ r ∣ n.factorization p + 1

theorem aligned_count (hn : n.Perfect) (hr : r.Prime) (hr' : 2 < r) :
    (aligned n r).card ≤ n.factorization r := by
  have h2 : (2*n).factorization r = n.factorization r := by
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hr'), zero_add]
  refine (row_count hn hr _ (filter_subset _ _) ?_).trans h2.le
  intro p hp
  obtain ⟨hm, h, h'⟩ := mem_filter.mp hp
  exact row_dvd_of_dvd_length (Nat.prime_of_mem_primeFactors hm) h h'

end
end UpwardOrder
