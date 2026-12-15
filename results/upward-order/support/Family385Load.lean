import Family385Core
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

variable {l n B q : ℕ}

theorem high_sub (l n B : ℕ) : high l n B ⊆ n.primeFactors :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem core_sub (l n B : ℕ) : core l n B ⊆ n.primeFactors :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem core_support (ho : Odd n) (hn : n.Perfect) (hol : Odd l)
    {p : ℕ} (hp : p ∈ core l n B) : (rep p l).primeFactors ⊆ high l n B := by
  obtain ⟨hs,_,hd⟩ := mem_filter.mp hp
  exact fun q hq => mem_filter.mpr ⟨support_T ho hn hol hs hq,(hd q hq).2⟩

theorem log_factor {a : ℕ} (ha : 0 < a) {U : Finset ℕ} (hu : a.primeFactors ⊆ U) :
    L a = ∑ r ∈ U, (a.factorization r : ℝ) * L r := by
  calc
    _ = L (∏ r ∈ a.primeFactors, r^a.factorization r) :=
      congrArg L (Nat.prod_primeFactors_pow_factorization ha.ne')
    _ = ∑ r ∈ a.primeFactors, (a.factorization r : ℝ) * L r := by
      unfold L
      rw [Nat.cast_prod,Real.log_prod]
      · simp only [Nat.cast_pow,Real.log_pow]
      intro r hr
      exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hr).pos (a.factorization r)).ne'
    _ = _ := by
      apply sum_subset hu
      intro r _ hr
      rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hr
      simp [not_ne_iff.mp hr]

theorem core_valuation (ho : Odd n) (hn : n.Perfect) (hl : 0 < l)
    (hq : q ∈ n.primeFactors) (B : ℕ) :
    ∑ p ∈ core l n B, (rep p l).factorization q ≤ n.factorization q := by
  have he : ¬ q ∣ 2 := fun h => ho.not_two_dvd_nat
    (by rw [← (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) Nat.prime_two).mp h]
        exact Nat.dvd_of_mem_primeFactors hq)
  calc
    _ ≤ ∑ p ∈ core l n B, (row n p).factorization q := by
      apply sum_le_sum
      intro p hp
      exact (Nat.factorization_le_iff_dvd (rep_pos p hl).ne' (row_pos _ _).ne').mpr
        (short_into (mem_filter.mp hp).1) q
    _ ≤ ∑ p ∈ n.primeFactors, (row n p).factorization q :=
      sum_le_sum_of_subset_of_nonneg (core_sub _ _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [← Nat.factorization_prod_apply (g := row n) (fun p _ => (row_pos n p).ne'),
        perfect_rows hn,Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd he,zero_add]

theorem core_load (ho : Odd n) (hn : n.Perfect) (hol : Odd l) (B : ℕ) :
    ((l-1 : ℕ) : ℝ) * ∑ p ∈ core l n B, L p ≤
      ∑ q ∈ high l n B, (n.factorization q : ℝ) * L q := by
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ core l n B, ∑ q ∈ high l n B, ((rep p l).factorization q : ℝ) * L q := by
      apply sum_le_sum
      intro p hp
      have h := (Nat.prime_of_mem_primeFactors (core_sub l n B hp)).pos
      rw [← log_factor (rep_pos p hol.pos) (core_support ho hn hol hp),← lpow]
      apply lmono (pow_pos h _)
      exact single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.sub_lt hol.pos (by decide)))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro q hq
      rw [← sum_mul]
      have h := high_sub l n B hq
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast core_valuation ho hn hol.pos h B)
        (lnonneg (Nat.prime_of_mem_primeFactors h).pos)

#print axioms high_sub
#print axioms core_sub
#print axioms core_support
#print axioms log_factor
#print axioms core_valuation
#print axioms core_load
end
end UpwardOrder.Family385
