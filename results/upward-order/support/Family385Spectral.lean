import Family385Weight
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

def low (m : ℕ) : ℝ := ∑ r ∈ m.primeFactors,
  if m.factorization r = 1 ∨ m.factorization r = 2 then L r else 0

/-- Proposed extension of eq:repunit, restricted to long odd lengths at odd primes.
It is a separate input, not the stated repunit theorem. -/
def Dihedral : Prop :=
  ∀ x m : ℕ, x.Prime → Odd x → Odd m → 14 ≤ m →
    ((0.146745 + 0.04202 - 1 / 6) * (m : ℝ) - 0.031) * L x -
      0.235 * low (x^m - 1) < 0.189

variable {a b x n p : ℕ}

theorem low_sum (a : ℕ) {U : Finset ℕ} (hu : a.primeFactors ⊆ U) :
    low a = ∑ r ∈ U, if a.factorization r = 1 ∨ a.factorization r = 2 then L r else 0 := by
  apply sum_subset hu
  intro r _ hr
  have he : a.factorization r = 0 := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hr
    exact not_ne_iff.mp hr
  simp [he]

theorem low_le (ha : 0 < a) : low a ≤ L a := by
  apply le_trans _ (lr_le ha)
  have he : L (R a) = ∑ r ∈ a.primeFactors, L r := by
    unfold L R OAI.NumberTheory.ABC.radical
    rw [Nat.cast_prod,Real.log_prod]
    · rfl
    intro r hr
    exact_mod_cast (Nat.prime_of_mem_primeFactors hr).ne_zero
  rw [he]
  apply sum_le_sum
  intro r hr
  split
  · exact le_rfl
  · exact lnonneg (Nat.prime_of_mem_primeFactors hr).pos

theorem low_product (ha : 0 < a) (hb : 0 < b) : low (a*b) ≤ low a + low b := by
  let U := (a*b).primeFactors
  have hU : U = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha.ne' hb.ne'
  rw [low_sum (a*b) (U := U) (by exact Subset.rfl),
      low_sum a (U := U) (by rw [hU]; exact subset_union_left),
      low_sum b (U := U) (by rw [hU]; exact subset_union_right),← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have h := lnonneg (Nat.prime_of_mem_primeFactors hr).pos
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]
  split_ifs <;> first | omega | linarith

theorem log_half (hx : x.Prime) : (1 : ℝ)/2 ≤ L x := by
  apply le_trans _ (lmono (by decide : 0 < 2) hx.two_le)
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  unfold L
  norm_num at h ⊢
  linarith

theorem odd_length_low (di : Dihedral) (hx : x.Prime) (ho : Odd x)
    (he : Even a) (ha : 64 ≤ a) :
    (a : ℝ) * L x / 20 ≤ low (rep x (a+1)) := by
  have hm : Odd (a+1) := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
  have h := di x (a+1) hx ho hm (by omega)
  rw [← rep_mul hx.one_lt,Nat.cast_succ] at h
  have hpos := Nat.sub_pos_of_lt hx.one_lt
  have ht := low_product (rep_pos x (Nat.succ_pos a)) hpos
  have hl := (low_le hpos).trans (lmono hpos (Nat.sub_le x 1))
  have h1 := log_half hx
  have h2 := mul_le_mul_of_nonneg_right (show (64 : ℝ) ≤ a by exact_mod_cast ha)
    (lnonneg hx.pos)
  linarith

theorem even_length_low (em : EvenPowerEstimate) (hx : x.Prime) (he : Odd a)
    (ha : 160 ≤ a) : (a : ℝ) * L x / 20 ≤ L (simple (rep x (a+1))) := by
  obtain ⟨m,hm⟩ := he
  have eq : a+1 = 2*(m+1) := by omega
  rw [eq]
  have h := even_simple em hx.one_lt (Nat.succ_pos m)
  rw [Nat.cast_succ] at h
  have heq : (a:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast hm
  have h2 := mul_le_mul_of_nonneg_right (show (160 : ℝ) ≤ a by exact_mod_cast ha) (lnonneg hx.pos)
  linarith [congrArg (fun z => z * L x) heq, lnonneg hx.pos]

def lowOdd (n p : ℕ) : ℝ := ∑ r ∈ n.primeFactors,
  if (row n p).factorization r = 1 ∨ (row n p).factorization r = 2 then L r else 0

theorem simple_lowOdd (n p : ℕ) : collision n p + lone n p ≤ lowOdd n p := by
  rw [← simple_split]
  apply sum_le_sum
  intro r hr
  have h := lnonneg (Nat.prime_of_mem_primeFactors hr).pos
  split_ifs <;> first | omega | linarith

theorem all_rows (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hp : p ∈ n.primeFactors)
    (ha : 160 ≤ n.factorization p) :
    (n.factorization p : ℝ) * L p / 20 ≤ lowOdd n p +
      if Odd (n.factorization p) then L 2 else 0 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  split
  · next he =>
    have h := euler_simple ho hn hp he
    have hl := simple_lowOdd n p
    rw [euler_lone_zero ho hn hp he,add_zero] at hl
    exact (even_length_low em pp he ha).trans
      (h.trans (by rw [add_comm]; exact add_le_add hl le_rfl))
  · next he =>
    have hev := Nat.not_odd_iff_even.mp he
    have sub : (row n p).primeFactors ⊆ n.primeFactors := fun _ => in_n ho hn hp hev
    rw [add_zero,lowOdd,← low_sum _ sub]
    exact odd_length_low di pp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hev (by omega)

#print axioms low_sum
#print axioms low_le
#print axioms low_product
#print axioms log_half
#print axioms odd_length_low
#print axioms even_length_low
#print axioms simple_lowOdd
#print axioms all_rows
end
end UpwardOrder.Family385
