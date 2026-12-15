import Family385Sources
namespace UpwardOrder.Family385
open Finset Abc OAI.NumberTheory.ABC.Effective
noncomputable section

variable {a b n x m : ℕ}

theorem simple_pos (a : ℕ) : 0 < simple a :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos

theorem simple_lower (ha : 0 < a) : R a ^ 2 ≤ simple a * a := by
  calc
    _ = ∏ p ∈ a.primeFactors, p ^ 2 := by
      simp only [R,OAI.NumberTheory.ABC.radical,prod_pow,id_eq]
    _ ≤ ∏ p ∈ a.primeFactors, (if a.factorization p = 1 then p else 1) * p ^ a.factorization p := by
      apply prod_le_prod
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have hf := pp.factorization_pos_of_dvd ha.ne' (Nat.dvd_of_mem_primeFactors hp)
      split
      · next h => rw [h,pow_one,sq]
      · rw [one_mul]
        exact Nat.pow_le_pow_right pp.pos (by omega)
    _ = _ := by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization ha.ne']
      simp only [simple,prod_filter]

theorem simple_sum (a : ℕ) {U : Finset ℕ} (hu : a.primeFactors ⊆ U) :
    L (simple a) = ∑ p ∈ U, if a.factorization p = 1 then L p else 0 := by
  have e : (U.filter fun p => a.factorization p = 1) =
      (a.primeFactors.filter fun p => a.factorization p = 1) := by
    ext p
    simp only [mem_filter]
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨hu h.1,h.2⟩⟩
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,h.2]
    decide
  rw [← sum_filter,e]
  unfold simple L
  rw [Nat.cast_prod,Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero

theorem simple_le (ha : 0 < a) : simple a ≤ a :=
  Nat.le_of_dvd ha ((prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd a))

theorem simple_product (ha : 0 < a) (hb : 0 < b) :
    L (simple (a*b)) ≤ L (simple a) + L (simple b) := by
  let U := (a*b).primeFactors
  have hU : U = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha.ne' hb.ne'
  rw [simple_sum (a*b) (U := U) (by exact Subset.rfl),
      simple_sum a (U := U) (by rw [hU]; exact subset_union_left),
      simple_sum b (U := U) (by rw [hU]; exact subset_union_right),← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := lnonneg (Nat.prime_of_mem_primeFactors hp).pos
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]
  split_ifs <;> first | omega | linarith

theorem abc_simple (abc : EffectiveAbc) {δ : ℝ} (hδ : 0 < δ) (hx : 1 < x) (m : ℕ) :
    ((1-2*δ) * (m+1 : ℝ) - 3) * L x - 2*L (cutoff δ) ≤ L (simple (rep x (m+1))) := by
  have h := rep_pos x (Nat.succ_pos m)
  have he : 1 + rep x (m+1) * (x-1) = x^(m+1) := by
    rw [rep_mul hx]
    exact Nat.add_sub_of_le (Nat.one_le_pow _ _ hx.le)
  have hlo := power_loss abc hx (by omega : 0 < m+1) he hδ
  rw [Nat.cast_succ] at hlo
  have hr := lmono (pow_pos (rpos _) _) (simple_lower h)
  rw [lpow,Nat.cast_ofNat,lmul (simple_pos _) h] at hr
  have hg := lmono (pow_pos (show 0 < x by omega) m)
    (show x^m ≤ rep x (m+1) from single_le_sum (f := fun j => x^j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
  rw [lpow] at hg
  linarith

theorem even_simple (em : EvenPowerEstimate) (hx : 1 < x) (hm : 1 ≤ m) :
    (0.238 * (m : ℝ) - 10.84) * L x < L (simple (rep x (2*m))) := by
  have h := em x m hx hm
  rw [← rep_mul hx] at h
  have ha : 0 < x-1 := by omega
  have hr := simple_product (rep_pos x (by omega : 0 < 2*m)) ha
  have hs := lmono (simple_pos (x-1)) ((simple_le ha).trans (Nat.sub_le _ _))
  linarith

#print axioms simple_pos
#print axioms simple_lower
#print axioms simple_sum
#print axioms simple_le
#print axioms simple_product
#print axioms abc_simple
#print axioms even_simple
end
end UpwardOrder.Family385
