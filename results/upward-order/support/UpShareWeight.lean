import Family385Clean
namespace UpwardOrder.Family385
open Finset Abc OAI.NumberTheory.ABC.Effective
open scoped Classical
noncomputable section

variable {n p q D : ℕ}

theorem square_row (ha : n.factorization p = 2) : row n p = p^2+p+1 := by
  simp [row,ha,sum_range_succ]
  ring

theorem square_up_one (hq : q.Prime) (ha : n.factorization p = 2)
    (hpq : p < q) (hd : q ∣ row n p) : (row n p).factorization q = 1 := by
  have h := hq.factorization_pos_of_dvd (row_pos n p).ne' hd
  by_contra he
  have hv := (hq.pow_dvd_iff_le_factorization (row_pos n p).ne').mpr
    (show 2 ≤ (row n p).factorization q by omega)
  have hh := Nat.le_of_dvd (row_pos n p) hv
  rw [square_row ha] at hh
  by_cases hz : p = 0
  · subst p
    norm_num at hh
    nlinarith [hq.two_le]
  have hpos : 0 < p := Nat.pos_of_ne_zero hz
  nlinarith [Nat.pow_le_pow_left (show p+1 ≤ q from hpq) 2]

theorem edge_row (e : edge D n p q) : q ∣ row n p := by
  obtain ⟨hp,_,hd⟩ := mem_filter.mp e.1
  rw [Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)] at hd
  exact hd

theorem square_charge (hq : q ∈ n.primeFactors) (ha : n.factorization p = 2)
    (e : edge D n p q) (he : ¬exceptional n p) :
    L p ≤ collision n p := by
  have hv := square_up_one (Nat.prime_of_mem_primeFactors hq) ha e.2.2.2.2.2 (edge_row e)
  have hsh : shared n q := by
    by_contra hh
    exact he ⟨q,hq,hh,hv⟩
  apply le_trans (lmono (Nat.prime_of_mem_primeFactors (mem_filter.mp e.1).1).pos e.2.2.2.2.2.le)
  exact single_le_sum (f := L)
    (fun _ hh => lnonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp hh).1).pos)
    (mem_filter.mpr ⟨hq,hsh,hv⟩)

def baseCut (ε : ℝ) : ℕ :=
  ⌈Real.exp ((2*L (cutoff (ε/5)) + L 2)/(2*ε))⌉₊

theorem cut_absorb {ε : ℝ} (he : 0 < ε) (hc : baseCut ε ≤ p) :
    2*L (cutoff (ε/5)) + L 2 ≤ 2*ε*L p := by
  have ht : Real.exp ((2*L (cutoff (ε/5)) + L 2)/(2*ε)) ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hh := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp,div_le_iff₀ (by positivity),mul_comm (Real.log (p : ℝ))] at hh
  exact hh

theorem weight_large (abc : EffectiveAbc) (ho : Odd n) (hn : n.Perfect)
    {ε : ℝ} (he : 0 < ε) (hp : p ∈ n.primeFactors) (ha : 4 ≤ n.factorization p)
    (hc : baseCut ε ≤ p) (hu : ¬exceptional n p) :
    (1/2-ε) * (n.factorization p : ℝ) * L p ≤ collision n p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h := abc_simple abc (by positivity : 0 < ε/5) pp.one_lt (n.factorization p)
  change ((1-2*(ε/5)) * ((n.factorization p : ℝ)+1) - 3) * L p -
    2*L (cutoff (ε/5)) ≤ L (simple (row n p)) at h
  have h1 := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ n.factorization p by exact_mod_cast ha)
    (lnonneg pp.pos)
  have h2 := mul_le_mul_of_nonneg_left h1 he.le
  linarith [cut_absorb he hc,clean_upper ho hn hp hu]

theorem source_weight (abc : EffectiveAbc) (ho : Odd n) (hn : n.Perfect)
    {ε : ℝ} (he : 0 < ε) (hp : p ∈ sources D n) (hc : baseCut ε ≤ p)
    (hu : ¬exceptional n p) :
    (1/2-ε) * (n.factorization p : ℝ) * L p ≤ collision n p := by
  obtain ⟨h,q,hq,e⟩ := mem_filter.mp hp
  have pp := Nat.prime_of_mem_primeFactors h
  have hv := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h)
  have hev := Nat.even_iff.mp e.2.2.2.2.1
  by_cases ha : n.factorization p = 2
  · have hx := square_charge hq ha e hu
    rw [ha,Nat.cast_ofNat]
    linarith [mul_nonneg he.le (lnonneg pp.pos)]
  exact weight_large abc ho hn he h (by omega) hc hu

theorem few_failures (abc : EffectiveAbc) (ho : Odd n) (hn : n.Perfect)
    {ε : ℝ} (he : 0 < ε) (D : ℕ) :
    ((sources D n).filter fun p => collision n p <
      (1/2-ε) * (n.factorization p : ℝ) * L p).card ≤ baseCut ε + 1 := by
  let E := n.primeFactors.filter (exceptional n)
  have he1 : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact exceptional_unique ho hn (mem_filter.mp hp).1 (mem_filter.mp hq).1
      (mem_filter.mp hp).2 (mem_filter.mp hq).2
  apply le_trans _ ((card_union_le (range (baseCut ε)) E).trans
    (Nat.add_le_add (card_range _).le he1))
  apply card_le_card
  intro p hp
  obtain ⟨h,hlt⟩ := mem_filter.mp hp
  by_cases hc : p < baseCut ε
  · exact mem_union_left _ (mem_range.mpr hc)
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,by
    by_contra hu
    exact hlt.not_ge (source_weight abc ho hn he h (le_of_not_gt hc) hu)⟩)

#print axioms square_row
#print axioms square_up_one
#print axioms edge_row
#print axioms square_charge
#print axioms cut_absorb
#print axioms weight_large
#print axioms source_weight
#print axioms few_failures
end
end UpwardOrder.Family385
