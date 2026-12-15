import Family385Return
import Family385Simple
namespace UpwardOrder.Family385
open Finset Abc OAI.NumberTheory.ABC.Effective
open scoped Classical
noncomputable section

def collision (n p : ℕ) : ℝ := ∑ r ∈ n.primeFactors with
  shared n r ∧ (row n p).factorization r = 1, L r
def lone (n p : ℕ) : ℝ := ∑ r ∈ n.primeFactors with
  ¬shared n r ∧ (row n p).factorization r = 1, L r
def price (n p : ℕ) (δ : ℝ) : ℝ :=
  ((1-2*δ) * ((n.factorization p : ℝ)+1) - 3) * L p - 2*L (cutoff δ)

variable {n p r : ℕ} {H : Finset ℕ}

theorem simple_split (n p : ℕ) : (∑ r ∈ n.primeFactors,
    if (row n p).factorization r = 1 then L r else 0) = collision n p + lone n p := by
  rw [collision,lone,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  by_cases h : shared n r <;> simp [h]

theorem one_feed (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hv : (row n p).factorization r = 1) : p ∈ feeds n r := by
  have h := (Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization
    (row_pos n p).ne'
  exact mem_filter.mpr ⟨hp,h.mpr hv.ge⟩

theorem lone_bound (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors) :
    ∑ p ∈ H, lone n p ≤ ∑ r ∈ n.primeFactors with n.factorization r = 1, L r := by
  simp only [lone,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  let W := H.filter fun p => ¬shared n r ∧ (row n p).factorization r = 1
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change (W.card : ℝ)*L r ≤ _
  by_cases hnz : W.Nonempty
  · obtain ⟨p,hp⟩ := hnz
    have sub : W ⊆ feeds n r := by
      intro x hx
      exact one_feed (hs (mem_filter.mp hx).1) hr (mem_filter.mp hx).2.2
    have hu := (mem_filter.mp hp).2.1
    have hv := (unique_value ho hn hr hu (sub hp)).trans (mem_filter.mp hp).2.2
    have hle : W.card ≤ 1 := (card_le_card sub).trans (Nat.le_of_lt_succ (not_le.mp hu))
    have hpos := card_pos.mpr (show W.Nonempty from ⟨p,hp⟩)
    simp [hv,show W.card = 1 by omega]
  · rw [not_nonempty_iff_eq_empty.mp hnz]
    simp only [card_empty,Nat.cast_zero,zero_mul]
    split
    · exact lnonneg (Nat.prime_of_mem_primeFactors hr).pos
    · exact le_rfl

theorem abc_return (abc : EffectiveAbc) {δ : ℝ} (hd : 0 < δ)
    (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors) :
    ∑ p ∈ ordinary n H, price n p δ ≤
      (∑ p ∈ ordinary n H, collision n p) +
      ∑ r ∈ n.primeFactors with n.factorization r = 1, L r := by
  refine le_trans ?_ (add_le_add le_rfl (lone_bound ho hn ((filter_subset _ _).trans hs :
    ordinary n H ⊆ n.primeFactors)))
  unfold ordinary
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨h,he⟩ := mem_filter.mp hp
  have hpp := hs h
  have hsub : (row n p).primeFactors ⊆ n.primeFactors := fun _ => in_n ho hn hpp he
  rw [← simple_split,← simple_sum _ hsub]
  exact abc_simple abc hd (Nat.prime_of_mem_primeFactors hpp).one_lt _

theorem euler_lone_zero (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : Odd (n.factorization p)) : lone n p = 0 := by
  apply sum_eq_zero
  intro r hr
  obtain ⟨h,hu,hv⟩ := mem_filter.mp hr
  have ht := one_feed hp h hv
  have h1 := (unique_value ho hn h hu ht).trans hv
  have eq : p = r := card_le_one.mp (odd_exponent_count ho hn)
    p (mem_filter.mpr ⟨hp,he⟩) r (mem_filter.mpr ⟨h,by rw [h1]; decide⟩)
  exact (no_loop hp (eq.symm ▸ (mem_filter.mp ht).2)).elim

theorem euler_simple (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : Odd (n.factorization p)) :
    L (simple (row n p)) ≤ L 2 + collision n p := by
  have hsub : (row n p).primeFactors ⊆ insert 2 n.primeFactors := by
    intro r hr
    have h := row_into hn hp hr
    rw [Nat.primeFactors_mul (by decide) hn.2.ne'] at h
    rcases mem_union.mp h with h|h
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq
        (Nat.prime_of_mem_primeFactors hr) Nat.prime_two).mp (Nat.dvd_of_mem_primeFactors h)))
    · exact mem_insert_of_mem h
  have h2 : 2 ∉ n.primeFactors := fun h => ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  rw [simple_sum _ hsub,sum_insert h2,simple_split,euler_lone_zero ho hn hp he,add_zero]
  apply add_le_add _ le_rfl
  split
  · exact le_rfl
  · exact lnonneg (by decide)

theorem euler_return (em : EvenPowerEstimate) (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : Odd (n.factorization p)) {m : ℕ}
    (hm : n.factorization p + 1 = 2*m) :
    (0.238 * (m : ℝ) - 10.84) * L p < L 2 + collision n p := by
  have h := euler_simple ho hn hp he
  change L (simple (rep p (n.factorization p + 1))) ≤ _ at h
  rw [hm] at h
  exact (even_simple em (Nat.prime_of_mem_primeFactors hp).one_lt (by omega)).trans_le h

#print axioms simple_split
#print axioms one_feed
#print axioms lone_bound
#print axioms abc_return
#print axioms euler_lone_zero
#print axioms euler_simple
#print axioms euler_return
end
end UpwardOrder.Family385
