import UpShareGap
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def inside (n : ℕ) (U : Finset ℕ) :=
  U.filter fun q => feeds n q ⊆ U
def rim (n : ℕ) (U : Finset ℕ) := U \ inside n U
def risingInto (n q : ℕ) := ∃ p ∈ feeds n q, p < q
def linked (n : ℕ) (U : Finset ℕ) := (inside n U).filter (risingInto n)
def fastLinked (n : ℕ) (U : Finset ℕ) := (linked n U).filter fun q =>
  ∀ x ∈ feeds n q, q < x → x ∈ sources 3 n

variable {n p q x : ℕ} {U : Finset ℕ}

theorem has_feed (hn : n.Perfect) (hq : q ∈ n.primeFactors) : (feeds n q).Nonempty := by
  by_contra he
  have qp := Nat.prime_of_mem_primeFactors hq
  have hpos := qp.factorization_pos_of_dvd (mul_ne_zero (by decide : 2 ≠ 0) hn.2.ne')
    (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2)
  rw [← perfect_rows hn,Nat.factorization_prod_apply (fun p _ => (row_pos n p).ne')] at hpos
  have hz : ∑ p ∈ n.primeFactors, (row n p).factorization q = 0 := by
    apply sum_eq_zero
    intro p hp
    exact Nat.factorization_eq_zero_of_not_dvd fun hd => he ⟨p,mem_filter.mpr ⟨hp,hd⟩⟩
  omega

theorem sole_far (ho : Odd n) (hn : n.Perfect) (hq : q ∈ block n)
    (hx : x ∈ block n) (hf : x ∈ feeds n q) (hu : ¬shared n q) :
    3*q < 2*x := by
  have hv := unique_value ho hn (mem_filter.mp hq).1 hu hf
  rw [(mem_filter.mp hq).2.1] at hv
  have hq2 := ((block_prime hq).pow_dvd_iff_le_factorization (row_pos n x).ne').mpr hv.le
  have h3 := block_large hq
  have hc := ((Nat.coprime_primes Nat.prime_three (block_prime hq)).mpr
    (by omega)).pow_right 2
  have h := Nat.le_of_dvd (row_pos n x) (hc.mul_dvd_of_dvd_of_dvd (block_three hx) hq2)
  rw [square_row (mem_filter.mp hx).2.1] at h
  by_contra! hle
  nlinarith [Nat.pow_le_pow_left hle 2]

theorem feeder_growth (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n)
    (hq : q ∈ inside n U) :
    ∃ x ∈ feeds n q, 3*q < 2*x ∧
      (risingInto n q → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x)) := by
  obtain ⟨hu,hf⟩ := mem_filter.mp hq
  have hb := hs hu
  have hm := (mem_filter.mp hb).1
  by_cases hr : risingInto n q
  · obtain ⟨p,hp,hlt⟩ := hr
    obtain ⟨x,hx,_,h⟩ := second_choice ho hn (hs (hf hp)) hm
      (mem_filter.mp hb).2.1.ge hlt (mem_filter.mp hp).2
    have h' := h (hs (hf hx))
    exact ⟨x,hx,by have := h'.1; omega,fun _ => h'⟩
  obtain ⟨x,hx⟩ := has_feed hn hm
  by_cases hsh : shared n q
  · have hnle : ¬(feeds n q).card ≤ 1 := by unfold shared at hsh; omega
    rw [card_le_one] at hnle
    push Not at hnle
    obtain ⟨a,ha,b,hb',hne⟩ := hnle
    have hh := pair_space (hs (hf ha)) (hs (hf hb')) (block_prime hb)
      (by have := block_large hb; omega) hne (mem_filter.mp ha).2 (mem_filter.mp hb').2
    have hea := Nat.odd_iff.mp (block_odd (hs (hf ha)))
    have heb := Nat.odd_iff.mp (block_odd (hs (hf hb')))
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨b,hb',by omega,fun he => (hr he).elim⟩
    · exact ⟨a,ha,by omega,fun he => (hr he).elim⟩
  exact ⟨x,hx,sole_far ho hn hb (hs (hf hx)) hx hsh,fun he => (hr he).elim⟩

theorem top_rim (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n)
    (hq : q ∈ U) (ht : ∀ x ∈ U, 2*x ≤ 3*q) : q ∈ rim n U := by
  refine mem_sdiff.mpr ⟨hq,fun hi => ?_⟩
  obtain ⟨x,hx,hlt,_⟩ := feeder_growth ho hn hs hi
  exact hlt.not_ge (ht x ((mem_filter.mp hi).2 hx))

theorem rising_rim (ho : Odd n) (hn : n.Perfect) (hs : U ⊆ block n)
    (hq : q ∈ U) (hr : risingInto n q) (ht : ∀ x ∈ U, x ≤ 2*q) : q ∈ rim n U := by
  refine mem_sdiff.mpr ⟨hq,fun hi => ?_⟩
  obtain ⟨x,hx,_,h⟩ := feeder_growth ho hn hs hi
  exact (h hr).1.not_ge (ht x ((mem_filter.mp hi).2 hx))

theorem rim_source (hq : q ∈ rim n U) : ∃ x ∈ feeds n q, x ∉ U := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hq
  by_contra! he
  exact h' (mem_filter.mpr ⟨h,fun x hx => he x hx⟩)

#print axioms has_feed
#print axioms sole_far
#print axioms feeder_growth
#print axioms top_rim
#print axioms rising_rim
#print axioms rim_source
end
end UpwardOrder.Family385
