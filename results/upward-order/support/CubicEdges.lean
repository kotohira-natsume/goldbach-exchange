import OrderBalance

/-! Targets of order three. All bounds with D ≤ 4 also include the empty cases. -/

namespace UpwardOrder
open Finset
open scoped Classical
noncomputable section

variable {D n p q r : ℕ}

theorem cubic_dvd (e : edge D n p q) (hq : q.Prime) (hD : D ≤ 4) :
    q ∣ p^2 + p + 1 := by
  have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp e.1).1
  have hlt := e.2.2.2.2.2
  have hd := (edge_three e hq hD).1
  have hpow : (p : ZMod q)^3 = 1 := hd ▸ pow_orderOf_eq_one (p : ZMod q)
  have hh : q ∣ p^3 - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
      Nat.cast_pow, Nat.cast_one, hpow, sub_self]
  have he : p^3 - 1 = (p^2 + p + 1)*(p - 1) := by
    rw [Nat.mul_sub, mul_one]
    apply Nat.sub_eq_of_eq_add
    have : 1 ≤ p := hp.pos
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le this
    subst p
    ring_nf
    omega
  rw [he] at hh
  exact (hq.dvd_mul.mp hh).resolve_right (Nat.not_dvd_of_pos_of_lt
    (Nat.sub_pos_of_lt hp.one_lt) (by omega))

theorem cubic_unique (e : edge D n p q) (hq : q.Prime)
    (e' : edge D n p r) (hr : r.Prime) (hD : D ≤ 4) : q = r := by
  by_contra h
  have hd := ((Nat.coprime_primes hq hr).mpr h).mul_dvd_of_dvd_of_dvd
    (cubic_dvd e hq hD) (cubic_dvd e' hr hD)
  have hp := (Nat.prime_of_mem_primeFactors (mem_filter.mp e.1).1).pos
  have hl := Nat.le_of_dvd (by positivity) hd
  have hh : (p+1)*(p+1) ≤ q*r := Nat.mul_le_mul e.2.2.2.2.2 e'.2.2.2.2.2
  nlinarith

theorem cubic_targets_le_sources (hD : D ≤ 4) (n : ℕ) :
    (targets D n).card ≤ (sources D n).card := by
  let f := fun p => n.primeFactors.filter (edge D n p)
  rw [← Nat.mul_one (sources D n).card]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul (sources D n) f 1 ?_)
  · intro q hq
    obtain ⟨hm, p, e⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨(mem_filter.mp e.1).1, q, hm, e⟩,
      mem_filter.mpr ⟨hm,e⟩⟩
  · intro p _
    refine card_le_one.mpr ?_
    intro q hq r hr
    obtain ⟨mq,eq⟩ := mem_filter.mp hq
    obtain ⟨mr,er⟩ := mem_filter.mp hr
    exact cubic_unique eq (Nat.prime_of_mem_primeFactors mq) er
      (Nat.prime_of_mem_primeFactors mr) hD

theorem cubic_target_mod (hD : D ≤ 4) (hq : q ∈ targets D n) : 3 ∣ q-1 := by
  obtain ⟨hm, _, e⟩ := mem_filter.mp hq
  exact (edge_three e (Nat.prime_of_mem_primeFactors hm) hD).2.2

theorem cubic_source_length (hD : D ≤ 4) (hp : p ∈ sources D n) :
    3 ∣ n.factorization p + 1 := by
  obtain ⟨_, _, hm, e⟩ := mem_filter.mp hp
  exact (edge_three e (Nat.prime_of_mem_primeFactors hm) hD).2.1

/-- Intersections consume one unit of the 3-adic valuation for each vertex. -/
theorem cubic_overlap (hD : D ≤ 4) (hn : n.Perfect) :
    (sources D n).card + (targets D n).card ≤ n.primeFactors.card + n.factorization 3 := by
  rw [← card_union_add_card_inter]
  refine Nat.add_le_add (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
    (le_trans (card_le_card ?_) (aligned_count hn Nat.prime_three (by decide)))
  intro p hp
  obtain ⟨hs,ht⟩ := mem_inter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp ht).1, cubic_target_mod hD ht, cubic_source_length hD hs⟩

theorem cubic_density (hD : D ≤ 4) (hn : n.Perfect) :
    2 * (targets D n).card ≤ n.primeFactors.card + n.factorization 3 := by
  have := cubic_overlap hD hn
  have := cubic_targets_le_sources hD n
  omega

def exceptional (n : ℕ) := n.primeFactors.filter fun p => Odd (n.factorization p)

def heavy (n : ℕ) := n.primeFactors.filter fun p =>
  3 ∣ p-1 ∧ Even (n.factorization p) ∧ 4 ≤ n.factorization p ∧
    ¬3 ∣ n.factorization p + 1

theorem cubic_cover (hD : D ≤ 4) (n : ℕ) :
    targets D n ⊆ (aligned n 3 ∪ exceptional n) ∪ heavy n := by
  intro q hq
  have hm := (mem_filter.mp hq).1
  have hr := cubic_target_mod hD hq
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hm
  have ha := hp.factorization_pos_of_dvd hn hd
  by_cases hl : 3 ∣ n.factorization q + 1
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm,hr,hl⟩))
  by_cases he : Even (n.factorization q)
  · refine mem_union_right _ (mem_filter.mpr ⟨hm,hr,he,?_,hl⟩)
    rw [Nat.even_iff] at he
    omega
  · exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hm, Nat.not_even_iff_odd.mp he⟩))

theorem cubic_high_exponents (hD : D ≤ 4) (ho : Odd n) (hn : n.Perfect) :
    (targets D n).card ≤ n.factorization 3 + 1 + (heavy n).card := by
  refine (card_le_card (cubic_cover hD n)).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add
    (aligned_count hn Nat.prime_three (by decide)) (odd_exponent_count ho hn))) _

end
end UpwardOrder

#print axioms UpwardOrder.cubic_density
#print axioms UpwardOrder.cubic_high_exponents
