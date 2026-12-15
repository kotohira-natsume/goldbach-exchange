import UpRecordTargets

/-! Control the first two layers coming from a row of arbitrary exponent.
Only the actual orders used on the first step are bounded. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y r u k h b H : ℕ} {Q : Finset ℕ}

variable {A B : Finset ℕ}

def indexSum (H : ℕ) := ∑ d ∈ Icc 1 H, d

def firstLayer (n H x : ℕ) := (squares n).filter fun p =>
  x ∈ feeds n p ∧ deg x p ≤ H

def twoLayers (n H x : ℕ) := (squares n).filter fun q =>
  q ∈ firstLayer n H x ∨ ∃ p ∈ firstLayer n H x, q ∣ row n p

theorem row_order_pos (hp : p ∈ n.primeFactors) (hx : x ∈ feeds n p) :
    0 < deg x p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨pp⟩
  have hxp := (mem_filter.mp hx).1
  have h0 : (x : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors hxp)).mp h
    exact no_loop hxp (he ▸ (mem_filter.mp hx).2)
  exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one h0) (Nat.sub_pos_of_lt pp.one_lt)

theorem first_product (ho : Odd n) (hx : x ∈ n.primeFactors) (hH : 0 < H) :
    2 * (∏ p ∈ firstLayer n H x, p) ≤ x^indexSum H := by
  let m := ∏ d ∈ Icc 1 H, (x^d-1)
  have px := Nat.prime_of_mem_primeFactors hx
  have hpos : 0 < m := prod_pos fun d hd => Nat.sub_pos_of_lt
    (one_lt_pow₀ px.one_lt (Nat.ne_of_gt (mem_Icc.mp hd).1))
  have hsub : insert 2 (firstLayer n H x) ⊆ m.primeFactors := by
    apply insert_subset
    · have hox := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hx))
      have h2 : 2 ∣ x^1-1 := by rw [pow_one]; omega
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2.trans
        (dvd_prod_of_mem (fun d => x^d-1) (mem_Icc.mpr ⟨le_rfl,hH⟩)),hpos.ne'⟩
    intro p hp
    obtain ⟨hps,hf,hd⟩ := mem_filter.mp hp
    have hpn := (mem_filter.mp hps).1
    have hdv : p ∣ x^(deg x p)-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ px.pos),
        Nat.cast_pow,Nat.cast_one,deg,pow_orderOf_eq_one,sub_self]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpn,hdv.trans
      (dvd_prod_of_mem (fun d => x^d-1) (mem_Icc.mpr ⟨row_order_pos hpn hf,hd⟩)),hpos.ne'⟩
  have h2 : 2 ∉ firstLayer n H x := fun h => ho.not_two_dvd_nat
    (Nat.dvd_of_mem_primeFactors (mem_filter.mp (mem_filter.mp h).1).1)
  have he := Nat.le_of_dvd hpos
    ((prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _))
  rw [prod_insert h2] at he
  refine he.trans ?_
  rw [indexSum,← prod_pow_eq_pow_sum]
  exact prod_le_prod fun _ _ => Nat.sub_le _ _

theorem layer_support (n H x : ℕ) :
    (∏ q ∈ twoLayers n H x, q) ≤
      (∏ p ∈ firstLayer n H x, p) * ∏ p ∈ firstLayer n H x, row n p := by
  let m := (∏ p ∈ firstLayer n H x, p) * ∏ p ∈ firstLayer n H x, row n p
  have hm : 0 < m := Nat.mul_pos
    (prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp
      (mem_filter.mp hp).1).1).pos) (prod_pos fun _ _ => row_pos _ _)
  have hs : twoLayers n H x ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨hh,h⟩ := mem_filter.mp hq
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hh).1,?_,hm.ne'⟩
    rcases h with h|⟨p,hp,hd⟩
    · exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun p => p) h) _
    · exact dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (row n) hp)) _
  exact Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _))

theorem two_layer_cap (ho : Odd n) (hn : n.Perfect) (hx : x ∈ n.primeFactors)
    (hH : 0 < H) :
    volume (twoLayers n H x) ≤ (x+1)^(3 * indexSum H) := by
  have h1 := first_product ho hx hH
  have h2 : volume (firstLayer n H x) ≤ x^indexSum H :=
    (shift_support hn ((filter_subset _ _).trans (filter_subset _ _))).trans h1
  have h3 : (∏ p ∈ firstLayer n H x, row n p) ≤ (x^indexSum H)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left h2 2)
    rw [volume,← prod_pow]
    apply prod_le_prod
    intro p hp
    rw [square_row (mem_filter.mp (mem_filter.mp hp).1).2]
    nlinarith
  have he : twoLayers n H x ⊆ n.primeFactors :=
    (filter_subset _ _).trans (filter_subset _ _)
  refine (shift_support hn he).trans ((Nat.mul_le_mul_left _ (layer_support n H x)).trans ?_)
  rw [← mul_assoc]
  refine (Nat.mul_le_mul h1 h3).trans ?_
  rw [mul_comm 3,pow_mul]
  exact (show x^indexSum H * (x^indexSum H)^2 = (x^indexSum H)^3 by ring).le.trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ x) _) _)

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.row_order_pos
#print axioms UpwardOrder.Family385.first_product
#print axioms UpwardOrder.Family385.layer_support
#print axioms UpwardOrder.Family385.two_layer_cap
