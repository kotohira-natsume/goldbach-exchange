import UpShareWeight
import CubicEdges
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

/-- All square rows in the class 1 mod 3. -/
def block (n : ℕ) :=
  n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x-1

variable {n p q x : ℕ}

theorem block_prime (hx : x ∈ block n) : x.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hx).1

theorem block_residue (hx : x ∈ block n) : x % 3 = 1 := by
  have h := (block_prime hx).one_lt
  have := (mem_filter.mp hx).2.2
  omega

theorem block_large (hx : x ∈ block n) : 3 < x := by
  have := (block_prime hx).one_lt
  have := block_residue hx
  omega

theorem block_three (hx : x ∈ block n) : 3 ∣ row n x :=
  row_dvd_of_dvd_length (block_prime hx) (mem_filter.mp hx).2.2
    (by rw [(mem_filter.mp hx).2.1])

theorem square_residue (hq : q.Prime) (ha : n.factorization p = 2)
    (hd : q ∣ row n p) : q = 3 ∨ 3 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [square_row ha] at hd
  have hz : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q)^3 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hz
  have hne : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hz
  rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
  · have he := orderOf_eq_one_iff.mp h
    have hd3 : q ∣ 3 := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [he] at hz
      push_cast
      linear_combination hz
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3)
  · right
    rw [← h]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

theorem square_mark (hp : p ∈ n.primeFactors) (hq : q.Prime)
    (ha : n.factorization p = 2) (hlt : p < q) (hd : q ∣ row n p) :
    edge 3 n p q := by
  have : Fact q.Prime := ⟨hq⟩
  have pp := Nat.prime_of_mem_primeFactors hp
  have hi : p ∈ incoming n q := by
    refine mem_filter.mpr ⟨hp,hlt.ne,?_⟩
    rw [Nat.sum_divisors_prime_pow pp]
    exact hd
  rw [square_row ha] at hd
  have hz : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q)^3 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hz
  have h : deg p q = 3 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
    · have he := congrArg ZMod.val (orderOf_eq_one_iff.mp h)
      rw [ZMod.val_natCast_of_lt hlt,ZMod.val_one] at he
      exact (pp.ne_one he).elim
    exact h
  exact ⟨hi,by rw [h]; decide,h.le,by rw [h]; decide,by rw [ha]; decide,hlt⟩

theorem pair_space (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q.Prime) (h3 : q ≠ 3) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) : 3*q ≤ p+x+1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hc := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm h3)
  have h1 := block_residue hp
  have h2 := block_residue hx
  rw [square_row (mem_filter.mp hp).2.1] at hd
  rw [square_row (mem_filter.mp hx).2.1] at hf
  have ha : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hb : (x : ZMod q)^2+x+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hf
  have hz : ((p : ZMod q) - x)*(p+x+1) = 0 := by linear_combination ha - hb
  rcases mul_eq_zero.mp hz with h|h
  · have eq := sub_eq_zero.mp h
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hh : q ∣ x-p := by
        rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hlt.le,eq,sub_self]
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
        (hc.mul_dvd_of_dvd_of_dvd (by omega) hh)
      omega
    · have hh : q ∣ p-x := by
        rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hlt.le,eq,sub_self]
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
        (hc.mul_dvd_of_dvd_of_dvd (by omega) hh)
      omega
  · have hh : q ∣ p+x+1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using h
    exact Nat.le_of_dvd (Nat.succ_pos _) (hc.mul_dvd_of_dvd_of_dvd (by omega) hh)

theorem second_far (ho : Odd n) (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q ∈ n.primeFactors) (hlt : p < q) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) : 2*q < x := by
  have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
  have hqo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have h3 := block_large hp
  have h := pair_space hp hx (Nat.prime_of_mem_primeFactors hq) (by omega) hne hd hf
  rw [Nat.odd_iff] at hpo hqo
  omega

#print axioms block_prime
#print axioms block_residue
#print axioms block_large
#print axioms block_three
#print axioms square_residue
#print axioms square_mark
#print axioms pair_space
#print axioms second_far
end
end UpwardOrder.Family385
