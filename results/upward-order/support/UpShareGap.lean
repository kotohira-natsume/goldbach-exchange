import UpShareRoots
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

variable {n p q x : ℕ}

theorem block_odd (hx : x ∈ block n) : Odd x :=
  (block_prime hx).odd_of_ne_two (by have := block_large hx; omega)

theorem second_exact (ho : Odd n) (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q ∈ n.primeFactors) (hlt : p < q) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) :
    x+p+1 = 3*q ∨ 6*q < x := by
  have hfar := second_far ho hp hx hq hlt hne hd hf
  have qp := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨qp⟩
  have h3 : 3 < q := (block_large hp).trans hlt
  have h6 : Nat.Coprime 6 q := Nat.Coprime.mul_left
    (Nat.coprime_two_left.mpr (qp.odd_of_ne_two (by omega)))
    ((Nat.coprime_primes Nat.prime_three qp).mpr (by omega))
  have h1 := block_residue hp
  have h2 := block_residue hx
  have hpo := Nat.odd_iff.mp (block_odd hp)
  have hxo := Nat.odd_iff.mp (block_odd hx)
  have hqo := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
  have hge := pair_space hp hx qp (by omega) hne hd hf
  rw [square_row (mem_filter.mp hp).2.1] at hd
  rw [square_row (mem_filter.mp hx).2.1] at hf
  have ha : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hb : (x : ZMod q)^2+x+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hf
  have hz : ((x : ZMod q) - p)*(x+p+1) = 0 := by linear_combination hb - ha
  rcases mul_eq_zero.mp hz with h|h
  · have hh : q ∣ x-p := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega : p ≤ x),h]
    have := Nat.le_of_dvd (by omega : 0 < x-p) (h6.mul_dvd_of_dvd_of_dvd (by omega) hh)
    omega
  · have hh : q ∣ x+p+1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using h
    by_cases he : x+p+1 = 3*q
    · exact Or.inl he
    have hv := Nat.dvd_sub hh (dvd_mul_left q 3)
    have := Nat.le_of_dvd (by omega : 0 < x+p+1-3*q)
      (h6.mul_dvd_of_dvd_of_dvd (by omega) hv)
    omega

theorem small_output (hx : x ∈ block n) (hu : x ∈ sources 3 n)
    (hq : q.Prime) (h3 : q ≠ 3) (hqx : q < x) (hd : q ∣ row n x) :
    3*q < x := by
  obtain ⟨_,z,hz,e⟩ := mem_filter.mp hu
  have zp := Nat.prime_of_mem_primeFactors hz
  have hxz := e.2.2.2.2.2
  have hx3 := block_large hx
  have cp := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm h3)
  have cz := Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three zp).mpr (by omega))
    ((Nat.coprime_primes hq zp).mpr (by omega))
  have hv := cz.mul_dvd_of_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd (block_three hx) hd) (edge_row e)
  have ht := Nat.le_of_dvd (row_pos n x) hv
  rw [square_row (mem_filter.mp hx).2.1] at ht
  have haz := Nat.odd_iff.mp (zp.odd_of_ne_two (by omega))
  have hax := Nat.odd_iff.mp (block_odd hx)
  by_contra! h
  nlinarith [Nat.mul_le_mul h (show x+2 ≤ z by omega)]

theorem active_far (ho : Odd n) (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q ∈ n.primeFactors) (hlt : p < q) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) (hu : x ∈ sources 3 n) : 6*q < x := by
  have h := second_far ho hp hx hq hlt hne hd hf
  have h3 := block_large hp
  have := small_output hx hu (Nat.prime_of_mem_primeFactors hq) (by omega) (by omega) hf
  rcases second_exact ho hp hx hq hlt hne hd hf with h|h <;> omega

theorem another_feed (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (ha : n.factorization p = 2)
    (hb : 2 ≤ n.factorization q) (hlt : p < q) (hd : q ∣ row n p) :
    ∃ x ∈ feeds n q, p ≠ x := by
  have h1 := square_up_one (Nat.prime_of_mem_primeFactors hq) ha hlt hd
  by_contra! hh
  have hu : ¬shared n q := by
    have hi : (feeds n q).card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      (hh x hx).symm.trans (hh y hy))
    unfold shared
    omega
  have := unique_value ho hn hq hu (one_feed hp hq h1)
  omega

theorem second_choice (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ block n) (hq : q ∈ n.primeFactors) (hb : 2 ≤ n.factorization q)
    (hlt : p < q) (hd : q ∣ row n p) :
    ∃ x ∈ feeds n q, p ≠ x ∧
      (x ∈ block n → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x)) := by
  obtain ⟨x,hx,hne⟩ := another_feed ho hn (mem_filter.mp hp).1 hq
    (mem_filter.mp hp).2.1 hb hlt hd
  have hf := (mem_filter.mp hx).2
  exact ⟨x,hx,hne,fun hx' => ⟨second_far ho hp hx' hq hlt hne hd hf,
    active_far ho hp hx' hq hlt hne hd hf⟩⟩

#print axioms block_odd
#print axioms second_exact
#print axioms small_output
#print axioms active_far
#print axioms another_feed
#print axioms second_choice
end
end UpwardOrder.Family385
