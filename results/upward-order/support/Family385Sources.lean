import Family385Input
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def S (l n : ℕ) := n.primeFactors.filter fun p => l ∣ n.factorization p + 1
def T (l n : ℕ) := n.primeFactors.filter fun q =>
  ∃ p ∈ S l n, q ∣ (p ^ (l - 1)).divisors.sum id
def supp (l p : ℕ) := (rep p l).primeFactors
def singles (l n : ℕ) := (S l n).filter fun p => (supp l p).card = 1

variable {n p q l : ℕ}

theorem row_pos (n p : ℕ) : 0 < row n p := rep_pos p (Nat.succ_pos _)

theorem row_into {r : ℕ} (hn : n.Perfect) (hp : p ∈ n.primeFactors)
    (hr : r ∈ (row n p).primeFactors) : r ∈ (2*n).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
    (Nat.dvd_of_mem_primeFactors hr).trans (by
      rw [← perfect_rows hn]
      exact dvd_prod_of_mem (row n) hp),mul_ne_zero (by decide) hn.2.ne'⟩

theorem short_into (hp : p ∈ S l n) : rep p l ∣ row n p := by
  obtain ⟨h,hd⟩ := mem_filter.mp hp
  exact rep_dvd (Nat.prime_of_mem_primeFactors h).one_lt hd

theorem support_T (ho : Odd n) (hn : n.Perfect) (hl : Odd l)
    (hp : p ∈ S l n) : supp l p ⊆ T l n := by
  intro q hq
  have h := (mem_filter.mp hp).1
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hodd := (rep_odd (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)) hl).of_dvd_nat hd
  have he := row_into hn h (r := q) (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hq,hd.trans (short_into hp),(row_pos _ _).ne'⟩)
  rw [Nat.primeFactors_mul (by decide) hn.2.ne'] at he
  refine mem_filter.mpr ⟨(mem_union.mp he).resolve_left (fun hh => ?_),p,hp,?_⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq)
      Nat.prime_two).mp (Nat.dvd_of_mem_primeFactors hh)
    exact hodd.not_two_dvd_nat (by rw [eq])
  · rw [Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors h),
      Nat.sub_add_cancel hl.pos]
    exact hd

theorem support_pos (hl : 2 < l) (hp : p ∈ S l n) : 0 < (supp l p).card := by
  have h := rep_large (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt
    (show 1 < l by omega)
  obtain ⟨r,hr,hdiv⟩ := Nat.exists_prime_and_dvd (show rep p l ≠ 1 by omega)
  exact card_pos.mpr ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hdiv,by omega⟩⟩

theorem single_value (nl : Nagell) (ho : Odd n) (hl : 2 < l) (hol : Odd l)
    (hp : p ∈ S l n) (he : supp l p = {q}) :
    rep p l = q ∨ (p = 3 ∧ q = 11 ∧ l = 5) := by
  have h := (mem_filter.mp hp).1
  have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have hpp := (Nat.prime_of_mem_primeFactors h).one_lt
  have hq : q ∈ (rep p l).primeFactors := by change q ∈ supp l p; simp [he]
  have qp := Nat.prime_of_mem_primeFactors hq
  have hpos := (rep_pos p (by omega : 0 < l)).ne'
  have hk := qp.factorization_pos_of_dvd hpos (Nat.dvd_of_mem_primeFactors hq)
  have eq := Nat.prod_primeFactors_pow_factorization hpos
  unfold supp at he
  rw [he,prod_singleton] at eq
  by_cases hk1 : (rep p l).factorization q = 1
  · left
    rwa [hk1,pow_one] at eq
  rw [Nat.odd_iff] at hol hpo
  rcases nl p q l _ hpp qp.one_lt hl (by omega) eq with h1 | h2 | h3
  · exact Or.inr ⟨h1.1,h1.2.1,h1.2.2.1⟩
  · omega
  · omega

theorem same_single (nl : Nagell) (ho : Odd n) (hl : 2 < l) (hol : Odd l)
    {r : ℕ} (hp : p ∈ S l n) (hr : r ∈ S l n)
    (he : supp l p = {q}) (hf : supp l r = {q}) : p = r := by
  have small (x : ℕ) (h : x ∈ S l n) (e : rep x l = q) (hq : q = 11) (h5 : l = 5) : False := by
    rw [h5,hq] at e
    have ge := (rep_inc (by decide : 1 < 5)).monotone
      (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).two_le
    have hc : rep 2 5 = 31 := by decide
    change rep 2 5 ≤ rep x 5 at ge
    omega
  rcases single_value nl ho hl hol hp he with a|⟨a,b,c⟩ <;>
    rcases single_value nl ho hl hol hr hf with d|⟨d,f,g⟩
  · exact (rep_inc (by omega : 1 < l)).injective (a.trans d.symm)
  · exact (small p hp a f g).elim
  · exact (small r hr d b c).elim
  · exact a.trans d.symm

theorem single_count (nl : Nagell) (ho : Odd n) (hn : n.Perfect)
    (hl : 2 < l) (hol : Odd l) : (singles l n).card ≤ (T l n).card := by
  have aux (p : ℕ) (hp : p ∈ singles l n) : ∃ q, supp l p = {q} :=
    card_eq_one.mp (mem_filter.mp hp).2
  choose! f hf using aux
  apply card_le_card_of_injOn f
  · intro p hp
    exact support_T ho hn hol (mem_filter.mp hp).1 (by rw [hf p hp]; simp)
  · intro p hp r hr he
    exact same_single nl ho hl hol (mem_filter.mp hp).1 (mem_filter.mp hr).1
      (hf p hp) (by rw [hf r hr, he])

#print axioms row_pos
#print axioms row_into
#print axioms short_into
#print axioms support_T
#print axioms support_pos
#print axioms single_value
#print axioms same_single
#print axioms single_count
end
end UpwardOrder.Family385
