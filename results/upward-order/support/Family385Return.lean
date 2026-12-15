import Family385Core
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def feeds (n r : ℕ) := n.primeFactors.filter fun p => r ∣ row n p
def shared (n r : ℕ) : Prop := 2 ≤ (feeds n r).card
def ordinary (n : ℕ) (H : Finset ℕ) := H.filter fun p => Even (n.factorization p)
def exits (n : ℕ) (H : Finset ℕ) (r : ℕ) :=
  H.filter fun p => (row n p).factorization r = 1 ∨ (row n p).factorization r = 2

variable {n p r : ℕ} {H : Finset ℕ}

theorem no_loop (hp : p ∈ n.primeFactors) : ¬ p ∣ row n p := by
  intro hd
  have pp := Nat.prime_of_mem_primeFactors hp
  have ha : p ∣ p^(n.factorization p + 1) - 1 := by
    rw [← rep_mul pp.one_lt]
    exact dvd_mul_of_dvd_left hd _
  have hb : p ∣ p^(n.factorization p + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
  exact pp.not_dvd_one ((Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ pp.pos) hb).mp ha)

theorem in_n (ho : Odd n) (hn : n.Perfect) (hp : p ∈ n.primeFactors)
    (he : Even (n.factorization p)) (hr : r ∈ (row n p).primeFactors) : r ∈ n.primeFactors := by
  have heq := row_into hn hp hr
  have hodd : Odd (row n p) :=
    rep_odd (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) (by
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff]
      omega)
  rw [Nat.primeFactors_mul (by decide) hn.2.ne'] at heq
  apply (mem_union.mp heq).resolve_left
  intro h
  have he2 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr)
    Nat.prime_two).mp (Nat.dvd_of_mem_primeFactors h)
  exact hodd.not_two_dvd_nat (he2 ▸ Nat.dvd_of_mem_primeFactors hr)

theorem unique_value (ho : Odd n) (hn : n.Perfect) (hr : r ∈ n.primeFactors)
    (hu : ¬shared n r) (hp : p ∈ feeds n r) :
    n.factorization r = (row n p).factorization r := by
  have h2 : ¬r ∣ 2 := fun h => ho.not_two_dvd_nat
    (by rw [← (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) Nat.prime_two).mp h]
        exact Nat.dvd_of_mem_primeFactors hr)
  calc
    _ = (2*n).factorization r := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h2,zero_add]
    _ = ∑ x ∈ n.primeFactors, (row n x).factorization r := by
      rw [← perfect_rows hn,Nat.factorization_prod_apply (fun x _ => (row_pos n x).ne')]
    _ = _ := by
      apply sum_eq_single_of_mem p (mem_filter.mp hp).1
      intro x hx hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hle : (feeds n r).card ≤ 1 := Nat.le_of_lt_succ (not_le.mp hu)
      exact hne (card_le_one.mp hle x (mem_filter.mpr ⟨hx,hd⟩) p hp)

theorem exit_mem (hs : H ⊆ n.primeFactors) (hr : r.Prime) (hp : p ∈ exits n H r) :
    p ∈ feeds n r := by
  obtain ⟨h,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hs h,(hr.dvd_iff_one_le_factorization (row_pos _ _).ne').mpr (by omega)⟩

theorem unique_exit (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hu : ¬shared n r) :
    (exits n H r).card ≤ if n.factorization r = 1 ∨ r ∈ S 3 n then 1 else 0 := by
  have sub : exits n H r ⊆ feeds n r :=
    fun _ hp => exit_mem hs (Nat.prime_of_mem_primeFactors hr) hp
  split
  · exact (card_le_card sub).trans (Nat.le_of_lt_succ (not_le.mp hu))
  · next h =>
    by_contra! hnz
    obtain ⟨p,hp⟩ := card_pos.mp hnz
    have hv := unique_value ho hn hr hu (sub hp)
    rcases (mem_filter.mp hp).2 with he | he
    · exact h (Or.inl (hv.trans he))
    · exact h (Or.inr (mem_filter.mpr ⟨hr,by rw [hv,he]⟩))

theorem long_cover (po : PrimeOrders) (ho : Odd n) (hn : n.Perfect)
    (hh : ∀ p ∈ H, p ∈ n.primeFactors ∧ Even (n.factorization p) ∧ 11 ≤ n.factorization p) :
    H ⊆ n.primeFactors.biUnion (exits n H) := by
  intro p hp
  obtain ⟨h,he,hl⟩ := hh p hp
  obtain ⟨r,hr,hv⟩ := po p (n.factorization p + 1) (Nat.prime_of_mem_primeFactors h).two_le
    (by omega)
  have hh' : p ∈ exits n H r := mem_filter.mpr ⟨hp,hv⟩
  have hrd := (mem_filter.mp (exit_mem (fun q hq => (hh q hq).1) hr hh')).2
  have hrr := in_n ho hn h he (Nat.mem_primeFactors.mpr ⟨hr,hrd,(row_pos _ _).ne'⟩)
  exact mem_biUnion.mpr ⟨r,hrr,hh'⟩

theorem return_count (po : PrimeOrders) (ho : Odd n) (hn : n.Perfect)
    (hh : ∀ p ∈ H, p ∈ n.primeFactors ∧ Even (n.factorization p) ∧ 11 ≤ n.factorization p) :
    H.card ≤ 1 + (S 3 n).card +
      ∑ r ∈ n.primeFactors with shared n r, (exits n H r).card := by
  have hss : H ⊆ n.primeFactors := fun p hp => (hh p hp).1
  have h := (card_le_card (long_cover po ho hn hh)).trans card_biUnion_le
  apply h.trans
  apply le_trans (b := (n.primeFactors.filter fun r => Odd (n.factorization r)).card +
    (S 3 n).card + ∑ r ∈ n.primeFactors with shared n r, (exits n H r).card)
  · rw [S,card_filter,card_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    by_cases hs : shared n r
    · simp only [hs, ↓reduceIte]
      omega
    have hu := unique_exit ho hn hss hr hs
    simp only [S,mem_filter,hr,true_and] at hu
    simp only [Nat.odd_iff]
    split_ifs at hu ⊢ <;> omega
  · exact Nat.add_le_add_right (Nat.add_le_add_right (odd_exponent_count ho hn) _) _

theorem high_return (po : PrimeOrders) (ho : Odd n) (hn : n.Perfect) (l : ℕ) :
    (ordinary n (high l n 10)).card ≤ 1 + (S 3 n).card +
      ∑ r ∈ n.primeFactors with shared n r, (exits n (ordinary n (high l n 10)) r).card := by
  apply return_count po ho hn
  intro q hq
  obtain ⟨h,he⟩ := mem_filter.mp hq
  exact ⟨(mem_filter.mp (mem_filter.mp h).1).1,he,high_cap ho hn h⟩

#print axioms no_loop
#print axioms in_n
#print axioms unique_value
#print axioms exit_mem
#print axioms unique_exit
#print axioms long_cover
#print axioms return_count
#print axioms high_return
end
end UpwardOrder.Family385
