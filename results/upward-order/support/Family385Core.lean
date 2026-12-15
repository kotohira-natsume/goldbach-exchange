import Family385Sources
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def hit (l n q : ℕ) := (S l n).filter fun p => q ∈ supp l p
def high (l n B : ℕ) := (T l n).filter fun q => B < (hit l n q).card
def core (l n B : ℕ) := (S l n).filter fun p =>
  2 ≤ (supp l p).card ∧ ∀ q ∈ supp l p, q < p ∧ B < (hit l n q).card

variable {l n q p : ℕ}

theorem cap (ho : Odd n) (hn : n.Perfect) (hq : q ∈ n.primeFactors) (l : ℕ) :
    (hit l n q).card ≤ n.factorization q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have h2 : ¬q ∣ 2 := fun h => ho.not_two_dvd_nat
    (by rw [← (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]
        exact Nat.dvd_of_mem_primeFactors hq)
  have aux (p : ℕ) (h : p ∈ hit l n q) : q ∣ row n p :=
    (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).2).trans (short_into (mem_filter.mp h).1)
  have hh := row_count hn hp (hit l n q)
    ((filter_subset _ _).trans (filter_subset _ _)) aux
  rwa [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2,zero_add] at hh

theorem high_cap (ho : Odd n) (hn : n.Perfect) {B : ℕ} (hq : q ∈ high l n B) :
    B < n.factorization q :=
  (mem_filter.mp hq).2.trans_le (cap ho hn (mem_filter.mp (mem_filter.mp hq).1).1 l)

theorem root_eq (hp : p ∈ hit l n q) : (p : ZMod q)^l = 1 := by
  have pp := (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1).one_lt
  have hd : q ∣ p^l - 1 := by
    rw [← rep_mul pp]
    exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).2) _
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ pp.le),
    Nat.cast_pow,Nat.cast_one,sub_eq_zero] at hd
  exact hd

theorem up_bound (hl : 0 < l) (hq : q.Prime) (n : ℕ) :
    ((hit l n q).filter fun p => p ≤ q).card ≤ l-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let U := (hit l n q).filter fun p => p ≤ q
  have spec (p : ℕ) (hp : p ∈ U) : p < q ∧ (p : ZMod q)^l = 1 := by
    obtain ⟨h,he⟩ := mem_filter.mp hp
    have hx := root_eq h
    refine ⟨lt_of_le_of_ne he (fun heq => ?_),hx⟩
    rw [heq,ZMod.natCast_self,zero_pow hl.ne'] at hx
    exact zero_ne_one hx
  have h1 : 1 ∉ U := fun h =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).ne_one rfl
  have h (p : ℕ) (hp : p ∈ insert 1 U) : p < q ∧ (p : ZMod q)^l = 1 := by
    rcases mem_insert.mp hp with rfl|hu
    · exact ⟨hq.one_lt,by simp⟩
    exact spec p hu
  have hi : (insert 1 U).card ≤ l := by
    refine le_trans ?_ ((Polynomial.nthRoots l (1 : ZMod q)).toFinset_card_le.trans
      (Polynomial.card_nthRoots _ _))
    apply card_le_card_of_injOn (fun p : ℕ => (p : ZMod q))
    · exact fun p hp => Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hl).mpr (h p hp).2)
    · intro p hp r hr he
      simpa only [ZMod.val_natCast_of_lt (h p hp).1,ZMod.val_natCast_of_lt (h r hr).1]
        using congrArg ZMod.val he
  rw [card_insert_of_notMem h1] at hi
  exact Nat.le_sub_one_of_lt hi

theorem core_bound (nl : Nagell) (ho : Odd n) (hn : n.Perfect) (hl : 2 < l) (hol : Odd l)
    (B : ℕ) : (S l n).card ≤ (core l n B).card + (T l n).card * (l + B) := by
  let escape (q : ℕ) := if (hit l n q).card ≤ B then hit l n q
    else (hit l n q).filter fun p => p ≤ q
  have esc : ((T l n).biUnion escape).card ≤ (T l n).card * (l-1+B) := by
    apply card_biUnion_le_card_mul
    intro q hq
    dsimp only [escape]
    split
    · omega
    · have := up_bound (by omega : 0 < l) (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) n
      omega
  have sub : S l n ⊆ core l n B ∪ (singles l n ∪ (T l n).biUnion escape) := by
    intro p hp
    by_cases hs : (supp l p).card = 1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,hs⟩))
    by_cases hall : ∀ q ∈ supp l p, q < p ∧ B < (hit l n q).card
    · have := support_pos hl hp
      exact mem_union_left _ (mem_filter.mpr ⟨hp,by omega,hall⟩)
    push Not at hall
    obtain ⟨q,hq,h⟩ := hall
    have hh : p ∈ hit l n q := mem_filter.mpr ⟨hp,hq⟩
    refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
      ⟨q,support_T ho hn hol hp hq,?_⟩))
    dsimp only [escape]
    split
    · exact hh
    · exact mem_filter.mpr ⟨hh,le_of_not_gt fun e => by have := h e; omega⟩
  have hcount := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (single_count nl ho hn hl hol) esc)) _))
  have he : l+B = 1+(l-1+B) := by omega
  rwa [he, Nat.mul_add, Nat.mul_one]

-- The catalogue includes two unused let bindings. Preserve its bytes verbatim.
set_option linter.unusedVariables false in
theorem source_iff_core (nl : Nagell) (B : ℕ) :
    (by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let sources := fun (l n : ℕ) =>
      n.primeFactors.filter fun p => l ∣ n.factorization p + 1
    let targets := fun (l n : ℕ) => n.primeFactors.filter fun q =>
      ∃ p ∈ sources l n, q ∣ sigma (p ^ (l - 1))
    ∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧
      ∀ n : ℕ, Odd n → n.Perfect → (sources l n).card ≤ K * ((targets l n).card + 1)) ↔
    ∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧
      ∀ n : ℕ, Odd n → n.Perfect → (core l n B).card ≤ K * ((T l n).card + 1) := by
  change (∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧
    ∀ n : ℕ, Odd n → n.Perfect → (S l n).card ≤ K * ((T l n).card + 1)) ↔ _
  constructor
  · intro h l hl h3
    obtain ⟨K,hK,hu⟩ := h l hl h3
    exact ⟨K,hK,fun n ho hn => (card_le_card (filter_subset _ _)).trans (hu n ho hn)⟩
  · intro h l hl h3
    obtain ⟨K,hK,hu⟩ := h l hl h3
    refine ⟨K+(l+B),by omega,?_⟩
    intro n ho hn
    apply (core_bound nl ho hn h3 (hl.odd_of_ne_two (by omega)) B).trans
    rw [Nat.add_mul, Nat.mul_comm (T l n).card]
    exact Nat.add_le_add (hu n ho hn) (Nat.mul_le_mul_left _ (Nat.le_succ _))

#print axioms cap
#print axioms high_cap
#print axioms root_eq
#print axioms up_bound
#print axioms core_bound
#print axioms source_iff_core
end
end UpwardOrder.Family385
