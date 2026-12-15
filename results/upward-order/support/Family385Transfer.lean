import Family385Load
import Family385Spectral
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

def solo (n : ℕ) (H : Finset ℕ) := n.primeFactors.filter fun r =>
  ¬shared n r ∧ (exits n H r).Nonempty ∧
    (n.factorization r = 1 ∨ n.factorization r = 2)
def bill (n : ℕ) (H : Finset ℕ) : ℝ :=
  (∑ r ∈ solo n H, L r) +
    ∑ r ∈ n.primeFactors with shared n r, ((exits n H r).card : ℝ) * L r

variable {n l : ℕ} {H : Finset ℕ}

theorem low_account (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors) :
    ∑ p ∈ H, lowOdd n p = bill n H := by
  unfold lowOdd bill solo
  rw [sum_comm,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((exits n H r).card : ℝ)*L r = _
  by_cases ht : shared n r
  · simp [ht]
  by_cases hne : (exits n H r).Nonempty
  · obtain ⟨p,hp⟩ := hne
    have sub : exits n H r ⊆ feeds n r :=
      fun _ hx => exit_mem hs (Nat.prime_of_mem_primeFactors hr) hx
    have hle : (exits n H r).card ≤ 1 :=
      (card_le_card sub).trans (Nat.le_of_lt_succ (not_le.mp ht))
    have hnz : (exits n H r).Nonempty := ⟨p,hp⟩
    have he := le_antisymm hle (card_pos.mpr hnz)
    have h12 : n.factorization r = 1 ∨ n.factorization r = 2 := by
      rw [unique_value ho hn hr ht (sub hp)]
      exact (mem_filter.mp hp).2
    simp [ht,hnz,h12,he]
  · simp [ht,not_nonempty_iff_eq_empty.mp hne]

theorem charge (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hs : H ⊆ n.primeFactors)
    (ha : ∀ q ∈ H, 160 ≤ n.factorization q) :
    ∑ q ∈ H, (n.factorization q : ℝ) * L q ≤ 20 * (bill n H + L 2) := by
  have hh := sum_le_sum (s := H) (fun q hq => all_rows di em ho hn (hs hq) (ha q hq))
  rw [sum_add_distrib,← sum_div,low_account ho hn hs,← sum_filter,sum_const,nsmul_eq_mul] at hh
  have hi : (H.filter fun q => Odd (n.factorization q)).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ hs)).trans (odd_exponent_count ho hn)
  have hle := mul_le_mul_of_nonneg_right
    (show ((H.filter fun q => Odd (n.factorization q)).card : ℝ) ≤ 1 by exact_mod_cast hi)
    (lnonneg (by decide : 0 < 2))
  linarith

theorem core_transfer (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hol : Odd l) :
    ((l-1 : ℕ) : ℝ) * ∑ p ∈ core l n 159, L p ≤
      20 * (bill n (high l n 159) + L 2) :=
  (core_load ho hn hol 159).trans
    (charge di em ho hn (high_sub _ _ _) fun _ hq => high_cap ho hn hq)

theorem card_transfer (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hol : Odd l) :
    ((l-1 : ℕ) : ℝ) * (core l n 159).card ≤
      40 * (bill n (high l n 159) + L 2) := by
  have h := sum_le_sum (s := core l n 159) (fun _ hp =>
    log_half (Nat.prime_of_mem_primeFactors (core_sub _ _ _ hp)))
  rw [sum_const,nsmul_eq_mul] at h
  have hv := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (l-1))
  linarith [core_transfer di em ho hn hol]

#print axioms low_account
#print axioms charge
#print axioms core_transfer
#print axioms card_transfer
end
end UpwardOrder.Family385
