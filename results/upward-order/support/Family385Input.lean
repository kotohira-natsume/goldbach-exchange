import OrderBalance
import AbcRadical

/- Statement interfaces only. The upstream references are in FAMILY385.md. -/
namespace UpwardOrder.Family385
open Finset Abc
noncomputable section

def rep (x m : ℕ) := ∑ j ∈ range m, x ^ j
def simple (N : ℕ) := ∏ p ∈ N.primeFactors with N.factorization p = 1, p

def Beal : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z → a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

def PrimeOrders : Prop :=
  ∀ x m : ℕ, 2 ≤ x → 12 ≤ m → ∃ r : ℕ, r.Prime ∧
    ((rep x m).factorization r = 1 ∨ (rep x m).factorization r = 2)

def Nagell : Prop :=
  ∀ x y m k : ℕ, 1 < x → 1 < y → 2 < m → 2 ≤ k → rep x m = y ^ k →
    (x = 3 ∧ y = 11 ∧ m = 5 ∧ k = 2) ∨
    (x = 7 ∧ y = 20 ∧ m = 4 ∧ k = 2) ∨
    (x = 18 ∧ y = 7 ∧ m = 3 ∧ k = 3)

def EvenPowerEstimate : Prop :=
  ∀ x r : ℕ, 2 ≤ x → 1 ≤ r →
    (0.238 * (r : ℝ) - 9.84) * L x < L (simple (x^(2*r) - 1))

variable {x m d : ℕ}

theorem rep_pos (x : ℕ) (hm : 0 < m) : 0 < rep x m := by
  exact lt_of_lt_of_le (show 0 < x^0 by simp)
    (single_le_sum (f := fun i => x^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hm))

theorem rep_inc (hm : 1 < m) : StrictMono (fun x : ℕ => rep x m) := by
  intro x y h
  exact sum_lt_sum (fun i _ => Nat.pow_le_pow_left h.le i)
    ⟨1,mem_range.mpr hm,by simpa using h⟩

theorem rep_large (hx : 1 < x) (hm : 1 < m) : 1 < rep x m := by
  exact lt_of_lt_of_le (show 1 < x^1 by simpa)
    (single_le_sum (f := fun i => x^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hm))

theorem rep_mul (hx : 1 < x) (m : ℕ) : rep x m * (x-1) = x^m - 1 :=
  geom_sum_mul_of_one_le hx.le _

theorem rep_dvd (hx : 1 < x) (hd : d ∣ m) : rep x d ∣ rep x m := by
  apply Nat.dvd_of_mul_dvd_mul_right (show 0 < x-1 by omega)
  rw [rep_mul hx, rep_mul hx]
  obtain ⟨k,rfl⟩ := hd
  simpa only [pow_mul,one_pow] using Nat.sub_dvd_pow_sub_pow (x^d) 1 k

theorem rep_odd (hx : Odd x) (hm : Odd m) : Odd (rep x m) := by
  rw [Nat.odd_iff] at hx hm ⊢
  have e : (x : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod x 2,hx,Nat.cast_one]
  have h : (rep x m : ZMod 2) = 1 := by
    simp only [rep,Nat.cast_sum,Nat.cast_pow,e,one_pow,sum_const,card_range,
      nsmul_eq_mul,mul_one]
    rw [← ZMod.natCast_mod m 2,hm,Nat.cast_one]
  simpa only [ZMod.val_natCast,ZMod.val_one] using congrArg ZMod.val h

theorem no_high_power (hb : Beal) (hx : 1 < x) (hm : 3 ≤ m)
    {y k : ℕ} (hk : 3 ≤ k) : rep x m * (x-1) ≠ y^k := by
  intro he
  have hp : 0 < y^k := he ▸ Nat.mul_pos (rep_pos x (by omega)) (Nat.sub_pos_of_lt hx)
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_pow (by omega : k ≠ 0)] at hp
    omega
  have eq : 1^3 + y^k = x^m := by
    rw [one_pow,← he,rep_mul hx]
    exact Nat.add_sub_of_le (Nat.one_le_pow _ _ hx.le)
  obtain ⟨p,pp,h,_⟩ := hb 1 y x 3 k m (by decide) hy (by omega) (by decide) hk hm eq
  exact pp.not_dvd_one h

#print axioms rep_pos
#print axioms rep_inc
#print axioms rep_large
#print axioms rep_mul
#print axioms rep_dvd
#print axioms rep_odd
#print axioms no_high_power
end
end UpwardOrder.Family385
