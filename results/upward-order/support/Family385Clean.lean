import Family385Matching
namespace UpwardOrder.Family385
open Finset Abc OAI.NumberTheory.ABC.Effective
open scoped Classical
noncomputable section

def threshold : ℕ := 16 + 16 * ⌈L (cutoff (1/8))⌉₊
def exceptional (n p : ℕ) := ∃ r ∈ n.primeFactors, ¬shared n r ∧
  (row n p).factorization r = 1

variable {n p q : ℕ}

theorem exceptional_unique (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (he : exceptional n p) (hf : exceptional n q) : p = q := by
  obtain ⟨r,hr,hu,hv⟩ := he
  obtain ⟨s,hs,hx,hy⟩ := hf
  have hi := one_feed hp hr hv
  have hj := one_feed hq hs hy
  have h1 := (unique_value ho hn hr hu hi).trans hv
  have h2 := (unique_value ho hn hs hx hj).trans hy
  have heq : r = s := card_le_one.mp (odd_exponent_count ho hn)
    r (mem_filter.mpr ⟨hr,by rw [h1]; decide⟩)
    s (mem_filter.mpr ⟨hs,by rw [h2]; decide⟩)
  subst s
  have hle : (feeds n r).card ≤ 1 := Nat.le_of_lt_succ (not_le.mp hu)
  exact card_le_one.mp hle p hi q hj

theorem clean_upper (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : ¬exceptional n p) :
    L (simple (row n p)) ≤ L 2 + collision n p := by
  by_cases hx : Odd (n.factorization p)
  · exact euler_simple ho hn hp hx
  have sub : (row n p).primeFactors ⊆ n.primeFactors :=
    fun _ => in_n ho hn hp (Nat.not_odd_iff_even.mp hx)
  have h : lone n p = 0 := by
    apply sum_eq_zero
    intro r hr
    obtain ⟨hm,hu,hv⟩ := mem_filter.mp hr
    exact (he ⟨r,hm,hu,hv⟩).elim
  rw [simple_sum _ sub,simple_split,h,add_zero]
  exact le_add_of_nonneg_left (lnonneg (by decide))

theorem threshold_le {a : ℕ} (ha : threshold ≤ a) :
    16 + 16 * L (cutoff (1 / 8)) ≤ (a : ℝ) := by
  have h := Nat.le_ceil (L (cutoff (1/8)))
  unfold threshold at ha
  have hh : (16 : ℝ) + 16 * (⌈L (cutoff (1/8))⌉₊ : ℝ) ≤ a := by exact_mod_cast ha
  linarith

theorem large_simple (abc : EffectiveAbc) (hp : p.Prime) {a : ℕ} (ha : threshold ≤ a) :
    (a:ℝ)*L p / 2 + L p ≤ L (simple (rep p (a+1))) := by
  have h := abc_simple abc (by norm_num : (0:ℝ) < 1/8) hp.one_lt a
  have ht := mul_le_mul_of_nonneg_right (threshold_le ha) (lnonneg hp.pos)
  have hc : 0 ≤ L (cutoff (1/8)) := lnonneg (pow_pos (by decide : 0 < 3) _)
  have hu := mul_le_mul_of_nonneg_left (log_half hp) hc
  linarith [lnonneg hp.pos]

theorem clean_shared (abc : EffectiveAbc) (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ n.primeFactors) (he : ¬exceptional n p)
    (ha : threshold ≤ n.factorization p) :
    (n.factorization p : ℝ) ≤ 2 * (collision n p / L p) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hl : (n.factorization p : ℝ)*L p / 2 + L p ≤ L (simple (row n p)) :=
    large_simple abc pp ha
  have hu := clean_upper ho hn hp he
  have hh := lmono (by decide : 0 < 2) pp.two_le
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < L p by linarith [log_half pp])]
  linarith

theorem collision_nonneg (n p : ℕ) : 0 ≤ collision n p :=
  sum_nonneg fun _ h => lnonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos

#print axioms exceptional_unique
#print axioms clean_upper
#print axioms threshold_le
#print axioms large_simple
#print axioms clean_shared
#print axioms collision_nonneg
end
end UpwardOrder.Family385
