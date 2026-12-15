import UpShareParent
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

variable {n x q : ℕ} {S : Finset ℕ}

/-- W is summed once per vertex. -/
def w (q : ℕ) : ℝ := (q:ℝ)^2 * L q
def W (U : Finset ℕ) := ∑ q ∈ U, w q

def fast (n q : ℕ) := ∀ x ∈ feeds n q, q < x → x ∈ sources 3 n

def rate (n q : ℕ) : ℝ :=
  9 + (if risingInto n q then 7 else 0) +
    (if risingInto n q ∧ fast n q then 128 else 0)

def budget (n x : ℕ) : ℝ :=
  8 * w x - (if x ∈ sources 3 n then 4 * w x else 0)

theorem w_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ w p :=
  mul_nonneg (sq_nonneg _) (lnonneg hp.pos)

theorem log_support {m : ℕ} (hs : S ⊆ m.primeFactors) :
    ∑ q ∈ S, L q = L (∏ q ∈ S, q) := by
  unfold L
  rw [Nat.cast_prod,Real.log_prod]
  intro q hq
  exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hq)).ne_zero

theorem row_reserve (hx : x ∈ block n)
    (hs : ∀ q ∈ S, q ∈ block n ∧ q ∣ row n x ∧ q < x) :
    3 * ∏ q ∈ S, q ≤ row n x ∧
    (x ∈ sources 3 n → ∏ q ∈ S, q ≤ x) := by
  have h3 : 3 ∉ S := fun h => (lt_irrefl 3) (block_large (hs 3 h).1)
  have hu : insert 3 S ⊆ (row n x).primeFactors := by
    intro r hr
    rcases mem_insert.mp hr with rfl|h
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,block_three hx,(row_pos _ _).ne'⟩
    exact Nat.mem_primeFactors.mpr ⟨block_prime (hs r h).1,(hs r h).2.1,(row_pos _ _).ne'⟩
  have aux (T : Finset ℕ) (ht : T ⊆ (row n x).primeFactors) :
      ∏ r ∈ T, r ≤ row n x :=
    Nat.le_of_dvd (row_pos _ _) ((prod_dvd_prod_of_subset _ _ id ht).trans
      (Nat.prod_primeFactors_dvd _))
  constructor
  · simpa only [prod_insert h3] using aux _ hu
  intro h
  obtain ⟨_,z,hz,e⟩ := mem_filter.mp h
  have hlt := e.2.2.2.2.2
  have hx3 := block_large hx
  have hnz : z ∉ insert 3 S := by
    intro hm
    rcases mem_insert.mp hm with h|h
    · omega
    have := (hs z h).2.2
    omega
  have hv := aux (insert z (insert 3 S)) (insert_subset
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hz,edge_row e,
      (row_pos _ _).ne'⟩) hu)
  rw [prod_insert hnz,prod_insert h3,square_row (mem_filter.mp hx).2.1] at hv
  by_contra! hgt
  nlinarith [Nat.mul_le_mul hlt.le hgt.le]

theorem row_log (hx : x ∈ block n)
    (hs : ∀ q ∈ S, q ∈ block n ∧ q ∣ row n x ∧ q < x) :
    ∑ q ∈ S, L q ≤ 2 * L x ∧
    (x ∈ sources 3 n → ∑ q ∈ S, L q ≤ L x) := by
  have hsub : S ⊆ n.primeFactors := fun r hr => (mem_filter.mp (hs r hr).1).1
  have hpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (block_prime (hs q hq).1).pos
  obtain ⟨ht,hu⟩ := row_reserve hx hs
  rw [log_support hsub]
  refine ⟨?_,fun h => lmono hpos (hu h)⟩
  rw [square_row (mem_filter.mp hx).2.1] at ht
  have := block_large hx
  have hh := lmono hpos (show ∏ q ∈ S, q ≤ x^2 by nlinarith)
  rwa [lpow,Nat.cast_ofNat] at hh

theorem point_debit (hq : q ∈ block n) (hx : x ∈ feeds n q)
    (hfar : 3*q < 2*x) (hr : risingInto n q → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x)) :
    rate n q * w q ≤ 4 * (x:ℝ)^2 * L q := by
  rw [w,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (lnonneg (block_prime hq).pos)
  by_cases h : risingInto n q
  · obtain ⟨h2,h6⟩ := hr h
    by_cases hf : fast n q
    · have hbig := h6 (hf x hx (by omega))
      have hh : 6 * (q:ℝ) < x := by exact_mod_cast hbig
      simp only [rate,h,hf,true_and,↓reduceIte]
      nlinarith [sq_nonneg ((x:ℝ) - 6*q),show (0:ℝ) ≤ q by positivity]
    · have hh : 2 * (q:ℝ) < x := by exact_mod_cast h2
      simp only [rate,h,hf,true_and,↓reduceIte]
      nlinarith [sq_nonneg ((x:ℝ) - 2*q),show (0:ℝ) ≤ q by positivity]
  · have hh : 3 * (q:ℝ) < 2*x := by exact_mod_cast hfar
    simp [rate,h]
    nlinarith [sq_nonneg (2*(x:ℝ) - 3*q),show (0:ℝ) ≤ q by positivity]

theorem row_debit (hx : x ∈ block n)
    (hs : ∀ q ∈ S, q ∈ block n ∧ x ∈ feeds n q ∧ 3*q < 2*x ∧
      (risingInto n q → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x))) :
    ∑ q ∈ S, rate n q * w q ≤ budget n x := by
  have h := sum_le_sum (s := S) (fun q hq => point_debit (hs q hq).1 (hs q hq).2.1
    (hs q hq).2.2.1 (hs q hq).2.2.2)
  rw [← mul_sum] at h
  have hg := row_log (S := S) hx fun q hq =>
    ⟨(hs q hq).1,(mem_filter.mp (hs q hq).2.1).2,by have := (hs q hq).2.2.1; omega⟩
  apply h.trans
  unfold budget w
  split
  · next he =>
    linarith [mul_le_mul_of_nonneg_left (hg.2 he) (sq_nonneg (x:ℝ))]
  · linarith [mul_le_mul_of_nonneg_left hg.1 (sq_nonneg (x:ℝ))]

#print axioms w_nonneg
#print axioms log_support
#print axioms row_reserve
#print axioms row_log
#print axioms point_debit
#print axioms row_debit
end
end UpwardOrder.Family385
