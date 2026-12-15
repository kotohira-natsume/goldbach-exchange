import UpRecordStep
import UpRecordRow

/-! A cross-scale bound with a different return walk for every head. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y r u k h b H : ℕ} {Q : Finset ℕ}

def volume (Q : Finset ℕ) := ∏ q ∈ Q, (q+1)
def toll (n x : ℕ) := if x ∈ sources 3 n then 1 else 2

theorem volume_pos (Q : Finset ℕ) : 0 < volume Q := prod_pos fun _ _ => Nat.succ_pos _

theorem log_volume (Q : Finset ℕ) :
    ∑ q ∈ Q, L (q+1) = L (volume Q) := by
  unfold volume L
  rw [Nat.cast_prod,Real.log_prod]
  intro q _
  exact_mod_cast (Nat.succ_ne_zero q)

theorem volume_cap (hn : n.Perfect) (hx : x ∈ block n)
    (hs : ∀ q ∈ Q, q ∈ block n ∧ q ∣ row n x ∧ q < x) :
    volume Q < (x+1)^toll n x := by
  obtain ⟨hb,hu⟩ := shifted_row hn hx hs
  unfold toll
  split
  · next h => rw [pow_one]; exact hu h
  · exact hb

theorem volume_return (ho : Odd n) (hx : 1 < x)
    (hvol : volume Q < (x+1)^b) {K : ℕ → ℕ}
    (hw : ∀ q ∈ Q, backWithin D n q x (K q)) :
    (∑ q ∈ Q, 1 / (K q : ℝ)) < b := by
  have hlog : 0 < L (x+1) :=
    Real.log_pos (by exact_mod_cast (show 1 < x+1 by omega))
  apply lt_of_mul_lt_mul_right _ hlog.le
  rw [sum_mul]
  calc
    _ ≤ ∑ q ∈ Q, L (q+1) := by
      refine sum_le_sum fun q hq => ?_
      have h := lmono (Nat.succ_pos x) (shifted_return ho (hw q hq))
      rw [lpow] at h
      obtain ⟨r,t,v,walk,hv⟩ := hw q hq
      have hk : (0 : ℝ) < K q := by exact_mod_cast (walk.bound ho).2.1.trans_le hv
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hk,mul_comm]
      exact h
    _ < _ := by
      rw [log_volume,← lpow]
      exact Real.log_lt_log (by exact_mod_cast volume_pos Q) (by exact_mod_cast hvol)

theorem uniform_volume_return (ho : Odd n) (hx : 1 < x)
    (hvol : volume Q < (x+1)^b) (hk : 0 < k)
    (hw : ∀ q ∈ Q, backWithin D n q x k) : Q.card < b*k := by
  have hv := volume_return (K := fun _ => k) ho hx hvol hw
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_iff₀
    (show (0:ℝ) < k by exact_mod_cast hk)] at hv
  exact_mod_cast hv

theorem across_scales (ho : Odd n) (hn : n.Perfect) (hx : x ∈ block n)
    (hs : ∀ q ∈ Q, q ∈ block n ∧ q ∣ row n x ∧ q < x) {K : ℕ → ℕ}
    (hw : ∀ q ∈ Q, backWithin D n q x (K q)) :
    (∑ q ∈ Q, 1 / (K q : ℝ)) < toll n x :=
  volume_return ho (block_prime hx).one_lt (volume_cap hn hx hs) hw

theorem across_count (ho : Odd n) (hn : n.Perfect) (hx : x ∈ block n)
    (hs : ∀ q ∈ Q, q ∈ block n ∧ q ∣ row n x ∧ q < x)
    (hk : 0 < k) (hw : ∀ q ∈ Q, backWithin D n q x k) :
    Q.card < toll n x*k :=
  uniform_volume_return ho (block_prime hx).one_lt (volume_cap hn hx hs) hk hw

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.volume_pos
#print axioms UpwardOrder.Family385.log_volume
#print axioms UpwardOrder.Family385.volume_cap
#print axioms UpwardOrder.Family385.volume_return
#print axioms UpwardOrder.Family385.uniform_volume_return
#print axioms UpwardOrder.Family385.across_scales
#print axioms UpwardOrder.Family385.across_count
