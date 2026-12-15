import UpShareBand

/-! The shift of each target from q to q+1 costs at most one global
factor of two. For cubic rows in the class 1 mod 3 this is absorbed. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y r u k h b H : ℕ} {Q : Finset ℕ}

theorem divisor_pair (hp : p ∈ n.primeFactors) :
    (p+1)*p^n.factorization p ≤ p*row n p := by
  obtain ⟨pp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hpos := pp.factorization_pos_of_dvd hn hd
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have h : p^a ≤ ∑ i ∈ range (a+1), p^i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  rw [row,ha,Nat.succ_eq_add_one,sum_range_succ]
  nlinarith only [Nat.mul_le_mul_left p h,pow_succ p a]

theorem shift_support (hn : n.Perfect) (hs : Q ⊆ n.primeFactors) :
    (∏ q ∈ Q, (q+1)) ≤ 2 * ∏ q ∈ Q, q := by
  let c := fun p => p ^ n.factorization p
  have hcs : 0 < ∏ p ∈ Q, c p :=
    prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _
  have hcomp : (∏ q ∈ Q, row n q) ≤ 2 * (∏ q ∈ Q, c q) := by
    have hrest : (∏ q ∈ n.primeFactors \ Q, c q) ≤
        ∏ q ∈ n.primeFactors \ Q, row n q := by
      apply prod_le_prod
      intro q _
      exact single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_self _))
    have hpc : 0 < ∏ q ∈ n.primeFactors \ Q, c q :=
      prod_pos fun _ hq => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).pos _
    apply le_of_mul_le_mul_left _ hpc
    refine (Nat.mul_le_mul_right _ hrest).trans ?_
    rw [prod_sdiff hs,perfect_rows hn,mul_left_comm,prod_sdiff hs]
    exact le_of_eq (congrArg (fun x => 2*x) (Nat.prod_primeFactors_pow_factorization hn.2.ne'))
  apply le_of_mul_le_mul_right _ hcs
  calc
    _ = ∏ q ∈ Q, ((q+1)*c q) := (prod_mul_distrib).symm
    _ ≤ ∏ q ∈ Q, q*row n q := prod_le_prod fun _ h => divisor_pair (hs h)
    _ ≤ _ := by
      rw [prod_mul_distrib,mul_assoc 2,mul_left_comm 2]
      exact Nat.mul_le_mul_left _ hcomp

theorem shifted_row (hn : n.Perfect) (hx : x ∈ block n)
    (hs : ∀ q ∈ Q, q ∈ block n ∧ q ∣ row n x ∧ q < x) :
    (∏ q ∈ Q, (q+1)) < (x+1)^2 ∧
    (x ∈ sources 3 n → (∏ q ∈ Q, (q+1)) < x+1) := by
  have hQ : Q ⊆ n.primeFactors := fun _ h => (mem_filter.mp (hs _ h).1).1
  have hshift := shift_support hn hQ
  have h3 := block_large hx
  have hrow := (row_reserve hx hs).1
  rw [square_row (mem_filter.mp hx).2.1] at hrow
  constructor
  · nlinarith
  intro h
  obtain ⟨_,z,hz,e⟩ := mem_filter.mp h
  have hxz := e.2.2.2.2.2
  have hout : z ∉ Q := fun he => hxz.asymm (hs z he).2.2
  have hnot : 3 ∉ insert z Q := by
    intro hh
    rcases mem_insert.mp hh with hh|hh
    · omega
    · exact (lt_irrefl 3) (block_large (hs 3 hh).1)
  have hsub : insert 3 (insert z Q) ⊆ (row n x).primeFactors := by
    refine insert_subset (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three,block_three hx,(row_pos _ _).ne'⟩) (insert_subset ?_ ?_)
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hz,edge_row e,
        (row_pos _ _).ne'⟩
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨block_prime (hs q hq).1,(hs q hq).2.1,(row_pos _ _).ne'⟩
  have hle := Nat.le_of_dvd (row_pos n x)
    ((prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _))
  rw [prod_insert hnot,prod_insert hout,square_row (mem_filter.mp hx).2.1] at hle
  simp only [id_eq] at hle
  by_contra! hge
  nlinarith only [hle,h3,Nat.mul_le_mul (show x+1 ≤ z from hxz) (hge.trans hshift)]

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.divisor_pair
#print axioms UpwardOrder.Family385.shift_support
#print axioms UpwardOrder.Family385.shifted_row
