import Mathlib

/-!
A feasibility check for L-odd-perfect-square-source-upward-order-cap.
For each fixed order the bipartite graph has bounded degrees on both sides.
The final equivalence identifies the remaining global question.
-/
namespace UpwardOrder
open Finset
open scoped Classical
noncomputable section

def deg (p q : ℕ) := orderOf (p : ZMod q)

theorem per_source {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (T : Finset ℕ) (ht : ∀ q ∈ T, q.Prime ∧ p < q ∧ deg p q = d) :
    T.card < d := by
  have h1 : 1 < p^d := one_lt_pow₀ hp.one_lt hd.ne'
  have hsub : T ⊆ (p^d - 1).primeFactors := by
    intro q hq
    obtain ⟨hq', _, he⟩ := ht q hq
    refine Nat.mem_primeFactors.mpr ⟨hq', ?_, by omega⟩
    have hpow : (p : ZMod q)^d = 1 := he ▸ pow_orderOf_eq_one (p : ZMod q)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1.le, Nat.cast_pow, Nat.cast_one,
      hpow, sub_self]
  have hdiv : T.prod id ∣ p^d - 1 :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hlt : p ^ T.card ≤ p^d - 1 :=
    (Finset.pow_card_le_prod T id p fun q hq => (ht q hq).2.1.le).trans
      (Nat.le_of_dvd (by omega) hdiv)
  exact lt_of_not_ge fun h => (Nat.not_le.mpr (Nat.sub_lt (by omega : 0 < p^d)
    (by decide : 0 < 1))) ((Nat.pow_le_pow_right hp.pos h).trans hlt)

theorem per_target {q d : ℕ} (hq : q.Prime) (hd : 0 < d)
    (T : Finset ℕ) (ht : ∀ p ∈ T, p < q ∧ deg p q = d) :
    T.card ≤ d := by
  let : Fact q.Prime := ⟨hq⟩
  refine le_trans ?_ ((Polynomial.nthRoots d (1 : ZMod q)).toFinset_card_le.trans
    (Polynomial.card_nthRoots _ _))
  refine card_le_card_of_injOn (fun p : ℕ => (p : ZMod q)) ?_ ?_
  · intro p hp
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hd).mpr
      ((ht p hp).2 ▸ pow_orderOf_eq_one (p : ZMod q)))
  · intro p hp r hr h
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (ht p hp).1, ZMod.val_natCast_of_lt (ht r hr).1] using hv

def incoming (n q : ℕ) := n.primeFactors.filter fun p =>
  p ≠ q ∧ q ∣ (p ^ n.factorization p).divisors.sum id

def edge (D n p q : ℕ) : Prop :=
  p ∈ incoming n q ∧ 0 < deg p q ∧ deg p q ≤ D ∧
    1 < deg p q ∧ Even (n.factorization p) ∧ p < q

def targets (D n : ℕ) := n.primeFactors.filter fun q => ∃ p, edge D n p q

def sources (D n : ℕ) := n.primeFactors.filter fun p =>
  ∃ q ∈ n.primeFactors, edge D n p q

def cost (D : ℕ) := ∑ d ∈ Icc 2 D, d

theorem targets_le (D n : ℕ) :
    (targets D n).card ≤ (sources D n).card * cost D := by
  let T := fun p d => n.primeFactors.filter fun q => p < q ∧ deg p q = d
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul (sources D n)
    (fun p => (Icc 2 D).biUnion (T p)) (cost D) ?_)
  · intro q hq
    obtain ⟨hqn,p,h⟩ := mem_filter.mp hq
    have hp := (mem_filter.mp h.1).1
    have ⟨_,_,hd,h2,_,hlt⟩ := h
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp,q,hqn,h⟩,
      mem_biUnion.mpr ⟨deg p q,mem_Icc.mpr ⟨h2,hd⟩,mem_filter.mpr ⟨hqn,hlt,rfl⟩⟩⟩
  · intro p hp
    refine card_biUnion_le.trans (sum_le_sum fun d hd => ?_)
    exact (per_source (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (by have := (mem_Icc.mp hd).1; omega) (T p d) fun q hq =>
        ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩).le

theorem sources_le (D n : ℕ) :
    (sources D n).card ≤ (targets D n).card * cost D := by
  let T := fun q d => n.primeFactors.filter fun p => p < q ∧ deg p q = d
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul (targets D n)
    (fun q => (Icc 2 D).biUnion (T q)) (cost D) ?_)
  · intro p hp
    obtain ⟨hpn,q,hqn,h⟩ := mem_filter.mp hp
    have ⟨_,_,hd,h2,_,hlt⟩ := h
    exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hqn,p,h⟩,
      mem_biUnion.mpr ⟨deg p q,mem_Icc.mpr ⟨h2,hd⟩,mem_filter.mpr ⟨hpn,hlt,rfl⟩⟩⟩
  · intro q hq
    refine card_biUnion_le.trans (sum_le_sum fun d hd => ?_)
    exact per_target (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)
      (by have := (mem_Icc.mp hd).1; omega) (T q d) fun p hp => (mem_filter.mp hp).2

def uniform (f : ℕ → ℕ → Finset ℕ) :=
  ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect → (f D n).card ≤ A

theorem target_iff_source : uniform targets ↔ uniform sources := by
  constructor
  · intro h D
    obtain ⟨A,hA⟩ := h D
    exact ⟨A * cost D, fun n ho hn => (sources_le D n).trans
      (Nat.mul_le_mul_right _ (hA n ho hn))⟩
  · intro h D
    obtain ⟨A,hA⟩ := h D
    exact ⟨A * cost D, fun n ho hn => (targets_le D n).trans
      (Nat.mul_le_mul_right _ (hA n ho hn))⟩

/-- The platform statement appears verbatim on the left of the equivalence. -/
theorem task_iff_source : (by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let targets := fun (D n : ℕ) (choose : ℕ → ℕ → Prop) =>
      n.primeFactors.filter fun q => ∃ p ∈ incoming n q,
        0 < degree p q ∧ degree p q ≤ D ∧ choose p q
    ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect →
      (targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ p < q)).card ≤ A) ↔ uniform sources := by
  rw [← target_iff_source]
  dsimp only [uniform, targets, edge, incoming, deg]
  refine forall_congr' fun D => exists_congr fun A => forall_congr' fun n => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  congr 2
  ext q
  simp only [mem_filter]

end
end UpwardOrder

#print axioms UpwardOrder.task_iff_source
