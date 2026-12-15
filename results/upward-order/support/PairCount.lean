import PairOrigins
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y z r t b k H : ℕ} {Q S : Finset ℕ} {f : ℕ → ℕ}

variable {a B : ℕ}
def packedAt (n : ℕ) (f : ℕ → ℕ) (H x b : ℕ) (Q : Finset ℕ) : Prop :=
  (∀ q ∈ Q, coversAt n f H x q) ∧
  (∀ r ∈ twoLayers n H x, pairScore n f Q n r ≤ b)

theorem packed_volume (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    (hx : x ∈ n.primeFactors) (hH : 0 < H) (h : packedAt n f H x b Q) :
    volume Q ≤ (x+1)^(3 * indexSum H * b) := by
  have hsub : Q ⊆ (twoLayers n H x).biUnion (fun r => Q ∩ belowSet n f n r) := by
    intro q hq
    obtain ⟨r,hrr,hd⟩ := h.1 q hq
    exact mem_biUnion.mpr ⟨r,hrr,mem_inter.mpr ⟨hq,hd⟩⟩
  refine (prod_le_prod_of_subset_of_one_le (f := fun q => q+1) hsub
    (fun q _ _ => Nat.succ_pos _)).trans ((volume_join _ _).trans ?_)
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left (two_layer_cap ho hn hx hH) b)
  rw [volume,← prod_pow]
  exact prod_le_prod fun r hr => (pair_volume hn hf Q n r).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (h.2 r hr))

/-- Exact rational threshold a/k, expressed using natural powers only. -/
theorem power_count (hx : x ∈ n.primeFactors) (hvol : volume Q ≤ (x+1)^B)
    (hscale : ∀ q ∈ Q, (x+1)^a ≤ (q+1)^k) : a*Q.card ≤ B*k := by
  have lo := pow_card_le_prod Q (fun q => (q+1)^k) ((x+1)^a) hscale
  rw [prod_pow,← pow_mul] at lo
  have hi := Nat.pow_le_pow_left hvol k
  rw [← pow_mul] at hi
  exact (Nat.pow_le_pow_iff_right (Nat.succ_lt_succ
    (Nat.prime_of_mem_primeFactors hx).pos)).mp (lo.trans hi)

theorem costly_if_small (ho : Odd n) (h : (q+1)^k < (x+1)^a)
    (hcost : a*b ≤ k) : ¬backWithin D n q x b := by
  intro hw
  have hh := Nat.pow_le_pow_left (shifted_return ho hw) a
  rw [← pow_mul,mul_comm b a] at hh
  exact h.not_ge (hh.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcost))

/-- A group charged through smaller inputs. The factor of three is retained
even when the group is empty, with a weak inequality. -/
theorem secondary_volume {p : ℕ → ℕ}
    (h : ∀ q ∈ Q, q.Prime ∧ p q ∈ block n ∧ edge 3 n (p q) q) :
    3^Q.card * volume Q ≤ volume (Q.image p)^2 := by
  have hi : Set.InjOn p Q := by
    intro q hq r hr he
    have eq := (h q hq).2.2
    rw [he] at eq
    exact cubic_unique eq (h q hq).1 (h r hr).2.2 (h r hr).1 (by decide)
  rw [volume,volume,prod_image hi,← prod_pow,← prod_const,← prod_mul_distrib]
  exact prod_le_prod fun q hq => (small_shift (h q hq).2.1 (h q hq).1 (h q hq).2.2).le

theorem via_input {p : ℕ → ℕ} (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    (hx : x ∈ n.primeFactors) (hH : 0 < H)
    (he : ∀ q ∈ Q, q.Prime ∧ p q ∈ block n ∧ edge 3 n (p q) q)
    (h : packedAt n f H x b (Q.image p))
    (hscale : ∀ q ∈ Q, (x+1)^a ≤ (q+1)^k) :
    a*Q.card ≤ 3 * indexSum H * b * 2 * k := by
  apply power_count hx _ hscale
  rw [pow_mul]
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^Q.card)).trans
    ((secondary_volume he).trans (Nat.pow_le_pow_left (packed_volume ho hn hf hx hH h) _))

def tinySlots (D : ℕ) : Finset ℕ := if 5 ≤ D then {11,13} else {13}

theorem slot_count (D : ℕ) : (tinySlots D).card = if 5 ≤ D then 2 else 1 := by
  unfold tinySlots
  split <;> decide

/-- Direct and indirect groups may overlap. Each source has its own cutoff
and its own two scores. E holds the unassigned exceptional targets. -/
theorem two_route_count (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    {X E : Finset ℕ} {H b c : ℕ → ℕ} {U V : ℕ → Finset ℕ} {p : ℕ → ℕ}
    (hX : X ⊆ otherRows n) (hH : ∀ x ∈ X, 0 < H x)
    (hcover : ∀ q ∈ targets D n ∩ squares n, 13 < q → q ∉ E →
      ∃ x ∈ X, q ∈ U x ∪ V x)
    (hu : ∀ x ∈ X, packedAt n f (H x) x (b x) (U x))
    (hv : ∀ x ∈ X, packedAt n f (H x) x (c x) ((V x).image p))
    (he : ∀ x ∈ X, ∀ q ∈ V x, q.Prime ∧ p q ∈ block n ∧ edge 3 n (p q) q)
    (hscale : ∀ x ∈ X, ∀ q ∈ U x ∪ V x, (x+1)^a ≤ (q+1)^k) :
    a*(targets D n).card ≤ a*((targets D n \ squares n).card + (tinySlots D).card + E.card) +
      ∑ x ∈ X, 3 * indexSum (H x) * (b x + 2*c x) * k := by
  let G := fun x => U x ∪ V x
  have hsub : targets D n ⊆ (targets D n \ squares n) ∪ tinySlots D ∪ E ∪ X.biUnion G := by
    intro q hq
    by_cases hs : q ∈ squares n
    · by_cases hq' : 13 < q
      · by_cases hE : q ∈ E
        · exact mem_union_left _ (mem_union_right _ hE)
        exact mem_union_right _ (mem_biUnion.mpr (hcover q (mem_inter.mpr ⟨hq,hs⟩) hq' hE))
      apply mem_union_left
      apply mem_union_left
      apply mem_union_right
      rcases tiny_target ho hq (by omega) with he'|⟨he',hd⟩
      · subst q; unfold tinySlots; split <;> simp
      · subst q; simp [tinySlots,hd]
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hq,hs⟩)))
  have ha := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) card_biUnion_le))
  apply (Nat.mul_le_mul_left a ha).trans
  rw [mul_add,mul_sum]
  apply Nat.add_le_add_left
  refine sum_le_sum fun x hx => ?_
  have hm := (mem_sdiff.mp (hX hx)).1
  have h1 := power_count hm (packed_volume ho hn hf hm (hH x hx) (hu x hx))
    (fun q hq => hscale x hx q (mem_union_left _ hq))
  have h2 := via_input ho hn hf hm (hH x hx) (he x hx) (hv x hx)
    (fun q hq => hscale x hx q (mem_union_right _ hq))
  apply (Nat.mul_le_mul_left a (card_union_le (U x) (V x))).trans
  rw [mul_add]
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.packed_volume
#print axioms UpwardOrder.Family385.power_count
#print axioms UpwardOrder.Family385.costly_if_small
#print axioms UpwardOrder.Family385.secondary_volume
#print axioms UpwardOrder.Family385.via_input
#print axioms UpwardOrder.Family385.slot_count
#print axioms UpwardOrder.Family385.two_route_count
