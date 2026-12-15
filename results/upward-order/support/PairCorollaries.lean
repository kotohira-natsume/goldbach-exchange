import PairCount
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y z r t b k H : ℕ} {Q S : Finset ℕ} {f : ℕ → ℕ}

theorem per_target_totient {d : ℕ} (hq : q.Prime) (hd : 0 < d)
    (T : Finset ℕ) (ht : ∀ p ∈ T, p < q ∧ deg p q = d) :
    T.card ≤ Nat.totient d := by
  let : Fact q.Prime := ⟨hq⟩
  by_cases h : T.Nonempty
  · have he (p : ℕ) (hp : p ∈ T) : IsPrimitiveRoot (p : ZMod q) d :=
      IsPrimitiveRoot.iff_orderOf.mpr (ht p hp).2
    obtain ⟨p,hp⟩ := h
    rw [← (he p hp).card_primitiveRoots]
    refine card_le_card_of_injOn (fun t : ℕ => (t : ZMod q)) ?_ ?_
    · exact fun t h' => (mem_primitiveRoots hd).mpr (he t h')
    · intro u hu v hv huv
      have hx := congrArg ZMod.val huv
      simpa only [ZMod.val_natCast_of_lt (ht u hu).1,ZMod.val_natCast_of_lt (ht v hv).1] using hx
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; exact Nat.zero_le _

/-- Sharp real cutoff for any subset in range. The complementary obstruction
for power thresholds is costly_if_small. -/
theorem real_cut (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    (hx : x ∈ n.primeFactors) (hH : 0 < H) (h : packedAt n f H x b Q)
    {θ : ℝ} (hθ : 0 < θ) (hS : S ⊆ Q)
    (hscale : ∀ q ∈ S, θ * L (x+1) ≤ L (q+1)) :
    (S.card : ℝ) ≤ (3 * indexSum H * b : ℕ)/θ := by
  have hvol : volume S ≤ volume Q := prod_le_prod_of_subset_of_one_le
    (f := fun q => q+1) hS (fun _ _ _ => Nat.succ_pos _)
  have hs := lmono (volume_pos S) (hvol.trans (packed_volume ho hn hf hx hH h))
  rw [lpow] at hs
  have h1 := sum_le_sum hscale
  rw [sum_const,nsmul_eq_mul,log_volume,← mul_assoc] at h1
  rw [le_div_iff₀ hθ]
  exact le_of_mul_le_mul_right (h1.trans hs) (Real.log_pos
    (by exact_mod_cast (Nat.succ_lt_succ (Nat.prime_of_mem_primeFactors hx).pos)))

/-- Same hypotheses as mixed_count, including the original score. -/
theorem mixed_sharp (ho : Odd n) (hn : n.Perfect) (hf : Forest n f)
    {X : Finset ℕ} (hX : X ⊆ otherRows n) (hH : 0 < H) {claims : ℕ → Finset ℕ}
    (hcover : ∀ q ∈ targets D n ∩ squares n, 13 < q → ∃ x ∈ X, q ∈ claims x)
    (hr : ∀ x ∈ X, ∀ q ∈ claims x, ∃ r ∈ twoLayers n H x, q ∈ belowSet n f n r)
    (hs : ∀ x ∈ X, ∀ r ∈ twoLayers n H x, score n f (claims x) n r ≤ b)
    (hw : ∀ x ∈ X, ∀ q ∈ claims x, backWithin D n q x k) :
    (targets D n).card ≤ (targets D n \ squares n).card + (if 5 ≤ D then 2 else 1) +
      X.card * (3 * indexSum H * b * k) := by
  have hempty : ∀ x ∈ X, packedAt n f H x 0 ((∅ : Finset ℕ).image (id : ℕ → ℕ)) := by
    intro x _
    simp only [image_empty]
    exact ⟨by simp,fun r _ => (pair_le_card hf ∅ n r).trans (by simp)⟩
  have hu : ∀ x ∈ X, packedAt n f H x b (claims x) := fun x hx =>
    ⟨hr x hx,fun r hr' => (pair_le_score n f (claims x) n r).trans (hs x hx r hr')⟩
  have h := two_route_count (a := 1) (k := k) (D := D) (U := claims) (V := fun _ => ∅)
    (E := ∅) (p := id) (H := fun _ => H) (b := fun _ => b) (c := fun _ => 0)
    ho hn hf hX (fun _ _ => hH) (fun q hq hl _ => by simpa using hcover q hq hl)
    hu hempty (by simp) (fun x hx q hq => by
      rw [union_empty] at hq
      rw [pow_one]
      exact shifted_return ho (hw x hx q hq))
  simpa only [one_mul,slot_count,card_empty,add_zero,mul_zero,sum_const,smul_eq_mul] using h

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.per_target_totient
#print axioms UpwardOrder.Family385.real_cut
#print axioms UpwardOrder.Family385.mixed_sharp
