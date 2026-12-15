import Family385Peel
import Family385Transfer
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section

variable {n l B : ℕ} {A : Finset ℕ}

theorem distinct_sources (h : expands l B A) :
    ∃ f : (↥(used l A) × Fin B) → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ A ∧ i.1.val ∈ supp l (f i) := by
  let t := fun i : (↥(used l A) × Fin B) => A.filter fun p => i.1.val ∈ supp l p
  suffices hh : ∀ s : Finset (↥(used l A) × Fin B), s.card ≤ (s.biUnion t).card by
    obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hh
    exact ⟨f,hf,fun i => mem_filter.mp (hf' i)⟩
  intro s
  let Y := s.image Prod.fst
  let C := Y.image Subtype.val
  have hc : C ⊆ used l A := by
    intro q hq
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    exact y.property
  have he : C.card = Y.card := card_image_of_injective Y Subtype.val_injective
  have hc' : s ⊆ Y ×ˢ (univ : Finset (Fin B)) :=
    fun i hi => mem_product.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,mem_univ _⟩
  have hd := card_le_card hc'
  rw [card_product,card_univ,Fintype.card_fin,← he,Nat.mul_comm] at hd
  refine (hd.trans (h C hc)).trans (card_le_card ?_)
  intro p hp
  obtain ⟨hp',q,hq,hdiv⟩ := mem_filter.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hp',hdiv⟩⟩

theorem local_cap (ho : Odd n) (hn : n.Perfect) (hol : Odd l)
    (hs : A ⊆ eligible l n) (h : expands l B A)
    {q : ℕ} (hq : q ∈ used l A) : B ≤ n.factorization q := by
  have hc := h {q} (singleton_subset_iff.mpr hq)
  rw [card_singleton,Nat.mul_one] at hc
  apply le_trans hc
  refine le_trans (card_le_card ?_) (cap ho hn (mem_filter.mp (used_sub ho hn hol hs hq)).1 l)
  intro p hp
  obtain ⟨hp',r,hr,hd⟩ := mem_filter.mp hp
  obtain rfl := mem_singleton.mp hr
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (hs hp')).1).1,hd⟩

theorem local_load (ho : Odd n) (hn : n.Perfect) (hol : Odd l)
    (hs : A ⊆ eligible l n) :
    ((l-1 : ℕ) : ℝ) * ∑ p ∈ A, L p ≤
      ∑ q ∈ used l A, (n.factorization q : ℝ) * L q := by
  have hA : A ⊆ core l n 0 := hs.trans sdiff_subset
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ A, ∑ q ∈ used l A, ((rep p l).factorization q : ℝ) * L q := by
      apply sum_le_sum
      intro p hp
      have h := (Nat.prime_of_mem_primeFactors (core_sub l n 0 (hA hp))).pos
      have sub : (rep p l).primeFactors ⊆ used l A :=
        fun _ hq => mem_biUnion.mpr ⟨p,hp,hq⟩
      rw [← log_factor (rep_pos p hol.pos) sub,← lpow]
      apply lmono (pow_pos h _)
      exact single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.sub_lt hol.pos (by decide)))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro q hq
      rw [← sum_mul]
      have h := (mem_filter.mp (used_sub ho hn hol hs hq)).1
      apply mul_le_mul_of_nonneg_right _ (lnonneg (Nat.prime_of_mem_primeFactors h).pos)
      have hv := (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => Nat.zero_le _)).trans
        (core_valuation ho hn hol.pos h 0)
      exact_mod_cast hv

theorem local_transfer (di : Dihedral) (em : EvenPowerEstimate)
    (ho : Odd n) (hn : n.Perfect) (hol : Odd l) (hs : A ⊆ eligible l n)
    (h : expands l 160 A) :
    ((l-1 : ℕ) : ℝ) * ∑ p ∈ A, L p ≤ 20 * (bill n (used l A) + L 2) :=
  (local_load ho hn hol hs).trans
    (charge di em ho hn ((used_sub ho hn hol hs).trans (filter_subset _ _))
      fun _ hq => local_cap ho hn hol hs h hq)

#print axioms distinct_sources
#print axioms local_cap
#print axioms local_load
#print axioms local_transfer
end
end UpwardOrder.Family385
