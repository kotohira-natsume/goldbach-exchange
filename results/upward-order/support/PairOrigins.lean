import PairWitness

/-! Every internal marked target forces at least three aligned rows.
This removes the small-input exceptions to the second route. -/
namespace UpwardOrder.Family385
open Finset Abc
open scoped Classical
noncomputable section
variable {D n p q x y z r t b k H : ℕ} {Q S : Finset ℕ} {f : ℕ → ℕ}

def coversAt (n : ℕ) (f : ℕ → ℕ) (H x q : ℕ) : Prop :=
  ∃ r ∈ twoLayers n H x, q ∈ belowSet n f n r

def hasAnchor (n : ℕ) (f : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ x ∈ otherRows n, ∃ H, coversAt n f H x q

theorem short_first (hs : x ∈ squares n) (hnear : shortInput n x) :
    ∃ y ∈ otherRows n, ∃ H, x ∈ twoLayers n H y := by
  obtain ⟨p,hp,hp'⟩ := hnear
  have hpn := (mem_filter.mp hp).1
  by_cases ha : n.factorization p = 2
  · obtain ⟨y,hy,hy'⟩ := hp'.resolve_left (not_not.mpr ha)
    have hyo : y ∈ otherRows n :=
      mem_sdiff.mpr ⟨(mem_filter.mp hy).1,fun h => hy' (mem_filter.mp h).2⟩
    exact ⟨y,hyo,deg y p,mem_filter.mpr ⟨hs,Or.inr ⟨p,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hpn,ha⟩,hy,le_rfl⟩,(mem_filter.mp hp).2⟩⟩⟩
  have hpo : p ∈ otherRows n := mem_sdiff.mpr ⟨hpn,fun h => ha (mem_filter.mp h).2⟩
  exact ⟨p,hpo,deg p x,mem_filter.mpr ⟨hs,Or.inl (mem_filter.mpr ⟨hs,hp,le_rfl⟩)⟩⟩

theorem block_origin (hn : n.Perfect) (hf : Forest n f) (h3 : n.factorization 3 ≠ 2)
    (hq : q ∈ block n) : hasAnchor n f q := by
  obtain ⟨r,hr,hd⟩ := forest_root hf hq
  obtain ⟨x,hx,hxb⟩ := rim_source hr
  have hz : ¬zone n x := by
    intro h
    have he := (zone_class h).resolve_right hxb
    exact h3 (he ▸ h.2.1)
  obtain ⟨y,hy,H,he⟩ := short_first (block_square n (mem_sdiff.mp hr).1)
    (input_from_outside hn hx hz)
  exact ⟨y,hy,H,r,he,below_mono n f r (Nat.sub_le _ _) hd⟩

theorem small_shift (hp : p ∈ block n) (hq : q.Prime) (e : edge 3 n p q) :
    3*(q+1) < (p+1)^2 := by
  have hlt := e.2.2.2.2.2
  have hpos := block_large hp
  have hd := ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd
    (block_three hp) (edge_row e)
  have hv := Nat.le_of_dvd (row_pos n p) hd
  rw [square_row (mem_filter.mp hp).2.1] at hv
  nlinarith

theorem two_origins (hn : n.Perfect) (hf : Forest n f)
    (ht : q ∈ targets D n) (hi : q ∈ inside n (block n)) :
    3 ≤ n.factorization 3 ∧ hasAnchor n f q ∧
      ∃ p ∈ block n, edge 3 n p q ∧ p ∈ sources 3 n ∧
        3*(q+1) < (p+1)^2 ∧ hasAnchor n f p := by
  obtain ⟨hq,p,e⟩ := mem_filter.mp ht
  have hpn := (mem_filter.mp e.1).1
  have hp := (mem_filter.mp hi).2 (mem_filter.mpr ⟨hpn,edge_row e⟩)
  have hq' := (mem_filter.mp hi).1
  obtain ⟨hx,_,hl⟩ := hf q hi
  have hlt := e.2.2.2.2.2
  have hs : ({p,q,f q} : Finset ℕ) ⊆ block n := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact hp
    · exact hq'
    · exact hx
  have hal : block n ⊆ aligned n 3 := by
    intro u hu
    obtain ⟨hm,ha,hd⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hm,hd,by rw [ha]⟩
  have hcard : ({p,q,f q} : Finset ℕ).card = 3 := by
    simp [hlt.ne,hl.ne,(hlt.trans hl).ne]
  have h3 := (card_le_card (hs.trans hal)).trans (aligned_count hn Nat.prime_three (by decide))
  rw [hcard] at h3
  have hor {u : ℕ} (h : u ∈ block n) := block_origin hn hf (by omega : n.factorization 3 ≠ 2) h
  have hqp := Nat.prime_of_mem_primeFactors hq
  have he := square_mark hpn hqp (mem_filter.mp hp).2.1 hlt (edge_row e)
  exact ⟨h3,hor hq',p,hp,he,mem_filter.mpr ⟨hpn,q,hq,he⟩,small_shift hp hqp he,hor hp⟩

theorem tiny_target (ho : Odd n) (ht : q ∈ targets D n) (hl : q ≤ 13) :
    q = 13 ∨ (q = 11 ∧ 5 ≤ D) := by
  obtain ⟨hq,p,e⟩ := mem_filter.mp ht
  have hpm := (mem_filter.mp e.1).1
  have hp := (Nat.prime_of_mem_primeFactors hpm).one_lt
  have hpo := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpm))
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqo := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
  have hs : ∀ i < 14, Nat.Prime i → i % 2 = 1 →
      i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 11 ∨ i = 13 := by decide +kernel
  have hlt := e.2.2.2.2.2
  have hm := e.2.2.1
  have hdeg := e.2.2.2.1
  obtain ⟨_,hd,hod⟩ := edge_lengths e hqp
  have hbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hqp.one_lt) hd
  rw [Nat.odd_iff] at hod
  rcases hs q (by omega) hqp hqo with he|he|he|he|he
  · omega
  · have he' : deg p q = 3 := by omega
    rw [he'] at hd
    omega
  · have h5 : deg p q ≠ 5 := by intro h; rw [h] at hd; omega
    have he' : deg p q = 3 := by omega
    have hu : (p : ZMod q)^3 = 1 := he' ▸ pow_orderOf_eq_one (p : ZMod q)
    have hh : p = 3 ∨ p = 5 := by omega
    subst q
    exfalso
    rcases hh with rfl|rfl <;> revert hu <;> decide +kernel
  · by_cases h : 5 ≤ D
    · exact Or.inr ⟨he,h⟩
    have := (edge_three e hqp (by omega)).2.2
    omega
  · exact Or.inl he

end
end UpwardOrder.Family385

#print axioms UpwardOrder.Family385.short_first
#print axioms UpwardOrder.Family385.block_origin
#print axioms UpwardOrder.Family385.small_shift
#print axioms UpwardOrder.Family385.two_origins
#print axioms UpwardOrder.Family385.tiny_target
