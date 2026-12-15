import UpSharePeak
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

/-- Two smaller cube-root columns in the same open interval cannot share a row. -/
def mediumRow (n q x : ℕ) :=
  x ∈ block n ∧ 2*q < x ∧ x < 3*q ∧ q ∣ row n x

def middle (n : ℕ) := (targets 3 n).filter fun q => ∃ x, mediumRow n q x

variable {n q r x : ℕ} {U : Finset ℕ}

theorem medium_inactive (hq : q ∈ targets 3 n) (h : mediumRow n q x) :
    x ∉ sources 3 n := by
  obtain ⟨hx,h2,h3,hd⟩ := h
  have hmod := cubic_target_mod (by decide) hq
  intro hu
  have ht := small_output hx hu (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)
    (by omega) (by omega) hd
  omega

theorem medium_unique (hq : q ∈ targets 3 n) (hr : r ∈ targets 3 n)
    (ha : mediumRow n q x) (hb : mediumRow n r x) : q = r := by
  by_contra hne
  obtain ⟨hx,h2,h3,hd⟩ := ha
  obtain ⟨_,h2',h3',hd'⟩ := hb
  have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have rp := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
  have mq := cubic_target_mod (by decide) hq
  have mr := cubic_target_mod (by decide) hr
  have hc := Nat.Coprime.mul_right
    ((Nat.coprime_primes Nat.prime_three qp).mpr (by omega))
    ((Nat.coprime_primes Nat.prime_three rp).mpr (by omega))
  have hv := hc.mul_dvd_of_dvd_of_dvd (block_three hx)
    (((Nat.coprime_primes qp rp).mpr hne).mul_dvd_of_dvd_of_dvd hd hd')
  rw [square_row (mem_filter.mp hx).2.1] at hv
  obtain ⟨k,hk⟩ := hv
  have hpos := Nat.mul_pos qp.pos rp.pos
  have hmin : 1 < k := by
    by_contra! ht
    nlinarith [Nat.mul_le_mul h2.le h2'.le,Nat.mul_le_mul_left (3*(q*r)) ht]
  have hmax : k < 3 := by
    by_contra! ht
    nlinarith [Nat.mul_le_mul (show x+1 ≤ 3*q from h3) (show x+1 ≤ 3*r from h3'),
      Nat.mul_le_mul_left (3*(q*r)) ht,block_large hx]
  have ho := block_odd hx
  have he : Odd (x^2+x+1) := (ho.pow.add_odd ho).add_odd (by decide)
  have hk' := he.of_dvd_nat (show k ∣ x^2+x+1 by rw [hk]; exact dvd_mul_left _ _)
  rw [Nat.odd_iff] at hk'
  omega

theorem middle_injection (n : ℕ) :
    ∃ f : ℕ → ℕ, Set.InjOn f (middle n) ∧
      ∀ q ∈ middle n, f q ∈ block n \ sources 3 n ∧ mediumRow n q (f q) := by
  have hh : ∀ q ∈ middle n, ∃ x, mediumRow n q x := fun _ h => (mem_filter.mp h).2
  choose! f hf using hh
  refine ⟨f,?_,fun q hq => ⟨mem_sdiff.mpr ⟨(hf q hq).1,
    medium_inactive (mem_filter.mp hq).1 (hf q hq)⟩,hf q hq⟩⟩
  intro q hq r hr he
  exact medium_unique (mem_filter.mp hq).1 (mem_filter.mp hr).1 (hf q hq)
    (by rw [he]; exact hf r hr)

theorem middle_count (hn : n.Perfect) :
    (middle n).card + (block n ∩ sources 3 n).card ≤ n.factorization 3 := by
  obtain ⟨f,hf,hm⟩ := middle_injection n
  have hc : (middle n).card ≤ (block n \ sources 3 n).card :=
    card_le_card_of_injOn f (fun q hq => (hm q hq).1) hf
  apply (Nat.add_le_add_right hc _).trans
  rw [card_sdiff_add_card_inter]
  apply le_trans _ (aligned_count hn Nat.prime_three (by decide))
  apply card_le_card
  intro x hx
  obtain ⟨h,ha,hm'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,hm',by rw [ha]⟩

theorem peak_cases (ho : Odd n) (hn : n.Perfect) (hs : supported n U)
    (hq : q ∈ U) (hm : ∀ p ∈ U, p ≤ q) :
    q = 13 ∨ shortInput n q ∨ q ∈ middle n ∨
      ∃ x ∈ feeds n q, x ∉ U ∧ x ∈ block n ∧ 6*q < x := by
  by_cases h13 : q = 13
  · exact Or.inl h13
  right
  obtain ⟨p,hp,e⟩ := peak_mark hs hq hm
  have hh := (hs q hq).1
  have hd := edge_row e
  have hp' : p ∈ block n := by
    rcases zone_class (in_zone hs hp) with rfl|h
    · exact (h13 (three_destination (in_zone hs hp) hh hd)).elim
    exact h
  obtain ⟨x,hx,hout,hfar⟩ := peak_outside ho hn hs hq hm
  by_cases hz : zone n x
  · right
    have hf := (mem_filter.mp hx).2
    have hx' : x ∈ block n := by
      rcases zone_class hz with rfl|h
      · exact (h13 (three_destination hz hh hf)).elim
      exact h
    have hne : p ≠ x := fun he => hout (he ▸ hp)
    rcases second_exact ho hp' hx' hh e.2.2.2.2.2 hne hd hf with eq|h
    · have := block_large hp'
      exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hh,p,e⟩,x,hx',(hfar hz).1,by omega,hf⟩)
    exact Or.inr ⟨x,hx,hout,hx',h⟩
  exact Or.inl (input_from_outside hn hx hz)

#print axioms medium_inactive
#print axioms medium_unique
#print axioms middle_injection
#print axioms middle_count
#print axioms peak_cases
end
end UpwardOrder.Family385
