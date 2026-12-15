import UpShareCut
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def zone (n x : ℕ) :=
  x ∈ n.primeFactors ∧ n.factorization x = 2 ∧ ∃ y ∈ feeds n x, n.factorization y = 2

/-- Includes any union of directed cycles with square exponents. -/
def supported (n : ℕ) (U : Finset ℕ) :=
  ∀ q ∈ U, q ∈ n.primeFactors ∧ n.factorization q = 2 ∧ ∃ p ∈ U, p ∈ feeds n q

def shortInput (n q : ℕ) :=
  ∃ x ∈ feeds n q, n.factorization x ≠ 2 ∨ ∃ y ∈ feeds n x, n.factorization y ≠ 2

variable {n p q x : ℕ} {U : Finset ℕ}

theorem in_zone (hs : supported n U) (hx : x ∈ U) : zone n x := by
  obtain ⟨h,ha,y,hy,hf⟩ := hs x hx
  exact ⟨h,ha,y,hf,(hs y hy).2.1⟩

theorem zone_class (h : zone n x) : x = 3 ∨ x ∈ block n := by
  obtain ⟨hx,ha,y,hy,he⟩ := h
  have h' := square_residue (Nat.prime_of_mem_primeFactors hx) he (mem_filter.mp hy).2
  exact h'.imp_right fun hr => mem_filter.mpr ⟨hx,ha,hr⟩

theorem input_from_outside (hn : n.Perfect) (hx : x ∈ feeds n q) (hz : ¬zone n x) :
    shortInput n q := by
  refine ⟨x,hx,?_⟩
  by_cases ha : n.factorization x = 2
  · obtain ⟨y,hy⟩ := has_feed hn (mem_filter.mp hx).1
    exact Or.inr ⟨y,hy,fun he => hz ⟨(mem_filter.mp hx).1,ha,y,hy,he⟩⟩
  · exact Or.inl ha

theorem three_destination (hz : zone n 3) (hq : q ∈ n.primeFactors)
    (hd : q ∣ row n 3) : q = 13 := by
  rw [square_row hz.2.1] at hd
  exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq)
    (by decide : Nat.Prime 13)).mp hd

theorem thirteen_small (hz : zone n x) (hd : 13 ∣ row n x) (hle : x ≤ 2*13) : x = 3 := by
  have hp := Nat.prime_of_mem_primeFactors hz.1
  rw [square_row hz.2.1] at hd
  have he : ∀ i < 27, Nat.Prime i → 13 ∣ i^2+i+1 → i = 3 := by decide +kernel
  exact he x (by omega) hp hd

theorem zone_separation (ho : Odd n) (hp : zone n p) (hx : zone n x)
    (hq : q ∈ n.primeFactors) (hlt : p < q) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) :
    2*q < x ∧ (x ∈ sources 3 n → 6*q < x ∨ (q = 13 ∧ x = 61)) := by
  rcases zone_class hp with rfl|hp'
  · obtain rfl := three_destination hp hq hd
    have h2 : 2*13 < x := lt_of_not_ge fun h => hne (thirteen_small hx hf h).symm
    refine ⟨h2,fun hu => ?_⟩
    rcases zone_class hx with rfl|hx'
    · omega
    have hv := small_output hx' hu (by decide : Nat.Prime 13) (by decide) (by omega) hf
    by_cases h : 6*13 < x
    · exact Or.inl h
    have hp' := block_prime hx'
    rw [square_row hx.2.1] at hf
    have hsmall : ∀ i < 79, 39 < i → Nat.Prime i → 13 ∣ i^2+i+1 → i = 61 :=
      by decide +kernel
    exact Or.inr ⟨rfl,hsmall x (by omega) hv hp' hf⟩
  rcases zone_class hx with rfl|hx'
  · obtain rfl := three_destination hx hq hf
    exact (hne (thirteen_small hp hd (by omega))).elim
  exact ⟨second_far ho hp' hx' hq hlt hne hd hf,
    fun he => Or.inl (active_far ho hp' hx' hq hlt hne hd hf he)⟩

theorem peak_mark (hs : supported n U) (hq : q ∈ U) (hm : ∀ p ∈ U, p ≤ q) :
    ∃ p ∈ U, edge 3 n p q := by
  obtain ⟨h,_,p,hp,hf⟩ := hs q hq
  have hne : p ≠ q := fun he => no_loop (hs p hp).1 (he.symm ▸ (mem_filter.mp hf).2)
  exact ⟨p,hp,square_mark (hs p hp).1 (Nat.prime_of_mem_primeFactors h)
    (hs p hp).2.1 (lt_of_le_of_ne (hm p hp) hne) (mem_filter.mp hf).2⟩

theorem peak_outside (ho : Odd n) (hn : n.Perfect) (hs : supported n U)
    (hq : q ∈ U) (hm : ∀ p ∈ U, p ≤ q) :
    ∃ x ∈ feeds n q, x ∉ U ∧ (zone n x → 2*q < x ∧ (x ∈ sources 3 n → 6*q < x ∨ (q = 13 ∧ x = 61))) := by
  obtain ⟨p,hp,e⟩ := peak_mark hs hq hm
  obtain ⟨hq',ha,_⟩ := hs q hq
  have hlt := e.2.2.2.2.2
  have hd := edge_row e
  obtain ⟨x,hx,hne⟩ := another_feed ho hn (hs p hp).1 hq' (hs p hp).2.1 ha.ge hlt hd
  have h (hz : zone n x) := zone_separation ho (in_zone hs hp) hz hq' hlt hne hd
    (mem_filter.mp hx).2
  exact ⟨x,hx,fun he => by have := (h (in_zone hs he)).1; have := hm x he; omega,h⟩

theorem peak_alternative (ho : Odd n) (hn : n.Perfect) (hs : supported n U)
    (hq : q ∈ U) (hm : ∀ p ∈ U, p ≤ q) :
    shortInput n q ∨ ∃ x ∈ feeds n q, x ∉ U ∧ zone n x ∧ 2*q < x ∧
      (x ∈ sources 3 n → 6*q < x ∨ (q = 13 ∧ x = 61)) := by
  obtain ⟨x,hx,ho',hh⟩ := peak_outside ho hn hs hq hm
  by_cases hz : zone n x
  · exact Or.inr ⟨x,hx,ho',hz,hh hz⟩
  exact Or.inl (input_from_outside hn hx hz)

#print axioms in_zone
#print axioms zone_class
#print axioms input_from_outside
#print axioms three_destination
#print axioms thirteen_small
#print axioms zone_separation
#print axioms peak_mark
#print axioms peak_outside
#print axioms peak_alternative
end
end UpwardOrder.Family385
