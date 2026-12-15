import UpShareMiddle
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def peak (n q : ℕ) := ∃ U, supported n U ∧ q ∈ U ∧ ∀ p ∈ U, p ≤ q
def giant (n Y k : ℕ) (Q : Finset ℕ) :=
  ∃ q ∈ Q, ∃ x ∈ block n, q ∣ row n x ∧ 2*q < x ∧ Y^k < x

variable {n q x Y k : ℕ} {Q : Finset ℕ}

theorem peak_block (h : peak n q) : q ∈ block n := by
  obtain ⟨U,hs,hq,hm⟩ := h
  obtain ⟨p,_,he⟩ := peak_mark hs hq hm
  obtain ⟨h,ha,_⟩ := hs q hq
  exact mem_filter.mpr ⟨h,ha,(edge_three he (Nat.prime_of_mem_primeFactors h) (by decide)).2.2⟩

theorem peak_parent (ho : Odd n) (hn : n.Perfect) (h : peak n q)
    (hne : ¬shortInput n q) : ∃ x ∈ block n, q ∣ row n x ∧ 2*q < x := by
  have hb := block_large (peak_block h)
  obtain ⟨U,hs,hq,hm⟩ := h
  obtain ⟨x,hx,_,hz,h2,_⟩ := (peak_alternative ho hn hs hq hm).resolve_left hne
  have hxb := (zone_class hz).resolve_left (by omega)
  exact ⟨x,hxb,(mem_filter.mp hx).2,h2⟩

theorem block_count (hn : n.Perfect) : (block n).card ≤ n.factorization 3 := by
  apply le_trans _ (aligned_count hn Nat.prime_three (by decide))
  apply card_le_card
  intro x hx
  obtain ⟨h,ha,hm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,hm,by rw [ha]⟩

theorem common_cost (hx : x ∈ block n) (hy : 0 < Y) (hk : x ≤ Y^k)
    (hh : ∀ q ∈ Q, q ∈ block n ∧ q ∣ row n x ∧ 2*q < x ∧ Y ≤ q) :
    Q.card < 2*k ∧ (x ∈ sources 3 n → Q.card < k) := by
  have hl := pow_card_le_prod Q (fun q => q) Y fun q hq => (hh q hq).2.2.2
  have hspec : ∀ q ∈ Q, q ∈ block n ∧ q ∣ row n x ∧ q < x := by
    intro q hq
    obtain ⟨h,hd,ht,_⟩ := hh q hq
    exact ⟨h,hd,by omega⟩
  have hv := (row_reserve hx hspec).1
  rw [square_row (mem_filter.mp hx).2.1] at hv
  have h3 := block_large hx
  constructor
  · by_contra! hc
    have hh' := (Nat.pow_le_pow_right hy hc).trans hl
    rw [Nat.mul_comm 2 k,pow_mul] at hh'
    have ht := (Nat.pow_le_pow_left hk 2).trans hh'
    nlinarith
  intro hu
  by_contra! hc
  have hge := hk.trans ((Nat.pow_le_pow_right hy hc).trans hl)
  obtain ⟨_,z,hz,e⟩ := mem_filter.mp hu
  have hz' := e.2.2.2.2.2
  have hsub : insert z Q ⊆ (row n x).primeFactors := by
    apply insert_subset
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hz,edge_row e,
        (row_pos _ _).ne'⟩
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨block_prime (hh q hq).1,(hh q hq).2.1,(row_pos _ _).ne'⟩
  have hm := Nat.le_of_dvd (row_pos n x)
    ((prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _))
  have hnz : z ∉ Q := fun h => hz'.asymm (hspec z h).2.2
  rw [prod_insert hnz,square_row (mem_filter.mp hx).2.1] at hm
  simp only [id_eq] at hm
  have ha := Nat.odd_iff.mp (block_odd hx)
  have hb := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hz).odd_of_ne_two (by omega))
  nlinarith [Nat.mul_le_mul (show x+2 ≤ z by omega) hge]

theorem band_bound (ho : Odd n) (hn : n.Perfect) (hy : 0 < Y)
    (hh : ∀ q ∈ Q, peak n q ∧ Y ≤ q ∧ q ≤ 2*Y ∧ ¬shortInput n q)
    (k : ℕ) :
    giant n Y k Q ∨
    ∃ X : Finset ℕ, X ⊆ block n ∧ Disjoint Q X ∧
      Q.card + X.card ≤ n.factorization 3 ∧ Q.card ≤ (2*k-1)*X.card := by
  by_cases hg : giant n Y k Q
  · exact Or.inl hg
  right
  choose! f hf hd ht using (fun q hq =>
    peak_parent ho hn (hh q hq).1 (hh q hq).2.2.2)
  let X := Q.image f
  have hX : X ⊆ block n := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact hf q hq
  have hQ : Q ⊆ block n := fun q hq => peak_block (hh q hq).1
  have hdis : Disjoint Q X := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx'
    have := (hh (f q) hx).2.2.1
    have := (hh q hq).2.1
    have := ht q hq
    omega
  refine ⟨X,hX,hdis,?_,?_⟩
  · rw [← card_union_of_disjoint hdis]
    exact (card_le_card (union_subset hQ hX)).trans (block_count hn)
  apply card_le_mul_card_image_of_maps_to (f := f) (fun q hq => mem_image_of_mem f hq)
  intro x hx
  have hk : x ≤ Y^k := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact le_of_not_gt fun h => hg ⟨q,hq,f q,hf q hq,hd q hq,ht q hq,h⟩
  apply Nat.le_pred_of_lt
  refine (common_cost (hX hx) hy hk ?_).1
  intro q hq
  obtain ⟨h,rfl⟩ := mem_filter.mp hq
  exact ⟨hQ h,hd q h,ht q h,(hh q h).2.1⟩

#print axioms peak_block
#print axioms peak_parent
#print axioms block_count
#print axioms common_cost
#print axioms band_bound
end
end UpwardOrder.Family385
