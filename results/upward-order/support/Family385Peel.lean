import Family385Load
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def used (l : ℕ) (A : Finset ℕ) := A.biUnion (supp l)
def near (l : ℕ) (A C : Finset ℕ) := A.filter fun p => ∃ q ∈ C, q ∈ supp l p
def expands (l B : ℕ) (A : Finset ℕ) :=
  ∀ C ⊆ used l A, B * C.card ≤ (near l A C).card
def eligible (l n : ℕ) := core l n 0 \ T l n

variable {n l B : ℕ} {A F : Finset ℕ}

theorem used_mono (l : ℕ) (h : A ⊆ F) : used l A ⊆ used l F := by
  intro q hq
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp hq
  exact mem_biUnion.mpr ⟨p,h hp,he⟩

theorem used_sub (ho : Odd n) (hn : n.Perfect) (hl : Odd l)
    (hs : A ⊆ eligible l n) : used l A ⊆ T l n := by
  intro q hq
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp hq
  exact support_T ho hn hl (mem_filter.mp (mem_sdiff.mp (hs hp)).1).1 he

theorem peel (l B : ℕ) (F : Finset ℕ) :
    ∃ A ⊆ F, expands l B A ∧ F.card + B * (used l A).card ≤
      A.card + B * (used l F).card := by
  let score := fun R : Finset ℕ => R.card + B * ((used l F).card - (used l R).card)
  have hF : F ∈ F.powerset := mem_powerset.mpr Subset.rfl
  obtain ⟨A,ha,hmax⟩ := exists_max_image F.powerset score ⟨F,hF⟩
  have hs := mem_powerset.mp ha
  have hle := card_le_card (used_mono l hs)
  refine ⟨A,hs,?_,?_⟩
  · intro C hc
    let D := near l A C
    have hd : D ⊆ A := filter_subset _ _
    have hv : used l (A \ D) ⊆ used l A \ C := by
      intro q hq
      obtain ⟨p,hp,hq'⟩ := mem_biUnion.mp hq
      obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p,hp',hq'⟩,
        fun h => hn (mem_filter.mpr ⟨hp',q,h,hq'⟩)⟩
    have hw := card_le_card hv
    rw [card_sdiff_of_subset hc] at hw
    have hx := hmax (A \ D) (mem_powerset.mpr (sdiff_subset.trans hs))
    dsimp only [score] at hx
    rw [card_sdiff_of_subset hd] at hx
    have hl := card_le_card hc
    have hl' := card_le_card hd
    have hm := Nat.mul_le_mul_left B (show
        (used l F).card - (used l A).card + C.card ≤
        (used l F).card - (used l (A \ D)).card by omega)
    rw [Nat.mul_add] at hm
    change B*C.card ≤ D.card
    omega
  · have hu := hmax F hF
    dsimp only [score] at hu
    rw [Nat.sub_self,Nat.mul_zero,add_zero] at hu
    have he : B * (used l F).card = B * ((used l F).card - (used l A).card) +
        B * (used l A).card := by rw [← Nat.mul_add,Nat.sub_add_cancel hle]
    omega

theorem extract (nl : Nagell) (ho : Odd n) (hn : n.Perfect)
    (hl : 2 < l) (hol : Odd l) (B : ℕ) :
    ∃ A ⊆ eligible l n, expands l B A ∧
      (S l n).card + B * (used l A).card ≤ A.card + (l+1+B) * (T l n).card := by
  obtain ⟨A,ha,he,h⟩ := peel l B (eligible l n)
  refine ⟨A,ha,he,?_⟩
  have h1 := core_bound nl ho hn hl hol 0
  rw [Nat.add_zero,Nat.mul_comm] at h1
  have h2 : (core l n 0).card ≤ (eligible l n).card + (T l n).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro p hp
    by_cases he : p ∈ T l n
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,he⟩)
  have h3 := Nat.mul_le_mul_left B (card_le_card
    (used_sub ho hn hol (Subset.rfl : eligible l n ⊆ eligible l n)))
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

theorem source_iff_expands (nl : Nagell) (B : ℕ) :
    (∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧
      ∀ n : ℕ, Odd n → n.Perfect → (S l n).card ≤ K * ((T l n).card + 1)) ↔
    ∀ l : ℕ, l.Prime → 2 < l → ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, Odd n → n.Perfect →
      ∀ A ⊆ eligible l n, expands l B A → A.card ≤ K * ((T l n).card + 1) := by
  constructor
  · intro h l hp hl
    obtain ⟨K,hK,hu⟩ := h l hp hl
    refine ⟨K,hK,fun n ho hn A ha _ => (card_le_card ?_).trans (hu n ho hn)⟩
    exact ha.trans (sdiff_subset.trans (filter_subset _ _))
  · intro h l hp hl
    obtain ⟨K,hK,hu⟩ := h l hp hl
    refine ⟨K+(l+1+B),by omega,?_⟩
    intro n ho hn
    obtain ⟨A,ha,he,hc⟩ := extract nl ho hn hl (hp.odd_of_ne_two (by omega)) B
    have hle := hu n ho hn A ha he
    rw [Nat.add_mul,Nat.mul_succ (l+1+B)]
    omega

#print axioms used_mono
#print axioms used_sub
#print axioms peel
#print axioms extract
#print axioms source_iff_expands
end
end UpwardOrder.Family385
