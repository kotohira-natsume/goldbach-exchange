import Mathlib

/-! A self-contained four-premise split for L-odd-perfect-square-source-upward-order-cap.
The row and order arguments are adapted from the local OrderBalance, UpShareRoots,
UpShareWeight, Family385Return and CubicEdges proofs. No project imports. -/
namespace UpwardSplit
open Finset
open scoped Classical
noncomputable section

def sigma := fun m : ℕ => m.divisors.sum id

def incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
  p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)

def deg := fun (p q : ℕ) => orderOf (p : ZMod q)

abbrev edge := fun (D n p q : ℕ) =>
  p ∈ incoming n q ∧ 0 < deg p q ∧ deg p q ≤ D ∧
  1 < deg p q ∧ Even (n.factorization p) ∧ p < q

def targets := fun (D n : ℕ) => n.primeFactors.filter fun q => ∃ p, edge D n p q

def block := fun (n : ℕ) => n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x - 1

def high := fun (D n : ℕ) => (targets D n).filter fun q =>
  Even (n.factorization q) ∧ 4 ≤ n.factorization q

def rim := fun (D n : ℕ) => (targets D n).filter fun q =>
  n.factorization q = 2 ∧ ∃ y ∈ incoming n q, y ∉ block n

abbrev forkAt := fun (n p q x : ℕ) =>
  p ∈ block n ∧ q ∈ block n ∧ x ∈ block n ∧ p < q ∧ 2*q < x ∧
  q ∣ p^2+p+1 ∧ q ∣ x^2+x+1

def fan := fun (n x : ℕ) => (block n).filter fun q => ∃ p, forkAt n p q x

def thin := fun (n m : ℕ) => ∀ x ∈ block n, ((fan n x).filter fun q => q^m ≤ x).card < m

def trio := fun (p q x : ℕ) => ({p,q,x} : Finset ℕ)

def packing := fun (n k : ℕ) =>
  ∀ (Q : Finset ℕ) (u v : ℕ → ℕ), (∀ q ∈ Q, forkAt n (u q) q (v q)) →
  (∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Disjoint (trio (u q) q (v q)) (trio (u r) r (v r))) →
  Q.card ≤ k

variable {n p q x r D m k : ℕ} {Q : Finset ℕ}

def row (n p : ℕ) := ∑ k ∈ range (n.factorization p + 1), p ^ k

theorem row_dvd_of_dvd_length (hp : p.Prime) (hr : r ∣ p - 1)
    (hl : r ∣ n.factorization p + 1) : r ∣ row n p := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.one_lt.le, Nat.cast_one, sub_eq_zero] at hr
  rw [← ZMod.natCast_eq_zero_iff, row, Nat.cast_sum]
  simp only [Nat.cast_pow, hr, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hl

theorem perfect_rows (hn : n.Perfect) : ∏ p ∈ n.primeFactors, row n p = 2*n := by
  rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.sum_divisors hn.2.ne']
  rfl

/-- A separate copy of r is counted for every row divisible by r. -/
theorem row_count (hn : n.Perfect) (hr : r.Prime) (s : Finset ℕ)
    (hs : s ⊆ n.primeFactors) (h : ∀ p ∈ s, r ∣ row n p) :
    s.card ≤ (2*n).factorization r := by
  apply (hr.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp
  rw [← perfect_rows hn]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (row n) hs)
  simpa only [prod_const] using prod_dvd_prod_of_dvd (fun _ => r) (row n) h

theorem odd_exponent_count (ho : Odd n) (hn : n.Perfect) :
    (n.primeFactors.filter fun p => Odd (n.factorization p)).card ≤ 1 := by
  have h2 : (2*n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat]
  refine (row_count hn Nat.prime_two _ (filter_subset _ _) ?_).trans h2.le
  intro p hp
  obtain ⟨hm, he⟩ := mem_filter.mp hp
  have hop := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hm)
  rw [Nat.odd_iff] at he hop
  exact row_dvd_of_dvd_length (Nat.prime_of_mem_primeFactors hm) (by omega) (by omega)

theorem row_pos (n p : ℕ) : 0 < row n p :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩

theorem square_row (ha : n.factorization p = 2) : row n p = p^2+p+1 := by
  simp [row,ha,sum_range_succ]
  ring

theorem square_up_one (hq : q.Prime) (ha : n.factorization p = 2)
    (hpq : p < q) (hd : q ∣ row n p) : (row n p).factorization q = 1 := by
  have h := hq.factorization_pos_of_dvd (row_pos n p).ne' hd
  by_contra he
  have hv := (hq.pow_dvd_iff_le_factorization (row_pos n p).ne').mpr
    (show 2 ≤ (row n p).factorization q by omega)
  have hh := Nat.le_of_dvd (row_pos n p) hv
  rw [square_row ha] at hh
  by_cases hz : p = 0
  · subst p
    norm_num at hh
    nlinarith [hq.two_le]
  have hpos : 0 < p := Nat.pos_of_ne_zero hz
  nlinarith [Nat.pow_le_pow_left (show p+1 ≤ q from hpq) 2]

theorem edge_row (e : edge D n p q) : q ∣ row n p := by
  obtain ⟨hp,_,hd⟩ := mem_filter.mp e.1
  rw [sigma,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)] at hd
  exact hd

theorem block_prime (hx : x ∈ block n) : x.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hx).1

theorem block_residue (hx : x ∈ block n) : x % 3 = 1 := by
  have h := (block_prime hx).one_lt
  have := (mem_filter.mp hx).2.2
  omega

theorem block_large (hx : x ∈ block n) : 3 < x := by
  have := (block_prime hx).one_lt
  have := block_residue hx
  omega

theorem square_residue (hq : q.Prime) (ha : n.factorization p = 2)
    (hd : q ∣ row n p) : q = 3 ∨ 3 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [square_row ha] at hd
  have hz : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q)^3 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hz
  have hne : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hz
  rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
  · have he := orderOf_eq_one_iff.mp h
    have hd3 : q ∣ 3 := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [he] at hz
      push_cast
      linear_combination hz
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3)
  · right
    rw [← h]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

theorem square_mark (hp : p ∈ n.primeFactors) (hq : q.Prime)
    (ha : n.factorization p = 2) (hlt : p < q) (hd : q ∣ row n p) :
    edge 3 n p q := by
  have : Fact q.Prime := ⟨hq⟩
  have pp := Nat.prime_of_mem_primeFactors hp
  have hi : p ∈ incoming n q := by
    refine mem_filter.mpr ⟨hp,hlt.ne,?_⟩
    rw [sigma,Nat.sum_divisors_prime_pow pp]
    exact hd
  rw [square_row ha] at hd
  have hz : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q)^3 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hz
  have h : deg p q = 3 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
    · have he := congrArg ZMod.val (orderOf_eq_one_iff.mp h)
      rw [ZMod.val_natCast_of_lt hlt,ZMod.val_one] at he
      exact (pp.ne_one he).elim
    exact h
  exact ⟨hi,by rw [h]; decide,h.le,by rw [h]; decide,by rw [ha]; decide,hlt⟩

theorem pair_space (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q.Prime) (h3 : q ≠ 3) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) : 3*q ≤ p+x+1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hc := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm h3)
  have h1 := block_residue hp
  have h2 := block_residue hx
  rw [square_row (mem_filter.mp hp).2.1] at hd
  rw [square_row (mem_filter.mp hx).2.1] at hf
  have ha : (p : ZMod q)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hb : (x : ZMod q)^2+x+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hf
  have hz : ((p : ZMod q) - x)*(p+x+1) = 0 := by linear_combination ha - hb
  rcases mul_eq_zero.mp hz with h|h
  · have eq := sub_eq_zero.mp h
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hh : q ∣ x-p := by
        rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hlt.le,eq,sub_self]
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
        (hc.mul_dvd_of_dvd_of_dvd (by omega) hh)
      omega
    · have hh : q ∣ p-x := by
        rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hlt.le,eq,sub_self]
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
        (hc.mul_dvd_of_dvd_of_dvd (by omega) hh)
      omega
  · have hh : q ∣ p+x+1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using h
    exact Nat.le_of_dvd (Nat.succ_pos _) (hc.mul_dvd_of_dvd_of_dvd (by omega) hh)

theorem second_far (ho : Odd n) (hp : p ∈ block n) (hx : x ∈ block n)
    (hq : q ∈ n.primeFactors) (hlt : p < q) (hne : p ≠ x)
    (hd : q ∣ row n p) (hf : q ∣ row n x) : 2*q < x := by
  have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
  have hqo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have h3 := block_large hp
  have h := pair_space hp hx (Nat.prime_of_mem_primeFactors hq) (by omega) hne hd hf
  rw [Nat.odd_iff] at hpo hqo
  omega

def feeds (n r : ℕ) := n.primeFactors.filter fun p => r ∣ row n p
def shared (n r : ℕ) : Prop := 2 ≤ (feeds n r).card

theorem unique_value (ho : Odd n) (hn : n.Perfect) (hr : r ∈ n.primeFactors)
    (hu : ¬shared n r) (hp : p ∈ feeds n r) :
    n.factorization r = (row n p).factorization r := by
  have h2 : ¬r ∣ 2 := fun h => ho.not_two_dvd_nat
    (by rw [← (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) Nat.prime_two).mp h]
        exact Nat.dvd_of_mem_primeFactors hr)
  calc
    _ = (2*n).factorization r := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h2,zero_add]
    _ = ∑ x ∈ n.primeFactors, (row n x).factorization r := by
      rw [← perfect_rows hn,Nat.factorization_prod_apply (fun x _ => (row_pos n x).ne')]
    _ = _ := by
      apply sum_eq_single_of_mem p (mem_filter.mp hp).1
      intro x hx hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hle : (feeds n r).card ≤ 1 := Nat.le_of_lt_succ (not_le.mp hu)
      exact hne (card_le_one.mp hle x (mem_filter.mpr ⟨hx,hd⟩) p hp)

theorem other_input (ho : Odd n) (hn : n.Perfect)
    (hp : p ∈ block n) (hq : q ∈ n.primeFactors) (ha : n.factorization q = 2)
    (hlt : p < q) (hd : q ∣ row n p) : ∃ x ∈ feeds n q, p ≠ x := by
  have h1 := square_up_one (Nat.prime_of_mem_primeFactors hq) (mem_filter.mp hp).2.1 hlt hd
  by_contra! hh
  have hu : ¬shared n q := by
    have hi : (feeds n q).card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      (hh x hx).symm.trans (hh y hy))
    unfold shared
    omega
  have := unique_value ho hn hq hu (mem_filter.mpr ⟨(mem_filter.mp hp).1,hd⟩)
  omega

theorem fork_head (h : forkAt n p q x) : q ∈ targets 3 n := by
  obtain ⟨hp,hq,_,hlt,_,hd,_⟩ := h
  obtain ⟨hpn,ha,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp hq).1,p,square_mark hpn (block_prime hq) ha hlt
    (by rw [square_row ha]; exact hd)⟩

theorem fork_unique {s y : ℕ} (h : forkAt n p q x) (h' : forkAt n p s y) : q = s := by
  by_contra hne
  have hd := ((Nat.coprime_primes (block_prime h.2.1) (block_prime h'.2.1)).mpr hne).mul_dvd_of_dvd_of_dvd
    h.2.2.2.2.2.1 h'.2.2.2.2.2.1
  have hm := Nat.le_of_dvd (by positivity) hd
  have hl : (p+1)*(p+1) ≤ q*s := Nat.mul_le_mul h.2.2.2.1 h'.2.2.2.1
  have hp := (block_prime h.1).pos
  nlinarith

def core (n : ℕ) := (block n).filter fun q => ∃ p x, forkAt n p q x
def oddRows (n : ℕ) := n.primeFactors.filter fun p => Odd (n.factorization p)

theorem partition (ho : Odd n) (hn : n.Perfect) (D : ℕ) :
    targets D n ⊆ oddRows n ∪ high D n ∪ rim D n ∪ core n := by
  intro q ht
  obtain ⟨hq,p,e⟩ := mem_filter.mp ht
  have hqp := Nat.prime_of_mem_primeFactors hq
  by_cases hodd : Odd (n.factorization q)
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq,hodd⟩)))
  have hev := Nat.not_odd_iff_even.mp hodd
  by_cases hhi : 4 ≤ n.factorization q
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,hev,hhi⟩)))
  have hpos := hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have ha : n.factorization q = 2 := by rw [Nat.even_iff] at hev; omega
  by_cases hr : ∃ y ∈ incoming n q, y ∉ block n
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,ha,hr⟩))
  push Not at hr
  have hp := hr p e.1
  have hh := (mem_filter.mp hp).2.1
  have hlt := e.2.2.2.2.2
  have hd := edge_row e
  have h3 := block_large hp
  have hb : q ∈ block n :=
    mem_filter.mpr ⟨hq,ha,(square_residue hqp hh hd).resolve_left (by omega)⟩
  obtain ⟨x,hx,hne⟩ := other_input ho hn hp hq ha hlt hd
  obtain ⟨hx',hf⟩ := mem_filter.mp hx
  have hneq : x ≠ q := by
    intro he
    subst x
    rw [square_row ha] at hf
    have hq1 : q ∣ 1 := (Nat.dvd_add_right (dvd_add (dvd_pow_self q (by decide : 2 ≠ 0))
      (dvd_refl q))).mp hf
    exact hqp.not_dvd_one hq1
  have hxB := hr x (mem_filter.mpr ⟨hx',hneq,by
    rw [sigma,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hx')]; exact hf⟩)
  have hfar := second_far ho hp hxB hq hlt hne hd hf
  rw [square_row hh] at hd
  rw [square_row (mem_filter.mp hxB).2.1] at hf
  exact mem_union_right _ (mem_filter.mpr ⟨hb,p,x,hp,hb,hxB,hlt,hfar,hd,hf⟩)
/-- For a fixed large input, the complementary range costs fewer than 2m
targets. This uses no perfectness hypothesis. -/
theorem fan_bound (hm : 2 ≤ m) (ht : thin n m) (x : ℕ) :
    (fan n x).card + 2 ≤ 3*m := by
  by_cases hx : x ∈ block n
  · let U := (fan n x).filter fun q => ¬q^m ≤ x
    have hsub : U ⊆ (x^2+x+1).primeFactors := by
      intro q hq
      obtain ⟨hq',p,hp⟩ := mem_filter.mp (mem_filter.mp hq).1
      exact Nat.mem_primeFactors.mpr ⟨block_prime hq',hp.2.2.2.2.2.2,by positivity⟩
    have hd : U.prod id ∣ x^2+x+1 :=
      (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
    have hprod : U.prod id < (x+1)^2 := by
      have := Nat.le_of_dvd (by positivity) hd
      have hx' := block_large hx
      nlinarith
    have hl := pow_card_le_prod U (fun q => (id q)^m) (x+1)
      (fun q hq => Nat.lt_of_not_ge (mem_filter.mp hq).2)
    rw [prod_pow] at hl
    have hu := hl.trans_lt (Nat.pow_lt_pow_left hprod (show m ≠ 0 by omega))
    rw [← pow_mul] at hu
    have hc : U.card < 2*m := by
      by_contra! he
      exact hu.not_ge (Nat.pow_le_pow_right (Nat.succ_pos x) he)
    have hpart := card_filter_add_card_filter_not (s := fan n x) (fun q => q^m ≤ x)
    have hlow := ht x hx
    unfold U at hc
    omega
  · have h0 : fan n x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨_,p,h⟩ := mem_filter.mp hq
      exact hx h.2.2.1
    rw [h0,card_empty]
    omega

/-- A largest pairwise disjoint subfamily hits every nonempty hyperedge. -/
theorem cover_by_packing (Q : Finset ℕ) (W : ℕ → Finset ℕ)
    (hne : ∀ q ∈ Q, (W q).Nonempty) :
    ∃ S ⊆ Q, (∀ q ∈ S, ∀ r ∈ S, q ≠ r → Disjoint (W q) (W r)) ∧
      ∀ q ∈ Q, ∃ r ∈ S, ∃ z ∈ W r, z ∈ W q := by
  let good : Finset ℕ → Prop := fun S =>
    ∀ q ∈ S, ∀ r ∈ S, q ≠ r → Disjoint (W q) (W r)
  let A := Q.powerset.filter good
  have h0 : (∅ : Finset ℕ) ∈ A := by simp [A,good]
  obtain ⟨S,hS,hmax⟩ := exists_max_image A Finset.card ⟨_,h0⟩
  obtain ⟨hs,hdis⟩ := mem_filter.mp hS
  unfold good at hdis
  refine ⟨S,mem_powerset.mp hs,hdis,?_⟩
  intro q hq
  by_cases hin : q ∈ S
  · obtain ⟨z,hz⟩ := hne q hq
    exact ⟨q,hin,z,hz,hz⟩
  by_contra! bad
  have ha : insert q S ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hq,mem_powerset.mp hs⟩),?_⟩
    intro r hr t ht hrt
    rcases mem_insert.mp hr with er|hr'
    · subst r
      exact (disjoint_left.mpr (bad t ((mem_insert.mp ht).resolve_left hrt.symm))).symm
    rcases mem_insert.mp ht with et|ht'
    · subst t; exact disjoint_left.mpr (bad r hr')
    exact hdis r hr' t ht' hrt
  have h := hmax _ ha
  rw [card_insert_of_notMem hin] at h
  omega

theorem fork_count (hm : 2 ≤ m) (ht : thin n m) (hk : packing n k)
    (u v : ℕ → ℕ) (h : ∀ q ∈ Q, forkAt n (u q) q (v q)) :
    Q.card ≤ 9*m*k := by
  let W := fun q => trio (u q) q (v q)
  let touches := fun z => Q.filter fun q => z ∈ W q
  have hlocal (z : ℕ) : (touches z).card ≤ 3*m := by
    let left := Q.filter fun q => u q = z
    have hleft : left.card ≤ 1 := by
      refine card_le_one.mpr fun q hq r hr => ?_
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      obtain ⟨hr,he'⟩ := mem_filter.mp hr
      have h1 := h q hq
      have h2 := h r hr
      rw [he] at h1
      rw [he'] at h2
      exact fork_unique h1 h2
    have sub : touches z ⊆ left ∪ {z} ∪ fan n z := by
      intro q hmem
      obtain ⟨hq,hz⟩ := mem_filter.mp hmem
      simp only [W,trio,mem_insert,mem_singleton] at hz
      rcases hz with he|he|he
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq,he.symm⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr he.symm))
      · subst z
        exact mem_union_right _ (mem_filter.mpr ⟨(h q hq).2.1,u q,h q hq⟩)
    have hc := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_singleton] at hc
    have := fan_bound hm ht z
    omega
  obtain ⟨S,hs,hdis,hcov⟩ := cover_by_packing Q W (fun q _ => ⟨q,by simp [W,trio]⟩)
  have hsize := hk S u v (fun q hq => h q (hs hq)) hdis
  have sub : Q ⊆ (S.biUnion W).biUnion touches := by
    intro q hq
    obtain ⟨r,hr,z,hz,he⟩ := hcov q hq
    exact mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨r,hr,hz⟩,mem_filter.mpr ⟨hq,he⟩⟩
  have hw : (S.biUnion W).card ≤ k*3 := by
    apply le_trans _ (Nat.mul_le_mul_right 3 hsize)
    apply card_biUnion_le_card_mul
    intro r _
    have ha := card_insert_le (u r) ({r,v r} : Finset ℕ)
    have hb := card_insert_le r ({v r} : Finset ℕ)
    rw [card_singleton] at hb
    unfold W trio
    omega
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ (fun z _ => hlocal z)).trans
    ((Nat.mul_le_mul_right (3*m) hw).trans_eq (by ring)))

theorem core_count (hm : 2 ≤ m) (ht : thin n m) (hk : packing n k) :
    (core n).card ≤ 9*m*k := by
  have hw : ∀ q ∈ core n, ∃ p x, forkAt n p q x := fun _ h => (mem_filter.mp h).2
  choose! u v huv using hw
  exact fork_count hm ht hk u v huv

theorem finite_bound (D n m k : ℕ) (ho : Odd n) (hn : n.Perfect)
    (hm : 2 ≤ m) (ht : thin n m) (hk : packing n k) :
    (targets D n).card ≤ 1 + (high D n).card + (rim D n).card + 9*m*k := by
  have h1 := (card_union_le (oddRows n) (high D n)).trans
    (Nat.add_le_add_right (odd_exponent_count ho hn) _)
  have h2 := (card_union_le _ (rim D n)).trans (Nat.add_le_add_right h1 _)
  exact (card_le_card (partition ho hn D)).trans ((card_union_le _ _).trans
    (Nat.add_le_add h2 (core_count hm ht hk)))

def Original : Prop := by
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
      (targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ p < q)).card ≤ A

def HighCap : Prop := by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let deg := fun (p q : ℕ) => orderOf (p : ZMod q)
    let edge := fun (D n p q : ℕ) =>
      p ∈ incoming n q ∧ 0 < deg p q ∧ deg p q ≤ D ∧
      1 < deg p q ∧ Even (n.factorization p) ∧ p < q
    let targets := fun (D n : ℕ) => n.primeFactors.filter fun q => ∃ p, edge D n p q
    let high := fun (D n : ℕ) => (targets D n).filter fun q =>
      Even (n.factorization q) ∧ 4 ≤ n.factorization q
    ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect → (high D n).card ≤ A

def RimCap : Prop := by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let deg := fun (p q : ℕ) => orderOf (p : ZMod q)
    let edge := fun (D n p q : ℕ) =>
      p ∈ incoming n q ∧ 0 < deg p q ∧ deg p q ≤ D ∧
      1 < deg p q ∧ Even (n.factorization p) ∧ p < q
    let targets := fun (D n : ℕ) => n.primeFactors.filter fun q => ∃ p, edge D n p q
    let block := fun (n : ℕ) => n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x - 1
    let rim := fun (D n : ℕ) => (targets D n).filter fun q =>
      n.factorization q = 2 ∧ ∃ y ∈ incoming n q, y ∉ block n
    ∀ D : ℕ, ∃ B : ℕ, ∀ n : ℕ, Odd n → n.Perfect → (rim D n).card ≤ B

def ThinCap : Prop := by
  classical
  exact
    let block := fun (n : ℕ) => n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x - 1
    let forkAt := fun (n p q x : ℕ) =>
      p ∈ block n ∧ q ∈ block n ∧ x ∈ block n ∧ p < q ∧ 2*q < x ∧
      q ∣ p^2+p+1 ∧ q ∣ x^2+x+1
    let fan := fun (n x : ℕ) => (block n).filter fun q => ∃ p, forkAt n p q x
    let thin := fun (n m : ℕ) => ∀ x ∈ block n, ((fan n x).filter fun q => q^m ≤ x).card < m
    ∃ m : ℕ, 2 ≤ m ∧ ∀ n : ℕ, Odd n → n.Perfect → thin n m

def PackingCap : Prop := by
  classical
  exact
    let block := fun (n : ℕ) => n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x - 1
    let forkAt := fun (n p q x : ℕ) =>
      p ∈ block n ∧ q ∈ block n ∧ x ∈ block n ∧ p < q ∧ 2*q < x ∧
      q ∣ p^2+p+1 ∧ q ∣ x^2+x+1
    let trio := fun (p q x : ℕ) => ({p,q,x} : Finset ℕ)
    let packing := fun (n k : ℕ) =>
      ∀ (Q : Finset ℕ) (u v : ℕ → ℕ), (∀ q ∈ Q, forkAt n (u q) q (v q)) →
      (∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Disjoint (trio (u q) q (v q)) (trio (u r) r (v r))) →
      Q.card ≤ k
    ∃ k : ℕ, ∀ n : ℕ, Odd n → n.Perfect → packing n k

theorem certificate : (by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let deg := fun (p q : ℕ) => orderOf (p : ZMod q)
    let edge := fun (D n p q : ℕ) =>
      p ∈ incoming n q ∧ 0 < deg p q ∧ deg p q ≤ D ∧
      1 < deg p q ∧ Even (n.factorization p) ∧ p < q
    let targets := fun (D n : ℕ) => n.primeFactors.filter fun q => ∃ p, edge D n p q
    let block := fun (n : ℕ) => n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x - 1
    let high := fun (D n : ℕ) => (targets D n).filter fun q =>
      Even (n.factorization q) ∧ 4 ≤ n.factorization q
    let rim := fun (D n : ℕ) => (targets D n).filter fun q =>
      n.factorization q = 2 ∧ ∃ y ∈ incoming n q, y ∉ block n
    let forkAt := fun (n p q x : ℕ) =>
      p ∈ block n ∧ q ∈ block n ∧ x ∈ block n ∧ p < q ∧ 2*q < x ∧
      q ∣ p^2+p+1 ∧ q ∣ x^2+x+1
    let fan := fun (n x : ℕ) => (block n).filter fun q => ∃ p, forkAt n p q x
    let thin := fun (n m : ℕ) => ∀ x ∈ block n, ((fan n x).filter fun q => q^m ≤ x).card < m
    let trio := fun (p q x : ℕ) => ({p,q,x} : Finset ℕ)
    let packing := fun (n k : ℕ) =>
      ∀ (Q : Finset ℕ) (u v : ℕ → ℕ), (∀ q ∈ Q, forkAt n (u q) q (v q)) →
      (∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Disjoint (trio (u q) q (v q)) (trio (u r) r (v r))) →
      Q.card ≤ k
    ∀ D n m k : ℕ, Odd n → n.Perfect → 2 ≤ m → thin n m → packing n k →
      (targets D n).card ≤ 1 + (high D n).card + (rim D n).card + 9*m*k) := by
  exact finite_bound

theorem original_iff :
    Original ↔ ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect → (targets D n).card ≤ A := by
  unfold Original
  dsimp only
  refine forall_congr' fun D => exists_congr fun A => forall_congr' fun n => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (fun S : Finset ℕ => S.card ≤ A)
  unfold targets
  have same (P : ℕ → Prop) (a b : DecidablePred P) :
      @Finset.filter ℕ P a n.primeFactors = @Finset.filter ℕ P b n.primeFactors := by
    rw [Subsingleton.elim a b]
  exact same _ _ _

theorem assemble (hA : HighCap) (hB : RimCap) (hC : ThinCap) (hD : PackingCap) :
    Original := by
  apply original_iff.mpr
  intro D
  obtain ⟨a,ha⟩ := hA D
  obtain ⟨b,hb⟩ := hB D
  obtain ⟨m,hm,ht⟩ := hC
  obtain ⟨k,hk⟩ := hD
  refine ⟨1+a+b+9*m*k,fun n ho hn => ?_⟩
  have h1 : (high D n).card ≤ a := ha n ho hn
  have h2 : (rim D n).card ≤ b := hb n ho hn
  have h3 := finite_bound D n m k ho hn hm (ht n ho hn) (hk n ho hn)
  omega

theorem necessary (h : Original) : HighCap ∧ RimCap ∧ ThinCap ∧ PackingCap := by
  have hu := original_iff.mp h
  obtain ⟨c,hc⟩ := hu 3
  refine ⟨?_,?_,?_,?_⟩
  · intro D
    obtain ⟨a,ha⟩ := hu D
    refine ⟨a,fun n ho hn => ?_⟩
    exact (card_le_card (show high D n ⊆ targets D n from filter_subset _ _)).trans (ha n ho hn)
  · intro D
    obtain ⟨a,ha⟩ := hu D
    refine ⟨a,fun n ho hn => ?_⟩
    exact (card_le_card (show rim D n ⊆ targets D n from filter_subset _ _)).trans (ha n ho hn)
  · refine ⟨c+2,by omega,?_⟩
    intro n ho hn x _
    have hs : fan n x ⊆ targets 3 n := by
      intro q hq
      obtain ⟨_,p,hp⟩ := mem_filter.mp hq
      exact fork_head hp
    have hl := (card_le_card hs).trans (hc n ho hn)
    have hfilter : ((fan n x).filter fun q => q^(c+2) ≤ x).card ≤ (fan n x).card :=
      card_le_card (filter_subset _ _)
    exact lt_of_le_of_lt (hfilter.trans hl) (by omega : c < c+2)
  · refine ⟨c,?_⟩
    intro n ho hn Q u v hw _
    have hs : Q ⊆ targets 3 n := fun q hq => fork_head (hw q hq)
    exact (card_le_card hs).trans (hc n ho hn)

theorem exact_split : Original ↔ HighCap ∧ RimCap ∧ ThinCap ∧ PackingCap :=
  ⟨necessary,fun ⟨ha,hb,hc,hd⟩ => assemble ha hb hc hd⟩

/-- Literal task bodies in the order A, B, C, D, then the frozen parent. -/
theorem frozen_join :
(by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let deg := fun (p q : ℕ) => orderOf (p : ZMod q)
    let edge := fun (D n p q : ℕ) =>
      p ∈ incoming n q ∧ 0 < deg p q ∧ deg p q ≤ D ∧
      1 < deg p q ∧ Even (n.factorization p) ∧ p < q
    let targets := fun (D n : ℕ) => n.primeFactors.filter fun q => ∃ p, edge D n p q
    let high := fun (D n : ℕ) => (targets D n).filter fun q =>
      Even (n.factorization q) ∧ 4 ≤ n.factorization q
    ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Odd n → n.Perfect → (high D n).card ≤ A) →
(by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let deg := fun (p q : ℕ) => orderOf (p : ZMod q)
    let edge := fun (D n p q : ℕ) =>
      p ∈ incoming n q ∧ 0 < deg p q ∧ deg p q ≤ D ∧
      1 < deg p q ∧ Even (n.factorization p) ∧ p < q
    let targets := fun (D n : ℕ) => n.primeFactors.filter fun q => ∃ p, edge D n p q
    let block := fun (n : ℕ) => n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x - 1
    let rim := fun (D n : ℕ) => (targets D n).filter fun q =>
      n.factorization q = 2 ∧ ∃ y ∈ incoming n q, y ∉ block n
    ∀ D : ℕ, ∃ B : ℕ, ∀ n : ℕ, Odd n → n.Perfect → (rim D n).card ≤ B) →
(by
  classical
  exact
    let block := fun (n : ℕ) => n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x - 1
    let forkAt := fun (n p q x : ℕ) =>
      p ∈ block n ∧ q ∈ block n ∧ x ∈ block n ∧ p < q ∧ 2*q < x ∧
      q ∣ p^2+p+1 ∧ q ∣ x^2+x+1
    let fan := fun (n x : ℕ) => (block n).filter fun q => ∃ p, forkAt n p q x
    let thin := fun (n m : ℕ) => ∀ x ∈ block n, ((fan n x).filter fun q => q^m ≤ x).card < m
    ∃ m : ℕ, 2 ≤ m ∧ ∀ n : ℕ, Odd n → n.Perfect → thin n m) →
(by
  classical
  exact
    let block := fun (n : ℕ) => n.primeFactors.filter fun x => n.factorization x = 2 ∧ 3 ∣ x - 1
    let forkAt := fun (n p q x : ℕ) =>
      p ∈ block n ∧ q ∈ block n ∧ x ∈ block n ∧ p < q ∧ 2*q < x ∧
      q ∣ p^2+p+1 ∧ q ∣ x^2+x+1
    let trio := fun (p q x : ℕ) => ({p,q,x} : Finset ℕ)
    let packing := fun (n k : ℕ) =>
      ∀ (Q : Finset ℕ) (u v : ℕ → ℕ), (∀ q ∈ Q, forkAt n (u q) q (v q)) →
      (∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Disjoint (trio (u q) q (v q)) (trio (u r) r (v r))) →
      Q.card ≤ k
    ∃ k : ℕ, ∀ n : ℕ, Odd n → n.Perfect → packing n k) →
(by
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
      (targets D n (fun p q => 1 < degree p q ∧ Even (n.factorization p) ∧ p < q)).card ≤ A) := by
  exact assemble

end
end UpwardSplit

#print axioms UpwardSplit.row_dvd_of_dvd_length
#print axioms UpwardSplit.perfect_rows
#print axioms UpwardSplit.row_count
#print axioms UpwardSplit.odd_exponent_count
#print axioms UpwardSplit.row_pos
#print axioms UpwardSplit.square_row
#print axioms UpwardSplit.square_up_one
#print axioms UpwardSplit.edge_row
#print axioms UpwardSplit.block_prime
#print axioms UpwardSplit.block_residue
#print axioms UpwardSplit.block_large
#print axioms UpwardSplit.square_residue
#print axioms UpwardSplit.square_mark
#print axioms UpwardSplit.pair_space
#print axioms UpwardSplit.second_far
#print axioms UpwardSplit.unique_value
#print axioms UpwardSplit.other_input
#print axioms UpwardSplit.fork_head
#print axioms UpwardSplit.fork_unique
#print axioms UpwardSplit.partition
#print axioms UpwardSplit.fan_bound
#print axioms UpwardSplit.cover_by_packing
#print axioms UpwardSplit.fork_count
#print axioms UpwardSplit.core_count
#print axioms UpwardSplit.finite_bound
#print axioms UpwardSplit.certificate
#print axioms UpwardSplit.original_iff
#print axioms UpwardSplit.assemble
#print axioms UpwardSplit.necessary
#print axioms UpwardSplit.exact_split
#print axioms UpwardSplit.frozen_join
