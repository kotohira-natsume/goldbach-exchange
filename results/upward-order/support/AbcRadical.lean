import AbcInput

namespace UpwardOrder.Abc
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open Real
noncomputable section

def R := OAI.NumberTheory.ABC.radical
def L (n : ℕ) : ℝ := log n

theorem rpos (n : ℕ) : 0 < R n :=
  Finset.prod_pos fun _ h => (Nat.mem_primeFactors.mp h).1.pos

theorem rle {n : ℕ} (h : 0 < n) : R n ≤ n :=
  Nat.le_of_dvd h (Nat.prod_primeFactors_dvd n)

theorem rmul (a b : ℕ) : R (a*b) ≤ R a * R b := by
  have e : R (a.gcd b) * R (a*b) = R a * R b :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul a b id
  rw [← e]
  exact Nat.le_mul_of_pos_left _ (rpos _)

theorem rpow {n : ℕ} (hn : 0 < n) (e : ℕ) : R (n^e) ≤ n := by
  by_cases h : e = 0
  · rw [h,pow_zero]
    exact (rle (by decide : 0 < 1)).trans hn
  simp only [R, OAI.NumberTheory.ABC.radical,Nat.primeFactors_pow n h]
  exact rle hn

theorem lmono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : L a ≤ L b :=
  log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

theorem lmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : L (a*b) = L a + L b := by
  unfold L
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

theorem lpow (a d : ℕ) : L (a^d) = (d : ℝ)*L a := by
  unfold L
  rw [Nat.cast_pow,log_pow]

theorem lnonneg {a : ℕ} (ha : 0 < a) : 0 ≤ L a :=
  log_nonneg (by exact_mod_cast ha : (1:ℝ) ≤ a)

theorem lr_mul (a b : ℕ) : L (R (a*b)) ≤ L (R a) + L (R b) := by
  rw [← lmul (rpos a) (rpos b)]
  exact lmono (rpos _) (rmul a b)

theorem lr_pow {a : ℕ} (ha : 0 < a) (d : ℕ) : L (R (a^d)) ≤ L a :=
  lmono (rpos _) (rpow ha d)

theorem lr_le {a : ℕ} (ha : 0 < a) : L (R a) ≤ L a :=
  lmono (rpos _) (rle ha)

theorem log_bound (abc : EffectiveAbc) {δ : ℝ} (hd : 0 < δ)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hg : a.Coprime b) :
    L c ≤ L (cutoff δ) + (1+δ) * L (R (a*b*c)) := by
  have h := abc.2.bound δ hd a b c ha hb he hg
  change (c : ℝ) ≤ (cutoff δ : ℝ) * (R (a*b*c) : ℝ) ^ (1+δ) at h
  have hc : 0 < c := by omega
  have ht : (0 : ℝ) < cutoff δ := by
    exact_mod_cast (show 0 < cutoff δ from pow_pos (by decide : 0 < 3) _)
  have hr : (0 : ℝ) < R (a*b*c) := by exact_mod_cast rpos _
  have hh := log_le_log (by positivity : (0:ℝ) < c) h
  rw [log_mul ht.ne' (by positivity), log_rpow hr] at hh
  exact hh

/-- If 1 + F*m = x^d then only one power of x (plus the chosen error)
can be lost to repeated factors anywhere inside F. -/
theorem power_loss (abc : EffectiveAbc) {x d F m : ℕ} (hx : 1 < x) (hd : 0 < d)
    (he : 1 + F*m = x^d) {δ : ℝ} (hδ : 0 < δ) :
    L F - L (R F) ≤ L (cutoff δ) + (1 + d*δ)*L x := by
  have hp : 1 < x^d := one_lt_pow₀ hx hd.ne'
  have hm : 0 < F*m := by omega
  have hf : 0 < F := Nat.pos_of_mul_pos_right hm
  have hq : 0 < m := Nat.pos_of_mul_pos_left hm
  have hs := log_bound abc hδ (by decide : 0 < 1) hm he (Nat.coprime_one_left _)
  rw [one_mul,lpow] at hs
  have he' := lmono hm (show F*m ≤ x^d by omega)
  rw [lmul hf hq,lpow] at he'
  have ht := (lr_mul (F*m) (x^d)).trans
    (add_le_add ((lr_mul F m).trans (add_le_add le_rfl (lr_le hq))) (lr_pow (by omega : 0 < x) d))
  have h0 : 0 ≤ L (cutoff δ) := lnonneg (pow_pos (by decide : 0 < 3) _)
  have hx0 : 0 ≤ L x := lnonneg (by omega)
  have h1 := hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by linarith)))
  by_contra! h
  have h2 : (d:ℝ)*L x - L F + L (R F) + L x < (d:ℝ)*L x := by
    nlinarith [show 0 ≤ (d:ℝ)*δ*L x by positivity]
  nlinarith [mul_le_mul_of_nonneg_left (show L (R F) + L m + L x ≤ d * L x by linarith) hδ.le]

#print axioms rpos
#print axioms rle
#print axioms rmul
#print axioms rpow
#print axioms lmono
#print axioms lmul
#print axioms lpow
#print axioms lnonneg
#print axioms lr_mul
#print axioms lr_pow
#print axioms lr_le
#print axioms log_bound
#print axioms power_loss
end
end UpwardOrder.Abc
