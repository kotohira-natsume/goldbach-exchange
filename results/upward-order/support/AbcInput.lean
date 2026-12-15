import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://www.apache.org/licenses/LICENSE-2.0
Local statement-only mirror of goldbach-proofs 7040a07fd2a8bffce28450ccca660b2d0a27f264.
Imports replaced by Mathlib. Only the radical definition from Part090Split
and the declarations through EffectiveBound from EffectiveStatement are used.
Replace this mirror with the upstream dependency when linking an actual proof.
-/

namespace OAI.NumberTheory.ABC

def radical (n : ℕ) : ℕ := n.primeFactors.prod id

end OAI.NumberTheory.ABC

namespace OAI.NumberTheory.ABC.Effective


noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

def LogRadicalBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c))


abbrev RawTriple := ℕ × ℕ × ℕ

abbrev Admissible (t : RawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

def cut (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < cutoff δ}

noncomputable def ratio (δ : ℝ) (t : RawTriple) : ℝ :=
  (t.2.2 : ℝ) / (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ)

noncomputable def optimum (δ : ℝ) : ℝ := sSup (ratio δ '' cut δ)

def multipliers (δ : ℝ) : Set ℝ :=
  {C | ∀ a b c : ℕ, Admissible (a, b, c) →
    (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ)}


def threshold (p q : ℕ) : ℕ :=
  let e := (64000 * (q + 2 * p) + p - 1) / p
  let s0 := 2 ^ e
  let k0 := 2 ^ (s0 ^ 50)
  let h0 := 2 ^ (k0 ^ 3)
  3 ^ h0

def candidates (n : ℕ) : List RawTriple :=
  let r := List.range n
  let ts := r.flatMap (fun a => r.map (fun b => (a, b, a + b)))
  ts.filter (fun t => decide (Admissible t ∧ t.2.2 < n))

def powerCode (p q : ℕ) (t : RawTriple) : ℕ × ℕ :=
  (t.2.2 ^ q, radical (t.1 * t.2.1 * t.2.2) ^ (p + q))

def compareLE (p q : ℕ) (t u : RawTriple) : Bool :=
  let x := powerCode p q t
  let y := powerCode p q u
  decide (x.1 * y.2 ≤ y.1 * x.2)

def winners (p q : ℕ) : List RawTriple :=
  let cs := candidates (threshold p q)
  cs.filter (fun t => cs.all (fun u => compareLE p q u t))

def maximumPower (p q : ℕ) : ℕ × ℕ :=
  powerCode p q ((winners p q).headD (1, 1, 2))

def dyadic (q : ℕ) (v : ℕ × ℕ) (n : ℕ) : ℕ :=
  Nat.nthRoot q (v.1 * (2 ^ n) ^ q / v.2)

structure EffectiveBound : Prop where
  bound : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, 0 < a → 0 < b →
      a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)
  strict : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, Admissible (a, b, c) →
      cutoff δ ≤ c → ratio δ (a, b, c) < ratio δ (1, 1, 2)
  optimal : ∀ δ : ℝ, 0 < δ →
      (cut δ).Finite ∧ 0 < optimum δ ∧
      IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ)
  inputs : ∀ δ : ℚ, 0 < δ →
      0 < δ.num.natAbs ∧ 0 < δ.den ∧
      (δ : ℝ) = (δ.num.natAbs : ℝ) / δ.den
  threshold_eq : ∀ p q : ℕ, 0 < p → 0 < q →
      threshold p q = cutoff ((p : ℝ) / q)
  comparison : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      ∀ t u : RawTriple, Admissible t → Admissible u →
        (compareLE p q t u = true ↔ ratio δ t ≤ ratio δ u)
  enumeration : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      winners p q ≠ [] ∧
      ∀ t, t ∈ winners p q ↔ Admissible t ∧ ratio δ t = optimum δ
  value : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      let v := maximumPower p q
      0 < v.2 ∧
      optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
      optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
      ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊
  effective :
      Primrec₂ threshold ∧
      Primrec₂ winners ∧
      Primrec₂ maximumPower ∧
      Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => dyadic x.1 x.2.1 x.2.2)

end OAI.NumberTheory.ABC.Effective

namespace UpwardOrder.Abc
open OAI.NumberTheory.ABC.Effective

/-- The exact conjunction exported by OaiEffectiveAbcMain, as an input. -/
def EffectiveAbc : Prop := LogRadicalBound ∧ EffectiveBound

theorem project_bound (h : EffectiveAbc) : EffectiveBound := h.2

#print axioms project_bound
end UpwardOrder.Abc
