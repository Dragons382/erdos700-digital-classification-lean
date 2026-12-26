module

public import Mathlib

@[expose] public section

open Finset

namespace Erdos700Exact

noncomputable section

def fSet (n : ℕ) : Set ℕ :=
  {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧
    m = Nat.gcd n (n.choose k)}

def f (n : ℕ) : ℕ :=
  sInf (fSet n)

def P (n : ℕ) : ℕ :=
  n.primeFactors.sup id

def Q (n : ℕ) : ℕ :=
  n.primeFactors.sup
    (fun p => p ^ n.factorization p)

def carry (p n k : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p n + 1)).filter
    (fun j =>
      p ^ j ≤ k % p ^ j + (n - k) % p ^ j)).card

def reduction (n k : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors,
    p ^ (n.factorization p - carry p n k)

def indices (n : ℕ) : Finset ℕ :=
  Finset.Icc 2 (n / 2)

def R (n : ℕ) : ℕ :=
  (indices n).sup (reduction n)

def MinimalBad (n T d : ℕ) : Prop :=
  d ∣ n ∧ T < d ∧
    ∀ p : ℕ, p.Prime → p ∣ d → d / p ≤ T

def Forbidden (n T : ℕ) : Prop :=
  ∃ d, MinimalBad n T d ∧
    ∃ j : ℕ,
      1 ≤ j ∧
      d * j ≤ n / 2 ∧
      ∀ p : ℕ, p.Prime → p ∣ d →
        carry p n (d * j) ≤
          n.factorization p - d.factorization p

def Classifies (n T : ℕ) : Prop :=
  (∃ k ∈ indices n, reduction n k = T) ∧
    ¬ Forbidden n T

def answerP : Set ℕ :=
  {n | ¬ n.Prime ∧ 1 < n ∧ Classifies n (P n)}

def answerQ : Set ℕ :=
  {n | ¬ n.Prime ∧ 1 < n ∧ Classifies n (Q n)}

theorem exact_formula {n : ℕ} (hn : 4 ≤ n) :
    f n = n / R n := by
  sorry

theorem classification_exact
    {n T : ℕ}
    (hn : 4 ≤ n)
    (hT : 0 < T)
    (hd : T ∣ n) :
    f n = n / T ↔ Classifies n T := by
  sorry

theorem erdos_700_parts_i :
    {n : ℕ |
      ¬ n.Prime ∧ 1 < n ∧ f n = n / P n}
      = answerP := by
  sorry

theorem erdos_700_prime_power_divisor :
    {n : ℕ |
      ¬ n.Prime ∧ 1 < n ∧ f n = n / Q n}
      = answerQ := by
  sorry

end

end Erdos700Exact
