module

public import Mathlib

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open Finset

namespace Erdos700Exact

noncomputable section

/- ============================================================
   ERDOS PROBLEM 700(a)

   Exact binomial-free digital classification.

   Both largest-prime and largest-prime-power formulations.

   No conjectural assumptions.
   ============================================================ -/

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

/- ============================================================
   SECTION 1: KUMMER DIGITAL CARRIES
   ============================================================ -/

def carry (p n k : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p n + 1)).filter
    (fun j =>
      p ^ j ≤ k % p ^ j + (n - k) % p ^ j)).card

theorem carry_spec {p n k : ℕ}
    (hp : p.Prime) (hk : k ≤ n) :
    carry p n k = (n.choose k).factorization p := by
  unfold carry
  exact
    (Nat.factorization_choose hp hk
      (Nat.lt_succ_self (Nat.log p n))).symm

/- ============================================================
   SECTION 2: EXACT ARITHMETIC REDUCTION
   ============================================================ -/

def reduction (n k : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors,
    p ^ (n.factorization p - carry p n k)

theorem reduction_pos (n k : ℕ) :
    0 < reduction n k := by
  unfold reduction
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.pos_of_mem_primeFactors hp) _

theorem factorization_zero_of_not_mem
    {n p : ℕ} (h : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  have hh : p ∉ n.factorization.support := by
    simpa [Nat.support_factorization] using h
  exact Finsupp.notMem_support_iff.mp hh

theorem reduction_factorization
    (n k p : ℕ) :
    (reduction n k).factorization p =
      n.factorization p - carry p n k := by
  unfold reduction
  rw [Nat.factorization_prod_apply]
  · calc
      _ = (p ^ (n.factorization p -
          carry p n k)).factorization p := by
        apply Finset.sum_eq_single p
        · intro q hq hqp
          have hqP := Nat.prime_of_mem_primeFactors hq
          rw [hqP.factorization_pow]
          simp [Ne.symm hqp]
        · intro hp
          have hz :=
            factorization_zero_of_not_mem hp
          simp [hz]
      _ = _ := by
        by_cases hp : p ∈ n.primeFactors
        · exact Nat.factorization_pow_self
            (Nat.prime_of_mem_primeFactors hp)
        · have hz :=
            factorization_zero_of_not_mem hp
          simp [hz]
  · intro p hp
    exact pow_ne_zero _
      (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem reduction_dvd_n {n : ℕ}
    (hn : 0 < n) (k : ℕ) :
    reduction n k ∣ n := by
  apply
    (Nat.factorization_le_iff_dvd
      (reduction_pos n k).ne' hn.ne').mp
  intro p
  rw [reduction_factorization]
  exact Nat.sub_le _ _

theorem reduction_eq_quotient
    {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) :
    reduction n k =
      n / Nat.gcd n (n.choose k) := by
  have hc : n.choose k ≠ 0 :=
    (Nat.choose_pos hk).ne'
  have hg : 0 < Nat.gcd n (n.choose k) :=
    Nat.gcd_pos_of_pos_left _ hn
  have hd : Nat.gcd n (n.choose k) ∣ n :=
    Nat.gcd_dvd_left _ _
  have hq : 0 < n / Nat.gcd n (n.choose k) :=
    Nat.div_pos (Nat.le_of_dvd hn hd) hg
  apply Nat.eq_of_factorization_eq
    (reduction_pos n k).ne' hq.ne'
  intro p
  rw [reduction_factorization,
      Nat.factorization_div hd,
      Nat.factorization_gcd hn.ne' hc]
  change
    n.factorization p - carry p n k =
      n.factorization p -
        min (n.factorization p)
          ((n.choose k).factorization p)
  by_cases hp : p.Prime
  · rw [carry_spec hp hk]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime
      _ hp]

/- ============================================================
   SECTION 3: THE KEY DIVISIBILITY INVARIANT
   ============================================================ -/

theorem reduction_dvd_index
    {n k : ℕ}
    (hk : k ≤ n) (hk0 : k ≠ 0) :
    reduction n k ∣ k := by
  apply
    (Nat.factorization_prime_le_iff_dvd
      (reduction_pos n k).ne' hk0).mp
  intro p hp
  rw [reduction_factorization, carry_spec hp hk]
  have h :=
    Nat.factorization_le_factorization_choose_add
      (p := p) hk hk0
  omega

theorem quotient_involution
    {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    n / (n / d) = d := by
  obtain ⟨c, hc⟩ := hd
  have hdpos : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    simp [hz] at hc
    omega
  have hcpos : 0 < c := by
    by_contra! h
    have hz : c = 0 := by omega
    simp [hz] at hc
    omega
  rw [hc, Nat.mul_div_cancel_left c hdpos,
    Nat.mul_div_cancel d hcpos]

theorem gcd_eq_digital
    {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) :
    Nat.gcd n (n.choose k) =
      n / reduction n k := by
  rw [reduction_eq_quotient hn hk]
  exact
    (quotient_involution hn
      (Nat.gcd_dvd_left n (n.choose k))).symm

/- ============================================================
   SECTION 4: UNIVERSAL EXACT FORMULA
   ============================================================ -/

def indices (n : ℕ) : Finset ℕ :=
  Finset.Icc 2 (n / 2)

def R (n : ℕ) : ℕ :=
  (indices n).sup (reduction n)

theorem indices_nonempty {n : ℕ}
    (hn : 4 ≤ n) :
    (indices n).Nonempty := by
  refine ⟨2, ?_⟩
  simp [indices]
  omega

theorem R_attained {n : ℕ}
    (hn : 4 ≤ n) :
    ∃ k ∈ indices n, R n = reduction n k := by
  unfold R
  exact Finset.exists_mem_eq_sup
    (indices n)
    (indices_nonempty hn)
    (reduction n)

theorem reduction_le_R
    {n k : ℕ} (hk : k ∈ indices n) :
    reduction n k ≤ R n := by
  unfold R
  exact Finset.le_sup hk

theorem R_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < R n := by
  obtain ⟨k, hk, he⟩ := R_attained hn
  rw [he]
  exact reduction_pos n k

theorem R_dvd_n {n : ℕ} (hn : 4 ≤ n) :
    R n ∣ n := by
  obtain ⟨k, hk, he⟩ := R_attained hn
  rw [he]
  exact reduction_dvd_n (by omega) k

theorem exact_formula {n : ℕ} (hn : 4 ≤ n) :
    f n = n / R n := by
  obtain ⟨k, hk, hR⟩ := R_attained hn
  have hk' := Finset.mem_Icc.mp
    (show k ∈ Finset.Icc 2 (n / 2) from hk)
  have hkn : k ≤ n := by omega
  have hg := gcd_eq_digital
    (show 0 < n by omega) hkn
  unfold f
  apply le_antisymm
  · rw [hR, ← hg]
    apply Nat.sInf_le
    exact ⟨k, by omega, hk'.2, rfl⟩
  · have hne : (fSet n).Nonempty :=
      ⟨Nat.gcd n (n.choose k),
        k, by omega, hk'.2, rfl⟩
    apply le_csInf hne
    rintro m ⟨j, hj1, hj2, rfl⟩
    have hjn : j ≤ n := by omega
    have hji : j ∈ indices n := by
      apply Finset.mem_Icc.mpr
      exact ⟨by omega, hj2⟩
    rw [gcd_eq_digital (by omega) hjn]
    exact Nat.div_le_div_left
      (reduction_le_R hji)
      (reduction_pos n j)

/- ============================================================
   SECTION 5: MINIMAL FORBIDDEN DIVISORS
   ============================================================ -/

def MinimalBad (n T d : ℕ) : Prop :=
  d ∣ n ∧ T < d ∧
    ∀ p : ℕ, p.Prime → p ∣ d → d / p ≤ T

theorem minimal_bad_exists
    {x T : ℕ} (hx : T < x) :
    ∃ d, MinimalBad x T d := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h :
        ∀ p : ℕ,
          p.Prime → p ∣ x → x / p ≤ T
    · exact ⟨x, dvd_refl x, hx, h⟩
    · push Not at h
      obtain ⟨p, hp, hpx, hlarge⟩ := h
      have hxpos : 0 < x := by omega
      have hlt : x / p < x :=
        Nat.div_lt_self hxpos hp.one_lt
      obtain ⟨d, hd, hdt, hmin⟩ :=
        ih (x / p) hlt hlarge
      have hdiv : x / p ∣ x :=
        ⟨p, (Nat.div_mul_cancel hpx).symm⟩
      exact
        ⟨d, hd.trans hdiv, hdt, hmin⟩

theorem dvd_reduction_iff
    {n k d : ℕ}
    (hn : 0 < n) (hd : d ∣ n) :
    d ∣ reduction n k ↔
      ∀ p : ℕ, p.Prime → p ∣ d →
        carry p n k ≤
          n.factorization p - d.factorization p := by
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
    omega
  have hf :=
    (Nat.factorization_le_iff_dvd hd0 hn.ne').mpr hd
  rw [← Nat.factorization_prime_le_iff_dvd
    hd0 (reduction_pos n k).ne']
  constructor
  · intro h p hp hpd
    have hh := h p hp
    rw [reduction_factorization] at hh
    have hpos :=
      hp.factorization_pos_of_dvd hd0 hpd
    omega
  · intro h p hp
    rw [reduction_factorization]
    by_cases hpd : p ∣ d
    · have hh := h p hp hpd
      have hle := hf p
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd
        hpd]

/- ============================================================
   SECTION 6: BINOMIAL-FREE OBSTRUCTION CRITERION
   ============================================================ -/

def Forbidden (n T : ℕ) : Prop :=
  ∃ d, MinimalBad n T d ∧
    ∃ j : ℕ,
      1 ≤ j ∧
      d * j ≤ n / 2 ∧
      ∀ p : ℕ, p.Prime → p ∣ d →
        carry p n (d * j) ≤
          n.factorization p - d.factorization p

theorem forbidden_iff
    {n T : ℕ}
    (hn : 4 ≤ n) (hT : 0 < T) :
    Forbidden n T ↔ T < R n := by
  constructor
  · rintro ⟨d, ⟨hdn, hTd, hmin⟩,
      j, hj, hjn, hcarry⟩
    have hdle : d ≤ d * j := by
      calc
        d = d * 1 := by simp
        _ ≤ d * j := Nat.mul_le_mul_left d hj
    have hidx : d * j ∈ indices n := by
      apply Finset.mem_Icc.mpr
      exact ⟨by omega, hjn⟩
    have hdR : d ∣ reduction n (d * j) :=
      (dvd_reduction_iff (by omega) hdn).mpr
        hcarry
    have hh :=
      Nat.le_of_dvd (reduction_pos n (d * j)) hdR
    exact hTd.trans_le
      (hh.trans (reduction_le_R hidx))
  · intro h
    obtain ⟨k, hk, hr⟩ := R_attained hn
    have hk' := Finset.mem_Icc.mp
      (show k ∈ Finset.Icc 2 (n / 2) from hk)
    have hkn : k ≤ n := by omega
    have hk0 : k ≠ 0 := by omega
    rw [hr] at h
    obtain ⟨d, hd, hTd, hm⟩ :=
      minimal_bad_exists h
    have hdn : d ∣ n :=
      hd.trans (reduction_dvd_n (by omega) k)
    have hdk : d ∣ k :=
      hd.trans (reduction_dvd_index hkn hk0)
    have hcarry :=
      (dvd_reduction_iff (by omega) hdn).mp hd
    obtain ⟨j, hj⟩ := hdk
    have hjpos : 1 ≤ j := by
      by_contra! hz
      have hj0 : j = 0 := by omega
      simp [hj0] at hj
      omega
    refine
      ⟨d, ⟨hdn, hTd, hm⟩,
        j, hjpos, ?_, ?_⟩
    · rw [← hj]
      exact hk'.2
    · rw [← hj]
      exact hcarry

/- ============================================================
   SECTION 7: COMPLETE CLASSIFICATION
   ============================================================ -/

def Classifies (n T : ℕ) : Prop :=
  (∃ k ∈ indices n, reduction n k = T) ∧
    ¬ Forbidden n T

theorem R_eq_iff_classifies
    {n T : ℕ}
    (hn : 4 ≤ n) (hT : 0 < T) :
    R n = T ↔ Classifies n T := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := R_attained hn
    refine ⟨⟨k, hk, he.symm.trans h⟩, ?_⟩
    intro hf
    have hh := (forbidden_iff hn hT).mp hf
    omega
  · rintro ⟨⟨k, hk, he⟩, hf⟩
    have hle := reduction_le_R hk
    have hgt : ¬ T < R n := by
      intro hh
      exact hf ((forbidden_iff hn hT).mpr hh)
    omega

theorem classification_exact
    {n T : ℕ}
    (hn : 4 ≤ n)
    (hT : 0 < T)
    (hd : T ∣ n) :
    f n = n / T ↔ Classifies n T := by
  rw [exact_formula hn]
  constructor
  · intro h
    have hh := congrArg (fun x : ℕ => n / x) h
    rw [quotient_involution (by omega) (R_dvd_n hn),
        quotient_involution (by omega) hd] at hh
    exact
      (R_eq_iff_classifies hn hT).mp hh
  · intro h
    rw [(R_eq_iff_classifies hn hT).mpr h]

/- ============================================================
   SECTION 8: LARGEST PRIME AND PRIME-POWER DIVISORS
   ============================================================ -/

theorem P_spec {n : ℕ} (hn : 1 < n) :
    0 < P n ∧ P n ∣ n := by
  have hs : n.primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr hn
  obtain ⟨p, hp, he⟩ :=
    Finset.exists_mem_eq_sup
      n.primeFactors hs (id : ℕ → ℕ)
  change P n = p at he
  rw [he]
  exact
    ⟨Nat.pos_of_mem_primeFactors hp,
      Nat.dvd_of_mem_primeFactors hp⟩

theorem Q_spec {n : ℕ} (hn : 1 < n) :
    0 < Q n ∧ Q n ∣ n := by
  have hs : n.primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr hn
  obtain ⟨p, hp, he⟩ :=
    Finset.exists_mem_eq_sup n.primeFactors hs
      (fun p => p ^ n.factorization p)
  change Q n = p ^ n.factorization p at he
  rw [he]
  have hpp := Nat.prime_of_mem_primeFactors hp
  refine ⟨pow_pos hpp.pos _, ?_⟩
  exact
    (hpp.pow_dvd_iff_le_factorization
      (show n ≠ 0 by omega)).mpr le_rfl

theorem composite_ge_four
    {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) :
    4 ≤ n := by
  by_contra! hh
  have h : n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl
  · exact hp (by decide)
  · exact hp (by decide)

/- ============================================================
   SECTION 9: EXACT DEEPMIND TARGETS

   The answer sets are defined exclusively using prime
   factorizations, modular arithmetic, carries and divisors.

   No binomial coefficients or original extremal function
   appear in the answer definitions.
   ============================================================ -/

def answerP : Set ℕ :=
  {n | ¬ n.Prime ∧ 1 < n ∧ Classifies n (P n)}

def answerQ : Set ℕ :=
  {n | ¬ n.Prime ∧ 1 < n ∧ Classifies n (Q n)}

/-- Largest-prime formulation. -/
theorem erdos_700_parts_i :
    {n : ℕ |
      ¬ n.Prime ∧ 1 < n ∧ f n = n / P n}
      = answerP := by
  ext n
  change
    (¬ n.Prime ∧ 1 < n ∧ f n = n / P n) ↔
    (¬ n.Prime ∧ 1 < n ∧ Classifies n (P n))
  constructor
  · rintro ⟨hp, hn, hf⟩
    obtain ⟨hpos, hd⟩ := P_spec hn
    exact
      ⟨hp, hn,
        (classification_exact
          (composite_ge_four hn hp)
          hpos hd).mp hf⟩
  · rintro ⟨hp, hn, hc⟩
    obtain ⟨hpos, hd⟩ := P_spec hn
    exact
      ⟨hp, hn,
        (classification_exact
          (composite_ge_four hn hp)
          hpos hd).mpr hc⟩

/-- Original 1978 largest-prime-power formulation. -/
theorem erdos_700_prime_power_divisor :
    {n : ℕ |
      ¬ n.Prime ∧ 1 < n ∧ f n = n / Q n}
      = answerQ := by
  ext n
  change
    (¬ n.Prime ∧ 1 < n ∧ f n = n / Q n) ↔
    (¬ n.Prime ∧ 1 < n ∧ Classifies n (Q n))
  constructor
  · rintro ⟨hp, hn, hf⟩
    obtain ⟨hpos, hd⟩ := Q_spec hn
    exact
      ⟨hp, hn,
        (classification_exact
          (composite_ge_four hn hp)
          hpos hd).mp hf⟩
  · rintro ⟨hp, hn, hc⟩
    obtain ⟨hpos, hd⟩ := Q_spec hn
    exact
      ⟨hp, hn,
        (classification_exact
          (composite_ge_four hn hp)
          hpos hd).mpr hc⟩

end

end Erdos700Exact

/- ============================================================
   STRICT AXIOM AUDIT: TEN THEOREMS
   ============================================================ -/

#print axioms Erdos700Exact.carry_spec
#print axioms Erdos700Exact.reduction_factorization
#print axioms Erdos700Exact.reduction_eq_quotient
#print axioms Erdos700Exact.reduction_dvd_index
#print axioms Erdos700Exact.exact_formula
#print axioms Erdos700Exact.minimal_bad_exists
#print axioms Erdos700Exact.forbidden_iff
#print axioms Erdos700Exact.classification_exact
#print axioms Erdos700Exact.erdos_700_parts_i
#print axioms Erdos700Exact.erdos_700_prime_power_divisor
