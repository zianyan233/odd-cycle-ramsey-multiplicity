import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
Arithmetic of the cycle counts in *Linear-Surplus Ramsey Multiplicity and Exact
Stability for Odd Cycles*. Enumeration of graph isomorphism classes is in
`scripts/verify.py`. The structural theorems are proved in the manuscript.
-/

namespace OddCycleRamseyMultiplicity

/-- Inside two cliques each cycle has `2 * k` ordered traversals. -/
def splitCount (k a b : ℕ) : ℕ :=
  (a.descFactorial k + b.descFactorial k) / (2 * k)

def balancedSplit (k n : ℕ) : ℕ := splitCount k ((n + 1) / 2) (n / 2)

def starExcess (k b : ℕ) : ℕ := (b - 2).descFactorial (k - 3)

theorem splitCount_eq (k a b : ℕ) (hk : 3 ≤ k) :
    splitCount k a b = ((k - 1).factorial / 2) * (a.choose k + b.choose k) := by
  have evenFac : 2 ∣ (k - 1).factorial := Nat.dvd_factorial (by decide) (by omega)
  have half := Nat.div_mul_cancel evenFac
  have fac : k.factorial = k * (k - 1).factorial := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
    rw [show k - 1 + 1 = k by omega]
  unfold splitCount
  apply Eq.symm
  apply Nat.eq_div_of_mul_eq_right (by omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    fac, ← half]
  -- Keep the half-factorial as a single factor during rearrangement.
  simp only [Nat.mul_div_cancel _ (by decide : 0 < 2)]
  ring

theorem balancedSplit_eq (k n : ℕ) (hk : 3 ≤ k) :
    balancedSplit k n = ((k - 1).factorial / 2) *
      (((n + 1) / 2).choose k + (n / 2).choose k) := splitCount_eq _ _ _ hk

/-- Writing `b + 1 - k` is essential for ordinary factorial arguments in ℕ. -/
theorem starExcess_eq (k b : ℕ) (hk : 3 ≤ k) (hb : k ≤ b + 1) :
    starExcess k b = (b - 2).factorial / (b + 1 - k).factorial := by
  unfold starExcess
  rw [Nat.descFactorial_eq_div (by omega : k - 3 ≤ b - 2)]
  rw [show b - 2 - (k - 3) = b + 1 - k by omega]

/-- Exact arithmetic for the two-edge star in the linear-surplus theorem. -/
theorem balancedStar_eq (k n : ℕ) (hk : 3 ≤ k) (hn : 2 * k - 1 ≤ n) :
    balancedSplit k n + starExcess k (n / 2) =
      ((k - 1).factorial / 2) * (((n + 1) / 2).choose k + (n / 2).choose k) +
      (n / 2 - 2).factorial / (n / 2 + 1 - k).factorial := by
  rw [balancedSplit_eq _ _ hk, starExcess_eq _ _ hk (by omega)]

theorem threshold_excess (k : ℕ) (hk : 3 ≤ k) :
    starExcess k ((2 * k - 1) / 2) = (k - 3).factorial := by
  unfold starExcess
  rw [show (2 * k - 1) / 2 - 2 = k - 3 by omega, Nat.descFactorial_self]

theorem threshold_counts (k : ℕ) (hk : 3 ≤ k) :
    let n := 2 * k - 1
    (balancedSplit k n, balancedSplit k n + starExcess k (n / 2)) =
      ((k - 1).factorial / 2, (k - 1).factorial / 2 + (k - 3).factorial) := by
  dsimp only
  rw [balancedSplit_eq _ _ hk, threshold_excess _ hk,
    show (2 * k - 1 + 1) / 2 = k by omega, Nat.choose_self,
    Nat.choose_eq_zero_of_lt (by omega : (2 * k - 1) / 2 < k)]
  simp

/-- With two disjoint red cut edges the k - 4 free internal vertices are
distributed between the cliques. The index is the number in the first clique. -/
def matchingExcess (k a b : ℕ) : ℕ :=
  ((List.range (k - 3)).map fun t =>
    (a - 2).descFactorial t * (b - 2).descFactorial (k - 4 - t)).sum

/-- The two witness values whose optimality the finite enumeration certifies. -/
def finiteCounts (k n : ℕ) : ℕ × ℕ :=
  let a := (n + 1) / 2
  let b := n / 2
  let base := balancedSplit k n
  (base, base + min (starExcess k b) (matchingExcess k a b))

theorem c5_k9  : finiteCounts 5 9  = (12, 14) := by decide
theorem c5_k10 : finiteCounts 5 10 = (24, 30) := by decide
theorem c5_k11 : finiteCounts 5 11 = (84, 90) := by decide
theorem c5_k12 : finiteCounts 5 12 = (144, 152) := by decide
theorem c5_k13 : finiteCounts 5 13 = (324, 333) := by decide
theorem c5_k14 : finiteCounts 5 14 = (504, 514) := by decide
theorem c5_k15 : finiteCounts 5 15 = (924, 935) := by decide
theorem c5_k16 : finiteCounts 5 16 = (1344, 1356) := by decide
theorem c5_k17 : finiteCounts 5 17 = (2184, 2197) := by decide
theorem c5_k18 : finiteCounts 5 18 = (3024, 3038) := by decide
theorem c7_k13 : finiteCounts 7 13 = (360, 384) := by decide
theorem c7_k14 : finiteCounts 7 14 = (720, 840) := by decide
theorem c7_k15 : finiteCounts 7 15 = (3240, 3360) := by decide
theorem c7_k16 : finiteCounts 7 16 = (5760, 6120) := by decide
theorem c9_k17 : finiteCounts 9 17 = (20160, 20880) := by decide
theorem c9_k18 : finiteCounts 9 18 = (40320, 45360) := by decide

#print axioms splitCount_eq
#print axioms balancedSplit_eq
#print axioms starExcess_eq
#print axioms balancedStar_eq
#print axioms threshold_excess
#print axioms threshold_counts
#print axioms c5_k9
#print axioms c5_k10
#print axioms c5_k11
#print axioms c5_k12
#print axioms c5_k13
#print axioms c5_k14
#print axioms c5_k15
#print axioms c5_k16
#print axioms c5_k17
#print axioms c5_k18
#print axioms c7_k13
#print axioms c7_k14
#print axioms c7_k15
#print axioms c7_k16
#print axioms c9_k17
#print axioms c9_k18

end OddCycleRamseyMultiplicity
