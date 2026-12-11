import OMAStatements.S_oeis_a262922
import Mathlib

/-!
Reduction oeis-a262922.R3 of A262922: a(1)=1; for n>1, a(n) = a(n-1) + n + 2 if a(n-1) and n are coprime, otherwise a(n) = a(n-1)/gcd(a(n-1),n).
Credit: @Takagi-Masao
Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

WHAT THIS SPLIT IS.  The two existing reductions of this problem (R1, R2) both
cut the problem the same way: every residue class grows, or some class is flat.
Both then have to exclude the flat (reset) branch, and that is where the work
stalled.  This reduction cuts the original statement differently, along the
arithmetic of the slopes rather than along the shape of the class ring.

Write s n = a (n+T) - a n for the increment of the affine tail.  The tail is
T-affine exactly when s is T-periodic, and the whole analysis of the problem
splits into two disjoint worlds:

* INTEGRAL SLOPES: every s n is a multiple of T.  Here the increments live in
  the finite set {0, T, 2T, ..., 6T}; the excursion is a word over seven slope
  levels, and the toolchain is exact integer arithmetic: the slope and value
  identities of the excursion, the exact gcd criterion, the D# classification
  and every exhaustive search that has been run on this problem.
* FRACTIONAL SLOPES: some s n is not a multiple of T.  Here the reduced
  denominator of s n / T is not one, it never decreases along a class
  excursion, and the toolchain is the l-adic one: the phase theorem, the
  valuation identities E2/Eprime, the period descent of the reset-free branch.

The split is orthogonal to the existing R1/R2 cut and to the reset-count split
of R2.H2.R2, and it does not mention the class ring at all: each hypothesis is a
statement about the sequence.  H1 is the reset-free branch, which is already
proved on main (R1.H1); it is restated here so that the case split is complete.

The proof of main only uses that the increments of a T-affine tail grow at most
like n (so a zero increment is a minimum, not a crossing), which is proved here
from the affine relation alone.
-/

namespace OMA.R_oeis_a262922_R3

open OMA.S_oeis_a262922

/-- A T-affine tail has non-negative increments: the increment sequence of an
affine tail cannot start below zero. -/
private theorem slope_nonneg {R u T N x : ℕ} (hT : 0 < T) (hx : N ≤ x)
    (htail : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) :
    sequence R u x ≤ sequence R u (x + T) := by
  have iter (k : ℕ) : (sequence R u (x + k * T) : ℤ) =
      sequence R u x + (k : ℤ) * ((sequence R u (x + T) : ℤ) - sequence R u x) := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k hk hk1 =>
      have he := htail (x + k * T) (by omega)
      rw [show x + k * T + T = x + (k + 1) * T by ring,
        show x + k * T + 2 * T = x + (k + 2) * T by ring] at he
      zify at he
      push_cast at hk1 ⊢
      linarith
  by_contra! hlt
  have hneg : (sequence R u (x + T) : ℤ) - sequence R u x ≤ -1 := by omega
  have hmul := mul_le_mul_of_nonneg_left hneg
    (show (0 : ℤ) ≤ (sequence R u x : ℤ) + 1 by positivity)
  have hk := iter (sequence R u x + 1)
  push_cast at hk
  have hpos : (0 : ℤ) ≤ sequence R u (x + (sequence R u x + 1) * T) := by positivity
  linarith

/-- The reset-free branch: no T-affine tail all of whose increments are
positive has an initial value with 4 <= R. -/
def H1 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∀ n ≥ N, sequence R u n < sequence R u (n + T)) → False

/-- The flat branch with integral slopes: a T-affine tail with a zero increment
in which every increment is a multiple of T has an initial value with 4 <= R. -/
def H2 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∀ n ≥ N, (T : ℤ) ∣ ((sequence R u (n + T) : ℤ) - (sequence R u n : ℤ))) → False

/-- The flat branch with fractional slopes: a T-affine tail with a zero
increment and some increment that is not a multiple of T has an initial value
with 4 <= R. -/
def H3 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∃ n ≥ N, ¬ (T : ℤ) ∣ ((sequence R u (n + T) : ℤ) - (sequence R u n : ℤ))) → False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262922.main := by
  intro h1 h2 h3 R u hR hu hqp
  obtain ⟨T, N, hT, htail⟩ := hqp
  have mono (n : ℕ) (hn : N ≤ n) : sequence R u n ≤ sequence R u (n + T) :=
    slope_nonneg hT hn htail
  by_cases hz : ∃ n, N ≤ n ∧ sequence R u (n + T) = sequence R u n
  · by_cases hint : ∀ n, N ≤ n →
        (T : ℤ) ∣ ((sequence R u (n + T) : ℤ) - (sequence R u n : ℤ))
    · exact h2 R u T N hR hu hT htail hz hint
    · push Not at hint
      exact h3 R u T N hR hu hT htail hz hint
  · push Not at hz
    exact h1 R u T N hR hu hT htail (fun n hn => by
      have hle := mono n hn
      have hne : sequence R u (n + T) ≠ sequence R u n := fun h => hz n hn h
      omega)

end OMA.R_oeis_a262922_R3
