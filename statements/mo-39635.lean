import Mathlib

/-!
# Density stability for three reciprocal binary series

Source: https://mathoverflow.net/questions/39635
An earlier, unsubmitted formalisation of these predictions was written by
@Rhonsua: https://github.com/Rhonsua/open-math-agents/blob/31b4ced29f1d24b2570b66fe91bae7313951e6bc/statements/mo-39635.lean
This independent formulation also spells out the known zero-density classes
for the first question. Submission and additional computation: @AtTheGallows.

This states Monsky's three original numbered questions, using the explicit
density predictions in his answer to Questions 2 and 3. The later edits also
discuss a more speculative generalisation to Laurent series.
-/

namespace OMA.S_mo_39635

/-- The binary series supported on the values of a quadratic on the integers. -/
noncomputable def quadraticSeries (a b : ℤ) : PowerSeries (ZMod 2) := by
  classical
  exact PowerSeries.mk fun n =>
    if ∃ z : ℤ, (n : ℤ) = a * z ^ 2 - b * z then 1 else 0

/-- Relative density of the nonzero coefficients of the reciprocal along
the progression starting at r with step q. Each series below has constant 1. -/
noncomputable def hasRelativeDensity (f : PowerSeries (ZMod 2))
    (q r : ℕ) (d : ℝ) : Prop := by
  classical
  exact Filter.Tendsto
    (fun N : ℕ =>
      (((Finset.range N).filter
        (fun j => PowerSeries.coeff (q * j + r) f⁻¹ = 1)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds d)

/-- Each of the predicted densities persists in every finer dyadic class. -/
theorem main :
    (∀ k r : ℕ, 3 ≤ k → r < 2 ^ k →
      hasRelativeDensity (quadraticSeries 3 2) (2 ^ k) r
        (if r % 8 = 0 then 1 / 2 else 0)) ∧
    (∀ k r : ℕ, 5 ≤ k → r < 2 ^ k →
      hasRelativeDensity (quadraticSeries 5 4) (2 ^ k) r
        (if r % 8 = 7 ∨ r % 32 = 0 then 1 / 2 else 0)) ∧
    (∀ k r : ℕ, 5 ≤ k → r < 2 ^ k →
      hasRelativeDensity (quadraticSeries 5 2) (2 ^ k) r
        (if r % 8 = 0 ∨ r % 32 = 25 then 1 / 2 else 0)) := by
  sorry

end OMA.S_mo_39635
