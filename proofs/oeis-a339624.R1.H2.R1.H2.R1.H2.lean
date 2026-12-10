import OMAReductions.R_oeis_a339624_R1_H2_R1_H2_R1

-- Step oeis-a339624.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a339624.R1.H2.R1.H2.R1
-- Credit: @AtTheGallows
-- uses note #2256242 (the index offsets and numerical check by @sashaMSU)

/-!
# A finite range of Simmons' conjecture

Use a structurally recursive digit list with a verified length bound. It agrees
with the decimal expansion even for numbers with internal or final zeroes.
Test the complete list against its reverse for every pair of indices.
-/
open OMA.S_oeis_a339624
namespace DecimalPower

def decimal : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, x => if x = 0 then [] else x % 10 :: decimal k (x / 10)

lemma digits_eq (k x : ℕ) (hx : x < 10^k) : decimal k x = Nat.digits 10 x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, decimal]
  | succ k ih =>
    by_cases h : x = 0
    · simp [h, decimal]
    rw [decimal, if_neg h, Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h)]
    rw [ih]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa [pow_succ] using hx)

def check (x : ℕ) : Bool :=
  decide (x < 10^65) && decide ((decimal 65 x).reverse ≠ decimal 65 x)

lemma sound {x : ℕ} (h : check x = true) : ¬ Pal x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [digits_eq 65 x h.1] at h
  exact h.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma rectangle : ∀ i : Fin 15, ∀ j : Fin 20,
    check ((26 + i.val) ^ (21 + j.val)) = true := by decide +kernel

end DecimalPower

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H2_R1.H2 := by
  intro n k h1 h2 h3 h4
  have hc := DecimalPower.rectangle ⟨n-26, by omega⟩ ⟨k-21, by omega⟩
  dsimp only at hc
  rw [show 26 + (n-26) = n by omega, show 21 + (k-21) = k by omega] at hc
  exact DecimalPower.sound hc
