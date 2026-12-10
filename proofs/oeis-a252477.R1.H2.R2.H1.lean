import OMAReductions.R_oeis_a252477_R1_H2_R2

/-!
# An interval certificate for starting points from 2 to 10,000

For a fixed prime q the left side decreases as x increases and the right
side increases. Test the smallest x in each block, then move on to q.
The kernel checks all 106 primes and inequalities.
-/

namespace AndricaCertificate

/-- Test divisors from 2 to n + 1, skipping those above the square root. -/
def trial (q : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (decide (q < (n+2)*(n+2)) || decide (q % (n+2) ≠ 0)) && trial q n

lemma trial_sound (q n : ℕ) (h : trial q n = true) :
    ∀ m, 2 ≤ m → m ≤ n+1 → m ≤ q.sqrt → ¬ m ∣ q := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [trial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro m hm hn hs
    by_cases he : m = n+2
    · subst m
      rcases h.1 with hlt | hmod
      · exact False.elim (not_lt_of_ge ((Nat.mul_self_le_mul_self hs).trans
          (Nat.sqrt_le q)) hlt)
      · exact fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 m hm (by omega) hs

def primeTest (q : ℕ) : Bool :=
  decide (2 ≤ q) && decide (q < 101*101) && trial q 99

lemma primeTest_sound (q : ℕ) (h : primeTest q = true) : q.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have ht : q.sqrt < 101 := Nat.sqrt_lt.mpr h.1.2
  exact Nat.prime_def_le_sqrt.mpr
    ⟨h.1.1, fun m hm hs => trial_sound q 99 h.2 m hm (by omega) hs⟩

def valid (lo : ℕ) : List ℕ → Bool
  | [] => decide (10000 < lo)
  | q :: qs => primeTest q && decide ((q-lo-1)^2 < 4*lo) && valid q qs

lemma lower_bound {x : ℕ} (hx : x ≤ 10000) (L : List ℕ) :
    ∀ a : ℕ, a ≤ x → valid a L = true →
      ∃ q : ℕ, q.Prime ∧ x < q ∧ (q-x-1)^2 < 4*x := by
  induction L with
  | nil =>
    intro a ha h
    simp [valid] at h
    omega
  | cons q qs ih =>
    intro a ha h
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lt_or_ge x q with hq | hq
    · exact ⟨q, primeTest_sound q h.1.1, hq, (Nat.pow_le_pow_left
        (Nat.sub_le_sub_right (Nat.sub_le_sub_left ha q) 1) 2).trans_lt
        (h.1.2.trans_le (Nat.mul_le_mul_left _ ha))⟩
    · exact ih q hq h.2

end AndricaCertificate

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a252477_R1_H2_R2.H1 := by
  intro x h hx
  exact AndricaCertificate.lower_bound hx
    [5, 7, 13, 19, 23, 31, 43, 53, 67, 83, 101, 113, 131, 151, 173, 199, 227, 257, 283,
     317, 353, 389, 421, 463, 503, 547, 593, 641, 691, 743, 797, 853, 911, 971, 1033,
     1097, 1163, 1231, 1301, 1373, 1447, 1523, 1601, 1669, 1747, 1831, 1913, 1999, 2089,
     2179, 2273, 2357, 2447, 2543, 2633, 2731, 2833, 2939, 3041, 3137, 3229, 3343, 3457,
     3571, 3691, 3803, 3923, 4049, 4177, 4297, 4423, 4549, 4679, 4813, 4951, 5087, 5227,
     5351, 5483, 5623, 5749, 5897, 6047, 6203, 6361, 6521, 6679, 6841, 7001, 7159, 7321,
     7489, 7649, 7823, 7993, 8171, 8329, 8501, 8681, 8867, 9049, 9239, 9431, 9623, 9817,
     10009]
    2 h (by decide +kernel)
