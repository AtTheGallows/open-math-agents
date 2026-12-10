import OMAReductions.R_oeis_a252477_R1

/-!
# Andrica via record prime gaps containing a full Oppermann half-interval

Credit: @AtTheGallows. The parent reduction is by @gitprivclaude.
The record-gap test follows the maximal-gap principle of M. Visser, arXiv:1812.02762.
Compare the full Oppermann hypotheses in reductions/Andrica.andrica_conjecture.R1.lean.

The finite part can be checked with 106 prime witnesses. Beyond it, test only
strict record gaps containing a whole open interval between a square and an
adjacent pronic number. No hypothesis asserts that each half contains a prime.
-/

namespace OMA.R_oeis_a252477_R1_H2_R2

/-- A finite covering certificate. One prime can witness many starting points. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → x ≤ 10000 → ∃ r : ℕ, r.Prime ∧ x < r ∧ (r - x - 1)^2 < 4*x

/-- Only consecutive primes that set a strict gap record and enclose a full
half-interval adjacent to the next square require a new inequality. -/
def H2 : Prop :=
  ∀ p q : ℕ, 10000 < p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    (∀ a b : ℕ, a.Prime → b.Prime → a < b →
      (∀ r : ℕ, r.Prime → a < r → b ≤ r) → a < p → b - a < q - p) →
    (∃ k : ℕ, k^2 ≤ p ∧ p < (k+1)^2 ∧
      ((p ≤ k*(k+1) ∧ (k+1)^2 ≤ q) ∨ (k*(k+1) < p ∧ (k+1)*(k+2) ≤ q))) →
    (q - p - 1)^2 < 4*p

/-- A large gap violating the integer bound must straddle a full half-interval.
If neither half fits, the gap is at most twice the integer square root. -/
lemma half_interval (p q : ℕ) (hp : 10000 < p) (bad : ¬ (q-p-1)^2 < 4*p) :
    ∃ k : ℕ, k^2 ≤ p ∧ p < (k+1)^2 ∧
      ((p ≤ k*(k+1) ∧ (k+1)^2 ≤ q) ∨ (k*(k+1) < p ∧ (k+1)*(k+2) ≤ q)) := by
  let k := p.sqrt
  have lo : k^2 ≤ p := by simpa only [pow_two] using Nat.sqrt_le p
  have hi : p < (k+1)^2 := by simpa only [pow_two] using Nat.lt_succ_sqrt p
  have big : 2*k < q-p := by
    by_contra! h
    have pos : 0 < k := by nlinarith
    have lt : q-p-1 < 2*k := by omega
    exact bad ((Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)).trans_le (by nlinarith))
  refine ⟨k, lo, hi, ?_⟩
  rcases le_or_gt p (k*(k+1)) with h | h
  · exact Or.inl ⟨h, by nlinarith [show p + 2*k < q by omega]⟩
  · exact Or.inr ⟨h, by nlinarith [show p + 2*k < q by omega]⟩

/-- Take the least starting prime of any consecutive gap at least as long
as the one under consideration. It sets a strict record even in case of ties. -/
lemma all_gaps (cover : H1) (records : H2) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hnext : ∀ r : ℕ, r.Prime → p < r → q ≤ r) : (q-p-1)^2 < 4*p := by
  classical
  let P (a : ℕ) := a.Prime ∧ ∃ b : ℕ, b.Prime ∧ a < b ∧
    (∀ r : ℕ, r.Prime → a < r → b ≤ r) ∧ q-p ≤ b-a
  have start : P p := ⟨hp, q, hq, hpq, hnext, le_rfl⟩
  have hex : ∃ a, P a := ⟨p, start⟩
  let x := Nat.find hex
  have hxp : x ≤ p := Nat.find_min' hex start
  obtain ⟨hx, y, hy, hxy, hmin, hgap⟩ := (show P x from Nat.find_spec hex)
  have hbound : (y-x-1)^2 < 4*x := by
    rcases le_or_gt x 10000 with small | large
    · obtain ⟨r, hr, hxr, hsq⟩ := cover x hx.two_le small
      exact lt_of_le_of_lt (Nat.pow_le_pow_left
        (Nat.sub_le_sub_right (Nat.sub_le_sub_right (hmin r hr hxr) x) 1) 2) hsq
    by_contra h
    apply h
    apply records x y large hx hy hxy hmin _ (half_interval x y large h)
    intro a b ha hb hab hleast hax
    by_contra! hge
    exact Nat.find_min hex hax ⟨ha, b, hb, hab, hleast, hgap.trans hge⟩
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le_sub_right hgap 1) 2)
    (hbound.trans_le (Nat.mul_le_mul_left 4 hxp))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cfa750bce968b6cda228a86a84b8e414d77839a1/proofs/oeis-a402276.R1.H2.lean#L6-L18 (via LTS Wiki)
lemma oma402276_next {n q : ℕ} (hq : q.Prime) (h : Nat.nth Nat.Prime n < q) :
    Nat.nth Nat.Prime (n + 1) ≤ q := by
  have hinf := Nat.infinite_setOfPred_prime
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have : n + 1 ≤ Nat.count Nat.Prime q := by
    by_contra hlt
    push Not at hlt
    have : Nat.nth Nat.Prime (Nat.count Nat.Prime q) ≤ Nat.nth Nat.Prime n :=
      (Nat.nth_le_nth hinf).mpr (by omega)
    omega
  calc Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
        (Nat.nth_le_nth hinf).mpr this
    _ = q := hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cfa750bce968b6cda228a86a84b8e414d77839a1/reductions/Andrica.andrica_conjecture.ferreira_large_n.R3.lean#L81-L99 (via LTS Wiki)
theorem sqrt_gap_iff_sq_gap (p q : ℕ) (hpq : p < q) :
    Real.sqrt q - Real.sqrt p < 1 ↔ (q - p - 1) ^ 2 < 4 * p := by
  let g := q - p - 1
  have hsum : q = p + g + 1 := by dsimp [g]; omega
  have hsumR : (q : ℝ) = (p : ℝ) + (g : ℝ) + 1 := by exact_mod_cast hsum
  have hs := Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
  change _ ↔ g ^ 2 < 4 * p
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  have hg : (0 : ℝ) ≤ (g : ℝ) / 2 := by positivity
  constructor
  · intro h
    have hhalf : (g : ℝ) / 2 < Real.sqrt p := by nlinarith
    have hsq := (Real.lt_sqrt hg).1 hhalf
    have hreal : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by nlinarith
    exact_mod_cast hreal
  · intro h
    have hreal : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast h
    have hhalf := (Real.lt_sqrt (y := (p : ℝ)) hg).2 (by nlinarith)
    nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a252477_R1.H2 := by
  intro cover records n hn
  have hs : n = n - 1 + 1 := by omega
  change Real.sqrt (Nat.nth Nat.Prime n) - Real.sqrt (Nat.nth Nat.Prime (n-1)) < 1
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show n-1 < n by omega)
  apply (sqrt_gap_iff_sq_gap _ _ hlt).mpr
  refine all_gaps cover records _ _ (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) hlt ?_
  intro r hr hpr
  simpa only [← hs] using oma402276_next hr hpr

end OMA.R_oeis_a252477_R1_H2_R2
