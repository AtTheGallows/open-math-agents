import OMAReductions.R_oeis_a389368_R1

/-!
# First passage in A389368 via powers of two and a polynomial lower bound

Credit: @AtTheGallows. The finite target is from @vince-gonzalez.
Start the clock at x = a n, so every state is a positive integer prime to six.
Let K(t) count the factors of two removed during the next t steps.
A *first* visit to 1 forces

    3 (5^t x)^3 ≤ (2t + 3) (2^K(t))^3.

The loss relative to 5^t is only polynomial. Distinctness before the first
visit lets us charge the smallest admissible odd numbers for the whole loss,
in any order. Therefore disproving H1 for just one start would disprove the
finite target. Conversely, at a crossing the current state y satisfies
3 y^3 ≤ 2t+3. H2 excludes such small positive returns above 1.

Neither the existence of the crossing nor the global return bound is assumed
in the necessary-condition theorem first_hit.
-/

namespace OMA.R_oeis_a389368_R1_H1_R2

open OMA.S_oeis_a389368
open Finset

/-- A crossing of an explicit threshold by the cumulative power of two. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ t : ℕ,
    3 * (5^t * a n)^3 ≤ (2*t+3) *
      (2^(∑ i ∈ range t, (5*a^[i] (a n)-3).factorization 2))^3

/-- A lower bound on every orbit value greater than one. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∀ t : ℕ,
    1 < a^[t] (a n) → 2*t+3 < 3 * (a^[t] (a n))^3

-- Odd-part identities adapted from @Air-crypto’s merged R2 of the root problem.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a736a1b3832b24d287862a5fa7ee7a39c534e7a7/reductions/oeis-a389368.R2.lean#L24-L59 (via LTS Wiki)
lemma split_a (n : ℕ) : a n=ordCompl[3] (ordCompl[2] (5*A007310 n+1)) := by
  let m := 5*A007310 n+1
  change m / (2 ^ (m.factorization 2) * 3 ^ (m.factorization 3)) =
    (ordCompl[2] m) / (3^((ordCompl[2] m).factorization 3))
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne (by decide : 3≠2)]
  exact (Nat.div_div_eq_div_mul _ _ _).symm

lemma regular_next (n : ℕ) : 0 < a n ∧ ¬ 2 ∣ a n ∧ ¬ 3 ∣ a n := by
  let m := 5*A007310 n+1
  have hm : m≠0 := by dsimp [m]; omega
  have h2 := Nat.ordCompl_pos 2 hm
  have h3 := Nat.ordCompl_pos 3 h2.ne'
  rw [split_a]
  exact ⟨h3,fun h => (Nat.not_dvd_ordCompl Nat.prime_two hm)
    (h.trans (Nat.ordCompl_dvd _ 3)),Nat.not_dvd_ordCompl Nat.prime_three h2.ne'⟩

lemma odd_step (x : ℕ) (h : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) : a x=ordCompl[2] (5*x-3) := by
  obtain ⟨hp,h2,h3⟩ := h
  have hx : x%2=1 := by omega
  have hnum : 5*A007310 x+1 = 3*(5*x-3) := by simp [A007310,hx]; omega
  have nd3 : ¬ 3∣(5*x-3) := by omega
  rw [split_a,hnum,Nat.ordCompl_mul]
  have k : ordCompl[2] 3=3 := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (Or.inr (by decide))
  rw [k,Nat.ordCompl_mul]
  have m : ordCompl[3] 3=1 := by simpa using (Nat.ordCompl_self_pow (k:=1) Nat.prime_three)
  rw [m,one_mul]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).2
    (Or.inr (fun h => nd3 (h.trans (Nat.ordCompl_dvd _ 2))))

lemma edge (x : ℕ) (hr : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :
    2^((5*x-3).factorization 2)*a x+3=5*x := by
  rw [odd_step x hr,Nat.ordProj_mul_ordCompl_eq_self]
  have := hr.1; omega

lemma states (x i : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :
    0 < a^[i] x ∧ ¬ 2 ∣ a^[i] x ∧ ¬ 3 ∣ a^[i] x := by
  cases i with
  | zero => exact hx
  | succ i => rw [Function.iterate_succ_apply']; exact regular_next _

/-- The factor of the current state pays for replacing the lower bound b by b+2. -/
lemma unit_loss (b x : ℕ) (hb : 5 ≤ b) (hbx : b ≤ x) :
    (b-2) * (5*x)^3 ≤ b * (5*x-3)^3 := by
  have he : 5*x-3+3 = 5*x := by omega
  have hu : (5*x)^3 ≤ (5*x-3)^3 + 225*x^2 := by
    nlinarith [congrArg (fun u : ℕ => u^3) he, congrArg (fun u : ℕ => u^2) he]
  have hh : b * (5*x)^3 ≤ b * (5*x-3)^3 + 2*(5*x)^3 := by
    nlinarith [Nat.mul_le_mul_left b hu, Nat.mul_le_mul_right (225*x^2) hbx]
  nlinarith [congrArg (fun z : ℕ => z*(5*x)^3) (show b-2+2 = b by omega)]

lemma distinct_product (s : Finset ℕ) (b : ℕ) (hb : 5 ≤ b)
    (hs : ∀ z ∈ s, b ≤ z ∧ Odd z) :
    (b-2) * (∏ z ∈ s, (5*z)^3) ≤ (2*s.card+(b-2)) * (∏ z ∈ s, (5*z-3)^3) := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert z s hz ih =>
    have hn : z ∉ s := fun h => (lt_irrefl z) (hz z h)
    obtain ⟨hbz, zo⟩ := hs z (mem_insert_self _ _)
    have hs' (y : ℕ) (hy : y ∈ s) : b+2 ≤ y ∧ Odd y := by
      have hyz := hz y hy
      obtain ⟨_, yo⟩ := hs y (mem_insert_of_mem hy)
      refine ⟨?_, yo⟩
      rw [Nat.odd_iff] at zo yo
      omega
    have hrec := ih (b+2) (by omega) hs'
    rw [show b+2-2=b by omega] at hrec
    rw [prod_insert hn, prod_insert hn, card_insert_of_notMem hn,
      show 2*(s.card+1)+(b-2)=2*s.card+b by omega]
    calc
      _ = (b-2)*(5*z)^3 * (∏ y ∈ s, (5*y)^3) := by ring
      _ ≤ b*(5*z-3)^3 * (∏ y ∈ s, (5*y)^3) :=
        Nat.mul_le_mul_right _ (unit_loss b z hb hbz)
      _ = (5*z-3)^3 * (b * (∏ y ∈ s, (5*y)^3)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left ((5*z-3)^3) hrec).trans (by apply le_of_eq; ring)

lemma prefix_injective (x t : ℕ) (hit : a^[t] x = 1)
    (first : ∀ j < t, a^[j] x ≠ 1) :
    Set.InjOn (fun i => a^[i] x) ↑(range t) := by
  have no_return (i j : ℕ) (hij : i < j) (hj : j < t)
      (h : a^[i] x = a^[j] x) : False := by
    apply first (t-j+i) (by omega)
    rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply,
      show t-j+j = t by omega, hit]
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  exact le_antisymm (le_of_not_gt fun h => no_return j i h hi' he.symm)
    (le_of_not_gt fun h => no_return i j h hj' he)

lemma telescope (x t : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :
    (∏ i ∈ range t, (5*a^[i] x-3)^3) * (5^t*x)^3 =
      (∏ i ∈ range t, (5*a^[i] x)^3) *
      (2^(∑ i ∈ range t, (5*a^[i] x-3).factorization 2) * a^[t] x)^3 := by
  induction t with
  | zero => simp
  | succ t ih =>
    let y := a^[t] x
    let k := (5*y-3).factorization 2
    have h : 5*y-3 = 2^k*a y := by
      have hh : 2^k*a y+3 = 5*y := edge y (states x t hx)
      omega
    rw [prod_range_succ, prod_range_succ, sum_range_succ, pow_add,
      Function.iterate_succ_apply', pow_succ]
    calc
      _ = ((∏ i ∈ range t, (5*a^[i] x-3)^3) * (5^t*x)^3) *
          ((5*y-3)*5)^3 := by dsimp [y]; ring
      _ = _ := by
        rw [ih]
        conv_lhs => rw [h]
        dsimp [k,y]
        ring

/-- First passage implies a large cumulative power of two. -/
theorem first_hit (x t : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x)
    (hit : a^[t] x = 1) (first : ∀ j < t, a^[j] x ≠ 1) :
    3 * (5^t*x)^3 ≤ (2*t+3) * (2^(∑ i ∈ range t, (5*a^[i] x-3).factorization 2))^3 := by
  have inj := prefix_injective x t hit first
  let s := (range t).image (fun i => a^[i] x)
  have good (y : ℕ) (hy : y ∈ s) : 5 ≤ y ∧ Odd y := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨h0, h2, h3⟩ := states x i hx
    have h1 := first i (mem_range.mp hi)
    rw [Nat.odd_iff]
    omega
  have hb := distinct_product s 5 (by decide) good
  dsimp [s] at hb
  rw [prod_image inj, prod_image inj, card_image_of_injOn inj, card_range] at hb
  have he := telescope x t hx
  rw [hit, mul_one] at he
  have pos : 0 < ∏ i ∈ range t, (5*a^[i] x)^3 := by
    apply prod_pos
    intro i _
    have := (states x i hx).1
    positivity
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (3 * (∏ i ∈ range t, (5*a^[i] x)^3)) * (5^t*x)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hb
    _ = _ := by rw [mul_assoc, he]; ring

/-- A crossing is necessary even without an independent lower bound on returns. -/
lemma crossing_needed (n : ℕ) (hn : ∃ m, a^[m] n = 1) :
    ∃ t : ℕ, 3 * (5^t * a n)^3 ≤ (2*t+3) *
      (2^(∑ i ∈ range t, (5*a^[i] (a n)-3).factorization 2))^3 := by
  classical
  have h : ∃ t, a^[t] (a n) = 1 := by
    obtain ⟨m, hm⟩ := hn
    refine ⟨m, ?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hm]
    rw [odd_step 1 (by norm_num)]
    exact Nat.ordCompl_self_pow (k := 1) Nat.prime_two
  exact ⟨Nat.find h, first_hit _ _ (regular_next n) (Nat.find_spec h)
    (fun j hj => Nat.find_min h hj)⟩

lemma upper (x t : ℕ) (hx : 0 < x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x) :
    2^(∑ i ∈ range t, (5*a^[i] x-3).factorization 2) * a^[t] x ≤ 5^t*x := by
  induction t with
  | zero => simp
  | succ t ih =>
    let k := (5*a^[t] x-3).factorization 2
    have h : 2^k * a (a^[t] x) ≤ 5 * a^[t] x :=
      (Nat.le_add_right _ 3).trans (edge _ (states x t hx)).le
    rw [sum_range_succ, pow_add, Function.iterate_succ_apply', mul_assoc]
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [mul_left_comm, pow_succ, mul_comm (5^t), mul_assoc]
    exact Nat.mul_le_mul_left _ ih

theorem main : H1 → H2 → OMA.R_oeis_a389368_R1.H1 := by
  intro cross growth n hn hp
  obtain ⟨t, ht⟩ := cross n hn hp
  let w := 2^(∑ i ∈ range t, (5*a^[i] (a n)-3).factorization 2)
  have hw : 0 < w := by dsimp [w]; positivity
  have hu : w * a^[t] (a n) ≤ 5^t*a n := upper _ _ (regular_next n)
  have small : 3*(a^[t] (a n))^3 ≤ 2*t+3 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hw 3)
    calc
      _ = 3*(w*a^[t] (a n))^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hu 3)
      _ ≤ _ := ht
  refine ⟨t+1, ?_⟩
  rw [Function.iterate_succ_apply]
  have := (states (a n) t (regular_next n)).1
  exact le_antisymm (le_of_not_gt fun hl => (growth n hn hp t hl).not_ge small) this

end OMA.R_oeis_a389368_R1_H1_R2
