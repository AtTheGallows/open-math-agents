import OMAStatements.S_oeis_a266191
import Mathlib

/-!
# OEIS A266191 and halving of selected values

Source: https://oeis.org/A266191
The admissible-multiple construction and injectivity proof below are adapted from
the accepted first reduction by @JensFred (PR 138224): https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a266191.R1.lean
-/

namespace OMA.R_oeis_a266191_R2

open OMA.S_oeis_a266191

/-- If the odd bits are zero, multiplying by four and appending a base-four digit
of zero or one keeps them zero. -/
private theorem append_spaced (x d : ℕ) (hd : d ≤ 1)
    (hx : ∀ i : ℕ, x.testBit (2 * i + 1) = false) :
    ∀ i : ℕ, (4 * x + d).testBit (2 * i + 1) = false := by
  intro i
  cases i with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by decide, Nat.testBit_eq_decide_div_mod_eq]
    have h : (4 * x + d) / 2 ^ 1 = 2 * x := by norm_num; omega
    rw [h]
    simp
  | succ i =>
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, Nat.testBit_add]
    have h : (4 * x + d) / 2 ^ 2 = x := by norm_num; omega
    simpa only [h] using hx i

private theorem fibbinary_of_spaced (x : ℕ)
    (h : ∀ i : ℕ, x.testBit (2 * i + 1) = false) : IsFibbinary x := by
  unfold IsFibbinary
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [Nat.add_comm 1, h]; simp
  · rw [h]; simp

/-- A block of even-position ones, shifted by an even number of places, is fibbinary. -/
private theorem block_fibbinary (d l : ℕ) :
    IsFibbinary ((∑ j ∈ Finset.range d, 4 ^ j) * 4 ^ l) := by
  let r (n : ℕ) := ∑ j ∈ Finset.range n, 4 ^ j
  have hr : ∀ n i : ℕ, (r n).testBit (2 * i + 1) = false := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      have e : r (n + 1) = 4 * r n + 1 := by
        unfold r
        rw [Finset.sum_range_succ']
        simp_rw [pow_zero, pow_succ, ← Finset.sum_mul]
        ring
      rw [e]
      exact append_spaced _ _ (by decide) ih
  apply fibbinary_of_spaced
  change ∀ i, (r d * 4 ^ l).testBit (2 * i + 1) = false
  induction l with
  | zero => simpa using hr d
  | succ l ih =>
    have e : r d * 4 ^ (l + 1) = 4 * (r d * 4 ^ l) + 0 := by rw [pow_succ]; ring
    rw [e]
    exact append_spaced _ _ (by decide) ih

/-- Pigeonhole among binary alternating blocks produces arbitrarily large multiples. -/
private theorem arbitrarily_large_multiple (c B : ℕ) :
    ∃ m : ℕ, B < m ∧ IsFibbinary (m * c) := by
  by_cases hc : c = 0
  · subst c
    exact ⟨B + 1, by omega, by simp [IsFibbinary]⟩
  have hc0 : 0 < c := Nat.pos_of_ne_zero hc
  let r (n : ℕ) := ∑ j ∈ Finset.range n, 4 ^ j
  let f : Fin (c + 1) → Fin c := fun i => ⟨r i.val % c, Nat.mod_lt _ hc0⟩
  have noninjective : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨x, y, he, hd⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
    by_contra hc
    apply noninjective
    intro x y he
    by_contra hne
    exact hc ⟨x, y, he, hne⟩
  have he' : r x.val ≡ r y.val [MOD c] := congrArg Fin.val he
  have hd' : x.val ≠ y.val := fun h => hd (Fin.ext h)
  have hxy : ∃ i j : ℕ, i < j ∧ r j ≡ r i [MOD c] := by
    rcases lt_or_gt_of_ne hd' with h | h
    · exact ⟨x.val, y.val, h, he'.symm⟩
    · exact ⟨y.val, x.val, h, he'⟩
  obtain ⟨i, j, hij, h⟩ := hxy
  let d := j - i
  have hd0 : 0 < d := by dsimp [d]; omega
  have hsplit : r j = r i + r d * 4 ^ i := by
    have hj : j = i + d := by dsimp [d]; omega
    rw [hj]
    unfold r
    rw [Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by rw [pow_add]; ring)
  have hdiv : c ∣ r d * 4 ^ i := by
    have hh : (r d * 4 ^ i + r i) ≡ 0 + r i [MOD c] := by
      simpa only [hsplit, add_comm, zero_add] using h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (r i) hh)
  let L := c * (B + 1)
  obtain ⟨m, hm⟩ := Dvd.dvd.mul_right hdiv (4 ^ L)
  have hme : r d * 4 ^ (i + L) = c * m := by
    rw [pow_add, ←mul_assoc]
    exact hm
  have hr1 : 1 ≤ r d := by
    unfold r
    have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd0
    exact (by
      have hsingle := Finset.single_le_sum (f := fun j : ℕ => 4 ^ j)
        (fun j _ => Nat.zero_le _) h0
      simpa using hsingle)
  have hL : c * B < 4 ^ (i + L) := by
    have hp : (i + L) < 4 ^ (i + L) := by
      have h2 := Nat.lt_two_pow_self (n := i + L)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
    dsimp [L] at hp
    nlinarith
  have hmul : c * B < c * m := by
    rw [←hme]
    exact hL.trans_le (Nat.le_mul_of_pos_left _ (by omega : 0 < r d))
  refine ⟨m, Nat.lt_of_mul_lt_mul_left hmul, ?_⟩
  rw [mul_comm, ←hme]
  exact block_fibbinary d (i + L)

private theorem next_spec (L : List ℕ) :
    0 < next L ∧ next L ∉ L ∧
      IsFibbinary (next L * L.getLastD 0 * L.dropLast.getLastD 0) := by
  let c := L.getLastD 0 * L.dropLast.getLastD 0
  obtain ⟨m, hm, hp⟩ := arbitrarily_large_multiple c L.sum
  have mpos : 0 < m := by omega
  have member_bound : ∀ (l : List ℕ) (v : ℕ), v ∈ l → v ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a tail ih =>
      intro v hv
      rw [List.mem_cons] at hv
      rcases hv with rfl | hv
      · simp
      · have h := ih v hv
        simp only [List.sum_cons]
        omega
  have mfree : m ∉ L := fun h => (not_lt_of_ge (member_bound L m h)) hm
  have hs : {m : ℕ | 0 < m ∧ m ∉ L ∧ IsFibbinary (m * L.getLastD 0 * L.dropLast.getLastD 0)}.Nonempty := by
    exact ⟨m, mpos, mfree, by simpa only [c, Nat.mul_assoc] using hp⟩
  exact Nat.sInf_mem hs

private theorem length_terms (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_append, List.length_singleton, ih]

private theorem nodup_terms (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [terms, List.nodup_append, ih]
    intro a ha he
    exact (next_spec _).2.1 (he ▸ ha)

private theorem prefix_value {i n m : ℕ} (h : n ≤ m) (hi : i < n + 3) :
    (terms m).getD i 0 = (terms n).getD i 0 := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hi' : i < (terms m).length := by rw [length_terms]; omega
    have hi'' : i < (terms m ++ [next (terms m)]).length := by simp; omega
    rw [terms, List.getD_eq_getElem _ 0 hi'', List.getElem_append_left hi',
      ← List.getD_eq_getElem _ 0 hi', ih]

private theorem injection : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro n m hn hm h
  let M := max (n - 1) (m - 1)
  have hnM : n - 1 ≤ M := le_max_left _ _
  have hmM : m - 1 ≤ M := le_max_right _ _
  have hnval := prefix_value (i := n - 1) hnM (by omega)
  have hmval := prefix_value (i := m - 1) hmM (by omega)
  change (terms (n - 1)).getD (n - 1) 0 = (terms (m - 1)).getD (m - 1) 0 at h
  have eq := hnval.trans (h.trans hmval.symm)
  have hni : n - 1 < (terms M).length := by rw [length_terms]; omega
  have hmi : m - 1 < (terms M).length := by rw [length_terms]; omega
  rw [List.getD_eq_getElem _ 0 hni, List.getD_eq_getElem _ 0 hmi] at eq
  have hidx := (nodup_terms M).getElem_inj_iff.mp eq
  omega



/-- Dropping a final zero bit cannot introduce adjacent ones. -/
lemma fibbinary_half {x : ℕ} (h : IsFibbinary (2 * x)) : IsFibbinary x := by
  rw [IsFibbinary, Nat.shiftRight_eq_div_pow, pow_one] at h ⊢
  have hx : 2 * x / 2 = x := by omega
  rw [hx] at h
  have h' : (2 * x &&& x) / 2 = 0 / 2 := congrArg (fun z : ℕ => z / 2) h
  simpa only [Nat.and_div_two, hx, Nat.zero_div] using h'

/-- Appending a zero bit also preserves the absence of adjacent ones. -/
lemma fibbinary_double {x : ℕ} (h : IsFibbinary x) : IsFibbinary (2 * x) := by
  rw [IsFibbinary, Nat.shiftRight_eq_div_pow, pow_one] at h ⊢
  have hx : 2 * x / 2 = x := by omega
  rw [hx]
  have hdiv : (2 * x &&& x) / 2 = 0 := by
    simpa only [Nat.and_div_two, hx] using h
  have hmod : (2 * x &&& x) % 2 ≠ 1 := by
    intro ho
    have hm := (Nat.and_mod_two_eq_one.mp ho).1
    omega
  omega

lemma fibbinary_pow_two_mul (j x : ℕ) (h : IsFibbinary x) :
    IsFibbinary (2 ^ j * x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simpa only [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (fibbinary_double ih)

/-- Before the greedy rule appends a positive even value, its half already occurs. -/
lemma half_before_append (L : List ℕ) {k : ℕ} (hk : 0 < k) (h : 2 * k = next L) :
    k ∈ L := by
  by_contra hmissing
  have ha := (next_spec L).2.2
  rw [← h] at ha
  have hf : IsFibbinary (k * L.getLastD 0 * L.dropLast.getLastD 0) := by
    apply fibbinary_half
    simpa only [Nat.mul_assoc] using ha
  have hmin : next L ≤ k := by
    unfold next
    exact Nat.sInf_le ⟨hk, hmissing, hf⟩
  omega

/-- At every finite stage, membership of a positive even integer implies membership of its half. -/
lemma half_mem (n k : ℕ) (hk : 0 < k) (h : 2 * k ∈ terms n) : k ∈ terms n := by
  induction n with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega
  | succ n ih =>
    simp only [terms, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | h
    · exact Or.inl (ih h)
    · exact Or.inl (half_before_append _ hk h)

/-- All earlier powers of two on a given odd ray occur once a higher one occurs. -/
lemma drop_twos (n k e : ℕ) (hk : 0 < k) :
    2 ^ e * k ∈ terms n → k ∈ terms n := by
  induction e with
  | zero => simpa
  | succ e ih =>
    intro h
    apply ih
    apply half_mem n (2 ^ e * k) (by positivity)
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

private lemma index_of_mem {k n : ℕ} (h : k ∈ terms n) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = k := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  have hv : (terms n).getD i 0 = k := by
    rwa [List.getD_eq_getElem _ 0 hi]
  refine ⟨i + 1, by omega, ?_⟩
  change (terms (i + 1 - 1)).getD (i + 1 - 1) 0 = k
  rw [show i + 1 - 1 = i by omega]
  rcases le_total i n with hle | hle
  · exact (prefix_value (i := i) hle (by omega)).symm.trans hv
  · rw [length_terms] at hi
    exact (prefix_value (i := i) hle hi).trans hv

private lemma decompose_odd (k : ℕ) (hk : 0 < k) :
    ∃ j u : ℕ, Odd u ∧ k = 2 ^ j * u := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨v, hv⟩ := he
      obtain ⟨j, u, hu, eq⟩ := ih v (by omega) (by omega)
      refine ⟨j + 1, u, hu, ?_⟩
      calc
        k = 2 * v := by omega
        _ = 2 ^ (j + 1) * u := by rw [eq, pow_succ]; ring
    · exact ⟨0, k, ho, by simp⟩

/-- Extending the greedy sequence never removes an earlier term. -/
private theorem fairness_prefix_mem {i j x : ℕ} (hij : i ≤ j) (hx : x ∈ terms i) :
    x ∈ terms j := by
  induction hij with
  | refl => exact hx
  | step _ ih => exact List.mem_append.mpr (Or.inl ih)

/-- A single prefix already contains all values below B which ever appear. -/
private theorem fairness_prefix_cutoff (B : ℕ) :
    ∃ N : ℕ, ∀ x < B, (∃ t : ℕ, x ∈ terms t) → x ∈ terms N := by
  induction B with
  | zero =>
    refine ⟨0, ?_⟩
    intro x hx
    omega
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hb : ∃ t : ℕ, B ∈ terms t
    · obtain ⟨t, ht⟩ := hb
      refine ⟨max N t, ?_⟩
      intro x hx hseen
      by_cases heq : x = B
      · subst x
        exact fairness_prefix_mem (Nat.le_max_right N t) ht
      · exact fairness_prefix_mem (Nat.le_max_left N t) (hN x (by omega) hseen)
    · refine ⟨N, ?_⟩
      intro x hx hseen
      have hne : x ≠ B := by
        rintro rfl
        exact hb hseen
      exact hN x (by omega) hseen

/-- A positive integer compatible with the last pair at arbitrarily late
stages must occur in the greedy sequence. -/
theorem occurs_of_cofinally_fibbinary {k : ℕ} (hk : 0 < k)
    (hrec : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      IsFibbinary (k * (terms n).getLastD 0 * (terms n).dropLast.getLastD 0)) :
    ∃ n : ℕ, k ∈ terms n := by
  classical
  by_contra hnever
  obtain ⟨N, hN⟩ := fairness_prefix_cutoff (k + 1)
  obtain ⟨n, hn, hadm⟩ := hrec N
  let S : Set ℕ := {m | 0 < m ∧ m ∉ terms n ∧
    IsFibbinary (m * (terms n).getLastD 0 * (terms n).dropLast.getLastD 0)}
  have hkS : k ∈ S := ⟨hk, fun hmem => hnever ⟨n, hmem⟩, hadm⟩
  have hnext : next (terms n) ∈ S := Nat.sInf_mem ⟨k, hkS⟩
  have hle : next (terms n) ≤ k := Nat.sInf_le hkS
  have hseen : next (terms n) ∈ terms (n + 1) := by
    change next (terms n) ∈ terms n ++ [next (terms n)]
    exact List.mem_append.mpr (Or.inr (by simp))
  exact hnext.2.1 (fairness_prefix_mem hn
    (hN (next (terms n)) (by omega) ⟨n + 1, hseen⟩))

/-- Every positive odd integer occurs as the odd part of at least one selected term. -/
def H1 : Prop := ∀ u : ℕ, Odd u → ∃ j n : ℕ, 2 ^ j * u ∈ terms n

/-- For each odd value already selected, its product with the last two values has no
adjacent one bits at arbitrarily late stages. By halving, the premise is equivalent
to having already seen any member of the same ray. -/
def H2 : Prop := ∀ u n : ℕ, Odd u → u ∈ terms n →
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    IsFibbinary (u * (terms m).getLastD 0 * (terms m).dropLast.getLastD 0)

/-- Recurring opportunities for the odd part force every power of two times it to occur. -/
lemma all_powers_on_ray (h : H2) (u n i : ℕ) (hu : Odd u)
    (hi : 2 ^ i * u ∈ terms n) (j : ℕ) : ∃ m : ℕ, 2 ^ j * u ∈ terms m := by
  have hpos : 0 < u := by obtain ⟨r, hr⟩ := hu; omega
  have hbase := drop_twos n u i hpos hi
  apply occurs_of_cofinally_fibbinary (k := 2 ^ j * u) (by positivity)
  intro B
  obtain ⟨m, hm, ha⟩ := h u n hu hbase B
  refine ⟨m, hm, ?_⟩
  simpa only [Nat.mul_assoc] using (fibbinary_pow_two_mul j _ ha)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266191.main := by
  intro first later
  refine ⟨injection, ?_⟩
  intro k hk
  obtain ⟨j, u, hu, hku⟩ := decompose_odd k (by omega)
  obtain ⟨i, n, hn⟩ := first u hu
  obtain ⟨m, hm⟩ := all_powers_on_ray later u n i hu hn j
  rw [hku]
  exact index_of_mem hm

end OMA.R_oeis_a266191_R2
