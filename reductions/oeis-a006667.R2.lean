import OMAStatements.S_oeis_a006667

/-!
# A two-sided reduction for the A006667 fixed-point conjecture
Credit: @AtTheGallows

Hasler asks whether a first arrival at 1 can use exactly n odd steps.
We certify all starts 1..512 and reduce the rest to two reachability
questions. The first is finite. The infinite question compares paths
from different starts, without counting odd steps and without a first-hit
condition. It does not require nonterminating orbits to descend.

The mechanism is a least violation of a stronger strict bound above
512. For every i up to n, its state at i must avoid the entire forward
orbit of every smaller m with 2*m+i ≤ 2*n. Short forward and inverse
paths then leave just 20 residues out of 288.
-/

namespace OMA.R_oeis_a006667_R2
open OMA.S_oeis_a006667 Finset Function
-- A finite forward descent, evaluated only on the surviving residues.
def H1 : Prop :=
  ∀ n : ℕ, 512 < n → n < 1179648 →
    (n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31) →
    n%3 ≠ 2 → n%9 ≠ 4 →
    ∃ i, 0 < i ∧ i ≤ 512 ∧ 2*T^[i] n ≤ n

/-- A reachability test. A short path from n must intersect some orbit
from a cheaper input m if n belongs to the inverse tree of 1.
The smaller input may need arbitrarily many steps. -/
def H2 : Prop :=
  ∀ n : ℕ, 1179648 ≤ n →
    (n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31) →
    n%3 ≠ 2 → n%9 ≠ 4 →
    (∃ k, T^[k] (T^[n] n) = 1) →
    ∃ i ≤ n, ∃ m, 0 < m ∧ m < n ∧ 2*m+i ≤ 2*n ∧ ∃ j, T^[i] n = T^[j] m

lemma tripl_add (n i j : ℕ) :
    tripl n (i+j) = tripl n i + tripl (T^[i] n) j := by
  induction j with
  | zero => simp [tripl]
  | succ j ih =>
    have step (m k : ℕ) : tripl m (k+1) = tripl m k + (T^[k] m)%2 := by
      rcases Nat.mod_two_eq_zero_or_one (T^[k] m) with h | h <;>
        simp [tripl,range_add_one,filter_insert,h]
    rw [← Nat.add_assoc,step,step,ih, Nat.add_assoc, Nat.add_comm i j, iterate_add_apply]

lemma tripl_head (n s : ℕ) : tripl n (s+1) = n%2 + tripl (T n) s := by
  rw [Nat.add_comm,tripl_add]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [tripl,filter_singleton,h]

lemma run_count (fuel n s : ℕ)
    (hit : T^[s] n = 1) (first : ∀ i < s, T^[i] n ≠ 1) :
    let update := fun (p : ℕ → ℕ) (x : ℕ) => if x = 1 then 0 else x%2 + p (T x)
    let c := update^[fuel] (fun _ => 1000) n
    c < 1000 → tripl n s = c := by
  dsimp only
  induction fuel generalizing n s with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    cases s with
    | zero =>
      change n = 1 at hit
      simp [hit,tripl]
    | succ s =>
      have hn : n ≠ 1 := first 0 (Nat.zero_lt_succ _)
      rw [if_neg hn,tripl_head]
      intro hc
      congr 1
      apply ih
      · rw [← iterate_succ_apply]
        exact hit
      · intro i hi
        rw [← iterate_succ_apply]
        exact first (i+1) (by omega)
      · exact lt_of_le_of_lt (Nat.le_add_left _ _) hc

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma base_table :
    let update := fun (p : ℕ → ℕ) (x : ℕ) => if x = 1 then 0 else x%2 + p (T x)
    ∀ r : Fin 512, let n := r.val+1
                    let c := update^[150] (fun _ => 1000) n
                    c ≤ 52 ∧ c ≠ n ∧ (42 ≤ n → c < n) := by
  decide +kernel

lemma small_start {n s : ℕ} (hn : 0 < n) (hb : n ≤ 512)
    (hit : T^[s] n = 1) (first : ∀ i < s, T^[i] n ≠ 1) :
    tripl n s ≤ 52 ∧ tripl n s ≠ n ∧ (42 ≤ n → tripl n s < n) := by
  have h := base_table ⟨n-1,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel hn] at h
  rw [run_count 150 n s hit first (h.1.trans_lt (by decide))]
  exact h

/-- Odd steps cannot be consecutive. This holds even after the first visit. -/
lemma half_bound (n k : ℕ) : 2*tripl n k ≤ k + 1 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    match k with
    | 0 => simp [tripl]
    | 1 => rw [tripl_head]; simp [tripl]; omega
    | k+2 =>
      rw [tripl_head,tripl_head]
      have h := ih k (by omega) (T (T n))
      have : n%2 + T n%2 ≤ 1 := by unfold T; split <;> omega
      omega

lemma cycle_from_one (j : ℕ) : T^[j] 1 ≤ 4 := by
  have hs : T^[j] 1 = 1 ∨ T^[j] 1 = 2 ∨ T^[j] 1 = 4 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply']
      rcases ih with e|e|e <;> rw [e] <;> decide
  omega

/-- A merge anywhere above 4 lets us splice first-arrival paths.
The second prefix may be arbitrarily long. -/
lemma splice {n s i m j : ℕ} (hi : i ≤ s)
    (hit : T^[s] n = 1) (first : ∀ k < s, T^[k] n ≠ 1)
    (big : 4 < T^[i] n) (equal : T^[i] n = T^[j] m) :
    ∃ l, T^[l] m = 1 ∧ (∀ k < l, T^[k] m ≠ 1) ∧
      tripl m l + tripl n i = tripl n s + tripl m j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  refine ⟨j+d,?_,?_,?_⟩
  · rw [Nat.add_comm,iterate_add_apply,← equal,← iterate_add_apply,Nat.add_comm]
    exact hit
  · intro k hk e
    by_cases hj : k ≤ j
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [equal,iterate_add_apply,e] at big
      exact (not_lt_of_ge (cycle_from_one u)) big
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ k by omega)
      rw [iterate_add_apply,← equal,← iterate_add_apply] at e
      exact first (u+i) (by omega) e
  · rw [tripl_add,tripl_add n,equal]
    omega

lemma tail_large {n s i : ℕ} (hn : 512 < n) (hi : i ≤ n) (his : i ≤ s)
    (hit : T^[s] n = 1) (first : ∀ k < s, T^[k] n ≠ 1)
    (bad : n ≤ tripl n s) : 512 < T^[i] n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le his
  rw [tripl_add] at bad
  by_contra! h
  have hh : T^[d] (T^[i] n) = 1 := by rw [← iterate_add_apply,Nat.add_comm]; exact hit
  have hf : ∀ k < d, T^[k] (T^[i] n) ≠ 1 := by
    intro k hk
    rw [← iterate_add_apply]
    exact first _ (by omega)
  have pos (x : ℕ) (hx : 0 < x) : 0 < T x := by unfold T; split <;> omega
  have positive : ∀ j, 0 < T^[j] n := by
    intro j
    induction j with
    | zero => simpa using (show 0 < n by omega)
    | succ j ih => rw [iterate_succ_apply']; exact pos _ ih
  have p := positive i
  have := (small_start p h hh hf).1
  have := half_bound n i
  omega

/-- The cheapest first offender has a disjoint prefix. There is no bound
on the time j taken by the smaller input. -/
lemma no_meeting {n s : ℕ} (hn : 512 < n) (hit : T^[s] n = 1)
    (first : ∀ k < s, T^[k] n ≠ 1) (bad : n ≤ tripl n s)
    (minimal : ∀ m < n, 512 < m → ∀ t, T^[t] m = 1 →
      (∀ k < t, T^[k] m ≠ 1) → tripl m t < m)
    (i : ℕ) (hi : i ≤ n) (m : ℕ) (hpos : 0 < m) (hlt : m < n)
    (cost : 2*m+i ≤ 2*n) (j : ℕ) : T^[i] n ≠ T^[j] m := by
  intro meet
  have his : i ≤ s := by have := half_bound n s; omega
  have high := tail_large hn hi his hit first bad
  obtain ⟨l,hl,el,ct⟩ := splice his hit first (by omega) meet
  have bound := half_bound n i
  by_cases hm : 512 < m
  · have := minimal m hlt hm l hl el
    omega
  · have := (small_start hpos (by omega) hl el).1
    omega

lemma residues (n : ℕ)
    (h : (27*n + 23)%32 = 16 ∨ ((27*n+19)%32)%8 = 0 ∧ (27*n+19)%32 ≠ 0) :
    n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31 := by
  have aux : ∀ r : Fin 32,
      ((27*r.val+23)%32 = 16 ∨ ((27*r.val+19)%32)%8 = 0 ∧ (27*r.val+19)%32 ≠ 0) →
      r.val = 7 ∨ r.val = 15 ∨ r.val = 27 ∨ r.val = 31 := by decide
  have sub (b : ℕ) : (27*(n%32)+b)%32 = (27*n+b)%32 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  apply aux ⟨n%32,by omega⟩
  dsimp only
  rwa [sub,sub]

lemma mod_eight (v : ℕ) (hv : v%4 ≠ 0) :
    (8*v%32)%8 = 0 ∧ 8*v%32 ≠ 0 := by omega

lemma mod_sixteen (v : ℕ) (hv : v%2 ≠ 0) :
    16*v%32 = 16 := by omega

set_option maxHeartbeats 1000000 in
lemma forward_arithmetic {n : ℕ} (hn : 512 < n) (v : ℕ → ℕ)
    (zero : v 0 = n)
    (even : ∀ i : ℕ, v i%2 = 0 → 2*v (i+1) = v i)
    (odd : ∀ i : ℕ, v i%2 ≠ 0 → 2*v (i+2) = 3*v i+1)
    (bound : ∀ i ≤ 8, 2*n ≤ 2*v i+i) :
    n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31 := by
  have o0 : v 0%2 ≠ 0 := by
    intro e
    have a : 2*v 1 = v 0 := even 0 e
    have := bound 1 (by decide)
    omega
  have a : 2*v 2 = 3*v 0+1 := odd 0 o0
  have o2 : v 2%2 ≠ 0 := by
    intro e
    have b : 2*v 3 = v 2 := even 2 e
    have := bound 3 (by decide)
    omega
  have b : 2*v 4 = 3*v 2+1 := odd 2 o2
  have big := bound 8 (by decide)
  by_cases e4 : v 4%2 = 0
  · have c : 2*v 5 = v 4 := even 4 e4
    have o5 : v 5%2 ≠ 0 := by
      intro e
      have d : 2*v 6 = v 5 := even 5 e
      have := bound 6 (by decide)
      omega
    have d : 2*v 7 = 3*v 5+1 := odd 5 o5
    have o7 : v 7%2 ≠ 0 := by
      intro e
      have f : 2*v 8 = v 7 := even 7 e
      omega
    apply residues
    left
    rw [show 27*n+23 = 16*v 7 by omega]
    exact mod_sixteen _ o7
  · have c : 2*v 6 = 3*v 4+1 := odd 4 e4
    apply residues
    right
    rw [show 27*n+19 = 8*v 6 by omega]
    apply mod_eight
    by_cases e6 : v 6%2 = 0
    · have d : 2*v 7 = v 6 := even 6 e6
      have o7 : v 7%2 ≠ 0 := by
        intro e
        have f : 2*v 8 = v 7 := even 7 e
        omega
      omega
    · omega

/-- Purely local forward filters obtained from the moving lower barrier. -/
lemma forward_filter {n : ℕ} (hn : 512 < n)
    (barrier : ∀ i ≤ 8, 2*n < 2*T^[i] n + i ∨ n ≤ T^[i] n) :
    n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31 := by
  let v := fun i : ℕ => T^[i] n
  have even (i : ℕ) (h : v i%2 = 0) : 2*v (i+1) = v i := by
    change 2 * T^[i+1] n = T^[i] n
    rw [iterate_succ_apply']
    change 2 * T (v i) = v i
    rw [T,if_pos h]
    omega
  have odd (i : ℕ) (h : v i%2 ≠ 0) : 2*v (i+2) = 3*v i+1 := by
    change 2 * T^[i+2] n = 3*T^[i] n + 1
    rw [iterate_succ_apply',iterate_succ_apply']
    change 2 * T (T (v i)) = 3*v i+1
    rw [show T (v i) = 3*v i+1 by rw [T,if_neg h],T]
    split <;> omega
  have bound (i : ℕ) (hi : i ≤ 8) : 2*n ≤ 2*v i + i := by
    change 2*n ≤ 2*T^[i] n + i
    have := barrier i hi
    omega
  have zero : v 0 = n := rfl
  exact forward_arithmetic hn v zero even odd bound

/-- Two short branches of the inverse tree. The second may go above n
before it reaches n. This is why the forward test alone misses it. -/
lemma reverse_filter {n : ℕ} (hn : 512 < n)
    (avoid : ∀ m, 0 < m → m < n → ∀ j, n ≠ T^[j] m) :
    n%3 ≠ 2 ∧ n%9 ≠ 4 := by
  have pair (u v : ℕ) (hu : 3*u+1 = 2*v) : T^[2] u = v := by
    change T (T u) = v
    rw [show T u = 2*v by unfold T; split <;> omega]
    unfold T
    split <;> omega
  constructor
  · intro h
    exact avoid ((2*n-1)/3) (by omega) (by omega) 2 (pair _ _ (by omega)).symm
  · intro h
    let m := (8*n-5)/9
    let u := (4*n-1)/3
    have a : 3*m+1 = 2*u := by dsimp [m,u]; omega
    have b : 3*u+1 = 2*(2*n) := by dsimp [u]; omega
    apply avoid m (by dsimp [m]; omega) (by dsimp [m]; omega) (1+2+2)
    rw [iterate_add_apply,pair _ _ a,iterate_add_apply,pair _ _ b,iterate_one]
    unfold T
    split <;> omega

/-- Stronger conclusion on the infinite tail. -/
lemma strict_tail (small : H1) (cross : H2) (n : ℕ) :
    512 < n → ∀ s, T^[s] n = 1 → (∀ k < s, T^[k] n ≠ 1) → tripl n s < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn s hit first
    by_contra! bad
    have hns : n ≤ s := by have := half_bound n s; omega
    have high (i : ℕ) (hi : i ≤ n) :=
      tail_large hn hi (hi.trans hns) hit first bad
    have avoid := no_meeting hn hit first bad ih
    have rev := reverse_filter hn (fun m hp hm j =>
      avoid 0 (by omega) m hp hm (by omega) j)
    have fwd := forward_filter hn (by
      intro i hi
      by_cases h : n ≤ T^[i] n
      · exact Or.inr h
      left
      by_contra! hlow
      have hp := high i (by omega)
      exact avoid i (by omega) (T^[i] n) (by omega) (by omega) hlow 0 rfl)
    have large : 1179648 ≤ n := by
      by_contra! h
      obtain ⟨i,hi,hi',he⟩ := small n hn h fwd rev.1 rev.2
      have hp := high i (by omega)
      exact avoid i (by omega) (T^[i] n) (by omega) (by omega) (by omega) 0 rfl
    have reaches : ∃ k, T^[k] (T^[n] n) = 1 := by
      exact ⟨s-n,by rw [← iterate_add_apply,Nat.sub_add_cancel hns, hit]⟩
    obtain ⟨i,hi,m,hp,hm,c,j,meet⟩ := cross n large fwd rev.1 rev.2 reaches
    exact avoid i hi m hp hm c j meet

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006667.main := by
  intro small cross n s hn hit first
  by_cases h : n ≤ 512
  · exact (small_start hn h hit first).2.1
  · exact (strict_tail small cross n (by omega) s hit first).ne

end OMA.R_oeis_a006667_R2
