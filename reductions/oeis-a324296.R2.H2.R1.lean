import OMAReductions.R_oeis_a324296_R2

/-!
# Decimal powers with adjacent equal digits

A five-adic divisibility argument and two finite tables account for all multiples
of 5. Multiples of 25 have a repeated adjacent digit by exponent 13. For other
bases the remaining hypotheses use only endings modulo 100,000 which escape the
tests on the first sixteen powers. The size guard rules out padded leading zeros.

The congruence approach and the base-5 coarse exception list build on the
computational notes of @loisperrigon on this step (note 1128129). A related
certificate on A217157, reduction R1.H4.R1.H1.R1, used the bound 15 for
odd multiples of 25 at least 100.
-/

namespace OMA.R_oeis_a324296_R2_H2_R1
open OMA.S_oeis_a324296

theorem repeat_of_block {N i : ℕ} (hlen : 10^(i+1) ≤ N)
    (hb : (N / 10^i % 100) % 11 = 0) : HasRepeat N := by
  refine ⟨i, (Nat.lt_digits_length_iff (by decide : 1 < 10) N).mpr hlen, ?_⟩
  rw [Nat.getD_digits N i (by decide), Nat.getD_digits N (i+1) (by decide),
    pow_succ, ← Nat.div_div_eq_div_mul]
  let x := N / 10^i
  have table : ∀ r : Fin 100, r.val % 11 = 0 → r.val % 10 = r.val / 10 := by decide +kernel
  have h := table ⟨x % 100, Nat.mod_lt _ (by decide)⟩ hb
  change (x%100)%10 = (x%100)/10 at h
  rw [Nat.mod_mod_of_dvd x (by decide : 10 ∣ 100)] at h
  exact h.trans (Nat.mod_mul_right_div_self x 10 10)

theorem transfer_hit {N x i : ℕ} (hlen : 10^(i+1) ≤ N)
    (hmod : N ≡ x [MOD 10^i*100]) (hb : (x/10^i % 100) % 11 = 0) : HasRepeat N := by
  apply repeat_of_block hlen
  have equal := congrArg (fun z : ℕ => z / 10^i)
    (show N % (10^i*100) = x % (10^i*100) from hmod)
  simp only [Nat.mod_mul_right_div_self] at equal
  rw [equal]
  exact hb

theorem residue_hit {m c L r j i : ℕ} (hm : 100 ≤ c*m) (hr : m ≡ r [MOD L])
    (hd : 10^i * 100 ∣ c^j * L) (hlen : 10^(i+1) ≤ 100^j)
    (hb : ((c*r)^j / 10^i % 100) % 11 = 0) : HasRepeat ((c*m)^j) := by
  apply transfer_hit (hlen.trans (Nat.pow_le_pow_left hm j)) _ hb
  simpa only [mul_pow] using (((hr.pow j).mul_left' (c^j)).of_dvd hd)

/-- A coarse modulus eliminates most residues. A finer modulus checks the remaining lifts. -/
theorem certified_cover (c A T J : ℕ) (remaining : List ℕ) (permit : ℕ → Prop)
    (hA : 0 < A) (hT : 0 < T) :
    let hit := fun L r : ℕ ↦ ∃ e : Fin J, ∃ d : Fin 13,
      10^d.val * 100 ∣ c^(e.val+1) * L ∧ 10^(d.val+1) ≤ 100^(e.val+1) ∧
      ((c*r)^(e.val+1) / 10^d.val % 100) % 11 = 0
    (∀ r : Fin A, permit r.val → r.val ∈ remaining ∨ hit A r.val) →
    (∀ a : Fin remaining.length, ∀ t : Fin T, hit (A*T) (remaining.get a + A*t.val)) →
    ∀ m : ℕ, 100 ≤ c*m → permit (m%A) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ HasRepeat ((c*m)^j) := by
  intro hit coarse fine m hm hp
  have finish (L r : ℕ) (hr : m ≡ r [MOD L]) (good : hit L r) :
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ HasRepeat ((c*m)^j) := by
    obtain ⟨e, d, hd, hlen, hb⟩ := good
    exact ⟨e.val+1, by omega, e.isLt, residue_hit hm hr hd hlen hb⟩
  rcases coarse ⟨m%A, Nat.mod_lt _ hA⟩ hp with listed | good
  · obtain ⟨a, ha⟩ := List.mem_iff_get.mp listed
    let t : Fin T := ⟨(m / A) % T, Nat.mod_lt _ hT⟩
    apply finish (A*T) (remaining.get a + A*t.val) _ (fine a t)
    rw [ha, ← Nat.mod_mul (a := A) (b := T) (x := m)]
    exact (Nat.mod_modEq m (A*T)).symm
  · exact finish A _ (Nat.mod_modEq m A).symm good

set_option maxRecDepth 12000 in
theorem twenty_five_large (m : ℕ) (hm : 100 ≤ 25*m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 13 ∧ HasRepeat ((25*m)^j) := by
  apply certified_cover 25 128 64 13 [1,9,17,23,41,43,53,55,73,75,85,87,105,111,119,127]
      (fun _ ↦ True) (by decide) (by decide) _ _ m hm trivial
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
theorem five_large (m : ℕ) (hm : 100 ≤ 5*m) (h5 : m % 5 ≠ 0) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat ((5*m)^j) := by
  have hr : (m % 640) % 5 ≠ 0 := by rwa [Nat.mod_mod_of_dvd m (by decide : 5 ∣ 640)]
  apply certified_cover 5 640 64 16
      [19,109,139,141,179,261,269,301,339,379,389,429,461,499,501,589,621,629]
      (fun t ↦ t%5 ≠ 0) (by decide) (by decide) _ _ m hm hr
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
/-- Direct, bounded certificates also account for all bases with fewer than four digits. -/
theorem small {n : ℕ} (hn : 2 ≤ n) (h : n < 1000) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat (n^j) := by
  have checks : ∀ a : Fin 1000, 2 ≤ a.val → ∃ e : Fin 16, ∃ d : Fin 16,
      10^(d.val+1) ≤ a.val^(e.val+1) ∧
        (a.val^(e.val+1) / 10^d.val % 100) % 11 = 0 := by decide +kernel
  obtain ⟨e, d, hlen, hb⟩ := checks ⟨n, h⟩ hn
  exact ⟨e.val+1, by omega, e.isLt, repeat_of_block hlen hb⟩

/-- Every positive multiple of 25 has a repeat by exponent 13. -/
theorem twenty_five_all (m : ℕ) (hm : 0 < m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 13 ∧ HasRepeat ((25*m)^j) := by
  by_cases large : 100 ≤ 25*m
  · exact twenty_five_large m large
  have hsmall : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hsmall with rfl | rfl | rfl
  · exact ⟨6, by decide, by decide, repeat_of_block (i := 6) (by decide) (by decide)⟩
  · exact ⟨2, by decide, by decide, repeat_of_block (i := 0) (by decide) (by decide)⟩
  · exact ⟨6, by decide, by decide, repeat_of_block (i := 9) (by decide) (by decide)⟩

theorem multiples_five {n : ℕ} (hn : 2 ≤ n) (hd : 5 ∣ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat (n^j) := by
  by_cases h : n < 1000
  · exact small hn h
  obtain ⟨m, rfl⟩ := hd
  by_cases hasFive : 5 ∣ m
  · obtain ⟨z, rfl⟩ := hasFive
    have hz : 0 < z := by omega
    obtain ⟨j, hj, h13, hit⟩ := twenty_five_all z hz
    exact ⟨j, hj, by omega, by simpa [← Nat.mul_assoc] using hit⟩
  · exact five_large m (by omega) (by simpa only [Nat.dvd_iff_mod_eq_zero] using hasFive)

/-- Descent for the surviving even bases. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → 2 ∣ n → ¬ 5 ∣ n →
    (∀ e : Fin 16, ∀ i : Fin 4, 10^(i.val+1) ≤ 1000^(e.val+1) →
      (((n%100000)^(e.val+1) / 10^i.val) % 100) % 11 ≠ 0) →
    ∀ k : ℕ, 17 ≤ k → k ≤ 22 → HasRepeat (n^k) →
      ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ HasRepeat (n^j)

/-- Descent for the surviving odd bases. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → ¬ 2 ∣ n → ¬ 5 ∣ n →
    (∀ e : Fin 16, ∀ i : Fin 4, 10^(i.val+1) ≤ 1000^(e.val+1) →
      (((n%100000)^(e.val+1) / 10^i.val) % 100) % 11 ≠ 0) →
    ∀ k : ℕ, 17 ≤ k → k ≤ 22 → HasRepeat (n^k) →
      ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ HasRepeat (n^j)

theorem main : H1 → H2 → OMA.R_oeis_a324296_R2.H2 := by
  intro evenCase oddCase n hn k hk h22 hit
  have finish (h : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat (n^j)) :
      ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ HasRepeat (n^j) := by
    obtain ⟨j, hj, hj16, hrep⟩ := h
    exact ⟨j, hj, by omega, hrep⟩
  by_cases hs : n < 1000
  · exact finish (small hn hs)
  by_cases five : 5 ∣ n
  · exact finish (multiples_five hn five)
  have large : 1000 ≤ n := by omega
  by_cases remaining : ∀ e : Fin 16, ∀ i : Fin 4, 10^(i.val+1) ≤ 1000^(e.val+1) →
      (((n%100000)^(e.val+1)/10^i.val) % 100) % 11 ≠ 0
  · by_cases parity : 2 ∣ n
    · exact evenCase n large parity five remaining k hk h22 hit
    · exact oddCase n large parity five remaining k hk h22 hit
  push Not at remaining
  obtain ⟨e, i, hlen, hb⟩ := remaining
  apply finish
  refine ⟨e.val+1, by omega, e.isLt, transfer_hit (hlen.trans (Nat.pow_le_pow_left large _)) ?_ hb⟩
  have table : ∀ a : Fin 4, 10^a.val * 100 ∣ 100000 := by decide +kernel
  exact (((Nat.mod_modEq n 100000).symm.pow (e.val+1)).of_dvd (table i))

end OMA.R_oeis_a324296_R2_H2_R1
