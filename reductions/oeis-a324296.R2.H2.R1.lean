import OMAReductions.R_oeis_a324296_R2

/-!
# Decimal powers with adjacent equal digits

Every positive multiple of 5 or of 2^27 has a repeated decimal pair among the
first sixteen powers. The bounds improve to 13 for multiples of 25, to 9 for
multiples of 5^6 and to 7 for multiples of 5^10. An exhaustive suffix sieve
leaves 8,524 endings modulo 1,000,000,000. All size tests refer to genuine digits.
The sharp bounds for all positive powers of 2 and of 5 as bases are 16 and 11.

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


/-- Lift one residue of the multiplier at a time. Each success locates two real
    equal digits. Each split tests all lifts modulo the next power of the radix. -/
theorem coverPowers_sound :
    let hitAt := fun c L r i J : ℕ =>
      (List.range J).any fun e =>
        let j := e+1
        decide (10^i*100 ∣ c^j*L ∧ 10^(i+1) ≤ (c*max 1 r)^j ∧
          ((c*r)^j / 10^i % 100) % 11 = 0)
    let cover := fun c J radix : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
        (fun L r d => hitAt c L r (d-2) J)
        (fun _ previous L r d => hitAt c L r (d-2) J ||
          (List.range radix).all fun t => previous (L*radix) (r+L*t) (d+1))
    ∀ {c J radix m : ℕ}, 0 < radix → 0 < m →
      ∀ left L r d : ℕ, m%L = r → cover c J radix left L r d = true →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ HasRepeat ((c*m)^j) := by
  intro hitAt cover c J radix m hp hm
  have certified {L r i : ℕ} (hr : m%L = r) (h : hitAt c L r i J = true) :
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ HasRepeat ((c*m)^j) := by
    obtain ⟨e, he, good⟩ := List.any_eq_true.mp h
    have heJ := List.mem_range.mp he
    obtain ⟨hd, hlen, hb⟩ := of_decide_eq_true good
    have hrle : r ≤ m := hr ▸ Nat.mod_le m L
    have bound := Nat.pow_le_pow_left (Nat.mul_le_mul_left c (max_le hm hrle)) (e+1)
    have congruent : m ≡ r [MOD L] := hr ▸ (Nat.mod_modEq m L).symm
    refine ⟨e+1, by omega, by omega, transfer_hit (hlen.trans bound) ?_ hb⟩
    simpa only [mul_pow] using (((congruent.pow (e+1)).mul_left' (c^(e+1))).of_dvd hd)
  intro left L r d hr h
  induction left generalizing L r d with
  | zero => exact certified hr h
  | succ left ih =>
    rcases Bool.or_eq_true_iff.mp h with hit | all
    · exact certified hr hit
    · let t := m/L%radix
      have ht : t ∈ List.range radix := List.mem_range.mpr (Nat.mod_lt _ hp)
      apply ih (L*radix) (r+L*t) (d+1) _ (List.all_eq_true.mp all t ht)
      rw [Nat.mod_mul, hr]

/-- The first nine powers suffice for every positive multiple of `5^6`. -/
theorem five_pow_six (m : ℕ) (hm : 0 < m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 9 ∧ HasRepeat (((5^6)*m)^j) := by
  exact coverPowers_sound (radix := 2) (by decide) hm 20 1 0 0 (Nat.mod_one _) (by decide +kernel)

/-- The first seven powers suffice for every positive multiple of `5^10`. -/
theorem five_pow_ten (m : ℕ) (hm : 0 < m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 7 ∧ HasRepeat (((5^10)*m)^j) := by
  exact coverPowers_sound (radix := 2) (by decide) hm 20 1 0 0 (Nat.mod_one _) (by decide +kernel)

/-- The first sixteen powers suffice for every positive multiple of `2^27`. -/
theorem two_pow_twenty_seven (m : ℕ) (hm : 0 < m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat (((2^27)*m)^j) := by
  exact coverPowers_sound (radix := 5) (by decide) hm 53 1 0 0 (Nat.mod_one _) (by decide +kernel)

private theorem sum_descendants (xs : List ℕ) (children : ℕ → List ℕ) (f : ℕ → ℕ) :
    ((xs.flatMap children).map f).sum =
      (xs.map fun r => ((children r).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.sum_append, ih]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
/-- A list of 8,524 nine-digit endings contains every possible exception to
    the sixteen-power bound among bases at least 1000 and coprime to five. -/
theorem nine_digit_cover :
    ∃ residues : List ℕ, residues.length = 8524 ∧
      ∀ n : ℕ, 1000 ≤ n → ¬ 5 ∣ n →
        (¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat (n^j)) →
        n%1000000000 ∈ residues := by
  let survivesLift := fun k r : ℕ =>
    Nat.rec (motive := fun _ => Bool) true (fun j previous =>
      decide (3*(j+1) < k+1 ∨ ((r^(j+1) / 10^k) % 100) % 11 ≠ 0) && previous)
  let nextEndings := fun k r : ℕ =>
    ((List.range 10).map fun t => r + 10^(k+1)*t).filter (fun x => survivesLift k x 16)
  let endings : ℕ → List ℕ := Nat.rec [1,2,3,4,6,7,8,9]
    (fun k previous => previous.flatMap (nextEndings k))
  let descendantCount := fun k t r : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
      (fun _ previous pos v => ((nextEndings pos v).map (previous (pos+1))).sum) t k r
  have survivesLift_of_forall {k r J : ℕ}
      (h : ∀ j : ℕ, 1 ≤ j → j ≤ J → 10^(k+1) ≤ 1000^j →
        ((r^j / 10^k) % 100) % 11 ≠ 0) : survivesLift k r J = true := by
    induction J with
    | zero => rfl
    | succ J ih =>
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true ?_, ih (fun j hj hJ => h j hj (by omega))⟩
      by_cases short : 3*(J+1) < k+1
      · exact Or.inl short
      · apply Or.inr (h (J+1) (by omega) (by omega) ?_)
        calc
          10^(k+1) ≤ 10^(3*(J+1)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 1000^(J+1) := by rw [pow_mul]; rfl
  have countEndings (k t : ℕ) :
      (endings (k+t)).length = ((endings k).map (descendantCount k t)).sum := by
    induction t generalizing k with
    | zero =>
      have ones (xs : List ℕ) : (xs.map fun _ => (1 : ℕ)).sum = xs.length := by
        induction xs with
        | nil => rfl
        | cons a xs ih => simp [Nat.add_comm]
      exact (ones (endings k)).symm
    | succ t ih =>
      rw [show k+(t+1) = (k+1)+t by omega, ih (k+1)]
      exact sum_descendants (endings k) (nextEndings k) (descendantCount (k+1) t)
  refine ⟨endings 8, ?_, ?_⟩
  · -- Count the lifts of each of the 51 surviving three-digit endings separately.
    have seeds : endings 2 = [541,861,381,581,202,702,432,932,452,952,182,682,203,403,13,513,323,423,923,963,124,624,374,874,126,626,246,746,946,376,876,196,496,696,427,927,547,947,487,987,318,818,68,568,209,709,29,369,869,389,589] := by decide +kernel
    have totals : ([541,861,381,581,202,702,432,932,452,952,182,682,203,403,13,513,323,423,923,963,124,624,374,874,126,626,246,746,946,376,876,196,496,696,427,927,547,947,487,987,318,818,68,568,209,709,29,369,869,389,589] : List ℕ).map (descendantCount 2 6) =
          [0,76,0,79,0,0,576,400,0,0,0,0,88,110,99,171,67,185,308,144,64,928,16,32,32,16,584,444,780,928,64,0,192,0,158,16,49,21,171,99,0,0,400,576,201,0,106,123,66,155,0] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      repeat' apply And.intro
      all_goals decide +kernel
    change (endings (2+6)).length = _
    rw [countEndings 2 6, seeds, totals]
    decide +kernel
  · intro n hn h5 escape
    have must_survive (k : ℕ) : n % 10^(k+1) ∈ endings k := by
      induction k with
      | zero =>
        have units : ∀ a : Fin 10, ¬ 5 ∣ a.val → a.val ∈ endings 0 := by decide +kernel
        apply units ⟨n % 10, Nat.mod_lt _ (by decide)⟩
        intro h
        exact h5 ((Nat.dvd_mod_iff (by decide : 5 ∣ 10)).mp h)
      | succ k ih =>
        let M := 10^(k+1)
        let r := n % (M*10)
        have hmod : n ≡ r [MOD M*10] := (Nat.mod_modEq _ _).symm
        change r ∈ (endings k).flatMap _
        apply List.mem_flatMap.mpr
        refine ⟨n%M, ih, List.mem_filter.mpr ⟨?_, ?_⟩⟩
        · apply List.mem_map.mpr
          exact ⟨n / M % 10, List.mem_range.mpr (Nat.mod_lt _ (by decide)), (Nat.mod_mul (x := n)).symm⟩
        · apply @survivesLift_of_forall k r 16
          intro j hj hJ hlen hb
          apply escape
          refine ⟨j, hj, hJ, transfer_hit (hlen.trans (Nat.pow_le_pow_left hn _)) ?_ hb⟩
          have hm : 10^k * 100 = M*10 := by simp [M, pow_succ, Nat.mul_assoc]
          rw [hm]
          exact hmod.pow _
    exact must_survive 8

/-- Direct verification of the bases with small exponents in a family of powers. -/
theorem small_power_bases (b limit J positions : ℕ)
    (checks : ∀ a : Fin limit, 0 < a.val → ∃ e : Fin J, ∃ i : Fin positions,
      10^(i.val+1) ≤ (b^a.val)^(e.val+1) ∧
      (((b^a.val)^(e.val+1) / 10^i.val) % 100) % 11 = 0)
    {a : ℕ} (ha : 0 < a) (hlt : a < limit) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ HasRepeat ((b^a)^j) := by
  obtain ⟨e, i, hlen, hit⟩ := checks ⟨a,hlt⟩ ha
  exact ⟨e.val+1, by omega, e.isLt, repeat_of_block hlen hit⟩

/-- Sixteen powers suffice for every base of the form 2^a, a positive. -/
theorem powers_of_two (a : ℕ) (ha : 0 < a) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat ((2^a)^j) := by
  by_cases h : a < 27
  · exact small_power_bases 2 27 16 12 (by decide +kernel) ha h
  have split : 27 + (a-27) = a := by omega
  rw [← split, pow_add]
  exact two_pow_twenty_seven _ (by positivity)

/-- Eleven powers suffice for every base of the form 5^a, a positive. -/
theorem powers_of_five (a : ℕ) (ha : 0 < a) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 11 ∧ HasRepeat ((5^a)^j) := by
  by_cases h : a < 10
  · exact small_power_bases 5 10 11 12 (by decide +kernel) ha h
  have split : 10 + (a-10) = a := by omega
  rw [← split, pow_add]
  obtain ⟨j, hj, h7, hit⟩ := five_pow_ten (5^(a-10)) (by positivity)
  exact ⟨j,hj,by omega,hit⟩

/-- The bounds for the powers of two and five are attained at the bases 2 and 5. -/
theorem powers_bounds_sharp :
    (HasRepeat (2^16) ∧ ∀ j : ℕ, 1 ≤ j → j < 16 → ¬ HasRepeat (2^j)) ∧
    (HasRepeat (5^11) ∧ ∀ j : ℕ, 1 ≤ j → j < 11 → ¬ HasRepeat (5^j)) := by
  have lower (b J : ℕ)
      (checks : ∀ j : Fin J, 0 < j.val → ∀ i : Fin (Nat.digits 10 (b^j.val)).length,
        i.val+1 < (Nat.digits 10 (b^j.val)).length →
        (Nat.digits 10 (b^j.val)).getD i.val 0 ≠ (Nat.digits 10 (b^j.val)).getD (i.val+1) 0) :
      ∀ j : ℕ, 1 ≤ j → j < J → ¬ HasRepeat (b^j) := by
    rintro j hj hJ ⟨i,hlen,hit⟩
    have hi : i < (Nat.digits 10 (b^j)).length := by omega
    exact checks ⟨j,hJ⟩ hj ⟨i,hi⟩ hlen hit
  exact ⟨⟨repeat_of_block (i := 2) (by decide) (by decide), lower 2 16 (by decide +kernel)⟩,
    ⟨repeat_of_block (i := 5) (by decide) (by decide), lower 5 11 (by decide +kernel)⟩⟩

/-- All bases at least two whose only possible prime factors are 2 and 5. -/
theorem powers_of_two_times_five (a b : ℕ) (h : 2 ≤ 2^a*5^b) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat ((2^a*5^b)^j) := by
  cases b with
  | zero =>
    simp only [pow_zero, mul_one] at h ⊢
    have ha : a ≠ 0 := by
      rintro rfl
      norm_num at h
    exact powers_of_two a (Nat.pos_of_ne_zero ha)
  | succ b =>
    apply multiples_five h
    exact ⟨2^a*5^b, by rw [pow_succ]; ac_rfl⟩

/-- Descent for the surviving even bases. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → 2 ∣ n → ¬ 5 ∣ n → ¬ 2^27 ∣ n →
    (∀ e : Fin 16, ∀ i : Fin 8, 10^(i.val+1) ≤ 1000^(e.val+1) →
      (((n%1000000000)^(e.val+1) / 10^i.val) % 100) % 11 ≠ 0) →
    ∀ k : ℕ, 17 ≤ k → k ≤ 22 → HasRepeat (n^k) →
      ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ HasRepeat (n^j)

/-- Descent for the surviving odd bases. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → ¬ 2 ∣ n → ¬ 5 ∣ n →
    (∀ e : Fin 16, ∀ i : Fin 8, 10^(i.val+1) ≤ 1000^(e.val+1) →
      (((n%1000000000)^(e.val+1) / 10^i.val) % 100) % 11 ≠ 0) →
    ∀ k : ℕ, 17 ≤ k → k ≤ 22 → HasRepeat (n^k) →
      ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ HasRepeat (n^j)

theorem main : H1 → H2 → OMA.R_oeis_a324296_R2.H2 := by
  intro evenCase oddCase n hn k hk h22 hit
  by_cases early : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 16 ∧ HasRepeat (n^j)
  · obtain ⟨j, hj, hj16, hrep⟩ := early
    exact ⟨j, hj, by omega, hrep⟩
  have large : 1000 ≤ n := by
    by_contra! hs
    exact early (small hn hs)
  have five : ¬ 5 ∣ n := fun hd => early (multiples_five hn hd)
  have remaining : (∀ e : Fin 16, ∀ i : Fin 8, 10^(i.val+1) ≤ 1000^(e.val+1) →
      (((n%1000000000)^(e.val+1) / 10^i.val) % 100) % 11 ≠ 0) := by
    intro e i hlen hb
    apply early
    have table : ∀ a : Fin 8, 10^a.val*100 ∣ 1000000000 := by decide +kernel
    have hmod := ((Nat.mod_modEq n 1000000000).symm.pow (e.val+1)).of_dvd (table i)
    exact ⟨e.val+1, by omega, e.isLt,
      transfer_hit (hlen.trans (Nat.pow_le_pow_left large _)) hmod hb⟩
  by_cases even : 2 ∣ n
  · have high : ¬ 2^27 ∣ n := by
      rintro ⟨m, rfl⟩
      have hm : 0 < m := by
        by_contra! hz
        have : m = 0 := by omega
        simp [this] at hn
      exact early (two_pow_twenty_seven m hm)
    exact evenCase n large even five high remaining k hk h22 hit
  · exact oddCase n large even five remaining k hk h22 hit

end OMA.R_oeis_a324296_R2_H2_R1
