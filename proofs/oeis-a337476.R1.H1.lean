import OMAReductions.R_oeis_a337476_R1
import Mathlib.NumberTheory.SumPrimeReciprocals

-- This file formalises the consecutive-prime block-length identity recorded in
-- OEIS A396829 in terms of A007684. The enclosing A337476 conjecture is separate.
-- Sources: https://oeis.org/A396829 and https://oeis.org/A007684.
-- M. F. Hasler records the divisor-sum product for consecutive primes in A007684.
-- The imported A337476 statement credits Sudharsan Rajendiran.

open scoped BigOperators

namespace OMA.A337476Finite

/-- Among squarefree integers with a fixed least prime and number of prime
factors, the consecutive-prime block maximises the divisor-sum ratio. -/
theorem squarefree_ratio_le_consecutive {k m : ℕ} (hm : Squarefree m)
    (hmin : m.minFac = Nat.nth Nat.Prime k) :
    ((∑ d ∈ m.divisors, d : ℕ) : ℚ) / m ≤
      ∏ j ∈ Finset.range m.primeFactors.card,
        (1 + 1 / (Nat.nth Nat.Prime (k + j) : ℚ)) := by
  classical
  let P := Nat.nth Nat.Prime
  have hP : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let t := m.primeFactors.card
  let e : Fin t ≃o ↥m.primeFactors := m.primeFactors.orderIsoOfFin rfl
  let q (i : Fin t) : ℕ := (e i).val
  let rank (i : Fin t) := Nat.count Nat.Prime (q i)
  have hmem (i : Fin t) : q i ∈ m.primeFactors := (e i).property
  have hp (i : Fin t) : (q i).Prime := (Nat.mem_primeFactors.mp (hmem i)).1
  have hr (i : Fin t) : P (rank i) = q i := Nat.nth_count (hp i)
  have hrstrict : StrictMono rank := by
    intro i j hij
    apply hP.lt_iff_lt.mp
    rw [hr, hr]
    exact e.strictMono hij
  have hlo (i : Fin t) : k ≤ rank i := by
    apply hP.le_iff_le.mp
    rw [hr]
    change Nat.nth Nat.Prime k ≤ q i
    rw [← hmin]
    exact Nat.minFac_le_of_dvd (hp i).two_le (Nat.mem_primeFactors.mp (hmem i)).2.1
  have hindex (j : ℕ) : ∀ h : j < t, k + j ≤ rank ⟨j, h⟩ := by
    induction j with
    | zero => intro h; simpa using hlo ⟨0, h⟩
    | succ j ih =>
      intro h
      have hj : j < t := by omega
      have hi := ih hj
      have hs := hrstrict (show (⟨j,hj⟩ : Fin t) < ⟨j+1,h⟩ from Nat.lt_succ_self j)
      omega
  have hq (i : Fin t) : P (k + i.val) ≤ q i := by
    rw [← hr i]
    exact hP.monotone (hindex i.val i.isLt)
  have hσ : (∑ d ∈ m.divisors, d) = ∏ p ∈ m.primeFactors, (p + 1) := by
    rw [Nat.sum_divisors hm.ne_zero]
    apply Finset.prod_congr rfl
    intro p hp'
    obtain ⟨hp₁, hp₂, _⟩ := Nat.mem_primeFactors.mp hp'
    rw [Nat.factorization_eq_one_of_squarefree hm hp₁ hp₂]
    simp [Finset.sum_range_succ, add_comm]
  have hnum : ((∑ d ∈ m.divisors, d : ℕ) : ℚ) =
      ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) := by exact_mod_cast hσ
  have hden : (m : ℚ) = ∏ p ∈ m.primeFactors, (p : ℚ) := by
    calc
      (m : ℚ) = ((∏ p ∈ m.primeFactors, p : ℕ) : ℚ) :=
        congrArg (fun x : ℕ => (x : ℚ)) (Nat.prod_primeFactors_of_squarefree hm).symm
      _ = _ := Nat.cast_prod (fun p : ℕ => p) _
  let w (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
  calc
    _ = (∏ p ∈ m.primeFactors, ((p : ℚ) + 1)) /
          (∏ p ∈ m.primeFactors, (p : ℚ)) := congrArg₂ (fun x y : ℚ => x / y) hnum hden
    _ = ∏ p ∈ m.primeFactors, (((p : ℚ) + 1) / p) := by rw [Finset.prod_div_distrib]
    _ = ∏ p ∈ m.primeFactors, w p := by
      apply Finset.prod_congr rfl
      intro p hp'
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp').1.ne_zero
      dsimp [w]
      rw [add_div, div_self hp0]
    _ = ∏ i : ↥m.primeFactors, w i.val := (Finset.prod_coe_sort _ w).symm
    _ = ∏ i : Fin t, w (q i) := (e.toEquiv.prod_comp (fun i => w i.val)).symm
    _ ≤ ∏ i : Fin t, w (P (k + i.val)) := by
      apply Finset.prod_le_prod
      · intro i _; dsimp [w]; positivity
      · intro i _
        have hrec : (1 : ℚ) / (q i : ℚ) ≤ 1 / (P (k + i.val) : ℚ) :=
          one_div_le_one_div_of_le
            (by exact_mod_cast (Nat.prime_nth_prime (k + i.val)).pos)
            (by exact_mod_cast hq i)
        dsimp only [w]
        linarith
    _ = _ := Fin.prod_univ_eq_prod_range (fun j => w (P (k+j))) t

/-- The upper-bound implication used in the finite reduction. -/
theorem abundant_support {n m : ℕ} (hm : Squarefree m)
    (hmin : m.minFac = Nat.nth Nat.Prime (n-1))
    (hab : 2 * m < ∑ d ∈ m.divisors, d) :
    2 ≤ ∏ j ∈ Finset.range m.primeFactors.card,
      (1+1/(Nat.nth Nat.Prime (n-1+j) : ℚ)) := by
  have hpos : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm.ne_zero
  refine le_trans ?_ (squarefree_ratio_le_consecutive hm hmin)
  apply (le_div_iff₀ hpos).mpr
  exact_mod_cast hab.le

-- The product formula for sigma and the coprimality calculation adapt @chenran818's reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a337476.R1.lean
theorem consecutive_witness (n : ℕ) (hn : 2 ≤ n) (t : ℕ)
    (hr : 2 ≤ ∏ j ∈ Finset.range t, (1 + 1 / (Nat.nth Nat.Prime (n - 1 + j) : ℚ))) :
    ∃ m : ℕ, Squarefree m ∧ m.minFac = Nat.nth Nat.Prime (n - 1) ∧
      m.primeFactors.card ≤ t ∧ 2 * m < ∑ d ∈ m.divisors, d := by
  classical
  let p (i : ℕ) := Nat.nth Nat.Prime (n - 1 + i)
  let D (s : ℕ) := ∏ j ∈ Finset.range s, p j
  let N (s : ℕ) := ∏ j ∈ Finset.range s, (p j + 1)
  have pp (i : ℕ) : (p i).Prime := Nat.prime_nth_prime _
  have pmono : StrictMono p := fun _ _ h =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_left h _)
  have podd (i : ℕ) : Odd (p i) := by
    have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      (show 0 < n-1+i by omega)
    change Nat.nth Nat.Prime 0 < p i at h
    rw [h0] at h
    exact (pp i).eq_two_or_odd'.resolve_left (by omega)
  have dpos (s : ℕ) : 0 < D s := Finset.prod_pos fun j _ => (pp j).pos
  have ds (s : ℕ) : D (s+1) = D s * p s := Finset.prod_range_succ _ _
  have ns (s : ℕ) : N (s+1) = N s * (p s + 1) := Finset.prod_range_succ _ _
  have cop (s : ℕ) : Nat.Coprime (p s) (D s) := by
    unfold D
    rw [Nat.coprime_prod_right_iff]
    intro j hj
    apply (pp _).coprime_iff_not_dvd.mpr
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq (pp _) (pp _)).mp hd
    exact (Nat.ne_of_gt (Finset.mem_range.mp hj)) (pmono.injective he)
  have sq (s : ℕ) : Squarefree (D s) := by
    induction s with
    | zero => simp [D]
    | succ s ih =>
      rw [ds, Nat.squarefree_mul (cop s).symm]
      exact ⟨ih, (pp s).prime.squarefree⟩
  have sigma (s : ℕ) : ArithmeticFunction.sigma 1 (D s) = N s := by
    induction s with
    | zero => simp [D, N]
    | succ s ih =>
      rw [ds, ns, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop s).symm, ih]
      have hp := ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) (pp s)
      simpa [Finset.sum_range_succ, add_comm] using congrArg (fun z : ℕ => N s * z) hp
  have hratio : (∏ j ∈ Finset.range t, (1 + 1 / (p j : ℚ))) = (N t : ℚ) / (D t : ℚ) := by
    unfold N D
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hp : (p j : ℚ) ≠ 0 := by exact_mod_cast (pp j).ne_zero
    field_simp
  change 2 ≤ ∏ j ∈ Finset.range t, (1 + 1 / (p j : ℚ)) at hr
  rw [hratio, le_div_iff₀ (by exact_mod_cast dpos t)] at hr
  have hle : 2 * D t ≤ N t := by exact_mod_cast hr
  have ht : 2 ≤ t := by
    by_contra! hh
    interval_cases t <;> simp [N,D,Finset.prod_range_succ] at hle <;> have := (pp 0).two_le <;> omega
  have four (s : ℕ) : 4 ∣ N (s+2) := by
    obtain ⟨a,ha⟩ := podd s
    obtain ⟨b,hb⟩ := podd (s+1)
    refine ⟨N s * (a+1) * (b+1), ?_⟩
    rw [show s+2 = (s+1)+1 by omega, ns (s+1), ns s, ha, hb]
    ring
  have hodd (s : ℕ) : Odd (D s) := by
    induction s with
    | zero => simp [D]
    | succ s ih => rw [ds]; exact ih.mul (podd s)
  have hlt : 2 * D t < N t := by
    apply lt_of_le_of_ne hle
    intro heq
    have h4 : 4 ∣ N t := by
      have hz : t-2+2 = t := by omega
      simpa only [hz] using four (t-2)
    obtain ⟨a,ha⟩ := h4
    obtain ⟨b,hb⟩ := hodd t
    omega
  have support : (D t).primeFactors = (Finset.range t).image p := by
    ext q
    rw [Nat.mem_primeFactors, Finset.mem_image]
    constructor
    · rintro ⟨hq,hd,_⟩
      change q ∣ ∏ j ∈ Finset.range t, p j at hd
      obtain ⟨i,hi,hqi⟩ := (hq.prime.dvd_finsetProd_iff p).mp hd
      exact ⟨i,hi,((Nat.prime_dvd_prime_iff_eq hq (pp i)).mp hqi).symm⟩
    · rintro ⟨i,hi,rfl⟩
      refine ⟨pp i, ?_, (dpos _).ne'⟩
      change p i ∣ ∏ j ∈ Finset.range t, p j
      exact ((pp i).prime.dvd_finsetProd_iff p).mpr ⟨i, hi, dvd_rfl⟩
  have hmem : p 0 ∈ (D t).primeFactors := by
    rw [support]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hmin : (D t).minFac = p 0 := by
    apply le_antisymm (Nat.minFac_le_of_dvd (pp 0).two_le (Nat.dvd_of_mem_primeFactors hmem))
    have hne : D t ≠ 1 := by
      intro h
      rw [h] at hmem
      simpa using hmem
    have hq : (D t).minFac ∈ (D t).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd _, (dpos _).ne'⟩
    rw [support] at hq
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq
    rw [← hj]
    exact pmono.monotone (Nat.zero_le _)
  refine ⟨D t, sq t, ?_, ?_, ?_⟩
  · simpa [p] using hmin
  · have hcard : (D t).primeFactors.card = t := by
      rw [support, Finset.card_image_of_injective _ pmono.injective, Finset.card_range]
    exact hcard.le
  · rw [← ArithmeticFunction.sigma_one_apply, sigma]
    exact hlt

open Filter

/-- Every tail of the Euler product eventually reaches two. -/
theorem tail_product (a : ℕ) : ∃ t : ℕ,
    2 ≤ ∏ j ∈ Finset.range t, (1 + 1 / (Nat.nth Nat.Prime (a + j) : ℚ)) := by
  classical
  let f (j : ℕ) : ℝ := 1 / (Nat.nth Nat.Prime j : ℝ)
  have hf : ¬ Summable f := by
    intro h
    letI : Infinite (Set.ofPred Nat.Prime) := Nat.infinite_setOfPred_prime.to_subtype
    let e : ℕ ≃ Nat.Primes := (Nat.Subtype.orderIsoOfNat (Set.ofPred Nat.Prime)).toEquiv
    apply Nat.Primes.not_summable_one_div
    apply e.summable_iff.mp
    change Summable (fun j : ℕ => (1 : ℝ) / ((e j : ℕ) : ℝ))
    have he (j : ℕ) : Nat.nth Nat.Prime j = (e j : ℕ) :=
      Nat.nth_apply_eq_orderIsoOfNat Nat.infinite_setOfPred_prime j
    simpa only [f, he] using h
  have htail : ¬ Summable (fun j : ℕ => f (a + j)) := by
    intro h
    apply hf
    apply (summable_nat_add_iff (f := f) a).mp
    simpa only [Nat.add_comm a] using h
  have hpos (j : ℕ) : 0 ≤ f (a + j) := by dsimp [f]; positivity
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg hpos).mp htail
  obtain ⟨t, ht⟩ := (tendsto_atTop.mp hd 1).exists
  have hbound (m : ℕ) :
      1 + ∑ j ∈ Finset.range m, f (a + j) ≤
        ∏ j ∈ Finset.range m, (1 + f (a + j)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hsum : 0 ≤ ∑ j ∈ Finset.range m, f (a + j) :=
        Finset.sum_nonneg (fun j _ => hpos j)
      have hp : 0 ≤ (∏ j ∈ Finset.range m, (1 + f (a + j))) - 1 := by linarith
      nlinarith [mul_nonneg hp (hpos m)]
  have hreal : (2 : ℝ) ≤ ∏ j ∈ Finset.range t, (1 + 1 / (Nat.nth Nat.Prime (a+j) : ℝ)) := by
    change 2 ≤ ∏ j ∈ Finset.range t, (1 + f (a+j))
    exact le_trans (by linarith : 2 ≤ 1 + ∑ j ∈ Finset.range t, f (a+j)) (hbound t)
  refine ⟨t, ?_⟩
  first
  | exact_mod_cast hreal
  | let q : ℚ := ∏ j ∈ Finset.range t, (1 + 1 / (Nat.nth Nat.Prime (a + j) : ℚ))
    change 2 ≤ q
    have hq : (2 : ℝ) ≤ (q : ℝ) := by
      dsimp only [q]
      push_cast
      exact hreal
    exact_mod_cast hq

end OMA.A337476Finite

open OMA.A337476Finite OMA.S_oeis_a337476

theorem OMA.solution : OMA.R_oeis_a337476_R1.H1 := by
  intro n hn
  let ratio (t : ℕ) : ℚ := ∏ j ∈ Finset.range t, (1 + 1 / (Nat.nth Nat.Prime (n - 1 + j) : ℚ))
  let S : Set ℕ := {k | ∃ m : ℕ, Squarefree m ∧ m.minFac = Nat.nth Nat.Prime (n - 1) ∧
    m.primeFactors.card = k ∧ 2 * m < ∑ d ∈ m.divisors, d}
  obtain ⟨t, ht⟩ := tail_product (n - 1)
  obtain ⟨m, hsq, hp, _, ha⟩ := consecutive_witness n hn t ht
  have hne : S.Nonempty := ⟨m.primeFactors.card, m, hsq, hp, rfl, ha⟩
  obtain ⟨w, hwsq, hwp, hcard, hwa⟩ := Nat.sInf_mem hne
  have hr : 2 ≤ ratio (sInf S) := hcard ▸ abundant_support (n := n) hwsq hwp hwa
  change 0 < sInf S ∧ 2 ≤ ratio (sInf S) ∧ ∀ u < sInf S, ratio u < 2
  refine ⟨?_, hr, ?_⟩
  · by_contra! hz
    have he : sInf S = 0 := by omega
    rw [he] at hr
    norm_num [ratio] at hr
  · intro u hu
    apply lt_of_not_ge
    intro h
    obtain ⟨v, hsqv, hpv, hv, hav⟩ := consecutive_witness n hn u h
    have hmem : v.primeFactors.card ∈ S := ⟨v, hsqv, hpv, rfl, hav⟩
    exact (Nat.not_le_of_gt hu) ((Nat.sInf_le hmem).trans hv)
