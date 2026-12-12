import OMAReductions.R_oeis_a365020_R2

-- Reduction oeis-a365020.R2.H1.R1 of step oeis-a365020.R2.H1
-- Credit: @AtTheGallows

/- A finite kernel certificate together with scaling settles the 10000-smooth
case. Independently, a conic gives an explicit family, including prime inputs.
For the remaining primes an exact roots-of-unity filter separates all eleven
frequencies of order dividing 11. H2 asks only for a one-sided estimate on
the other frequencies. This estimate remains open. -/

namespace OMA.R_oeis_a365020_R2_H1_R1

open OMA.S_oeis_a365020 Finset

/-- A conic sufficient for a seven-term representation. Neither the target
nor the triple has to be primitive. The signed parameter z interchanges
two summands when negated. -/
lemma conic_case {p : ℕ} {x d z : ℤ} (hp : (p : ℤ) = x + 16*d)
    (hd : 0 < d) (hx : 16*d < x) (hl : -(25*d) < z) (hr : z < 25*d)
    (he : 4*x^2 = 2101*d^2 + 5*z^2) : IsTerm p := by
  have ident : (p : ℤ)^5 =
      (x-16*d)^5 + (25*d+z)^5 + (25*d-z)^5 + (5*d)^5 + (4*d)^5 + (35*d)^5 + (28*d)^5 := by
    rw [hp]
    linear_combination 10*d*(4149*d^2+4*x^2+5*z^2)*he
  let y : Fin 7 → ℤ := ![x-16*d, 25*d+z, 25*d-z, 5*d, 4*d, 35*d, 28*d]
  have hy : ∀ i, 0 < y i := by
    intro i
    fin_cases i <;> simp [y] <;> omega
  refine ⟨fun i => (y i).toNat, fun i => (by change 0 < (y i).toNat; have := hy i; omega), ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simp only [Int.toNat_of_nonneg (le_of_lt (hy _))]
  simp only [y, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.sum_empty,
    Finset.univ_eq_empty, add_zero]
  rw [ident]
  ring

/-- The sector -s/4 ≤ t ≤ s/9 in a positive definite binary quadratic form.
In particular the parameters s and t need not be large or coprime. -/
lemma quadratic_sector {p : ℕ} (s t : ℤ) (hs : 0 < s) (hl : -s ≤ 4*t) (hr : 9*t ≤ s)
    (hp : (p : ℤ) = 83*s^2 + 100*s*t + 95*t^2) : IsTerm p := by
  refine conic_case (x := 51*(s^2+5*t^2)+100*s*t) (d := 2*(s^2-5*t^2))
    (z := 20*(s^2+5*t^2)+204*s*t) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hp]; ring
  · nlinarith [mul_nonneg (show 0 ≤ s+4*t by omega) (show 0 ≤ s-4*t by omega)]
  · nlinarith [sq_nonneg (3*s+17*t)]
  · nlinarith [mul_nonneg (show 0 ≤ s+4*t by omega) (show 0 ≤ s-4*t by omega),
      mul_nonneg (show 0 ≤ s+4*t by omega) hs.le]
  · nlinarith [mul_nonneg (show 0 ≤ s+4*t by omega) (show 0 ≤ s-9*t by omega),
      mul_nonneg (show 0 ≤ s-9*t by omega) hs.le]
  · ring

/-- Orthogonality for a primitive M-th root, with no primality assumption on M. -/
lemma orthogonal_sum {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (e : ℕ) :
    ∑ r ∈ range M, (ζ ^ r) ^ e = if M ∣ e then (M : ℂ) else 0 := by
  have swap (r : ℕ) : (ζ ^ r) ^ e = (ζ ^ e) ^ r := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp only [swap]
  split
  next hd =>
    rw [(hζ.pow_eq_one_iff_dvd e).mpr hd]
    simp
  next hd =>
    have hne : ζ^e - 1 ≠ 0 := sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd e).mp hd)
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul, zero_mul, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

/-- The seventh power counts ordered representations, allowing repetitions. -/
lemma count_transform {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (p : ℕ) :
    (∑ r ∈ range M, (ζ^r)^(10*p^5) * (∑ a ∈ Ico 1 p, (ζ^r)^(a^5))^7) =
    (M : ℂ) * (((Fintype.piFinset fun _ : Fin 7 => Ico 1 p).filter
      (fun y => M ∣ 10*p^5 + ∑ i, (y i)^5)).card : ℂ) := by
  simp only [Finset.sum_pow', Finset.prod_pow_eq_pow_sum, Finset.mul_sum, ← pow_add]
  rw [Finset.sum_comm]
  simp only [orthogonal_sum hζ]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For the modulus 11*p^5 the congruence has no spurious multiples.
Every base lies in [1,p), so its fifth power is less than p^5. -/
lemma no_alias {p : ℕ} (hp : 0 < p) (y : Fin 7 → ℕ)
    (hy : ∀ i, y i ∈ Ico 1 p) :
    11*p^5 ∣ 10*p^5 + ∑ i, (y i)^5 ↔ p^5 = ∑ i, (y i)^5 := by
  have lt : (∑ i, (y i)^5) < 7*p^5 := by
    have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 7)))
      (f := fun i => (y i)^5) (g := fun _ => p^5) univ_nonempty
      (fun i _ => Nat.pow_lt_pow_left (mem_Ico.mp (hy i)).2 (by decide))
    simpa using h
  have pp : 0 < p^5 := by positivity
  constructor
  · rintro ⟨t,ht⟩
    have ht2 : t < 2 := Nat.lt_of_mul_lt_mul_left (a := 11*p^5) (by omega)
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;> omega
  · intro he
    exact ⟨1, by omega⟩

/- Contribution from the eleven local frequencies. A signed sum of seven
elements of {0,1,-1} can be 1 modulo 11 only by being exactly 1. The four
terms are the possible multiplicities (4,3,0), (3,2,2), (2,1,4), (1,0,6). -/
set_option maxHeartbeats 4000000 in
lemma eleven_eval {z : ℂ} (hz : IsPrimitiveRoot z 11) (u v w : ℂ) :
    (∑ j ∈ range 11, (z^j)^10 * (u * z^j + v * (z^j)^10 + w)^7) =
      11 * (35*u^4*v^3 + 210*u^3*v^2*w^2 + 105*u^2*v*w^4 + 7*u*w^6) := by
  have expand (t : ℂ) :
      t^10 * (u*t + v*t^10 + w)^7 =
        (w^7) * t^10 +
        (7*v*w^6) * t^20 +
        (21*v^2*w^5) * t^30 +
        (35*v^3*w^4) * t^40 +
        (35*v^4*w^3) * t^50 +
        (21*v^5*w^2) * t^60 +
        (7*v^6*w) * t^70 +
        (v^7) * t^80 +
        (7*u*w^6) * t^11 +
        (42*u*v*w^5) * t^21 +
        (105*u*v^2*w^4) * t^31 +
        (140*u*v^3*w^3) * t^41 +
        (105*u*v^4*w^2) * t^51 +
        (42*u*v^5*w) * t^61 +
        (7*u*v^6) * t^71 +
        (21*u^2*w^5) * t^12 +
        (105*u^2*v*w^4) * t^22 +
        (210*u^2*v^2*w^3) * t^32 +
        (210*u^2*v^3*w^2) * t^42 +
        (105*u^2*v^4*w) * t^52 +
        (21*u^2*v^5) * t^62 +
        (35*u^3*w^4) * t^13 +
        (140*u^3*v*w^3) * t^23 +
        (210*u^3*v^2*w^2) * t^33 +
        (140*u^3*v^3*w) * t^43 +
        (35*u^3*v^4) * t^53 +
        (35*u^4*w^3) * t^14 +
        (105*u^4*v*w^2) * t^24 +
        (105*u^4*v^2*w) * t^34 +
        (35*u^4*v^3) * t^44 +
        (21*u^5*w^2) * t^15 +
        (42*u^5*v*w) * t^25 +
        (21*u^5*v^2) * t^35 +
        (7*u^6*w) * t^16 +
        (7*u^6*v) * t^26 +
        (u^7) * t^17 := by
    ring
  simp only [expand, sum_add_distrib, ← mul_sum, orthogonal_sum hz]
  norm_num
  ring

lemma three_residues (a : ℕ) : a^5 % 11 = 0 ∨ a^5 % 11 = 1 ∨ a^5 % 11 = 10 := by
  have h : ∀ b : Fin 11, b.val^5 % 11 = 0 ∨ b.val^5 % 11 = 1 ∨ b.val^5 % 11 = 10 := by
    decide
  rw [Nat.pow_mod]
  exact h ⟨a % 11, Nat.mod_lt a (by decide)⟩

lemma reduce_exp {t : ℂ} (ht : t^11 = 1) (e : ℕ) : t^e = t^(e % 11) := by
  conv_lhs => rw [← Nat.mod_add_div e 11, pow_add, pow_mul, ht, one_pow, mul_one]

lemma signed_class {p : ℕ} (hp : p.Coprime 11) {t : ℂ} (ht : t^11 = 1) (a : ℕ) :
    t^(a^5) = (if a^5 % 11 = p^5 % 11 then t^(p^5) else 0) +
      (if a^5 % 11 = (10*p^5) % 11 then (t^(p^5))^10 else 0) +
      (if a^5 % 11 = 0 then 1 else 0) := by
  have hp0 : p^5 % 11 ≠ 0 := by
    intro heq
    have h11 : Nat.Prime 11 := by decide
    exact (h11.coprime_iff_not_dvd.mp (hp.pow_left 5).symm) (Nat.dvd_of_mod_eq_zero heq)
  have hg := three_residues p
  have ha := three_residues a
  have hm : (10*p^5) % 11 = (10*(p^5 % 11)) % 11 := Nat.mul_mod 10 (p^5) 11
  have hcase : a^5 % 11 = p^5 % 11 ∨ a^5 % 11 = (10*p^5) % 11 ∨ a^5 % 11 = 0 := by omega
  rcases hcase with h|h|h
  · rw [if_pos h, if_neg (by omega), if_neg (by omega), add_zero, add_zero,
        reduce_exp ht (a^5), h, ← reduce_exp ht]
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), zero_add, add_zero,
        reduce_exp ht (a^5), h, ← reduce_exp ht, Nat.mul_comm, pow_mul]
  · rw [if_neg (by omega), if_neg (by omega), if_pos h, zero_add, zero_add,
        reduce_exp ht (a^5), h, pow_zero]

lemma sum_classes {p : ℕ} (hp : p.Coprime 11) {t : ℂ} (ht : t^11 = 1) :
    (∑ a ∈ Ico 1 p, t^(a^5)) =
      (((Ico 1 p).filter fun a => a^5 % 11 = p^5 % 11).card : ℂ) * t^(p^5) +
      (((Ico 1 p).filter fun a => a^5 % 11 = (10*p^5) % 11).card : ℂ) * (t^(p^5))^10 +
      (((Ico 1 p).filter fun a => a^5 % 11 = 0).card : ℂ) := by
  rw [Finset.sum_congr rfl (fun a _ => signed_class hp ht a)]
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Extract and evaluate exactly the subgroup of frequencies of order dividing 11. -/
lemma local_sum {p : ℕ} (hp : 0 < p) (hc : p.Coprime 11) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (11*p^5)) :
    let u : ℝ := ((Ico 1 p).filter fun a => a^5 % 11 = p^5 % 11).card
    let v : ℝ := ((Ico 1 p).filter fun a => a^5 % 11 = (10*p^5) % 11).card
    let w : ℝ := ((Ico 1 p).filter fun a => a^5 % 11 = 0).card
    let K := (range 11).image fun j => p^5*j
    (∑ r ∈ K, (ζ^r)^(10*p^5) * (∑ a ∈ Ico 1 p, (ζ^r)^(a^5))^7).re =
      11 * (35*u^4*v^3 + 210*u^3*v^2*w^2 + 105*u^2*v*w^4 + 7*u*w^6) := by
  intro u v w K
  have h11 : IsPrimitiveRoot (ζ^(p^5)) 11 := hζ.pow (by positivity) (Nat.mul_comm 11 (p^5))
  have hz := h11.pow_of_coprime (p^5) (hc.pow_left 5)
  have inner (j : ℕ) :
      (ζ^(p^5*j))^(10*p^5) * (∑ a ∈ Ico 1 p, (ζ^(p^5*j))^(a^5))^7 =
      (((ζ^(p^5))^(p^5))^j)^10 *
        ((u : ℂ)*((ζ^(p^5))^(p^5))^j + (v : ℂ)*(((ζ^(p^5))^(p^5))^j)^10 + (w : ℂ))^7 := by
    have ht : ((ζ^(p^5))^j)^11 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, h11.pow_eq_one, one_pow]
    have swap : ((ζ^(p^5))^j)^(p^5) = ((ζ^(p^5))^(p^5))^j := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [pow_mul ζ (p^5) j, Nat.mul_comm 10 (p^5), sum_classes hc ht,
        pow_mul _ (p^5) 10, swap]
    simp only [u, v, w, Complex.ofReal_natCast]
  have hi : Set.InjOn (fun j : ℕ => p^5*j) ↑(range 11) := by
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p^5) h
  unfold K
  rw [sum_image hi, sum_congr rfl (fun j _ => inner j), eleven_eval hz]
  exact congrArg Complex.re (show _ = ((11 * (35*u^4*v^3 + 210*u^3*v^2*w^2 +
    105*u^2*v*w^4 + 7*u*w^6) : ℝ) : ℂ) by push_cast; rfl)

/-- Seven positive summands force each base to be strictly smaller than the target. -/
lemma bases_lt {p : ℕ} {y : Fin 7 → ℕ} (hy : ∀ i, 0 < y i)
    (hs : p^5 = ∑ i, (y i)^5) (i : Fin 7) : y i < p := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hjm : j ∈ (univ.erase i) := mem_erase.mpr ⟨hj,mem_univ j⟩
  have hpos : 0 < ∑ x ∈ univ.erase i, (y x)^5 :=
    lt_of_lt_of_le (pow_pos (hy j) 5) (single_le_sum (f := fun x => (y x)^5)
      (fun _ _ => Nat.zero_le _) hjm)
  rw [← add_sum_erase univ (fun x => (y x)^5) (mem_univ i)] at hs
  by_contra! h
  have hle := Nat.pow_le_pow_left h 5
  omega

lemma positive_iff {p : ℕ} (hp : 0 < p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (11*p^5)) :
    0 < (∑ r ∈ range (11*p^5), (ζ^r)^(10*p^5) * (∑ a ∈ Ico 1 p, (ζ^r)^(a^5))^7).re
    ↔ IsTerm p := by
  rw [count_transform hζ]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rw [mul_pos_iff_of_pos_left (by positivity), Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨hy,hd⟩ := mem_filter.mp h
    have hm := Fintype.mem_piFinset.mp hy
    exact ⟨y, fun i => (mem_Ico.mp (hm i)).1, (no_alias hp y hm).mp hd⟩
  · rintro ⟨y,hy,hs⟩
    have hm : ∀ i, y i ∈ Ico 1 p := fun i => mem_Ico.mpr ⟨hy i,bases_lt hy hs i⟩
    exact ⟨y, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hm, (no_alias hp y hm).mpr hs⟩⟩

/-- A sharp one-sided bound, equivalent to existence for each individual prime.
The modulus is chosen large enough for exact recovery and divisible by 11 for
the explicit local term. No estimate of the complementary sum is assumed here. -/
lemma remainder_iff {p : ℕ} (hp : 0 < p) (hc : p.Coprime 11) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (11*p^5)) :
    let u : ℝ := ((Ico 1 p).filter fun a => a^5 % 11 = p^5 % 11).card
    let v : ℝ := ((Ico 1 p).filter fun a => a^5 % 11 = (10*p^5) % 11).card
    let w : ℝ := ((Ico 1 p).filter fun a => a^5 % 11 = 0).card
    let K := (range 11).image (fun j => p^5*j);
    -(11 * (35*u^4*v^3 + 210*u^3*v^2*w^2 + 105*u^2*v*w^4 + 7*u*w^6)) <
      (∑ r ∈ range (11*p^5) \ K, (ζ^r)^(10*p^5) * (∑ a ∈ Ico 1 p, (ζ^r)^(a^5))^7).re
      ↔ IsTerm p := by
  intro u v w K
  have hsub : K ⊆ range (11*p^5) := by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    rw [mem_range, Nat.mul_comm 11]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) (by positivity)
  rw [← positive_iff hp hζ, ← sum_sdiff hsub, Complex.add_re, local_sum hp hc hζ]
  exact neg_lt_iff_pos_add

/-- This entire subgoal is discharged by the accompanying witness table. -/
def H1 : Prop := ∀ n : ℕ, 78 ≤ n → (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 10000) → IsTerm n

/-- Bound the complementary frequencies on primes outside the conic family. -/
def H2 : Prop := ∀ p : ℕ, 10000 < p → p.Prime →
    (¬ ∃ x d z : ℤ, (p : ℤ) = x + 16*d ∧ 0 < d ∧ 16*d < x ∧
      -(25*d) < z ∧ z < 25*d ∧ 4*x^2 = 2101*d^2 + 5*z^2) →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (11*p^5) →
    let u : ℝ := ((Ico 1 p).filter fun a => a^5 % 11 = p^5 % 11).card
    let v : ℝ := ((Ico 1 p).filter fun a => a^5 % 11 = (10*p^5) % 11).card
    let w : ℝ := ((Ico 1 p).filter fun a => a^5 % 11 = 0).card
    let K := (range 11).image (fun j => p^5*j);
    -(11 * (35*u^4*v^3 + 210*u^3*v^2*w^2 + 105*u^2*v*w^4 + 7*u*w^6)) <
      (∑ r ∈ range (11*p^5) \ K, (ζ^r)^(10*p^5) * (∑ a ∈ Ico 1 p, (ζ^r)^(a^5))^7).re

theorem main : H1 → H2 → OMA.R_oeis_a365020_R2.H1 := by
  intro h₁ h₂ p hlo hp
  by_cases hb : p ≤ 10000
  · exact h₁ p hlo (fun _ _ hd => (Nat.le_of_dvd hp.pos hd).trans hb)
  by_cases h : ∃ x d z : ℤ, (p : ℤ) = x + 16*d ∧ 0 < d ∧ 16*d < x ∧
      -(25*d) < z ∧ z < 25*d ∧ 4*x^2 = 2101*d^2 + 5*z^2
  · obtain ⟨x,d,z,he,hd,hx,hl,hr,hc⟩ := h
    exact conic_case he hd hx hl hr hc
  have hc := (Nat.coprime_primes hp (by decide : Nat.Prime 11)).mpr (by omega)
  have hζ := Complex.isPrimitiveRoot_exp (11*p^5) (by have := hp.pos; positivity)
  exact (remainder_iff hp.pos hc hζ).mp (h₂ p (by omega) hp h _ hζ)

end OMA.R_oeis_a365020_R2_H1_R1
