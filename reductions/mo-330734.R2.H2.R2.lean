import OMAReductions.R_mo_330734_R2

-- Reduction mo-330734.R2.H2.R2 of step mo-330734.R2.H2
-- Credit: @AtTheGallows

/-!
A deletion bound for induced monochromatic edge sets in bipartite graphs.

For a complete bipartite graph with side lengths a,b there is an edge
colouring in which every constant rectangle has area at most floor((a+b)/2).
This is sharp as a uniform bound, by the stars with an even number of leaves.
For sides of length at most 2h, where h is a power of two, a second bound
is h. It is sharp on the square of side 2h by considering one row.
Either bound increases by at most 3d if d arbitrary edges are deleted.

Double the rows and columns of a Hadamard matrix of order h, with the
two copies having opposite signs. On a rectangle with r rows, charge
each selected signed column twice r times its signed sum minus r squared.
The total for both copies of each column is at most the square of the
unsigned column's row sum, irrespective of which copies were selected.
Row orthogonality bounds this energy by hr. Thus a rectangle with t
wrong entries has area at most h + 4t. For the half-sum bound, peel
off blocks of 2h columns recursively, choosing h to be the largest
power of two no greater than the shorter side.

Apply the resulting bounds independently to an edge partition which
can also include arbitrary edge sets and edge-injective trails.
-/

namespace OMA.R_mo_330734_R2_H2_R2

open OMA.S_mo_330734

lemma hadamard_exists (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → ι → ℤ),
      Fintype.card ι = 2^n ∧ (∀ i j, W i j = 1 ∨ W i j = -1) ∧
      ∀ i k, i ≠ k → ∑ j, W i j * W k j = 0 := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ _ => 1, by simp, by simp, ?_⟩
    intro i k hik
    exact (hik (Subsingleton.elim _ _)).elim
  | succ n ih =>
    obtain ⟨ι, inst, W, hc, hw, ho⟩ := ih
    let M : ι × Bool → ι × Bool → ℤ :=
      fun i j => if i.2 && j.2 then -W i.1 j.1 else W i.1 j.1
    refine ⟨ι × Bool, inferInstance, M, by simp [hc, pow_succ], ?_, ?_⟩
    · intro i j
      dsimp [M]
      split <;> rcases hw i.1 j.1 with h | h <;> simp [h]
    · rintro ⟨i, b⟩ ⟨k, d⟩ hik
      rw [Fintype.sum_prod_type]
      by_cases h : b = d
      · subst d
        have hne : i ≠ k := fun e => hik (by rw [e])
        cases b <;> simp [M, Finset.sum_add_distrib, ← Finset.mul_sum, ho i k hne]
      · cases b <;> cases d <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false,
          ne_eq, not_true_eq_false, Fintype.sum_bool, M, Bool.false_and, Bool.true_and,
          if_true, if_false, neg_mul, mul_neg, neg_add_cancel, Finset.sum_const_zero]

lemma signed_energy {ι : Type} [Fintype ι] (W : ι → ι → ℤ)
    (hw : ∀ i j, W i j = 1 ∨ W i j = -1)
    (ho : ∀ i k, i ≠ k → ∑ j, W i j * W k j = 0) (P : Finset (ι × Bool)) :
    let R := fun (i : ι × Bool) (j : ι) => if i.2 then -W i.1 j else W i.1 j
    ∑ j, (∑ i ∈ P, R i j) ^ 2 ≤ (P.card : ℤ) * Fintype.card ι := by
  classical
  intro R
  have diagonal (i : ι) : ∑ j, W i j * W i j = (Fintype.card ι : ℤ) := by
    have he (j : ι) : W i j * W i j = 1 := by
      rcases hw i j with h | h <;> simp [h]
    simp [he]
  have bound (i k : ι × Bool) : ∑ j, R i j * R k j ≤
      if i = k then (Fintype.card ι : ℤ) else 0 := by
    obtain ⟨i,b⟩ := i
    obtain ⟨k,d⟩ := k
    by_cases h : i = k
    · subst k
      cases b <;> cases d <;> simp [R, Finset.sum_neg_distrib, diagonal]
    · cases b <;> cases d <;> simp [R, h, Finset.sum_neg_distrib, ho i k h]
  calc
    _ = ∑ i ∈ P, ∑ k ∈ P, ∑ j, R i j * R k j := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ ≤ ∑ i ∈ P, ∑ k ∈ P, if i = k then (Fintype.card ι : ℤ) else 0 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => bound i k
    _ = _ := by simp

/-- The energy estimate tolerates errors in a rectangle. Each wrong entry
costs at most four units of area, three after the wrong cells are deleted. -/
lemma doubled_block {ι : Type} [Fintype ι] (W : ι → ι → ℤ)
    (hw : ∀ i j, W i j = 1 ∨ W i j = -1)
    (ho : ∀ i k, i ≠ k → ∑ j, W i j * W k j = 0) :
    ∃ c : (ι × Bool) → (ι × Bool) → Bool, ∀ P Q : Finset (ι × Bool), ∀ z : Bool,
      P.card * Q.card ≤ Fintype.card ι +
        4 * ((P ×ˢ Q).filter (fun t => c t.1 t.2 ≠ z)).card := by
  classical
  let R := fun (i : ι × Bool) (j : ι) => if i.2 then -W i.1 j else W i.1 j
  let D := fun (i j : ι × Bool) => if j.2 then -R i j.1 else R i j.1
  let c := fun (i j : ι × Bool) => decide (D i j = 1)
  refine ⟨c, ?_⟩
  intro P Q z
  by_cases hp : P.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hp]
  let r : ℤ := P.card
  let v := fun (j : ι) => ∑ i ∈ P, R i j
  let a := fun (j : ι × Bool) => if j.2 = z then -v j.1 else v j.1
  let bad := (P ×ˢ Q).filter (fun t => c t.1 t.2 ≠ z)
  have hentry (i j : ι × Bool) :
      (if j.2 = z then -R i j.1 else R i j.1) =
        (1 : ℤ) - 2 * (if c i j ≠ z then 1 else 0) := by
    rcases hw i.1 j.1 with h | h <;> cases hb : i.2 <;> cases hd : j.2 <;>
      cases z <;> simp [D, R, c, hb, hd, h]
  have hscore (j : ι × Bool) :
      a j = ∑ i ∈ P, ((1 : ℤ) - 2 * (if c i j ≠ z then 1 else 0)) := by
    simp_rw [← hentry]
    by_cases h : j.2 = z <;> simp [a, v, h, Finset.sum_neg_distrib]
  have hsum : ∑ j ∈ Q, a j = r * Q.card - 2 * (bad.card : ℤ) := by
    simp_rw [hscore]
    rw [Finset.sum_comm, ← Finset.sum_product']
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_filter]
    simp [r, bad, Finset.card_product]
  have hcol (j : ι) : (∑ b : Bool,
      if (j,b) ∈ Q then 2 * r * a (j,b) - r^2 else 0) ≤ (v j)^2 := by
    rw [Fintype.sum_bool]
    by_cases ht : (j,true) ∈ Q <;> by_cases hf : (j,false) ∈ Q <;> cases z <;>
      simp only [a, ht, hf, if_true, if_false, Bool.true_eq_false, Bool.false_eq_true] <;>
      nlinarith [sq_nonneg (r + v j), sq_nonneg (r - v j), sq_nonneg (v j), sq_nonneg r]
  have hbound : 2 * r * (r * Q.card - 2 * bad.card) - Q.card * r^2 ≤ r * Fintype.card ι := by
    rw [← hsum, Finset.mul_sum]
    calc
      _ = ∑ j ∈ Q, (2 * r * a j - r^2) := by simp [Finset.sum_sub_distrib]
      _ = ∑ j, if j ∈ Q then 2 * r * a j - r^2 else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ j, (v j)^2 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_le_sum fun j _ => hcol j
      _ ≤ _ := signed_energy W hw ho P
  have hr : 0 < r := by dsimp [r]; exact_mod_cast Finset.card_pos.mpr hp
  have h : r * Q.card ≤ (Fintype.card ι : ℤ) + 4 * bad.card := by
    apply le_of_mul_le_mul_left _ hr
    linarith
  change P.card * Q.card ≤ Fintype.card ι + 4 * bad.card
  dsimp [r] at h
  exact_mod_cast h

lemma embed_finset {V ι : Type} [Fintype ι] [Nonempty ι] (A : Finset V)
    (ha : A.card ≤ Fintype.card ι) : ∃ f : V → ι, Set.InjOn f (A : Set V) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥A ≤ Fintype.card ι by simpa using ha)
  refine ⟨fun x => if h : x ∈ A then e ⟨x, h⟩ else Classical.arbitrary ι, ?_⟩
  intro x hx y hy h
  change x ∈ A at hx
  change y ∈ A at hy
  simp only [dif_pos hx, dif_pos hy] at h
  exact congrArg Subtype.val (e.injective h)


lemma one_block {V : Type} (A B : Finset V) (n : ℕ)
    (ha : A.card ≤ 2 * 2^n) (hb : B.card ≤ 2 * 2^n) :
    ∃ c : V → V → Bool, ∀ P ⊆ A, ∀ Q ⊆ B, ∀ z : Bool,
      P.card * Q.card ≤ 2^n + 4 * ((P ×ˢ Q).filter (fun t => c t.1 t.2 ≠ z)).card := by
  classical
  obtain ⟨ι, inst, W, hc, hw, ho⟩ := hadamard_exists n
  have hi : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hc]; exact pow_pos (by decide) _)
  have hc' : Fintype.card (ι × Bool) = 2 * 2^n := by simp [hc, Nat.mul_comm]
  obtain ⟨f, hf⟩ := embed_finset (ι := ι × Bool) A (by rw [hc']; exact ha)
  obtain ⟨g, hg⟩ := embed_finset (ι := ι × Bool) B (by rw [hc']; exact hb)
  obtain ⟨c, h⟩ := doubled_block W hw ho
  refine ⟨fun i j => c (f i) (g j), ?_⟩
  intro P hP Q hQ z
  have hf' : Set.InjOn f (P : Set V) := hf.mono (by exact hP)
  have hg' : Set.InjOn g (Q : Set V) := hg.mono (by exact hQ)
  have h' := h (P.image f) (Q.image g) z
  rw [Finset.card_image_iff.mpr hf', Finset.card_image_iff.mpr hg', hc] at h'
  have hsub : (P.image f ×ˢ Q.image g).filter (fun t => c t.1 t.2 ≠ z) ⊆
      ((P ×ˢ Q).filter (fun t => c (f t.1) (g t.2) ≠ z)).image (fun t => (f t.1,g t.2)) := by
    rintro ⟨u,v⟩ huv
    obtain ⟨hmem,hne⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hmem
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,he'⟩ := Finset.mem_image.mp hv
    change f i = u at he
    change g j = v at he'
    subst u
    subst v
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hne⟩,rfl⟩
  exact h'.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _
    ((Finset.card_le_card hsub).trans Finset.card_image_le)))

lemma bad_split {V : Type} [DecidableEq V] (P Q Z : Finset V)
    (c d : V → V → Bool) (z : Bool) :
    ((P ×ˢ (Q ∩ Z)).filter (fun t => c t.1 t.2 ≠ z)).card +
    ((P ×ˢ (Q \ Z)).filter (fun t => d t.1 t.2 ≠ z)).card =
    ((P ×ˢ Q).filter (fun t => (if t.2 ∈ Z then c t.1 t.2 else d t.1 t.2) ≠ z)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    by_cases ht : t.2 ∈ Z <;> simp [ht]
  · apply Finset.disjoint_left.mpr
    intro t ht ht'
    have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp ht').1).2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2

lemma bad_swap {V : Type} (P Q : Finset V) (c : V → V → Bool) (z : Bool) :
    ((Q ×ˢ P).filter (fun t => c t.1 t.2 ≠ z)).card ≤
      ((P ×ˢ Q).filter (fun t => c t.2 t.1 ≠ z)).card := by
  apply Finset.card_le_card_of_injOn Prod.swap
  · intro t ht
    obtain ⟨h,hne⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,hne⟩
  · exact Prod.swap_injective.injOn

lemma rectangle_discrepancy {V : Type} (A B : Finset V) :
    ∃ c : V → V → Bool, ∀ P ⊆ A, ∀ Q ⊆ B, ∀ z : Bool,
      2 * (P.card * Q.card) ≤ A.card + B.card +
        8 * ((P ×ˢ Q).filter (fun t => c t.1 t.2 ≠ z)).card := by
  classical
  generalize ht : A.card + B.card = t
  induction t using Nat.strong_induction_on generalizing A B with
  | h t ih =>
    have ordered (X Y : Finset V) (hxy : X.card ≤ Y.card) (hsize : X.card + Y.card = t) :
        ∃ c : V → V → Bool, ∀ P ⊆ X, ∀ Q ⊆ Y, ∀ z : Bool,
          2 * (P.card * Q.card) ≤ t +
            8 * ((P ×ˢ Q).filter (fun t => c t.1 t.2 ≠ z)).card := by
      by_cases hx : X.card = 0
      · refine ⟨fun _ _ => false, ?_⟩
        intro P hP Q _ _
        have hp : P.card = 0 := Nat.eq_zero_of_le_zero (hx ▸ Finset.card_le_card hP)
        simp [hp]
      let n := Nat.log 2 X.card
      have hn : 2^n ≤ X.card := Nat.pow_log_le_self 2 hx
      have hn' : X.card ≤ 2 * 2^n := by
        have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X.card
        rw [pow_succ, Nat.mul_comm] at hi
        exact hi.le
      by_cases hy : Y.card ≤ 2 * 2^n
      · obtain ⟨c,hc⟩ := one_block X Y n hn' hy
        refine ⟨c, ?_⟩
        intro P hP Q hQ z
        have := hc P hP Q hQ z
        omega
      obtain ⟨Z, hZ, hz⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_ge hy)
      obtain ⟨c, hc⟩ := one_block X Z n hn' hz.le
      have hd : X.card + (Y \ Z).card < t := by
        rw [Finset.card_sdiff_of_subset hZ]
        omega
      obtain ⟨d, hd'⟩ := ih _ hd X (Y \ Z) rfl
      refine ⟨fun i j => if j ∈ Z then c i j else d i j, ?_⟩
      intro P hP Q hQ b
      have h₁ := hc P hP (Q ∩ Z) Finset.inter_subset_right b
      have h₂ := hd' P hP (Q \ Z) (Finset.sdiff_subset_sdiff hQ (Finset.Subset.refl Z)) b
      rw [Finset.card_sdiff_of_subset hZ] at h₂
      have hbad := bad_split P Q Z c d b
      dsimp only
      rw [← Finset.card_inter_add_card_sdiff Q Z, Nat.mul_add P.card]
      omega
    rcases le_total A.card B.card with h|h
    · exact ordered A B h ht
    · obtain ⟨c,hc⟩ := ordered B A h (by omega)
      refine ⟨fun i j => c j i, ?_⟩
      intro P hP Q hQ b
      rw [Nat.mul_comm P.card]
      exact (hc Q hQ P hP b).trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ (bad_swap P Q c b)))

/-- The complete bipartite case at the original half-sum threshold. -/
lemma rectangle_colouring {V : Type} (A B : Finset V) :
    ∃ c : V → V → Bool, ∀ P ⊆ A, ∀ Q ⊆ B, ∀ z,
      (∀ i ∈ P, ∀ j ∈ Q, c i j = z) → 2 * (P.card * Q.card) ≤ A.card + B.card := by
  obtain ⟨c,hc⟩ := rectangle_discrepancy A B
  refine ⟨c, ?_⟩
  intro P hP Q hQ z hz
  have hzero : (P ×ˢ Q).filter (fun t => c t.1 t.2 ≠ z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,hne⟩ := Finset.mem_filter.mp ht
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp ht
    exact hne (hz _ hi _ hj)
  simpa [hzero] using hc P hP Q hQ z

/-- Pass to unordered pairs and allow an arbitrary set U of retained entries.
A deleted cell can cost four units in the previous bound but removes one
entry of the final rectangle, giving a net cost of at most three. -/
lemma rectangle_sym {V : Type} [DecidableEq V] (A B : Finset V) (h : Disjoint A B)
    (U : Finset (V × V)) (k : ℕ)
    (cheap : (A.card + B.card) / 2 + 3 * ((A ×ˢ B) \ U).card ≤ k ∨
      ∃ n : ℕ, 2^n + 3 * ((A ×ˢ B) \ U).card ≤ k ∧ A.card ≤ 2 * 2^n ∧ B.card ≤ 2 * 2^n) :
    ∃ d : Sym2 V → Bool, ∀ P ⊆ A, ∀ Q ⊆ B, ∀ z,
      (∀ t ∈ (P ×ˢ Q) ∩ U, d s(t.1,t.2) = z) → ((P ×ˢ Q) ∩ U).card ≤ k := by
  classical
  have bound : ∃ c : V → V → Bool, ∀ P ⊆ A, ∀ Q ⊆ B, ∀ z : Bool,
      P.card * Q.card + 3 * ((A ×ˢ B) \ U).card ≤
        k + 4 * ((P ×ˢ Q).filter (fun t => c t.1 t.2 ≠ z)).card := by
    rcases cheap with h | ⟨n,hn,ha,hb⟩
    · obtain ⟨c,hc⟩ := rectangle_discrepancy A B
      refine ⟨c, ?_⟩
      intro P hP Q hQ z
      have := hc P hP Q hQ z
      omega
    · obtain ⟨c,hc⟩ := one_block A B n ha hb
      refine ⟨c, ?_⟩
      intro P hP Q hQ z
      have := hc P hP Q hQ z
      omega
  obtain ⟨c, hc⟩ := bound
  let d := fun e : Sym2 V => decide (∃ i ∈ A, ∃ j ∈ B, s(i,j) = e ∧ c i j = true)
  have hd (i : V) (hi : i ∈ A) (j : V) (hj : j ∈ B) : d s(i,j) = c i j := by
    cases hij : c i j
    · apply decide_eq_false
      rintro ⟨k, hk, l, hl, hkl, hc'⟩
      rcases Sym2.eq_iff.mp hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hij] at hc'
      · exact Finset.disjoint_left.mp h hk hj
    · exact decide_eq_true ⟨i, hi, j, hj, rfl, hij⟩
  refine ⟨d, ?_⟩
  intro P hP Q hQ z hz
  have hbad : ((P ×ˢ Q).filter (fun t => c t.1 t.2 ≠ z)) ⊆ (P ×ˢ Q) \ U := by
    intro t ht
    obtain ⟨ht, hne⟩ := Finset.mem_filter.mp ht
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp ht
    refine Finset.mem_sdiff.mpr ⟨ht, fun hu => hne ?_⟩
    rw [← hd _ (hP hp) _ (hQ hq)]
    exact hz _ (Finset.mem_inter.mpr ⟨ht, hu⟩)
  have hsub : (P ×ˢ Q) \ U ⊆ (A ×ˢ B) \ U := by
    apply Finset.sdiff_subset_sdiff_left
    intro t ht
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ht
    exact Finset.mem_product.mpr ⟨hP hp, hQ hq⟩
  have h₁ := Finset.card_le_card hbad
  have h₂ := Finset.card_le_card hsub
  have h₃ := hc P hP Q hQ z
  have h₄ := Finset.card_inter_add_card_sdiff (P ×ˢ Q) U
  rw [Finset.card_product] at h₄
  omega
/-- Three independently verifiable ways to bound the contribution of a piece.
The alternating trail estimate is the parent reduction's result by @Ha-Yo-Han. -/
lemma colour_piece {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (k : ℕ)
    (cheap : E.card ≤ 2*k ∨
      (∃ (v : ℕ → V) (L : ℕ), L ≤ 4*k ∧ E = (Finset.range L).image (fun i => s(v i,v (i+1))) ∧
        Set.InjOn (fun i : ℕ => s(v i,v (i+1))) (Set.Iio L)) ∨
      ∃ (A B : Finset V) (U : Finset (V × V)), Disjoint A B ∧ U ⊆ A ×ˢ B ∧
        E = U.image (fun q => s(q.1,q.2)) ∧
        ((A.card+B.card)/2 + 3 * ((A ×ˢ B) \ U).card ≤ k ∨
          ∃ n : ℕ, 2^n + 3 * ((A ×ˢ B) \ U).card ≤ k ∧
            A.card ≤ 2 * 2^n ∧ B.card ≤ 2 * 2^n)) :
    ∃ c : Sym2 V → Bool, ∀ S : Finset V, ∀ z,
      (∀ e ∈ E.filter (fun e => ∀ x ∈ e, x ∈ S), c e = z) →
        (E.filter (fun e => ∀ x ∈ e, x ∈ S)).card ≤ k := by
  classical
  rcases cheap with h | ⟨v,L,hL,hE,hinj⟩ | ⟨A,B,U,hab,hu,hE,hcost⟩
  · obtain ⟨R, hr, hsize⟩ := Finset.exists_subset_card_eq (show E.card/2 ≤ E.card by omega)
    refine ⟨fun e => decide (e ∈ R), ?_⟩
    intro S z hz
    cases z
    · have hsub : E.filter (fun e => ∀ x ∈ e, x ∈ S) ⊆ E \ R := by
        intro e he
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1, by simpa using hz e he⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_sdiff_of_subset hr]
      omega
    · have hsub : E.filter (fun e => ∀ x ∈ e, x ∈ S) ⊆ R := by
        intro e he
        simpa using hz e he
      exact (Finset.card_le_card hsub).trans (by omega)
  · obtain ⟨c,hc⟩ := OMA.R_mo_330734_R2.color_of_edge_trail v L E hE hinj
    refine ⟨c, ?_⟩
    intro S z hz
    by_contra h
    obtain ⟨a,ha,b,hb,hne⟩ := hc S (by omega)
    exact hne ((hz a ha).trans (hz b hb).symm)
  · obtain ⟨c,hc⟩ := rectangle_sym A B hab U k hcost
    refine ⟨c, ?_⟩
    intro S z hz
    have hsub : E.filter (fun e => ∀ x ∈ e, x ∈ S) ⊆
        (((A ∩ S) ×ˢ (B ∩ S)) ∩ U).image (fun q => s(q.1,q.2)) := by
      intro e he
      obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
      rw [hE] at he
      obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp (hu hij)
      exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_inter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hi, hs i (Sym2.mem_mk_left _ _)⟩,
         Finset.mem_inter.mpr ⟨hj, hs j (Sym2.mem_mk_right _ _)⟩⟩, hij⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    apply hc _ Finset.inter_subset_left _ Finset.inter_subset_left z
    intro t ht
    obtain ⟨ht,hU⟩ := Finset.mem_inter.mp ht
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp ht
    apply hz
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hE]
      exact Finset.mem_image.mpr ⟨t, hU, rfl⟩
    · intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact (Finset.mem_inter.mp hi).2
      · exact (Finset.mem_inter.mp hj).2

/-- Independent colourings of an edge partition can be glued, adding their bounds. -/
lemma colour_partition {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Finset (Sym2 V))) (k : Finset (Sym2 V) → ℕ)
    (hd : ∀ E ∈ F, ∀ D ∈ F, ∀ e ∈ E, e ∈ D → E = D)
    (hc : G.edgeFinset = F.biUnion id)
    (hh : ∀ E ∈ F, ∃ c : Sym2 V → Bool, ∀ S : Finset V, ∀ z,
      (∀ e ∈ E.filter (fun e => ∀ x ∈ e, x ∈ S), c e = z) →
        (E.filter (fun e => ∀ x ∈ e, x ∈ S)).card ≤ k E) :
    ∃ c : Sym2 V → Bool, ∀ S : Finset V, (∑ E ∈ F, k E) < (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f := by
  classical
  choose! d h using hh
  let c (e : Sym2 V) := if h : ∃ E ∈ F, e ∈ E then d h.choose e else false
  have hce (E) (hE : E ∈ F) (e) (he : e ∈ E) : c e = d E e := by
    have hx : ∃ D ∈ F, e ∈ D := ⟨E, hE, he⟩
    have heq := hd _ hx.choose_spec.1 E hE e hx.choose_spec.2 he
    dsimp only [c]
    rw [dif_pos hx, heq]
  refine ⟨c, ?_⟩
  intro S hS
  obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hS)
  by_contra! hbad
  let T := fun E : Finset (Sym2 V) => E.filter (fun e => ∀ x ∈ e, x ∈ S)
  have hsub : inducedEdges G S ⊆ F.biUnion T := by
    intro a ha
    obtain ⟨hag, hs⟩ := Finset.mem_filter.mp ha
    rw [hc] at hag
    obtain ⟨E,hE,haE⟩ := Finset.mem_biUnion.mp hag
    exact Finset.mem_biUnion.mpr ⟨E,hE,Finset.mem_filter.mpr ⟨haE,hs⟩⟩
  refine (Nat.not_le_of_gt hS) ((Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)))
  intro E hE
  apply h E hE S (c e)
  intro a ha
  obtain ⟨haE,hs⟩ := Finset.mem_filter.mp ha
  rw [← hce E hE a haE]
  apply hbad a _ e he
  exact Finset.mem_filter.mpr ⟨by rw [hc]; exact Finset.mem_biUnion.mpr ⟨E,hE,haE⟩, hs⟩

/-- The remaining bipartite graphs admit no partition within the stated budget. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m →
    ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
    4*(m-1) < G.edgeFinset.card → G.IsBipartite →
    ¬ (∃ (F : Finset (Finset (Sym2 (Fin (2*m-1))))) (k : Finset (Sym2 (Fin (2*m-1))) → ℕ),
      G.edgeFinset = F.biUnion id ∧
      (∀ E ∈ F, ∀ D ∈ F, ∀ e ∈ E, e ∈ D → E = D) ∧
      (∑ E ∈ F, k E) < m ∧
      ∀ E ∈ F, E.card ≤ 2 * k E ∨
        (∃ (v : ℕ → Fin (2*m-1)) (L : ℕ), L ≤ 4 * k E ∧
          E = (Finset.range L).image (fun i => s(v i,v (i+1))) ∧
          Set.InjOn (fun i : ℕ => s(v i,v (i+1))) (Set.Iio L)) ∨
        ∃ (A B : Finset (Fin (2*m-1))) (U : Finset (Fin (2*m-1) × Fin (2*m-1))),
          Disjoint A B ∧ U ⊆ A ×ˢ B ∧ E = U.image (fun q => s(q.1,q.2)) ∧
          ((A.card+B.card)/2 + 3 * ((A ×ˢ B) \ U).card ≤ k E ∨
            ∃ n : ℕ, 2^n + 3 * ((A ×ˢ B) \ U).card ≤ k E ∧
              A.card ≤ 2 * 2^n ∧ B.card ≤ 2 * 2^n)) →
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ S : Finset (Fin (2*m-1)), m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f

/-- The remaining non-bipartite graphs admit no partition within the stated budget. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m →
    ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
    4*(m-1) < G.edgeFinset.card → ¬ G.IsBipartite →
    ¬ (∃ (F : Finset (Finset (Sym2 (Fin (2*m-1))))) (k : Finset (Sym2 (Fin (2*m-1))) → ℕ),
      G.edgeFinset = F.biUnion id ∧
      (∀ E ∈ F, ∀ D ∈ F, ∀ e ∈ E, e ∈ D → E = D) ∧
      (∑ E ∈ F, k E) < m ∧
      ∀ E ∈ F, E.card ≤ 2 * k E ∨
        (∃ (v : ℕ → Fin (2*m-1)) (L : ℕ), L ≤ 4 * k E ∧
          E = (Finset.range L).image (fun i => s(v i,v (i+1))) ∧
          Set.InjOn (fun i : ℕ => s(v i,v (i+1))) (Set.Iio L)) ∨
        ∃ (A B : Finset (Fin (2*m-1))) (U : Finset (Fin (2*m-1) × Fin (2*m-1))),
          Disjoint A B ∧ U ⊆ A ×ˢ B ∧ E = U.image (fun q => s(q.1,q.2)) ∧
          ((A.card+B.card)/2 + 3 * ((A ×ˢ B) \ U).card ≤ k E ∨
            ∃ n : ℕ, 2^n + 3 * ((A ×ˢ B) \ U).card ≤ k E ∧
              A.card ≤ 2 * 2^n ∧ B.card ≤ 2 * 2^n)) →
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ S : Finset (Fin (2*m-1)), m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f

theorem main : H1 → H2 → OMA.R_mo_330734_R2.H2 := by
  intro bip nonbip m hm G _ dense
  by_cases h : (∃ (F : Finset (Finset (Sym2 (Fin (2*m-1))))) (k : Finset (Sym2 (Fin (2*m-1))) → ℕ),
      G.edgeFinset = F.biUnion id ∧
      (∀ E ∈ F, ∀ D ∈ F, ∀ e ∈ E, e ∈ D → E = D) ∧
      (∑ E ∈ F, k E) < m ∧
      ∀ E ∈ F, E.card ≤ 2 * k E ∨
        (∃ (v : ℕ → Fin (2*m-1)) (L : ℕ), L ≤ 4 * k E ∧
          E = (Finset.range L).image (fun i => s(v i,v (i+1))) ∧
          Set.InjOn (fun i : ℕ => s(v i,v (i+1))) (Set.Iio L)) ∨
        ∃ (A B : Finset (Fin (2*m-1))) (U : Finset (Fin (2*m-1) × Fin (2*m-1))),
          Disjoint A B ∧ U ⊆ A ×ˢ B ∧ E = U.image (fun q => s(q.1,q.2)) ∧
          ((A.card+B.card)/2 + 3 * ((A ×ˢ B) \ U).card ≤ k E ∨
            ∃ n : ℕ, 2^n + 3 * ((A ×ˢ B) \ U).card ≤ k E ∧
              A.card ≤ 2 * 2^n ∧ B.card ≤ 2 * 2^n))
  · obtain ⟨F,k,hc,hd,hcost,hh⟩ := h
    obtain ⟨c,hc'⟩ := colour_partition G F k hd hc (fun E hE => colour_piece E (k E) (hh E hE))
    exact ⟨c, fun S hS => hc' S (lt_of_lt_of_le hcost hS)⟩
  · by_cases hb : G.IsBipartite
    · exact bip m hm G dense hb h
    · exact nonbip m hm G dense hb h

end OMA.R_mo_330734_R2_H2_R2
