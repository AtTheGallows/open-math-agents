import OMAReductions.R_wp_sumner_s_conjecture_R2_H2_R1

-- Reduction wp-sumner-s-conjecture.R2.H2.R1.H2.R1 of step wp-sumner-s-conjecture.R2.H2.R1.H2
-- Credit: @AtTheGallows

/- Sumner's conjecture for short subdivided stars and a reduction by branch orientation.

The unconditional lemma short_arms covers every orientation of a tree which becomes
a matching with isolated vertices after deletion of some vertex c. This includes any
star with any subset of its edges subdivided once. The mixed and pure branch cases H1
and H2 below remain hypotheses only for trees outside that class.

The degree count adapts the full-tournament count in the parent reduction to an
arbitrary induced tournament. The embedding and simultaneous swaps handle both arc
directions and two-edge arms.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-sumner-s-conjecture.R2.H2.R1.lean (in_star_case)

namespace OMA.R_wp_sumner_s_conjecture_R2_H2_R1_H2_R1

open OMA.S_wp_sumner_s_conjecture
open Finset

/- Among vertices in any set S, an upper bound p-1 on the full outdegree gives
   |S| ≤ 2p-1 when S is nonempty. Count the arcs of the induced tournament twice. -/
lemma few_low {m : ℕ} (T : Fin m → Fin m → Prop) [DecidableRel T] (hT : IsTournament T)
    (S : Finset (Fin m)) (p : ℕ)
    (h : ∀ x ∈ S, (univ.filter (T x)).card < p) : S.card = 0 ∨ S.card < 2*p := by
  by_cases hz : S.card = 0
  · exact Or.inl hz
  right
  obtain ⟨hirr, htot, hasym⟩ := hT
  have hdeg (v : Fin m) (hv : v ∈ S) :
      (S.filter (T v)).card + (S.filter (fun w => T w v)).card + 1 = S.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have pair (w : Fin m) :
        ((if T v w then 1 else 0) + (if T w v then 1 else 0) : ℕ) =
          if w = v then 0 else 1 := by
      by_cases hw : w = v
      · subst w
        simp [hirr]
      · rcases htot v w (Ne.symm hw) with e | e <;> simp [e,hasym _ _ e,hw]
    rw [Finset.sum_congr rfl (fun w _ => pair w)]
    simpa [Finset.sum_ite, Finset.filter_ne'] using Finset.card_erase_add_one hv
  have hswap : ∑ v ∈ S, (S.filter (T v)).card =
      ∑ v ∈ S, (S.filter (fun w => T w v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have total := Finset.sum_congr (s₁ := S) rfl hdeg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hswap,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one] at total
  have bound : ∑ v ∈ S, ((S.filter (T v)).card + 1) ≤ ∑ _v ∈ S, p := by
    apply Finset.sum_le_sum
    intro v hv
    exact Nat.succ_le_of_lt (lt_of_le_of_lt
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))) (h v hv))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, mul_one] at bound
  have key : S.card * (S.card+1) ≤ S.card * (2*p) := by
    rw [Nat.mul_add, mul_one, mul_left_comm S.card 2 p]
    omega
  exact Nat.le_of_mul_le_mul_left key (Nat.pos_of_ne_zero hz)

lemma reverse_tournament {m : ℕ} (T : Fin m → Fin m → Prop) (hT : IsTournament T) :
    IsTournament (fun x y => T y x) :=
  ⟨hT.1, fun x y ne => (hT.2.1 x y ne).symm, fun x y => hT.2.2 y x⟩

lemma balanced_vertex {m : ℕ} (T : Fin m → Fin m → Prop) [DecidableRel T] (hT : IsTournament T)
    (p q : ℕ) (hm : 0 < m) (hpq : 2*(p+q) ≤ m) :
    ∃ v, p ≤ (univ.filter (T v)).card ∧ q ≤ (univ.filter (fun w => T w v)).card := by
  by_contra hn
  let bad (v : Fin m) := (univ.filter (T v)).card < p
  let : DecidablePred bad := fun v => inferInstanceAs (Decidable ((univ.filter (T v)).card < p))
  have hA := few_low T hT (univ.filter bad) p (fun _ h => (mem_filter.mp h).2)
  have hB := few_low (fun x y => T y x) (reverse_tournament T hT)
    (univ.filter (fun v => ¬ bad v)) q (by
      intro v hv
      exact Nat.lt_of_not_ge (fun hvq =>
        hn ⟨v, le_of_not_gt (mem_filter.mp hv).2, hvq⟩))
  have hcard := Finset.card_filter_add_card_filter_not (s := univ) bad
  rw [card_univ,Fintype.card_fin] at hcard
  omega


/- No assumption of uniform orientation is needed. Assign the vertices on opposite sides of
   the centre separately. Looplessness and asymmetry ensure that all the images are distinct. -/
lemma assign_sides (n : ℕ) (hn : 2 ≤ n)
    (T : Fin (2*n-2) → Fin (2*n-2) → Prop) (hT : IsTournament T)
    (c : Fin n) (side : Fin n → Prop) :
    ∃ f : Fin n → Fin (2*n-2), Function.Injective f ∧
      ∀ x, x ≠ c → (side x → T (f c) (f x)) ∧ (¬ side x → T (f x) (f c)) := by
  classical
  let P := (univ.erase c).filter (side)
  let Q := (univ.erase c).filter (fun x => ¬ side x)
  have size : P.card + Q.card = n-1 := by
    dsimp only [P,Q]
    rw [Finset.card_filter_add_card_filter_not, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  obtain ⟨v,hv,hv'⟩ := balanced_vertex T hT P.card Q.card (by omega) (by omega)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥P) (β := ↥(univ.filter (T v))) (by simpa only [Fintype.card_coe] using hv)
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥Q) (β := ↥(univ.filter (fun z => T z v))) (by simpa only [Fintype.card_coe] using hv')
  have inp (x : Fin n) (hx : x ≠ c) (h : side x) : x ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hx,mem_univ _⟩,h⟩
  have inq (x : Fin n) (hx : x ≠ c) (h : ¬ side x) : x ∈ Q :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hx,mem_univ _⟩,h⟩
  let f (x : Fin n) : Fin (2*n-2) :=
    if hx : x = c then v
    else if h : side x then u ⟨x, inp x hx h⟩
    else w ⟨x, inq x hx h⟩
  have fc : f c = v := by simp [f]
  have hp (x : Fin n) (hx : x ≠ c) (h : side x) : T v (f x) := by
    simp only [f,dif_neg hx,dif_pos h]
    exact (mem_filter.mp (u ⟨x,inp x hx h⟩).property).2
  have hq (x : Fin n) (hx : x ≠ c) (h : ¬ side x) : T (f x) v := by
    simp only [f,dif_neg hx,dif_neg h]
    exact (mem_filter.mp (w ⟨x,inq x hx h⟩).property).2
  have hnvc (x : Fin n) (hx : x ≠ c) : f x ≠ v := by
    intro e
    by_cases h : side x
    · exact hT.1 v (e ▸ hp x hx h)
    · exact hT.1 v (e ▸ hq x hx h)
  refine ⟨f, ?_, ?_⟩
  · intro x y he
    by_cases hx : x = c
    · subst x
      by_contra hy
      exact hnvc y (Ne.symm hy) (he.symm.trans fc)
    by_cases hy : y = c
    · subst y
      exact False.elim (hnvc x hx (he.trans fc))
    by_cases h : side x <;> by_cases k : side y
    · simp only [f,dif_neg hx,dif_neg hy,dif_pos h,dif_pos k] at he
      exact congrArg Subtype.val (u.injective (Subtype.ext he))
    · exact False.elim (hT.2.2 _ _ (hp x hx h) (by rw [he]; exact hq y hy k))
    · exact False.elim (hT.2.2 _ _ (hq x hx h) (by rw [he]; exact hp y hy k))
    · simp only [f,dif_neg hx,dif_neg hy,dif_neg h,dif_neg k] at he
      exact congrArg Subtype.val (w.injective (Subtype.ext he))
  · intro x hx
    rw [fc]
    exact ⟨hp x hx, hq x hx⟩

/- Removing c leaves a matching and isolated vertices. Give both endpoints of each
   matching edge the same side, then correct its orientation by a swap if needed. -/
lemma short_arms (n : ℕ) (hn : 2 ≤ n)
    (T : Fin (2*n-2) → Fin (2*n-2) → Prop) (hT : IsTournament T)
    (O : Fin n → Fin n → Prop) (hO : IsOrientedTree O)
    (c : Fin n) (hc : ∀ x y z, x ≠ c → y ≠ c → z ≠ c →
      (O x y ∨ O y x) → (O x z ∨ O z x) → y = z) :
    ∃ f : Fin n → Fin (2*n-2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y) := by
  classical
  let M (x y : Fin n) := x ≠ c ∧ y ≠ c ∧ (O x y ∨ O y x)
  have symm {x y : Fin n} (h : M x y) : M y x := ⟨h.2.1,h.1,h.2.2.symm⟩
  have uniq {x y z : Fin n} (hy : M x y) (hz : M x z) : y = z :=
    hc x y z hy.1 hy.2.1 hz.2.1 hy.2.2 hz.2.2
  let side (x : Fin n) := O c x ∨ ∃ y, M x y ∧ O c y
  have same {x y : Fin n} (h : M x y) (hx : side x) : side y := by
    rcases hx with hx | ⟨z,hz,hcz⟩
    · exact Or.inr ⟨x,symm h,hx⟩
    · exact Or.inl (uniq hz h ▸ hcz)
  have negative {x : Fin n} (hx : O x c) : ¬ side x := by
    rintro (h | ⟨y,hy,hcy⟩)
    · exact hO.2.1 _ _ hx h
    · have hxy : x ≠ y := by
        intro e
        subst y
        exact hO.1 _ (hy.2.2.elim id id)
      let col := hO.2.2.coloringTwo
      have e₁ := col.valid (v := x) (w := c) ⟨hy.1,Or.inl hx⟩
      have e₂ := col.valid (v := y) (w := c) ⟨hy.2.1,Or.inr hcy⟩
      have e₃ := col.valid (v := x) (w := y) ⟨hxy,hy.2.2⟩
      omega
  obtain ⟨g,hg,hs⟩ := assign_sides n hn T hT c side
  let B (x y : Fin n) := M x y ∧
    ((O x y ∧ T (g y) (g x)) ∨ (O y x ∧ T (g x) (g y)))
  have bs {x y : Fin n} (h : B x y) : B y x := ⟨symm h.1,h.2.symm⟩
  let σ (x : Fin n) := if h : ∃ y, B x y then Classical.choose h else x
  have spec (x : Fin n) : σ x = x ∨ B x (σ x) := by
    dsimp only [σ]
    split
    · exact Or.inr (Classical.choose_spec ‹_›)
    · exact Or.inl rfl
  have swap {x y : Fin n} (h : B x y) : σ x = y := by
    have hb : ∃ z, B x z := ⟨y,h⟩
    dsimp only [σ]
    rw [dif_pos hb]
    exact uniq (Classical.choose_spec hb).1 h.1
  have fixed {x y : Fin n} (h : M x y) (good : ¬ B x y) : σ x = x := by
    rcases spec x with e | hb
    · exact e
    · exact False.elim (good (uniq hb.1 h ▸ hb))
  have inv : Function.Involutive σ := by
    intro x
    rcases spec x with e | hb
    · rw [e,e]
    · exact swap (bs hb)
  have center : σ c = c := (spec c).resolve_right (fun h => h.1.1 rfl)
  have keep (x : Fin n) : side (σ x) ↔ side x := by
    rcases spec x with e | hb
    · rw [e]
    · exact ⟨same (symm hb.1),same hb.1⟩
  have away {x : Fin n} (hx : x ≠ c) : σ x ≠ c :=
    fun e => hx (inv.injective (e.trans center.symm))
  refine ⟨g ∘ σ, hg.comp inv.injective, ?_⟩
  intro x y hxy
  simp only [Function.comp_apply]
  by_cases hx : x = c
  · subst x
    have hy : y ≠ c := by intro e; subst y; exact hO.1 _ hxy
    rw [center]
    exact (hs _ (away hy)).1 ((keep y).mpr (Or.inl hxy))
  by_cases hy : y = c
  · subst y
    rw [center]
    exact (hs _ (away hx)).2 (fun h => negative hxy ((keep x).mp h))
  have h : M x y := ⟨hx,hy,Or.inl hxy⟩
  have ne : g x ≠ g y := by
    intro he
    have e := hg he
    subst y
    exact hO.1 _ hxy
  rcases hT.2.1 _ _ ne with e | e
  · have good : ¬ B x y := by
      rintro ⟨_,⟨_,hbad⟩ | ⟨hbad,_⟩⟩
      · exact hT.2.2 _ _ e hbad
      · exact hO.2.1 _ _ hxy hbad
    rw [fixed h good, fixed (symm h) (fun b => good (bs b))]
    exact e
  · have bad : B x y := ⟨h,Or.inl ⟨hxy,e⟩⟩
    rw [swap bad,swap (bs bad)]
    exact e

lemma reverse_tree {n : ℕ} (O : Fin n → Fin n → Prop) (hO : IsOrientedTree O) :
    IsOrientedTree (fun x y => O y x) := by
  have eq : SimpleGraph.fromRel (fun x y => O y x) = SimpleGraph.fromRel O := by
    ext x y
    simp [or_comm]
  exact ⟨hO.1, fun x y => hO.2.1 y x, eq.symm ▸ hO.2.2⟩

/- The common residual condition says that deleting any one vertex still leaves a
   vertex with two distinct neighbours. A mixed branch may be oriented to have
   at least two outgoing edges and at least one incoming edge by reversing both graphs. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (T : Fin (2*n-2) → Fin (2*n-2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (¬ ∃ c : Fin n, ∀ x y z, x ≠ c → y ≠ c → z ≠ c →
      (O x y ∨ O y x) → (O x z ∨ O z x) → y = z) →
    (∃ x a b d : Fin n, O x a ∧ O x b ∧ O d x ∧ a ≠ b) →
    ∃ f : Fin n → Fin (2*n-2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

/- At all remaining branch vertices the incident arcs point in the same direction.
   By duality one such vertex can be chosen to have three outgoing edges. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (T : Fin (2*n-2) → Fin (2*n-2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (¬ ∃ c : Fin n, ∀ x y z, x ≠ c → y ≠ c → z ≠ c →
      (O x y ∨ O y x) → (O x z ∨ O z x) → y = z) →
    (¬ ∃ x a b d : Fin n, O x a ∧ O x b ∧ O d x ∧ a ≠ b) →
    (¬ ∃ x a b d : Fin n, O a x ∧ O b x ∧ O x d ∧ a ≠ b) →
    (∃ x a b d : Fin n, O x a ∧ O x b ∧ O x d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d) →
    ∃ f : Fin n → Fin (2*n-2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

theorem main : H1 → H2 → OMA.R_wp_sumner_s_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 n hn T hT O hO _ _ hbranch
  by_cases hshort : ∃ c : Fin n, ∀ x y z, x ≠ c → y ≠ c → z ≠ c →
      (O x y ∨ O y x) → (O x z ∨ O z x) → y = z
  · obtain ⟨c,hc⟩ := hshort
    exact short_arms n (by omega) T hT O hO c hc
  have hr : ¬ ∃ c : Fin n, ∀ x y z, x ≠ c → y ≠ c → z ≠ c →
      (O y x ∨ O x y) → (O z x ∨ O x z) → y = z := by
    rintro ⟨c,hc⟩
    exact hshort ⟨c,fun x y z hx hy hz hxy hxz => hc x y z hx hy hz hxy.symm hxz.symm⟩
  have dual : (∃ f : Fin n → Fin (2*n-2), Function.Injective f ∧
      ∀ x y, O y x → T (f y) (f x)) →
      ∃ f : Fin n → Fin (2*n-2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y) := by
    rintro ⟨f,hf,e⟩
    exact ⟨f,hf,fun x y => e y x⟩
  by_cases hu : ∃ x a b d : Fin n, O x a ∧ O x b ∧ O d x ∧ a ≠ b
  · exact h1 n hn T hT O hO hshort hu
  by_cases hv : ∃ x a b d : Fin n, O a x ∧ O b x ∧ O x d ∧ a ≠ b
  · exact dual (h1 n hn _ (reverse_tournament T hT) _ (reverse_tree O hO) hr hv)
  push Not at hbranch
  obtain ⟨x,a,b,d,ha,hb,hd,hab,had,hbd⟩ := hbranch
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hd with hd | hd
  · exact h2 n hn T hT O hO hshort hu hv ⟨x,a,b,d,ha,hb,hd,hab,had,hbd⟩
  · exact False.elim (hu ⟨x,a,b,d,ha,hb,hd,hab⟩)
  · exact False.elim (hu ⟨x,a,d,b,ha,hd,hb,had⟩)
  · exact False.elim (hv ⟨x,b,d,a,hb,hd,ha,hbd⟩)
  · exact False.elim (hu ⟨x,b,d,a,hb,hd,ha,hbd⟩)
  · exact False.elim (hv ⟨x,a,d,b,ha,hd,hb,had⟩)
  · exact False.elim (hv ⟨x,a,b,d,ha,hb,hd,hab⟩)
  · exact dual (h2 n hn _ (reverse_tournament T hT) _ (reverse_tree O hO) hr hv hu
      ⟨x,a,b,d,ha,hb,hd,hab,had,hbd⟩)

end OMA.R_wp_sumner_s_conjecture_R2_H2_R1_H2_R1
