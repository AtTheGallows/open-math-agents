import OMAReductions.R_arxiv_2309_16252_R3_H2_R2

-- Credit: @AtTheGallows
-- The simple-module argument below builds on the prime-quotient note by @ECqwq.

open Subgroup

namespace BoundedSolvable

lemma finiteIndex_proper_ab (G : Type) [Group G] [Group.FG G]
    (h : commutator G ≠ ⊤) :
    ∃ S : Subgroup G, S.FiniteIndex ∧ S ≠ ⊤ ∧ commutator G ≤ S := by
  classical
  let A := Abelianization G
  let π : G →* A := Abelianization.of
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective (commutator G)
  have : Group.FG A := Group.fg_of_surjective hπ
  have : Nontrivial A := by
    by_contra! hs
    exact h ((Abelianization.ker_of G).symm.trans
      (eq_top_iff.mpr fun x _ => MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)))
  let M := Additive A
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨m, hm⟩ := IsCoatomic.exists_coatom (α := Submodule ℤ M)
  let Q := M ⧸ m
  have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hm.1
  have : IsSimpleModule ℤ Q := (isSimpleModule_iff_isCoatom).mpr hm
  have : IsSimpleOrder (AddSubgroup Q) :=
    (AddSubgroup.toIntSubmodule (M := Q)).isSimpleOrder_iff.mpr inferInstance
  have : IsSimpleAddGroup Q := ⟨fun S _ => IsSimpleOrder.eq_bot_or_eq_top S⟩
  have : Finite Q := Nat.finite_of_card_ne_zero IsSimpleAddGroup.prime_card.ne_zero
  let f : G →* Multiplicative Q := m.mkQ.toAddMonoidHom.toMultiplicative.comp π
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := m.mkQ_surjective (Multiplicative.toAdd y)
    obtain ⟨g, hg⟩ := hπ (Additive.toMul x)
    refine ⟨g, ?_⟩
    change m.mkQ (Additive.ofMul (π g)) = Multiplicative.toAdd y
    rw [hg]
    exact hx
  refine ⟨f.ker, inferInstance, ?_, Abelianization.commutator_subset_ker f⟩
  intro he
  obtain ⟨y, hy⟩ := exists_ne (1 : Multiplicative Q)
  obtain ⟨x, rfl⟩ := hf y
  exact hy (MonoidHom.mem_ker.mp (show x ∈ f.ker by rw [he]; trivial))

end BoundedSolvable

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R2.H1 := by
  intro G _ _ B hB
  let I : Set ℕ := {i | ∃ K : Subgroup G, K.FiniteIndex ∧ (∃ n, derivedSeries G n ≤ K) ∧ i = K.index}
  have hfin : I.Finite := by
    refine (Set.finite_Iic B).subset ?_
    rintro _ ⟨K, hK, ⟨n, hn⟩, rfl⟩
    have hd : derivedSeries G n ≤ K.normalCore := normal_le_normalCore.mpr hn
    refine (index_antitone K.normalCore_le).trans (hB K.normalCore ?_)
    refine ⟨n, ?_⟩
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective K.normalCore), Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
    exact hd
  obtain ⟨_, ⟨K, hK, ⟨n, hn⟩, rfl⟩, hmax⟩ := Set.exists_max_image I id hfin
    ⟨_, ⊤, inferInstance, ⟨0, le_top⟩, rfl⟩
  refine ⟨K, hK, ?_, n, hn⟩
  · by_contra h
    obtain ⟨S, hS, hs, hcom⟩ := BoundedSolvable.finiteIndex_proper_ab K h
    let T := S.map K.subtype
    have hT : T.FiniteIndex := by
      unfold T
      rw [finiteIndex_iff, index_map_subtype]
      exact mul_ne_zero hS.index_ne_zero hK.index_ne_zero
    have ht : T < K := by
      refine lt_of_le_of_ne (map_subtype_le S) ?_
      intro h'
      apply hs
      rw [← map_subtype_inj, ← MonoidHom.range_eq_map, K.range_subtype]
      exact h'
    have hd : derivedSeries G (n+1) ≤ T := by
      rw [derivedSeries_succ]
      apply (commutator_mono hn hn).trans
      rw [← K.map_subtype_commutator]
      exact map_mono hcom
    exact (index_strictAnti ht).not_ge (hmax T.index ⟨T, hT, ⟨n+1, hd⟩, rfl⟩)
