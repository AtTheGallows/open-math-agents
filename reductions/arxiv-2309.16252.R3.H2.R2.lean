import OMAReductions.R_arxiv_2309_16252_R3

-- Reduction arxiv-2309.16252.R3.H2.R2 of step arxiv-2309.16252.R3.H2
-- Credit: @AtTheGallows

namespace OMA.R_arxiv_2309_16252_R3_H2_R2

/-- The abstract extraction step. Only finite solvable quotients need control.
A finite-index perfect subgroup containing a derived term suffices. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (B : ℕ),
    (∀ (N : Subgroup G) [N.Normal] [N.FiniteIndex], Group.IsSolvable (G ⧸ N) → N.index ≤ B) →
    ∃ K : Subgroup G, K.FiniteIndex ∧ commutator K = ⊤ ∧ ∃ n : ℕ, derivedSeries G n ≤ K

/-- The remaining construction. The bound is allowed to depend on the dense
subgroup. The finite solvable quotients here include discontinuous quotients. -/
def H2 : Prop :=
  ∀ P : ProfiniteGrp.{0},
    (∃ t : Finset P, Dense (Subgroup.closure (t : Set P) : Set P)) →
    commutator P = ⊤ →
    ∃ S : Subgroup P, Dense (S : Set P) ∧ Group.FG S ∧ ∃ B : ℕ,
      ∀ (N : Subgroup S) [N.Normal] [N.FiniteIndex], Group.IsSolvable (S ⧸ N) → N.index ≤ B

open scoped commutatorElement

lemma dense_derived {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (hp : commutator P = ⊤) (S : Subgroup P) (hs : Dense (S : Set P)) (n : ℕ) :
    Dense (((derivedSeries S n).map S.subtype : Subgroup P) : Set P) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, S.range_subtype]
    exact hs
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.map_commutator]
    let D := (derivedSeries S n).map S.subtype
    let C := (⁅D, D⁆ : Subgroup P)
    have hc : Continuous (fun z : P × P => ⁅z.1, z.2⁆) := by
      simp only [commutatorElement_def]
      exact ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
    have he : commutator P ≤ C.topologicalClosure := by
      rw [commutator_def, Subgroup.commutator_le]
      intro x _ y _
      refine (ih.prod ih).induction (P := fun z : P × P => ⁅z.1, z.2⁆ ∈ C.topologicalClosure)
        ?_ (C.isClosed_topologicalClosure.preimage hc) (x, y)
      exact fun _ hz => C.le_topologicalClosure (Subgroup.commutator_mem_commutator hz.1 hz.2)
    rw [hp] at he
    exact fun x => he (Subgroup.mem_top x)


theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3.H2 := by
  intro extract construct P hgen hp
  obtain ⟨S, hs, hfg, B, hb⟩ := construct P hgen hp
  obtain ⟨K, hk, hperf, n, hn⟩ := extract S B hb
  have : Group.IsPerfect K := ⟨hperf⟩
  refine ⟨K.map S.subtype, ?_, ?_, (Group.IsPerfect.map S.subtype (H := K)).commutator_eq_top⟩
  · exact (dense_derived hp S hs n).mono (Subgroup.map_mono hn)
  · let e := K.equivMapOfInjective S.subtype S.subtype_injective
    exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

end OMA.R_arxiv_2309_16252_R3_H2_R2
