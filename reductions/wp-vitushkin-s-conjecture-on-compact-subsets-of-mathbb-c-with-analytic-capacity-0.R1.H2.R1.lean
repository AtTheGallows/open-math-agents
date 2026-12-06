import OMAReductions.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1

/-!
The finite-length implication and the case where every ball has positive
Favard length and non-sigma-finite length imply the parent statement.
For any compact set, the proof extracts a compact subset with the same
projection lengths in almost every direction and positive Favard length in
every ball centred on it. The extraction does not use analytic capacity.

For the classical finite-length result, see Guy David,
Unrectifiable 1-sets have vanishing analytic capacity (1998),
https://doi.org/10.4171/RMI/242, together with the Besicovitch projection theorem.
The implication for arbitrary compact sets is Question 5.5 in Xavier Tolsa’s
2026 ICM lecture, https://doi.org/10.1137/25M1804054.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
open OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0

namespace OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R1

/-- The classical finite-length implication of the removability and projection theorems
of David and Besicovitch. See David, Rev. Mat. Iberoamericana 14 (1998), 369–479. -/
def H1 : Prop :=
  ∀ K : Set ℂ, IsCompact K → ZeroAnalyticCapacity K → μH[1] K < ⊤ →
    favardLength K = 0

/-- The remaining case has non-sigma-finite length and non-null projections locally
at every point. Both local conditions concern the compact set itself. -/
def H2 : Prop :=
  ∀ C : Set ℂ, IsCompact C → C.Nonempty → ZeroAnalyticCapacity C →
    (∀ x ∈ C, ∀ r : ℝ, 0 < r →
      ¬ SigmaFinite ((μH[1] : Measure ℂ).restrict (C ∩ Metric.ball x r))) →
    (∀ x ∈ C, ∀ r : ℝ, 0 < r →
      0 < favardLength (C ∩ Metric.ball x r)) →
    favardLength C = 0

/-- The graph of all projected sets is sigma-compact, so its vertical sections
have measurable length as a function of the angle. -/
lemma measurable_projection_lengths {E : Set ℂ} (hs : IsSigmaCompact E) :
    Measurable (fun θ => volume (projection θ '' E)) := by
  let : SigmaCompactSpace E := isSigmaCompact_iff_sigmaCompactSpace.mp hs
  let g : (ℝ × E) → ℝ × ℝ := fun q => (q.1, projection q.1 q.2)
  have hg : Continuous g := by
    dsimp [g, projection]
    fun_prop
  obtain ⟨F, hc, hcov⟩ := isSigmaCompact_range hg
  have hgr : MeasurableSet (range g) := hcov ▸ MeasurableSet.iUnion (fun n => (hc n).isClosed.measurableSet)
  have hslices (θ : ℝ) : Prod.mk θ ⁻¹' range g = projection θ '' E := by
    ext y
    constructor
    · rintro ⟨⟨θ', z⟩, h⟩
      have ht := congrArg Prod.fst h
      change θ' = θ at ht
      subst θ'
      exact ⟨z, z.property, congrArg Prod.snd h⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(θ, ⟨z, hz⟩), rfl⟩
  simpa only [hslices] using measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hgr

private lemma favard_zero_iff {E : Set ℂ} (hs : IsSigmaCompact E) :
    favardLength E = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Ico 0 Real.pi), volume (projection θ '' E) = 0 :=
  lintegral_eq_zero_iff (measurable_projection_lengths hs)

private lemma capacity_subset {C K : Set ℂ} (h : C ⊆ K) (hK : ZeroAnalyticCapacity K) :
    ZeroAnalyticCapacity C := by
  intro f ha hb ht
  exact hK f (ha.mono (compl_subset_compl.mpr h)) (fun z hz => hb z (fun hC => hz (h hC))) ht

private lemma null_union {ι : Type} [Countable ι] (S : ι → Set ℂ)
    (h : ∀ i, ∀ᵐ θ ∂volume.restrict (Ico 0 Real.pi), volume (projection θ '' S i) = 0) :
    ∀ᵐ θ ∂volume.restrict (Ico 0 Real.pi), volume (projection θ '' (⋃ i, S i)) = 0 := by
  filter_upwards [ae_all_iff.mpr h] with θ hθ
  rw [image_iUnion]
  exact measure_iUnion_null hθ

private lemma null_projection {N : Set ℂ} (hn : μH[1] N = 0) (θ : ℝ) :
    volume (projection θ '' N) = 0 := by
  let L : ℂ →L[ℝ] ℝ := (Real.cos θ) • Complex.reCLM + (Real.sin θ) • Complex.imCLM
  have he : (L : ℂ → ℝ) = projection θ := by
    funext z
    simp [L, projection, mul_comm]
  have h := L.lipschitz.hausdorffMeasure_image_le (d := 1) (by norm_num) N
  simpa only [he, hausdorffMeasure_real, hn, mul_zero, nonpos_iff_eq_zero] using h

/-- Approximate a finite-length Borel piece from inside by compact subsets.
The measure-zero remainder has measure-zero projection in every direction. -/
private lemma finite_null (h₁ : H1) {K E : Set ℂ}
    (hz : ZeroAnalyticCapacity K) (he : E ⊆ K) (hm : MeasurableSet E)
    (hf : μH[1] E < ⊤) :
    ∀ᵐ θ ∂volume.restrict (Ico 0 Real.pi), volume (projection θ '' E) = 0 := by
  classical
  let ν := (μH[1] : Measure ℂ).restrict E
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hf⟩
  obtain ⟨ε, -, hε, ht⟩ := exists_seq_strictAnti_tendsto' (α := ℝ≥0∞) zero_lt_one
  have approx (n : ℕ) : ∃ F ⊆ E, IsCompact F ∧ μH[1] (E \ F) < ε n := by
    obtain ⟨F, hFE, hc, hh⟩ := hm.exists_isCompact_sdiff_lt (μ := ν)
      (measure_ne_top ν E) (hε n).1.ne'
    refine ⟨F, hFE, hc, ?_⟩
    simpa only [ν, Measure.restrict_apply (hm.diff hc.isClosed.measurableSet),
      inter_eq_left.mpr (sdiff_subset : E \ F ⊆ E)] using hh
  choose F hFE hc hrest using approx
  let N := E \ ⋃ n, F n
  have hN : μH[1] N = 0 := by
    refine bot_unique (ge_of_tendsto' ht (fun n => ?_))
    exact (measure_mono (sdiff_subset_sdiff_right (subset_iUnion F n))).trans (hrest n).le
  have hF := null_union F (fun n => (favard_zero_iff (hc n).isSigmaCompact).mp
    (h₁ (F n) (hc n) (capacity_subset ((hFE n).trans he) hz) ((measure_mono (hFE n)).trans_lt hf)))
  filter_upwards [hF] with θ hθ
  apply measure_mono_null (t := projection θ '' N ∪ projection θ '' (⋃ n, F n)) ?_
    (measure_union_null (null_projection hN θ) hθ)
  rw [← image_union]
  apply image_mono
  exact fun z hzE => by
    by_cases h : z ∈ ⋃ n, F n
    · exact Or.inr h
    · exact Or.inl ⟨hzE, h⟩

private lemma sigma_null (h₁ : H1) {K E : Set ℂ}
    (hz : ZeroAnalyticCapacity K) (he : E ⊆ K) (hm : MeasurableSet E)
    (hs : SigmaFinite ((μH[1] : Measure ℂ).restrict E)) :
    ∀ᵐ θ ∂volume.restrict (Ico 0 Real.pi), volume (projection θ '' E) = 0 := by
  let ν := (μH[1] : Measure ℂ).restrict E
  let : SigmaFinite ν := hs
  let s := spanningSets ν
  have hcov : (⋃ n, s n ∩ E) = E := by
    rw [← iUnion_inter, iUnion_spanningSets, univ_inter]
  rw [← hcov]
  apply null_union
  intro n
  apply finite_null h₁ hz (inter_subset_right.trans he) ((measurableSet_spanningSets ν n).inter hm)
  have hf := measure_spanningSets_lt_top ν n
  simpa only [ν, Measure.restrict_apply (measurableSet_spanningSets _ n)] using hf

/-- Removing all relatively open sets with null projections leaves a compact subset
with the same projection lengths almost everywhere. Every ball centred on this
subset has positive Favard length after intersection with the subset. -/
lemma exists_compact_projection_core {K : Set ℂ} (hc : IsCompact K) :
    ∃ C ⊆ K, IsCompact C ∧
      (∀ᵐ θ ∂volume.restrict (Ico 0 Real.pi),
        volume (projection θ '' K) = volume (projection θ '' C)) ∧
      ∀ x ∈ C, ∀ r : ℝ, 0 < r → 0 < favardLength (C ∩ Metric.ball x r) := by
  classical
  let η : Measure ℝ := volume.restrict (Ico 0 Real.pi)
  let P (E : Set ℂ) := ∀ᵐ θ ∂η, volume (projection θ '' E) = 0
  let V : Set (Set ℂ) := {U | IsOpen U ∧ P (K ∩ U)}
  let W := ⋃₀ V
  let C := K \ W
  have hW : IsOpen W := isOpen_sUnion (fun U hU => hU.1)
  have hC : IsCompact C := hc.inter_right hW.isClosed_compl
  have hCK : C ⊆ K := sdiff_subset
  obtain ⟨T, hcT, hTV, heq⟩ := TopologicalSpace.isOpen_sUnion_countable V (fun U hU => hU.1)
  let : Countable T := hcT.to_subtype
  have hthin : P (K ∩ W) := by
    have hT : ∀ U : T, P (K ∩ U.1) := fun U => (hTV U.2).2
    have hn := null_union (fun U : T => K ∩ U.1) hT
    have he : (⋃ U : T, K ∩ U.1) = K ∩ W := by
      rw [← inter_iUnion, ← sUnion_eq_iUnion, heq]
    simpa only [he] using hn
  have hdecomp : C ∪ (K ∩ W) = K := sdiff_union_inter K W
  have hlocal : ∀ x ∈ C, ∀ r : ℝ, 0 < r → ¬ P (C ∩ Metric.ball x r) := by
    intro x hx r hr hball
    let B := Metric.ball x r
    have hKB : P (K ∩ B) := by
      filter_upwards [hball, hthin] with θ hl ht
      apply measure_mono_null (t := projection θ '' (C ∩ B) ∪ projection θ '' (K ∩ W)) ?_
        (measure_union_null hl ht)
      rw [← image_union]
      apply image_mono
      intro z hz'
      by_cases hw : z ∈ W
      · exact Or.inr ⟨hz'.1, hw⟩
      · exact Or.inl ⟨⟨hz'.1, hw⟩, hz'.2⟩
    exact hx.2 (mem_sUnion_of_mem (Metric.mem_ball_self hr) (show B ∈ V from ⟨Metric.isOpen_ball, hKB⟩))
  refine ⟨C, hCK, hC, ?_, ?_⟩
  · filter_upwards [hthin] with θ ht
    apply le_antisymm _ (measure_mono (image_mono hCK))
    calc
      volume (projection θ '' K) = volume (projection θ '' C ∪ projection θ '' (K ∩ W)) := by
        rw [← image_union, hdecomp]
      _ ≤ volume (projection θ '' C) + volume (projection θ '' (K ∩ W)) := measure_union_le _ _
      _ = volume (projection θ '' C) := by rw [ht, add_zero]
  · intro x hx r hr
    obtain ⟨F, hf, _, he, _⟩ := (Metric.isOpen_ball (x := x) (ε := r)).exists_iUnion_isClosed
    have hsc : IsSigmaCompact (C ∩ Metric.ball x r) := by
      rw [← he, inter_iUnion]
      exact isSigmaCompact_iUnion_of_isCompact _ (fun n => hC.inter_right (hf n))
    exact pos_iff_ne_zero.mpr (fun hzero => hlocal x hx r hr ((favard_zero_iff hsc).mp hzero))

theorem main : H1 → H2 →
    OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1.H2 := by
  intro h₁ h₂ K hc hz _ _ _ _
  obtain ⟨C, hCK, hC, heq, hpos⟩ := exists_compact_projection_core hc
  have hF : favardLength K = favardLength C := lintegral_congr_ae heq
  rw [hF]
  rcases C.eq_empty_or_nonempty with hempty | hne
  · simp [hempty, favardLength]
  have hcapC := capacity_subset hCK hz
  apply h₂ C hC hne hcapC _ hpos
  intro x hx r hr hs
  have hnull := sigma_null h₁ hcapC (inter_subset_left : C ∩ Metric.ball x r ⊆ C)
    (hC.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet) hs
  exact (hpos x hx r hr).ne' (lintegral_eq_zero_of_ae_eq_zero hnull)

end OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R1
