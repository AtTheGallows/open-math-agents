import OMAReductions.R_oeis_a280745_R1

-- Original proof: @xor2k, project PR #177352. Shortened by @AtTheGallows.

open OMA.S_oeis_a280745

/-- A nonzero infimum of natural numbers is attained. -/
private theorem min_mem {s : Set ℕ} {n : ℕ} (hn : n ≠ 0) (h : n = sInf s) : n ∈ s := by
  subst n
  exact Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero hn))

theorem OMA.solution : OMA.R_oeis_a280745_R1.H1 := by
  intro a ha k hk hp hc
  -- The nonzero minimum is realised by a valid extension of this prefix.
  have hr := hp.coprime_iff_not_dvd.mp hc
  obtain ⟨f, ⟨pos, inj, run⟩, agree, lastEq⟩ :=
    min_mem (n := a (k + 1)) (fun h => hr (by simp only [h, dvd_zero])) (ha (k + 1) (by omega))
  have prev := agree (k - 1) (by omega) (by omega)
  have curr := agree k (by omega) (by omega)
  -- The prime cannot divide the right neighbour, so the length-two run goes left.
  have h := run k (by omega) (a k) hp (by simp only [curr, dvd_refl])
  rw [if_neg (show k ≠ 1 by omega), prev, lastEq] at h
  obtain ⟨j, hj⟩ := (Xor.or h).resolve_right hr
  have positive := pos (k - 1) (by omega)
  have different : f (k - 1) ≠ f k := fun he => by
    have := inj (k - 1) k (by omega) (by omega) he
    omega
  rw [prev] at positive different
  rw [curr] at different
  -- The left neighbour is positive and differs from the prime, excluding 0 and 1.
  refine ⟨j, ?_, hj.trans (Nat.mul_comm _ _)⟩
  rcases j with _ | _ | j
  · rw [Nat.mul_zero] at hj
    omega
  · rw [Nat.mul_one] at hj
    exact (different hj).elim
  · omega
