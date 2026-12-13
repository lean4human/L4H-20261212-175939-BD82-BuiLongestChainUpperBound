import Target

open Filter

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let c : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ => 0
  let s : Fin 1 → ℝ := fun _ => 1
  obtain ⟨g, rate, R, hg, hrate, _, C, _, hbound⟩ :=
    h 1 c s (by omega) (by intro i; dsimp [s]; norm_num)
      (by intro k i j; dsimp [c]; norm_num)
  have hvalue_one : g 1 = 1 := by
    obtain ⟨t, ht, k, hk⟩ := (hg 1 (by omega)).1
    cases t with
    | nil =>
        simpa [BuiLongestChain.evaluate, s] using hk.symm
    | node _ l r =>
        have hl := BinaryTree.numLeaves_pos l
        have hr := BinaryTree.numLeaves_pos r
        simp only [BinaryTree.numLeaves] at ht
        omega
  have hvalue_zero (n : ℕ) (hn : 2 ≤ n) : g n = 0 := by
    obtain ⟨t, ht, k, hk⟩ := (hg n (by omega)).1
    cases t with
    | nil =>
        simp only [BinaryTree.numLeaves] at ht
        omega
    | node _ l r =>
        simpa [BuiLongestChain.evaluate, c] using hk.symm
  have htail :
      (fun n : ℕ => Real.rpow (g n) (1 / (n : ℝ))) =ᶠ[atTop]
        (fun _ => (0 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simpa [hvalue_zero n hn] using
      (Real.zero_rpow (show (1 / (n : ℝ)) ≠ 0 by positivity))
  have hrate_zero : rate = 0 :=
    tendsto_nhds_unique_of_eventuallyEq hrate tendsto_const_nhds htail
  have hb := hbound 1 (by omega)
  simp [hvalue_one, hrate_zero] at hb
  norm_num at hb
