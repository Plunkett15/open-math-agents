import OMAStatements.S_mo_337288
import Mathlib

/-!
mo-337288: yes, for every `δ, ε > 0`, and no relation between them is needed.

Take `g(z) = δ exp(i K Re z_0)`. Then `|g| = δ` everywhere, and the derivative of `g` in the
direction of the first coordinate vector `e` has norm `δ K`. The derivative of the holomorphic `f`
is continuous on the unit ball, hence bounded by some `M` on the closed half ball. With
`K = (M + ε + 1) / δ` the derivative of `f + g` in the direction `e` has norm at least
`δ K - M = ε + 1 > ε` at every point of the half ball, and the gradient norm of the statement
dominates the norm of that one directional derivative. (The side condition `|f + g| < ε` is not
needed.)
-/

namespace OMA.Work337288

open scoped ContDiff

/-- Real part of one coordinate, as a real-linear functional. -/
noncomputable def reCoord {n : ℕ} (j : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ)

theorem reCoord_apply {n : ℕ} (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    reCoord j z = (z j).re := rfl

/-- The phase `i K Re z_j`, as a real-linear map into `ℂ`. -/
noncomputable def phase {n : ℕ} (K : ℝ) (j : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
  ((K : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (reCoord j))

theorem phase_apply {n : ℕ} (K : ℝ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    phase K j z = ((K * (z j).re : ℝ) : ℂ) * Complex.I := by
  show ((K : ℂ) * Complex.I) • (((z j).re : ℝ) : ℂ) = ((K * (z j).re : ℝ) : ℂ) * Complex.I
  rw [smul_eq_mul]
  push_cast
  ring

theorem norm_exp_phase {n : ℕ} (K : ℝ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    ‖Complex.exp (phase K j z)‖ = 1 := by
  rw [phase_apply]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The oscillating perturbation `δ exp(i K Re z_j)`. -/
noncomputable def osc {n : ℕ} (δ K : ℝ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (δ : ℂ) * Complex.exp (phase K j z)

theorem norm_osc {n : ℕ} (δ K : ℝ) (hδ : 0 < δ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    ‖osc δ K j z‖ = δ := by
  rw [osc, norm_mul, norm_exp_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ]

theorem contDiff_osc {n : ℕ} (δ K : ℝ) (j : Fin n) :
    ContDiff ℝ ∞ (osc δ K j : EuclideanSpace ℂ (Fin n) → ℂ) :=
  contDiff_const.mul ((phase K j).contDiff.cexp)

theorem hasFDerivAt_osc {n : ℕ} (δ K : ℝ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (osc δ K j) ((δ : ℂ) • (Complex.exp (phase K j z) • phase K j)) z :=
  ((phase K j).hasFDerivAt.cexp).const_mul (δ : ℂ)

theorem norm_deriv_osc {n : ℕ} (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K) (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖((δ : ℂ) • (Complex.exp (phase K j z) • phase K j)) (EuclideanSpace.single j (1 : ℂ))‖
      = δ * K := by
  have h1 : phase K j (EuclideanSpace.single j (1 : ℂ)) = (K : ℂ) * Complex.I := by
    rw [phase_apply]
    simp
  rw [smul_apply, smul_apply, norm_smul, norm_smul,
    norm_exp_phase, h1, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ, abs_of_pos hK]
  ring

theorem main_thm (n : ℕ) (hn : 0 < n) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
      ContDiffOn ℝ ∞ g (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ δ) ∧
      ∀ z ∈ Metric.ball 0 (1 / 2 : ℝ), ‖f z + g z‖ < ε →
        ε < OMA.S_mo_337288.gradNorm (fun w => f w + g w) z := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hcd : ContDiffOn ℝ 1 f (Metric.ball 0 1) :=
    (hf.contDiffOn_of_completeSpace (n := 1)).restrict_scalars ℝ
  have hcont : ContinuousOn (fderiv ℝ f) (Metric.ball 0 1) :=
    hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)).exists_bound_of_continuousOn
      (hcont.mono hsub)
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self (by norm_num)))
  have hK : 0 < (M + ε + 1) / δ := by positivity
  refine ⟨osc δ ((M + ε + 1) / δ) ⟨0, hn⟩, (contDiff_osc _ _ _).contDiffOn,
    fun z _ => (norm_osc _ _ hδ _ _).le, ?_⟩
  intro z hz _
  have hzc : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2) :=
    Metric.ball_subset_closedBall hz
  have hfd : DifferentiableAt ℝ f z :=
    ((hf z (hsub hzc)).differentiableAt).restrictScalars ℝ
  have hsum : fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
      = fderiv ℝ f z + (δ : ℂ) • (Complex.exp (phase ((M + ε + 1) / δ) ⟨0, hn⟩ z)
          • phase ((M + ε + 1) / δ) ⟨0, hn⟩) :=
    (hfd.hasFDerivAt.add (hasFDerivAt_osc δ _ ⟨0, hn⟩ z)).fderiv
  have h1 : ‖fderiv ℝ f z (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))‖ ≤ M := by
    calc ‖fderiv ℝ f z (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))‖
        ≤ ‖fderiv ℝ f z‖ * ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f z‖ := by simp
      _ ≤ M := hM z hzc
  have h2 : ‖((δ : ℂ) • (Complex.exp (phase ((M + ε + 1) / δ) ⟨0, hn⟩ z)
      • phase ((M + ε + 1) / δ) ⟨0, hn⟩)) (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))‖
      = M + ε + 1 := by
    rw [norm_deriv_osc δ _ hδ hK]
    field_simp
  have h3 : ε < ‖fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))‖ := by
    rw [hsum, add_apply]
    have h4 := norm_sub_le
      (fderiv ℝ f z (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))
        + ((δ : ℂ) • (Complex.exp (phase ((M + ε + 1) / δ) ⟨0, hn⟩ z)
          • phase ((M + ε + 1) / δ) ⟨0, hn⟩)) (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ)))
      (fderiv ℝ f z (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ)))
    rw [add_sub_cancel_left, h2] at h4
    linarith
  refine lt_of_lt_of_le h3 ?_
  show ‖fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))‖
    ≤ Real.sqrt (∑ k : Fin n,
        (‖fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
            (EuclideanSpace.single k (1 : ℂ))‖ ^ 2
          + ‖fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
            (Complex.I • EuclideanSpace.single k (1 : ℂ))‖ ^ 2))
  rw [← Real.sqrt_sq (norm_nonneg (fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))))]
  apply Real.sqrt_le_sqrt
  have h5 := Finset.single_le_sum
    (f := fun k : Fin n =>
      ‖fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
          (EuclideanSpace.single k (1 : ℂ))‖ ^ 2
        + ‖fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
          (Complex.I • EuclideanSpace.single k (1 : ℂ))‖ ^ 2)
    (fun k _ => by positivity) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have h6 : ‖fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
        (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))‖ ^ 2
      ≤ ‖fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
          (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))‖ ^ 2
        + ‖fderiv ℝ (fun w => f w + osc δ ((M + ε + 1) / δ) ⟨0, hn⟩ w) z
          (Complex.I • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ))‖ ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  exact le_trans h6 h5

end OMA.Work337288

theorem OMA.solution : type_of% @OMA.S_mo_337288.main := by
  intro n hn f hf δ ε hδ hε
  exact OMA.Work337288.main_thm n hn f hf δ ε hδ hε
