import OMAStatements.S_mo_366542
import Mathlib

/-!
mo-366542: the orthogonal-projection remainder in the Cauchy-Schwarz inequality.
With `a = ⟪y, x⟫` and `N = ‖y‖²` (so `⟪y, y⟫ = N`), expanding the square gives
`‖a y - N x‖² = N (N ‖x‖² - |a|²)`; dividing by `N` gives the identity. The remainder vanishes
exactly when `a y = N x`, that is, when `x` is a multiple of `y`.
-/

namespace OMA.Work366542

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem key (x y : E) :
    ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2
      = ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖inner 𝕜 y x‖ ^ 2) := by
  have hn : inner 𝕜 y y = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hre : RCLike.re (inner 𝕜 ((inner 𝕜 y x) • y) ((inner 𝕜 y y) • x))
      = ‖y‖ ^ 2 * ‖inner 𝕜 y x‖ ^ 2 := by
    rw [inner_smul_left, inner_smul_right, hn]
    have h2 : (starRingEnd 𝕜) (inner 𝕜 y x) * (((‖y‖ ^ 2 : ℝ) : 𝕜) * inner 𝕜 y x)
        = ((‖y‖ ^ 2 * ‖inner 𝕜 y x‖ ^ 2 : ℝ) : 𝕜) := by
      have h3 := RCLike.conj_mul (inner 𝕜 y x)
      push_cast
      rw [← h3]
      ring
    rw [h2, RCLike.ofReal_re]
  rw [@norm_sub_sq 𝕜, hre, norm_smul, norm_smul, hn, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _)]
  ring

end OMA.Work366542

theorem OMA.solution : type_of% @OMA.S_mo_366542.main := by
  intro 𝕜 _ E _ _ _ x y hy
  have hypos : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy
  have hy2 : (0 : ℝ) < ‖y‖ ^ 2 := by positivity
  have hkey := OMA.Work366542.key (𝕜 := 𝕜) x y
  refine ⟨?_, ?_, ?_⟩
  · show ‖inner 𝕜 y x‖ ^ 2 + ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2
      = ‖y‖ ^ 2 * ‖x‖ ^ 2
    rw [hkey]
    field_simp
    ring
  · show 0 ≤ ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2
    positivity
  · show 0 < ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2 ↔ ¬ ∃ c : 𝕜, x = c • y
    constructor
    · rintro hpos ⟨c, hc⟩
      have hv : (inner 𝕜 y x) • y - (inner 𝕜 y y) • x = 0 := by
        rw [hc, inner_smul_right, smul_smul, mul_comm, sub_self]
      rw [hv, norm_zero] at hpos
      simp at hpos
    · intro hne
      have hv : (inner 𝕜 y x) • y - (inner 𝕜 y y) • x ≠ 0 := by
        intro hv
        apply hne
        refine ⟨(inner 𝕜 y y)⁻¹ * inner 𝕜 y x, ?_⟩
        have hnn : inner 𝕜 y y ≠ 0 := inner_self_ne_zero.mpr hy
        have h3 : (inner 𝕜 y y) • x = (inner 𝕜 y x) • y := (sub_eq_zero.mp hv).symm
        rw [← smul_smul, ← h3, smul_smul, inv_mul_cancel₀ hnn, one_smul]
      have hvpos : 0 < ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ := norm_pos_iff.mpr hv
      positivity
