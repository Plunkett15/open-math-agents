import OMAStatements.S_mo_459972
import Mathlib

/-!
mo-459972: no bound independent of the matrix size exists (already for `d = 1`).

Fix `N` and index by the triangle `{(i, j) : i + j < N}`. On vectors `v` put
`(S v)(i, j) = v(i + 1, j)` and `(T v)(i, j) = v(i, j + 1)` (zero outside the triangle), and let
`X = p + S`, `Y = T`. They commute. Since `S v = T w` for the shifted vector
`w(i, j + 1) = v(i + 1, j)`, we get `p v = X v - Y w`, so `p A^n` is inside `Im X + Im Y`.
For the transposes, pair with `u(i, 0) = (-p)^i`, `u(i, j) = 0` for `j > 0`: then `Y u = 0` and
`X u` is divisible by `p^N`, so every element of `Im Xᵀ + Im Yᵀ` pairs with `u` to a multiple of
`p^N`, while `p^k e_(0,0)` pairs to `p^k`. Hence `p^k A^n` is not inside `Im Xᵀ + Im Yᵀ` for
`k < N`, and `N` is arbitrary.
-/

namespace OMA.Work459972

open Matrix

/-- The triangle `{(i, j) : i + j < N}`. -/
abbrev Tri (N : ℕ) : Type := {q : ℕ × ℕ // q.1 + q.2 < N}

instance instFintypeTri (N : ℕ) : Fintype (Tri N) :=
  Fintype.subtype ((Finset.range N ×ˢ Finset.range N).filter fun q => q.1 + q.2 < N) (by
    intro q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega)

section

variable {A : Type} [CommRing A]

/-- Extension by zero of a vector indexed by the triangle. -/
def ext0 {N : ℕ} (v : Tri N → A) (i j : ℕ) : A :=
  if h : i + j < N then v ⟨(i, j), h⟩ else 0

theorem ext0_of_lt {N : ℕ} (v : Tri N → A) (i j : ℕ) (h : i + j < N) :
    ext0 v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem ext0_of_not_lt {N : ℕ} (v : Tri N → A) (i j : ℕ) (h : ¬ i + j < N) :
    ext0 v i j = 0 := dif_neg h

theorem ext0_add {N : ℕ} (v w : Tri N → A) (i j : ℕ) :
    ext0 (v + w) i j = ext0 v i j + ext0 w i j := by
  by_cases h : i + j < N
  · rw [ext0_of_lt _ _ _ h, ext0_of_lt _ _ _ h, ext0_of_lt _ _ _ h]
    rfl
  · rw [ext0_of_not_lt _ _ _ h, ext0_of_not_lt _ _ _ h, ext0_of_not_lt _ _ _ h, add_zero]

theorem ext0_smul {N : ℕ} (c : A) (v : Tri N → A) (i j : ℕ) :
    ext0 (c • v) i j = c * ext0 v i j := by
  by_cases h : i + j < N
  · rw [ext0_of_lt _ _ _ h, ext0_of_lt _ _ _ h]
    rfl
  · rw [ext0_of_not_lt _ _ _ h, ext0_of_not_lt _ _ _ h, mul_zero]

/-- `X = p + S`. -/
def Xl (N : ℕ) (p : A) : (Tri N → A) →ₗ[A] (Tri N → A) where
  toFun v := fun r => p * v r + ext0 v (r.1.1 + 1) r.1.2
  map_add' v w := by
    funext r
    simp only [Pi.add_apply, ext0_add]
    ring
  map_smul' c v := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, ext0_smul, RingHom.id_apply]
    ring

/-- `Y = T`. -/
def Yl (A : Type) [CommRing A] (N : ℕ) : (Tri N → A) →ₗ[A] (Tri N → A) where
  toFun v := fun r => ext0 v r.1.1 (r.1.2 + 1)
  map_add' v w := by
    funext r
    simp only [Pi.add_apply, ext0_add]
  map_smul' c v := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, ext0_smul, RingHom.id_apply]

theorem Xl_apply (N : ℕ) (p : A) (v : Tri N → A) (r : Tri N) :
    Xl N p v r = p * v r + ext0 v (r.1.1 + 1) r.1.2 := rfl

theorem Yl_apply (N : ℕ) (v : Tri N → A) (r : Tri N) :
    Yl A N v r = ext0 v r.1.1 (r.1.2 + 1) := rfl

theorem ext0_Xl (N : ℕ) (p : A) (v : Tri N → A) (i j : ℕ) :
    ext0 (Xl N p v) i j = p * ext0 v i j + ext0 v (i + 1) j := by
  by_cases h : i + j < N
  · rw [ext0_of_lt _ _ _ h, ext0_of_lt v i j h]
    rfl
  · rw [ext0_of_not_lt _ _ _ h, ext0_of_not_lt v i j h, ext0_of_not_lt v (i + 1) j (by omega)]
    ring

theorem ext0_Yl (N : ℕ) (v : Tri N → A) (i j : ℕ) :
    ext0 (Yl A N v) i j = ext0 v i (j + 1) := by
  by_cases h : i + j < N
  · rw [ext0_of_lt _ _ _ h]
    rfl
  · rw [ext0_of_not_lt _ _ _ h, ext0_of_not_lt v i (j + 1) (by omega)]

theorem comm_lin (N : ℕ) (p : A) : (Xl N p).comp (Yl A N) = (Yl A N).comp (Xl N p) := by
  apply LinearMap.ext
  intro v
  funext r
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Xl_apply, Yl_apply, Yl_apply, ext0_Yl, ext0_Xl]

/-- The matrix of `X`. -/
def Xm (N : ℕ) (p : A) : Matrix (Tri N) (Tri N) A := LinearMap.toMatrix' (Xl N p)

/-- The matrix of `Y`. -/
def Ym (A : Type) [CommRing A] (N : ℕ) : Matrix (Tri N) (Tri N) A := LinearMap.toMatrix' (Yl A N)

theorem Xm_mulVec (N : ℕ) (p : A) (v : Tri N → A) : (Xm N p).mulVec v = Xl N p v := by
  rw [Xm, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

theorem Ym_mulVec (N : ℕ) (v : Tri N → A) : (Ym A N).mulVec v = Yl A N v := by
  rw [Ym, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

theorem commute_XY (N : ℕ) (p : A) : Commute (Xm N p) (Ym A N) := by
  show Xm N p * Ym A N = Ym A N * Xm N p
  rw [Xm, Ym, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, comm_lin]

/-- The shifted vector `w(i, j + 1) = v(i + 1, j)`, `w(i, 0) = 0`. -/
def sh {N : ℕ} (v : Tri N → A) : Tri N → A :=
  fun r => if r.1.2 = 0 then 0 else ext0 v (r.1.1 + 1) (r.1.2 - 1)

theorem ext0_sh {N : ℕ} (v : Tri N → A) (i j : ℕ) :
    ext0 (sh v) i (j + 1) = ext0 v (i + 1) j := by
  by_cases h : i + (j + 1) < N
  · rw [ext0_of_lt _ _ _ h]
    show (if j + 1 = 0 then 0 else ext0 v (i + 1) (j + 1 - 1)) = ext0 v (i + 1) j
    rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
  · rw [ext0_of_not_lt _ _ _ h, ext0_of_not_lt v (i + 1) j (by omega)]

/-- `p A^n` is inside `Im X + Im Y`. -/
theorem cover (N : ℕ) (p : A) (v : Tri N → A) :
    ∃ a b : Tri N → A, p ^ 1 • v = (Xm N p).mulVec a + (Ym A N).mulVec b := by
  refine ⟨v, -(sh v), ?_⟩
  rw [Xm_mulVec, Ym_mulVec, map_neg]
  funext r
  rw [Pi.add_apply, Pi.neg_apply, Xl_apply, Yl_apply, ext0_sh, Pi.smul_apply, smul_eq_mul, pow_one]
  ring

/-- The test vector `u(i, 0) = (-p)^i`, `u(i, j) = 0` for `j > 0`. -/
def w0 (N : ℕ) (p : A) : Tri N → A :=
  fun r => if r.1.2 = 0 then (-p) ^ r.1.1 else 0

theorem ext0_w0_succ (N : ℕ) (p : A) (i j : ℕ) : ext0 (w0 N p) i (j + 1) = 0 := by
  by_cases h : i + (j + 1) < N
  · rw [ext0_of_lt _ _ _ h]
    show (if j + 1 = 0 then (-p) ^ i else 0) = 0
    rw [if_neg (Nat.succ_ne_zero j)]
  · rw [ext0_of_not_lt _ _ _ h]

theorem Yl_w0 (N : ℕ) (p : A) : Yl A N (w0 N p) = 0 := by
  funext r
  rw [Yl_apply, ext0_w0_succ]
  rfl

theorem Xl_w0_dvd (N : ℕ) (p : A) (r : Tri N) : p ^ N ∣ Xl N p (w0 N p) r := by
  rw [Xl_apply]
  obtain ⟨⟨i, j⟩, hij⟩ := r
  show p ^ N ∣ p * (if j = 0 then (-p) ^ i else 0) + ext0 (w0 N p) (i + 1) j
  have hij' : i + j < N := hij
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [if_pos rfl]
    by_cases h : i + 1 + 0 < N
    · rw [ext0_of_lt _ _ _ h]
      show p ^ N ∣ p * (-p) ^ i + (if (0 : ℕ) = 0 then (-p) ^ (i + 1) else 0)
      rw [if_pos rfl]
      have e : p * (-p) ^ i + (-p) ^ (i + 1) = 0 := by ring
      rw [e]
      exact dvd_zero _
    · rw [ext0_of_not_lt _ _ _ h, add_zero]
      have hN : N = i + 1 := by omega
      refine ⟨(-1) ^ i, ?_⟩
      rw [hN, neg_pow p i]
      ring
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [if_neg (Nat.succ_ne_zero j'), ext0_w0_succ, mul_zero, add_zero]
    exact dvd_zero _

end

/-- No function `f` bounds the exponent for the transposes. -/
theorem core (A : Type) [CommRing A] [IsDomain A] (p : A) (hp : Irreducible p) (f : ℕ → ℕ)
    (hf : ∀ (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι A),
      Commute X Y →
      (∀ v : ι → A, ∃ a b : ι → A, p ^ d • v = X.mulVec a + Y.mulVec b) →
      ∀ v : ι → A, ∃ a b : ι → A,
        p ^ (f d) • v = X.transpose.mulVec a + Y.transpose.mulVec b) : False := by
  have hN : 0 + 0 < f 1 + 1 := by omega
  obtain ⟨a, b, hab⟩ := hf 1 (Tri (f 1 + 1)) (Xm (f 1 + 1) p) (Ym A (f 1 + 1))
    (commute_XY (f 1 + 1) p) (cover (f 1 + 1) p) (Pi.single ⟨(0, 0), hN⟩ 1)
  have key := congrArg (fun t => dotProduct (w0 (f 1 + 1) p) t) hab
  simp only [dotProduct_add, dotProduct_smul, dotProduct_mulVec, vecMul_transpose,
    Xm_mulVec, Ym_mulVec, Yl_w0, zero_dotProduct, add_zero, dotProduct_single, mul_one,
    smul_eq_mul] at key
  have h1 : w0 (f 1 + 1) p ⟨(0, 0), hN⟩ = 1 := by
    show (if (0 : ℕ) = 0 then (-p) ^ 0 else 0) = 1
    rw [if_pos rfl, pow_zero]
  rw [h1, mul_one] at key
  have hdvd : p ^ (f 1 + 1) ∣ p ^ f 1 := by
    rw [key]
    exact Finset.dvd_sum fun r _ => Dvd.dvd.mul_right (Xl_w0_dvd (f 1 + 1) p r) _
  have hk : p ^ f 1 ≠ 0 := pow_ne_zero _ hp.ne_zero
  have h2 : p ^ f 1 * p ∣ p ^ f 1 * 1 := by
    rw [mul_one, ← pow_succ]
    exact hdvd
  have h3 : p ∣ 1 := (mul_dvd_mul_iff_left hk).mp h2
  exact hp.1 (isUnit_of_dvd_one h3)

end OMA.Work459972

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459972.main) := by
  intro h
  obtain ⟨f, hf⟩ := h ℤ_[2] ((2 : ℕ) : ℤ_[2]) PadicInt.irreducible_p
  exact OMA.Work459972.core ℤ_[2] ((2 : ℕ) : ℤ_[2]) PadicInt.irreducible_p f hf
