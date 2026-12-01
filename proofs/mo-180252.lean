import OMAStatements.S_mo_180252
import Mathlib

/-!
mo-180252: the composition of two universal order-preserving maps need not be universal.

Counterexample (found by computer search, checked by hand below).
* `TT` is the tree `bot < a < t1`, `bot < b < t2`.
* `DD` is the diamond `d0 < d1 < d3`, `d0 < d2 < d3`.
* `TX` has seven points: `p1 < m`, `p2 < m`, `p1 < q1 < r1`, `p2 < q2 < r2`.
* `f : TX → TT` sends `p1, p2, m` to `bot`, `q1` to `b`, `r1` to `t2`, `q2` to `a`, `r2` to `t1`.
* `g : TT → DD` sends `bot` to `d0`, `a` to `d1`, `b` to `d2`, and `t1, t2` to `d3`.
Both are universal, but `kk : TX → DD` (`p1, q1, r1` to `d1`; `p2, q2, r2` to `d2`; `m` to `d3`)
never agrees with `g ∘ f`.
-/

namespace OMA.Work180252

open OMA.S_mo_180252

universe u v w

inductive TT : Type u
  | bot | a | t1 | b | t2
  deriving DecidableEq

inductive DD : Type u
  | d0 | d1 | d2 | d3
  deriving DecidableEq

inductive TX : Type u
  | p1 | p2 | m | q1 | r1 | q2 | r2
  deriving DecidableEq

def TT.leb : TT.{u} → TT.{u} → Bool
  | .bot, _ => true
  | .a, .a => true
  | .a, .t1 => true
  | .t1, .t1 => true
  | .b, .b => true
  | .b, .t2 => true
  | .t2, .t2 => true
  | _, _ => false

def DD.leb : DD.{u} → DD.{u} → Bool
  | .d0, _ => true
  | _, .d3 => true
  | .d1, .d1 => true
  | .d2, .d2 => true
  | _, _ => false

def TX.leb : TX.{u} → TX.{u} → Bool
  | .p1, .p1 => true
  | .p1, .m => true
  | .p1, .q1 => true
  | .p1, .r1 => true
  | .p2, .p2 => true
  | .p2, .m => true
  | .p2, .q2 => true
  | .p2, .r2 => true
  | .m, .m => true
  | .q1, .q1 => true
  | .q1, .r1 => true
  | .r1, .r1 => true
  | .q2, .q2 => true
  | .q2, .r2 => true
  | .r2, .r2 => true
  | _, _ => false

instance : PartialOrder TT.{u} where
  le x y := TT.leb x y = true
  le_refl := by
    intro x
    show TT.leb x x = true
    cases x <;> rfl
  le_trans := by
    intro x y z
    show TT.leb x y = true → TT.leb y z = true → TT.leb x z = true
    cases x <;> cases y <;> cases z <;> decide
  le_antisymm := by
    intro x y
    show TT.leb x y = true → TT.leb y x = true → x = y
    cases x <;> cases y <;> decide

instance : PartialOrder DD.{u} where
  le x y := DD.leb x y = true
  le_refl := by
    intro x
    show DD.leb x x = true
    cases x <;> rfl
  le_trans := by
    intro x y z
    show DD.leb x y = true → DD.leb y z = true → DD.leb x z = true
    cases x <;> cases y <;> cases z <;> decide
  le_antisymm := by
    intro x y
    show DD.leb x y = true → DD.leb y x = true → x = y
    cases x <;> cases y <;> decide

instance : PartialOrder TX.{u} where
  le x y := TX.leb x y = true
  le_refl := by
    intro x
    show TX.leb x x = true
    cases x <;> rfl
  le_trans := by
    intro x y z
    show TX.leb x y = true → TX.leb y z = true → TX.leb x z = true
    cases x <;> cases y <;> cases z <;> decide
  le_antisymm := by
    intro x y
    show TX.leb x y = true → TX.leb y x = true → x = y
    cases x <;> cases y <;> decide

instance (x y : TT.{u}) : Decidable (x ≤ y) := inferInstanceAs (Decidable (TT.leb x y = true))

instance (x y : DD.{u}) : Decidable (x ≤ y) := inferInstanceAs (Decidable (DD.leb x y = true))

instance (x y : TX.{u}) : Decidable (x ≤ y) := inferInstanceAs (Decidable (TX.leb x y = true))

/-- Two elements of the tree other than `bot` with a common upper bound lie on the same branch. -/
theorem lemA : ∀ x y z : TT.{u}, x ≠ TT.bot → y ≠ TT.bot → x ≤ z → y ≤ z →
    (TT.a ≤ x ∧ TT.a ≤ y) ∨ (TT.b ≤ x ∧ TT.b ≤ y) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

theorem lemB : ∀ x y z : TT.{u}, TT.a ≤ x → x ≤ y → y ≤ z → y ≠ TT.a → z ≠ TT.t1 → False := by
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

theorem lemC : ∀ x y z : TT.{u}, TT.b ≤ x → x ≤ y → y ≤ z → y ≠ TT.b → z ≠ TT.t2 → False := by
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

theorem lemD1 : ∀ x y z : DD.{u}, x ≤ y → y ≤ z → y ≠ DD.d1 → z ≠ DD.d3 →
    x = DD.d0 ∨ x = DD.d2 := by
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

theorem lemD2 : ∀ x y z : DD.{u}, x ≤ y → y ≤ z → y ≠ DD.d2 → z ≠ DD.d3 →
    x = DD.d0 ∨ x = DD.d1 := by
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

def fFun : TX.{u} → TT.{v}
  | .p1 => .bot
  | .p2 => .bot
  | .m => .bot
  | .q1 => .b
  | .r1 => .t2
  | .q2 => .a
  | .r2 => .t1

def gFun : TT.{u} → DD.{v}
  | .bot => .d0
  | .a => .d1
  | .t1 => .d3
  | .b => .d2
  | .t2 => .d3

def kFun : TX.{u} → DD.{v}
  | .p1 => .d1
  | .p2 => .d2
  | .m => .d3
  | .q1 => .d1
  | .r1 => .d1
  | .q2 => .d2
  | .r2 => .d2

def fHom : TX.{u} →o TT.{v} where
  toFun := fFun
  monotone' := by
    intro x y
    cases x <;> cases y <;> decide

def gHom : TT.{u} →o DD.{v} where
  toFun := gFun
  monotone' := by
    intro x y
    cases x <;> cases y <;> decide

def kHom : TX.{u} →o DD.{v} where
  toFun := kFun
  monotone' := by
    intro x y
    cases x <;> cases y <;> decide

theorem universal_f : Universal (fHom : TX.{u} →o TT.{v}) := by
  intro k
  by_contra hne
  have h : ∀ x, k x ≠ fHom x := fun x hx => hne ⟨x, hx⟩
  have m1 : k TX.p1 ≤ k TX.m := k.monotone (by decide)
  have m2 : k TX.p2 ≤ k TX.m := k.monotone (by decide)
  have m3 : k TX.p1 ≤ k TX.q1 := k.monotone (by decide)
  have m4 : k TX.q1 ≤ k TX.r1 := k.monotone (by decide)
  have m5 : k TX.p2 ≤ k TX.q2 := k.monotone (by decide)
  have m6 : k TX.q2 ≤ k TX.r2 := k.monotone (by decide)
  rcases lemA (k TX.p1) (k TX.p2) (k TX.m) (h TX.p1) (h TX.p2) m1 m2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lemB (k TX.p2) (k TX.q2) (k TX.r2) h2 m5 m6 (h TX.q2) (h TX.r2)
  · exact lemC (k TX.p1) (k TX.q1) (k TX.r1) h1 m3 m4 (h TX.q1) (h TX.r1)

theorem universal_g : Universal (gHom : TT.{u} →o DD.{v}) := by
  intro k
  by_contra hne
  have h : ∀ x, k x ≠ gHom x := fun x hx => hne ⟨x, hx⟩
  have m1 : k TT.bot ≤ k TT.a := k.monotone (by decide)
  have m2 : k TT.a ≤ k TT.t1 := k.monotone (by decide)
  have m3 : k TT.bot ≤ k TT.b := k.monotone (by decide)
  have m4 : k TT.b ≤ k TT.t2 := k.monotone (by decide)
  have h0 : k TT.bot ≠ DD.d0 := h TT.bot
  rcases lemD1 (k TT.bot) (k TT.a) (k TT.t1) m1 m2 (h TT.a) (h TT.t1) with e1 | e1
  · exact h0 e1
  · rcases lemD2 (k TT.bot) (k TT.b) (k TT.t2) m3 m4 (h TT.b) (h TT.t2) with e2 | e2
    · exact h0 e2
    · rw [e1] at e2
      exact absurd e2 (by decide)

theorem not_universal_comp :
    ¬ Universal ((gHom : TT.{v} →o DD.{w}).comp (fHom : TX.{u} →o TT.{v})) := by
  intro hU
  obtain ⟨x, hx⟩ := hU kHom
  cases x <;> exact absurd hx (by decide)

end OMA.Work180252

theorem OMA.solution : type_of% @OMA.S_mo_180252.main := by
  intro h
  exact OMA.Work180252.not_universal_comp
    (h _ _ _ OMA.Work180252.fHom OMA.Work180252.gHom
      OMA.Work180252.universal_f OMA.Work180252.universal_g)
