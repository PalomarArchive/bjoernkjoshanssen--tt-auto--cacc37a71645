module

public import Mathlib

/-!
# Rigidity of the truth-table degrees

This statement uses only Mathlib. Reals are binary characteristic functions.
A truth-table computation is a single oracle program that produces a total
binary output for **every** binary oracle. The program may depend on the
pair of reals being compared. The order is the quotient by mutual
reducibility. There is no jump symbol or restriction on the isomorphism.

The program syntax and semantics reproduce the relevant definitions of
the OpenAI DegreeRigidity library (see NOTICE and OAI/PORTING.md). The
substitution argument establishes transitivity inside this file. Only the
final theorem is left for the separate solution.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.TuringRigidity

abbrev Oracle := ℕ → Bool

def oracleFunction (A : Oracle) : ℕ →. ℕ := fun n => Part.some (if A n then 1 else 0)

/-- Partial recursive programs with one oracle instruction. -/
inductive OracleCode where
  | zero | succ | left | right | query
  | pair : OracleCode → OracleCode → OracleCode
  | comp : OracleCode → OracleCode → OracleCode
  | prec : OracleCode → OracleCode → OracleCode
  | find : OracleCode → OracleCode

/-- Finite trees for the program encoding used in the solution. -/
inductive EncodableTree : Type where
  | nat (n : ℕ)
  | cons (a b : EncodableTree)

namespace OracleCode

/-- Lean shares the matcher generated here with the evaluator below.
Keeping the encoding here gives the matcher the same name in both modules.
The evaluator does not inspect the encoding. -/
def toTree : OracleCode → EncodableTree
  | .zero => .cons (.nat 0) (.nat 0)
  | .succ => .cons (.nat 1) (.nat 0)
  | .left => .cons (.nat 2) (.nat 0)
  | .right => .cons (.nat 3) (.nat 0)
  | .query => .cons (.nat 4) (.nat 0)
  | .pair a b => .cons (.nat 5) (.cons (toTree a) (.cons (toTree b) (.nat 0)))
  | .comp a b => .cons (.nat 6) (.cons (toTree a) (.cons (toTree b) (.nat 0)))
  | .prec a b => .cons (.nat 7) (.cons (toTree a) (.cons (toTree b) (.nat 0)))
  | .find a => .cons (.nat 8) (.cons (toTree a) (.nat 0))

def eval (g : ℕ →. ℕ) : OracleCode → ℕ →. ℕ
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => (Nat.unpair n).1
  | .right => fun n => (Nat.unpair n).2
  | .query => g
  | .pair c d => fun n => Nat.pair <$> eval g c n <*> eval g d n
  | .comp c d => fun n => eval g d n >>= eval g c
  | .prec c d => fun p =>
      let (a, n) := Nat.unpair p
      n.rec (eval g c a) fun y ih => do
        let i ← ih
        eval g d (Nat.pair a (Nat.pair y i))
  | .find c => fun a =>
      Nat.rfind fun n => (fun m => m = 0) <$> eval g c (Nat.pair a n)

end OracleCode
end OAI.TuringRigidity

namespace TT
open OAI.TuringRigidity

/-- One program must compute the whole functional, uniformly over all oracles. -/
def IsTTFunctional (Φ : Oracle → Oracle) : Prop :=
  ∃ c : OracleCode, ∀ X : Oracle, OracleCode.eval (oracleFunction X) c = oracleFunction (Φ X)

def TTReducible (A B : Oracle) : Prop := ∃ Φ : Oracle → Oracle, IsTTFunctional Φ ∧ Φ B = A

theorem isTTFunctional_id : IsTTFunctional id :=
  ⟨.query, fun _ => rfl⟩

-- The solution defines substitution in a second module. Give it a fresh
-- matcher here too, instead of reusing the evaluator's one. This option
-- affects executable code generation only. Lean still checks the definition
-- and all its equations, including the substitution theorem below.
set_option bootstrap.genMatcherCode false in
/-- Substitute the program `d` for every oracle query in `c`. -/
noncomputable def substCode (c d : OracleCode) : OracleCode :=
  match c with
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .query => d
  | .pair c₁ c₂ => .pair (substCode c₁ d) (substCode c₂ d)
  | .comp c₁ c₂ => .comp (substCode c₁ d) (substCode c₂ d)
  | .prec c₁ c₂ => .prec (substCode c₁ d) (substCode c₂ d)
  | .find c₁ => .find (substCode c₁ d)

theorem eval_substCode (g : ℕ →. ℕ) (c d : OracleCode) :
    OracleCode.eval g (substCode c d) = OracleCode.eval (OracleCode.eval g d) c := by
  induction c with
  | zero | succ | left | right | query => rfl
  | pair c₁ c₂ h₁ h₂ | comp c₁ c₂ h₁ h₂ | prec c₁ c₂ h₁ h₂ =>
    simp only [substCode, OracleCode.eval, h₁, h₂]
    rfl
  | find c₁ h₁ =>
    simp only [substCode, OracleCode.eval, h₁]
    rfl

theorem IsTTFunctional.comp {Φ Ψ : Oracle → Oracle} (hΦ : IsTTFunctional Φ)
    (hΨ : IsTTFunctional Ψ) : IsTTFunctional (Φ ∘ Ψ) := by
  obtain ⟨c, hc⟩ := hΦ
  obtain ⟨d, hd⟩ := hΨ
  exact ⟨substCode c d, fun X => by rw [eval_substCode, hd, hc]; rfl⟩

theorem TTReducible.refl (A : Oracle) : TTReducible A A := ⟨id, isTTFunctional_id, rfl⟩

theorem TTReducible.trans {A B C : Oracle} (h₁ : TTReducible A B) (h₂ : TTReducible B C) :
    TTReducible A C := by
  obtain ⟨Φ, hΦ, rfl⟩ := h₁
  obtain ⟨Ψ, hΨ, rfl⟩ := h₂
  exact ⟨Φ ∘ Ψ, hΦ.comp hΨ, rfl⟩

instance : IsPreorder Oracle TTReducible where
  refl := TTReducible.refl
  trans _ _ _ := TTReducible.trans

/-- Identify reals exactly when each is truth-table reducible to the other. -/
def TTDegree : Type := Antisymmetrization Oracle TTReducible

instance : PartialOrder TTDegree :=
  @instPartialOrderAntisymmetrization Oracle
    { le := TTReducible
      lt A B := TTReducible A B ∧ ¬ TTReducible B A
      lt_iff_le_not_ge _ _ := Iff.rfl
      le_refl := TTReducible.refl
      le_trans _ _ _ := TTReducible.trans }

/-- Every order automorphism of the truth-table degrees is the identity. -/
theorem rigidity (π : TTDegree ≃o TTDegree) : π = OrderIso.refl TTDegree := by
  sorry

end TT
