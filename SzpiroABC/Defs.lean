import SzpiroABC.Radical
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements: abc, Szpiro, modified Szpiro

Everything is stated elementarily, with no conductor or Néron-model API. The key fact:

For an integral Weierstrass model `W` over `ℤ` with `Δ ≠ 0` and `gcd(c₄, Δ) = 1`,
* `W` is a global minimal model (`v_p(c₄) = 0 < 4` at every bad prime),
* every bad prime is multiplicative, so `E` is semistable, and
* the conductor is `N = rad |Δ|`.

Conversely every semistable `E/ℚ` has such a model (ℚ has class number 1), so `Szpiro`
below is exactly Szpiro's conjecture for semistable curves (Silverman, AEC, VII.5.1).

These are definitions, not assertions: nothing in this library claims `ABC` is true.
-/

namespace SzpiroABC

/-- Hypotheses on a triple `a + b = c` shared by every abc-type statement. -/
structure ABCTriple (a b c : ℕ) : Prop where
  pos_a : 0 < a
  pos_b : 0 < b
  sum : a + b = c
  coprime : Nat.Coprime a b

/-- **abc conjecture** (Masser–Oesterlé). Open. -/
def ABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, ABCTriple a b c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- abc restricted to triples with `16 ∣ abc`. -/
def ABC16 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, ABCTriple a b c → 16 ∣ a * b * c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- **Weak abc with exponent `κ`**, restricted to triples with `16 ∣ abc`. -/
def WeakABC16 (κ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, ABCTriple a b c → 16 ∣ a * b * c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ κ

/-- A nonsingular, globally minimal, semistable integral Weierstrass model. -/
def SemistableModel (W : WeierstrassCurve ℤ) : Prop :=
  W.Δ ≠ 0 ∧ IsCoprime W.c₄ W.Δ

/-- Conductor of a semistable minimal model: `N = rad |Δ|`. -/
def conductor (W : WeierstrassCurve ℤ) : ℕ := rad W.Δ.natAbs

/-- **Szpiro's conjecture** (semistable form): `|Δ| ≪_ε N^{6+ε}`. Open. -/
def Szpiro : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ W : WeierstrassCurve ℤ, SemistableModel W →
    (W.Δ.natAbs : ℝ) ≤ K * (conductor W : ℝ) ^ (6 + ε)

/-- **Modified Szpiro conjecture** (Oesterlé): `max(|c₄|³, c₆²) ≪_ε N^{6+ε}`. Open. -/
def ModifiedSzpiro : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ W : WeierstrassCurve ℤ, SemistableModel W →
    max ((W.c₄.natAbs : ℝ) ^ 3) ((W.c₆.natAbs : ℝ) ^ 2) ≤ K * (conductor W : ℝ) ^ (6 + ε)

theorem one_le_conductor (W : WeierstrassCurve ℤ) : (1 : ℝ) ≤ conductor W := by
  exact_mod_cast one_le_rad _

end SzpiroABC

#print axioms SzpiroABC.one_le_conductor
