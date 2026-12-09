import SzpiroABC.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

/-!
# The minimal Frey model

For a coprime triple `A + B = C` with `A ≡ -1 (mod 4)` and `16 ∣ B`, the Frey curve
`y² = x(x − A)(x + B)` has the minimal model
  `y² + xy = x³ + ((B − A − 1)/4) x² − (AB/16) x`.
Writing `A = 4u − 1`, `B = 16v` makes every coefficient an integer polynomial in `u, v`.
-/

namespace SzpiroABC

open WeierstrassCurve

/-- The minimal Frey model attached to `A = 4u − 1`, `B = 16v`, `C = A + B`. -/
def frey (u v : ℤ) : WeierstrassCurve ℤ where
  a₁ := 1
  a₂ := 4 * v - u
  a₃ := 0
  a₄ := -((4 * u - 1) * v)
  a₆ := 0

section
variable (u v : ℤ)

/-- `A = 4u − 1`. -/
abbrev fA : ℤ := 4 * u - 1
/-- `B = 16v`. -/
abbrev fB : ℤ := 16 * v
/-- `C = A + B`. -/
abbrev fC : ℤ := fA u + fB v

theorem frey_Δ : (frey u v).Δ = (fA u * v * fC u v) ^ 2 := by
  simp only [frey, Δ, b₂, b₄, b₆, b₈]; ring

/-- `256 Δ = (ABC)²`: the Frey discriminant `(abc)²/2⁸`. -/
theorem frey_Δ_eq : 256 * (frey u v).Δ = (fA u * fB v * fC u v) ^ 2 := by
  rw [frey_Δ]; ring

theorem frey_c₄ : (frey u v).c₄ = fA u ^ 2 + fA u * fB v + fB v ^ 2 := by
  simp only [frey, c₄, b₂, b₄]; ring

/-- `2 c₄ = A² + B² + C²`. -/
theorem frey_two_c₄ : 2 * (frey u v).c₄ = fA u ^ 2 + fB v ^ 2 + fC u v ^ 2 := by
  rw [frey_c₄]; ring

theorem frey_c₆ :
    2 * (frey u v).c₆ = (fA u - fB v) * (2 * fA u + fB v) * (fA u + 2 * fB v) := by
  simp only [frey, c₆, b₂, b₄, b₆]; ring

/-- **The Frey curve of a coprime triple is semistable**, and the model is minimal:
`gcd(c₄, Δ) = 1` reduces to `gcd(A, B) = 1`. -/
theorem frey_semistable (hAB : IsCoprime (fA u) (fB v)) (hv : v ≠ 0)
    (hA : fA u ≠ 0) (hC : fC u v ≠ 0) : SemistableModel (frey u v) := by
  have hAv : IsCoprime (fA u) v := hAB.of_mul_right_right
  have hAC : IsCoprime (fA u) (fC u v) := by
    simpa [add_comm] using hAB.add_mul_left_right 1
  have hBC : IsCoprime (fB v) (fC u v) := by
    simpa using hAB.symm.add_mul_left_right 1
  -- c₄ = B² + A(A + B)
  have c_A : IsCoprime (frey u v).c₄ (fA u) := by
    convert (hAB.symm.pow_left (m := 2)).add_mul_left_left (fA u + fB v) using 1
    rw [frey_c₄]; ring
  -- c₄ = A² + v(16A + 256v)
  have c_v : IsCoprime (frey u v).c₄ v := by
    convert (hAv.pow_left (m := 2)).add_mul_left_left (16 * fA u + 256 * v) using 1
    rw [frey_c₄]; ring
  -- c₄ = −AB + C²
  have c_C : IsCoprime (frey u v).c₄ (fC u v) := by
    convert (hAC.mul_left hBC).neg_left.add_mul_left_left (fC u v) using 1
    rw [frey_c₄]; ring
  refine ⟨?_, ?_⟩ <;> rw [frey_Δ]
  · exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero hA hv) hC)
  · exact ((c_A.mul_right c_v).mul_right c_C).pow_right

end

/-! Sanity check: `−5 + 32 = 27` (`u = −1`, `v = 2`): `Δ = 270²`, `c₄ = 889`. -/
example : (frey (-1) 2).Δ = 72900 := by rw [frey_Δ]; norm_num
example : (frey (-1) 2).c₄ = 889 := by rw [frey_c₄]; norm_num
example : SemistableModel (frey (-1) 2) :=
  frey_semistable (-1) 2 (by norm_num [Int.isCoprime_iff_gcd_eq_one]) (by norm_num)
    (by norm_num) (by norm_num)

end SzpiroABC

#print axioms SzpiroABC.frey_semistable
