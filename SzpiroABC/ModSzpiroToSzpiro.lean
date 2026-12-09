import SzpiroABC.Defs

/-!
# Modified Szpiro ⇒ Szpiro

From `1728 Δ = c₄³ − c₆²` we get `|Δ| ≤ |c₄|³ + c₆² ≤ 2 · max(|c₄|³, c₆²)`.
-/

namespace SzpiroABC

theorem natAbs_Δ_le (W : WeierstrassCurve ℤ) :
    (W.Δ.natAbs : ℝ) ≤ (W.c₄.natAbs : ℝ) ^ 3 + (W.c₆.natAbs : ℝ) ^ 2 := by
  have h : |W.Δ| ≤ |W.c₄| ^ 3 + |W.c₆| ^ 2 :=
    calc |W.Δ| ≤ |1728 * W.Δ| := by rw [abs_mul]; norm_num; nlinarith [abs_nonneg W.Δ]
      _ = |W.c₄ ^ 3 - W.c₆ ^ 2| := by rw [W.c_relation]
      _ ≤ |W.c₄| ^ 3 + |W.c₆| ^ 2 := by rw [← abs_pow, ← abs_pow]; exact abs_sub _ _
  have hc : ((|W.Δ| : ℤ) : ℝ) ≤ ((|W.c₄| ^ 3 + |W.c₆| ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
  simpa [Nat.cast_natAbs] using hc

/-- **Modified Szpiro ⇒ Szpiro.** -/
theorem modifiedSzpiro_implies_szpiro : ModifiedSzpiro → Szpiro := by
  intro hM ε hε
  obtain ⟨K, hK, hW⟩ := hM ε hε
  refine ⟨2 * K, by positivity, fun W hW' => ?_⟩
  have hb := hW W hW'
  have h1 := (le_max_left _ _).trans hb
  have h2 := (le_max_right _ _).trans hb
  linarith [natAbs_Δ_le W]

end SzpiroABC

#print axioms SzpiroABC.modifiedSzpiro_implies_szpiro
