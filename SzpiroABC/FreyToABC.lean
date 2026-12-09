import SzpiroABC.FreyNormal

/-!
# Szpiro-type bounds ⇒ abc (triples with `16 ∣ abc`)

Apply the conjectures to the Frey model of a normalized triple:
* modified Szpiro with `6ε` gives `c⁶ ≤ 8|c₄|³ ≪ rad(abc)^{6+6ε}`, i.e. full abc;
* Szpiro with `ε = 2` gives `c² ≤ (abc)² = 256|Δ| ≪ rad(abc)⁸`, i.e. weak abc, exponent 4.

For `16 ∤ abc` the Frey curve is not semistable at 2 under any twist, so these
restrictions are forced by the semistable formulation of the conjectures.
-/

namespace SzpiroABC

private theorem c_le_abc {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) : c ≤ a * b * c :=
  Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)

/-- **Modified Szpiro ⇒ abc** for triples with `16 ∣ abc`. -/
theorem modifiedSzpiro_implies_abc16 : ModifiedSzpiro → ABC16 := by
  intro hM ε hε
  obtain ⟨K, hK, hW⟩ := hM (6 * ε) (by positivity)
  refine ⟨(8 * K) ^ ((6 : ℕ)⁻¹ : ℝ), by positivity, fun a b c t h16 => ?_⟩
  obtain ⟨W, hss, -, hN, hc⟩ := frey_triple_facts t h16
  set R : ℝ := (rad (a * b * c) : ℝ)
  have hR : (0 : ℝ) ≤ R := by positivity
  have hNR : (conductor W : ℝ) ^ (6 + 6 * ε) ≤ R ^ (6 + 6 * ε) :=
    Real.rpow_le_rpow (by positivity) (by simp only [R]; exact_mod_cast hN) (by positivity)
  have hc6 : (c : ℝ) ^ 6 ≤ 8 * K * R ^ (6 + 6 * ε) := by
    have h3 : ((c : ℝ) ^ 2) ^ 3 ≤ (2 * (W.c₄.natAbs : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hc 3
    have := (le_max_left _ _).trans (hW W hss)
    nlinarith
  have hK' : ((8 * K) ^ ((6 : ℕ)⁻¹ : ℝ)) ^ 6 = 8 * K :=
    Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have hRpow : (R ^ (1 + ε)) ^ 6 = R ^ (6 + 6 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR]; congr 1; push_cast; ring
  have key : (c : ℝ) ^ 6 ≤ ((8 * K) ^ ((6 : ℕ)⁻¹ : ℝ) * R ^ (1 + ε)) ^ 6 := by
    rw [mul_pow, hK', hRpow]; linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp key

/-- **Szpiro ⇒ weak abc with exponent 4** for triples with `16 ∣ abc`. -/
theorem szpiro_implies_weakABC16 : Szpiro → WeakABC16 4 := by
  intro hS
  obtain ⟨K, hK, hW⟩ := hS 2 (by norm_num)
  refine ⟨16 * Real.sqrt K, by positivity, fun a b c t h16 => ?_⟩
  obtain ⟨W, hss, hΔ, hN, -⟩ := frey_triple_facts t h16
  set R : ℝ := (rad (a * b * c) : ℝ)
  have hR : (0 : ℝ) ≤ R := by positivity
  have hNR : (conductor W : ℝ) ^ ((6 : ℝ) + 2) ≤ R ^ ((6 : ℝ) + 2) :=
    Real.rpow_le_rpow (by positivity) (by simp only [R]; exact_mod_cast hN) (by positivity)
  have h8 : R ^ ((6 : ℝ) + 2) = (R ^ (4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num
  have hcabc : (c : ℝ) ≤ ((a * b * c : ℕ) : ℝ) := by exact_mod_cast c_le_abc t.pos_a t.pos_b
  have hΔR : (256 : ℝ) * (W.Δ.natAbs : ℝ) = ((a * b * c : ℕ) : ℝ) ^ 2 := by exact_mod_cast hΔ
  have key : (c : ℝ) ^ 2 ≤ (16 * Real.sqrt K * R ^ (4 : ℝ)) ^ 2 := by
    have : (c : ℝ) ^ 2 ≤ ((a * b * c : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcabc 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, ← h8]
    nlinarith [hW W hss]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp key

end SzpiroABC

#print axioms SzpiroABC.modifiedSzpiro_implies_abc16
#print axioms SzpiroABC.szpiro_implies_weakABC16
