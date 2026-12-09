import SzpiroABC.ModSzpiroToSzpiro
import Mathlib.Tactic.LinearCombination

/-!
# abc ⇒ modified Szpiro (Oesterlé)

For a semistable integral model `W` (`Δ ≠ 0`, `IsCoprime c₄ Δ`) we have
`c₄³ = c₆² + 1728 Δ`, and every common divisor of `|c₄|³` and `1728 |Δ|` divides `1728`.
Applying abc to the (rearranged) triple `(|c₄|³, c₆², 1728|Δ|)` after dividing out the gcd
gives `max(|c₄|³, c₆²) ≪ (|c₄| |c₆| N)^{1+ε}`, and `|c₄||c₆| ≤ M^{5/6}` closes the argument.
-/

namespace SzpiroABC

open WeierstrassCurve

/-! ## abc for triples with bounded gcd -/

/-- abc, allowing a common factor dividing `1728` and allowing zero terms. -/
theorem abc_bounded_gcd (hABC : ABC) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y z : ℕ, x + y = z → (∀ d : ℕ, d ∣ x → d ∣ y → d ∣ 1728) →
      (z : ℝ) ≤ K * (rad (x * y * z) : ℝ) ^ (1 + ε) := by
  obtain ⟨K₀, hK₀, h⟩ := hABC ε hε
  refine ⟨1728 * (K₀ + 1), by positivity, ?_⟩
  intro x y z hxyz hd
  have hr : (1 : ℝ) ≤ (rad (x * y * z) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow (by exact_mod_cast one_le_rad _) (by linarith)
  have hg : Nat.gcd x y ∣ 1728 := hd _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg' : ((Nat.gcd x y : ℕ) : ℝ) ≤ 1728 := by exact_mod_cast Nat.le_of_dvd (by norm_num) hg
  obtain ⟨x', y', hcop, hx, hy⟩ := Nat.exists_coprime x y
  set g := Nat.gcd x y with hgdef
  have hz : z = (x' + y') * g := by rw [← hxyz, hx, hy]; ring
  have hK1 : (1728 : ℝ) ≤ 1728 * (K₀ + 1) * (rad (x * y * z) : ℝ) ^ (1 + ε) := by
    nlinarith
  rcases Nat.eq_zero_or_pos x' with hx0 | hx0
  · rw [hx0, Nat.coprime_zero_left] at hcop
    have : (z : ℝ) ≤ 1728 := by rw [hz, hx0, hcop]; push_cast; linarith
    linarith
  rcases Nat.eq_zero_or_pos y' with hy0 | hy0
  · rw [hy0, Nat.coprime_zero_right] at hcop
    have : (z : ℝ) ≤ 1728 := by rw [hz, hy0, hcop]; push_cast; linarith
    linarith
  rcases Nat.eq_zero_or_pos g with hg0 | hgpos
  · have : (z : ℝ) = 0 := by rw [hz, hg0]; push_cast; ring
    rw [this]; positivity
  have habc := h x' y' (x' + y') ⟨hx0, hy0, rfl, hcop⟩
  have hne : x * y * z ≠ 0 := by
    rw [hx, hy, hz]; positivity
  have hdvd : x' * y' * (x' + y') ∣ x * y * z :=
    ⟨g ^ 3, by rw [hx, hy, hz]; ring⟩
  have hrad : (rad (x' * y' * (x' + y')) : ℝ) ^ (1 + ε) ≤ (rad (x * y * z) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast rad_mono hdvd hne) (by linarith)
  have hgpos' : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hrnn : (0 : ℝ) ≤ (rad (x' * y' * (x' + y')) : ℝ) ^ (1 + ε) := by positivity
  have h1 : ((x' + y' : ℕ) : ℝ) ≤ K₀ * (rad (x * y * z) : ℝ) ^ (1 + ε) :=
    habc.trans (mul_le_mul_of_nonneg_left hrad hK₀.le)
  have hzr : (z : ℝ) = ((x' + y' : ℕ) : ℝ) * g := by rw [hz]; push_cast; ring
  rw [hzr]
  have hx'y' : (0 : ℝ) ≤ ((x' + y' : ℕ) : ℝ) := by positivity
  have hR : (0 : ℝ) ≤ (rad (x * y * z) : ℝ) ^ (1 + ε) := by positivity
  calc ((x' + y' : ℕ) : ℝ) * g ≤ (K₀ * (rad (x * y * z) : ℝ) ^ (1 + ε)) * 1728 :=
        mul_le_mul h1 hg' hgpos'.le (by positivity)
    _ ≤ 1728 * (K₀ + 1) * (rad (x * y * z) : ℝ) ^ (1 + ε) := by nlinarith

/-- Three-term version: whichever of the three relations holds, `X` and `Y` are bounded. -/
theorem abc_three (hABC : ABC) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ X Y Z : ℕ, (X + Y = Z ∨ X + Z = Y ∨ Y + Z = X) →
      (∀ d : ℕ, d ∣ X → d ∣ Z → d ∣ 1728) →
      (X : ℝ) ≤ K * (rad (X * Y * Z) : ℝ) ^ (1 + ε) ∧
      (Y : ℝ) ≤ K * (rad (X * Y * Z) : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hK, h⟩ := abc_bounded_gcd hABC hε
  refine ⟨K, hK, ?_⟩
  intro X Y Z hrel hd
  rcases hrel with e | e | e
  · have hb := h X Y Z e (fun d h1 h2 => hd d h1 (e ▸ Nat.dvd_add h1 h2))
    have h1 : (X : ℝ) ≤ Z := by exact_mod_cast (show X ≤ Z by omega)
    have h2 : (Y : ℝ) ≤ Z := by exact_mod_cast (show Y ≤ Z by omega)
    exact ⟨h1.trans hb, h2.trans hb⟩
  · have hb := h X Z Y e hd
    rw [show X * Z * Y = X * Y * Z by ring] at hb
    have h1 : (X : ℝ) ≤ Y := by exact_mod_cast (show X ≤ Y by omega)
    exact ⟨h1.trans hb, hb⟩
  · have hb := h Y Z X e (fun d h1 h2 => hd d (e ▸ Nat.dvd_add h1 h2) h2)
    rw [show Y * Z * X = X * Y * Z by ring] at hb
    have h1 : (Y : ℝ) ≤ X := by exact_mod_cast (show Y ≤ X by omega)
    exact ⟨hb, h1.trans hb⟩

/-! ## Real-analytic step -/

theorem real_step {M A B L t : ℝ} (hM : 0 < M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA3 : A ^ 3 ≤ M) (hB2 : B ^ 2 ≤ M) (ht0 : 0 ≤ t) (ht : 5 * t < 6)
    (h : M ≤ L * (A * B) ^ t) : M ≤ L ^ (1 / (1 - 5 * t / 6)) := by
  have hA' : A ≤ M ^ ((1 : ℝ) / 3) := by
    calc A = (A ^ 3) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
      _ ≤ M ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hA3 (by norm_num)
  have hB' : B ≤ M ^ ((1 : ℝ) / 2) := by
    calc B = (B ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num
      _ ≤ M ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hB2 (by norm_num)
  have hAB : A * B ≤ M ^ ((5 : ℝ) / 6) := by
    calc A * B ≤ M ^ ((1 : ℝ) / 3) * M ^ ((1 : ℝ) / 2) :=
          mul_le_mul hA' hB' hB (by positivity)
      _ = M ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add hM]; norm_num
  have h2 : (A * B) ^ t ≤ M ^ ((5 : ℝ) / 6 * t) := by
    rw [Real.rpow_mul hM.le]
    exact Real.rpow_le_rpow (by positivity) hAB ht0
  have hs : 0 < 1 - 5 * t / 6 := by linarith
  have hsplit : M = M ^ ((5 : ℝ) / 6 * t) * M ^ (1 - 5 * t / 6) := by
    rw [← Real.rpow_add hM, show (5 : ℝ) / 6 * t + (1 - 5 * t / 6) = 1 by ring, Real.rpow_one]
  have hABt : 0 ≤ (A * B) ^ t := Real.rpow_nonneg (mul_nonneg hA hB) t
  have hL : 0 ≤ L := by
    by_contra hL
    have hL' : L < 0 := lt_of_not_ge hL
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hL'.le hABt]
  have hpos : 0 < M ^ ((5 : ℝ) / 6 * t) := Real.rpow_pos_of_pos hM _
  have hMs : M ^ (1 - 5 * t / 6) ≤ L := by
    have : M ^ ((5 : ℝ) / 6 * t) * M ^ (1 - 5 * t / 6) ≤ M ^ ((5 : ℝ) / 6 * t) * L := by
      rw [← hsplit]
      calc M ≤ L * (A * B) ^ t := h
        _ ≤ L * M ^ ((5 : ℝ) / 6 * t) := mul_le_mul_of_nonneg_left h2 hL
        _ = M ^ ((5 : ℝ) / 6 * t) * L := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  calc M = (M ^ (1 - 5 * t / 6)) ^ (1 / (1 - 5 * t / 6)) := by
        rw [← Real.rpow_mul hM.le, mul_one_div_cancel hs.ne', Real.rpow_one]
    _ ≤ L ^ (1 / (1 - 5 * t / 6)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) hMs (by positivity)

/-! ## The elliptic-curve side -/

section Curve
variable (W : WeierstrassCurve ℤ)

/-- Degenerate case: if `c₄ = 0` or `c₆ = 0` then `max(|c₄|³, c₆²) ≤ 1728`. -/
theorem degenerate_bound (hW : SemistableModel W) (h0 : W.c₄ = 0 ∨ W.c₆ = 0) :
    max ((W.c₄.natAbs : ℝ) ^ 3) ((W.c₆.natAbs : ℝ) ^ 2) ≤ 1728 := by
  have hrel := W.c_relation
  have hX : ((W.c₄.natAbs : ℕ) : ℤ) ^ 3 = |W.c₄| ^ 3 := by rw [Int.natCast_natAbs]
  have hY : ((W.c₆.natAbs : ℕ) : ℤ) ^ 2 = W.c₆ ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have hu : IsUnit W.Δ := by
    rcases h0 with h | h
    · have := hW.2; rw [h] at this; exact isCoprime_zero_left.mp this
    · have hc : IsCoprime (W.c₄ ^ 3) W.Δ := hW.2.pow_left
      refine hc.isUnit_of_dvd' ⟨1728, ?_⟩ dvd_rfl
      rw [h] at hrel; linear_combination -hrel
  have hD : W.Δ = 1 ∨ W.Δ = -1 := Int.isUnit_iff.mp hu
  have hXi : ((W.c₄.natAbs : ℕ) : ℤ) ^ 3 ≤ 1728 := by
    rw [hX]
    rcases h0 with h | h
    · rw [h]; norm_num
    · rw [← abs_pow]
      have : W.c₄ ^ 3 = 1728 * W.Δ := by rw [h] at hrel; linear_combination -hrel
      rw [this]; rcases hD with hD | hD <;> rw [hD] <;> norm_num
  have hYi : ((W.c₆.natAbs : ℕ) : ℤ) ^ 2 ≤ 1728 := by
    rw [hY]
    rcases h0 with h | h
    · rw [h] at hrel
      rcases hD with hD | hD <;> rw [hD] at hrel <;> nlinarith [sq_nonneg W.c₆]
    · rw [h]; norm_num
  have hXr : ((W.c₄.natAbs : ℝ)) ^ 3 ≤ 1728 := by exact_mod_cast hXi
  have hYr : ((W.c₆.natAbs : ℝ)) ^ 2 ≤ 1728 := by exact_mod_cast hYi
  exact max_le hXr hYr

/-- The three nonnegative integers `|c₄|³, c₆², 1728|Δ|` satisfy one additive relation. -/
theorem three_relation :
    W.c₄.natAbs ^ 3 + W.c₆.natAbs ^ 2 = 1728 * W.Δ.natAbs ∨
    W.c₄.natAbs ^ 3 + 1728 * W.Δ.natAbs = W.c₆.natAbs ^ 2 ∨
    W.c₆.natAbs ^ 2 + 1728 * W.Δ.natAbs = W.c₄.natAbs ^ 3 := by
  have hrel := W.c_relation
  have hX : ((W.c₄.natAbs ^ 3 : ℕ) : ℤ) = |W.c₄| ^ 3 := by push_cast; rfl
  have hY : ((W.c₆.natAbs ^ 2 : ℕ) : ℤ) = W.c₆ ^ 2 := by
    push_cast; rw [sq_abs]
  have hZ : ((1728 * W.Δ.natAbs : ℕ) : ℤ) = 1728 * |W.Δ| := by
    push_cast; rfl
  rcases le_or_gt 0 W.c₄ with ha0 | ha0 <;> rcases le_or_gt 0 W.Δ with hD0 | hD0
  · right; right
    have : ((W.c₆.natAbs ^ 2 : ℕ) : ℤ) + ((1728 * W.Δ.natAbs : ℕ) : ℤ)
        = ((W.c₄.natAbs ^ 3 : ℕ) : ℤ) := by
      rw [hX, hY, hZ, abs_of_nonneg ha0, abs_of_nonneg hD0]; linear_combination hrel
    exact_mod_cast this
  · right; left
    have : ((W.c₄.natAbs ^ 3 : ℕ) : ℤ) + ((1728 * W.Δ.natAbs : ℕ) : ℤ)
        = ((W.c₆.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [hX, hY, hZ, abs_of_nonneg ha0, abs_of_neg hD0]; linear_combination -hrel
    exact_mod_cast this
  · exfalso
    have h1 : 0 < (-W.c₄) ^ 3 := by have := neg_pos.mpr ha0; positivity
    have h2 : (-W.c₄) ^ 3 = -W.c₄ ^ 3 := by ring
    nlinarith [sq_nonneg W.c₆]
  · left
    have : ((W.c₄.natAbs ^ 3 : ℕ) : ℤ) + ((W.c₆.natAbs ^ 2 : ℕ) : ℤ)
        = ((1728 * W.Δ.natAbs : ℕ) : ℤ) := by
      rw [hX, hY, hZ, abs_of_neg ha0, abs_of_neg hD0]; linear_combination hrel
    exact_mod_cast this

/-- Common divisors of `|c₄|³` and `1728|Δ|` divide `1728`. -/
theorem common_dvd_1728 (hW : SemistableModel W) (d : ℕ) (h1 : d ∣ W.c₄.natAbs ^ 3)
    (h2 : d ∣ 1728 * W.Δ.natAbs) : d ∣ 1728 := by
  have h1' : (d : ℤ) ∣ W.c₄ ^ 3 := by rw [Int.ofNat_dvd_left, Int.natAbs_pow]; exact h1
  have h2' : (d : ℤ) ∣ 1728 * W.Δ := by
    rw [Int.ofNat_dvd_left, Int.natAbs_mul]; exact h2
  have hc : IsCoprime (d : ℤ) W.Δ := (hW.2.pow_left (m := 3)).of_isCoprime_of_dvd_left h1'
  have : (d : ℤ) ∣ ((1728 : ℕ) : ℤ) := by exact_mod_cast hc.dvd_of_dvd_mul_right h2'
  exact Int.natCast_dvd_natCast.mp this

/-- `rad(|c₄|³ · c₆² · 1728|Δ|) ≤ |c₄| |c₆| · 1728 · N`. -/
theorem rad_triple_le (ha : W.c₄ ≠ 0) (hb : W.c₆ ≠ 0) :
    rad (W.c₄.natAbs ^ 3 * W.c₆.natAbs ^ 2 * (1728 * W.Δ.natAbs)) ≤
      W.c₄.natAbs * W.c₆.natAbs * (1728 * conductor W) := by
  have ha' : W.c₄.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hb' : W.c₆.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have e1 : rad (W.c₄.natAbs ^ 3) ≤ W.c₄.natAbs := by
    rw [rad_pow _ (by norm_num)]; exact rad_le ha'
  have e2 : rad (W.c₆.natAbs ^ 2) ≤ W.c₆.natAbs := by
    rw [rad_pow _ (by norm_num)]; exact rad_le hb'
  have e3 : rad (1728 * W.Δ.natAbs) ≤ 1728 * conductor W :=
    (rad_mul_le _ _).trans (Nat.mul_le_mul_right _ (rad_le (by norm_num)))
  calc rad (W.c₄.natAbs ^ 3 * W.c₆.natAbs ^ 2 * (1728 * W.Δ.natAbs))
      ≤ rad (W.c₄.natAbs ^ 3 * W.c₆.natAbs ^ 2) * rad (1728 * W.Δ.natAbs) := rad_mul_le _ _
    _ ≤ (rad (W.c₄.natAbs ^ 3) * rad (W.c₆.natAbs ^ 2)) * rad (1728 * W.Δ.natAbs) :=
        Nat.mul_le_mul_right _ (rad_mul_le _ _)
    _ ≤ W.c₄.natAbs * W.c₆.natAbs * (1728 * conductor W) :=
        Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3

/-- Main (nondegenerate) case: abc gives `max(|c₄|³, c₆²) ≤ K (|c₄||c₆|·1728 N)^{1+ε}`. -/
theorem main_case_bound {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t)
    (h3 : ∀ X Y Z : ℕ, (X + Y = Z ∨ X + Z = Y ∨ Y + Z = X) →
      (∀ d : ℕ, d ∣ X → d ∣ Z → d ∣ 1728) →
      (X : ℝ) ≤ K * (rad (X * Y * Z) : ℝ) ^ t ∧ (Y : ℝ) ≤ K * (rad (X * Y * Z) : ℝ) ^ t)
    (hW : SemistableModel W) (ha : W.c₄ ≠ 0) (hb : W.c₆ ≠ 0) :
    max ((W.c₄.natAbs : ℝ) ^ 3) ((W.c₆.natAbs : ℝ) ^ 2) ≤
      (K * (1728 * (conductor W : ℝ)) ^ t) *
        ((W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ)) ^ t := by
  obtain ⟨hX, hY⟩ := h3 _ _ _ (three_relation W) (fun d h1 h2 => common_dvd_1728 W hW d h1 h2)
  have hrad := rad_triple_le W ha hb
  have hR : (rad (W.c₄.natAbs ^ 3 * W.c₆.natAbs ^ 2 * (1728 * W.Δ.natAbs)) : ℝ) ^ t ≤
      ((W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ) * (1728 * (conductor W : ℝ))) ^ t :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrad) ht
  rw [Real.mul_rpow (by positivity) (by positivity)] at hR
  push_cast at hX hY
  have hKR := mul_le_mul_of_nonneg_left hR hK.le
  apply max_le
  · calc _ ≤ _ := hX
      _ ≤ _ := hKR
      _ = _ := by ring
  · calc _ ≤ _ := hY
      _ ≤ _ := hKR
      _ = _ := by ring

end Curve

/-! ## The main theorem -/

/-- **abc ⇒ modified Szpiro** (Oesterlé). -/
theorem abc_implies_modifiedSzpiro : ABC → ModifiedSzpiro := by
  intro hABC ε' hε'
  have hden : 0 < 36 + 5 * ε' := by linarith
  have hε : 0 < ε' / (36 + 5 * ε') := div_pos hε' hden
  have hε5 : ε' / (36 + 5 * ε') < 1 / 5 := by
    rw [div_lt_iff₀ hden]; linarith
  obtain ⟨K₁, hK₁, h3⟩ := abc_three hABC hε
  have hs : 0 < 1 - 5 * (1 + ε' / (36 + 5 * ε')) / 6 := by linarith
  have hts : (1 + ε' / (36 + 5 * ε')) * (1 / (1 - 5 * (1 + ε' / (36 + 5 * ε')) / 6))
      = 6 + ε' := by
    field_simp
    ring
  refine ⟨max 1728 ((K₁ * 1728 ^ (1 + ε' / (36 + 5 * ε'))) ^
      (1 / (1 - 5 * (1 + ε' / (36 + 5 * ε')) / 6))), lt_max_of_lt_left (by norm_num), ?_⟩
  intro W hW
  have hN : (1 : ℝ) ≤ conductor W := by exact_mod_cast one_le_rad _
  have hNp : (1 : ℝ) ≤ (conductor W : ℝ) ^ (6 + ε') := Real.one_le_rpow hN (by linarith)
  by_cases h0 : W.c₄ = 0 ∨ W.c₆ = 0
  · have hd := degenerate_bound W hW h0
    have hm := le_max_left (1728 : ℝ) ((K₁ * 1728 ^ (1 + ε' / (36 + 5 * ε'))) ^
      (1 / (1 - 5 * (1 + ε' / (36 + 5 * ε')) / 6)))
    nlinarith
  obtain ⟨ha, hb⟩ := not_or.mp h0
  have hM := main_case_bound W hK₁ (by linarith) h3 hW ha hb
  have hApos : (0 : ℝ) < W.c₄.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ha
  have hMpos : (0 : ℝ) < max ((W.c₄.natAbs : ℝ) ^ 3) ((W.c₆.natAbs : ℝ) ^ 2) :=
    lt_max_of_lt_left (by positivity)
  have hstep := real_step hMpos (by positivity) (by positivity) (le_max_left _ _)
    (le_max_right _ _) (by linarith) (by linarith) hM
  have heq : (K₁ * (1728 * (conductor W : ℝ)) ^ (1 + ε' / (36 + 5 * ε'))) ^
        (1 / (1 - 5 * (1 + ε' / (36 + 5 * ε')) / 6)) =
      (K₁ * 1728 ^ (1 + ε' / (36 + 5 * ε'))) ^
        (1 / (1 - 5 * (1 + ε' / (36 + 5 * ε')) / 6)) * (conductor W : ℝ) ^ (6 + ε') := by
    rw [Real.mul_rpow (x := (1728 : ℝ)) (y := (conductor W : ℝ)) (by norm_num) (by positivity),
      ← mul_assoc,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), hts]
  rw [heq] at hstep
  refine hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end SzpiroABC

#print axioms SzpiroABC.abc_implies_modifiedSzpiro
