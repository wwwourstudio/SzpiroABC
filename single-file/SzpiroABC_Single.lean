/-
  SzpiroABC — single-file edition (for live.lean-lang.org / MathlibDemo).
  abc ⇒ modified Szpiro ⇒ Szpiro, and the reverse on triples with 16 ∣ abc.
  No `sorry`, no `axiom`, no `native_decide`. Each section ends with `#print axioms`.
-/
import Mathlib


/-! ════════════════════ Radical ════════════════════ -/
/-!
# The radical of a natural number

`rad n` is the product of the distinct primes dividing `n` (with `rad 0 = 1`).
-/

namespace SzpiroABC

/-- The radical of `n`: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

@[simp] theorem rad_zero : rad 0 = 1 := by simp [rad]

theorem rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem one_le_rad (n : ℕ) : 1 ≤ rad n := rad_pos n

theorem rad_le {n : ℕ} (hn : n ≠ 0) : rad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (rad_dvd n)

theorem rad_pow (n : ℕ) {k : ℕ} (hk : k ≠ 0) : rad (n ^ k) = rad n := by
  simp only [rad, Nat.primeFactors_pow n hk]

theorem rad_dvd_rad {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : rad m ∣ rad n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hn)

theorem rad_mono {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : rad m ≤ rad n :=
  Nat.le_of_dvd (rad_pos n) (rad_dvd_rad h hn)

theorem rad_mul_le (m n : ℕ) : rad (m * n) ≤ rad m * rad n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using one_le_rad n
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using one_le_rad m
  classical
  unfold rad
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

end SzpiroABC

#print axioms SzpiroABC.rad_mul_le


/-! ════════════════════ Defs ════════════════════ -/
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


/-! ════════════════════ ModSzpiroToSzpiro ════════════════════ -/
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


/-! ════════════════════ Frey ════════════════════ -/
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


/-! ════════════════════ FreyNormal ════════════════════ -/
/-!
# Normalizing a triple into Frey form

Every coprime triple `a + b = c` with `16 ∣ abc` can be signed and permuted into
`A + B = C` with `A ≡ −1 (mod 4)`, `16 ∣ B` and `{|A|, |B|, |C|} = {a, b, c}`.
Its Frey model is then semistable, with `256 |Δ| = (abc)²`, `N ≤ rad(abc)` and
`c² ≤ 2 |c₄|`.
-/

namespace SzpiroABC

/-- A normalized Frey parameter pair `(u, v)` for the triple `(a, b, c)`. -/
structure FreyData (a b c : ℕ) (u v : ℤ) : Prop where
  v_ne : v ≠ 0
  A_ne : fA u ≠ 0
  C_ne : fC u v ≠ 0
  coprime : IsCoprime (fA u) (fB v)
  abs_eq : ({(fA u).natAbs, (fB v).natAbs, (fC u v).natAbs} : Multiset ℕ) = {a, b, c}

theorem FreyData.prod_eq {a b c : ℕ} {u v : ℤ} (h : FreyData a b c u v) :
    (fA u).natAbs * (fB v).natAbs * (fC u v).natAbs = a * b * c := by
  have := congrArg Multiset.prod h.abs_eq
  simpa [Multiset.insert_eq_cons, mul_assoc] using this

theorem FreyData.c_mem {a b c : ℕ} {u v : ℤ} (h : FreyData a b c u v) :
    c ∈ ({(fA u).natAbs, (fB v).natAbs, (fC u v).natAbs} : Multiset ℕ) := by
  rw [h.abs_eq]; simp

private theorem freyData_of (a b c : ℕ) (A B : ℤ) (hA4 : A % 4 = 3) (hB16 : B % 16 = 0)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : A + B ≠ 0) (hcop : IsCoprime A B)
    (hms : ({A.natAbs, B.natAbs, (A + B).natAbs} : Multiset ℕ) = {a, b, c}) :
    ∃ u v, FreyData a b c u v := by
  have hu : fA ((A + 1) / 4) = A := by simp only [fA]; omega
  have hv : fB (B / 16) = B := by simp only [fB]; omega
  exact ⟨(A + 1) / 4, B / 16, ⟨by omega, by rw [hu]; exact hA0, by simpa [fC, hu, hv] using hC0,
    by rwa [hu, hv], by simpa [fC, hu, hv] using hms⟩⟩

private theorem coprime16_of_odd {n : ℕ} (h : n % 2 = 1) : Nat.Coprime 16 n := by
  simpa using (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h)).pow_left 4

/-- **Normalization lemma.** -/
theorem frey_normal {a b c : ℕ} (t : ABCTriple a b c) (h16 : 16 ∣ a * b * c) :
    ∃ u v, FreyData a b c u v := by
  obtain ⟨ha, hb, habc, hcop⟩ := t
  have hZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hcZ : (c : ℤ) = a + b := by rw [← habc]; push_cast; ring
  have hac : IsCoprime (a : ℤ) (c : ℤ) := by
    rw [hcZ]; simpa [add_comm] using hZ.add_mul_left_right 1
  have not22 : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨h1, h2⟩ => by
    have := Nat.dvd_gcd h1 h2; rw [hcop] at this; omega
  by_cases hae : a % 2 = 0
  · -- `16 ∣ a`; `b`, `c` odd
    have hbo : b % 2 = 1 := by omega
    have hco : c % 2 = 1 := by omega
    have h16a : 16 ∣ a :=
      ((coprime16_of_odd hbo).mul_right (coprime16_of_odd hco)).dvd_of_dvd_mul_right
        (by rw [mul_assoc] at h16; exact h16)
    rcases (by omega : b % 4 = 3 ∨ b % 4 = 1) with hb4 | hb4
    · refine freyData_of a b c b a (by omega) (by omega) (by omega) (by omega) (by omega)
        hZ.symm ?_
      rw [show ((b : ℤ) + a) = (c : ℤ) by omega]
      simpa using Multiset.cons_swap _ _ _
    · refine freyData_of a b c (-b) (-a) (by omega) (by omega) (by omega) (by omega)
        (by omega) hZ.symm.neg_neg ?_
      rw [show (-(b : ℤ) + -(a : ℤ)) = -(c : ℤ) by omega]
      simpa using Multiset.cons_swap _ _ _
  have hao : a % 2 = 1 := by omega
  by_cases hbe : b % 2 = 0
  · -- `16 ∣ b`; `a`, `c` odd
    have hco : c % 2 = 1 := by omega
    have h16b : 16 ∣ b :=
      ((coprime16_of_odd hao).mul_right (coprime16_of_odd hco)).dvd_of_dvd_mul_right
        (by rw [show b * (a * c) = a * b * c by ring]; exact h16)
    rcases (by omega : a % 4 = 3 ∨ a % 4 = 1) with ha4 | ha4
    · refine freyData_of a b c a b (by omega) (by omega) (by omega) (by omega) (by omega)
        hZ ?_
      rw [show ((a : ℤ) + b) = (c : ℤ) by omega]; simp
    · refine freyData_of a b c (-a) (-b) (by omega) (by omega) (by omega) (by omega)
        (by omega) hZ.neg_neg ?_
      rw [show (-(a : ℤ) + -(b : ℤ)) = -(c : ℤ) by omega]; simp
  · -- `16 ∣ c`; `a`, `b` odd
    have hbo : b % 2 = 1 := by omega
    have h16c : 16 ∣ c :=
      ((coprime16_of_odd hao).mul_right (coprime16_of_odd hbo)).dvd_of_dvd_mul_left h16
    rcases (by omega : a % 4 = 3 ∨ a % 4 = 1) with ha4 | ha4
    · refine freyData_of a b c a (-c) (by omega) (by omega) (by omega) (by omega) (by omega)
        hac.neg_right ?_
      rw [show ((a : ℤ) + -(c : ℤ)) = -(b : ℤ) by omega]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [Multiset.insert_eq_cons a, Multiset.insert_eq_cons a, Multiset.pair_comm]
    · refine freyData_of a b c (-a) c (by omega) (by omega) (by omega) (by omega) (by omega)
        hac.neg_left ?_
      rw [show (-(a : ℤ) + (c : ℤ)) = (b : ℤ) by omega]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [Multiset.insert_eq_cons a, Multiset.insert_eq_cons a, Multiset.pair_comm]

/-- The Frey model of a normalized triple: semistable, `256|Δ| = (abc)²`,
`N ≤ rad(abc)`, and `c² ≤ 2|c₄|`. -/
theorem frey_triple_facts {a b c : ℕ} (t : ABCTriple a b c) (h16 : 16 ∣ a * b * c) :
    ∃ W : WeierstrassCurve ℤ, SemistableModel W ∧ 256 * W.Δ.natAbs = (a * b * c) ^ 2 ∧
      conductor W ≤ rad (a * b * c) ∧ (c : ℝ) ^ 2 ≤ 2 * (W.c₄.natAbs : ℝ) := by
  obtain ⟨u, v, hd⟩ := frey_normal t h16
  have hΔ : 256 * (frey u v).Δ.natAbs = (a * b * c) ^ 2 := by
    have h := congrArg Int.natAbs (frey_Δ_eq u v)
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul, hd.prod_eq] at h
    simpa using h
  have habc0 : a * b * c ≠ 0 := by have := t.pos_a; have := t.pos_b; rw [← t.sum]; positivity
  refine ⟨frey u v, frey_semistable u v hd.coprime hd.v_ne hd.A_ne hd.C_ne, hΔ, ?_, ?_⟩
  · calc conductor (frey u v) ≤ rad ((a * b * c) ^ 2) :=
          rad_mono ⟨256, by rw [← hΔ]; ring⟩ (pow_ne_zero _ habc0)
      _ = rad (a * b * c) := rad_pow _ two_ne_zero
  · have hZ : (c : ℤ) ^ 2 ≤ 2 * (frey u v).c₄ := by
      have hmem := hd.c_mem
      rw [frey_two_c₄]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with h | h | h <;> rw [h, Int.natAbs_sq] <;>
        nlinarith [sq_nonneg (fA u), sq_nonneg (fB v), sq_nonneg (fC u v)]
    have : (c : ℤ) ^ 2 ≤ 2 * ((frey u v).c₄.natAbs : ℤ) :=
      hZ.trans (by have := Int.le_natAbs (a := (frey u v).c₄); omega)
    exact_mod_cast this

end SzpiroABC

#print axioms SzpiroABC.frey_triple_facts


/-! ════════════════════ AbcToModSzpiro ════════════════════ -/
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


/-! ════════════════════ FreyToABC ════════════════════ -/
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


/-! ════════════════════ Main ════════════════════ -/
/-!
# Main theorem: abc and Szpiro

Proved with no `sorry`, no `axiom`, and no `native_decide`:

* `ABC → ModifiedSzpiro` (Oesterlé)
* `ModifiedSzpiro → Szpiro`
* `ABC → Szpiro`
* `ModifiedSzpiro → ABC16` (full abc on triples with `16 ∣ abc`)
* `Szpiro → WeakABC16 4` (weak abc, exponent 4, on the same triples)

Not proved (and not assumed anywhere): `ABC`, `Szpiro` and `ModifiedSzpiro` themselves,
which are open, and the triples with `16 ∤ abc`, which need Szpiro for non-semistable curves.
-/

namespace SzpiroABC

/-- **abc ⇒ Szpiro.** -/
theorem abc_implies_szpiro : ABC → Szpiro :=
  modifiedSzpiro_implies_szpiro ∘ abc_implies_modifiedSzpiro

/-- **abc ⇔ modified Szpiro**, on triples with `16 ∣ abc`. -/
theorem abc_iff_modifiedSzpiro_16 :
    (ABC → ModifiedSzpiro) ∧ (ModifiedSzpiro → ABC16) :=
  ⟨abc_implies_modifiedSzpiro, modifiedSzpiro_implies_abc16⟩

/-- Every proved link, in one statement. -/
theorem main :
    (ABC → ModifiedSzpiro) ∧ (ModifiedSzpiro → Szpiro) ∧ (ABC → Szpiro) ∧
      (ModifiedSzpiro → ABC16) ∧ (Szpiro → WeakABC16 4) :=
  ⟨abc_implies_modifiedSzpiro, modifiedSzpiro_implies_szpiro, abc_implies_szpiro,
    modifiedSzpiro_implies_abc16, szpiro_implies_weakABC16⟩

end SzpiroABC

#print axioms SzpiroABC.main
