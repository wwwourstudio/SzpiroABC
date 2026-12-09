import SzpiroABC.Frey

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
