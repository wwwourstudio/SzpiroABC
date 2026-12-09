import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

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
