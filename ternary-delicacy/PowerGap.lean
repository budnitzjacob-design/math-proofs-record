import Mathlib

namespace PowerGap

/-- A length p+r factor of period p has exponent at most 9/5. -/
def AtMostNineFifths {α : Type*} (w : ℕ → α) (n : ℕ) : Prop :=
  ∀ s p r, 0 < p → s+p+r ≤ n →
    (∀ j < r, w (s+j) = w (s+p+j)) → 5*r ≤ 4*p

theorem square_ends_within_horizon {α : Type*} {w v : ℕ → α} {n m s p : ℕ}
    (bound : AtMostNineFifths w n)
    (agree : ∀ i, m ≤ i → i < n → v i = w i)
    (hp : 0 < p) (fits : s+2*p ≤ n)
    (sq : ∀ i < p, v (s+i) = v (s+p+i)) : s+2*p ≤ 10*m := by
  let d := m-s
  by_cases h : p ≤ d
  · dsimp [d] at h
    omega
  have periodic : ∀ j < p-d, w ((s+d)+j) = w ((s+d)+p+j) := by
    intro j hj
    have h₁ : m ≤ s+d+j := by dsimp [d]; omega
    have h₂ : m ≤ s+d+p+j := by omega
    rw [← agree _ h₁ (by omega), ← agree _ h₂ (by omega)]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      sq (d+j) (by omega)
  have hb := bound (s+d) p (p-d) hp (by omega) periodic
  dsimp [d] at hb h
  omega

end PowerGap
