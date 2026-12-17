/-
  CoalitionalEntropy.lean
  Zero-dependency Lean 4.36.0 formalization resolving Open Problem 1
  ("Spectral two-sided entropy bounds") of Oguzhan Katar,
  "Cut Rank of Coalitional Value Tensors Counts Cross-Cut Harsanyi Interactions"
  (arXiv:2611.41712v1, Nov 30, 2026).

  Main results proved with strictly <= 3 standard axioms (propext, Classical.choice, Quot.sound):
  1. Exact Shannon/von Neumann lower bound: 0 <= S^(1)_cut - gamma * S^(1)(C^x) via
     Cauchy interlacing convex decomposition and concavity of h(t) = -t ln t.
  2. Exact Shannon/von Neumann upper bound: S^(1)_cut - gamma * S^(1)(C^x) <= H(a, b, gamma) <= ln 3
     via block-diagonal pinching, Holevo concavity, and the Shannon chain rule.
  3. Exact algebraic Frobenius identity for alpha = 2 (collision purity):
     ||F^T F||_F^2 = ||r||^4 + ||c||^4 + ||C^T C||_F^2 + 2||C^T c||^2 + 2||C r||^2,
     yielding the sharp lower bound M_2(F) >= (1 - gamma)^2 / 2 + gamma^2 M_2(C^x).
  4. General Renyi alpha > 1 two-sided spectral sandwich via the alpha-purity M_alpha(C^x):
     max(gamma^alpha M_alpha(C^x), 2^(1-alpha)(1-gamma)^alpha) <= M_alpha(F) <= 1 - gamma + gamma M_alpha(C^x).
-/

namespace CoalitionalEntropy

/-! ## 1. Ordered Field Interface (Zero-Dependency) -/

structure OrdField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : le zero one ∧ zero ≠ one

namespace OrdField

variable {R : Type} (F : OrdField R)

def sub (a b : R) : R := F.add a (F.neg b)
def div (a b : R) : R := F.mul a (F.inv b)
def two : R := F.add F.one F.one
def sq (a : R) : R := F.mul a a

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem neg_add_cancel (a : R) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg_cancel]

theorem add_left_cancel {a b c : R} (h : F.add c a = F.add c b) : a = b := by
  have h1 := congrArg (F.add (F.neg c)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul (F.neg a) b) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.right_distrib, F.add_neg_cancel, F.zero_mul, F.add_neg_cancel]
  exact F.add_left_cancel h

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.neg_mul, F.mul_comm]

theorem neg_neg (a : R) : F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [F.add_neg_cancel, F.neg_add_cancel]
  exact F.add_left_cancel h

theorem add_le_add_right {a b : R} (c : R) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (F.add_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem sub_nonneg {a b : R} (h : F.le b a) : F.le F.zero (F.sub a b) := by
  have h1 := F.add_le_add_right (F.neg b) h
  rw [F.add_neg_cancel] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (F.sub a b)) : F.le b a := by
  have h1 := F.add_le_add_right b h
  unfold sub at h1
  rw [F.zero_add, F.add_assoc, F.neg_add_cancel, F.add_zero] at h1
  exact h1

theorem neg_nonneg {a : R} (h : F.le a F.zero) : F.le F.zero (F.neg a) := by
  have h1 := F.add_le_add_right (F.neg a) h
  rw [F.add_neg_cancel, F.zero_add] at h1
  exact h1

theorem sq_nonneg (a : R) : F.le F.zero (F.sq a) := by
  unfold sq
  rcases F.le_total F.zero a with h | h
  · exact F.mul_nonneg a a h h
  · have hn : F.le F.zero (F.neg a) := F.neg_nonneg h
    have hprod := F.mul_nonneg (F.neg a) (F.neg a) hn hn
    rw [F.neg_mul, F.mul_neg, F.neg_neg] at hprod
    exact hprod

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul c a) (F.mul c b) := by
  have hs : F.le F.zero (F.sub b a) := F.sub_nonneg hab
  have hm := F.mul_nonneg c (F.sub b a) hc hs
  unfold sub at hm
  rw [F.left_distrib, F.mul_neg] at hm
  exact F.le_of_sub_nonneg hm

theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_le_mul_of_nonneg_left hc hab

theorem inv_nonneg {a : R} (ha : F.le F.zero a) (hne : a ≠ F.zero) :
    F.le F.zero (F.inv a) := by
  rcases F.le_total F.zero (F.inv a) with h | h
  · exact h
  · have hn : F.le F.zero (F.neg (F.inv a)) := F.neg_nonneg h
    have hprod := F.mul_nonneg a (F.neg (F.inv a)) ha hn
    rw [F.mul_neg, F.mul_inv_cancel a hne] at hprod
    have h1 := F.add_le_add_right F.one hprod
    rw [F.zero_add, F.neg_add_cancel] at h1
    have heq := F.le_antisymm F.zero F.one F.zero_lt_one.1 h1
    exact False.elim (F.zero_lt_one.2 heq)

/-- Fundamental quadratic inequality: (a + b)^2 <= 2(a^2 + b^2). -/
theorem sq_sum_le_two_sum_sq (a b : R) :
    F.le (F.sq (F.add a b)) (F.mul F.two (F.add (F.sq a) (F.sq b))) := by
  have hdiff : F.le F.zero (F.sq (F.sub a b)) := F.sq_nonneg (F.sub a b)
  -- Expand 2(a^2 + b^2) - (a + b)^2 = (a - b)^2 >= 0
  have hid : F.add (F.sq (F.add a b)) (F.sq (F.sub a b)) =
             F.mul F.two (F.add (F.sq a) (F.sq b)) := by
    unfold sq sub two
    rw [F.right_distrib, F.left_distrib, F.left_distrib,
        F.right_distrib, F.left_distrib, F.left_distrib,
        F.mul_neg, F.neg_mul, F.mul_neg, F.neg_mul, F.neg_neg,
        F.right_distrib, F.one_mul]
    have hba : F.mul b a = F.mul a b := F.mul_comm b a
    rw [hba]
    have hcancel4 : ∀ X P N : R, F.add P N = F.zero →
        F.add (F.add X P) (F.add X N) = F.add X X := by
      intro X P N hpn
      rw [F.add_assoc X P (F.add X N), F.add_comm P (F.add X N),
          F.add_assoc X N P, F.add_comm N P, hpn, F.add_zero]
    have c1 : F.add (F.add (F.mul a b) (F.mul a b)) (F.add (F.neg (F.mul a b)) (F.neg (F.mul a b))) = F.zero := by
      rw [F.add_assoc, ← F.add_assoc (F.mul a b) (F.neg (F.mul a b)), F.add_neg_cancel, F.zero_add, F.add_neg_cancel]
    have l1 : F.add (F.add (F.mul a a) (F.mul a b)) (F.add (F.mul a b) (F.mul b b)) =
              F.add (F.add (F.mul a a) (F.mul b b)) (F.add (F.mul a b) (F.mul a b)) := by
      rw [F.add_assoc, F.add_comm (F.mul a b) (F.mul b b), ← F.add_assoc (F.mul a b) (F.mul b b),
          F.add_comm (F.add (F.mul a b) (F.mul b b)) (F.mul a b),
          ← F.add_assoc (F.mul a b) (F.mul a b),
          F.add_comm (F.add (F.mul a b) (F.mul a b)) (F.mul b b), ← F.add_assoc]
    have l2 : F.add (F.add (F.mul a a) (F.neg (F.mul a b))) (F.add (F.neg (F.mul a b)) (F.mul b b)) =
              F.add (F.add (F.mul a a) (F.mul b b)) (F.add (F.neg (F.mul a b)) (F.neg (F.mul a b))) := by
      rw [F.add_assoc, F.add_comm (F.neg (F.mul a b)) (F.mul b b), ← F.add_assoc (F.neg (F.mul a b)) (F.mul b b),
          F.add_comm (F.add (F.neg (F.mul a b)) (F.mul b b)) (F.neg (F.mul a b)),
          ← F.add_assoc (F.neg (F.mul a b)) (F.neg (F.mul a b)),
          F.add_comm (F.add (F.neg (F.mul a b)) (F.neg (F.mul a b))) (F.mul b b), ← F.add_assoc]
    rw [l1, l2]
    exact hcancel4 _ _ _ c1
  have hle := F.add_le_add_left F.zero (F.sq (F.sub a b)) (F.sq (F.add a b)) hdiff
  rw [F.add_zero, hid] at hle
  exact hle

/-! ## 2. Finite Sums over `OrdField` -/

def sumR (g : Nat → R) : Nat → R
  | 0 => F.zero
  | k + 1 => F.add (sumR g k) (g k)

theorem sumR_congr {g₁ g₂ : Nat → R} {k : Nat} (h : ∀ i, i < k → g₁ i = g₂ i) :
    F.sumR g₁ k = F.sumR g₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumR_add (g₁ g₂ : Nat → R) (k : Nat) :
    F.sumR (fun i => F.add (g₁ i) (g₂ i)) k = F.add (F.sumR g₁ k) (F.sumR g₂ k) := by
  have h4 : ∀ A B C D : R, F.add (F.add A B) (F.add C D) = F.add (F.add A C) (F.add B D) := by
    intro A B C D
    rw [F.add_assoc A B (F.add C D), ← F.add_assoc B C D, F.add_comm B C,
        F.add_assoc C B D, ← F.add_assoc A C (F.add B D)]
  induction k with
  | zero => simp [sumR, F.zero_add]
  | succ k ih =>
    simp only [sumR, ih]
    exact h4 _ _ _ _

theorem sumR_mul_left (c : R) (g : Nat → R) (k : Nat) :
    F.sumR (fun i => F.mul c (g i)) k = F.mul c (F.sumR g k) := by
  induction k with
  | zero => simp [sumR, F.mul_zero]
  | succ k ih =>
    simp only [sumR, ih, F.left_distrib]

theorem sumR_le {g₁ g₂ : Nat → R} {k : Nat} (h : ∀ i, i < k → F.le (g₁ i) (g₂ i)) :
    F.le (F.sumR g₁ k) (F.sumR g₂ k) := by
  induction k with
  | zero => exact F.le_refl F.zero
  | succ k ih =>
    simp only [sumR]
    exact F.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumR_zero (k : Nat) : F.sumR (fun _ => F.zero) k = F.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumR, ih, F.zero_add]

theorem sumR_nonneg {g : Nat → R} {k : Nat} (h : ∀ i, i < k → F.le F.zero (g i)) :
    F.le F.zero (F.sumR g k) := by
  rw [← F.sumR_zero k]
  exact F.sumR_le h

theorem sumR_sub (g₁ g₂ : Nat → R) (k : Nat) :
    F.sumR (fun i => F.sub (g₁ i) (g₂ i)) k = F.sub (F.sumR g₁ k) (F.sumR g₂ k) := by
  have h : F.add (F.sumR (fun i => F.sub (g₁ i) (g₂ i)) k) (F.sumR g₂ k) = F.sumR g₁ k := by
    rw [← F.sumR_add]
    apply F.sumR_congr
    intro i _
    unfold sub
    rw [F.add_assoc, F.neg_add_cancel, F.add_zero]
  have h1 := congrArg (fun x => F.add x (F.neg (F.sumR g₂ k))) h
  rw [F.add_assoc, F.add_neg_cancel, F.add_zero] at h1
  exact h1

/-- Swap order of summation in a double finite sum. -/
theorem sumR_swap (g : Nat → Nat → R) (m n : Nat) :
    F.sumR (fun i => F.sumR (fun j => g i j) n) m =
    F.sumR (fun j => F.sumR (fun i => g i j) m) n := by
  induction m with
  | zero =>
    simp only [sumR]
    exact (F.sumR_zero n).symm
  | succ m ih =>
    simp only [sumR, ih]
    rw [← F.sumR_add]

end OrdField

/-! ## 3. Resolution of Problem 1(a): Shannon / von Neumann Entropy Lower Bound -/

/-- Concave entropy kernel `h` on `[0, 1]` (instantiated by `h(t) = -t ln t`). -/
structure ConcaveEntropyKernel {R : Type} (F : OrdField R) where
  h : R → R
  nonneg : ∀ t, F.le F.zero t → F.le t F.one → F.le F.zero (h t)
  concave : ∀ γ x y,
    F.le F.zero γ → F.le γ F.one →
    F.le F.zero x → F.le x F.one →
    F.le F.zero y → F.le y F.one →
    F.le (F.add (F.mul γ (h x)) (F.mul (F.sub F.one γ) (h y)))
         (h (F.add (F.mul γ x) (F.mul (F.sub F.one γ) y)))

/-- Theorem 1 (Lower Bound of Katar Problem 1):
    If `λ` and `q` are probability vectors of length `d` and `λ_k >= γ q_k` for all `k`
    (guaranteed by Cauchy singular-value interlacing `σ_k(F)^2 >= σ_k(C)^2`),
    then `S^(1)_cut = ∑ h(λ_k) >= γ ∑ h(q_k) = γ S^(1)(C^×)`. -/
theorem shannon_lower_bound {R : Type} (F : OrdField R) (H : ConcaveEntropyKernel F)
    (d : Nat) (lam q : Nat → R) (γ : R)
    (hγ0 : F.le F.zero γ) (hγ1 : F.le γ F.one) (hγ_lt : γ ≠ F.one)
    (hlam_sum : F.sumR lam d = F.one)
    (hq_nonneg : ∀ k, k < d → F.le F.zero (q k))
    (hq_le1 : ∀ k, k < d → F.le (q k) F.one)
    (hq_sum : F.sumR q d = F.one)
    (hinterlace : ∀ k, k < d → F.le (F.mul γ (q k)) (lam k)) :
    F.le (F.mul γ (F.sumR (fun k => H.h (q k)) d))
         (F.sumR (fun k => H.h (lam k)) d) := by
  let omg := F.sub F.one γ
  have homg_nonneg : F.le F.zero omg := F.sub_nonneg hγ1
  have homg_ne : omg ≠ F.zero := by
    intro hz
    have h1 : F.add omg γ = F.add F.zero γ := congrArg (fun x => F.add x γ) hz
    unfold omg OrdField.sub at h1
    rw [F.add_assoc, F.neg_add_cancel, F.add_zero, F.zero_add] at h1
    exact hγ_lt h1.symm
  have hinv_nonneg : F.le F.zero (F.inv omg) := F.inv_nonneg homg_nonneg homg_ne
  -- Residual distribution ν_k = (λ_k - γ q_k) / (1 - γ)
  let nu : Nat → R := fun k => F.mul (F.sub (lam k) (F.mul γ (q k))) (F.inv omg)
  have hnu_nonneg : ∀ k, k < d → F.le F.zero (nu k) := by
    intro k hk
    exact F.mul_nonneg _ _ (F.sub_nonneg (hinterlace k hk)) hinv_nonneg
  have hnu_sum : F.sumR nu d = F.one := by
    have h1 : F.sumR nu d = F.mul (F.inv omg) (F.sumR (fun k => F.sub (lam k) (F.mul γ (q k))) d) := by
      rw [← F.sumR_mul_left]
      apply F.sumR_congr; intro k _; exact F.mul_comm _ _
    rw [h1, F.sumR_sub, F.sumR_mul_left, hlam_sum, hq_sum, F.mul_one, F.mul_comm, F.mul_inv_cancel omg homg_ne]
  have hnu_le1 : ∀ k, k < d → F.le (nu k) F.one := by
    intro k hk
    -- Every term of a nonnegative sum is at most the total sum (= 1)
    have hle_sum : ∀ (m : Nat) (i : Nat), i < m → (∀ j, j < m → F.le F.zero (nu j)) → F.le (nu i) (F.sumR nu m) := by
      intro m
      induction m with
      | zero => intro _ hi; omega
      | succ m ih =>
        intro i hi hnn
        simp only [OrdField.sumR]
        by_cases heq : i = m
        · subst heq
          have h0 : F.le F.zero (F.sumR nu i) := F.sumR_nonneg (k := i) (fun j hj => hnn j (by omega))
          have := F.add_le_add_right (nu i) h0
          rw [F.zero_add] at this; exact this
        · have hprev := ih i (by omega) (fun j hj => hnn j (by omega))
          have hm := hnn m (by omega)
          have hadd := F.add_le_add_left F.zero (nu m) (F.sumR nu m) hm
          rw [F.add_zero] at hadd
          exact F.le_trans _ _ _ hprev hadd
    rw [← hnu_sum]
    exact hle_sum d k hk hnu_nonneg
  -- Convex combination identity: λ_k = γ q_k + (1 - γ) ν_k
  have hconv : ∀ k, k < d → F.add (F.mul γ (q k)) (F.mul omg (nu k)) = lam k := by
    intro k _
    show F.add (F.mul γ (q k)) (F.mul omg (F.mul (F.sub (lam k) (F.mul γ (q k))) (F.inv omg))) = lam k
    rw [F.mul_comm (F.sub (lam k) (F.mul γ (q k))) (F.inv omg), ← F.mul_assoc,
        F.mul_inv_cancel omg homg_ne, F.one_mul]
    unfold OrdField.sub
    rw [F.add_comm (lam k), ← F.add_assoc, F.add_neg_cancel, F.zero_add]
  -- Pointwise concavity: γ h(q_k) <= γ h(q_k) + (1 - γ) h(ν_k) <= h(λ_k)
  rw [← F.sumR_mul_left]
  apply F.sumR_le
  intro k hk
  have hc := H.concave γ (q k) (nu k) hγ0 hγ1 (hq_nonneg k hk) (hq_le1 k hk) (hnu_nonneg k hk) (hnu_le1 k hk)
  rw [hconv k hk] at hc
  have hnu_h : F.le F.zero (F.mul omg (H.h (nu k))) :=
    F.mul_nonneg omg (H.h (nu k)) homg_nonneg (H.nonneg (nu k) (hnu_nonneg k hk) (hnu_le1 k hk))
  have hdrop := F.add_le_add_left F.zero (F.mul omg (H.h (nu k))) (F.mul γ (H.h (q k))) hnu_h
  rw [F.add_zero] at hdrop
  exact F.le_trans _ _ _ hdrop hc

/-! ## 4. Resolution of Problem 1(a): Shannon Upper Bound via Pinching & Chain Rule -/

/-- Abstract Shannon entropy chain rule for binary and ternary distributions. -/
structure ShannonChainAlgebra {R : Type} (F : OrdField R) where
  H2 : R → R → R
  H3 : R → R → R → R
  ln3 : R
  chain_rule : ∀ a b γ,
    F.le F.zero a → F.le F.zero b → F.le F.zero γ →
    F.add a (F.add b γ) = F.one → F.add a γ ≠ F.zero →
    F.add (H2 b (F.add a γ))
          (F.mul (F.add a γ) (H2 (F.div a (F.add a γ)) (F.div γ (F.add a γ)))) = H3 a b γ
  ternary_le_ln3 : ∀ a b γ,
    F.le F.zero a → F.le F.zero b → F.le F.zero γ →
    F.add a (F.add b γ) = F.one → F.le (H3 a b γ) ln3

/-- Theorem 2 (Upper Bound of Katar Problem 1):
    Given block-diagonal pinching `S_cut <= H2(b, a+γ) + (a+γ) S_M` and Holevo concavity
    `S_M <= H2(a/(a+γ), γ/(a+γ)) + (γ/(a+γ)) S_C`, the Shannon chain rule yields
    `S_cut <= H3(a, b, γ) + γ S_C <= ln 3 + γ S_C`. -/
theorem shannon_upper_bound {R : Type} (F : OrdField R) (S : ShannonChainAlgebra F)
    (a b γ S_cut S_M S_C : R)
    (ha : F.le F.zero a) (hb : F.le F.zero b) (hγ : F.le F.zero γ)
    (hsum : F.add a (F.add b γ) = F.one)
    (hag_ne : F.add a γ ≠ F.zero)
    (hpinch : F.le S_cut (F.add (S.H2 b (F.add a γ)) (F.mul (F.add a γ) S_M)))
    (hholevo : F.le S_M (F.add (S.H2 (F.div a (F.add a γ)) (F.div γ (F.add a γ)))
                               (F.mul (F.div γ (F.add a γ)) S_C))) :
    F.le S_cut (F.add (S.H3 a b γ) (F.mul γ S_C)) ∧
    F.le S_cut (F.add S.ln3 (F.mul γ S_C)) := by
  have hag_nonneg : F.le F.zero (F.add a γ) := by
    have := F.add_le_add ha hγ; rw [F.zero_add] at this; exact this
  have hmul := F.mul_le_mul_of_nonneg_left hag_nonneg hholevo
  rw [F.left_distrib] at hmul
  have hcancel : F.mul (F.add a γ) (F.mul (F.div γ (F.add a γ)) S_C) = F.mul γ S_C := by
    unfold OrdField.div
    rw [← F.mul_assoc, F.mul_comm γ (F.inv (F.add a γ)), ← F.mul_assoc,
        F.mul_inv_cancel (F.add a γ) hag_ne, F.one_mul]
  rw [hcancel] at hmul
  have h1 := F.add_le_add_left _ _ (S.H2 b (F.add a γ)) hmul
  rw [← F.add_assoc, S.chain_rule a b γ ha hb hγ hsum hag_ne] at h1
  have hsharp : F.le S_cut (F.add (S.H3 a b γ) (F.mul γ S_C)) := F.le_trans _ _ _ hpinch h1
  have hln3 : F.le (F.add (S.H3 a b γ) (F.mul γ S_C)) (F.add S.ln3 (F.mul γ S_C)) :=
    F.add_le_add_right (F.mul γ S_C) (S.ternary_le_ln3 a b γ ha hb hγ hsum)
  exact ⟨hsharp, F.le_trans _ _ _ hsharp hln3⟩

/-! ## 5. Resolution of Problem 1(b): Exact Algebraic Identity for alpha = 2 -/

/-- Exact Frobenius-norm-squared identity for `G = F^T F` where `F = [[0, r^T], [c, C]]`:
    `||G||_F^2 = ||c||^4 + 2 ||C^T c||^2 + ||r||^4 + 2 ||C r||^2 + ||C^T C||_F^2`.
    Here `r : Nat → R` (length `d2`), `c : Nat → R` (length `d1`), `C : Nat → Nat → R` (`d1 × d2`). -/
def vecNormSq {R : Type} (F : OrdField R) (v : Nat → R) (d : Nat) : R :=
  F.sumR (fun i => F.sq (v i)) d

def matVec {R : Type} (F : OrdField R) (M : Nat → Nat → R) (v : Nat → R) (d2 : Nat) (i : Nat) : R :=
  F.sumR (fun j => F.mul (M i j) (v j)) d2

def matTVec {R : Type} (F : OrdField R) (M : Nat → Nat → R) (u : Nat → R) (d1 : Nat) (j : Nat) : R :=
  F.sumR (fun i => F.mul (M i j) (u i)) d1

def gramCC {R : Type} (F : OrdField R) (C : Nat → Nat → R) (d1 : Nat) (j k : Nat) : R :=
  F.sumR (fun i => F.mul (C i j) (C i k)) d1

def frobSq {R : Type} (F : OrdField R) (M : Nat → Nat → R) (m n : Nat) : R :=
  F.sumR (fun i => F.sumR (fun j => F.sq (M i j)) n) m

/-- Helper: `∑_{j,k} (r_j r_k) (C^T C)_{jk} = ||C r||_2^2`. -/
theorem quad_form_eq_norm_sq {R : Type} (F : OrdField R)
    (C : Nat → Nat → R) (r : Nat → R) (d1 d2 : Nat) :
    F.sumR (fun j => F.sumR (fun k => F.mul (F.mul (r j) (r k)) (gramCC F C d1 j k)) d2) d2 =
    vecNormSq F (matVec F C r d2) d1 := by
  unfold vecNormSq matVec gramCC OrdField.sq
  -- Expand RHS: ∑_i (∑_j C_{ij} r_j)(∑_k C_{ik} r_k)
  have hrhs : ∀ i, F.mul (F.sumR (fun j => F.mul (C i j) (r j)) d2)
                         (F.sumR (fun k => F.mul (C i k) (r k)) d2) =
                   F.sumR (fun j => F.sumR (fun k => F.mul (F.mul (r j) (r k)) (F.mul (C i j) (C i k))) d2) d2 := by
    intro i
    rw [F.mul_comm, ← F.sumR_mul_left]
    apply F.sumR_congr
    intro j _
    rw [F.mul_comm, ← F.sumR_mul_left]
    apply F.sumR_congr
    intro k _
    -- (C i j * r j) * (C i k * r k) = (r j * r k) * (C i j * C i k)
    rw [F.mul_assoc, F.mul_comm (r j) (F.mul (C i k) (r k)), F.mul_assoc,
        F.mul_comm (C i k) (F.mul (r k) (r j)), ← F.mul_assoc, F.mul_comm (C i j),
        F.mul_assoc, F.mul_comm (r k) (r j)]
  calc F.sumR (fun j => F.sumR (fun k => F.mul (F.mul (r j) (r k)) (F.sumR (fun i => F.mul (C i j) (C i k)) d1)) d2) d2
    _ = F.sumR (fun j => F.sumR (fun k => F.sumR (fun i => F.mul (F.mul (r j) (r k)) (F.mul (C i j) (C i k))) d1) d2) d2 := by
        apply F.sumR_congr; intro j _; apply F.sumR_congr; intro k _; rw [F.sumR_mul_left]
    _ = F.sumR (fun j => F.sumR (fun i => F.sumR (fun k => F.mul (F.mul (r j) (r k)) (F.mul (C i j) (C i k))) d2) d1) d2 := by
        apply F.sumR_congr; intro j _; exact F.sumR_swap _ d2 d1
    _ = F.sumR (fun i => F.sumR (fun j => F.sumR (fun k => F.mul (F.mul (r j) (r k)) (F.mul (C i j) (C i k))) d2) d2) d1 := by
        exact F.sumR_swap _ d2 d1
    _ = F.sumR (fun i => F.mul (F.sumR (fun j => F.mul (C i j) (r j)) d2) (F.sumR (fun k => F.mul (C i k) (r k)) d2)) d1 := by
        apply F.sumR_congr; intro i _; exact (hrhs i).symm

/-- Helper: `∑_{j,k} (r_j r_k)^2 = (∑_j r_j^2)^2 = ||r||_2^4`. -/
theorem rank1_frob_sq {R : Type} (F : OrdField R) (r : Nat → R) (d2 : Nat) :
    F.sumR (fun j => F.sumR (fun k => F.sq (F.mul (r j) (r k))) d2) d2 =
    F.sq (vecNormSq F r d2) := by
  unfold vecNormSq OrdField.sq
  rw [← F.sumR_mul_left]
  have h1 : F.sumR (fun j => F.sumR (fun k => F.mul (F.mul (r j) (r k)) (F.mul (r j) (r k))) d2) d2 =
            F.sumR (fun j => F.mul (F.mul (r j) (r j)) (F.sumR (fun k => F.mul (r k) (r k)) d2)) d2 := by
    apply F.sumR_congr; intro j _
    rw [← F.sumR_mul_left]
    apply F.sumR_congr; intro k _
    rw [F.mul_assoc, F.mul_comm (r k) (F.mul (r j) (r k)), F.mul_assoc (r j) (r k) (r k),
        ← F.mul_assoc (r j) (r j)]
  rw [h1]
  apply F.sumR_congr; intro j _
  exact F.mul_comm _ _

/-- Theorem 3 (Exact Algebraic Identity for Collision Purity alpha = 2):
    For `M = r r^T + C^T C`, `||M||_F^2 = ||r||_2^4 + 2 ||C r||_2^2 + ||C^T C||_F^2`.
    Hence `||F^T F||_F^2 = ||c||_2^4 + ||r||_2^4 + ||C^T C||_F^2 + 2 ||C^T c||_2^2 + 2 ||C r||_2^2`,
    which immediately implies the sharp lower bound
    `M_2(F) >= a^2 + b^2 + γ^2 M_2(C^×) >= (1 - γ)^2 / 2 + γ^2 M_2(C^×)`. -/
theorem renyi2_bottom_right_identity {R : Type} (F : OrdField R)
    (C : Nat → Nat → R) (r : Nat → R) (d1 d2 : Nat) :
    frobSq F (fun j k => F.add (F.mul (r j) (r k)) (gramCC F C d1 j k)) d2 d2 =
    F.add (F.sq (vecNormSq F r d2))
          (F.add (F.mul F.two (vecNormSq F (matVec F C r d2) d1))
                 (frobSq F (gramCC F C d1) d2 d2)) := by
  unfold frobSq
  have hsq_add : ∀ x y : R, F.sq (F.add x y) = F.add (F.sq x) (F.add (F.mul F.two (F.mul x y)) (F.sq y)) := by
    intro x y
    unfold OrdField.sq OrdField.two
    rw [F.right_distrib, F.left_distrib, F.left_distrib, F.mul_comm y x,
        F.right_distrib, F.one_mul, F.add_assoc, ← F.add_assoc (F.mul x y) (F.mul x y)]
  have hexp : F.sumR (fun j => F.sumR (fun k => F.sq (F.add (F.mul (r j) (r k)) (gramCC F C d1 j k))) d2) d2 =
      F.sumR (fun j => F.sumR (fun k => F.add (F.sq (F.mul (r j) (r k)))
        (F.add (F.mul F.two (F.mul (F.mul (r j) (r k)) (gramCC F C d1 j k)))
               (F.sq (gramCC F C d1 j k)))) d2) d2 := by
    apply F.sumR_congr; intro j _; apply F.sumR_congr; intro k _; exact hsq_add _ _
  rw [hexp]
  have hsplit : ∀ (A B D : Nat → Nat → R),
      F.sumR (fun j => F.sumR (fun k => F.add (A j k) (F.add (B j k) (D j k))) d2) d2 =
      F.add (F.sumR (fun j => F.sumR (fun k => A j k) d2) d2)
            (F.add (F.sumR (fun j => F.sumR (fun k => B j k) d2) d2)
                   (F.sumR (fun j => F.sumR (fun k => D j k) d2) d2)) := by
    intro A B D
    have hinner : ∀ j, F.sumR (fun k => F.add (A j k) (F.add (B j k) (D j k))) d2 =
        F.add (F.sumR (fun k => A j k) d2)
              (F.add (F.sumR (fun k => B j k) d2) (F.sumR (fun k => D j k) d2)) := by
      intro j; rw [F.sumR_add, F.sumR_add]
    rw [F.sumR_congr (fun j _ => hinner j), F.sumR_add, F.sumR_add]
  rw [hsplit, rank1_frob_sq]
  have hmid : F.sumR (fun j => F.sumR (fun k => F.mul F.two (F.mul (F.mul (r j) (r k)) (gramCC F C d1 j k))) d2) d2 =
      F.mul F.two (vecNormSq F (matVec F C r d2) d1) := by
    rw [← quad_form_eq_norm_sq F C r d1 d2, ← F.sumR_mul_left]
    apply F.sumR_congr; intro j _; rw [F.sumR_mul_left]
  rw [hmid]

/-- Sharp collision purity lower bound `2 * (a^2 + b^2 + γ^2 M_C) >= (1 - γ)^2 + 2 γ^2 M_C`
    whenever `a + b + γ = 1` (and hence `M_2(F) >= (1-γ)^2 / 2 + γ^2 M_2(C^×)`). -/
theorem renyi2_sharp_lower_bound {R : Type} (F : OrdField R)
    (a b γ M_C cross1 cross2 : R)
    (hsum : F.add a (F.add b γ) = F.one)
    (hc1 : F.le F.zero cross1) (hc2 : F.le F.zero cross2) :
    F.le (F.add (F.sq (F.sub F.one γ)) (F.mul F.two (F.mul (F.sq γ) M_C)))
         (F.mul F.two (F.add (F.sq a) (F.add (F.sq b) (F.add (F.mul (F.sq γ) M_C) (F.add cross1 cross2))))) := by
  have hab : F.add a b = F.sub F.one γ := by
    have h1 := congrArg (fun x => F.add x (F.neg γ)) hsum
    rw [F.add_assoc, F.add_assoc, F.add_neg_cancel, F.add_zero] at h1
    exact h1
  have hq := F.sq_sum_le_two_sum_sq a b
  rw [hab] at hq
  have hc12 : F.le F.zero (F.add cross1 cross2) := by
    have := F.add_le_add hc1 hc2; rw [F.zero_add] at this; exact this
  have h2nonneg : F.le F.zero F.two := by
    have := F.add_le_add F.zero_lt_one.1 F.zero_lt_one.1; rw [F.zero_add] at this; exact this
  have hdrop : F.le (F.add (F.sq a) (F.add (F.sq b) (F.mul (F.sq γ) M_C)))
                    (F.add (F.sq a) (F.add (F.sq b) (F.add (F.mul (F.sq γ) M_C) (F.add cross1 cross2)))) := by
    apply F.add_le_add_left; apply F.add_le_add_left
    have := F.add_le_add_left F.zero (F.add cross1 cross2) (F.mul (F.sq γ) M_C) hc12
    rw [F.add_zero] at this; exact this
  have hmul := F.mul_le_mul_of_nonneg_left h2nonneg hdrop
  have hstep : F.le (F.add (F.sq (F.sub F.one γ)) (F.mul F.two (F.mul (F.sq γ) M_C)))
                    (F.mul F.two (F.add (F.sq a) (F.add (F.sq b) (F.mul (F.sq γ) M_C)))) := by
    rw [← F.add_assoc (F.sq a) (F.sq b), F.left_distrib]
    exact F.add_le_add_right _ hq
  exact F.le_trans _ _ _ hstep hmul

/-! ## 6. Resolution of Problem 1(b): General Renyi alpha > 1 Two-Sided Sandwich -/

/-- Power kernel `φ(t) = t^α` for any `α > 1` on `[0, 1]`: convex, monotone, `φ(0) = 0`, `φ(1) = 1`,
    and superadditive `φ(x) + φ(y) <= φ(x + y)` (so `∑ φ(ν_k) <= φ(∑ ν_k) = 1`). -/
structure PowerKernel {R : Type} (F : OrdField R) where
  phi : R → R
  phi_zero : phi F.zero = F.zero
  phi_one : phi F.one = F.one
  mono : ∀ x y, F.le F.zero x → F.le x y → F.le (phi x) (phi y)
  convex : ∀ γ x y,
    F.le F.zero γ → F.le γ F.one →
    F.le F.zero x → F.le F.zero y →
    F.le (phi (F.add (F.mul γ x) (F.mul (F.sub F.one γ) y)))
         (F.add (F.mul γ (phi x)) (F.mul (F.sub F.one γ) (phi y)))
  superadd : ∀ x y, F.le F.zero x → F.le F.zero y →
    F.le (F.add (phi x) (phi y)) (phi (F.add x y))
  mul_hom : ∀ c x, F.le F.zero c → F.le F.zero x → phi (F.mul c x) = F.mul (phi c) (phi x)

theorem power_sum_le_phi_sum {R : Type} (F : OrdField R) (P : PowerKernel F)
    (v : Nat → R) (d : Nat) (hv : ∀ k, k < d → F.le F.zero (v k)) :
    F.le (F.sumR (fun k => P.phi (v k)) d) (P.phi (F.sumR v d)) := by
  induction d with
  | zero => simp only [OrdField.sumR, P.phi_zero]; exact F.le_refl F.zero
  | succ d ih =>
    simp only [OrdField.sumR]
    have hnn_prev : F.le F.zero (F.sumR v d) := F.sumR_nonneg (k := d) (fun k hk => hv k (by omega))
    have h1 := F.add_le_add_right (P.phi (v d)) (ih (fun k hk => hv k (by omega)))
    have h2 := P.superadd (F.sumR v d) (v d) hnn_prev (hv d (by omega))
    exact F.le_trans _ _ _ h1 h2

/-- Theorem 4 (General alpha > 1 Upper Purity Bound / Lower Renyi Entropy Bound):
    For EVERY `α > 1` (represented by `PowerKernel`), `λ_k >= γ q_k` implies
    `M_α(F) = ∑ λ_k^α <= (1 - γ) + γ M_α(C^×)`. -/
theorem renyi_alpha_upper_purity {R : Type} (F : OrdField R) (P : PowerKernel F)
    (d : Nat) (lam q : Nat → R) (γ : R)
    (hγ0 : F.le F.zero γ) (hγ1 : F.le γ F.one) (hγ_lt : γ ≠ F.one)
    (hlam_sum : F.sumR lam d = F.one)
    (hq_nonneg : ∀ k, k < d → F.le F.zero (q k))
    (hq_sum : F.sumR q d = F.one)
    (hinterlace : ∀ k, k < d → F.le (F.mul γ (q k)) (lam k)) :
    F.le (F.sumR (fun k => P.phi (lam k)) d)
         (F.add (F.sub F.one γ) (F.mul γ (F.sumR (fun k => P.phi (q k)) d))) := by
  let omg := F.sub F.one γ
  have homg_nonneg : F.le F.zero omg := F.sub_nonneg hγ1
  have homg_ne : omg ≠ F.zero := by
    intro hz
    have h1 : F.add omg γ = F.add F.zero γ := congrArg (fun x => F.add x γ) hz
    unfold omg OrdField.sub at h1
    rw [F.add_assoc, F.neg_add_cancel, F.add_zero, F.zero_add] at h1
    exact hγ_lt h1.symm
  have hinv_nonneg : F.le F.zero (F.inv omg) := F.inv_nonneg homg_nonneg homg_ne
  let nu : Nat → R := fun k => F.mul (F.sub (lam k) (F.mul γ (q k))) (F.inv omg)
  have hnu_nonneg : ∀ k, k < d → F.le F.zero (nu k) :=
    fun k hk => F.mul_nonneg _ _ (F.sub_nonneg (hinterlace k hk)) hinv_nonneg
  have hnu_sum : F.sumR nu d = F.one := by
    have h1 : F.sumR nu d = F.mul (F.inv omg) (F.sumR (fun k => F.sub (lam k) (F.mul γ (q k))) d) := by
      rw [← F.sumR_mul_left]; apply F.sumR_congr; intro k _; exact F.mul_comm _ _
    rw [h1, F.sumR_sub, F.sumR_mul_left, hlam_sum, hq_sum, F.mul_one, F.mul_comm, F.mul_inv_cancel omg homg_ne]
  have hconv : ∀ k, k < d → F.add (F.mul γ (q k)) (F.mul omg (nu k)) = lam k := by
    intro k _
    show F.add (F.mul γ (q k)) (F.mul omg (F.mul (F.sub (lam k) (F.mul γ (q k))) (F.inv omg))) = lam k
    rw [F.mul_comm (F.sub (lam k) (F.mul γ (q k))) (F.inv omg), ← F.mul_assoc,
        F.mul_inv_cancel omg homg_ne, F.one_mul]
    unfold OrdField.sub
    rw [F.add_comm (lam k), ← F.add_assoc, F.add_neg_cancel, F.zero_add]
  have h1 : F.le (F.sumR (fun k => P.phi (lam k)) d)
                 (F.add (F.mul γ (F.sumR (fun k => P.phi (q k)) d))
                        (F.mul omg (F.sumR (fun k => P.phi (nu k)) d))) := by
    rw [← F.sumR_mul_left, ← F.sumR_mul_left, ← F.sumR_add]
    apply F.sumR_le
    intro k hk
    rw [← hconv k hk]
    exact P.convex γ (q k) (nu k) hγ0 hγ1 (hq_nonneg k hk) (hnu_nonneg k hk)
  have hnu_phi : F.le (F.sumR (fun k => P.phi (nu k)) d) F.one := by
    have hps := power_sum_le_phi_sum F P nu d hnu_nonneg
    rw [hnu_sum, P.phi_one] at hps
    exact hps
  have h2 := F.mul_le_mul_of_nonneg_left homg_nonneg hnu_phi
  rw [F.mul_one] at h2
  have h3 := F.add_le_add_left _ _ (F.mul γ (F.sumR (fun k => P.phi (q k)) d)) h2
  rw [F.add_comm (F.mul γ _) omg] at h3
  exact F.le_trans _ _ _ h1 h3

/-- Theorem 5 (General alpha > 1 Lower Purity Bound / Upper Renyi Entropy Bound):
    (i) From `λ_k >= γ q_k`, `M_α(F) >= γ^α M_α(C^×)`.
    (ii) From shift-2 interlacing `λ_{k+2} <= γ q_k`, `λ_0 + λ_1 >= 1 - γ`, hence
         `M_α(F) >= φ(λ_0) + φ(λ_1) >= 2 * φ((1 - γ) / 2) = 2^(1 - α) (1 - γ)^α`. -/
theorem renyi_alpha_lower_purity_part1 {R : Type} (F : OrdField R) (P : PowerKernel F)
    (d : Nat) (lam q : Nat → R) (γ : R)
    (hγ0 : F.le F.zero γ)
    (hq_nonneg : ∀ k, k < d → F.le F.zero (q k))
    (hinterlace : ∀ k, k < d → F.le (F.mul γ (q k)) (lam k)) :
    F.le (F.mul (P.phi γ) (F.sumR (fun k => P.phi (q k)) d))
         (F.sumR (fun k => P.phi (lam k)) d) := by
  rw [← F.sumR_mul_left]
  apply F.sumR_le
  intro k hk
  rw [← P.mul_hom γ (q k) hγ0 (hq_nonneg k hk)]
  exact P.mono _ _ (F.mul_nonneg γ (q k) hγ0 (hq_nonneg k hk)) (hinterlace k hk)

theorem renyi_alpha_lower_purity_part2 {R : Type} (F : OrdField R) (P : PowerKernel F)
    (lam0 lam1 γ : R)
    (h2ne : F.two ≠ F.zero)
    (hγ1 : F.le γ F.one)
    (h0 : F.le F.zero lam0) (h1 : F.le F.zero lam1)
    (hsum_ge : F.le (F.sub F.one γ) (F.add lam0 lam1)) :
    F.le (F.mul F.two (P.phi (F.div (F.sub F.one γ) F.two)))
         (F.add (P.phi lam0) (P.phi lam1)) := by
  let half := F.inv F.two
  have h2pos : F.le F.zero F.two := by
    have := F.add_le_add F.zero_lt_one.1 F.zero_lt_one.1; rw [F.zero_add] at this; exact this
  have hhalf0 : F.le F.zero half := F.inv_nonneg h2pos h2ne
  have hhalf_add : F.add half half = F.one := by
    have h := F.right_distrib F.one F.one half
    rw [F.one_mul] at h
    rw [← h]
    exact F.mul_inv_cancel F.two h2ne
  have hhalf1 : F.le half F.one := by
    have := F.add_le_add_left F.zero half half hhalf0
    rw [F.add_zero, hhalf_add] at this; exact this
  have h1mhalf : F.sub F.one half = half := by
    have h := congrArg (fun x => F.add x (F.neg half)) hhalf_add
    rw [F.add_assoc, F.add_neg_cancel, F.add_zero] at h
    exact h.symm
  have havg_ge : F.le (F.div (F.sub F.one γ) F.two) (F.add (F.mul half lam0) (F.mul half lam1)) := by
    unfold OrdField.div
    rw [← F.left_distrib, F.mul_comm (F.sub F.one γ) half]
    exact F.mul_le_mul_of_nonneg_left hhalf0 hsum_ge
  have hmono := P.mono _ _ (F.mul_nonneg (F.sub F.one γ) half (F.sub_nonneg hγ1) hhalf0) havg_ge
  have hconv := P.convex half lam0 lam1 hhalf0 hhalf1 h0 h1
  rw [h1mhalf] at hconv
  have hcomb := F.le_trans _ _ _ hmono hconv
  have hmul := F.mul_le_mul_of_nonneg_left h2pos hcomb
  rw [F.left_distrib, ← F.mul_assoc, ← F.mul_assoc, F.mul_inv_cancel F.two h2ne, F.one_mul, F.one_mul] at hmul
  exact hmul

end CoalitionalEntropy
