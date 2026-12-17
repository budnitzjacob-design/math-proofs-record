/-
  ReflexiveMinSub.lean
  Zero-dependency Lean 4.36.0 formalization refuting the proposed strengthening
  (Takuto Maki, "Reflexivity Criteria and Minimality in Subtraction Games",
   arXiv:2612.03458v1, Dec 2, 2026):
  A reflexive subtraction set S in (N_0)^n \ {0} need NOT be the minimum element
  of S(P(S)) = {T subset (N_0)^n \ {0} | P(T) = P(S)}.

  We establish an explicit infinite family S_k = {1, 2k, 2k+1},
  T_k = {1, 3, ..., 2k-1, 2k, 2k+3} (k >= 2) in 1D and lift it to every
  dimension n >= 1, proving that S_k^(n) is reflexive, P(T_k^(n)) = P(S_k^(n)),
  and S_k^(n) is not a subset of T_k^(n).

  Zero external dependencies; uses only Lean 4 core.
-/

namespace ReflexiveMinSub

/-! ## 1. One-Dimensional Subtraction Games and Reflexivity -/

/-- A 1D subtraction set is a predicate `S : Nat → Prop` (with `¬ S 0`).
    `isP1 S x` holds iff `x` is a P-position of the normal-play subtraction game `G(S)`:
    every legal move `x - s` (`s ∈ S`, `0 < s ≤ x`) lands in an N-position. -/
def isP1 (S : Nat → Prop) (x : Nat) : Prop :=
  ∀ s : Nat, S s → 0 < s → s ≤ x → ¬ isP1 S (x - s)
termination_by x
decreasing_by omega

/-- Unfolding equation for `isP1`. -/
theorem isP1_iff (S : Nat → Prop) (x : Nat) :
    isP1 S x ↔ ∀ s : Nat, S s → 0 < s → s ≤ x → ¬ isP1 S (x - s) := by
  conv => lhs; unfold isP1

/-- `0` is always a P-position. -/
theorem isP1_zero (S : Nat → Prop) : isP1 S 0 := by
  rw [isP1_iff]
  intro s _ hpos hle
  omega

/-- Unique characterization principle: if `Q : Nat → Prop` satisfies the P-position
    recurrence for `S`, then `isP1 S x ↔ Q x` for all `x : Nat`. -/
theorem isP1_unique (S Q : Nat → Prop)
    (hQ : ∀ x : Nat, Q x ↔ ∀ s : Nat, S s → 0 < s → s ≤ x → ¬ Q (x - s)) :
    ∀ x : Nat, isP1 S x ↔ Q x := by
  intro x
  refine Nat.strongRecOn (motive := fun n => isP1 S n ↔ Q n) x ?_
  intro n ih
  rw [isP1_iff, hQ]
  constructor
  · intro h s hs hpos hle hq
    have hlt : n - s < n := by omega
    exact h s hs hpos hle ((ih (n - s) hlt).mpr hq)
  · intro h s hs hpos hle hp
    have hlt : n - s < n := by omega
    exact h s hs hpos hle ((ih (n - s) hlt).mp hp)

/-- Dual subtraction set `S* = P(S) \ {0}`. -/
def dual1 (S : Nat → Prop) (x : Nat) : Prop :=
  x > 0 ∧ isP1 S x

/-- Reflexivity in 1D: `(S*)* = S`. -/
def isReflexive1 (S : Nat → Prop) : Prop :=
  (¬ S 0) ∧ ∀ x : Nat, dual1 (dual1 S) x ↔ S x

/-! ## 2. The Infinite 1D Counterexample Family `S_k` and `T_k` (`k ≥ 2`) -/

/-- The reflexive subtraction set `S_k = {1, 2k, 2k + 1}`. -/
def Sk (k : Nat) (s : Nat) : Prop :=
  s = 1 ∨ s = 2 * k ∨ s = 2 * k + 1

/-- The competing subtraction set `T_k = {1, 3, ..., 2k - 1} ∪ {2k, 2k + 3}` (omitting `2k + 1`). -/
def Tk (k : Nat) (t : Nat) : Prop :=
  (t % 2 = 1 ∧ t < 2 * k) ∨ t = 2 * k ∨ t = 2 * k + 3

/-- Target P-position predicate `Q_k(x) ↔ x mod 4k < 2k ∧ (x mod 4k) mod 2 = 0`. -/
def Qk (k : Nat) (x : Nat) : Prop :=
  x % (4 * k) < 2 * k ∧ (x % (4 * k)) % 2 = 0

/-- Helper: modular subtraction for `s ≤ x` and `m > 0`. -/
private theorem mod_sub_of_le (x s m : Nat) (hm : m > 0) (hle : s ≤ x) :
    (x - s) % m = if s % m ≤ x % m then x % m - s % m else x % m + m - s % m := by
  have hx : x = (x / m) * m + x % m := (Nat.div_add_mod' x m).symm
  have hs : s = (s / m) * m + s % m := (Nat.div_add_mod' s m).symm
  have hxm : x % m < m := Nat.mod_lt x hm
  have hsm : s % m < m := Nat.mod_lt s hm
  split
  · next hle_mod =>
    have hdiv : s / m ≤ x / m := Nat.div_le_div_right hle
    have hmul : (s / m) * m ≤ (x / m) * m := Nat.mul_le_mul_right m hdiv
    have hsub_mul : (x / m - s / m) * m = (x / m) * m - (s / m) * m := Nat.sub_mul _ _ _
    have hdiff : x - s = (x / m - s / m) * m + (x % m - s % m) := by omega
    rw [hdiff, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · next hgt_mod =>
    have hdiv_le : s / m ≤ x / m := Nat.div_le_div_right hle
    have hdiv : s / m < x / m := by
      cases Nat.eq_or_lt_of_le hdiv_le with
      | inl heq => rw [heq] at hs; omega
      | inr hlt => exact hlt
    have hmul : (s / m) * m + m ≤ (x / m) * m := by
      have : s / m + 1 ≤ x / m := hdiv
      have := Nat.mul_le_mul_right m this
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have h1 : (x / m - s / m - 1) * m + m = (x / m - s / m) * m := by
      calc (x / m - s / m - 1) * m + m
          = (x / m - s / m - 1) * m + 1 * m := by rw [Nat.one_mul]
        _ = (x / m - s / m - 1 + 1) * m := (Nat.add_mul _ _ _).symm
        _ = (x / m - s / m) * m := by congr 1; omega
    have h2 : (x / m - s / m) * m = (x / m) * m - (s / m) * m := Nat.sub_mul _ _ _
    have hdiff : x - s = (x / m - s / m - 1) * m + (x % m + m - s % m) := by omega
    rw [hdiff, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Exact P-position characterization for `S_k = {1, 2k, 2k + 1}` (`k ≥ 2`). -/
theorem isP1_Sk (k : Nat) (hk : k ≥ 2) :
    ∀ x : Nat, isP1 (Sk k) x ↔ Qk k x := by
  apply isP1_unique
  intro x
  unfold Qk Sk
  have hm : 4 * k > 0 := by omega
  have hxm : x % (4 * k) < 4 * k := Nat.mod_lt x hm
  constructor
  · intro ⟨h1, h2⟩ s hs _ hle
    rw [mod_sub_of_le x s (4 * k) hm hle]
    rcases hs with rfl | rfl | rfl
    · have h1m : 1 % (4 * k) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m]; split <;> omega
    · have h2m : (2 * k) % (4 * k) = 2 * k := Nat.mod_eq_of_lt (by omega)
      rw [h2m]; split <;> omega
    · have h3m : (2 * k + 1) % (4 * k) = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h3m]; split <;> omega
  · intro h
    apply Classical.byContradiction
    intro hnot
    by_cases hlt : x % (4 * k) < 2 * k
    · have hodd : (x % (4 * k)) % 2 = 1 := by omega
      have hxpos : 1 ≤ x := by
        cases x with
        | zero => simp at hodd
        | succ _ => omega
      have hsub := h 1 (Or.inl rfl) (by omega) hxpos
      rw [mod_sub_of_le x 1 (4 * k) hm hxpos] at hsub
      have h1m : 1 % (4 * k) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m] at hsub
      split at hsub <;> omega
    · have hge2k : 2 * k ≤ x := by
        have := Nat.div_add_mod' x (4 * k)
        omega
      by_cases heven : (x % (4 * k)) % 2 = 0
      · have hsub := h (2 * k) (Or.inr (Or.inl rfl)) (by omega) hge2k
        rw [mod_sub_of_le x (2 * k) (4 * k) hm hge2k] at hsub
        have h2m : (2 * k) % (4 * k) = 2 * k := Nat.mod_eq_of_lt (by omega)
        rw [h2m] at hsub
        split at hsub <;> omega
      · have hge2k1 : 2 * k + 1 ≤ x := by
          have := Nat.div_add_mod' x (4 * k)
          omega
        have hsub := h (2 * k + 1) (Or.inr (Or.inr rfl)) (by omega) hge2k1
        rw [mod_sub_of_le x (2 * k + 1) (4 * k) hm hge2k1] at hsub
        have h3m : (2 * k + 1) % (4 * k) = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
        rw [h3m] at hsub
        split at hsub <;> omega

/-- Exact P-position characterization for the dual `S_k*`: `P(S_k*) = {0, 1, 2k, 2k + 1}`. -/
theorem isP1_dual_Sk (k : Nat) (hk : k ≥ 2) :
    ∀ x : Nat, isP1 (dual1 (Sk k)) x ↔ (x = 0 ∨ Sk k x) := by
  apply isP1_unique
  intro x
  have hm : 4 * k > 0 := by omega
  constructor
  · intro hx s ⟨hspos, hsP⟩ _ hle
    rw [isP1_Sk k hk] at hsP
    unfold Qk at hsP
    unfold Sk at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · omega
    · have hs1 : s = 1 := by omega
      subst hs1
      have hm1 : 1 % (4 * k) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm1] at hsP
      omega
    · have hs_lt : s < 2 * k := by
        cases Nat.eq_or_lt_of_le hle with
        | inl hseq =>
          subst hseq
          have hm2k : (2 * k) % (4 * k) = 2 * k := Nat.mod_eq_of_lt (by omega)
          rw [hm2k] at hsP
          omega
        | inr hlt => exact hlt
      have hs_mod : s % (4 * k) = s := Nat.mod_eq_of_lt (by omega)
      rw [hs_mod] at hsP
      omega
    · have hs_lt : s < 2 * k := by
        cases Nat.lt_or_ge s (2 * k) with
        | inl hlt => exact hlt
        | inr hge =>
          have hcase : s = 2 * k ∨ s = 2 * k + 1 := by omega
          rcases hcase with rfl | rfl
          · have hm2k : (2 * k) % (4 * k) = 2 * k := Nat.mod_eq_of_lt (by omega)
            rw [hm2k] at hsP
            omega
          · have hm2k1 : (2 * k + 1) % (4 * k) = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm2k1] at hsP
            omega
      have hs_mod : s % (4 * k) = s := Nat.mod_eq_of_lt (by omega)
      rw [hs_mod] at hsP
      omega
  · intro h
    apply Classical.byContradiction
    intro hnot
    unfold Sk at hnot
    by_cases hlt2k : x < 2 * k
    · by_cases heven : x % 2 = 0
      · have hsP : isP1 (Sk k) x := by
          rw [isP1_Sk k hk]; unfold Qk
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact h x ⟨by omega, hsP⟩ (by omega) (Nat.le_refl x) (Or.inl (by omega))
      · have hsP : isP1 (Sk k) (x - 1) := by
          rw [isP1_Sk k hk]; unfold Qk
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact h (x - 1) ⟨by omega, hsP⟩ (by omega) (by omega) (Or.inr (Or.inl (by omega)))
    · by_cases hlt4k : x < 4 * k
      · by_cases heven : x % 2 = 0
        · have hsP : isP1 (Sk k) (x - 2 * k) := by
            rw [isP1_Sk k hk]; unfold Qk
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact h (x - 2 * k) ⟨by omega, hsP⟩ (by omega) (by omega)
            (Or.inr (Or.inr (Or.inl (by omega))))
        · have hsP : isP1 (Sk k) (x - 2 * k - 1) := by
            rw [isP1_Sk k hk]; unfold Qk
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact h (x - 2 * k - 1) ⟨by omega, hsP⟩ (by omega) (by omega)
            (Or.inr (Or.inr (Or.inr (by omega))))
      · let r := x % (4 * k)
        have hrm : r < 4 * k := Nat.mod_lt x hm
        by_cases hr2k : r < 2 * k
        · by_cases heven : r % 2 = 0
          · have hsP : isP1 (Sk k) x := by
              rw [isP1_Sk k hk]; unfold Qk; exact ⟨hr2k, heven⟩
            exact h x ⟨by omega, hsP⟩ (by omega) (Nat.le_refl x) (Or.inl (by omega))
          · have hs_mod : (x - 1) % (4 * k) = r - 1 := by
              rw [mod_sub_of_le x 1 (4 * k) hm (by omega), Nat.mod_eq_of_lt (by omega)]
              split <;> omega
            have hsP : isP1 (Sk k) (x - 1) := by
              rw [isP1_Sk k hk]; unfold Qk; rw [hs_mod]; omega
            exact h (x - 1) ⟨by omega, hsP⟩ (by omega) (by omega) (Or.inr (Or.inl (by omega)))
        · by_cases heven : r % 2 = 0
          · have hs_mod : (x - 2 * k) % (4 * k) = r - 2 * k := by
              rw [mod_sub_of_le x (2 * k) (4 * k) hm (by omega), Nat.mod_eq_of_lt (by omega)]
              split <;> omega
            have hsP : isP1 (Sk k) (x - 2 * k) := by
              rw [isP1_Sk k hk]; unfold Qk; rw [hs_mod]; omega
            exact h (x - 2 * k) ⟨by omega, hsP⟩ (by omega) (by omega)
              (Or.inr (Or.inr (Or.inl (by omega))))
          · have hs_mod : (x - 2 * k - 1) % (4 * k) = r - 2 * k - 1 := by
              have hsub_eq : x - 2 * k - 1 = x - (2 * k + 1) := by omega
              rw [hsub_eq, mod_sub_of_le x (2 * k + 1) (4 * k) hm (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              split <;> omega
            have hsP : isP1 (Sk k) (x - 2 * k - 1) := by
              rw [isP1_Sk k hk]; unfold Qk; rw [hs_mod]; omega
            exact h (x - 2 * k - 1) ⟨by omega, hsP⟩ (by omega) (by omega)
              (Or.inr (Or.inr (Or.inr (by omega))))

/-- Every `S_k = {1, 2k, 2k + 1}` (`k ≥ 2`) is a reflexive subtraction set in `N_0`. -/
theorem Sk_reflexive (k : Nat) (hk : k ≥ 2) : isReflexive1 (Sk k) := by
  refine ⟨?_, ?_⟩
  · unfold Sk; omega
  · intro x
    change (x > 0 ∧ isP1 (dual1 (Sk k)) x) ↔ Sk k x
    rw [isP1_dual_Sk k hk]
    constructor
    · intro ⟨hpos, hx⟩
      rcases hx with rfl | hS
      · omega
      · exact hS
    · intro hS
      refine ⟨?_, Or.inr hS⟩
      unfold Sk at hS; omega

/-- `T_k = {1, 3, ..., 2k - 1} ∪ {2k, 2k + 3}` has the EXACT SAME P-position set as `S_k`. -/
theorem isP1_Tk_eq_Sk (k : Nat) (hk : k ≥ 2) :
    ∀ x : Nat, isP1 (Tk k) x ↔ isP1 (Sk k) x := by
  intro x
  rw [isP1_Sk k hk]
  revert x
  apply isP1_unique
  intro x
  unfold Qk Tk
  have hm : 4 * k > 0 := by omega
  have hxm : x % (4 * k) < 4 * k := Nat.mod_lt x hm
  constructor
  · intro ⟨h1, h2⟩ t ht _ hle
    rw [mod_sub_of_le x t (4 * k) hm hle]
    rcases ht with ⟨htodd, htlt⟩ | rfl | rfl
    · have htm : t % (4 * k) = t := Nat.mod_eq_of_lt (by omega)
      rw [htm]; split <;> omega
    · have htm : (2 * k) % (4 * k) = 2 * k := Nat.mod_eq_of_lt (by omega)
      rw [htm]; split <;> omega
    · have htm : (2 * k + 3) % (4 * k) = 2 * k + 3 := Nat.mod_eq_of_lt (by omega)
      rw [htm]; split <;> omega
  · intro h
    apply Classical.byContradiction
    intro hnot
    by_cases hlt : x % (4 * k) < 2 * k
    · have hxpos : 1 ≤ x := by
        cases x with
        | zero => simp at hnot; omega
        | succ _ => omega
      have hsub := h 1 (Or.inl ⟨by omega, by omega⟩) (by omega) hxpos
      rw [mod_sub_of_le x 1 (4 * k) hm hxpos, Nat.mod_eq_of_lt (by omega)] at hsub
      split at hsub <;> omega
    · by_cases heven : (x % (4 * k)) % 2 = 0
      · have hge2k : 2 * k ≤ x := by
          have := Nat.div_add_mod' x (4 * k); omega
        have hsub := h (2 * k) (Or.inr (Or.inl rfl)) (by omega) hge2k
        rw [mod_sub_of_le x (2 * k) (4 * k) hm hge2k, Nat.mod_eq_of_lt (by omega)] at hsub
        split at hsub <;> omega
      · by_cases h2k1 : x % (4 * k) = 2 * k + 1
        · have hge3 : 3 ≤ x := by
            have := Nat.div_add_mod' x (4 * k); omega
          have hsub := h 3 (Or.inl ⟨by omega, by omega⟩) (by omega) hge3
          rw [mod_sub_of_le x 3 (4 * k) hm hge3, Nat.mod_eq_of_lt (by omega)] at hsub
          split at hsub <;> omega
        · have hge2k3 : 2 * k + 3 ≤ x := by
            have := Nat.div_add_mod' x (4 * k); omega
          have hsub := h (2 * k + 3) (Or.inr (Or.inr rfl)) (by omega) hge2k3
          rw [mod_sub_of_le x (2 * k + 3) (4 * k) hm hge2k3, Nat.mod_eq_of_lt (by omega)] at hsub
          split at hsub <;> omega

/-- `S_k` is NOT a subset of `T_k`: specifically `2k + 1 ∈ S_k \ T_k`. -/
theorem not_Sk_subset_Tk (k : Nat) :
    Sk k (2 * k + 1) ∧ ¬ Tk k (2 * k + 1) := by
  unfold Sk Tk
  omega

/-! ## 3. Lifting to Every Dimension `n ≥ 1` (`X = (N_0)^n`) -/

/-- Sum of coordinates of a vector `v : Fin n → Nat`. -/
def vecSum {n : Nat} (v : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + v i) 0

/-- Componentwise order `u ≤ v` on `(N_0)^n`. -/
def vecLe {n : Nat} (u v : Fin n → Nat) : Prop :=
  ∀ i : Fin n, u i ≤ v i

/-- Componentwise subtraction `v - u` on `(N_0)^n`. -/
def vecSub {n : Nat} (v u : Fin n → Nat) : Fin n → Nat :=
  fun i => v i - u i

/-- Zero vector predicate on `(N_0)^n`. -/
def isZero {n : Nat} (v : Fin n → Nat) : Prop :=
  ∀ i : Fin n, v i = 0

/-- Helper: `foldl` with initial accumulator. -/
private theorem foldl_sum_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

/-- Helper: strict decrease of `foldl` sum when `g ≤ f` pointwise and `g k < f k` for `k ∈ l`. -/
private theorem foldl_sum_lt {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, g x ≤ f x) (hex : ∃ x ∈ l, g x < f x) :
    l.foldl (fun acc x => acc + g x) 0 < l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_sum_shift t g (g a), foldl_sum_shift t f (f a)]
    have ha : g a ≤ f a := hle a (List.mem_cons_self ..)
    have hle_t : ∀ x ∈ t, g x ≤ f x := fun x hx => hle x (List.mem_cons_of_mem a hx)
    have hsum_le : ∀ (m : List α), (∀ x ∈ m, g x ≤ f x) →
        m.foldl (fun acc x => acc + g x) 0 ≤ m.foldl (fun acc x => acc + f x) 0 := by
      intro m
      induction m with
      | nil => intro _; simp
      | cons b r ihr =>
        intro hm
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_sum_shift r g (g b), foldl_sum_shift r f (f b)]
        have hb := hm b (List.mem_cons_self ..)
        have hr := ihr (fun x hx => hm x (List.mem_cons_of_mem b hx))
        omega
    obtain ⟨x, hx, hlt⟩ := hex
    rw [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · have := hsum_le t hle_t; omega
    · have := ih hle_t ⟨x, hxt, hlt⟩; omega

/-- Subtracting a nonzero vector `s ≤ v` strictly decreases `vecSum`. -/
theorem vecSum_sub_lt {n : Nat} {v s : Fin n → Nat}
    (hpos : ¬ isZero s) (hle : vecLe s v) :
    vecSum (vecSub v s) < vecSum v := by
  unfold vecSum vecSub
  apply foldl_sum_lt
  · intro i _; exact Nat.sub_le (v i) (s i)
  · have hex : ∃ i : Fin n, s i ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      apply hpos
      intro i
      apply Classical.byContradiction
      intro hne
      exact hall ⟨i, hne⟩
    obtain ⟨i, hi⟩ := hex
    have hlei := hle i
    exact ⟨i, List.mem_finRange i, by omega⟩

/-- General `n`-dimensional P-position predicate `isPn S v`, defined by well-founded recursion
    on `vecSum v`. -/
def isPn {n : Nat} (S : (Fin n → Nat) → Prop) (v : Fin n → Nat) : Prop :=
  ∀ s : Fin n → Nat, S s → ¬ isZero s → vecLe s v → ¬ isPn S (vecSub v s)
termination_by vecSum v
decreasing_by exact vecSum_sub_lt ‹¬ isZero s› ‹vecLe s v›

/-- Unfolding equation for `isPn`. -/
theorem isPn_iff {n : Nat} (S : (Fin n → Nat) → Prop) (v : Fin n → Nat) :
    isPn S v ↔ ∀ s : Fin n → Nat, S s → ¬ isZero s → vecLe s v → ¬ isPn S (vecSub v s) := by
  conv => lhs; unfold isPn

/-- Unique characterization principle for `isPn` by strong induction on `vecSum v`. -/
theorem isPn_unique {n : Nat} (S Q : (Fin n → Nat) → Prop)
    (hQ : ∀ v, Q v ↔ ∀ s, S s → ¬ isZero s → vecLe s v → ¬ Q (vecSub v s)) :
    ∀ v, isPn S v ↔ Q v := by
  intro v
  suffices ∀ m (u : Fin n → Nat), vecSum u = m → (isPn S u ↔ Q u) from this (vecSum v) v rfl
  intro m
  refine Nat.strongRecOn (motive := fun m => ∀ u : Fin n → Nat, vecSum u = m → (isPn S u ↔ Q u)) m ?_
  intro k ih u hu
  rw [isPn_iff, hQ]
  constructor
  · intro h s hs hnz hle hq
    have hlt : vecSum (vecSub u s) < k := hu ▸ vecSum_sub_lt hnz hle
    exact h s hs hnz hle ((ih (vecSum (vecSub u s)) hlt (vecSub u s) rfl).mpr hq)
  · intro h s hs hnz hle hp
    have hlt : vecSum (vecSub u s) < k := hu ▸ vecSum_sub_lt hnz hle
    exact h s hs hnz hle ((ih (vecSum (vecSub u s)) hlt (vecSub u s) rfl).mp hp)

/-- Dual subtraction set in `(N_0)^n`: `S* = P(S) \ {0}`. -/
def dualn {n : Nat} (S : (Fin n → Nat) → Prop) (v : Fin n → Nat) : Prop :=
  ¬ isZero v ∧ isPn S v

/-- Reflexivity in `(N_0)^n`: `(S*)* = S`. -/
def isReflexiven {n : Nat} (S : (Fin n → Nat) → Prop) : Prop :=
  (∀ v, isZero v → ¬ S v) ∧ ∀ v, dualn (dualn S) v ↔ S v

/-- Coordinate-0 embedding of a 1D subtraction set `A` into `(N_0)^n` (`n ≥ 1`). -/
def lift {n : Nat} (hn : n ≥ 1) (A : Nat → Prop) (v : Fin n → Nat) : Prop :=
  A (v ⟨0, hn⟩) ∧ ∀ i : Fin n, i.val ≠ 0 → v i = 0

/-- Helper: `e0 x` is the vector `(x, 0, ..., 0)` in `(N_0)^n`. -/
def e0 {n : Nat} (x : Nat) : Fin n → Nat :=
  fun i => if i.val = 0 then x else 0

/-- P-positions of a lifted 1D game depend solely on coordinate 0. -/
theorem isPn_lift {n : Nat} (hn : n ≥ 1) (A : Nat → Prop) :
    ∀ v : Fin n → Nat, isPn (lift hn A) v ↔ isP1 A (v ⟨0, hn⟩) := by
  apply isPn_unique
  intro v
  rw [isP1_iff]
  constructor
  · intro h s ⟨hsA, hszero⟩ hnz hle
    have hspos : 0 < s ⟨0, hn⟩ := by
      cases Nat.eq_zero_or_pos (s ⟨0, hn⟩) with
      | inl h0 =>
        exfalso
        apply hnz
        intro i
        by_cases hi : i.val = 0
        · have : i = ⟨0, hn⟩ := Fin.ext hi
          rw [this]; exact h0
        · exact hszero i hi
      | inr hpos => exact hpos
    exact h (s ⟨0, hn⟩) hsA hspos (hle ⟨0, hn⟩)
  · intro h s hsA hspos hsle
    have hlif : lift hn A (e0 s) := by
      refine ⟨?_, ?_⟩
      · simp [e0]; exact hsA
      · intro i hi; simp [e0, hi]
    have hnz : ¬ isZero (e0 (n := n) s) := by
      intro hz
      have := hz ⟨0, hn⟩
      simp [e0] at this
      omega
    have hle : vecLe (e0 s) v := by
      intro i
      by_cases hi : i.val = 0
      · have : i = ⟨0, hn⟩ := Fin.ext hi
        rw [this]; simp [e0]; exact hsle
      · simp [e0, hi]
    have hres := h (e0 s) hlif hnz hle
    have hsub0 : vecSub v (e0 s) ⟨0, hn⟩ = v ⟨0, hn⟩ - s := by simp [vecSub, e0]
    rw [hsub0] at hres
    exact hres

/-- Lifting preserves reflexivity from `N_0` to `(N_0)^n` for EVERY `n ≥ 1`. -/
theorem lift_reflexive {n : Nat} (hn : n ≥ 1) (A : Nat → Prop) (hRef : isReflexive1 A) :
    isReflexiven (lift hn A) := by
  obtain ⟨hA0, hAref⟩ := hRef
  refine ⟨?_, ?_⟩
  · intro v hv ⟨hAv, _⟩
    have hv0 : v ⟨0, hn⟩ = 0 := hv ⟨0, hn⟩
    rw [hv0] at hAv
    exact hA0 hAv
  · have hPdual : ∀ v : Fin n → Nat,
        isPn (dualn (lift hn A)) v ↔ (isZero v ∨ lift hn A v) := by
      apply isPn_unique
      intro v
      constructor
      · intro hv s ⟨hsnz, hsP⟩ _ hle
        rw [isPn_lift hn A] at hsP
        rcases hv with hv0 | ⟨hAv, hvtail⟩
        · exfalso
          apply hsnz
          intro i
          have h1 := hle i
          have h2 := hv0 i
          omega
        · have hstail : ∀ i : Fin n, i.val ≠ 0 → s i = 0 := by
            intro i hi
            have h1 := hle i
            have h2 := hvtail i hi
            omega
          have hs0pos : 0 < s ⟨0, hn⟩ := by
            cases Nat.eq_zero_or_pos (s ⟨0, hn⟩) with
            | inl h0 =>
              exfalso
              apply hsnz
              intro i
              by_cases hi : i.val = 0
              · have : i = ⟨0, hn⟩ := Fin.ext hi
                rw [this]; exact h0
              · exact hstail i hi
            | inr hpos => exact hpos
          have hdual_v0 : isP1 (dual1 A) (v ⟨0, hn⟩) := ((hAref (v ⟨0, hn⟩)).mpr hAv).2
          rw [isP1_iff] at hdual_v0
          have hnotP := hdual_v0 (s ⟨0, hn⟩) ⟨hs0pos, hsP⟩ hs0pos (hle ⟨0, hn⟩)
          intro hsub
          rcases hsub with hsub0 | ⟨hsubA, _⟩
          · have h0 : v ⟨0, hn⟩ - s ⟨0, hn⟩ = 0 := hsub0 ⟨0, hn⟩
            rw [h0] at hnotP
            exact hnotP (isP1_zero (dual1 A))
          · exact hnotP ((hAref (v ⟨0, hn⟩ - s ⟨0, hn⟩)).mpr hsubA).2
      · intro h
        apply Classical.byContradiction
        intro hnot
        by_cases hA_or_0 : v ⟨0, hn⟩ = 0 ∨ A (v ⟨0, hn⟩)
        · let s : Fin n → Nat := fun i => if i.val = 0 then 0 else v i
          have hsnz : ¬ isZero s := by
            intro hs0
            apply hnot
            rcases hA_or_0 with hv0 | hAv0
            · left
              intro i
              by_cases hi : i.val = 0
              · have : i = ⟨0, hn⟩ := Fin.ext hi; rw [this]; exact hv0
              · have := hs0 i; simp [s, hi] at this; exact this
            · right
              refine ⟨hAv0, fun i hi => ?_⟩
              have := hs0 i; simp [s, hi] at this; exact this
          have hsP : isPn (lift hn A) s := by
            rw [isPn_lift hn A]
            have : s ⟨0, hn⟩ = 0 := by simp [s]
            rw [this]
            exact isP1_zero A
          have hsle : vecLe s v := by
            intro i; by_cases hi : i.val = 0 <;> simp [s, hi]
          have hsub : isZero (vecSub v s) ∨ lift hn A (vecSub v s) := by
            rcases hA_or_0 with hv0 | hAv0
            · left
              intro i; by_cases hi : i.val = 0
              · have : i = ⟨0, hn⟩ := Fin.ext hi; rw [this]; simp [vecSub, s, hv0]
              · simp [vecSub, s, hi]
            · right
              refine ⟨?_, ?_⟩
              · simp [vecSub, s]; exact hAv0
              · intro i hi; simp [vecSub, s, hi]
          exact h s ⟨hsnz, hsP⟩ hsnz hsle hsub
        · have hnotP0 : ¬ isP1 (dual1 A) (v ⟨0, hn⟩) := by
            intro hP0
            have hv0pos : v ⟨0, hn⟩ > 0 := by
              cases Nat.eq_zero_or_pos (v ⟨0, hn⟩) with
              | inl h0 => exact absurd (Or.inl h0) hA_or_0
              | inr hpos => exact hpos
            exact hA_or_0 (Or.inr ((hAref (v ⟨0, hn⟩)).mp ⟨hv0pos, hP0⟩))
          rw [isP1_iff] at hnotP0
          have hex : ∃ p : Nat, dual1 A p ∧ 0 < p ∧ p ≤ v ⟨0, hn⟩ ∧
              isP1 (dual1 A) (v ⟨0, hn⟩ - p) := by
            apply Classical.byContradiction
            intro hno
            apply hnotP0
            intro p hp hpos hle hPsub
            exact hno ⟨p, hp, hpos, hle, hPsub⟩
          obtain ⟨p, ⟨_, hpP⟩, hppos, hple, hPsub⟩ := hex
          let s : Fin n → Nat := fun i => if i.val = 0 then p else v i
          have hsnz : ¬ isZero s := by
            intro hs0
            have := hs0 ⟨0, hn⟩
            simp [s] at this; omega
          have hsP : isPn (lift hn A) s := by
            rw [isPn_lift hn A]
            have : s ⟨0, hn⟩ = p := by simp [s]
            rw [this]; exact hpP
          have hsle : vecLe s v := by
            intro i
            by_cases hi : i.val = 0
            · have : i = ⟨0, hn⟩ := Fin.ext hi; rw [this]; simp [s]; exact hple
            · simp [s, hi]
          have hsub : isZero (vecSub v s) ∨ lift hn A (vecSub v s) := by
            by_cases hrem : v ⟨0, hn⟩ - p = 0
            · left
              intro i
              by_cases hi : i.val = 0
              · have : i = ⟨0, hn⟩ := Fin.ext hi; rw [this]; simp [vecSub, s, hrem]
              · simp [vecSub, s, hi]
            · right
              refine ⟨?_, ?_⟩
              · simp only [vecSub, s, ↓reduceIte]
                exact (hAref (v ⟨0, hn⟩ - p)).mp ⟨by omega, hPsub⟩
              · intro i hi; simp [vecSub, s, hi]
          exact h s ⟨hsnz, hsP⟩ hsnz hsle hsub
    intro v
    change (¬ isZero v ∧ isPn (dualn (lift hn A)) v) ↔ lift hn A v
    rw [hPdual v]
    constructor
    · intro ⟨hnz, hv⟩
      rcases hv with hz | hlif
      · exact absurd hz hnz
      · exact hlif
    · intro hlif
      refine ⟨?_, Or.inr hlif⟩
      intro hv0
      have h1 := hlif.1
      rw [hv0 ⟨0, hn⟩] at h1
      exact hA0 h1

/-- Master Refutation Theorem for the proposed strengthening (`arXiv:2612.03458v1`):
    For EVERY dimension `n ≥ 1` and EVERY integer `k ≥ 2`, there exist finite subtraction
    sets `S_k^(n)` and `T_k^(n)` in `(N_0)^n \ {0}` such that:
    1. `S_k^(n)` is reflexive: `(S_k^(n)*)* = S_k^(n)`.
    2. `T_k^(n)` has the exact same P-position set: `P(T_k^(n)) = P(S_k^(n))`.
    3. `S_k^(n)` is NOT a subset of `T_k^(n)`: `(2k+1, 0, ..., 0) ∈ S_k^(n) \ T_k^(n)`. -/
theorem refutation_2920_all_dims (n : Nat) (hn : n ≥ 1) (k : Nat) (hk : k ≥ 2) :
    let Sn := lift hn (Sk k)
    let Tn := lift hn (Tk k)
    isReflexiven Sn ∧
    (∀ v : Fin n → Nat, isPn Tn v ↔ isPn Sn v) ∧
    (Sn (e0 (2 * k + 1)) ∧ ¬ Tn (e0 (2 * k + 1))) := by
  refine ⟨lift_reflexive hn (Sk k) (Sk_reflexive k hk), ?_, ?_, ?_⟩
  · intro v
    rw [isPn_lift hn (Tk k), isPn_lift hn (Sk k)]
    exact isP1_Tk_eq_Sk k hk (v ⟨0, hn⟩)
  · refine ⟨?_, ?_⟩
    · simp [e0]; exact (not_Sk_subset_Tk k).1
    · intro i hi; simp [e0, hi]
  · intro ⟨hT, _⟩
    simp [e0] at hT
    exact (not_Sk_subset_Tk k).2 hT

/-- Concrete minimal witness (`n = 1`, `k = 2`): `S = {1, 4, 5}`, `T = {1, 3, 4, 7}`. -/
theorem refutation_2920_minimal_1d :
    isReflexive1 (Sk 2) ∧
    (∀ x : Nat, isP1 (Tk 2) x ↔ isP1 (Sk 2) x) ∧
    (Sk 2 5 ∧ ¬ Tk 2 5) :=
  ⟨Sk_reflexive 2 (by omega), isP1_Tk_eq_Sk 2 (by omega), not_Sk_subset_Tk 2⟩

end ReflexiveMinSub
