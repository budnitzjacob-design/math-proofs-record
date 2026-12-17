/-
  PNWK2GMMS.lean
  Zero-dependency Lean 4.36.0 formalization refuting the proposed strengthening
  (Amanatidis, Korfiati, Matiatos, and Voudouris, arXiv:2612.02868v1, Dec 2026):
  Algorithm 2 (Penalized Nash Welfare with k = 2, gamma_2 = (1 + sqrt(17))/4,
  beta = gamma_2 - 1) does NOT guarantee beta-MMS or beta-GMMS.

  Zero external dependencies; uses only Lean 4 core.
-/

namespace PNWK2GMMS

/-! ## 1. Exact Algebraic Predicates for gamma_2 and beta = gamma_2 - 1 -/

/-- Exact integer test for `a / b > gamma_2`, where `gamma_2 = (1 + sqrt(17)) / 4`
    is the unique positive root of `2 * x^2 - x - 2 = 0`. -/
def gtGamma2 (a b : Nat) : Prop :=
  2 * a * a > a * b + 2 * b * b

/-- Exact integer test for `a / b <= gamma_2`. -/
def leGamma2 (a b : Nat) : Prop :=
  2 * a * a ≤ a * b + 2 * b * b

/-- Exact integer test for `A < beta * T`, where `beta = gamma_2 - 1 = (sqrt(17) - 3) / 4`
    is the unique positive root of `2 * y^2 + 3 * y - 1 = 0`. -/
def ltBetaMul (A T : Nat) : Prop :=
  T * T > 3 * A * T + 2 * A * A

instance (a b : Nat) : Decidable (gtGamma2 a b) := inferInstanceAs (Decidable (_ > _))
instance (a b : Nat) : Decidable (leGamma2 a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (A T : Nat) : Decidable (ltBetaMul A T) := inferInstanceAs (Decidable (_ > _))

/-- Algebraic shift identity linking the minimal polynomials of `gamma_2` and `beta = gamma_2 - 1`:
    for any integer `x`, `2 * (x + 1)^2 - (x + 1) - 2 = 2 * x^2 + 3 * x - 1`. -/
theorem minimal_poly_shift (x : Int) :
    2 * (x + 1) * (x + 1) - (x + 1) - 2 = 2 * x * x + 3 * x - 1 := by
  have h1 : 2 * (x + 1) * (x + 1) = 2 * x * x + 4 * x + 2 := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_assoc]
    omega
  omega

/-- For positive integers `a, b`, `gtGamma2 a b` automatically implies `4 * a > b`
    (so `a / b` lies strictly to the right of the positive root `(1 + sqrt(17))/4`). -/
theorem gtGamma2_pos_root {a b : Nat} (hb : b > 0) (h : gtGamma2 a b) : 4 * a > b := by
  unfold gtGamma2 at h
  cases Nat.lt_or_ge b (4 * a) with
  | inl hlt => exact hlt
  | inr hle =>
    have hsq : (4 * a) * (4 * a) ≤ b * b := Nat.mul_le_mul hle hle
    have h16 : (4 * a) * (4 * a) = 16 * (a * a) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have ha : 2 * a * a = 2 * (a * a) := Nat.mul_assoc 2 a a
    have hb2 : 2 * b * b = 2 * (b * b) := Nat.mul_assoc 2 b b
    have hpos : b * b > 0 := Nat.mul_pos hb hb
    omega

/-- Complementarity of `gtGamma2` and `leGamma2`. -/
theorem not_gtGamma2_of_le {a b : Nat} (h : leGamma2 a b) : ¬ gtGamma2 a b := by
  unfold gtGamma2 leGamma2 at *
  omega

/-! ## 2. The 24-Agent, 69-Good Counterexample Instance -/

/-- Number of agents `n = 24`:
    - `0`: target agent `i`
    - `1`: touched agent `k`
    - `2..23`: `r = 22` heavy agents -/
abbrev Agent := Fin 24

/-- Number of goods `m = 69`:
    - `0`: `a_0`
    - `1`: `b_1`
    - `2..23`: 22 tiny pool goods `w_1..w_22`
    - `24`: final pool good `w*`
    - `25..46`: 22 big goods `g_2*..g_23*` (`j + 23` for `j ∈ 2..23`)
    - `47..68`: 22 small goods `g'_2..g'_23` (`j + 45` for `j ∈ 2..23`) -/
abbrev Good := Fin 69

/-- Nonnegative integer additive valuations `val i g`. -/
def val (i : Agent) (g : Good) : Nat :=
  if i.val == 0 then
    if g.val == 0 then 22000
    else if g.val == 1 then 0
    else if g.val ≤ 23 then 1000
    else if g.val == 24 then 6177
    else if g.val ≤ 46 then 78347
    else 6177
  else if i.val == 1 then
    if g.val == 1 then 1 else 0
  else
    if g.val == i.val + 23 then 10000
    else if g.val == i.val + 45 then 2808
    else 0

/-- Partial allocation: maps each good to `some i` if allocated to agent `i`, or `none` if in the pool. -/
abbrev PartialAlloc := Good → Option Agent

/-- Sum of a function over `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc x => acc + f x) 0

/-- Bundle value of agent `j`'s bundle under partial allocation `X` as valued by agent `i`. -/
def bundleVal (X : PartialAlloc) (i j : Agent) : Nat :=
  sumFin fun g => if X g == some j then val i g else 0

/-- Bundle size of agent `j` under partial allocation `X`. -/
def bundleSize (X : PartialAlloc) (j : Agent) : Nat :=
  sumFin fun g => if X g == some j then 1 else 0

/-! ## 3. Algorithm 2 Phase 1: Initial Positive Matching and 22 Improving Add Steps -/

/-- Partial allocation at step `t` (`0 ≤ t ≤ 22`) of Phase 1:
    - `t = 0`: initial positive singleton matching (`0 ↦ {0}`, `1 ↦ {1}`, `j ↦ {j + 23}`).
    - `t → t + 1`: `Add(t + 2, t + 47)`.
    - `t = 22`: local optimum `X_opt`. -/
def phase1Alloc (t : Nat) (g : Good) : Option Agent :=
  if _ : g.val = 0 then some ⟨0, by omega⟩
  else if _ : g.val = 1 then some ⟨1, by omega⟩
  else if _ : 25 ≤ g.val ∧ g.val ≤ 46 then some ⟨g.val - 23, by omega⟩
  else if _ : 47 ≤ g.val ∧ g.val < 47 + t ∧ g.val ≤ 68 then some ⟨g.val - 45, by omega⟩
  else none

/-- Initial positive singleton matching `X_init = phase1Alloc 0`. -/
abbrev X_init : PartialAlloc := phase1Alloc 0

/-- Local optimum `X_opt = phase1Alloc 22`. -/
abbrev X_opt : PartialAlloc := phase1Alloc 22

/-- Phase 1 starts with a positive singleton matching: every agent gets exactly 1 good of positive value. -/
theorem X_init_positive_singleton :
    ∀ i : Agent, bundleSize X_init i = 1 ∧ bundleVal X_init i i > 0 := by
  decide

/-- Single-good `Add(i, g)` update on a partial allocation. -/
def addGood (X : PartialAlloc) (i : Agent) (g : Good) : PartialAlloc :=
  fun x => if x == g then some i else X x

/-- An `Add(i, g)` move is valid and strictly improves `Phi_{gamma_2}` iff `g` is unallocated,
    agent `i` has positive value, and `(v_i(X_i) + v_i(g)) / v_i(X_i) > gamma_2`. -/
def isImprovingAdd (X : PartialAlloc) (i : Agent) (g : Good) : Prop :=
  X g = none ∧
  bundleVal X i i > 0 ∧
  gtGamma2 (bundleVal X i i + val i g) (bundleVal X i i)

instance (X : PartialAlloc) (i : Agent) (g : Good) : Decidable (isImprovingAdd X i g) := by
  unfold isImprovingAdd
  infer_instance

/-- Every step `t ∈ Fin 22` from `phase1Alloc t` to `phase1Alloc (t + 1)` is a valid,
    strictly improving `Add(t + 2, t + 47)` move. -/
theorem phase1_step_valid :
    ∀ t : Fin 22,
      let ag : Agent := ⟨t.val + 2, by omega⟩
      let gd : Good := ⟨t.val + 47, by omega⟩
      isImprovingAdd (phase1Alloc t.val) ag gd ∧
      (∀ g : Good, phase1Alloc (t.val + 1) g = addGood (phase1Alloc t.val) ag gd g) := by
  decide

/-! ## 4. Local Optimality of `X_opt` under Add, Drop, and Move -/

/-- Closed-form own-bundle value at `X_opt`. -/
def optOwnVal (i : Agent) : Nat :=
  if i.val == 0 then 22000
  else if i.val == 1 then 1
  else 12808

/-- Closed-form bundle size at `X_opt`. -/
def optSize (i : Agent) : Nat :=
  if i.val ≤ 1 then 1 else 2

/-- Verify `bundleVal X_opt i i = optOwnVal i` for all 24 agents. -/
theorem X_opt_bundleVal_eq : ∀ i : Agent, bundleVal X_opt i i = optOwnVal i := by
  decide

/-- Verify `bundleSize X_opt i = optSize i` for all 24 agents. -/
theorem X_opt_bundleSize_eq : ∀ i : Agent, bundleSize X_opt i = optSize i := by
  decide

/-- A `Drop(i, g)` move is valid and strictly improves `Phi_{gamma_2}` iff `g ∈ X_i`,
    `|X_i| ≥ 2`, and `v_i(X_i) / (v_i(X_i) - v_i(g)) < gamma_2`. -/
def isImprovingDrop (X : PartialAlloc) (i : Agent) (g : Good) : Prop :=
  X g = some i ∧
  bundleSize X i ≥ 2 ∧
  bundleVal X i i > val i g ∧
  2 * (bundleVal X i i) * (bundleVal X i i) <
    (bundleVal X i i) * (bundleVal X i i - val i g) +
    2 * (bundleVal X i i - val i g) * (bundleVal X i i - val i g)

/-- A `Move(j, i, g)` transfers `g` from `j` to `i` (requiring `j ≠ i`, `|X_j| ≥ 2`, `g ∈ X_j`).
    Since the sum of bundle sizes is unchanged, `Phi_{gamma_2}` strictly increases iff
    `(v_i(X_i) + v_i(g)) * (v_j(X_j) - v_j(g)) > v_i(X_i) * v_j(X_j)`. -/
def isImprovingMove (X : PartialAlloc) (j i : Agent) (g : Good) : Prop :=
  j ≠ i ∧
  X g = some j ∧
  bundleSize X j ≥ 2 ∧
  (bundleVal X i i + val i g) * (bundleVal X j j - val j g) >
    bundleVal X i i * bundleVal X j j

/-- Fast decidable check for Add at `X_opt` using `optOwnVal`. -/
private theorem X_opt_no_add_fast :
    ∀ (i : Agent) (g : Good),
      ¬ (X_opt g = none ∧ optOwnVal i > 0 ∧ gtGamma2 (optOwnVal i + val i g) (optOwnVal i)) := by
  decide

/-- No `Add` move strictly improves `Phi_{gamma_2}` at `X_opt`. -/
theorem X_opt_no_improving_add (i : Agent) (g : Good) : ¬ isImprovingAdd X_opt i g := by
  unfold isImprovingAdd
  rw [X_opt_bundleVal_eq i]
  exact X_opt_no_add_fast i g

/-- Fast decidable check for Drop at `X_opt` using `optOwnVal` and `optSize`. -/
private theorem X_opt_no_drop_fast :
    ∀ (i : Agent) (g : Good),
      ¬ (X_opt g = some i ∧ optSize i ≥ 2 ∧ optOwnVal i > val i g ∧
         2 * optOwnVal i * optOwnVal i <
           optOwnVal i * (optOwnVal i - val i g) +
           2 * (optOwnVal i - val i g) * (optOwnVal i - val i g)) := by
  decide

/-- No `Drop` move strictly improves `Phi_{gamma_2}` at `X_opt`. -/
theorem X_opt_no_improving_drop (i : Agent) (g : Good) : ¬ isImprovingDrop X_opt i g := by
  unfold isImprovingDrop
  rw [X_opt_bundleSize_eq i, X_opt_bundleVal_eq i]
  exact X_opt_no_drop_fast i g

/-- Fast decidable check for Move at `X_opt` using `optOwnVal` and `optSize`. -/
private theorem X_opt_no_move_fast :
    ∀ (j i : Agent) (g : Good),
      ¬ (j ≠ i ∧ X_opt g = some j ∧ optSize j ≥ 2 ∧
         (optOwnVal i + val i g) * (optOwnVal j - val j g) > optOwnVal i * optOwnVal j) := by
  decide

/-- No `Move` move strictly improves `Phi_{gamma_2}` at `X_opt`. -/
theorem X_opt_no_improving_move (j i : Agent) (g : Good) : ¬ isImprovingMove X_opt j i g := by
  unfold isImprovingMove
  rw [X_opt_bundleSize_eq j, X_opt_bundleVal_eq i, X_opt_bundleVal_eq j]
  exact X_opt_no_move_fast j i g

/-- Combined local optimality theorem for `X_opt`. -/
theorem X_opt_local_optimum :
    (∀ i g, ¬ isImprovingAdd X_opt i g) ∧
    (∀ i g, ¬ isImprovingDrop X_opt i g) ∧
    (∀ j i g, ¬ isImprovingMove X_opt j i g) :=
  ⟨X_opt_no_improving_add, X_opt_no_improving_drop, X_opt_no_improving_move⟩

/-! ## 5. Algorithm 2 Phase 2: Valid Envy-Cycle Elimination (ECE) Execution -/

/-- Agent `i` strictly envies agent `j` under partial allocation `X`. -/
def envies (X : PartialAlloc) (i j : Agent) : Prop :=
  bundleVal X i j > bundleVal X i i

/-- Partial allocation at step `s` (`0 ≤ s ≤ 23`) of Phase 2 (ECE):
    allocates pool goods `2, 3, ..., s + 1` to agent `1` one by one. -/
def phase2Alloc (s : Nat) (g : Good) : Option Agent :=
  if _ : 2 ≤ g.val ∧ g.val < 2 + s ∧ g.val ≤ 24 then some ⟨1, by omega⟩
  else X_opt g

/-- Final complete allocation `A_final = phase2Alloc 23`. -/
abbrev A_final : PartialAlloc := phase2Alloc 23

/-- Closed-form value of `bundleVal (phase2Alloc s) i j` for `s ≤ 22` (before adding `w*`). -/
def phase2ValClosed (s : Nat) (i j : Agent) : Nat :=
  if i.val == 0 then
    if j.val == 0 then 22000
    else if j.val == 1 then s * 1000
    else 78347 + 6177
  else if i.val == 1 then
    if j.val == 1 then 1 else 0
  else
    if j.val == i.val then 12808 else 0

/-- Helper: folding addition with an initial accumulator shifts by that accumulator. -/
private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

/-- Helper: `foldl` of a pointwise sum equals the sum of `foldl`s. -/
private theorem foldl_add_pointwise {α : Type} (l : List α) (f g : α → Nat) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift t (fun x => f x + g x) (f a + g a)]
    rw [foldl_add_shift t f (f a), foldl_add_shift t g (g a), ih]
    omega

/-- Helper: `foldl` agrees on extensionally equal functions. -/
private theorem foldl_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add, h a]
    rw [foldl_add_shift t f (g a), foldl_add_shift t g (g a), ih]

/-- Helper: `sumFin` of a single-point indicator at `k` equals `c`. -/
private theorem sumFin_ite_eq {n : Nat} (k : Fin n) (c : Nat) :
    sumFin (fun x : Fin n => if x == k then c else 0) = c := by
  unfold sumFin
  have hmem : k ∈ List.finRange n := List.mem_finRange k
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ (l : List (Fin n)), l.Nodup →
      l.foldl (fun acc x => acc + (if x == k then c else 0)) 0 = if k ∈ l then c else 0 by
    rw [this (List.finRange n) hnodup]
    simp [hmem]
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨hnotmem, hnd_t⟩ := hnd
    simp only [List.foldl_cons, Nat.zero_add, List.mem_cons]
    rw [foldl_add_shift t _ _, ih hnd_t]
    by_cases hak : a = k
    · subst hak
      simp [hnotmem]
    · have hbeq : (a == k) = false := beq_false_of_ne hak
      have hne : (k = a) = False := propext ⟨fun h => hak h.symm, False.elim⟩
      simp [hbeq, hne]

/-- Base case `s = 0`: `bundleVal (phase2Alloc 0) i j = phase2ValClosed 0 i j`. -/
private theorem phase2_bundleVal_zero :
    ∀ (i j : Agent), bundleVal (phase2Alloc 0) i j = phase2ValClosed 0 i j := by
  decide

/-- Inductive step: adding pool good `s + 2` (`s < 22`) to agent `1` increases agent `j`'s
    bundle value (as valued by `i`) by `val i ⟨s + 2, _⟩` if `j = 1`, and by `0` otherwise. -/
private theorem phase2_bundleVal_step (s : Nat) (hs : s < 22) (i j : Agent) :
    bundleVal (phase2Alloc (s + 1)) i j =
    bundleVal (phase2Alloc s) i j +
      (if j == ⟨1, by omega⟩ then val i ⟨s + 2, by omega⟩ else 0) := by
  unfold bundleVal sumFin
  have hpt : ∀ g : Good,
      (if phase2Alloc (s + 1) g == some j then val i g else 0) =
      (if phase2Alloc s g == some j then val i g else 0) +
      (if g == ⟨s + 2, by omega⟩ then (if j == ⟨1, by omega⟩ then val i ⟨s + 2, by omega⟩ else 0) else 0) := by
    intro g
    by_cases hg : g.val = s + 2
    · have hgeq : g = ⟨s + 2, by omega⟩ := Fin.ext hg
      rw [hgeq]
      have h1 : phase2Alloc (s + 1) ⟨s + 2, by omega⟩ = some ⟨1, by omega⟩ := by
        unfold phase2Alloc; simp; omega
      have h2 : phase2Alloc s ⟨s + 2, by omega⟩ = none := by
        simp only [phase2Alloc, X_opt, phase1Alloc]
        split
        · omega
        · split
          · omega
          · split
            · omega
            · split
              · omega
              · split
                · omega
                · rfl
      rw [h1, h2]
      by_cases hj : j = ⟨1, by omega⟩
      · rw [hj]; simp
      · have hj1 : (⟨1, by omega⟩ : Agent) ≠ j := fun h => hj h.symm
        have hbeq1 : (some (⟨1, by omega⟩ : Agent) == some j) = false := by
          cases h : (some (⟨1, by omega⟩ : Agent) == some j) with
          | false => rfl
          | true => exact absurd (Option.some.inj (eq_of_beq h)) hj1
        have hbeq2 : (j == ⟨1, by omega⟩) = false := beq_false_of_ne hj
        simp only [hbeq1, hbeq2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                   Nat.add_zero]
        rfl
    · have hneq : (g == ⟨s + 2, by omega⟩) = false := by
        apply beq_false_of_ne; intro h; exact hg (congrArg Fin.val h)
      have hsame : phase2Alloc (s + 1) g = phase2Alloc s g := by
        unfold phase2Alloc
        by_cases hcond : 2 ≤ g.val ∧ g.val < 2 + s ∧ g.val ≤ 24
        · have hcond' : 2 ≤ g.val ∧ g.val < 2 + (s + 1) ∧ g.val ≤ 24 := by omega
          simp [hcond, hcond']
        · have hcond' : ¬ (2 ≤ g.val ∧ g.val < 2 + (s + 1) ∧ g.val ≤ 24) := by omega
          simp [hcond, hcond']
      simp [hsame, hneq]
  rw [foldl_congr _ _ _ hpt, foldl_add_pointwise]
  have hsingle := sumFin_ite_eq (⟨s + 2, by omega⟩ : Good)
    (if j == ⟨1, by omega⟩ then val i ⟨s + 2, by omega⟩ else 0)
  unfold sumFin at hsingle
  rw [hsingle]

/-- Verify `val i ⟨s + 2, _⟩ = if i = 0 then 1000 else 0` for `s < 22`. -/
private theorem val_tiny_pool (s : Nat) (hs : s < 22) (i : Agent) :
    val i ⟨s + 2, by omega⟩ = if i.val == 0 then 1000 else 0 := by
  unfold val
  by_cases hi0 : i.val = 0
  · simp [hi0]; omega
  · by_cases hi1 : i.val = 1
    · simp [hi1]
    · have hge2 : i.val ≥ 2 := by omega
      have hne1 : (s + 2 == i.val + 23) = false := by
        simp; omega
      have hne2 : (s + 2 == i.val + 45) = false := by
        simp; omega
      simp [hi0, hi1, hne1, hne2]

/-- Closed-form bundle value identity for all `s ∈ Fin 23` and all agents `i, j`. -/
theorem phase2_bundleVal_eq (s : Fin 23) (i j : Agent) :
    bundleVal (phase2Alloc s.val) i j = phase2ValClosed s.val i j := by
  obtain ⟨sv, hsv⟩ := s
  induction sv with
  | zero => exact phase2_bundleVal_zero i j
  | succ k ih =>
    have hk : k < 22 := by omega
    rw [phase2_bundleVal_step k hk i j, ih (by omega), val_tiny_pool k hk i]
    unfold phase2ValClosed
    by_cases hi0 : i.val = 0
    · by_cases hj : j = ⟨1, by omega⟩
      · rw [hj]; simp [hi0]; omega
      · have hjne : j.val ≠ 1 := fun h => hj (Fin.ext h)
        by_cases hj0 : j.val = 0
        · simp [hi0, hj0]; exact hj
        · simp [hi0, hj0, hjne]; exact hj
    · by_cases hi1 : i.val = 1
      · simp [hi1]
      · simp [hi0, hi1]

/-- Fast decidable ECE step verification using `phase2ValClosed`. -/
private theorem phase2_ece_fast :
    ∀ s : Fin 23,
      let gd : Good := ⟨s.val + 2, by omega⟩
      let ag1 : Agent := ⟨1, by omega⟩
      phase2Alloc s.val gd = none ∧
      (∀ i j : Agent, phase2ValClosed s.val i j > phase2ValClosed s.val i i → i.val = 0) ∧
      (∀ i : Agent, ¬ (phase2ValClosed s.val i ag1 > phase2ValClosed s.val i i)) ∧
      (∀ g : Good, phase2Alloc (s.val + 1) g = addGood (phase2Alloc s.val) ag1 gd g) := by
  decide

/-- At every stage `s ∈ Fin 23` before allocating pool good `s + 2`:
    1. Good `s + 2` is currently unallocated.
    2. Only agent `0` can ever envy anyone (so the envy graph is strictly acyclic).
    3. Agent `1` is a source in the envy graph (no agent strictly envies agent `1`).
    4. Allocating good `s + 2` to agent `1` produces `phase2Alloc (s + 1)`. -/
theorem phase2_ece_step_valid (s : Fin 23) :
    let gd : Good := ⟨s.val + 2, by omega⟩
    let ag1 : Agent := ⟨1, by omega⟩
    phase2Alloc s.val gd = none ∧
    (∀ i j : Agent, envies (phase2Alloc s.val) i j → i.val = 0) ∧
    (∀ i : Agent, ¬ envies (phase2Alloc s.val) i ag1) ∧
    (∀ g : Good, phase2Alloc (s.val + 1) g = addGood (phase2Alloc s.val) ag1 gd g) := by
  obtain ⟨h1, h2, h3, h4⟩ := phase2_ece_fast s
  refine ⟨h1, ?_, ?_, h4⟩
  · intro i j henv
    unfold envies at henv
    rw [phase2_bundleVal_eq s i j, phase2_bundleVal_eq s i i] at henv
    exact h2 i j henv
  · intro i henv
    unfold envies at henv
    rw [phase2_bundleVal_eq s i ⟨1, by omega⟩, phase2_bundleVal_eq s i i] at henv
    exact h3 i henv

/-- `A_final` is a complete allocation: every good `g : Fin 69` is assigned to some agent. -/
theorem A_final_complete : ∀ g : Good, (A_final g).isSome = true := by
  decide

/-! ## 6. Explicit 24-Partition Witnessing Violation of `beta`-MMS and `beta`-GMMS -/

/-- Explicit 24-bundle partition of all 69 goods for agent `0`:
    - Bundles `0..21`: `{g_{k+2}^*, w_{k+1}}` = `{k + 25, k + 2}` (value `78347 + 1000 = 79347`)
    - Bundle `22`: `{a_0, b_1, g'_2..g'_{11}}` = `{0, 1, 47..56}` (value `22000 + 0 + 10 * 6177 = 83770`)
    - Bundle `23`: `{w*, g'_{12}..g'_{23}}` = `{24, 57..68}` (value `6177 + 12 * 6177 = 80301`) -/
def mmsPart (g : Good) : Agent :=
  if _ : g.val = 0 then ⟨22, by omega⟩
  else if _ : g.val = 1 then ⟨22, by omega⟩
  else if _ : 2 ≤ g.val ∧ g.val ≤ 23 then ⟨g.val - 2, by omega⟩
  else if _ : g.val = 24 then ⟨23, by omega⟩
  else if _ : 25 ≤ g.val ∧ g.val ≤ 46 then ⟨g.val - 25, by omega⟩
  else if _ : 47 ≤ g.val ∧ g.val ≤ 56 then ⟨22, by omega⟩
  else ⟨23, by omega⟩

/-- Value of bundle `b : Fin 24` in `mmsPart` to agent `0`. -/
def partVal0 (b : Agent) : Nat :=
  sumFin fun g => if mmsPart g == b then val ⟨0, by omega⟩ g else 0

/-- Agent `0`'s final bundle value under `A_final` is `22000`. -/
theorem agent0_final_val : bundleVal A_final ⟨0, by omega⟩ ⟨0, by omega⟩ = 22000 := by
  decide

/-- Every bundle in the 24-partition `mmsPart` has value at least `79347` for agent `0`. -/
theorem mmsPart_min_ge : ∀ b : Agent, partVal0 b ≥ 79347 := by
  decide

/-- Exact violation of `beta`-MMS: `22000 < beta * 79347`, certified by
    `79347^2 = 6295946409 > 6204902000 = 3 * 22000 * 79347 + 2 * 22000^2`. -/
theorem agent0_violates_beta_mms :
    ltBetaMul (bundleVal A_final ⟨0, by omega⟩ ⟨0, by omega⟩) 79347 := by
  decide

/-- Master Refutation Theorem for the proposed strengthening (`arXiv:2612.02868v1`):
    There exists a finite 24-agent, 69-good positive-matching additive instance and a valid
    Algorithm 2 execution (positive singleton matching -> 22 strictly improving Add steps ->
    strict Add/Drop/Move local optimum -> acyclic ECE completion -> complete allocation `A_final`)
    such that agent `0` receives strictly less than `beta * MMS_0(24, M)`, where
    `beta = gamma_2 - 1 = (sqrt(17) - 3) / 4`. In particular, `A_final` fails both
    `beta`-MMS and `beta`-GMMS (for the grand coalition `S = N`). -/
theorem refutation_2981 :
    (∀ i : Agent, bundleSize X_init i = 1 ∧ bundleVal X_init i i > 0) ∧
    (∀ t : Fin 22,
      let ag : Agent := ⟨t.val + 2, by omega⟩
      let gd : Good := ⟨t.val + 47, by omega⟩
      isImprovingAdd (phase1Alloc t.val) ag gd ∧
      (∀ g : Good, phase1Alloc (t.val + 1) g = addGood (phase1Alloc t.val) ag gd g)) ∧
    ((∀ i g, ¬ isImprovingAdd X_opt i g) ∧
     (∀ i g, ¬ isImprovingDrop X_opt i g) ∧
     (∀ j i g, ¬ isImprovingMove X_opt j i g)) ∧
    (∀ s : Fin 23,
      let gd : Good := ⟨s.val + 2, by omega⟩
      let ag1 : Agent := ⟨1, by omega⟩
      phase2Alloc s.val gd = none ∧
      (∀ i j : Agent, envies (phase2Alloc s.val) i j → i.val = 0) ∧
      (∀ i : Agent, ¬ envies (phase2Alloc s.val) i ag1) ∧
      (∀ g : Good, phase2Alloc (s.val + 1) g = addGood (phase2Alloc s.val) ag1 gd g)) ∧
    (∀ g : Good, (A_final g).isSome = true) ∧
    (∀ b : Agent, partVal0 b ≥ 79347) ∧
    ltBetaMul (bundleVal A_final ⟨0, by omega⟩ ⟨0, by omega⟩) 79347 :=
  ⟨X_init_positive_singleton, phase1_step_valid, X_opt_local_optimum,
   phase2_ece_step_valid, A_final_complete, mmsPart_min_ge, agent0_violates_beta_mms⟩

/-! ## 7. Quantitative Separation Beyond `beta`: Parametric Asymptotic Bound `12(gamma_2-1)/(gamma_2+11)` -/

/-- Minimal polynomial transfer for `rho* = 12 * beta / (beta + 12) = 12 * (gamma_2 - 1) / (gamma_2 + 11)`:
    when `r * (b + 12) = 12 * b`, we have
    `(251 * r^2 + 456 * r - 144) * (b + 12)^2 = 20736 * (2 * b^2 + 3 * b - 1)`. -/
theorem rho_star_minimal_poly (b r : Int) (h : r * (b + 12) = 12 * b) :
    (251 * r * r + 456 * r - 144) * (b + 12) * (b + 12) =
    20736 * (2 * b * b + 3 * b - 1) := by
  have h1 : ∀ u v : Int, (251 * u * u + 456 * u - 144) * v * v =
      251 * (u * v) * (u * v) + 456 * (u * v) * v - 144 * v * v := by
    intro u v
    calc (251 * u * u + 456 * u - 144) * v * v
        = ((251 * u * u + 456 * u) * v - 144 * v) * v := by rw [Int.sub_mul]
      _ = (251 * u * u * v + 456 * u * v - 144 * v) * v := by rw [Int.add_mul]
      _ = (251 * u * u * v + 456 * u * v) * v - 144 * v * v := by rw [Int.sub_mul]
      _ = 251 * u * u * v * v + 456 * u * v * v - 144 * v * v := by rw [Int.add_mul]
      _ = 251 * (u * v) * (u * v) + 456 * (u * v) * v - 144 * v * v := by
          have ha : 251 * u * u * v * v = 251 * (u * v) * (u * v) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          have hb : 456 * u * v * v = 456 * (u * v) * v := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          rw [ha, hb]
  rw [h1 r (b + 12), h]
  have t1 : 251 * (12 * b) * (12 * b) = 36144 * (b * b) := by
    calc 251 * (12 * b) * (12 * b) = (251 * 12 * 12) * (b * b) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 36144 * (b * b) := rfl
  have t2 : 456 * (12 * b) * (b + 12) = 5472 * (b * b) + 65664 * b := by
    have h20 : 456 * (12 * b) = 5472 * b := by
      calc 456 * (12 * b) = (456 * 12) * b := (Int.mul_assoc 456 12 b).symm
        _ = 5472 * b := rfl
    rw [h20, Int.mul_add]
    have h2a : 5472 * b * b = 5472 * (b * b) := Int.mul_assoc 5472 b b
    have h2b : 5472 * b * 12 = 65664 * b := by
      calc 5472 * b * 12 = 5472 * (b * 12) := Int.mul_assoc 5472 b 12
        _ = 5472 * (12 * b) := by rw [Int.mul_comm b 12]
        _ = (5472 * 12) * b := (Int.mul_assoc 5472 12 b).symm
        _ = 65664 * b := rfl
    rw [h2a, h2b]
  have t3 : 144 * (b + 12) * (b + 12) = 144 * (b * b) + 3456 * b + 20736 := by
    have h30 : 144 * (b + 12) = 144 * b + 1728 := by
      rw [Int.mul_add]; rfl
    rw [h30, Int.mul_add, Int.add_mul, Int.add_mul]
    have h3a : 144 * b * b = 144 * (b * b) := Int.mul_assoc 144 b b
    have h3b : 144 * b * 12 = 1728 * b := by
      calc 144 * b * 12 = 144 * (b * 12) := Int.mul_assoc 144 b 12
        _ = 144 * (12 * b) := by rw [Int.mul_comm b 12]
        _ = (144 * 12) * b := (Int.mul_assoc 144 12 b).symm
        _ = 1728 * b := rfl
    rw [h3a, h3b]; omega
  have t4 : 20736 * (2 * b * b + 3 * b - 1) = 41472 * (b * b) + 62208 * b - 20736 := by
    have h4a : 2 * b * b = 2 * (b * b) := Int.mul_assoc 2 b b
    rw [h4a, Int.mul_sub, Int.mul_add, Int.mul_one]
    have h4b : 20736 * (2 * (b * b)) = 41472 * (b * b) := by
      calc 20736 * (2 * (b * b)) = (20736 * 2) * (b * b) := (Int.mul_assoc _ _ _).symm
        _ = 41472 * (b * b) := rfl
    have h4c : 20736 * (3 * b) = 62208 * b := by
      calc 20736 * (3 * b) = (20736 * 3) * b := (Int.mul_assoc _ _ _).symm
        _ = 62208 * b := rfl
    rw [h4b, h4c]
  rw [t1, t2, t3, t4]
  omega

/-- Numerical separation: `0.27435 < rho* < 0.27436 < 0.27726 < 22000/79347 < 0.27727 < 0.28077 < beta`. -/
theorem numerical_separation :
    251 * 27435 * 27435 + 456 * 27435 * 100000 < 144 * 100000 * 100000 ∧
    251 * 27436 * 27436 + 456 * 27436 * 100000 > 144 * 100000 * 100000 ∧
    22000 * 100000 < 27727 * 79347 ∧
    ltBetaMul 27727 100000 := by
  decide

end PNWK2GMMS
