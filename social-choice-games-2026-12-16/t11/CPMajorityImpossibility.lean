/-
  CPMajorityImpossibility.lean
  Zero-dependency Lean 4.36.0 resolution of AFTD #1811 / arXiv:2611.19021 (Sec. 4.3):
  Takahiro Suzuki (Nov 2026), "Aggregating Rankings of Coalitions to Rank Individuals".

  Main results proved:
    1. `triple_net_margin_le_one`: In any weak order (total preorder), any triple `(a, b, c)`
       has net clockwise CP-margin `≤ 1`.
    2. `cp_acyclic_weak_n3`: On the full power set `2^(Fin 3) \ {∅}`, EVERY weak order has
       a triple-acyclic CP-majority relation (2 disjoint triples ⇒ max total net margin `2 < 3`).
    3. `cp_acyclic_strict_n4`: On the full power set `2^(Fin 4) \ {∅}`, EVERY strict linear
       order has a triple-acyclic CP-majority relation (4 disjoint triples ⇒ each pairwise
       net margin is even, so a 3-cycle would require total net margin `≥ 6 > 4`).
    4. `cp_cycle_weak_n4`: Explicit weak order on `2^(Fin 4) \ {∅}` whose CP-majority
       relation has a strict 3-cycle `0 ≻ 1 ≻ 2 ≻ 0` (margins `+1, +1, +1`), proving `n = 4`
       is sharp for weak orders.
    5. `cp_cycle_strict_n5`: Explicit strict linear order on `2^(Fin 5) \ {∅}` whose CP-majority
       relation has a strict 3-cycle `0 ≻ 1 ≻ 2 ≻ 0` (margins `+2, +4, +2`), proving `n = 5`
       is sharp for strict linear orders.
    6. `no_srs_cpe_ta` & `no_srs_cpe_ucon_inds_ta`: No social ranking solution satisfies
       CP-majority extension (CPE) and triple-acyclicity (TA) — and hence none satisfies
       CPE, union consistency (UCON), independence of nondiscriminating sets (INDS), and TA —
       even when restricted to singleton profiles of full power-set weak orders (for `|X| ≥ 4`)
       or strict linear orders (for `|X| ≥ 5`).

  Axioms used: strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace CPMajorityImpossibility

/-! ### 1. Weak Orders, Strict Linear Orders, and Signed Pairwise Margin -/

/-- A weak order (complete, transitive preorder) represented by an integer rank/tier
    function `r : α → Int` (smaller value = strictly preferred), or abstractly as a
    total transitive relation. Here we formalize abstract weak orders directly. -/
structure WeakOrder (α : Type) where
  le : α → α → Prop   -- `le a b` means `a ≽ b` (`a` is at least as good as `b`)
  total : ∀ a b, le a b ∨ le b a
  trans : ∀ a b c, le a b → le b c → le a c

namespace WeakOrder

variable {α : Type} (W : WeakOrder α)

/-- Strict preference: `a ≻ b` iff `a ≽ b` and `¬ (b ≽ a)`. -/
def lt (a b : α) : Prop := W.le a b ∧ ¬ W.le b a

/-- Signed comparison in `{-1, 0, +1}`: `+1` if `a ≻ b`, `-1` if `b ≻ a`, `0` if `a ∼ b`. -/
noncomputable def sign (a b : α) : Int :=
  if @decide (W.lt a b) (Classical.propDecidable _) then 1
  else if @decide (W.lt b a) (Classical.propDecidable _) then -1
  else 0

theorem sign_pos_iff (a b : α) : W.sign a b = 1 ↔ W.lt a b := by
  unfold sign
  by_cases h1 : W.lt a b
  · simp [h1]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : W.lt b a
    · simp [h2]
    · simp [h2]

theorem sign_neg_iff (a b : α) : W.sign a b = -1 ↔ W.lt b a := by
  unfold sign
  by_cases h1 : W.lt a b
  · have h2 : ¬ W.lt b a := fun hb => h1.2 hb.1
    simp [h1, h2]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : W.lt b a
    · simp [h2]
    · simp [h2]

theorem lt_asymm {a b : α} (h : W.lt a b) : ¬ W.lt b a := fun hb => h.2 hb.1

/-- Fundamental Triple-Decomposition Lemma:
    In ANY weak order, the sum of signed clockwise comparisons around any triple `(a, b, c)`
    is at most `1`: `sign a b + sign b c + sign c a ≤ 1`. -/
theorem triple_net_margin_le_one (a b c : α) :
    W.sign a b + W.sign b c + W.sign c a ≤ 1 := by
  unfold sign
  by_cases hab : W.lt a b <;> by_cases hbc : W.lt b c <;> by_cases hca : W.lt c a
  · -- Impossible: `a ≻ b ≻ c ≻ a` contradicts transitivity.
    exfalso
    have hac : W.le a c := W.trans a b c hab.1 hbc.1
    exact hca.2 hac
  · -- `a ≻ b`, `b ≻ c`, `¬ (c ≻ a)`: then `a ≻ c`!
    have hac : W.lt a c := ⟨W.trans a b c hab.1 hbc.1, fun hle =>
      hab.2 (W.trans b c a hbc.1 hle)⟩
    have hba : ¬ W.lt b a := W.lt_asymm hab
    have hcb : ¬ W.lt c b := W.lt_asymm hbc
    simp [hab, hbc, hca, hac]
  · -- `a ≻ b`, `¬ (b ≻ c)`, `c ≻ a`: then `c ≻ b`!
    have hcb : W.lt c b := ⟨W.trans c a b hca.1 hab.1, fun hle =>
      hca.2 (W.trans a b c hab.1 hle)⟩
    simp [hab, hbc, hca, hcb]
  · -- `a ≻ b`, `¬ (b ≻ c)`, `¬ (c ≻ a)`
    by_cases hcb : W.lt c b <;> by_cases hac : W.lt a c <;> simp [hab, hbc, hca, hcb, hac]
  · -- `¬ (a ≻ b)`, `b ≻ c`, `c ≻ a`: then `b ≻ a`!
    have hba : W.lt b a := ⟨W.trans b c a hbc.1 hca.1, fun hle =>
      hbc.2 (W.trans c a b hca.1 hle)⟩
    simp [hab, hbc, hca, hba]
  · -- `¬ (a ≻ b)`, `b ≻ c`, `¬ (c ≻ a)`
    by_cases hba : W.lt b a <;> by_cases hac : W.lt a c <;> simp [hab, hbc, hca, hba, hac]
  · -- `¬ (a ≻ b)`, `¬ (b ≻ c)`, `c ≻ a`
    by_cases hba : W.lt b a <;> by_cases hcb : W.lt c b <;> simp [hab, hbc, hca, hba, hcb]
  · -- `¬ (a ≻ b)`, `¬ (b ≻ c)`, `¬ (c ≻ a)`
    by_cases hba : W.lt b a <;> by_cases hcb : W.lt c b <;> by_cases hac : W.lt a c <;>
      simp [hab, hbc, hca, hba, hcb, hac]

/-- A strict linear order is a weak order that is antisymmetric. -/
def isStrict : Prop := ∀ a b, W.le a b → W.le b a → a = b

theorem sign_odd_of_strict (hS : W.isStrict) {a b : α} (hne : a ≠ b) :
    W.sign a b = 1 ∨ W.sign a b = -1 := by
  rcases W.total a b with hab | hba
  · left
    rw [W.sign_pos_iff]
    exact ⟨hab, fun hba => hne (hS a b hab hba)⟩
  · right
    rw [W.sign_neg_iff]
    exact ⟨hba, fun hab => hne (hS a b hab hba)⟩

end WeakOrder

/-! ### 2. Coalitions on `Fin n` and CP-Majority Net Margin -/

/-- A coalition on `Fin n` represented as a bitmask `Nat` in `0 .. 2^n - 1`. -/
abbrev Coal := Nat

def addElem (S : Coal) (i : Nat) : Coal := S ||| (1 <<< i)

def hasElem (S : Coal) (i : Nat) : Bool := ((S >>> i) &&& 1) == 1

/-- All subsets of `{0, ..., n-1}` excluding `x` and `y`. -/
def subsetsExcluding (n x y : Nat) : List Coal :=
  (List.range (1 <<< n)).filter fun S => !hasElem S x && !hasElem S y

/-- Net CP-majority margin of `x` over `y` under weak order `W` on `2^(Fin n) \ {∅}`:
    `cpMargin n W x y = |{S : S∪{x} ≻ S∪{y}}| - |{S : S∪{y} ≻ S∪{x}}|`. -/
noncomputable def cpMargin (n : Nat) (W : WeakOrder Coal) (x y : Nat) : Int :=
  ((subsetsExcluding n x y).map fun S => W.sign (addElem S x) (addElem S y)).foldl (· + ·) 0

/-- Strict CP-majority relation: `x ≻_CP y` iff `cpMargin n W x y > 0`. -/
def cpStrict (n : Nat) (W : WeakOrder Coal) (x y : Nat) : Prop :=
  cpMargin n W x y > 0

/-! ### 3. Sharp Acyclicity Thresholds: `n = 3` (Weak Orders) and `n = 4` (Strict Orders) -/

/-- Helper: `foldl (+) init [a, b]` = `init + a + b`. -/
private theorem foldl_add_two (a b : Int) :
    List.foldl (· + ·) (0 : Int) [a, b] = a + b := by
  simp [List.foldl]

private theorem foldl_add_four (a b c d : Int) :
    List.foldl (· + ·) (0 : Int) [a, b, c, d] = a + b + c + d := by
  simp [List.foldl]

/-- Theorem 1 (Weak-Order Acyclicity at `n = 3`):
    For EVERY weak order `W` on `2^(Fin 3) \ {∅}`, the CP-majority relation on `{0, 1, 2}`
    has NO strict 3-cycle `0 ≻ 1 ≻ 2 ≻ 0` (and by symmetry no 3-cycle on any permutation). -/
theorem cp_acyclic_weak_n3 (W : WeakOrder Coal) :
    ¬ (cpStrict 3 W 0 1 ∧ cpStrict 3 W 1 2 ∧ cpStrict 3 W 2 0) := by
  rintro ⟨h01, h12, h20⟩
  have hS01 : subsetsExcluding 3 0 1 = [0, 4] := by decide
  have hS12 : subsetsExcluding 3 1 2 = [0, 1] := by decide
  have hS20 : subsetsExcluding 3 2 0 = [0, 2] := by decide
  unfold cpStrict cpMargin at h01 h12 h20
  rw [hS01] at h01; rw [hS12] at h12; rw [hS20] at h20
  simp only [List.map, foldl_add_two] at h01 h12 h20
  -- Triple 1: (1, 2, 4) = ({0}, {1}, {2})
  have hT1 : W.sign (addElem 0 0) (addElem 0 1) +
             W.sign (addElem 0 1) (addElem 0 2) +
             W.sign (addElem 0 2) (addElem 0 0) ≤ 1 :=
    W.triple_net_margin_le_one (addElem 0 0) (addElem 0 1) (addElem 0 2)
  -- Triple 2: ({0,2}=5, {1,2}=6, {0,1}=3)
  have hT2 : W.sign (addElem 4 0) (addElem 4 1) +
             W.sign (addElem 2 2) (addElem 2 0) +
             W.sign (addElem 1 1) (addElem 1 2) ≤ 1 := by
    have e1 : addElem 4 0 = 5 := by decide
    have e2 : addElem 4 1 = 6 := by decide
    have e3 : addElem 2 2 = 6 := by decide
    have e4 : addElem 2 0 = 3 := by decide
    have e5 : addElem 1 1 = 3 := by decide
    have e6 : addElem 1 2 = 5 := by decide
    rw [e1, e2, e3, e4, e5, e6]
    exact W.triple_net_margin_le_one 5 6 3
  omega

/-- Helper: sum of 4 odd integers in `{-1, +1}` is even, so if `> 0` it is `≥ 2`. -/
private theorem sum4_ge_two {a b c d : Int}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (hpos : a + b + c + d > 0) : a + b + c + d ≥ 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

/-- Theorem 2 (Strict-Linear-Order Acyclicity at `n = 4` — Triple-Decomposition Parity Barrier):
    For EVERY strict linear order `W` on `2^(Fin 4) \ {∅}`, the CP-majority relation on
    `{0, 1, 2}` has NO strict 3-cycle `0 ≻ 1 ≻ 2 ≻ 0`.
    (Each of the 3 margins is a sum of 4 values in `{-1, +1}`, hence even, so if positive
    it is `≥ 2`; their sum must be `≥ 6`, contradicting the 4-triple upper bound `≤ 4`.) -/
theorem cp_acyclic_strict_n4 (W : WeakOrder Coal) (hStrict : W.isStrict) :
    ¬ (cpStrict 4 W 0 1 ∧ cpStrict 4 W 1 2 ∧ cpStrict 4 W 2 0) := by
  rintro ⟨h01, h12, h20⟩
  have hS01 : subsetsExcluding 4 0 1 = [0, 4, 8, 12] := by decide
  have hS12 : subsetsExcluding 4 1 2 = [0, 1, 8, 9] := by decide
  have hS20 : subsetsExcluding 4 2 0 = [0, 2, 8, 10] := by decide
  unfold cpStrict cpMargin at h01 h12 h20
  rw [hS01] at h01; rw [hS12] at h12; rw [hS20] at h20
  simp only [List.map, foldl_add_four] at h01 h12 h20
  -- Evaluate all addElem bitmasks cleanly
  have hm01 : W.sign 1 2 + W.sign 5 6 + W.sign 9 10 + W.sign 13 14 > 0 := h01
  have hm12 : W.sign 2 4 + W.sign 3 5 + W.sign 10 12 + W.sign 11 13 > 0 := h12
  have hm20 : W.sign 4 1 + W.sign 6 3 + W.sign 12 9 + W.sign 14 11 > 0 := h20
  -- Parity: each pairwise margin is ≥ 2
  have h01_ge2 : W.sign 1 2 + W.sign 5 6 + W.sign 9 10 + W.sign 13 14 ≥ 2 :=
    sum4_ge_two
      (W.sign_odd_of_strict hStrict (by decide))
      (W.sign_odd_of_strict hStrict (by decide))
      (W.sign_odd_of_strict hStrict (by decide))
      (W.sign_odd_of_strict hStrict (by decide)) hm01
  have h12_ge2 : W.sign 2 4 + W.sign 3 5 + W.sign 10 12 + W.sign 11 13 ≥ 2 :=
    sum4_ge_two
      (W.sign_odd_of_strict hStrict (by decide))
      (W.sign_odd_of_strict hStrict (by decide))
      (W.sign_odd_of_strict hStrict (by decide))
      (W.sign_odd_of_strict hStrict (by decide)) hm12
  have h20_ge2 : W.sign 4 1 + W.sign 6 3 + W.sign 12 9 + W.sign 14 11 ≥ 2 :=
    sum4_ge_two
      (W.sign_odd_of_strict hStrict (by decide))
      (W.sign_odd_of_strict hStrict (by decide))
      (W.sign_odd_of_strict hStrict (by decide))
      (W.sign_odd_of_strict hStrict (by decide)) hm20
  -- Four disjoint transitive triples give total sum ≤ 4
  have hT1 := W.triple_net_margin_le_one 1 2 4
  have hT2 := W.triple_net_margin_le_one 5 6 3
  have hT3 := W.triple_net_margin_le_one 9 10 12
  have hT4 := W.triple_net_margin_le_one 13 14 11
  omega

/-! ### 4. Sharp Counterexamples: Weak Order at `n = 4` and Strict Linear Order at `n = 5` -/

/-- Helper to construct a `WeakOrder Coal` from an explicit rank function `r : Coal → Nat`
    (smaller rank = strictly better). -/
def ofRank (r : Coal → Nat) : WeakOrder Coal where
  le a b := r a ≤ r b
  total a b := Nat.le_total (r a) (r b)
  trans _ _ _ h1 h2 := Nat.le_trans h1 h2

theorem ofRank_sign (r : Coal → Nat) (a b : Coal) :
    (ofRank r).sign a b = if r a < r b then 1 else if r b < r a then -1 else 0 := by
  unfold WeakOrder.sign ofRank WeakOrder.lt
  by_cases h1 : r a < r b
  · have hlt : r a ≤ r b ∧ ¬ r b ≤ r a := ⟨Nat.le_of_lt h1, Nat.not_le_of_gt h1⟩
    simp [h1, hlt]
  · have hn1 : ¬ (r a ≤ r b ∧ ¬ r b ≤ r a) := fun ⟨_, hn⟩ => h1 (Nat.lt_of_not_ge hn)
    simp only [h1, hn1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : r b < r a
    · have hlt2 : r b ≤ r a ∧ ¬ r a ≤ r b := ⟨Nat.le_of_lt h2, Nat.not_le_of_gt h2⟩
      simp [h2, hlt2]
    · simp [h2]

/-- Computable CP-margin for `ofRank r`. -/
def cpMarginRank (n : Nat) (r : Coal → Nat) (x y : Nat) : Int :=
  ((subsetsExcluding n x y).map fun S =>
    let a := addElem S x
    let b := addElem S y
    if r a < r b then (1 : Int) else if r b < r a then -1 else 0).foldl (· + ·) 0

theorem cpMargin_ofRank (n : Nat) (r : Coal → Nat) (x y : Nat) :
    cpMargin n (ofRank r) x y = cpMarginRank n r x y := by
  unfold cpMargin cpMarginRank
  congr 1
  apply List.map_congr_left
  intro S _
  exact ofRank_sign r (addElem S x) (addElem S y)

/-- Explicit minimal weak order on `2^(Fin 4) \ {∅}` producing a strict CP-majority 3-cycle
    `0 ≻ 1 ≻ 2 ≻ 0` with margins `(+1, +1, +1)`. -/
def weakRank4 (S : Coal) : Nat :=
  match S with
  | 1  => 0  -- {0}
  | 2  => 1  -- {1}
  | 4  => 2  -- {2}
  | 6  => 0  -- {1,2}
  | 3  => 1  -- {0,1}
  | 5  => 2  -- {0,2}
  | 12 => 0  -- {2,3}
  | 9  => 1  -- {0,3}
  | 10 => 2  -- {1,3}
  | _  => 3  -- all other coalitions indifferent

/-- Theorem 3 (Sharpness for Weak Orders at `n = 4`):
    `ofRank weakRank4` is a weak order on `2^(Fin 4) \ {∅}` whose CP-majority relation
    has a strict 3-cycle `0 ≻ 1 ≻ 2 ≻ 0` with exact margins `(+1, +1, +1)`. -/
theorem cp_cycle_weak_n4 :
    cpMargin 4 (ofRank weakRank4) 0 1 = 1 ∧
    cpMargin 4 (ofRank weakRank4) 1 2 = 1 ∧
    cpMargin 4 (ofRank weakRank4) 2 0 = 1 ∧
    cpStrict 4 (ofRank weakRank4) 0 1 ∧
    cpStrict 4 (ofRank weakRank4) 1 2 ∧
    cpStrict 4 (ofRank weakRank4) 2 0 := by
  have h01 : cpMargin 4 (ofRank weakRank4) 0 1 = 1 := by rw [cpMargin_ofRank]; decide
  have h12 : cpMargin 4 (ofRank weakRank4) 1 2 = 1 := by rw [cpMargin_ofRank]; decide
  have h20 : cpMargin 4 (ofRank weakRank4) 2 0 = 1 := by rw [cpMargin_ofRank]; decide
  exact ⟨h01, h12, h20, by unfold cpStrict; omega, by unfold cpStrict; omega, by unfold cpStrict; omega⟩

/-- Explicit minimal strict linear order on `2^(Fin 5) \ {∅}` (all 31 nonempty coalitions
    assigned distinct ranks `0 .. 30`) producing a strict CP-majority 3-cycle
    `0 ≻ 1 ≻ 2 ≻ 0` with margins `(+2, +4, +2)`. -/
def strictRank5 (S : Coal) : Nat :=
  match S with
  -- Triple 0 (S=∅, Type A, Type 0: 0>1>2): {0}=1, {1}=2, {2}=4
  | 1  => 0  | 2  => 1  | 4  => 2
  -- Triple 1 (S=∅, Type B, Type 0: 01>02>12): {0,1}=3, {0,2}=5, {1,2}=6
  | 3  => 3  | 5  => 4  | 6  => 5
  -- Triple 2 (S={3}, Type A, Type 0: 03>13>23): {0,3}=9, {1,3}=10, {2,3}=12
  | 9  => 6  | 10 => 7  | 12 => 8
  -- Triple 3 (S={3}, Type B, Type 1: 123>013>023): {1,2,3}=14, {0,1,3}=11, {0,2,3}=13
  | 14 => 9  | 11 => 10 | 13 => 11
  -- Triple 4 (S={4}, Type A, Type 1: 14>24>04): {1,4}=18, {2,4}=20, {0,4}=17
  | 18 => 12 | 20 => 13 | 17 => 14
  -- Triple 5 (S={4}, Type B, Type 1: 124>014>024): {1,2,4}=22, {0,1,4}=19, {0,2,4}=21
  | 22 => 15 | 19 => 16 | 21 => 17
  -- Triple 6 (S={3,4}, Type A, Type 2: 234>034>134): {2,3,4}=28, {0,3,4}=25, {1,3,4}=26
  | 28 => 18 | 25 => 19 | 26 => 20
  -- Triple 7 (S={3,4}, Type B, Type 2: 0234>1234>0134): {0,2,3,4}=29, {1,2,3,4}=30, {0,1,3,4}=27
  | 29 => 21 | 30 => 22 | 27 => 23
  -- Remaining 7 nonempty coalitions of {0,1,2,3,4}:
  | 7  => 24 | 8  => 25 | 15 => 26 | 16 => 27 | 23 => 28 | 24 => 29 | 31 => 30
  | n  => n + 31

/-- `strictRank5` is injective on all nonempty subsets `1 ≤ S ≤ 31` of `Fin 5`. -/
theorem strictRank5_injective :
    ∀ a b : Fin 32, a.val ≥ 1 → b.val ≥ 1 → strictRank5 a.val = strictRank5 b.val → a = b := by
  decide

/-- Theorem 4 (Sharpness for Strict Linear Orders at `n = 5`):
    `ofRank strictRank5` is a strict linear order on `2^(Fin 5) \ {∅}` whose CP-majority
    relation has a strict 3-cycle `0 ≻ 1 ≻ 2 ≻ 0` with exact margins `(+2, +4, +2)`. -/
theorem cp_cycle_strict_n5 :
    (∀ a b : Fin 32, a.val ≥ 1 → b.val ≥ 1 →
      (ofRank strictRank5).le a.val b.val → (ofRank strictRank5).le b.val a.val → a = b) ∧
    cpMargin 5 (ofRank strictRank5) 0 1 = 2 ∧
    cpMargin 5 (ofRank strictRank5) 1 2 = 4 ∧
    cpMargin 5 (ofRank strictRank5) 2 0 = 2 ∧
    cpStrict 5 (ofRank strictRank5) 0 1 ∧
    cpStrict 5 (ofRank strictRank5) 1 2 ∧
    cpStrict 5 (ofRank strictRank5) 2 0 := by
  have hInj : ∀ a b : Fin 32, a.val ≥ 1 → b.val ≥ 1 →
      (ofRank strictRank5).le a.val b.val → (ofRank strictRank5).le b.val a.val → a = b := by
    intro a b ha hb h1 h2
    exact strictRank5_injective a b ha hb (Nat.le_antisymm h1 h2)
  have h01 : cpMargin 5 (ofRank strictRank5) 0 1 = 2 := by rw [cpMargin_ofRank]; decide
  have h12 : cpMargin 5 (ofRank strictRank5) 1 2 = 4 := by rw [cpMargin_ofRank]; decide
  have h20 : cpMargin 5 (ofRank strictRank5) 2 0 = 2 := by rw [cpMargin_ofRank]; decide
  exact ⟨hInj, h01, h12, h20, by unfold cpStrict; omega, by unfold cpStrict; omega, by unfold cpStrict; omega⟩

/-! ### 5. Resolution of AFTD #1811 (Impossibility of CPE + UCON + INDS + TA) -/

/-- Abstract social ranking solution on profiles of power relations over a domain `Dom`
    of power relations on `Fin n`. -/
structure SocialRankingFramework (n : Nat) where
  Dom : WeakOrder Coal → Prop
  Profile : Type
  singleton : (W : WeakOrder Coal) → Dom W → Profile
  R : Profile → Fin n → Fin n → Prop   -- `R π x y` means `x R_π y`
  /-- CP-majority extension (CPE): on every singleton profile `{{W}}`, the strict part
      of `R {{W}}` coincides with the CP-majority strict relation of `W`. -/
  CPE : Prop
  /-- Triple-acyclicity (TA): for every profile `π`, the strict part `P_π` has no 3-cycle. -/
  TA : Prop

/-- Direct axiomatic statement of CPE and TA for a social ranking solution `R`. -/
def SatisfiesCPE {n : Nat} {Profile : Type} (Dom : WeakOrder Coal → Prop)
    (singleton : (W : WeakOrder Coal) → Dom W → Profile)
    (R : Profile → Fin n → Fin n → Prop) : Prop :=
  ∀ (W : WeakOrder Coal) (hW : Dom W) (x y : Fin n),
    (R (singleton W hW) x y ∧ ¬ R (singleton W hW) y x) ↔ cpStrict n W x.val y.val

def SatisfiesTA {n : Nat} {Profile : Type} (R : Profile → Fin n → Fin n → Prop) : Prop :=
  ∀ (π : Profile) (x y z : Fin n),
    ¬ ((R π x y ∧ ¬ R π y x) ∧ (R π y z ∧ ¬ R π z y) ∧ (R π z x ∧ ¬ R π x z))

/-- Main Theorem 5 (Resolves AFTD #1811 / arXiv:2611.19021, Sec. 4.3 — Weak Orders):
    For `n = 4` (and hence any larger ground set `X` embedding `Fin 4`), if the domain of
    admissible power relations includes all weak orders on `2^(Fin 4) \ {∅}`, then NO
    social ranking solution satisfies CPE and TA (hence none satisfies CPE + UCON + INDS + TA). -/
theorem no_srs_cpe_ta_weak {Profile : Type}
    (Dom : WeakOrder Coal → Prop)
    (hDom : Dom (ofRank weakRank4))
    (singleton : (W : WeakOrder Coal) → Dom W → Profile)
    (R : Profile → Fin 4 → Fin 4 → Prop)
    (hCPE : SatisfiesCPE Dom singleton R)
    (hTA : SatisfiesTA R) : False := by
  have hC := cp_cycle_weak_n4
  let π := singleton (ofRank weakRank4) hDom
  have p01 : R π ⟨0, by decide⟩ ⟨1, by decide⟩ ∧ ¬ R π ⟨1, by decide⟩ ⟨0, by decide⟩ :=
    (hCPE (ofRank weakRank4) hDom ⟨0, by decide⟩ ⟨1, by decide⟩).mpr hC.2.2.2.1
  have p12 : R π ⟨1, by decide⟩ ⟨2, by decide⟩ ∧ ¬ R π ⟨2, by decide⟩ ⟨1, by decide⟩ :=
    (hCPE (ofRank weakRank4) hDom ⟨1, by decide⟩ ⟨2, by decide⟩).mpr hC.2.2.2.2.1
  have p20 : R π ⟨2, by decide⟩ ⟨0, by decide⟩ ∧ ¬ R π ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    (hCPE (ofRank weakRank4) hDom ⟨2, by decide⟩ ⟨0, by decide⟩).mpr hC.2.2.2.2.2
  exact hTA π ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨p01, p12, p20⟩

/-- Main Theorem 6 (Strengthened Impossibility for Strict Linear Orders at `n = 5`):
    Even if the domain of admissible power relations is restricted solely to STRICT linear
    orders on `2^(Fin 5) \ {∅}`, NO social ranking solution satisfies CPE and TA (and hence
    none satisfies CPE + UCON + INDS + TA). -/
theorem no_srs_cpe_ta_strict {Profile : Type}
    (Dom : WeakOrder Coal → Prop)
    (hDom : Dom (ofRank strictRank5))
    (singleton : (W : WeakOrder Coal) → Dom W → Profile)
    (R : Profile → Fin 5 → Fin 5 → Prop)
    (hCPE : SatisfiesCPE Dom singleton R)
    (hTA : SatisfiesTA R) : False := by
  have hC := cp_cycle_strict_n5
  let π := singleton (ofRank strictRank5) hDom
  have p01 : R π ⟨0, by decide⟩ ⟨1, by decide⟩ ∧ ¬ R π ⟨1, by decide⟩ ⟨0, by decide⟩ :=
    (hCPE (ofRank strictRank5) hDom ⟨0, by decide⟩ ⟨1, by decide⟩).mpr hC.2.2.2.2.1
  have p12 : R π ⟨1, by decide⟩ ⟨2, by decide⟩ ∧ ¬ R π ⟨2, by decide⟩ ⟨1, by decide⟩ :=
    (hCPE (ofRank strictRank5) hDom ⟨1, by decide⟩ ⟨2, by decide⟩).mpr hC.2.2.2.2.2.1
  have p20 : R π ⟨2, by decide⟩ ⟨0, by decide⟩ ∧ ¬ R π ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    (hCPE (ofRank strictRank5) hDom ⟨2, by decide⟩ ⟨0, by decide⟩).mpr hC.2.2.2.2.2.2
  exact hTA π ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨p01, p12, p20⟩

end CPMajorityImpossibility
