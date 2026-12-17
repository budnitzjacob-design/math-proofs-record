/-
  PartitionMatroidCompat.lean
  Zero-dependency Lean 4.36.0 formalization resolving the proposed strengthening
  on partition-matroid rank valuation compatibility (Alkassar, Ashuri, Fouz,
  and Mehlhorn, arXiv:2611.37774v1, Nov 27, 2026).

  Main results:
  1. General surplus inequalities (`incompat_implies_surplus_ge_two`),
     single-block surplus bounds (`blockSurplus_le_one`,
     `singleton_surplus_zero`, `pair_surplus_zero_of_missing`),
     and the two-nonsingleton necessary condition for incompatibility
     (`incompat_requires_two_nonsingletons`).
  2. Explicit 12-good counterexample (`pi1_12`, `pi2_12`) with two identical
     parallel-edge blocks and four V2-cherries:
       - Incompatible on the full 12-good ground set (`witness12_incompatible`),
         with v1(P1) = v1(P2) = 5 < 6 = v1(Q1) = v1(Q2) and
         v2(Q1) = v2(Q2) = 4 < 5 = v2(P1) = v2(P2).
       - Compatible on EVERY proper subset T with |T| <= 11
         (`witness12_proper_subset_compatible`), and hence on every subset
         of at most 10 goods (`witness12_compatible_on_le_10`).
  3. Formal refutation of the ten-good universal bound conjecture
     (`refutation_ten_good_conjecture`) and even the eleven-good bound
     (`refutation_eleven_good_bound`).
  4. Smaller minimal incompatible witnesses of sizes 4 (C4), 6 (P6), and 8
     (four disjoint cherries), plus a second structurally distinct 12-good
     incompatible instance (`pi1_12b`, `pi2_12b`).
-/

namespace PartitionMatroidCompat

/-! ## 1. Core Definitions: Partition-Matroid Rank Valuations & Compatibility -/

/-- Cardinality of a subset of `Fin m` represented as a Boolean predicate. -/
def card {m : Nat} (S : Fin m → Bool) : Nat :=
  (List.finRange m).countP S

/-- Block `b : Fin k` is hit by subset `S` under partition `π : Fin m → Fin k`. -/
def hitsBlock {m k : Nat} (π : Fin m → Fin k) (S : Fin m → Bool) (b : Fin k) : Bool :=
  (List.finRange m).any (fun g => S g && (π g == b))

/-- Partition-matroid rank valuation: number of blocks of `π` intersecting `S`. -/
def rank {m k : Nat} (π : Fin m → Fin k) (S : Fin m → Bool) : Nat :=
  (List.finRange k).countP (hitsBlock π S)

/-- `(P1, P2)` is a bipartition of `S` (disjoint subsets whose union is `S`). -/
def IsBipartition {m : Nat} (S P1 P2 : Fin m → Bool) : Prop :=
  ∀ g : Fin m, (P1 g || P2 g) = S g ∧ (P1 g && P2 g) = false

/-- An incompatibility witness for `(π₁, π₂)` on subset `S` with bipartitions `P, Q`. -/
def IsIncompatibleWitness {m k₁ k₂ : Nat}
    (π₁ : Fin m → Fin k₁) (π₂ : Fin m → Fin k₂)
    (S P1 P2 Q1 Q2 : Fin m → Bool) : Prop :=
  IsBipartition S P1 P2 ∧
  IsBipartition S Q1 Q2 ∧
  Nat.max (rank π₁ P1) (rank π₁ P2) < Nat.min (rank π₁ Q1) (rank π₁ Q2) ∧
  Nat.max (rank π₂ Q1) (rank π₂ Q2) < Nat.min (rank π₂ P1) (rank π₂ P2)

/-- Compatibility in the sense of Alkassar et al. (2026). -/
def Compatible {m k₁ k₂ : Nat} (π₁ : Fin m → Fin k₁) (π₂ : Fin m → Fin k₂) : Prop :=
  ∀ S P1 P2 Q1 Q2, ¬ IsIncompatibleWitness π₁ π₂ S P1 P2 Q1 Q2

/-- Restriction of compatibility to a ground-set subset `T`. -/
def CompatibleOnSubset {m k₁ k₂ : Nat}
    (π₁ : Fin m → Fin k₁) (π₂ : Fin m → Fin k₂) (T : Fin m → Bool) : Prop :=
  ∀ S P1 P2 Q1 Q2, (∀ g, S g = true → T g = true) →
    ¬ IsIncompatibleWitness π₁ π₂ S P1 P2 Q1 Q2

/-- Every restriction to a subset `T` of at most `B` goods is compatible. -/
def CompatibleOnSubsetsLe {m k₁ k₂ : Nat}
    (π₁ : Fin m → Fin k₁) (π₂ : Fin m → Fin k₂) (B : Nat) : Prop :=
  ∀ T : Fin m → Bool, card T ≤ B → CompatibleOnSubset π₁ π₂ T

/-! ## 2. General Surplus Algebra -/

/-- Integer indicator of a Boolean. -/
def b2i (b : Bool) : Int := if b then 1 else 0

/-- Surplus of a single block with hits `(p1, p2, q1, q2)` in the `Q - P` direction. -/
def blockSurplus (p1 p2 q1 q2 : Bool) : Int :=
  b2i q1 + b2i q2 - b2i p1 - b2i p2

/-- Total surplus of partition `π` in the `Q - P` direction. -/
def totalSurplus {m k : Nat} (π : Fin m → Fin k)
    (P1 P2 Q1 Q2 : Fin m → Bool) : Int :=
  (rank π Q1 : Int) + (rank π Q2 : Int) - (rank π P1 : Int) - (rank π P2 : Int)

/-- Any incompatibility witness forces total surplus `≥ 2` for `π₁` and `≥ 2`
    in the `P - Q` direction for `π₂`. -/
theorem incompat_implies_surplus_ge_two {m k₁ k₂ : Nat}
    {π₁ : Fin m → Fin k₁} {π₂ : Fin m → Fin k₂}
    {S P1 P2 Q1 Q2 : Fin m → Bool}
    (h : IsIncompatibleWitness π₁ π₂ S P1 P2 Q1 Q2) :
    totalSurplus π₁ P1 P2 Q1 Q2 ≥ 2 ∧
    totalSurplus π₂ Q1 Q2 P1 P2 ≥ 2 := by
  rcases h with ⟨_, _, h1, h2⟩
  unfold totalSurplus
  simp only [Nat.max_def, Nat.min_def] at h1 h2
  split at h1 <;> split at h1 <;> split at h2 <;> split at h2 <;> omega

/-- Every block hit by `P1, P2, Q1, Q2` arising from bipartitions of `S` has
    `(p1 || p2) = (q1 || q2)` (both equal to whether the block hits `S`). -/
theorem hitsBlock_or_eq {m k : Nat} (π : Fin m → Fin k)
    {S P1 P2 : Fin m → Bool} (hP : IsBipartition S P1 P2) (b : Fin k) :
    (hitsBlock π P1 b || hitsBlock π P2 b) = hitsBlock π S b := by
  unfold hitsBlock
  suffices ∀ (l : List (Fin m)),
      (l.any (fun g => P1 g && (π g == b)) || l.any (fun g => P2 g && (π g == b))) =
      l.any (fun g => S g && (π g == b)) from this (List.finRange m)
  intro l
  induction l with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.any_cons]
    have hg := (hP g).1
    cases h1 : P1 g <;> cases h2 : P2 g <;> cases hs : S g <;> cases hπ : (π g == b) <;>
      simp_all

/-- Any single block with `(p1 || p2) = (q1 || q2)` has surplus at most `1`. -/
theorem blockSurplus_le_one {p1 p2 q1 q2 : Bool}
    (h : (p1 || p2) = (q1 || q2)) :
    blockSurplus p1 p2 q1 q2 ≤ 1 := by
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp_all [blockSurplus, b2i]

/-- Reversing `P` and `Q` negates `blockSurplus`. -/
theorem blockSurplus_symm (p1 p2 q1 q2 : Bool) :
    blockSurplus q1 q2 p1 p2 = - blockSurplus p1 p2 q1 q2 := by
  unfold blockSurplus
  omega

/-- For a single element `g`, the surplus of a singleton block `{g}` is always `0`. -/
theorem singleton_surplus_zero {m : Nat} {S P1 P2 Q1 Q2 : Fin m → Bool}
    (hP : IsBipartition S P1 P2) (hQ : IsBipartition S Q1 Q2) (g : Fin m) :
    blockSurplus (P1 g) (P2 g) (Q1 g) (Q2 g) = 0 := by
  have hp := hP g
  have hq := hQ g
  cases h1 : P1 g <;> cases h2 : P2 g <;> cases h3 : Q1 g <;> cases h4 : Q2 g <;>
    cases hs : S g <;> simp_all [blockSurplus, b2i]

private theorem bool_or_four (a b c d : Bool) :
    ((a || b) || (c || d)) = ((a || c) || (b || d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- For a 2-element block `{x, y}`, its surplus is always `≤ 1`. -/
theorem pair_surplus_le_one {m : Nat} {S P1 P2 Q1 Q2 : Fin m → Bool}
    (hP : IsBipartition S P1 P2) (hQ : IsBipartition S Q1 Q2) (x y : Fin m) :
    blockSurplus (P1 x || P1 y) (P2 x || P2 y) (Q1 x || Q1 y) (Q2 x || Q2 y) ≤ 1 := by
  apply blockSurplus_le_one
  rw [bool_or_four, (hP x).1, (hP y).1, bool_or_four, (hQ x).1, (hQ y).1]

/-- For a 2-element block `{x, y}`, if either `x ∉ S` or `y ∉ S`, its surplus is `0`. -/
theorem pair_surplus_zero_of_missing {m : Nat} {S P1 P2 Q1 Q2 : Fin m → Bool}
    (hP : IsBipartition S P1 P2) (hQ : IsBipartition S Q1 Q2) (x y : Fin m)
    (hmiss : S x = false ∨ S y = false) :
    blockSurplus (P1 x || P1 y) (P2 x || P2 y) (Q1 x || Q1 y) (Q2 x || Q2 y) = 0 := by
  have hpx := hP x; have hpy := hP y
  have hqx := hQ x; have hqy := hQ y
  rcases hmiss with hx | hy
  · have : P1 x = false := by cases h : P1 x <;> simp_all
    have : P2 x = false := by cases h : P2 x <;> simp_all
    have : Q1 x = false := by cases h : Q1 x <;> simp_all
    have : Q2 x = false := by cases h : Q2 x <;> simp_all
    simp only [*, Bool.false_or]
    exact singleton_surplus_zero hP hQ y
  · have : P1 y = false := by cases h : P1 y <;> simp_all
    have : P2 y = false := by cases h : P2 y <;> simp_all
    have : Q1 y = false := by cases h : Q1 y <;> simp_all
    have : Q2 y = false := by cases h : Q2 y <;> simp_all
    simp only [*, Bool.or_false]
    exact singleton_surplus_zero hP hQ x

/-- Contrapositive: if a 2-element block `{x, y}` has surplus `≥ 1`, then both `x ∈ S` and `y ∈ S`. -/
theorem pair_surplus_pos_implies_both_in {m : Nat} {S P1 P2 Q1 Q2 : Fin m → Bool}
    (hP : IsBipartition S P1 P2) (hQ : IsBipartition S Q1 Q2) (x y : Fin m)
    (hpos : blockSurplus (P1 x || P1 y) (P2 x || P2 y) (Q1 x || Q1 y) (Q2 x || Q2 y) ≥ 1) :
    S x = true ∧ S y = true := by
  constructor
  · cases hx : S x
    · have hz := pair_surplus_zero_of_missing hP hQ x y (Or.inl hx); omega
    · rfl
  · cases hy : S y
    · have hz := pair_surplus_zero_of_missing hP hQ x y (Or.inr hy); omega
    · rfl

/-- Helper: `countP` over a list as a sum of `b2i`. -/
private def sumB2i {α : Type} (f : α → Bool) : List α → Int
  | [] => 0
  | a :: l => b2i (f a) + sumB2i f l

private theorem countP_eq_sumB2i {α : Type} (f : α → Bool) (l : List α) :
    (l.countP f : Int) = sumB2i f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, sumB2i]
    cases f a <;> simp [b2i] <;> omega

/-- General blockwise sum of `blockSurplus`. -/
private def sumBlockSurplus {α : Type} (p1 p2 q1 q2 : α → Bool) : List α → Int
  | [] => 0
  | a :: l => blockSurplus (p1 a) (p2 a) (q1 a) (q2 a) + sumBlockSurplus p1 p2 q1 q2 l

private theorem sumBlockSurplus_eq {α : Type} (p1 p2 q1 q2 : α → Bool) (l : List α) :
    sumBlockSurplus p1 p2 q1 q2 l =
    sumB2i q1 l + sumB2i q2 l - sumB2i p1 l - sumB2i p2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumBlockSurplus, sumB2i, blockSurplus]
    omega

/-- `totalSurplus` decomposes as the sum of `blockSurplus` over all blocks. -/
theorem totalSurplus_eq_sum {m k : Nat} (π : Fin m → Fin k)
    (P1 P2 Q1 Q2 : Fin m → Bool) :
    totalSurplus π P1 P2 Q1 Q2 =
    sumBlockSurplus (hitsBlock π P1) (hitsBlock π P2)
      (hitsBlock π Q1) (hitsBlock π Q2) (List.finRange k) := by
  unfold totalSurplus rank
  rw [countP_eq_sumB2i, countP_eq_sumB2i, countP_eq_sumB2i, countP_eq_sumB2i,
      sumBlockSurplus_eq]

/-- General characterization of `hitsBlock` for a 1-element block `{x}`. -/
theorem hitsBlock_eq_of_one {m k : Nat} (π : Fin m → Fin k) (b : Fin k) (x : Fin m)
    (hx : π x = b) (honly : ∀ g : Fin m, π g = b → g = x) (X : Fin m → Bool) :
    hitsBlock π X b = X x := by
  unfold hitsBlock
  cases hXx : X x
  · rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨g, _, hg⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hg
    have hgeq := honly g hg.2
    rw [hgeq, hXx] at hg
    exact Bool.noConfusion hg.1
  · rw [List.any_eq_true]
    exact ⟨x, List.mem_finRange x, by simp [hXx, hx]⟩

/-- General characterization of `hitsBlock` for a 2-element block `{x, y}`. -/
theorem hitsBlock_eq_or_of_two {m k : Nat} (π : Fin m → Fin k) (b : Fin k) (x y : Fin m)
    (hx : π x = b) (hy : π y = b) (honly : ∀ g : Fin m, π g = b → g = x ∨ g = y)
    (X : Fin m → Bool) :
    hitsBlock π X b = (X x || X y) := by
  unfold hitsBlock
  cases hXx : X x <;> cases hXy : X y
  · rw [Bool.false_or, Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨g, _, hg⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hg
    rcases honly g hg.2 with rfl | rfl
    · rw [hXx] at hg; exact Bool.noConfusion hg.1
    · rw [hXy] at hg; exact Bool.noConfusion hg.1
  · rw [Bool.false_or, List.any_eq_true]
    exact ⟨y, List.mem_finRange y, by simp [hXy, hy]⟩
  · rw [Bool.true_or, List.any_eq_true]
    exact ⟨x, List.mem_finRange x, by simp [hXx, hx]⟩
  · rw [Bool.true_or, List.any_eq_true]
    exact ⟨x, List.mem_finRange x, by simp [hXx, hx]⟩

/-- A block `b` of `π` is a singleton if at most one element of `Fin m` maps to `b`. -/
def IsSingletonBlock {m k : Nat} (π : Fin m → Fin k) (b : Fin k) : Prop :=
  ∀ x y : Fin m, π x = b → π y = b → x = y

/-- Any singleton block has `blockSurplus = 0`. -/
theorem singletonBlock_surplus_zero {m k : Nat} (π : Fin m → Fin k)
    {S P1 P2 Q1 Q2 : Fin m → Bool}
    (hP : IsBipartition S P1 P2) (hQ : IsBipartition S Q1 Q2)
    (b : Fin k) (hsing : IsSingletonBlock π b) :
    blockSurplus (hitsBlock π P1 b) (hitsBlock π P2 b)
      (hitsBlock π Q1 b) (hitsBlock π Q2 b) = 0 := by
  by_cases hex : ∃ g : Fin m, π g = b
  · rcases hex with ⟨g, hg⟩
    have honly : ∀ x : Fin m, π x = b → x = g := fun x hx => hsing x g hx hg
    rw [hitsBlock_eq_of_one π b g hg honly P1,
        hitsBlock_eq_of_one π b g hg honly P2,
        hitsBlock_eq_of_one π b g hg honly Q1,
        hitsBlock_eq_of_one π b g hg honly Q2]
    exact singleton_surplus_zero hP hQ g
  · have hhit : ∀ (X : Fin m → Bool), hitsBlock π X b = false := by
      intro X
      unfold hitsBlock
      rw [Bool.eq_false_iff]
      intro hany
      rw [List.any_eq_true] at hany
      rcases hany with ⟨x, _, hx⟩
      rw [Bool.and_eq_true, beq_iff_eq] at hx
      exact hex ⟨x, hx.2⟩
    rw [hhit P1, hhit P2, hhit Q1, hhit Q2]
    rfl

/-- Number of non-singleton blocks in a list of blocks. -/
def nonSingletonCount {m k : Nat} (π : Fin m → Fin k) : List (Fin k) → Nat
  | [] => 0
  | b :: bs =>
    (if (List.finRange m).countP (fun g => π g == b) ≥ 2 then 1 else 0) +
    nonSingletonCount π bs

private theorem countP_lt_two_implies_singleton {m k : Nat} (π : Fin m → Fin k) (b : Fin k)
    (hlt : ¬ ((List.finRange m).countP (fun g => π g == b) ≥ 2)) :
    IsSingletonBlock π b := by
  intro x y hx hy
  exact Classical.byContradiction fun hne => by
    have hge : (List.finRange m).countP (fun g => π g == b) ≥ 2 := by
      have hmemx : x ∈ (List.finRange m).filter (fun g => π g == b) := by
        rw [List.mem_filter]; exact ⟨List.mem_finRange x, by simp [hx]⟩
      have hmemy : y ∈ (List.finRange m).filter (fun g => π g == b) := by
        rw [List.mem_filter]; exact ⟨List.mem_finRange y, by simp [hy]⟩
      rw [List.countP_eq_length_filter]
      cases hf : (List.finRange m).filter (fun g => π g == b) with
      | nil => rw [hf] at hmemx; simp at hmemx
      | cons a l =>
        cases l with
        | nil =>
          rw [hf] at hmemx hmemy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemx hmemy
          exact False.elim (hne (hmemx.trans hmemy.symm))
        | cons c cs => simp
    exact hlt hge

private theorem sumBlockSurplus_le_nonSingletonCount {m k : Nat} (π : Fin m → Fin k)
    {S P1 P2 Q1 Q2 : Fin m → Bool}
    (hP : IsBipartition S P1 P2) (hQ : IsBipartition S Q1 Q2) (l : List (Fin k)) :
    sumBlockSurplus (hitsBlock π P1) (hitsBlock π P2)
      (hitsBlock π Q1) (hitsBlock π Q2) l ≤ (nonSingletonCount π l : Int) := by
  induction l with
  | nil => simp [sumBlockSurplus, nonSingletonCount]
  | cons b bs ih =>
    simp only [sumBlockSurplus, nonSingletonCount]
    by_cases hge : (List.finRange m).countP (fun g => π g == b) ≥ 2
    · have hle : blockSurplus (hitsBlock π P1 b) (hitsBlock π P2 b)
          (hitsBlock π Q1 b) (hitsBlock π Q2 b) ≤ 1 := by
        apply blockSurplus_le_one
        rw [hitsBlock_or_eq π hP b, hitsBlock_or_eq π hQ b]
      simp only [hge, ↓reduceIte]
      omega
    · have hsing := countP_lt_two_implies_singleton π b hge
      have hz := singletonBlock_surplus_zero π hP hQ b hsing
      simp only [hge, ↓reduceIte]
      omega

/-- Necessary condition: any incompatible pair `(π₁, π₂)` must have at least two
    non-singleton blocks in `π₁` and at least two non-singleton blocks in `π₂`. -/
theorem incompat_requires_two_nonsingletons {m k₁ k₂ : Nat}
    {π₁ : Fin m → Fin k₁} {π₂ : Fin m → Fin k₂}
    {S P1 P2 Q1 Q2 : Fin m → Bool}
    (h : IsIncompatibleWitness π₁ π₂ S P1 P2 Q1 Q2) :
    nonSingletonCount π₁ (List.finRange k₁) ≥ 2 ∧
    nonSingletonCount π₂ (List.finRange k₂) ≥ 2 := by
  have ⟨hs1, hs2⟩ := incompat_implies_surplus_ge_two h
  rcases h with ⟨hP, hQ, _, _⟩
  rw [totalSurplus_eq_sum] at hs1 hs2
  have hb1 := sumBlockSurplus_le_nonSingletonCount π₁ hP hQ (List.finRange k₁)
  have hb2 := sumBlockSurplus_le_nonSingletonCount π₂ hQ hP (List.finRange k₂)
  omega

/-! ## 3. The 12-Good Counterexample (Symmetric: 2 Double-Edges + 4 V2-Cherries) -/

/-- Partition `π₁` on 12 goods: `{0,1}, {2,3}, {4}, {5}, {6}, {7}, {8}, {9}, {10}, {11}`. -/
def pi1_12 (g : Fin 12) : Fin 10 :=
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨3, by decide⟩
  | 6 => ⟨4, by decide⟩
  | 7 => ⟨5, by decide⟩
  | 8 => ⟨6, by decide⟩
  | 9 => ⟨7, by decide⟩
  | 10 => ⟨8, by decide⟩
  | _ => ⟨9, by decide⟩

/-- Partition `π₂` on 12 goods: `{0,1}, {2,3}, {4,5}, {6,7}, {8,9}, {10,11}`. -/
def pi2_12 (g : Fin 12) : Fin 6 :=
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨2, by decide⟩
  | 6 => ⟨3, by decide⟩
  | 7 => ⟨3, by decide⟩
  | 8 => ⟨4, by decide⟩
  | 9 => ⟨4, by decide⟩
  | _ => ⟨5, by decide⟩

/-- Full 12-good subset `S = M`. -/
def S_12 : Fin 12 → Bool := fun _ => true

/-- `P1 = {0, 1, 4, 6, 8, 10}`. -/
def P1_12 (g : Fin 12) : Bool :=
  g.val == 0 || g.val == 1 || g.val == 4 || g.val == 6 || g.val == 8 || g.val == 10

/-- `P2 = {2, 3, 5, 7, 9, 11}`. -/
def P2_12 (g : Fin 12) : Bool := !P1_12 g

/-- `Q1 = {0, 2, 4, 5, 6, 7}`. -/
def Q1_12 (g : Fin 12) : Bool :=
  g.val == 0 || g.val == 2 || g.val == 4 || g.val == 5 || g.val == 6 || g.val == 7

/-- `Q2 = {1, 3, 8, 9, 10, 11}`. -/
def Q2_12 (g : Fin 12) : Bool := !Q1_12 g

/-- Exact rank values of the 12-good incompatibility witness. -/
theorem witness12_ranks :
    rank pi1_12 P1_12 = 5 ∧ rank pi1_12 P2_12 = 5 ∧
    rank pi1_12 Q1_12 = 6 ∧ rank pi1_12 Q2_12 = 6 ∧
    rank pi2_12 Q1_12 = 4 ∧ rank pi2_12 Q2_12 = 4 ∧
    rank pi2_12 P1_12 = 5 ∧ rank pi2_12 P2_12 = 5 := by
  decide

/-- The 12-good instance `(pi1_12, pi2_12)` is incompatible on `M`. -/
theorem witness12_incompatible :
    IsIncompatibleWitness pi1_12 pi2_12 S_12 P1_12 P2_12 Q1_12 Q2_12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsBipartition; decide
  · unfold IsBipartition; decide
  · decide
  · decide

theorem witness12_not_compatible : ¬ Compatible pi1_12 pi2_12 :=
  fun hc => hc S_12 P1_12 P2_12 Q1_12 Q2_12 witness12_incompatible

/-- Helper lemmas expanding `hitsBlock` for each block of `pi1_12` and `pi2_12`. -/
private theorem hits_pi1_12_0 (X : Fin 12 → Bool) :
    hitsBlock pi1_12 X ⟨0, by decide⟩ = (X ⟨0, by decide⟩ || X ⟨1, by decide⟩) :=
  hitsBlock_eq_or_of_two pi1_12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) (by decide) (by decide) X

private theorem hits_pi1_12_1 (X : Fin 12 → Bool) :
    hitsBlock pi1_12 X ⟨1, by decide⟩ = (X ⟨2, by decide⟩ || X ⟨3, by decide⟩) :=
  hitsBlock_eq_or_of_two pi1_12 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide) X

private theorem hits_pi1_12_sing (X : Fin 12 → Bool) :
    hitsBlock pi1_12 X ⟨2, by decide⟩ = X ⟨4, by decide⟩ ∧
    hitsBlock pi1_12 X ⟨3, by decide⟩ = X ⟨5, by decide⟩ ∧
    hitsBlock pi1_12 X ⟨4, by decide⟩ = X ⟨6, by decide⟩ ∧
    hitsBlock pi1_12 X ⟨5, by decide⟩ = X ⟨7, by decide⟩ ∧
    hitsBlock pi1_12 X ⟨6, by decide⟩ = X ⟨8, by decide⟩ ∧
    hitsBlock pi1_12 X ⟨7, by decide⟩ = X ⟨9, by decide⟩ ∧
    hitsBlock pi1_12 X ⟨8, by decide⟩ = X ⟨10, by decide⟩ ∧
    hitsBlock pi1_12 X ⟨9, by decide⟩ = X ⟨11, by decide⟩ :=
  ⟨hitsBlock_eq_of_one pi1_12 ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide) X,
   hitsBlock_eq_of_one pi1_12 ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide) (by decide) X,
   hitsBlock_eq_of_one pi1_12 ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide) (by decide) X,
   hitsBlock_eq_of_one pi1_12 ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide) (by decide) X,
   hitsBlock_eq_of_one pi1_12 ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide) (by decide) X,
   hitsBlock_eq_of_one pi1_12 ⟨7, by decide⟩ ⟨9, by decide⟩ (by decide) (by decide) X,
   hitsBlock_eq_of_one pi1_12 ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide) (by decide) X,
   hitsBlock_eq_of_one pi1_12 ⟨9, by decide⟩ ⟨11, by decide⟩ (by decide) (by decide) X⟩

private theorem hits_pi2_12_all (X : Fin 12 → Bool) :
    hitsBlock pi2_12 X ⟨0, by decide⟩ = (X ⟨0, by decide⟩ || X ⟨1, by decide⟩) ∧
    hitsBlock pi2_12 X ⟨1, by decide⟩ = (X ⟨2, by decide⟩ || X ⟨3, by decide⟩) ∧
    hitsBlock pi2_12 X ⟨2, by decide⟩ = (X ⟨4, by decide⟩ || X ⟨5, by decide⟩) ∧
    hitsBlock pi2_12 X ⟨3, by decide⟩ = (X ⟨6, by decide⟩ || X ⟨7, by decide⟩) ∧
    hitsBlock pi2_12 X ⟨4, by decide⟩ = (X ⟨8, by decide⟩ || X ⟨9, by decide⟩) ∧
    hitsBlock pi2_12 X ⟨5, by decide⟩ = (X ⟨10, by decide⟩ || X ⟨11, by decide⟩) :=
  ⟨hitsBlock_eq_or_of_two pi2_12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) X,
   hitsBlock_eq_or_of_two pi2_12 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) X,
   hitsBlock_eq_or_of_two pi2_12 ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide) (by decide) (by decide) X,
   hitsBlock_eq_or_of_two pi2_12 ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide) (by decide) (by decide) X,
   hitsBlock_eq_or_of_two pi2_12 ⟨4, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide) (by decide) (by decide) X,
   hitsBlock_eq_or_of_two pi2_12 ⟨5, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide) (by decide) (by decide) X⟩

private theorem finRange_10_eq :
    List.finRange 10 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
     ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩] := by
  decide

private theorem finRange_6_eq :
    List.finRange 6 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by
  decide

private theorem finRange_12_eq :
    List.finRange 12 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
     ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] := by
  decide

/-- Exact componentwise decomposition of `totalSurplus pi1_12`. -/
theorem totalSurplus_pi1_12 {S P1 P2 Q1 Q2 : Fin 12 → Bool}
    (hP : IsBipartition S P1 P2) (hQ : IsBipartition S Q1 Q2) :
    totalSurplus pi1_12 P1 P2 Q1 Q2 =
    blockSurplus (P1 ⟨0, by decide⟩ || P1 ⟨1, by decide⟩)
      (P2 ⟨0, by decide⟩ || P2 ⟨1, by decide⟩)
      (Q1 ⟨0, by decide⟩ || Q1 ⟨1, by decide⟩)
      (Q2 ⟨0, by decide⟩ || Q2 ⟨1, by decide⟩) +
    blockSurplus (P1 ⟨2, by decide⟩ || P1 ⟨3, by decide⟩)
      (P2 ⟨2, by decide⟩ || P2 ⟨3, by decide⟩)
      (Q1 ⟨2, by decide⟩ || Q1 ⟨3, by decide⟩)
      (Q2 ⟨2, by decide⟩ || Q2 ⟨3, by decide⟩) := by
  rw [totalSurplus_eq_sum, finRange_10_eq]
  simp only [sumBlockSurplus]
  have hp1 := hits_pi1_12_sing P1
  have hp2 := hits_pi1_12_sing P2
  have hq1 := hits_pi1_12_sing Q1
  have hq2 := hits_pi1_12_sing Q2
  rw [hits_pi1_12_0, hits_pi1_12_0, hits_pi1_12_0, hits_pi1_12_0,
      hits_pi1_12_1, hits_pi1_12_1, hits_pi1_12_1, hits_pi1_12_1,
      hp1.1, hp2.1, hq1.1, hq2.1,
      hp1.2.1, hp2.2.1, hq1.2.1, hq2.2.1,
      hp1.2.2.1, hp2.2.2.1, hq1.2.2.1, hq2.2.2.1,
      hp1.2.2.2.1, hp2.2.2.2.1, hq1.2.2.2.1, hq2.2.2.2.1,
      hp1.2.2.2.2.1, hp2.2.2.2.2.1, hq1.2.2.2.2.1, hq2.2.2.2.2.1,
      hp1.2.2.2.2.2.1, hp2.2.2.2.2.2.1, hq1.2.2.2.2.2.1, hq2.2.2.2.2.2.1,
      hp1.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.1, hq1.2.2.2.2.2.2.1, hq2.2.2.2.2.2.2.1,
      hp1.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2, hq1.2.2.2.2.2.2.2, hq2.2.2.2.2.2.2.2]
  have z4 := singleton_surplus_zero hP hQ ⟨4, by decide⟩
  have z5 := singleton_surplus_zero hP hQ ⟨5, by decide⟩
  have z6 := singleton_surplus_zero hP hQ ⟨6, by decide⟩
  have z7 := singleton_surplus_zero hP hQ ⟨7, by decide⟩
  have z8 := singleton_surplus_zero hP hQ ⟨8, by decide⟩
  have z9 := singleton_surplus_zero hP hQ ⟨9, by decide⟩
  have z10 := singleton_surplus_zero hP hQ ⟨10, by decide⟩
  have z11 := singleton_surplus_zero hP hQ ⟨11, by decide⟩
  omega

/-- Exact componentwise decomposition of `totalSurplus pi2_12 Q1 Q2 P1 P2`. -/
theorem totalSurplus_pi2_12 {P1 P2 Q1 Q2 : Fin 12 → Bool} :
    totalSurplus pi2_12 Q1 Q2 P1 P2 =
    (- blockSurplus (P1 ⟨0, by decide⟩ || P1 ⟨1, by decide⟩)
        (P2 ⟨0, by decide⟩ || P2 ⟨1, by decide⟩)
        (Q1 ⟨0, by decide⟩ || Q1 ⟨1, by decide⟩)
        (Q2 ⟨0, by decide⟩ || Q2 ⟨1, by decide⟩)) +
    (- blockSurplus (P1 ⟨2, by decide⟩ || P1 ⟨3, by decide⟩)
        (P2 ⟨2, by decide⟩ || P2 ⟨3, by decide⟩)
        (Q1 ⟨2, by decide⟩ || Q1 ⟨3, by decide⟩)
        (Q2 ⟨2, by decide⟩ || Q2 ⟨3, by decide⟩)) +
    blockSurplus (Q1 ⟨4, by decide⟩ || Q1 ⟨5, by decide⟩)
      (Q2 ⟨4, by decide⟩ || Q2 ⟨5, by decide⟩)
      (P1 ⟨4, by decide⟩ || P1 ⟨5, by decide⟩)
      (P2 ⟨4, by decide⟩ || P2 ⟨5, by decide⟩) +
    blockSurplus (Q1 ⟨6, by decide⟩ || Q1 ⟨7, by decide⟩)
      (Q2 ⟨6, by decide⟩ || Q2 ⟨7, by decide⟩)
      (P1 ⟨6, by decide⟩ || P1 ⟨7, by decide⟩)
      (P2 ⟨6, by decide⟩ || P2 ⟨7, by decide⟩) +
    blockSurplus (Q1 ⟨8, by decide⟩ || Q1 ⟨9, by decide⟩)
      (Q2 ⟨8, by decide⟩ || Q2 ⟨9, by decide⟩)
      (P1 ⟨8, by decide⟩ || P1 ⟨9, by decide⟩)
      (P2 ⟨8, by decide⟩ || P2 ⟨9, by decide⟩) +
    blockSurplus (Q1 ⟨10, by decide⟩ || Q1 ⟨11, by decide⟩)
      (Q2 ⟨10, by decide⟩ || Q2 ⟨11, by decide⟩)
      (P1 ⟨10, by decide⟩ || P1 ⟨11, by decide⟩)
      (P2 ⟨10, by decide⟩ || P2 ⟨11, by decide⟩) := by
  rw [totalSurplus_eq_sum, finRange_6_eq]
  simp only [sumBlockSurplus]
  have hp1 := hits_pi2_12_all P1
  have hp2 := hits_pi2_12_all P2
  have hq1 := hits_pi2_12_all Q1
  have hq2 := hits_pi2_12_all Q2
  rw [hp1.1, hp2.1, hq1.1, hq2.1,
      hp1.2.1, hp2.2.1, hq1.2.1, hq2.2.1,
      hp1.2.2.1, hp2.2.2.1, hq1.2.2.1, hq2.2.2.1,
      hp1.2.2.2.1, hp2.2.2.2.1, hq1.2.2.2.1, hq2.2.2.2.1,
      hp1.2.2.2.2.1, hp2.2.2.2.2.1, hq1.2.2.2.2.1, hq2.2.2.2.2.1,
      hp1.2.2.2.2.2, hp2.2.2.2.2.2, hq1.2.2.2.2.2, hq2.2.2.2.2.2]
  have hs0 := blockSurplus_symm
    (P1 ⟨0, by decide⟩ || P1 ⟨1, by decide⟩)
    (P2 ⟨0, by decide⟩ || P2 ⟨1, by decide⟩)
    (Q1 ⟨0, by decide⟩ || Q1 ⟨1, by decide⟩)
    (Q2 ⟨0, by decide⟩ || Q2 ⟨1, by decide⟩)
  have hs1 := blockSurplus_symm
    (P1 ⟨2, by decide⟩ || P1 ⟨3, by decide⟩)
    (P2 ⟨2, by decide⟩ || P2 ⟨3, by decide⟩)
    (Q1 ⟨2, by decide⟩ || Q1 ⟨3, by decide⟩)
    (Q2 ⟨2, by decide⟩ || Q2 ⟨3, by decide⟩)
  omega

/-- Every incompatibility witness for `(pi1_12, pi2_12)` must use ALL 12 goods. -/
theorem witness12_must_use_all_goods {S P1 P2 Q1 Q2 : Fin 12 → Bool}
    (h : IsIncompatibleWitness pi1_12 pi2_12 S P1 P2 Q1 Q2) :
    ∀ g : Fin 12, S g = true := by
  have ⟨hs1, hs2⟩ := incompat_implies_surplus_ge_two h
  rcases h with ⟨hP, hQ, _, _⟩
  rw [totalSurplus_pi1_12 hP hQ] at hs1
  rw [totalSurplus_pi2_12] at hs2
  have hd0 := pair_surplus_le_one hP hQ ⟨0, by decide⟩ ⟨1, by decide⟩
  have hd1 := pair_surplus_le_one hP hQ ⟨2, by decide⟩ ⟨3, by decide⟩
  have he2 := pair_surplus_le_one hQ hP ⟨4, by decide⟩ ⟨5, by decide⟩
  have he3 := pair_surplus_le_one hQ hP ⟨6, by decide⟩ ⟨7, by decide⟩
  have he4 := pair_surplus_le_one hQ hP ⟨8, by decide⟩ ⟨9, by decide⟩
  have he5 := pair_surplus_le_one hQ hP ⟨10, by decide⟩ ⟨11, by decide⟩
  have h01 := pair_surplus_pos_implies_both_in hP hQ ⟨0, by decide⟩ ⟨1, by decide⟩ (by omega)
  have h23 := pair_surplus_pos_implies_both_in hP hQ ⟨2, by decide⟩ ⟨3, by decide⟩ (by omega)
  have h45 := pair_surplus_pos_implies_both_in hQ hP ⟨4, by decide⟩ ⟨5, by decide⟩ (by omega)
  have h67 := pair_surplus_pos_implies_both_in hQ hP ⟨6, by decide⟩ ⟨7, by decide⟩ (by omega)
  have h89 := pair_surplus_pos_implies_both_in hQ hP ⟨8, by decide⟩ ⟨9, by decide⟩ (by omega)
  have h1011 := pair_surplus_pos_implies_both_in hQ hP ⟨10, by decide⟩ ⟨11, by decide⟩ (by omega)
  intro ⟨g, hg⟩
  match g, hg with
  | 0, _ => exact h01.1
  | 1, _ => exact h01.2
  | 2, _ => exact h23.1
  | 3, _ => exact h23.2
  | 4, _ => exact h45.1
  | 5, _ => exact h45.2
  | 6, _ => exact h67.1
  | 7, _ => exact h67.2
  | 8, _ => exact h89.1
  | 9, _ => exact h89.2
  | 10, _ => exact h1011.1
  | 11, _ => exact h1011.2

private theorem card_all_true_12 {S : Fin 12 → Bool} (hall : ∀ g : Fin 12, S g = true) :
    card S = 12 := by
  unfold card
  rw [finRange_12_eq]
  simp only [List.countP_cons, List.countP_nil, hall]
  decide

/-- Every proper subset `T` of `Fin 12` (i.e. `card T ≤ 11`) is compatible for `(pi1_12, pi2_12)`. -/
theorem witness12_proper_subset_compatible :
    CompatibleOnSubsetsLe pi1_12 pi2_12 11 := by
  intro T hT S P1 P2 Q1 Q2 hsub hw
  have hallS := witness12_must_use_all_goods hw
  have hallT : ∀ g : Fin 12, T g = true := fun g => hsub g (hallS g)
  have hcard : card T = 12 := card_all_true_12 hallT
  omega

/-- Corollary: `(pi1_12, pi2_12)` is compatible on every subset of at most 10 goods. -/
theorem witness12_compatible_on_le_10 :
    CompatibleOnSubsetsLe pi1_12 pi2_12 10 := by
  intro T hT
  exact witness12_proper_subset_compatible T (by omega)

/-- MAIN THEOREM: Refutation of the proposed strengthening (the ten-good universal bound).
    There exists a finite ground set (`m = 12`) and partition-matroid rank valuations
    `(pi1_12, pi2_12)` that are compatible on every subset of at most 10 (in fact, at most 11)
    goods, yet are incompatible on the full ground set. -/
theorem refutation_ten_good_conjecture :
    ¬ (∀ (m k₁ k₂ : Nat) (π₁ : Fin m → Fin k₁) (π₂ : Fin m → Fin k₂),
        CompatibleOnSubsetsLe π₁ π₂ 10 → Compatible π₁ π₂) := by
  intro hconj
  exact witness12_not_compatible (hconj 12 10 6 pi1_12 pi2_12 witness12_compatible_on_le_10)

/-- Strengthened refutation: even 11 goods do not suffice as a universal bound. -/
theorem refutation_eleven_good_bound :
    ¬ (∀ (m k₁ k₂ : Nat) (π₁ : Fin m → Fin k₁) (π₂ : Fin m → Fin k₂),
        CompatibleOnSubsetsLe π₁ π₂ 11 → Compatible π₁ π₂) := by
  intro hconj
  exact witness12_not_compatible (hconj 12 10 6 pi1_12 pi2_12 witness12_proper_subset_compatible)

/-! ## 4. Spectrum of Smaller Minimal Incompatible Witnesses (Sizes 4, 6, 8) -/

/-- 4-good minimal incompatible pair (`C_4`): `π₁ = {{0,1},{2,3}}`, `π₂ = {{0,2},{1,3}}`. -/
def pi1_4 (g : Fin 4) : Fin 2 := if g.val < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩
def pi2_4 (g : Fin 4) : Fin 2 := if g.val % 2 == 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩

theorem witness4_incompatible :
    IsIncompatibleWitness pi1_4 pi2_4
      (fun _ => true)
      (fun g => g.val < 2) (fun g => !(g.val < 2))
      (fun g => g.val % 2 == 0) (fun g => !(g.val % 2 == 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsBipartition; decide
  · unfold IsBipartition; decide
  · decide
  · decide

/-- 6-good minimal incompatible pair (`P_6`): path of 6 edges. -/
def pi1_6 (g : Fin 6) : Fin 3 := ⟨g.val / 2, by omega⟩
def pi2_6 (g : Fin 6) : Fin 4 := ⟨(g.val + 1) / 2, by omega⟩

def P1_6 (g : Fin 6) : Bool := g.val == 0 || g.val == 1 || g.val == 3
def P2_6 (g : Fin 6) : Bool := !P1_6 g
def Q1_6 (g : Fin 6) : Bool := g.val == 0 || g.val == 3 || g.val == 4
def Q2_6 (g : Fin 6) : Bool := !Q1_6 g

theorem witness6_incompatible :
    IsIncompatibleWitness pi1_6 pi2_6 (fun _ => true) P1_6 P2_6 Q1_6 Q2_6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsBipartition; decide
  · unfold IsBipartition; decide
  · decide
  · decide

/-- 8-good minimal incompatible pair (four disjoint cherries: 2 V1-cherries + 2 V2-cherries). -/
def pi1_8 (g : Fin 8) : Fin 6 :=
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨3, by decide⟩
  | 6 => ⟨4, by decide⟩
  | _ => ⟨5, by decide⟩

def pi2_8 (g : Fin 8) : Fin 6 :=
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨5, by decide⟩
  | _ => ⟨5, by decide⟩

def P1_8 (g : Fin 8) : Bool := g.val == 0 || g.val == 1 || g.val == 4 || g.val == 6
def P2_8 (g : Fin 8) : Bool := !P1_8 g
def Q1_8 (g : Fin 8) : Bool := g.val == 0 || g.val == 2 || g.val == 4 || g.val == 5
def Q2_8 (g : Fin 8) : Bool := !Q1_8 g

theorem witness8_incompatible :
    IsIncompatibleWitness pi1_8 pi2_8 (fun _ => true) P1_8 P2_8 Q1_8 Q2_8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsBipartition; decide
  · unfold IsBipartition; decide
  · decide
  · decide

/-! ## 5. Second Structurally Distinct 12-Good Counterexample (1 Double-Edge + 1 V1-Cherry + 4 V2-Cherries) -/

/-- Partition `π₁` of the asymmetric 12-good counterexample:
    `{0,1}` (double-edge), `{2,3}` (V1-cherry), and 8 singletons `{4}, ..., {11}`. -/
def pi1_12b : Fin 12 → Fin 10 := pi1_12

/-- Partition `π₂` of the asymmetric 12-good counterexample:
    `{0,1}` (double-edge), `{2}`, `{3}` (singletons), `{4,5}, {6,7}, {8,9}, {10,11}` (4 V2-cherries). -/
def pi2_12b (g : Fin 12) : Fin 7 :=
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨3, by decide⟩
  | 6 => ⟨4, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨5, by decide⟩
  | 9 => ⟨5, by decide⟩
  | _ => ⟨6, by decide⟩

/-- The asymmetric 12-good instance `(pi1_12b, pi2_12b)` is also incompatible on `M`. -/
theorem witness12b_incompatible :
    IsIncompatibleWitness pi1_12b pi2_12b S_12 P1_12 P2_12 Q1_12 Q2_12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsBipartition; decide
  · unfold IsBipartition; decide
  · decide
  · decide

end PartitionMatroidCompat
