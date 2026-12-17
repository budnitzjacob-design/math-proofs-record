/-!
# Refutation of Both Parts of Kurz's Bounded-Confidence Cluster-Pattern Conjecture
# (Sascha Kurz, "Equivalent bounded confidence processes", arXiv:2512.18016v2, Conjecture 1)

Zero-dependency Lean 4.36.0 formalization.
Uses only core Lean axioms: `[propext, Classical.choice, Quot.sound]`.
Zero `sorry`, zero `native_decide`.
-/

namespace BCClusterPatterns

/-! ## 1. Exact Rational Arithmetic (`Q`) with GCD Reduction -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

def qEq (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)

def qLe (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

def qLt (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def qReduce (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  let g := Nat.gcd n.natAbs d
  if hg : 0 < g then
    { num := n / Int.ofNat g
      den := d / g
      den_pos := by
        have hle : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right n.natAbs d)
        exact Nat.div_pos hle hg }
  else
    { num := n, den := d, den_pos := hd }

def qAdd (a b : Q) : Q :=
  qReduce (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

def qMulNat (a : Q) (w : Nat) : Q :=
  qReduce (a.num * Int.ofNat w) a.den a.den_pos

def qDivNat (a : Q) (w : Nat) (hw : 0 < w) : Q :=
  qReduce a.num (a.den * w) (Nat.mul_pos a.den_pos hw)

def qZero : Q := ⟨0, 1, by omega⟩

def qOfIntDen (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  qReduce n d hd

/-- Exact check `|a - b| ≤ 1` via cross-multiplication. -/
def qDistLeOne (a b : Q) : Bool :=
  let lhs : Int := a.num * Int.ofNat b.den - b.num * Int.ofNat a.den
  let rhs : Int := Int.ofNat (a.den * b.den)
  decide (-rhs ≤ lhs ∧ lhs ≤ rhs)

/-- Exact check `|a - b| < 1` (strictly inside open confidence interval). -/
def qDistLtOne (a b : Q) : Bool :=
  let lhs : Int := a.num * Int.ofNat b.den - b.num * Int.ofNat a.den
  let rhs : Int := Int.ofNat (a.den * b.den)
  decide (-rhs < lhs ∧ lhs < rhs)

/-- Exact check `|a - b| > 1` (strictly outside closed confidence interval). -/
def qDistGtOne (a b : Q) : Bool :=
  let lhs : Int := a.num * Int.ofNat b.den - b.num * Int.ofNat a.den
  let rhs : Int := Int.ofNat (a.den * b.den)
  decide (lhs < -rhs ∨ rhs < lhs)

/-- Exact check `|a - b| ≠ 1` (no boundary tie). -/
def qNoBoundaryTie (a b : Q) : Bool :=
  qDistLtOne a b || qDistGtOne a b

theorem qReduce_eq (n : Int) (d : Nat) (hd : 0 < d) :
    qEq (qReduce n d hd) ⟨n, d, hd⟩ = true := by
  unfold qReduce qEq
  rw [decide_eq_true_eq]
  have hg : 0 < Nat.gcd n.natAbs d := Nat.gcd_pos_of_pos_right n.natAbs hd
  simp only [hg, ↓reduceDIte]
  have hdvd_d : Nat.gcd n.natAbs d ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hdvd_n_abs : Nat.gcd n.natAbs d ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hdvd_n : Int.ofNat (Nat.gcd n.natAbs d) ∣ n := Int.ofNat_dvd_left.mpr hdvd_n_abs
  have h1 : Int.ofNat (Nat.gcd n.natAbs d) * (n / Int.ofNat (Nat.gcd n.natAbs d)) = n :=
    Int.mul_ediv_cancel' hdvd_n
  have h2 : Nat.gcd n.natAbs d * (d / Nat.gcd n.natAbs d) = d := Nat.mul_div_cancel' hdvd_d
  have h2_int : Int.ofNat (Nat.gcd n.natAbs d) * Int.ofNat (d / Nat.gcd n.natAbs d) = Int.ofNat d := by
    change Int.ofNat (Nat.gcd n.natAbs d * (d / Nat.gcd n.natAbs d)) = Int.ofNat d
    rw [h2]
  have hg_ne : Int.ofNat (Nat.gcd n.natAbs d) ≠ 0 := by intro h; injection h with h0; omega
  apply Int.eq_of_mul_eq_mul_left hg_ne
  grind

theorem qEq_refl (a : Q) : qEq a a = true := by
  unfold qEq; rw [decide_eq_true_eq]

theorem qEq_symm {a b : Q} (h : qEq a b = true) : qEq b a = true := by
  unfold qEq at h ⊢
  rw [decide_eq_true_eq] at h ⊢
  exact h.symm

theorem qEq_trans {a b c : Q} (h1 : qEq a b = true) (h2 : qEq b c = true) :
    qEq a c = true := by
  unfold qEq at h1 h2 ⊢
  rw [decide_eq_true_eq] at h1 h2 ⊢
  have hb_ne : Int.ofNat b.den ≠ 0 := by have := b.den_pos; intro h; injection h with h0; omega
  apply Int.eq_of_mul_eq_mul_left hb_ne
  grind

theorem qDistLeOne_of_lt {a b : Q} (h : qDistLtOne a b = true) :
    qDistLeOne a b = true := by
  unfold qDistLtOne at h; unfold qDistLeOne
  rw [decide_eq_true_eq] at h ⊢
  omega

theorem qDistLeOne_iff_lt_of_noTie {a b : Q} (h : qNoBoundaryTie a b = true) :
    qDistLeOne a b = qDistLtOne a b := by
  unfold qNoBoundaryTie at h
  simp only [Bool.or_eq_true] at h
  rcases h with hlt | hgt
  · rw [hlt, qDistLeOne_of_lt hlt]
  · have h1 : qDistLtOne a b = false := by
      unfold qDistGtOne at hgt; unfold qDistLtOne
      rw [decide_eq_true_eq] at hgt; rw [decide_eq_false_iff_not]; omega
    have h2 : qDistLeOne a b = false := by
      unfold qDistGtOne at hgt; unfold qDistLeOne
      rw [decide_eq_true_eq] at hgt; rw [decide_eq_false_iff_not]; omega
    rw [h1, h2]

/-! ## 2. Weighted-Group and Expanded Individual-Agent 1D BC Dynamics -/

structure Group where
  pos : Q
  wt : Nat
  wt_pos : 0 < wt
  deriving Repr

def neighborSumWt (x : Q) (gs : List Group) : Q × Nat :=
  gs.foldl
    (fun (acc : Q × Nat) g =>
      if qDistLeOne x g.pos then
        (qAdd acc.1 (qMulNat g.pos g.wt), acc.2 + g.wt)
      else acc)
    (qZero, 0)

def bcStepGroup (gs : List Group) (g : Group) : Group :=
  let sw := neighborSumWt g.pos gs
  if hw : 0 < sw.2 then
    { pos := qDivNat sw.1 sw.2 hw, wt := g.wt, wt_pos := g.wt_pos }
  else g

def bcStep (gs : List Group) : List Group :=
  gs.map (bcStepGroup gs)

def bcIter : Nat → List Group → List Group
  | 0, gs => gs
  | k + 1, gs => bcIter k (bcStep gs)

def expandGroups (gs : List Group) : List Q :=
  gs.flatMap (fun g => List.replicate g.wt g.pos)

theorem expandGroups_length (gs : List Group) :
    (expandGroups gs).length = (gs.map (fun g => g.wt)).sum := by
  induction gs with
  | nil => rfl
  | cons g rest _ =>
    simp [expandGroups, List.length_replicate]

theorem qAdd_compat_left {a a' b : Q} (ha : qEq a a' = true) :
    qEq (qAdd a b) (qAdd a' b) = true := by
  have h1 := qReduce_eq (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)
  have h2 := qReduce_eq (a'.num * Int.ofNat b.den + b.num * Int.ofNat a'.den) (a'.den * b.den)
    (Nat.mul_pos a'.den_pos b.den_pos)
  have hmid : qEq ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
        Nat.mul_pos a.den_pos b.den_pos⟩
      ⟨a'.num * Int.ofNat b.den + b.num * Int.ofNat a'.den, a'.den * b.den,
        Nat.mul_pos a'.den_pos b.den_pos⟩ = true := by
    unfold qEq at ha ⊢
    rw [decide_eq_true_eq] at ha ⊢
    grind
  exact qEq_trans h1 (qEq_trans hmid (qEq_symm h2))

theorem qAdd_zero_mul (a b : Q) : qEq (qAdd a (qMulNat b 0)) a = true := by
  have h1 := qReduce_eq (b.num * Int.ofNat 0) b.den b.den_pos
  have hmul : qEq (qMulNat b 0) ⟨0, b.den, b.den_pos⟩ = true := by
    simpa [qMulNat] using h1
  have h2 := qReduce_eq (a.num * Int.ofNat (qMulNat b 0).den + (qMulNat b 0).num * Int.ofNat a.den)
    (a.den * (qMulNat b 0).den) (Nat.mul_pos a.den_pos (qMulNat b 0).den_pos)
  have hz : (qMulNat b 0).num = 0 := by
    unfold qEq at hmul; rw [decide_eq_true_eq] at hmul
    have hd : Int.ofNat b.den ≠ 0 := by have := b.den_pos; intro h; injection h with h0; omega
    have h0 : (qMulNat b 0).num * Int.ofNat b.den = 0 := by simpa using hmul
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hd
  have hmid : qEq ⟨a.num * Int.ofNat (qMulNat b 0).den + (qMulNat b 0).num * Int.ofNat a.den,
      a.den * (qMulNat b 0).den, Nat.mul_pos a.den_pos (qMulNat b 0).den_pos⟩ a = true := by
    unfold qEq; rw [decide_eq_true_eq, hz]
    grind
  exact qEq_trans h2 hmid

theorem qAdd_succ_mul (a b : Q) (k : Nat) :
    qEq (qAdd (qAdd a (qMulNat b k)) b) (qAdd a (qMulNat b (k + 1))) = true := by
  have hL : qEq (qAdd a (qMulNat b k))
      ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat k * Int.ofNat a.den,
        a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ = true := by
    have hmk : qEq (qMulNat b k) ⟨b.num * Int.ofNat k, b.den, b.den_pos⟩ = true := qReduce_eq (b.num * Int.ofNat k) b.den b.den_pos
    have hadd := qReduce_eq
      (a.num * Int.ofNat (qMulNat b k).den + (qMulNat b k).num * Int.ofNat a.den)
      (a.den * (qMulNat b k).den) (Nat.mul_pos a.den_pos (qMulNat b k).den_pos)
    refine qEq_trans hadd ?_
    unfold qEq at hmk ⊢
    rw [decide_eq_true_eq] at hmk ⊢
    grind
  have hR : qEq (qAdd a (qMulNat b (k + 1)))
      ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat (k + 1) * Int.ofNat a.den,
        a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ = true := by
    have hmk : qEq (qMulNat b (k + 1)) ⟨b.num * Int.ofNat (k + 1), b.den, b.den_pos⟩ = true := qReduce_eq (b.num * Int.ofNat (k + 1)) b.den b.den_pos
    have hadd := qReduce_eq
      (a.num * Int.ofNat (qMulNat b (k + 1)).den + (qMulNat b (k + 1)).num * Int.ofNat a.den)
      (a.den * (qMulNat b (k + 1)).den) (Nat.mul_pos a.den_pos (qMulNat b (k + 1)).den_pos)
    refine qEq_trans hadd ?_
    unfold qEq at hmk ⊢
    rw [decide_eq_true_eq] at hmk ⊢
    grind
  have hL2 := qAdd_compat_left (b := b) hL
  have hL3 := qReduce_eq
    ((a.num * Int.ofNat b.den + b.num * Int.ofNat k * Int.ofNat a.den) * Int.ofNat b.den +
      b.num * Int.ofNat (a.den * b.den))
    (a.den * b.den * b.den) (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) b.den_pos)
  refine qEq_trans hL2 (qEq_trans hL3 (qEq_trans ?_ (qEq_symm hR)))
  unfold qEq; rw [decide_eq_true_eq]
  grind

/-- **Group-Expansion Equivalence Theorem**:
Folding the individual-agent neighbor sum over `expandGroups gs` produces the exact same
rational sum (up to `qEq`) and exact same neighbor count as `neighborSumWt`. -/
theorem expandGroups_neighborSum_eq (x : Q) (gs : List Group) :
    ∀ (acc₁ acc₂ : Q) (c : Nat),
      qEq acc₁ acc₂ = true →
      let r₁ := (expandGroups gs).foldl
        (fun (acc : Q × Nat) y => if qDistLeOne x y then (qAdd acc.1 y, acc.2 + 1) else acc)
        (acc₁, c)
      let r₂ := gs.foldl
        (fun (acc : Q × Nat) g => if qDistLeOne x g.pos then (qAdd acc.1 (qMulNat g.pos g.wt), acc.2 + g.wt) else acc)
        (acc₂, c)
      qEq r₁.1 r₂.1 = true ∧ r₁.2 = r₂.2 := by
  induction gs with
  | nil =>
    intro acc₁ acc₂ c hacc
    exact ⟨hacc, rfl⟩
  | cons g rest ih =>
    intro acc₁ acc₂ c hacc
    simp only [expandGroups, List.flatMap_cons, List.foldl_append, List.foldl_cons]
    have hrep : ∀ (k : Nat) (a₁ a₂ : Q) (m : Nat), qEq a₁ a₂ = true →
        let s := (List.replicate k g.pos).foldl
          (fun (acc : Q × Nat) y => if qDistLeOne x y then (qAdd acc.1 y, acc.2 + 1) else acc)
          (a₁, m)
        if qDistLeOne x g.pos then
          qEq s.1 (qAdd a₂ (qMulNat g.pos k)) = true ∧ s.2 = m + k
        else
          qEq s.1 a₂ = true ∧ s.2 = m := by
      intro k
      induction k with
      | zero =>
        intro a₁ a₂ m ha
        simp only [List.replicate_zero, List.foldl_nil]
        cases hd : qDistLeOne x g.pos
        · exact ⟨ha, by simp⟩
        · exact ⟨qEq_trans ha (qEq_symm (qAdd_zero_mul a₂ g.pos)), by omega⟩
      | succ k ihk =>
        intro a₁ a₂ m ha
        simp only [List.replicate_succ, List.foldl_cons]
        cases hd : qDistLeOne x g.pos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsub := ihk a₁ a₂ m ha
          simpa [hd] using hsub
        · simp only [↓reduceIte]
          have hsub := ihk (qAdd a₁ g.pos) (qAdd a₂ g.pos) (m + 1) (qAdd_compat_left ha)
          simp only [hd, ↓reduceIte] at hsub
          refine ⟨qEq_trans hsub.1 ?_, by omega⟩
          have hcomm : qEq (qAdd (qAdd a₂ g.pos) (qMulNat g.pos k))
              (qAdd (qAdd a₂ (qMulNat g.pos k)) g.pos) = true := by
            have hL1 := qReduce_eq (a₂.num * Int.ofNat g.pos.den + g.pos.num * Int.ofNat a₂.den)
              (a₂.den * g.pos.den) (Nat.mul_pos a₂.den_pos g.pos.den_pos)
            have hL := qAdd_compat_left (b := qMulNat g.pos k) hL1
            have hL2 := qReduce_eq
              ((a₂.num * Int.ofNat g.pos.den + g.pos.num * Int.ofNat a₂.den) * Int.ofNat (qMulNat g.pos k).den +
                (qMulNat g.pos k).num * Int.ofNat (a₂.den * g.pos.den))
              (a₂.den * g.pos.den * (qMulNat g.pos k).den)
              (Nat.mul_pos (Nat.mul_pos a₂.den_pos g.pos.den_pos) (qMulNat g.pos k).den_pos)
            have hR1 := qReduce_eq
              (a₂.num * Int.ofNat (qMulNat g.pos k).den + (qMulNat g.pos k).num * Int.ofNat a₂.den)
              (a₂.den * (qMulNat g.pos k).den) (Nat.mul_pos a₂.den_pos (qMulNat g.pos k).den_pos)
            have hR := qAdd_compat_left (b := g.pos) hR1
            have hR2 := qReduce_eq
              ((a₂.num * Int.ofNat (qMulNat g.pos k).den + (qMulNat g.pos k).num * Int.ofNat a₂.den) * Int.ofNat g.pos.den +
                g.pos.num * Int.ofNat (a₂.den * (qMulNat g.pos k).den))
              (a₂.den * (qMulNat g.pos k).den * g.pos.den)
              (Nat.mul_pos (Nat.mul_pos a₂.den_pos (qMulNat g.pos k).den_pos) g.pos.den_pos)
            refine qEq_trans hL (qEq_trans hL2 (qEq_trans ?_ (qEq_trans (qEq_symm hR2) (qEq_symm hR))))
            unfold qEq; rw [decide_eq_true_eq]
            simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
            grind
          exact qEq_trans hcomm (qAdd_succ_mul a₂ g.pos k)
    have hstep := hrep g.wt acc₁ acc₂ c hacc
    generalize hs : (List.replicate g.wt g.pos).foldl
      (fun (acc : Q × Nat) y => if qDistLeOne x y then (qAdd acc.1 y, acc.2 + 1) else acc)
      (acc₁, c) = s at hstep ⊢
    rcases s with ⟨s1, s2⟩
    cases hd : qDistLeOne x g.pos
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      rcases hstep with ⟨h1, h2⟩
      subst h2
      exact ih s1 acc₂ s2 h1
    · simp only [hd, ↓reduceIte] at hstep ⊢
      rcases hstep with ⟨h1, h2⟩
      rw [h2]
      exact ih s1 (qAdd acc₂ (qMulNat g.pos g.wt)) (c + g.wt) h1

/-! ## 3. Connectivity, Boundary-Tie Freedom, Freezing, and Cluster Extraction -/

def isStrictlyConnected : List Group → Bool
  | [] => true
  | [_] => true
  | g₁ :: g₂ :: rest =>
    qLt g₁.pos g₂.pos && qDistLtOne g₁.pos g₂.pos && isStrictlyConnected (g₂ :: rest)

def allNoBoundaryTie (gs : List Group) : Bool :=
  gs.all (fun g₁ => gs.all (fun g₂ => qNoBoundaryTie g₁.pos g₂.pos))

def isFrozen (gs : List Group) : Bool :=
  (gs.zip (bcStep gs)).all (fun p => qEq p.1.pos p.2.pos)

def extractClustersAux : List Group → Q → Nat → List Nat
  | [], _, cur => [cur]
  | g :: rest, prevPos, cur =>
    if qEq g.pos prevPos then
      extractClustersAux rest prevPos (cur + g.wt)
    else
      cur :: extractClustersAux rest g.pos g.wt

def extractClusters : List Group → List Nat
  | [] => []
  | g :: rest => extractClustersAux rest g.pos g.wt

def distinctClustersSeparated : List Group → Bool
  | [] => true
  | [_] => true
  | g₁ :: g₂ :: rest =>
    (qEq g₁.pos g₂.pos || (qLt g₁.pos g₂.pos && qDistGtOne g₁.pos g₂.pos)) &&
    distinctClustersSeparated (g₂ :: rest)

def hasContiguousSublist (sub : List Nat) : List Nat → Bool
  | [] => sub.isEmpty
  | x :: xs => (x :: xs).take sub.length == sub || hasContiguousSublist sub xs

/-! ## 4. Witness A: Refutation of Forbidden `(1, 1, 1, 1)` (12 Groups, N = 1,064 Agents) -/

def mkG (n : Int) (d : Nat) (hd : 0 < d) (w : Nat) (hw : 0 < w) : Group :=
  { pos := qOfIntDen n d hd, wt := w, wt_pos := hw }

def witnessA : List Group :=
  [ mkG (-74) 20 (by omega) 298 (by omega),
    mkG (-62) 20 (by omega) 198 (by omega),
    mkG (-44) 20 (by omega) 28  (by omega),
    mkG (-25) 20 (by omega) 6   (by omega),
    mkG (-23) 20 (by omega) 1   (by omega),
    mkG (-8)  20 (by omega) 1   (by omega),
    mkG 8     20 (by omega) 1   (by omega),
    mkG 23    20 (by omega) 1   (by omega),
    mkG 25    20 (by omega) 6   (by omega),
    mkG 44    20 (by omega) 28  (by omega),
    mkG 62    20 (by omega) 198 (by omega),
    mkG 74    20 (by omega) 298 (by omega) ]

theorem witnessA_total_agents :
    (expandGroups witnessA).length = 1064 := by
  rw [expandGroups_length]
  decide

theorem witnessA_strictly_connected :
    isStrictlyConnected witnessA = true := by decide

theorem witnessA_no_boundary_ties_all_steps :
    allNoBoundaryTie (bcIter 0 witnessA) = true ∧
    allNoBoundaryTie (bcIter 1 witnessA) = true ∧
    allNoBoundaryTie (bcIter 2 witnessA) = true ∧
    allNoBoundaryTie (bcIter 3 witnessA) = true ∧
    allNoBoundaryTie (bcIter 4 witnessA) = true := by decide

theorem witnessA_frozen_at_4 :
    isFrozen (bcIter 4 witnessA) = true ∧
    distinctClustersSeparated (bcIter 4 witnessA) = true := by decide

theorem witnessA_clusters_refute_1111 :
    extractClusters (bcIter 4 witnessA) = [530, 1, 1, 1, 1, 530] ∧
    hasContiguousSublist [1, 1, 1, 1] (extractClusters (bcIter 4 witnessA)) = true := by
  decide

/-! ## 5. Witness B: Refutation of Forbidden `(2, 2, 1, 1, 1, 2, 2)` (15 Groups, N = 6,441 Agents) -/

def witnessB : List Group :=
  [ mkG (-5422) 1000 (by omega) 2607 (by omega),
    mkG (-4633) 1000 (by omega) 440  (by omega),
    mkG (-3654) 1000 (by omega) 154  (by omega),
    mkG (-2670) 1000 (by omega) 14   (by omega),
    mkG (-2612) 1000 (by omega) 2    (by omega),
    mkG (-1754) 1000 (by omega) 2    (by omega),
    mkG (-966)  1000 (by omega) 1    (by omega),
    mkG 0       1000 (by omega) 1    (by omega),
    mkG 966     1000 (by omega) 1    (by omega),
    mkG 1754    1000 (by omega) 2    (by omega),
    mkG 2612    1000 (by omega) 2    (by omega),
    mkG 2670    1000 (by omega) 14   (by omega),
    mkG 3654    1000 (by omega) 154  (by omega),
    mkG 4633    1000 (by omega) 440  (by omega),
    mkG 5422    1000 (by omega) 2607 (by omega) ]

theorem witnessB_total_agents :
    (expandGroups witnessB).length = 6441 := by
  rw [expandGroups_length]
  decide

theorem witnessB_strictly_connected :
    isStrictlyConnected witnessB = true := by decide

theorem witnessB_no_boundary_ties_all_steps :
    allNoBoundaryTie (bcIter 0 witnessB) = true ∧
    allNoBoundaryTie (bcIter 1 witnessB) = true ∧
    allNoBoundaryTie (bcIter 2 witnessB) = true ∧
    allNoBoundaryTie (bcIter 3 witnessB) = true ∧
    allNoBoundaryTie (bcIter 4 witnessB) = true := by decide

theorem witnessB_frozen_at_4 :
    isFrozen (bcIter 4 witnessB) = true ∧
    distinctClustersSeparated (bcIter 4 witnessB) = true := by decide

theorem witnessB_clusters_refute_2211122 :
    extractClusters (bcIter 4 witnessB) = [3215, 2, 2, 1, 1, 1, 2, 2, 3215] ∧
    hasContiguousSublist [2, 2, 1, 1, 1, 2, 2] (extractClusters (bcIter 4 witnessB)) = true := by
  decide

theorem kurz_conjecture1_both_parts_refuted :
    (isStrictlyConnected witnessA = true ∧
     isFrozen (bcIter 4 witnessA) = true ∧
     hasContiguousSublist [1, 1, 1, 1] (extractClusters (bcIter 4 witnessA)) = true) ∧
    (isStrictlyConnected witnessB = true ∧
     isFrozen (bcIter 4 witnessB) = true ∧
     hasContiguousSublist [2, 2, 1, 1, 1, 2, 2] (extractClusters (bcIter 4 witnessB)) = true) :=
  ⟨⟨witnessA_strictly_connected, witnessA_frozen_at_4.1, witnessA_clusters_refute_1111.2⟩,
   ⟨witnessB_strictly_connected, witnessB_frozen_at_4.1, witnessB_clusters_refute_2211122.2⟩⟩

end BCClusterPatterns
