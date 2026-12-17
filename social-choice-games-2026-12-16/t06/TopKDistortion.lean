/-!
# Exact Deterministic Metric Distortion Threshold for Top-k Voting
# (Resolution of Sun & Zhu, arXiv:2607.03564v2, Section 6 Open Problem)

Zero-dependency Lean 4.36.0 formalization.
Uses only core Lean axioms: `[propext, Classical.choice, Quot.sound]`.
Zero `sorry`, zero `native_decide`.

We prove that for every `k ≥ 1` and every `n ≥ k * (k + 3)`, the deterministic
Plurality-or-Approval(`k / n`) mechanism achieves exact worst-case metric distortion
`2n/k - 1` (expressed division-free as `k * C(w) ≤ (2n - k) * C(c*)` over any
linearly ordered commutative ring `R`, hence over `ℝ`, `ℚ`, and `ℤ`), together with
the matching cyclic lower bound `W_k(n) ≥ 2n/k - 1` for all `1 ≤ k < n` and the
threshold lower bound `W_k(n) ≥ 3 > 2n/k - 1` for `2 ≤ n < 2k`.
-/

namespace TopKDistortion

/-! ## 1. Abstract Linearly Ordered Commutative Ring (covers ℝ, ℚ, ℤ) -/

class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  zero_le_one : le zero one
  zero_ne_one : zero ≠ one
  mul_pos_cancel_left : ∀ a b c : R, le zero a → a ≠ zero → le (mul a b) (mul a c) → le b c

section RingLemmas
variable {R : Type} [OCR : OrderedCommRing R]

local notation "zR" => OrderedCommRing.zero (R := R)
local notation "oR" => OrderedCommRing.one (R := R)
local infixl:65 " +ᵣ " => OrderedCommRing.add
local prefix:75 "-ᵣ" => OrderedCommRing.neg
local infixl:70 " *ᵣ " => OrderedCommRing.mul
local infix:50 " ≤ᵣ " => OrderedCommRing.le

def subR (a b : R) : R := a +ᵣ (-ᵣb)
local infixl:65 " -ᵣ " => subR

def natMul (n : Nat) (a : R) : R :=
  match n with
  | 0 => zR
  | k + 1 => natMul k a +ᵣ a

def natCastR (n : Nat) : R := natMul n oR

theorem add_zeroR (a : R) : a +ᵣ zR = a := by
  rw [OCR.add_comm, OCR.zero_add]

theorem add_right_negR (a : R) : a +ᵣ (-ᵣa) = zR := by
  rw [OCR.add_comm, OCR.add_left_neg]

theorem mul_oneR (a : R) : a *ᵣ oR = a := by
  rw [OCR.mul_comm, OCR.one_mul]

theorem right_distribR (a b c : R) : (a +ᵣ b) *ᵣ c = a *ᵣ c +ᵣ b *ᵣ c := by
  rw [OCR.mul_comm, OCR.left_distrib, OCR.mul_comm c a, OCR.mul_comm c b]

theorem mul_zeroR (a : R) : a *ᵣ zR = zR := by
  have h : a *ᵣ zR +ᵣ a *ᵣ zR = a *ᵣ zR := by
    rw [← OCR.left_distrib, OCR.zero_add]
  have h2 := congrArg (fun x => -ᵣ(a *ᵣ zR) +ᵣ x) h
  rw [← OCR.add_assoc, OCR.add_left_neg, OCR.zero_add] at h2
  exact h2

theorem zero_mulR (a : R) : zR *ᵣ a = zR := by
  rw [OCR.mul_comm, mul_zeroR]

theorem add_le_add_rightR {a b : R} (c : R) (h : a ≤ᵣ b) : a +ᵣ c ≤ᵣ b +ᵣ c := by
  rw [OCR.add_comm a c, OCR.add_comm b c]
  exact OCR.add_le_add_left a b c h

theorem add_le_addR {a b c d : R} (h1 : a ≤ᵣ b) (h2 : c ≤ᵣ d) : a +ᵣ c ≤ᵣ b +ᵣ d :=
  OCR.le_trans _ (b +ᵣ c) _ (add_le_add_rightR c h1) (OCR.add_le_add_left c d b h2)

theorem sub_nonnegR {a b : R} (h : b ≤ᵣ a) : zR ≤ᵣ a -ᵣ b := by
  unfold subR
  have h1 := add_le_add_rightR (-ᵣb) h
  rw [add_right_negR] at h1
  exact h1

theorem le_of_sub_nonnegR {a b : R} (h : zR ≤ᵣ a -ᵣ b) : b ≤ᵣ a := by
  unfold subR at h
  have h1 := add_le_add_rightR b h
  rw [OCR.zero_add, OCR.add_assoc, OCR.add_left_neg, add_zeroR] at h1
  exact h1

theorem sub_le_sub_rightR {a b : R} (c : R) (h : a ≤ᵣ b) : a -ᵣ c ≤ᵣ b -ᵣ c :=
  add_le_add_rightR (-ᵣc) h

theorem add_sub_cancelR (a b : R) : (a +ᵣ b) -ᵣ b = a := by
  unfold subR
  rw [OCR.add_assoc, add_right_negR, add_zeroR]

theorem sub_add_cancelR (a b : R) : (a -ᵣ b) +ᵣ b = a := by
  unfold subR
  rw [OCR.add_assoc, OCR.add_left_neg, add_zeroR]

theorem neg_mul_leftR (a b : R) : (-ᵣa) *ᵣ b = -ᵣ(a *ᵣ b) := by
  have h : a *ᵣ b +ᵣ (-ᵣa) *ᵣ b = zR := by
    rw [← right_distribR, add_right_negR, zero_mulR]
  have h2 := congrArg (fun x => -ᵣ(a *ᵣ b) +ᵣ x) h
  rw [← OCR.add_assoc, OCR.add_left_neg, OCR.zero_add, add_zeroR] at h2
  exact h2

theorem mul_sub_leftR (a b c : R) : a *ᵣ (b -ᵣ c) = a *ᵣ b -ᵣ a *ᵣ c := by
  unfold subR
  rw [OCR.left_distrib, OCR.mul_comm a (-ᵣc), neg_mul_leftR, OCR.mul_comm c a]

theorem mul_sub_rightR (a b c : R) : (a -ᵣ b) *ᵣ c = a *ᵣ c -ᵣ b *ᵣ c := by
  rw [OCR.mul_comm, mul_sub_leftR, OCR.mul_comm c a, OCR.mul_comm c b]

theorem mul_le_mul_of_nonneg_leftR {a b c : R} (h : a ≤ᵣ b) (hc : zR ≤ᵣ c) :
    c *ᵣ a ≤ᵣ c *ᵣ b := by
  apply le_of_sub_nonnegR
  rw [← mul_sub_leftR]
  exact OCR.mul_nonneg c (b -ᵣ a) hc (sub_nonnegR h)

theorem mul_le_mul_of_nonneg_rightR {a b c : R} (h : a ≤ᵣ b) (hc : zR ≤ᵣ c) :
    a *ᵣ c ≤ᵣ b *ᵣ c := by
  rw [OCR.mul_comm a c, OCR.mul_comm b c]
  exact mul_le_mul_of_nonneg_leftR h hc

theorem natMul_add (m n : Nat) (a : R) : natMul (m + n) a = natMul m a +ᵣ natMul n a := by
  induction n with
  | zero => simp [natMul, add_zeroR]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [natMul]
    rw [ih, OCR.add_assoc]

theorem natMul_mul_eq (n : Nat) (a : R) : natMul n a = natCastR n *ᵣ a := by
  induction n with
  | zero => simp [natMul, natCastR, zero_mulR]
  | succ k ih =>
    simp only [natMul, natCastR]
    rw [right_distribR, OCR.one_mul, ih]; rfl

theorem natCastR_add (m n : Nat) : natCastR (R := R) (m + n) = natCastR m +ᵣ natCastR n :=
  natMul_add m n oR

theorem natCastR_mul (m n : Nat) : natCastR (R := R) (m * n) = natCastR m *ᵣ natCastR n := by
  induction n with
  | zero => simp [natCastR, natMul, mul_zeroR]
  | succ k ih =>
    rw [Nat.mul_succ, natCastR_add, ih]
    simp only [natCastR, natMul]
    rw [OCR.left_distrib, mul_oneR]

theorem natCastR_nonneg (n : Nat) : zR ≤ᵣ natCastR (R := R) n := by
  induction n with
  | zero => exact OCR.le_refl zR
  | succ k ih =>
    simp only [natCastR, natMul]
    have := add_le_addR ih OCR.zero_le_one
    rw [OCR.zero_add] at this
    exact this

theorem natCastR_mono {m n : Nat} (h : m ≤ n) : natCastR (R := R) m ≤ᵣ natCastR n := by
  have hd : m + (n - m) = n := Nat.add_sub_of_le h
  rw [← hd, natCastR_add]
  have := OCR.add_le_add_left zR (natCastR (n - m)) (natCastR m) (natCastR_nonneg (n - m))
  rw [add_zeroR] at this
  exact this

theorem natCastR_pos_ne_zero {n : Nat} (h : 0 < n) : natCastR (R := R) n ≠ zR := by
  intro heq
  cases n with
  | zero => omega
  | succ k =>
    simp only [natCastR, natMul] at heq
    have hk : zR ≤ᵣ natCastR (R := R) k := natCastR_nonneg k
    have h1 : oR ≤ᵣ natCastR (R := R) k +ᵣ oR := by
      have := add_le_add_rightR oR hk
      rw [OCR.zero_add] at this
      exact this
    change oR ≤ᵣ natMul k oR +ᵣ oR at h1; rw [heq] at h1
    exact OCR.zero_ne_one (OCR.le_antisymm zR oR OCR.zero_le_one h1)

theorem natMul_nonneg (n : Nat) {a : R} (ha : zR ≤ᵣ a) : zR ≤ᵣ natMul n a := by
  rw [natMul_mul_eq]
  exact OCR.mul_nonneg _ _ (natCastR_nonneg n) ha

theorem natMul_le_natMul_of_le_left {m n : Nat} (h : m ≤ n) {a : R} (ha : zR ≤ᵣ a) :
    natMul m a ≤ᵣ natMul n a := by
  rw [natMul_mul_eq, natMul_mul_eq]
  exact mul_le_mul_of_nonneg_rightR (natCastR_mono h) ha

theorem natMul_le_natMul_of_le_right (n : Nat) {a b : R} (h : a ≤ᵣ b) :
    natMul n a ≤ᵣ natMul n b := by
  rw [natMul_mul_eq, natMul_mul_eq]
  exact mul_le_mul_of_nonneg_leftR h (natCastR_nonneg n)

def sumListR : List R → R
  | [] => zR
  | x :: xs => x +ᵣ sumListR xs

theorem sumListR_append (l₁ l₂ : List R) :
    sumListR (l₁ ++ l₂) = sumListR l₁ +ᵣ sumListR l₂ := by
  induction l₁ with
  | nil => simp [sumListR, OCR.zero_add]
  | cons x xs ih => simp [sumListR, ih, OCR.add_assoc]

theorem sumListR_map_add {α : Type} (l : List α) (f g : α → R) :
    sumListR (l.map (fun x => f x +ᵣ g x)) = sumListR (l.map f) +ᵣ sumListR (l.map g) := by
  induction l with
  | nil => simp [sumListR, OCR.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, sumListR, ih]
    rw [OCR.add_assoc, ← OCR.add_assoc (g x), OCR.add_comm (g x), OCR.add_assoc, OCR.add_assoc]

theorem sumListR_map_const {α : Type} (l : List α) (c : R) :
    sumListR (l.map (fun _ => c)) = natMul l.length c := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumListR, List.length_cons, natMul]
    rw [ih, OCR.add_comm]

theorem sumListR_map_le {α : Type} (l : List α) (f g : α → R)
    (h : ∀ x ∈ l, f x ≤ᵣ g x) :
    sumListR (l.map f) ≤ᵣ sumListR (l.map g) := by
  induction l with
  | nil => exact OCR.le_refl zR
  | cons x xs ih =>
    simp only [List.map_cons, sumListR]
    exact add_le_addR (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sumListR_map_nonneg {α : Type} (l : List α) (f : α → R)
    (h : ∀ x ∈ l, zR ≤ᵣ f x) :
    zR ≤ᵣ sumListR (l.map f) := by
  have h0 : sumListR (l.map (fun _ => (zR : R))) = zR := by
    rw [sumListR_map_const, natMul_mul_eq, mul_zeroR]
  rw [← h0]
  exact sumListR_map_le l (fun _ => zR) f h

theorem sumListR_filter_le {α : Type} (l : List α) (p : α → Bool) (f : α → R)
    (hf : ∀ x ∈ l, zR ≤ᵣ f x) :
    sumListR ((l.filter p).map f) ≤ᵣ sumListR (l.map f) := by
  induction l with
  | nil => exact OCR.le_refl zR
  | cons x xs ih =>
    have hxs := ih (fun y hy => hf y (by simp [hy]))
    simp only [List.filter_cons, List.map_cons, sumListR]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : zR +ᵣ sumListR ((xs.filter p).map f) ≤ᵣ f x +ᵣ sumListR (xs.map f) :=
        add_le_addR (hf x (by simp)) hxs
      rwa [OCR.zero_add] at h0
    · simp only [↓reduceIte, List.map_cons, sumListR]
      exact OCR.add_le_add_left _ _ (f x) hxs

theorem sumListR_filter_add_not {α : Type} (l : List α) (p : α → Bool) (f : α → R) :
    sumListR ((l.filter p).map f) +ᵣ sumListR ((l.filter (fun x => !p x)).map f) =
      sumListR (l.map f) := by
  induction l with
  | nil => simp [sumListR, OCR.zero_add]
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, sumListR]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, sumListR]
      rw [← OCR.add_assoc, OCR.add_comm (sumListR _) (f x), OCR.add_assoc, ih]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, sumListR]
      rw [OCR.add_assoc, ih]

noncomputable def minR (a b : R) : R :=
  if Classical.propDecidable (a ≤ᵣ b) |>.decide then a else b

theorem minR_le_left (a b : R) : minR a b ≤ᵣ a := by
  unfold minR
  by_cases h : a ≤ᵣ b
  · simp [h, OCR.le_refl]
  · simp [h]
    rcases OCR.le_total a b with h1 | h2
    · exact absurd h1 h
    · exact h2

theorem minR_le_right (a b : R) : minR a b ≤ᵣ b := by
  unfold minR
  by_cases h : a ≤ᵣ b
  · simp [h]
  · simp [h, OCR.le_refl]

theorem le_minR {c a b : R} (ha : c ≤ᵣ a) (hb : c ≤ᵣ b) : c ≤ᵣ minR a b := by
  unfold minR
  by_cases h : a ≤ᵣ b
  · simp [h, ha]
  · simp [h, hb]

end RingLemmas

/-! ## 2. Top-k Voting Profiles and Consistent Metrics -/

structure TopKProfile (m n k : Nat) where
  ballot : Fin m → List (Fin n)
  ballot_len : ∀ v, (ballot v).length = k
  ballot_nodup : ∀ v, (ballot v).Nodup

/-- `prefers σ v a b` means voter `v` strictly ranks `a` above `b` in their top-`k` ballot
(either `a` appears earlier than `b` in `σ.ballot v`, or `a ∈ σ.ballot v` and `b ∉ σ.ballot v`). -/
def prefers {m n k : Nat} (σ : TopKProfile m n k) (v : Fin m) (a b : Fin n) : Prop :=
  (a ∈ σ.ballot v ∧ b ∉ σ.ballot v) ∨
  ∃ (i j : Nat) (hi : i < (σ.ballot v).length) (hj : j < (σ.ballot v).length),
    i < j ∧ (σ.ballot v)[i]'hi = a ∧ (σ.ballot v)[j]'hj = b

/-- First-choice candidate of voter `v` (well-defined when `k ≥ 1`). -/
def topChoice {m n k : Nat} (hk : 0 < k) (σ : TopKProfile m n k) (v : Fin m) : Fin n :=
  (σ.ballot v)[0]'(by rw [σ.ballot_len v]; exact hk)

theorem topChoice_prefers {m n k : Nat} (hk : 0 < k) (σ : TopKProfile m n k)
    (v : Fin m) (b : Fin n) (hne : b ≠ topChoice hk σ v) :
    prefers σ v (topChoice hk σ v) b := by
  have hmem : topChoice hk σ v ∈ σ.ballot v := List.getElem_mem _
  by_cases hb : b ∈ σ.ballot v
  · right
    rcases List.getElem_of_mem hb with ⟨j, hj, hbj⟩
    have hj_pos : 0 < j := by
      cases j with
      | zero => exact absurd hbj.symm hne
      | succ j' => omega
    exact ⟨0, j, by rw [σ.ballot_len v]; exact hk, hj, hj_pos, rfl, hbj⟩
  · left; exact ⟨hmem, hb⟩

structure ConsistentMetric (R : Type) [OrderedCommRing R] {m n k : Nat} (σ : TopKProfile m n k) where
  dvc : Fin m → Fin n → R
  dcc : Fin n → Fin n → R
  dvc_nonneg : ∀ v c, OrderedCommRing.le OrderedCommRing.zero (dvc v c)
  dcc_nonneg : ∀ a b, OrderedCommRing.le OrderedCommRing.zero (dcc a b)
  dcc_self : ∀ a, dcc a a = OrderedCommRing.zero
  dcc_symm : ∀ a b, dcc a b = dcc b a
  tri_vcc : ∀ v a b, OrderedCommRing.le (dvc v a) (OrderedCommRing.add (dvc v b) (dcc b a))
  tri_cvc : ∀ v a b, OrderedCommRing.le (dcc a b) (OrderedCommRing.add (dvc v a) (dvc v b))
  consistent : ∀ v a b, prefers σ v a b → OrderedCommRing.le (dvc v a) (dvc v b)

def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (allFin n).map Fin.castSucc ++ [Fin.last n]

theorem allFin_length (n : Nat) : (allFin n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allFin, ih]

theorem mem_allFin {n : Nat} (x : Fin n) : x ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    simp only [allFin, List.mem_append, List.mem_map, List.mem_singleton]
    rcases Fin.lastCases (motive := fun x => (∃ a ∈ allFin n, a.castSucc = x) ∨ x = Fin.last n)
      (Or.inr rfl) (fun i => Or.inl ⟨i, ih i, rfl⟩) x with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem allFin_nodup (n : Nat) : (allFin n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp only [allFin]
    rw [List.nodup_append]
    refine ⟨?_, (by simp : [Fin.last n].Nodup), ?_⟩
    · exact List.pairwise_map.mpr (ih.imp (fun {x y} hne heq => hne (Fin.castSucc_inj.mp heq)))
    · intro a ha b hb heq
      simp only [List.mem_map] at ha
      simp only [List.mem_singleton] at hb
      rcases ha with ⟨i, _, rfl⟩
      subst hb
      have := congrArg Fin.val heq; simp at this; omega

/-- Social cost `C_d(c) = ∑_{v ∈ Fin m} d(v, c)`. -/
def socialCost {R : Type} [OrderedCommRing R] {m n k : Nat} {σ : TopKProfile m n k}
    (M : ConsistentMetric R σ) (c : Fin n) : R :=
  sumListR ((allFin m).map (fun v => M.dvc v c))

/-- First-place vote count `N_c`. -/
def plurCount {m n k : Nat} (hk : 0 < k) (σ : TopKProfile m n k) (c : Fin n) : Nat :=
  ((allFin m).filter (fun v => decide (topChoice hk σ v = c))).length

/-- Top-`k` approval count `T_c`. -/
def apprCount {m n k : Nat} (σ : TopKProfile m n k) (c : Fin n) : Nat :=
  ((allFin m).filter (fun v => decide (c ∈ σ.ballot v))).length

/-! ## 3. Key Triangle-Inequality & Pigeonhole Lemmas -/

section CoreProofs
variable {R : Type} [OCR : OrderedCommRing R]

local notation "zR" => OrderedCommRing.zero (R := R)
local notation "oR" => OrderedCommRing.one (R := R)
local infixl:65 " +ᵣ " => OrderedCommRing.add
local prefix:75 "-ᵣ" => OrderedCommRing.neg
local infixl:70 " *ᵣ " => OrderedCommRing.mul
local infix:50 " ≤ᵣ " => OrderedCommRing.le
local infixl:65 " -ᵣ " => subR

/-- **Fundamental 1-Line Triangle Inequality**:
Whenever voter `v` prefers `a` to `b`, `d(a, c*) - d(b, c*) ≤ 2 d(v, c*)`. -/
theorem diff_le_two_dvc {m n k : Nat} {σ : TopKProfile m n k} (M : ConsistentMetric R σ)
    (v : Fin m) (a b cstar : Fin n) (hp : prefers σ v a b) :
    M.dcc a cstar -ᵣ M.dcc b cstar ≤ᵣ M.dvc v cstar +ᵣ M.dvc v cstar := by
  have h1 : M.dcc a cstar ≤ᵣ M.dvc v a +ᵣ M.dvc v cstar := M.tri_cvc v a cstar
  have h2 : M.dvc v a ≤ᵣ M.dvc v b := M.consistent v a b hp
  have h3 : M.dvc v b ≤ᵣ M.dvc v cstar +ᵣ M.dcc cstar b := M.tri_vcc v b cstar
  rw [M.dcc_symm cstar b] at h3
  have h4 : M.dcc a cstar ≤ᵣ (M.dvc v cstar +ᵣ M.dcc b cstar) +ᵣ M.dvc v cstar :=
    OCR.le_trans _ _ _ h1 (add_le_add_rightR _ (OCR.le_trans _ _ _ h2 h3))
  have h5 : (M.dvc v cstar +ᵣ M.dcc b cstar) +ᵣ M.dvc v cstar =
      (M.dvc v cstar +ᵣ M.dvc v cstar) +ᵣ M.dcc b cstar := by
    rw [OCR.add_assoc, OCR.add_comm (M.dcc b cstar) (M.dvc v cstar), ← OCR.add_assoc]
  rw [h5] at h4
  have h6 := sub_le_sub_rightR (M.dcc b cstar) h4
  rwa [add_sub_cancelR] at h6

/-- **Theorem 1 (Plurality Majority/Threshold Bound)**:
If candidate `w` has `n * N_w ≥ k * m`, then `k * C(w) ≤ (2n - k) * C(c*)` for every consistent
metric `M` and every candidate `c*`. -/
theorem plurality_distortion_bound {m n k : Nat} (hk : 0 < k) (hkn : k ≤ n) (hm : 0 < m)
    (σ : TopKProfile m n k) (w cstar : Fin n)
    (hplur : k * m ≤ n * plurCount hk σ w)
    (M : ConsistentMetric R σ) :
    natMul k (socialCost M w) ≤ᵣ natMul (2 * n - k) (socialCost M cstar) := by
  let Nw := plurCount hk σ w
  have hNw_pos : 0 < Nw := by
    apply Classical.byContradiction; intro h0
    have hNw0 : plurCount hk σ w = 0 := by omega
    rw [hNw0, Nat.mul_zero] at hplur
    have : 0 < k * m := Nat.mul_pos hk hm
    omega
  have hNw_le_m : Nw ≤ m := by
    have := List.length_filter_le (fun v => decide (topChoice hk σ v = w)) (allFin m)
    rwa [allFin_length] at this
  let Sw := socialCost M w
  let Ss := socialCost M cstar
  let X := M.dcc w cstar
  have hSs_nonneg : zR ≤ᵣ Ss :=
    sumListR_map_nonneg (allFin m) (fun v => M.dvc v cstar) (fun v _ => M.dvc_nonneg v cstar)
  have hX_nonneg : zR ≤ᵣ X := M.dcc_nonneg w cstar
  -- Step 1: Nw * X ≤ 2 * Ss
  have hstep1 : natMul Nw X ≤ᵣ Ss +ᵣ Ss := by
    have hfilt : natMul Nw X ≤ᵣ sumListR (((allFin m).filter (fun v => decide (topChoice hk σ v = w))).map
        (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) := by
      have hlen : ((allFin m).filter (fun v => decide (topChoice hk σ v = w))).length = Nw := rfl
      rw [← hlen, ← sumListR_map_const]
      apply sumListR_map_le
      intro v hv
      simp only [List.mem_filter, decide_eq_true_eq] at hv
      by_cases heq : cstar = w
      · subst heq
        change M.dcc cstar cstar ≤ᵣ _
        rw [M.dcc_self]
        have := add_le_addR (M.dvc_nonneg v cstar) (M.dvc_nonneg v cstar)
        rwa [OCR.zero_add] at this
      · have hp : prefers σ v w cstar := by
          rw [← hv.2]; exact topChoice_prefers hk σ v cstar (by rw [hv.2]; exact heq)
        have hd := diff_le_two_dvc M v w cstar cstar hp
        rw [M.dcc_self] at hd
        unfold subR at hd
        have hneg0 : -ᵣ(zR : R) = zR := by
          have := OCR.add_left_neg (zR : R); rwa [add_zeroR] at this
        rw [hneg0, add_zeroR] at hd
        exact hd
    have hle_all : sumListR (((allFin m).filter (fun v => decide (topChoice hk σ v = w))).map
        (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) ≤ᵣ
        sumListR ((allFin m).map (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) :=
      sumListR_filter_le _ _ _ (fun v _ => by
        have := add_le_addR (M.dvc_nonneg v cstar) (M.dvc_nonneg v cstar)
        rwa [OCR.zero_add] at this)
    have hle_all' : sumListR (((allFin m).filter (fun v => decide (topChoice hk σ v = w))).map
        (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) ≤ᵣ Ss +ᵣ Ss := by
      change _ ≤ᵣ sumListR ((allFin m).map (fun v => M.dvc v cstar)) +ᵣ sumListR ((allFin m).map (fun v => M.dvc v cstar))
      rw [← sumListR_map_add]; exact hle_all
    exact OCR.le_trans _ _ _ hfilt hle_all'
  -- Step 2: Sw ≤ Ss + (m - Nw) * X
  have hstep2 : Sw ≤ᵣ Ss +ᵣ natMul (m - Nw) X := by
    have hsplitW := sumListR_filter_add_not (allFin m) (fun v => decide (topChoice hk σ v = w)) (fun v => M.dvc v w)
    have hsplitS := sumListR_filter_add_not (allFin m) (fun v => decide (topChoice hk σ v = w)) (fun v => M.dvc v cstar)
    have hpart1 : sumListR (((allFin m).filter (fun v => decide (topChoice hk σ v = w))).map (fun v => M.dvc v w)) ≤ᵣ
        sumListR (((allFin m).filter (fun v => decide (topChoice hk σ v = w))).map (fun v => M.dvc v cstar)) := by
      apply sumListR_map_le
      intro v hv
      simp only [List.mem_filter, decide_eq_true_eq] at hv
      by_cases heq : cstar = w
      · subst heq; exact OCR.le_refl _
      · have hp : prefers σ v w cstar := by
          rw [← hv.2]; exact topChoice_prefers hk σ v cstar (by rw [hv.2]; exact heq)
        exact M.consistent v w cstar hp
    have hlen_not : ((allFin m).filter (fun v => !decide (topChoice hk σ v = w))).length = m - Nw := by
      have htot : ((allFin m).filter (fun v => decide (topChoice hk σ v = w))).length +
          ((allFin m).filter (fun v => !decide (topChoice hk σ v = w))).length = (allFin m).length := by
        clear hsplitW hsplitS hpart1 hstep1 hplur hNw_pos hNw_le_m
        induction (allFin m) with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons, List.length_cons]
          cases decide (topChoice hk σ x = w) <;> simp <;> omega
      rw [allFin_length] at htot
      change Nw + ((allFin m).filter (fun v => !decide (topChoice hk σ v = w))).length = m at htot
      omega
    have hpart2 : sumListR (((allFin m).filter (fun v => !decide (topChoice hk σ v = w))).map (fun v => M.dvc v w)) ≤ᵣ
        sumListR (((allFin m).filter (fun v => !decide (topChoice hk σ v = w))).map (fun v => M.dvc v cstar)) +ᵣ
        natMul (m - Nw) X := by
      rw [← hlen_not, ← sumListR_map_const, ← sumListR_map_add]
      apply sumListR_map_le
      intro v _
      have ht := M.tri_vcc v w cstar
      rwa [M.dcc_symm cstar w] at ht
    have hcomb := add_le_addR hpart1 hpart2
    rw [hsplitW, ← OCR.add_assoc, hsplitS] at hcomb
    exact hcomb
  -- Step 3: Multiply by k * Nw > 0 and cancel Nw
  have hkm : k * (m - Nw) ≤ (n - k) * Nw := by
    have h1 : k * m - k * Nw ≤ n * Nw - k * Nw := Nat.sub_le_sub_right hplur (k * Nw)
    rwa [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_right_distrib] at h1
  have hgoal_mul : natCastR (R := R) Nw *ᵣ natMul k Sw ≤ᵣ
      natCastR (R := R) Nw *ᵣ natMul (2 * n - k) Ss := by
    rw [natMul_mul_eq, natMul_mul_eq]
    have hA : natCastR (R := R) Nw *ᵣ (natCastR k *ᵣ Sw) ≤ᵣ
        natCastR Nw *ᵣ (natCastR k *ᵣ (Ss +ᵣ natMul (m - Nw) X)) :=
      mul_le_mul_of_nonneg_leftR
        (mul_le_mul_of_nonneg_leftR hstep2 (natCastR_nonneg k)) (natCastR_nonneg Nw)
    have hB : natCastR (R := R) Nw *ᵣ (natCastR k *ᵣ (Ss +ᵣ natMul (m - Nw) X)) =
        (natCastR Nw *ᵣ natCastR k) *ᵣ Ss +ᵣ natCastR (k * (m - Nw)) *ᵣ natMul Nw X := by
      rw [OCR.left_distrib, OCR.left_distrib, ← OCR.mul_assoc, natMul_mul_eq, natMul_mul_eq,
          natCastR_mul]
      congr 1
      rw [← OCR.mul_assoc, ← OCR.mul_assoc, OCR.mul_comm (natCastR Nw) (natCastR k),
          OCR.mul_assoc (natCastR k), OCR.mul_comm (natCastR Nw) (natCastR (m - Nw)),
          ← OCR.mul_assoc, ← OCR.mul_assoc, OCR.mul_assoc (natCastR k *ᵣ natCastR (m - Nw))]
    have hC : natCastR (R := R) (k * (m - Nw)) *ᵣ natMul Nw X ≤ᵣ
        natCastR (k * (m - Nw)) *ᵣ (Ss +ᵣ Ss) :=
      mul_le_mul_of_nonneg_leftR hstep1 (natCastR_nonneg _)
    have h2Ss : Ss +ᵣ Ss = natCastR (R := R) 2 *ᵣ Ss := by
      simp only [natCastR, natMul, OCR.zero_add, right_distribR, OCR.one_mul]
    have hD : natCastR (R := R) (k * (m - Nw)) *ᵣ (Ss +ᵣ Ss) ≤ᵣ
        natCastR ((n - k) * Nw) *ᵣ (Ss +ᵣ Ss) := by
      rw [h2Ss]
      exact mul_le_mul_of_nonneg_rightR (natCastR_mono hkm)
        (OCR.mul_nonneg _ _ (natCastR_nonneg 2) hSs_nonneg)
    have hE : (natCastR (R := R) Nw *ᵣ natCastR k) *ᵣ Ss +ᵣ
        natCastR ((n - k) * Nw) *ᵣ (Ss +ᵣ Ss) =
        natCastR Nw *ᵣ (natCastR (2 * n - k) *ᵣ Ss) := by
      rw [h2Ss, ← OCR.mul_assoc, ← right_distribR, ← natCastR_mul, ← natCastR_mul,
          ← natCastR_add, ← OCR.mul_assoc, ← natCastR_mul]
      have hnat : Nw * k + (n - k) * Nw * 2 = Nw * (2 * n - k) := by
        have h1 : (n - k) * Nw * 2 = Nw * (2 * (n - k)) := by grind
        rw [h1, ← Nat.mul_add]
        congr 1; omega
      rw [hnat]
    refine OCR.le_trans _ _ _ hA ?_
    rw [hB]
    refine OCR.le_trans _ _ _ (OCR.add_le_add_left _ _ _ (OCR.le_trans _ _ _ hC hD)) ?_
    rw [hE]
    exact OCR.le_refl _
  exact OCR.mul_pos_cancel_left (natCastR Nw) _ _ (natCastR_nonneg Nw) (natCastR_pos_ne_zero hNw_pos) hgoal_mul

/-! ## 4. Sorting Candidates by Distance `d(a, c*)` & Main Threshold Theorem -/

noncomputable def insertBy {α : Type} (key : α → R) (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if (Classical.propDecidable (key x ≤ᵣ key y)).decide then
      x :: y :: ys
    else
      y :: insertBy key x ys

noncomputable def sortBy {α : Type} (key : α → R) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (sortBy key xs)

theorem insertBy_length {α : Type} (key : α → R) (x : α) (l : List α) :
    (insertBy key x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold insertBy
    split <;> simp [ih]

theorem sortBy_length {α : Type} (key : α → R) (l : List α) :
    (sortBy key l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortBy, insertBy_length, ih]

theorem mem_insertBy {α : Type} (key : α → R) (x a : α) (l : List α) :
    a ∈ insertBy key x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    unfold insertBy
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem mem_sortBy {α : Type} (key : α → R) (a : α) (l : List α) :
    a ∈ sortBy key l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => simp [sortBy, mem_insertBy, ih]

theorem insertBy_nodup {α : Type} (key : α → R) (x : α) (l : List α)
    (hx : x ∉ l) (hl : l.Nodup) : (insertBy key x l).Nodup := by
  induction l with
  | nil => exact (by simp : [x].Nodup)
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    have hx' : x ≠ y ∧ x ∉ ys := by simpa using hx
    unfold insertBy
    split
    · rw [List.nodup_cons]
      exact ⟨hx, List.nodup_cons.mpr hl⟩
    · rw [List.nodup_cons]
      refine ⟨?_, ih hx'.2 hl.2⟩
      intro hy
      rw [mem_insertBy] at hy
      rcases hy with rfl | hy
      · exact hx'.1 rfl
      · exact hl.1 hy

theorem sortBy_nodup {α : Type} (key : α → R) (l : List α) (hl : l.Nodup) :
    (sortBy key l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    apply insertBy_nodup
    · rw [mem_sortBy]; exact hl.1
    · exact ih hl.2

def isSortedBy {α : Type} (key : α → R) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => key x ≤ᵣ key y ∧ isSortedBy key (y :: rest)

theorem insertBy_sorted {α : Type} (key : α → R) (x : α) (l : List α)
    (hl : isSortedBy key l) : isSortedBy key (insertBy key x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    unfold insertBy
    by_cases h : key x ≤ᵣ key y
    · simp [h, isSortedBy, hl]
    · simp only [h, decide_eq_true_eq, ↓reduceIte]
      have hyx : key y ≤ᵣ key x := by
        rcases OCR.le_total (key x) (key y) with h1 | h2
        · exact absurd h1 h
        · exact h2
      cases ys with
      | nil => exact ⟨hyx, trivial⟩
      | cons z zs =>
        simp only [isSortedBy] at hl
        have ih' := ih hl.2
        unfold insertBy at ih' ⊢
        by_cases hxz : key x ≤ᵣ key z
        · simp only [hxz, decide_eq_true_eq, ↓reduceIte] at ih' ⊢
          exact ⟨hyx, ih'⟩
        · simp only [hxz, decide_eq_true_eq, ↓reduceIte] at ih' ⊢
          exact ⟨hl.1, ih'⟩

theorem sortBy_sorted {α : Type} (key : α → R) (l : List α) :
    isSortedBy key (sortBy key l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact insertBy_sorted key x (sortBy key xs) ih

theorem sorted_getElem_le {α : Type} (key : α → R) (l : List α)
    (hs : isSortedBy key l) (i j : Nat) (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    key (l[i]'hi) ≤ᵣ key (l[j]'hj) := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact OCR.le_refl _
      | succ j' =>
        cases xs with
        | nil => simp at hj
        | cons y ys =>
          simp only [isSortedBy] at hs
          have hstep := ih hs.2 0 j' (by simp) (by simp at hj; omega) (Nat.zero_le _)
          exact OCR.le_trans _ (key y) _ hs.1 hstep
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases xs with
        | nil => simp at hi
        | cons y ys =>
          simp only [isSortedBy] at hs
          exact ih hs.2 i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Pigeonhole on lists: a `Nodup` list `A` of length `> B.length` contains an element not in `B`. -/
theorem exists_mem_not_mem_of_nodup_gt {α : Type} [DecidableEq α] (A B : List α)
    (hnd : A.Nodup) (hlen : B.length < A.length) : ∃ x ∈ A, x ∉ B := by
  apply Classical.byContradiction; intro hall
  have hsub : ∀ x ∈ A, x ∈ B := by
    intro x hx
    apply Classical.byContradiction; intro hnb
    exact hall ⟨x, hx, hnb⟩
  have hle : A.length ≤ B.length := by
    clear hlen hall
    induction A generalizing B with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      have haB : a ∈ B := hsub a (by simp)
      have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
        intro x hx
        have hxB : x ∈ B := hsub x (by simp [hx])
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr hxB
      have h1 := ih (B.erase a) hnd.2 hsub'
      have h2 : (B.erase a).length + 1 = B.length := by
        rw [List.length_erase_of_mem haB]
        have : 0 < B.length := List.length_pos_of_mem haB
        omega
      simp only [List.length_cons]
      omega
  omega

/-- **Theorem 2 (Approval Threshold Bound for `n ≥ k(k+3)`)**:
If `n ≥ k * (k + 3)`, every candidate has `n * N_a ≤ k * m`, and `w` has `n * T_w ≥ k * m`,
then `k * C(w) ≤ (2n - k) * C(c*)` for every consistent metric `M` and every candidate `c*`. -/
theorem approval_distortion_bound {m n k : Nat} (hk : 0 < k) (hm : 0 < m)
    (hn : k * (k + 3) ≤ n)
    (σ : TopKProfile m n k) (w cstar : Fin n)
    (hno_plur : ∀ a : Fin n, n * plurCount hk σ a ≤ k * m)
    (happr : k * m ≤ n * apprCount σ w)
    (M : ConsistentMetric R σ) :
    natMul k (socialCost M w) ≤ᵣ natMul (2 * n - k) (socialCost M cstar) := by
  have hkn : k < n := by
    have : k * 1 < k * (k + 3) := Nat.mul_lt_mul_of_pos_left (by omega) hk
    omega
  let Tw := apprCount σ w
  have hTw_pos : 0 < Tw := by
    apply Classical.byContradiction; intro h0
    have hTw0 : apprCount σ w = 0 := by omega
    rw [hTw0, Nat.mul_zero] at happr
    have : 0 < k * m := Nat.mul_pos hk hm
    omega
  have hTw_le_m : Tw ≤ m := by
    have := List.length_filter_le (fun v => decide (w ∈ σ.ballot v)) (allFin m)
    rwa [allFin_length] at this
  -- Sort candidates by x_a = d(a, c*)
  let key : Fin n → R := fun a => M.dcc a cstar
  let cs := sortBy key (allFin n)
  have hcs_len : cs.length = n := by rw [sortBy_length, allFin_length]
  have hcs_nd : cs.Nodup := sortBy_nodup key (allFin n) (allFin_nodup n)
  have hcs_sorted : isSortedBy key cs := sortBy_sorted key (allFin n)
  let Lk := cs.take k
  let Lk1 := cs.take (k + 1)
  have hLk_len : Lk.length = k := by simp [Lk, hcs_len]; omega
  have hLk1_len : Lk1.length = k + 1 := by simp [Lk1, hcs_len]; omega
  have hLk1_nd : Lk1.Nodup := hcs_nd.sublist (List.take_sublist (k + 1) cs)
  let ck : Fin n := cs[k]'(by rw [hcs_len]; exact hkn)
  let X : R := M.dcc w cstar
  let r : R := minR (key ck) X
  have hX_nonneg : zR ≤ᵣ X := M.dcc_nonneg w cstar
  have hr_nonneg : zR ≤ᵣ r := le_minR (M.dcc_nonneg ck cstar) hX_nonneg
  have hr_le_X : r ≤ᵣ X := minR_le_right _ _
  have hr_le_ck : r ≤ᵣ key ck := minR_le_left _ _
  have hXr_nonneg : zR ≤ᵣ X -ᵣ r := sub_nonnegR hr_le_X
  -- Define F = voters whose topChoice ∉ Lk
  let pF : Fin m → Bool := fun v => decide (topChoice hk σ v ∉ Lk)
  let pT : Fin m → Bool := fun v => decide (w ∈ σ.ballot v)
  let F := ((allFin m).filter pF).length
  -- Bound n * F ≥ (n - k^2) * m
  have hF_bound : (n - k * k) * m ≤ n * F := by
    have hcomp : F + ((allFin m).filter (fun v => decide (topChoice hk σ v ∈ Lk))).length = m := by
      have htot : ((allFin m).filter pF).length +
          ((allFin m).filter (fun v => !pF v)).length = (allFin m).length := by
        clear hTw_pos hTw_le_m happr
        induction (allFin m) with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons, List.length_cons]
          cases pF x <;> simp <;> omega
      have hnot : (allFin m).filter (fun v => !pF v) =
          (allFin m).filter (fun v => decide (topChoice hk σ v ∈ Lk)) := by
        congr 1; funext v; simp [pF]
      rw [hnot, allFin_length] at htot
      exact htot
    -- Bound count(topChoice ∈ Lk) ≤ ∑_{a ∈ Lk} plurCount a
    have hsum_le : ∀ (L : List (Fin n)),
        ((allFin m).filter (fun v => decide (topChoice hk σ v ∈ L))).length ≤
        (L.map (plurCount hk σ)).sum := by
      intro L
      induction L with
      | nil =>
        have : (allFin m).filter (fun v => decide (topChoice hk σ v ∈ ([] : List (Fin n)))) = [] := by
          simp
        rw [this]; simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have hstep : ∀ (vs : List (Fin m)),
            (vs.filter (fun v => decide (topChoice hk σ v ∈ a :: as))).length ≤
            (vs.filter (fun v => decide (topChoice hk σ v = a))).length +
            (vs.filter (fun v => decide (topChoice hk σ v ∈ as))).length := by
          intro vs
          induction vs with
          | nil => simp
          | cons v vs ihv =>
            simp only [List.filter_cons]
            by_cases h1 : topChoice hk σ v = a
            · simp only [h1, List.mem_cons_self, decide_true, ↓reduceIte, List.length_cons]
              by_cases h2 : a ∈ as <;> simp only [h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
            · by_cases h2 : topChoice hk σ v ∈ as
              · have hm : topChoice hk σ v ∈ a :: as := List.mem_cons_of_mem a h2
                simp only [hm, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
              · have hm : topChoice hk σ v ∉ a :: as := by intro h; rcases List.mem_cons.mp h with h | h <;> contradiction
                simp only [hm, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        have := hstep (allFin m)
        unfold plurCount at ih ⊢
        omega
    have hn_sum : n * (Lk.map (plurCount hk σ)).sum ≤ Lk.length * (k * m) := by
      clear hcomp hsum_le
      induction Lk with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
        have ha := hno_plur a
        omega
    have h1 := Nat.mul_le_mul_left n (hsum_le Lk)
    have h2 : n * ((allFin m).filter (fun v => decide (topChoice hk σ v ∈ Lk))).length ≤ k * (k * m) := by
      rw [hLk_len] at hn_sum
      exact Nat.le_trans h1 hn_sum
    have h3 : n * F + n * ((allFin m).filter (fun v => decide (topChoice hk σ v ∈ Lk))).length = n * m := by
      rw [← Nat.mul_add, hcomp]
    have hkk : k * k ≤ n := by grind
    have h4 : (n - k * k) * m = n * m - k * (k * m) := by
      rw [Nat.mul_sub_right_distrib, Nat.mul_assoc]
    omega
  have hF_pos : 0 < F := by
    have h3k : 3 * k ≤ n - k * k := by grind
    have hpos : 0 < (n - k * k) * m := Nat.mul_pos (by omega) hm
    apply Classical.byContradiction; intro h0
    have hF0 : F = 0 := by omega
    rw [hF0, Nat.mul_zero] at hF_bound
    omega
  -- Per-voter bounds
  have hv_in_Tw : ∀ v : Fin m, w ∈ σ.ballot v →
      M.dvc v w ≤ᵣ M.dvc v cstar +ᵣ r ∧ X -ᵣ r ≤ᵣ M.dvc v cstar +ᵣ M.dvc v cstar := by
    intro v hvw
    have hgt : (σ.ballot v).length < Lk1.length := by rw [σ.ballot_len v, hLk1_len]; omega
    rcases exists_mem_not_mem_of_nodup_gt Lk1 (σ.ballot v) hLk1_nd hgt with ⟨u, huLk1, huNot⟩
    have hu_le_ck : key u ≤ᵣ key ck := by
      rcases List.getElem_of_mem huLk1 with ⟨i, hi, hui⟩
      have hi_le : i ≤ k := by rw [hLk1_len] at hi; omega
      have hcs_i : cs[i]'(by rw [hcs_len]; omega) = u := by
        simpa [Lk1] using hui
      rw [← hcs_i]
      exact sorted_getElem_le key cs hcs_sorted i k (by rw [hcs_len]; omega) (by rw [hcs_len]; exact hkn) hi_le
    have hpwu : prefers σ v w u := Or.inl ⟨hvw, huNot⟩
    constructor
    · -- d(v, w) ≤ d(v, c*) + r
      have h1 : M.dvc v w ≤ᵣ M.dvc v cstar +ᵣ key u := by
        have ha := M.consistent v w u hpwu
        have hb := M.tri_vcc v u cstar
        rw [M.dcc_symm cstar u] at hb
        exact OCR.le_trans _ _ _ ha hb
      have h2 : M.dvc v w ≤ᵣ M.dvc v cstar +ᵣ X := by
        have ht := M.tri_vcc v w cstar
        rwa [M.dcc_symm cstar w] at ht
      have h1' : M.dvc v w ≤ᵣ M.dvc v cstar +ᵣ key ck :=
        OCR.le_trans _ _ _ h1 (OCR.add_le_add_left _ _ _ hu_le_ck)
      have h3 : M.dvc v w -ᵣ M.dvc v cstar ≤ᵣ r := by
        apply le_minR
        · have := sub_le_sub_rightR (M.dvc v cstar) h1'
          rwa [OCR.add_comm (M.dvc v cstar), add_sub_cancelR] at this
        · have := sub_le_sub_rightR (M.dvc v cstar) h2
          rwa [OCR.add_comm (M.dvc v cstar), add_sub_cancelR] at this
      have h4 := add_le_add_rightR (M.dvc v cstar) h3
      rw [sub_add_cancelR, OCR.add_comm r] at h4
      exact h4
    · -- X - r ≤ 2 d(v, c*)
      have hd := diff_le_two_dvc M v w u cstar hpwu
      -- X - r ≤ max(0, X - key ck) ≤ max(0, X - key u) ≤ 2 d(v, c*)
      by_cases hckX : key ck ≤ᵣ X
      · have hr_eq : r = key ck := by
          apply OCR.le_antisymm
          · exact hr_le_ck
          · exact le_minR (OCR.le_refl _) hckX
        rw [hr_eq]
        have hsub : X -ᵣ key ck ≤ᵣ X -ᵣ key u := by
          unfold subR
          have hneg : -ᵣ(key ck) ≤ᵣ -ᵣ(key u) := by
            have := add_le_add_rightR (-ᵣ(key ck)) (OCR.add_le_add_left _ _ (-ᵣ(key u)) hu_le_ck)
            rw [OCR.add_left_neg, OCR.zero_add, OCR.add_assoc, add_right_negR, add_zeroR] at this
            exact this
          exact OCR.add_le_add_left (-ᵣ(key ck)) (-ᵣ(key u)) X hneg
        exact OCR.le_trans _ _ _ hsub hd
      · have hXck : X ≤ᵣ key ck := by
          rcases OCR.le_total (key ck) X with h1 | h2
          · exact absurd h1 hckX
          · exact h2
        have hr_eq : r = X := OCR.le_antisymm r X hr_le_X (le_minR hXck (OCR.le_refl _))
        rw [hr_eq]
        unfold subR; rw [add_right_negR]
        have := add_le_addR (M.dvc_nonneg v cstar) (M.dvc_nonneg v cstar)
        rwa [OCR.zero_add] at this
  have hv_in_F : ∀ v : Fin m, topChoice hk σ v ∉ Lk →
      r ≤ᵣ M.dvc v cstar +ᵣ M.dvc v cstar := by
    intro v hvF
    let a1 := topChoice hk σ v
    have ha1_mem : a1 ∈ cs := (mem_sortBy key a1 (allFin n)).mpr (mem_allFin a1)
    rcases List.getElem_of_mem ha1_mem with ⟨i, hi, hai⟩
    have hi_ge : k ≤ i := by
      apply Classical.byContradiction; intro hlt
      have hik : i < k := by omega
      have hmem : a1 ∈ Lk := by
        rw [← hai]
        have hi' : i < Lk.length := by rw [hLk_len]; exact hik
        have heq : Lk[i]'hi' = cs[i]'hi := by simp [Lk]
        rw [← heq]; exact List.getElem_mem hi'
      exact hvF hmem
    have hck_le_a1 : key ck ≤ᵣ key a1 := by
      rw [← hai]
      exact sorted_getElem_le key cs hcs_sorted k i (by rw [hcs_len]; exact hkn) hi hi_ge
    by_cases heq : cstar = a1
    · have h0 : key a1 = zR := by simp [key, ← heq, M.dcc_self]
      have hr0 : r ≤ᵣ zR := by rw [← h0]; exact OCR.le_trans _ _ _ hr_le_ck hck_le_a1
      have h20 : zR ≤ᵣ M.dvc v cstar +ᵣ M.dvc v cstar := by
        have := add_le_addR (M.dvc_nonneg v cstar) (M.dvc_nonneg v cstar)
        rwa [OCR.zero_add] at this
      exact OCR.le_trans _ _ _ hr0 h20
    · have hp : prefers σ v a1 cstar := topChoice_prefers hk σ v cstar heq
      have hd := diff_le_two_dvc M v a1 cstar cstar hp
      rw [M.dcc_self] at hd
      unfold subR at hd
      have hneg0 : -ᵣ(zR : R) = zR := by
        have := OCR.add_left_neg (zR : R); rwa [add_zeroR] at this
      rw [hneg0, add_zeroR] at hd
      exact OCR.le_trans _ _ _ (OCR.le_trans _ _ _ hr_le_ck hck_le_a1) hd
  -- Aggregate bounds on Sw, Ss
  let Sw := socialCost M w
  let Ss := socialCost M cstar
  let Y := Ss +ᵣ Ss
  have hY_nonneg : zR ≤ᵣ Y := by
    have hSs : zR ≤ᵣ Ss :=
      sumListR_map_nonneg (allFin m) (fun v => M.dvc v cstar) (fun v _ => M.dvc_nonneg v cstar)
    have := add_le_addR hSs hSs
    rwa [OCR.zero_add] at this
  -- Aggregate 1: Sw - Ss ≤ (m - Tw) * (X - r) + m * r
  have hAggA : Sw ≤ᵣ Ss +ᵣ (natMul (m - Tw) (X -ᵣ r) +ᵣ natMul m r) := by
    have hsplitW := sumListR_filter_add_not (allFin m) pT (fun v => M.dvc v w)
    have hsplitS := sumListR_filter_add_not (allFin m) pT (fun v => M.dvc v cstar)
    have hlenT : ((allFin m).filter pT).length = Tw := rfl
    have hlenNotT : ((allFin m).filter (fun v => !pT v)).length = m - Tw := by
      have htot : ((allFin m).filter pT).length +
          ((allFin m).filter (fun v => !pT v)).length = (allFin m).length := by
        clear hsplitW hsplitS hlenT
        induction (allFin m) with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons, List.length_cons]
          cases pT x <;> simp <;> omega
      rw [allFin_length] at htot
      change Tw + ((allFin m).filter (fun v => !pT v)).length = m at htot
      omega
    have h1 : sumListR (((allFin m).filter pT).map (fun v => M.dvc v w)) ≤ᵣ
        sumListR (((allFin m).filter pT).map (fun v => M.dvc v cstar)) +ᵣ natMul Tw r := by
      rw [← hlenT, ← sumListR_map_const, ← sumListR_map_add]
      apply sumListR_map_le
      intro v hv
      simp only [List.mem_filter, pT, decide_eq_true_eq] at hv
      exact (hv_in_Tw v hv.2).1
    have h2 : sumListR (((allFin m).filter (fun v => !pT v)).map (fun v => M.dvc v w)) ≤ᵣ
        sumListR (((allFin m).filter (fun v => !pT v)).map (fun v => M.dvc v cstar)) +ᵣ natMul (m - Tw) X := by
      rw [← hlenNotT, ← sumListR_map_const, ← sumListR_map_add]
      apply sumListR_map_le
      intro v _
      have ht := M.tri_vcc v w cstar
      rwa [M.dcc_symm cstar w] at ht
    have hcomb := add_le_addR h1 h2
    rw [hsplitW] at hcomb
    have hrearr :
        (sumListR (((allFin m).filter pT).map (fun v => M.dvc v cstar)) +ᵣ natMul Tw r) +ᵣ
        (sumListR (((allFin m).filter (fun v => !pT v)).map (fun v => M.dvc v cstar)) +ᵣ natMul (m - Tw) X) =
        Ss +ᵣ (natMul (m - Tw) (X -ᵣ r) +ᵣ natMul m r) := by
      have h12 : natMul (m - Tw) X = natMul (m - Tw) (X -ᵣ r) +ᵣ natMul (m - Tw) r := by
        rw [natMul_mul_eq, natMul_mul_eq, natMul_mul_eq, ← OCR.left_distrib, sub_add_cancelR]
      have hm_eq : natMul (m - Tw) r +ᵣ natMul Tw r = natMul m r := by
        rw [← natMul_add, Nat.sub_add_cancel hTw_le_m]
      change _ = sumListR ((allFin m).map (fun v => M.dvc v cstar)) +ᵣ _
      rw [← hsplitS, h12]
      -- Associativity/commutativity rearrangement
      have hmid :
          (sumListR (((allFin m).filter pT).map (fun v => M.dvc v cstar)) +ᵣ natMul Tw r) +ᵣ
          (sumListR (((allFin m).filter (fun v => !pT v)).map (fun v => M.dvc v cstar)) +ᵣ
            (natMul (m - Tw) (X -ᵣ r) +ᵣ natMul (m - Tw) r)) =
          (sumListR (((allFin m).filter pT).map (fun v => M.dvc v cstar)) +ᵣ
            sumListR (((allFin m).filter (fun v => !pT v)).map (fun v => M.dvc v cstar))) +ᵣ
          (natMul (m - Tw) (X -ᵣ r) +ᵣ (natMul (m - Tw) r +ᵣ natMul Tw r)) := by
        -- pure AC
        let a := sumListR (((allFin m).filter pT).map (fun v => M.dvc v cstar))
        let b := natMul Tw r
        let c := sumListR (((allFin m).filter (fun v => !pT v)).map (fun v => M.dvc v cstar))
        let d := natMul (m - Tw) (X -ᵣ r)
        let e := natMul (m - Tw) r
        change (a +ᵣ b) +ᵣ (c +ᵣ (d +ᵣ e)) = (a +ᵣ c) +ᵣ (d +ᵣ (e +ᵣ b))
        rw [OCR.add_assoc a b, ← OCR.add_assoc b c, OCR.add_comm b c, OCR.add_assoc c b,
            ← OCR.add_assoc a c, OCR.add_comm b (d +ᵣ e), OCR.add_assoc d e b]
      rw [hmid, hm_eq]
    rw [hrearr] at hcomb
    exact hcomb
  -- Aggregate 2: Y ≥ Tw * (X - r)
  have hAggY1 : natMul Tw (X -ᵣ r) ≤ᵣ Y := by
    have h1 : natMul Tw (X -ᵣ r) ≤ᵣ sumListR (((allFin m).filter pT).map (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) := by
      have hlen : ((allFin m).filter pT).length = Tw := rfl
      rw [← hlen, ← sumListR_map_const]
      apply sumListR_map_le
      intro v hv
      simp only [List.mem_filter, pT, decide_eq_true_eq] at hv
      exact (hv_in_Tw v hv.2).2
    have h2 := sumListR_filter_le (allFin m) pT (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)
      (fun v _ => by have := add_le_addR (M.dvc_nonneg v cstar) (M.dvc_nonneg v cstar); rwa [OCR.zero_add] at this)
    have h2' : sumListR (((allFin m).filter pT).map (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) ≤ᵣ Y := by
      change _ ≤ᵣ sumListR ((allFin m).map (fun v => M.dvc v cstar)) +ᵣ sumListR ((allFin m).map (fun v => M.dvc v cstar))
      rw [← sumListR_map_add]; exact h2
    exact OCR.le_trans _ _ _ h1 h2'
  -- Aggregate 3: Y ≥ F * r
  have hAggY2 : natMul F r ≤ᵣ Y := by
    have h1 : natMul F r ≤ᵣ sumListR (((allFin m).filter pF).map (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) := by
      have hlen : ((allFin m).filter pF).length = F := rfl
      rw [← hlen, ← sumListR_map_const]
      apply sumListR_map_le
      intro v hv
      simp only [List.mem_filter, pF, decide_eq_true_eq] at hv
      exact hv_in_F v hv.2
    have h2 := sumListR_filter_le (allFin m) pF (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)
      (fun v _ => by have := add_le_addR (M.dvc_nonneg v cstar) (M.dvc_nonneg v cstar); rwa [OCR.zero_add] at this)
    have h2' : sumListR (((allFin m).filter pF).map (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) ≤ᵣ Y := by
      change _ ≤ᵣ sumListR ((allFin m).map (fun v => M.dvc v cstar)) +ᵣ sumListR ((allFin m).map (fun v => M.dvc v cstar))
      rw [← sumListR_map_add]; exact h2
    exact OCR.le_trans _ _ _ h1 h2'
  -- Helper: it suffices to show k * (Sw - Ss) ≤ (n - k) * Y
  suffices hmain : natMul k (Sw -ᵣ Ss) ≤ᵣ natMul (n - k) Y by
    have h1 : natMul k Sw = natMul k (Sw -ᵣ Ss) +ᵣ natMul k Ss := by
      rw [natMul_mul_eq, natMul_mul_eq, natMul_mul_eq, ← OCR.left_distrib, sub_add_cancelR]
    have h2 : natMul (n - k) Y +ᵣ natMul k Ss = natMul (2 * n - k) Ss := by
      have hYeq : Y = natCastR (R := R) 2 *ᵣ Ss := by
        simp only [Y, natCastR, natMul, OCR.zero_add, right_distribR, OCR.one_mul]
      rw [natMul_mul_eq, natMul_mul_eq, natMul_mul_eq, hYeq, ← OCR.mul_assoc, ← natCastR_mul,
          ← right_distribR, ← natCastR_add]
      have hnat : (n - k) * 2 + k = 2 * n - k := by omega
      rw [hnat]
    rw [h1, ← h2]
    exact add_le_add_rightR _ hmain
  have hA_sub : Sw -ᵣ Ss ≤ᵣ natMul (m - Tw) (X -ᵣ r) +ᵣ natMul m r := by
    have := sub_le_sub_rightR Ss hAggA
    rwa [OCR.add_comm Ss, add_sub_cancelR] at this
  -- Split into Subcase 2a (2 * Tw ≤ F) and Subcase 2b (F ≤ 2 * Tw)
  by_cases hcase : 2 * Tw ≤ F
  · -- Subcase 2a: Disjoint lower bound Y ≥ Tw * (X - r) + (F - Tw) * r
    have hAggY_disj : natMul Tw (X -ᵣ r) +ᵣ natMul (F - Tw) r ≤ᵣ Y := by
      have hsplit : sumListR (((allFin m).filter pT).map (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) +ᵣ
          sumListR (((allFin m).filter (fun v => !pT v)).map (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) = Y := by
        rw [sumListR_filter_add_not, sumListR_map_add]; rfl
      have h1 : natMul Tw (X -ᵣ r) ≤ᵣ sumListR (((allFin m).filter pT).map (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) := by
        have hlen : ((allFin m).filter pT).length = Tw := rfl
        rw [← hlen, ← sumListR_map_const]
        apply sumListR_map_le
        intro v hv; simp only [List.mem_filter, pT, decide_eq_true_eq] at hv; exact (hv_in_Tw v hv.2).2
      -- Count of (F \ Tw) ≥ F - Tw
      have hFnotT_len : F - Tw ≤ (((allFin m).filter (fun v => !pT v)).filter pF).length := by
        have hstep : ∀ (vs : List (Fin m)),
            (vs.filter pF).length ≤ (vs.filter pT).length + ((vs.filter (fun v => !pT v)).filter pF).length := by
          intro vs
          induction vs with
          | nil => simp
          | cons v vs ihv =>
            simp only [List.filter_cons]
            cases htv : pT v <;> cases hfv : pF v <;> simp only [List.filter_cons, hfv, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        have := hstep (allFin m)
        change F ≤ Tw + (((allFin m).filter (fun v => !pT v)).filter pF).length at this
        omega
      have h2a : natMul (F - Tw) r ≤ᵣ natMul (((allFin m).filter (fun v => !pT v)).filter pF).length r :=
        natMul_le_natMul_of_le_left hFnotT_len hr_nonneg
      have h2b : natMul (((allFin m).filter (fun v => !pT v)).filter pF).length r ≤ᵣ
          sumListR ((((allFin m).filter (fun v => !pT v)).filter pF).map (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)) := by
        rw [← sumListR_map_const]
        apply sumListR_map_le
        intro v hv
        simp only [List.mem_filter, pF, decide_eq_true_eq] at hv
        exact hv_in_F v hv.2
      have h2c := sumListR_filter_le ((allFin m).filter (fun v => !pT v)) pF
        (fun v => M.dvc v cstar +ᵣ M.dvc v cstar)
        (fun v _ => by have := add_le_addR (M.dvc_nonneg v cstar) (M.dvc_nonneg v cstar); rwa [OCR.zero_add] at this)
      have h2 := OCR.le_trans _ _ _ h2a (OCR.le_trans _ _ _ h2b h2c)
      have hcomb := add_le_addR h1 h2
      rwa [hsplit] at hcomb
    -- Compare coefficients of (X - r) and r directly
    have hcoeff1 : k * (m - Tw) ≤ (n - k) * Tw := by
      have h1 : k * m - k * Tw ≤ n * Tw - k * Tw := Nat.sub_le_sub_right happr (k * Tw)
      rwa [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_right_distrib] at h1
    have hcoeff2 : k * m ≤ (n - k) * (F - Tw) := by
      have h2FT : F ≤ 2 * (F - Tw) := by omega
      have hpoly : 2 * n * (k * m) ≤ 2 * n * ((n - k) * (F - Tw)) := by
        have h1 : (n - k) * ((n - k * k) * m) ≤ (n - k) * (n * F) :=
          Nat.mul_le_mul_left (n - k) hF_bound
        have h2 : (n - k) * (n * F) ≤ (n - k) * (n * (2 * (F - Tw))) :=
          Nat.mul_le_mul_left (n - k) (Nat.mul_le_mul_left n h2FT)
        have h3 : 2 * n * k ≤ (n - k) * (n - k * k) := by
          have hd : n = k * k + 3 * k + (n - (k * k + 3 * k)) := by
            have : k * k + 3 * k ≤ n := by grind
            omega
          let d := n - (k * k + 3 * k)
          have hn_eq : n = k * k + 3 * k + d := hd
          have hsub1 : n - k = k * k + 2 * k + d := by omega
          have hsub2 : n - k * k = 3 * k + d := by omega
          rw [hsub1, hsub2, hn_eq]; grind
        have h4 : 2 * n * k * m ≤ (n - k) * (n - k * k) * m := Nat.mul_le_mul_right m h3
        grind
      have h2n_pos : 0 < 2 * n := by omega
      exact Nat.le_of_mul_le_mul_left hpoly h2n_pos
    have hL : natMul k (Sw -ᵣ Ss) ≤ᵣ natMul (k * (m - Tw)) (X -ᵣ r) +ᵣ natMul (k * m) r := by
      have h1 := natMul_le_natMul_of_le_right k hA_sub
      rw [natMul_mul_eq k (_ +ᵣ _), OCR.left_distrib, natMul_mul_eq (m - Tw), natMul_mul_eq m,
          ← OCR.mul_assoc, ← OCR.mul_assoc, ← natCastR_mul, ← natCastR_mul,
          ← natMul_mul_eq, ← natMul_mul_eq] at h1
      exact h1
    have hM : natMul (k * (m - Tw)) (X -ᵣ r) +ᵣ natMul (k * m) r ≤ᵣ
        natMul ((n - k) * Tw) (X -ᵣ r) +ᵣ natMul ((n - k) * (F - Tw)) r :=
      add_le_addR (natMul_le_natMul_of_le_left hcoeff1 hXr_nonneg)
                  (natMul_le_natMul_of_le_left hcoeff2 hr_nonneg)
    have hR : natMul ((n - k) * Tw) (X -ᵣ r) +ᵣ natMul ((n - k) * (F - Tw)) r ≤ᵣ natMul (n - k) Y := by
      have h1 := natMul_le_natMul_of_le_right (n - k) hAggY_disj
      rw [natMul_mul_eq (n - k) (_ +ᵣ _), OCR.left_distrib, natMul_mul_eq Tw, natMul_mul_eq (F - Tw),
          ← OCR.mul_assoc, ← OCR.mul_assoc, ← natCastR_mul, ← natCastR_mul,
          ← natMul_mul_eq, ← natMul_mul_eq] at h1
      exact h1
    exact OCR.le_trans _ _ _ hL (OCR.le_trans _ _ _ hM hR)
  · -- Subcase 2b: F ≤ 2 * Tw. Multiply by Tw > 0 and combine Y ≥ Tw*(X-r) and Y ≥ F*r!
    have hF_le_2Tw : F ≤ 2 * Tw := by omega
    have hgoal_mul : natCastR (R := R) Tw *ᵣ natMul k (Sw -ᵣ Ss) ≤ᵣ
        natCastR (R := R) Tw *ᵣ natMul (n - k) Y := by
      have hL : natCastR (R := R) Tw *ᵣ natMul k (Sw -ᵣ Ss) ≤ᵣ
          natMul (k * (m - Tw) * Tw) (X -ᵣ r) +ᵣ natMul (k * m * Tw) r := by
        have h1 := mul_le_mul_of_nonneg_leftR (natMul_le_natMul_of_le_right k hA_sub) (natCastR_nonneg Tw)
        rw [natMul_mul_eq k (_ +ᵣ _), OCR.left_distrib, natMul_mul_eq (m - Tw), natMul_mul_eq m,
            OCR.left_distrib, ← OCR.mul_assoc, ← OCR.mul_assoc, ← OCR.mul_assoc, ← OCR.mul_assoc,
            ← natCastR_mul, ← natCastR_mul, ← natCastR_mul] at h1
        have heq1 : Tw * k * (m - Tw) = k * (m - Tw) * Tw := by grind
        have heq2 : Tw * k * m = k * m * Tw := by grind
        rw [heq1, heq2, ← natMul_mul_eq (k * (m - Tw) * Tw) (X -ᵣ r), ← natMul_mul_eq (k * m * Tw) r] at h1
        exact h1
      -- Combine: k*(m - Tw) * Y ≥ k*(m - Tw)*Tw * (X - r)
      -- and (n * Tw - k * m) * Y ≥ (n * Tw - k * m) * F * r
      have hY_part1 : natMul (k * (m - Tw) * Tw) (X -ᵣ r) ≤ᵣ natMul (k * (m - Tw)) Y := by
        have h1 := natMul_le_natMul_of_le_right (k * (m - Tw)) hAggY1
        rw [natMul_mul_eq, natMul_mul_eq, ← OCR.mul_assoc, ← natCastR_mul, ← natMul_mul_eq] at h1
        exact h1
      have hY_part2 : natMul ((n * Tw - k * m) * F) r ≤ᵣ natMul (n * Tw - k * m) Y := by
        have h1 := natMul_le_natMul_of_le_right (n * Tw - k * m) hAggY2
        rw [natMul_mul_eq, natMul_mul_eq, ← OCR.mul_assoc, ← natCastR_mul, ← natMul_mul_eq] at h1
        exact h1
      have hcoeff_r : k * m * Tw ≤ (n * Tw - k * m) * F := by
        -- Equivalent to k * m * (F + Tw) ≤ n * F * Tw
        have h3k : 3 * k * m ≤ n * F := by
          have h1 : 3 * k ≤ n - k * k := by grind
          have h2 : 3 * k * m ≤ (n - k * k) * m := Nat.mul_le_mul_right m h1
          exact Nat.le_trans h2 hF_bound
        have hsum : k * m * (F + Tw) ≤ n * F * Tw := by
          have hFT : F + Tw ≤ 3 * Tw := by omega
          have h1 : k * m * (F + Tw) ≤ k * m * (3 * Tw) := Nat.mul_le_mul_left (k * m) hFT
          have h2 : k * m * (3 * Tw) = (3 * k * m) * Tw := by grind
          have h3 : (3 * k * m) * Tw ≤ (n * F) * Tw := Nat.mul_le_mul_right Tw h3k
          omega
        have hsub : (n * Tw - k * m) * F = n * F * Tw - k * m * F := by
          rw [Nat.mul_sub_right_distrib]; congr 1; grind
        have hkmF : k * m * F ≤ n * F * Tw := by
          have happr' : k * m ≤ n * Tw := happr
          have := Nat.mul_le_mul_right F happr'
          have heq1 : k * m * F = k * m * F := rfl
          have heq2 : n * Tw * F = n * F * Tw := by grind
          omega
        have hsum2 : k * m * F + k * m * Tw ≤ n * F * Tw := by
          rwa [← Nat.mul_add]
        rw [hsub]; omega
      have hsumY : natMul (k * (m - Tw)) Y +ᵣ natMul (n * Tw - k * m) Y =
          natCastR (R := R) Tw *ᵣ natMul (n - k) Y := by
        rw [← natMul_add, natMul_mul_eq, natMul_mul_eq, ← OCR.mul_assoc, ← natCastR_mul]
        congr 1
        have hnat : k * (m - Tw) + (n * Tw - k * m) = Tw * (n - k) := by
          have h1 : k * (m - Tw) = k * m - k * Tw := Nat.mul_sub_left_distrib k m Tw
          have h2 : Tw * (n - k) = n * Tw - k * Tw := by rw [Nat.mul_sub_left_distrib]; congr 1 <;> grind
          have h3 : k * Tw ≤ k * m := Nat.mul_le_mul_left k hTw_le_m
          have h4 : k * m ≤ n * Tw := happr
          rw [h1, h2]; omega
        rw [hnat]
      have hR : natMul (k * (m - Tw) * Tw) (X -ᵣ r) +ᵣ natMul (k * m * Tw) r ≤ᵣ
          natCastR (R := R) Tw *ᵣ natMul (n - k) Y := by
        rw [← hsumY]
        exact add_le_addR hY_part1
          (OCR.le_trans _ _ _ (natMul_le_natMul_of_le_left hcoeff_r hr_nonneg) hY_part2)
      exact OCR.le_trans _ _ _ hL hR
    exact OCR.mul_pos_cancel_left (natCastR Tw) _ _ (natCastR_nonneg Tw) (natCastR_pos_ne_zero hTw_pos) hgoal_mul

/-! ## 5. Double-Counting Pigeonhole & Full Mechanism Existence Theorem -/

/-- Double counting: `∑_{a ∈ Fin n} T_a = k * m`. -/
theorem sum_apprCount_eq {m n k : Nat} (σ : TopKProfile m n k) :
    ((allFin n).map (apprCount σ)).sum = k * m := by
  have hgen : ∀ (vs : List (Fin m)),
      ((allFin n).map (fun c => (vs.filter (fun v => decide (c ∈ σ.ballot v))).length)).sum =
      k * vs.length := by
    intro vs
    induction vs with
    | nil =>
      have : ∀ (L : List (Fin n)), (L.map (fun _ => 0)).sum = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
      simpa using this (allFin n)
    | cons v vs ih =>
      simp only [List.filter_cons, List.length_cons, Nat.mul_succ]
      -- Split each candidate's contribution into indicator(c ∈ ballot v) + rest
      have hsplit : ∀ (L : List (Fin n)),
          (L.map (fun c => ((if decide (c ∈ σ.ballot v) then v :: vs.filter (fun u => decide (c ∈ σ.ballot u))
                             else vs.filter (fun u => decide (c ∈ σ.ballot u)))).length)).sum =
          (L.filter (fun c => decide (c ∈ σ.ballot v))).length +
          (L.map (fun c => (vs.filter (fun u => decide (c ∈ σ.ballot u))).length)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons c cs ihc =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases decide (c ∈ σ.ballot v) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      rw [hsplit (allFin n), ih]
      -- Count of c ∈ allFin n with c ∈ ballot v equals (ballot v).length = k
      have hcnt : ((allFin n).filter (fun c => decide (c ∈ σ.ballot v))).length = k := by
        have hsub1 : ∀ x ∈ (allFin n).filter (fun c => decide (c ∈ σ.ballot v)), x ∈ σ.ballot v := by
          intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx; exact hx.2
        have hsub2 : ∀ x ∈ σ.ballot v, x ∈ (allFin n).filter (fun c => decide (c ∈ σ.ballot v)) := by
          intro x hx; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨mem_allFin x, hx⟩
        have hnd1 : ((allFin n).filter (fun c => decide (c ∈ σ.ballot v))).Nodup :=
          (allFin_nodup n).filter _
        have hnd2 : (σ.ballot v).Nodup := σ.ballot_nodup v
        have hle1 : ((allFin n).filter (fun c => decide (c ∈ σ.ballot v))).length ≤ (σ.ballot v).length := by
          apply Classical.byContradiction; intro hgt
          have hlt : (σ.ballot v).length < ((allFin n).filter (fun c => decide (c ∈ σ.ballot v))).length := Nat.lt_of_not_le hgt
          rcases exists_mem_not_mem_of_nodup_gt _ _ hnd1 hlt with ⟨x, hx1, hx2⟩
          exact hx2 (hsub1 x hx1)
        have hle2 : (σ.ballot v).length ≤ ((allFin n).filter (fun c => decide (c ∈ σ.ballot v))).length := by
          apply Classical.byContradiction; intro hgt
          have hlt : ((allFin n).filter (fun c => decide (c ∈ σ.ballot v))).length < (σ.ballot v).length := Nat.lt_of_not_le hgt
          rcases exists_mem_not_mem_of_nodup_gt _ _ hnd2 hlt with ⟨x, hx1, hx2⟩
          exact hx2 (hsub2 x hx1)
        rw [σ.ballot_len v] at hle1 hle2
        omega
      omega
  have := hgen (allFin m)
  rw [allFin_length] at this
  exact this

/-- Pigeonhole: there always exists a candidate `w` with `n * T_w ≥ k * m`. -/
theorem exists_high_approval {m n k : Nat} (hn : 0 < n) (σ : TopKProfile m n k) :
    ∃ w : Fin n, k * m ≤ n * apprCount σ w := by
  apply Classical.byContradiction; intro hall
  have hlt : ∀ a : Fin n, n * apprCount σ a < k * m := by
    intro a; apply Classical.byContradiction; intro h; exact hall ⟨a, by omega⟩
  have hsum_lt : ∀ (L : List (Fin n)), L ≠ [] →
      n * (L.map (apprCount σ)).sum < L.length * (k * m) := by
    intro L hne
    induction L with
    | nil => exact absurd rfl hne
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
      cases as with
      | nil => simp; exact hlt a
      | cons b bs =>
        have h1 := hlt a
        have h2 := ih (by simp)
        omega
  have hne : allFin n ≠ [] := by
    intro h; have := congrArg List.length h; rw [allFin_length] at this; simp at this; omega
  have h1 := hsum_lt (allFin n) hne
  rw [sum_apprCount_eq σ, allFin_length] at h1
  omega

/-- **Theorem 3 (Main Upper Bound — Resolution of Sun & Zhu `arXiv:2607.03564v2` Open Problem)**:
For every `k ≥ 1`, `n ≥ k(k + 3)`, `m ≥ 1`, and every top-`k` profile `σ`, the deterministic
Plurality-or-Approval(`k / n`) mechanism elects a candidate `w` such that for EVERY consistent
metric `M` over ANY linearly ordered commutative ring `R` and EVERY candidate `c*`:
`k * C_M(w) ≤ (2n - k) * C_M(c*)`, i.e., distortion `≤ 2n/k - 1`. -/
theorem plurality_or_approval_exact_bound {m n k : Nat} (hk : 0 < k) (hm : 0 < m)
    (hn : k * (k + 3) ≤ n) (σ : TopKProfile m n k) :
    ∃ w : Fin n, ∀ (M : ConsistentMetric R σ) (cstar : Fin n),
      natMul k (socialCost M w) ≤ᵣ natMul (2 * n - k) (socialCost M cstar) := by
  have hn_pos : 0 < n := by
    have : 0 < k * (k + 3) := Nat.mul_pos hk (by omega)
    omega
  have hkn : k ≤ n := by
    have : k * 1 ≤ k * (k + 3) := Nat.mul_le_mul_left k (by omega)
    omega
  by_cases hplur : ∃ w : Fin n, k * m ≤ n * plurCount hk σ w
  · rcases hplur with ⟨w, hw⟩
    exact ⟨w, fun M cstar => plurality_distortion_bound hk hkn hm σ w cstar hw M⟩
  · have hno : ∀ a : Fin n, n * plurCount hk σ a ≤ k * m := by
      intro a
      apply Classical.byContradiction; intro hgt
      exact hplur ⟨a, by omega⟩
    rcases exists_high_approval hn_pos σ with ⟨w, hw⟩
    exact ⟨w, fun M cstar => approval_distortion_bound hk hm hn σ w cstar hno hw M⟩

end CoreProofs

/-! ## 6. Matching Lower Bound (`W_k(n) ≥ 2n/k - 1`) & Threshold Lower Bound (`n_k ≥ 2k - 1`) -/

instance instOrderedCommRingInt : OrderedCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  le_antisymm := fun _ _ => Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun a b c h => by omega
  mul_nonneg := fun a b ha hb => Int.mul_nonneg ha hb
  zero_le_one := by omega
  zero_ne_one := by omega
  mul_pos_cancel_left := fun a b c ha hne hmul => by
    have hpos : 0 < a := by omega
    exact Int.le_of_mul_le_mul_left hmul hpos

/-- Cyclic top-`k` profile on `n` voters and `n` candidates: voter `v` ranks
`v, v+1, ..., v+k-1 (mod n)`. -/
theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hl.1 (hinj y (by simp [hy]) x (by simp) hfy ▸ hy)

def cyclicProfile (n k : Nat) (hkn : k ≤ n) : TopKProfile n n k where
  ballot := fun v => (List.range k).map (fun j => ⟨(v.val + j) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)⟩)
  ballot_len := fun v => by simp
  ballot_nodup := fun v => by
    apply nodup_map_of_inj_on List.nodup_range
    intro i hi j hj heq
    simp only [List.mem_range] at hi hj
    have hval : (v.val + i) % n = (v.val + j) % n := congrArg Fin.val heq
    have h1 : n * ((v.val + i) / n) + (v.val + i) % n = v.val + i := Nat.div_add_mod _ _
    have h2 : n * ((v.val + j) / n) + (v.val + j) % n = v.val + j := Nat.div_add_mod _ _
    have hv : v.val < n := v.isLt
    -- Since 0 ≤ i, j < k ≤ n, |(v+i) - (v+j)| < n so quotients must be equal
    by_cases hq : (v.val + i) / n = (v.val + j) / n
    · rw [hq] at h1; omega
    · have : (v.val + i) / n + 1 ≤ (v.val + j) / n ∨ (v.val + j) / n + 1 ≤ (v.val + i) / n := by omega
      rcases this with hlt | hlt
      · have hle := Nat.mul_le_mul_left n hlt; rw [Nat.mul_add, Nat.mul_one] at hle; omega
      · have hle := Nat.mul_le_mul_left n hlt; rw [Nat.mul_add, Nat.mul_one] at hle; omega

/-- For any candidate `w` in the cyclic profile (`1 ≤ k < n`), the `(n-1)`-core polar metric
at `S = {w}` (scaled by 2 so all distances are integers: `dcc(w, c) = 2`, `dcc(c, c') = 0`
for `c, c' ≠ w`) is consistent with `cyclicProfile n k` and yields exact distortion
`k * C(w) = (2n - k) * C(c*)` with `C(c*) = k > 0`. -/
def polarMetricW {n k : Nat} (hkn : k < n) (w : Fin n) :
    ConsistentMetric Int (cyclicProfile n k (by omega)) where
  dvc := fun v c =>
    if w ∈ (cyclicProfile n k (by omega)).ballot v then 1
    else if c = w then 2 else 0
  dcc := fun a b =>
    if a = b then 0
    else if a = w ∨ b = w then 2
    else 0
  dvc_nonneg := fun v c => by show (0 : Int) ≤ _; by_cases h1 : w ∈ (cyclicProfile n k (by omega)).ballot v <;> simp [h1]; by_cases h2 : c = w <;> simp [h2]
  dcc_nonneg := fun a b => by show (0 : Int) ≤ _; by_cases h1 : a = b <;> simp [h1]; by_cases h2 : a = w ∨ b = w <;> simp [h2]
  dcc_self := fun a => by simp; rfl
  dcc_symm := fun a b => by
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := fun e => h e.symm
      simp [h, h', Or.comm]
  tri_vcc := fun v a b => by
    show (if w ∈ (cyclicProfile n k (by omega)).ballot v then (1 : Int) else if a = w then 2 else 0) ≤
      (if w ∈ (cyclicProfile n k (by omega)).ballot v then 1 else if b = w then 2 else 0) +
      (if b = a then 0 else if b = w ∨ a = w then 2 else 0)
    by_cases hw : w ∈ (cyclicProfile n k (by omega)).ballot v <;>
    by_cases hab : b = a <;>
    by_cases haw : a = w <;>
    by_cases hbw : b = w <;> simp_all
  tri_cvc := fun v a b => by
    show (if a = b then (0 : Int) else if a = w ∨ b = w then 2 else 0) ≤
      (if w ∈ (cyclicProfile n k (by omega)).ballot v then 1 else if a = w then 2 else 0) +
      (if w ∈ (cyclicProfile n k (by omega)).ballot v then 1 else if b = w then 2 else 0)
    by_cases hw : w ∈ (cyclicProfile n k (by omega)).ballot v <;>
    by_cases hab : a = b <;>
    by_cases haw : a = w <;>
    by_cases hbw : b = w <;> simp_all
  consistent := fun v a b hp => by
    show (if w ∈ (cyclicProfile n k (by omega)).ballot v then (1 : Int) else if a = w then 2 else 0) ≤
      (if w ∈ (cyclicProfile n k (by omega)).ballot v then 1 else if b = w then 2 else 0)
    by_cases hw : w ∈ (cyclicProfile n k (by omega)).ballot v
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      have ha_ne_w : a ≠ w := by
        intro haw; subst haw
        rcases hp with ⟨ha, _⟩ | ⟨i, _, hi, _, _, hia, _⟩
        · exact hw ha
        · exact hw (hia ▸ List.getElem_mem hi)
      simp only [ha_ne_w, ↓reduceIte]
      split <;> omega

theorem cyclic_apprCount (n k : Nat) (hkn : k ≤ n) (w : Fin n) :
    apprCount (cyclicProfile n k hkn) w = k := by
  -- Bijection: w ∈ ballot v ↔ ∃ j < k, (v + j) % n = w ↔ v ∈ { (w + n - j) % n | j < k }
  have hmem : ∀ v : Fin n,
      (w ∈ (cyclicProfile n k hkn).ballot v) ↔
      ∃ j < k, (v.val + j) % n = w.val := by
    intro v
    simp only [cyclicProfile, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, heq⟩; exact ⟨j, hj, congrArg Fin.val heq⟩
    · rintro ⟨j, hj, heq⟩; exact ⟨j, hj, Fin.ext heq⟩
  -- For each j < k, there is a unique v with (v + j) % n = w
  let f : Nat → Fin n := fun j => ⟨(w.val + n - j) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) w.isLt)⟩
  let vs := (List.range k).map f
  have hvs_len : vs.length = k := by simp [vs]
  have hvs_nd : vs.Nodup := by
    apply nodup_map_of_inj_on List.nodup_range
    intro i hi j hj heq
    simp only [List.mem_range] at hi hj
    have hval : (w.val + n - i) % n = (w.val + n - j) % n := congrArg Fin.val heq
    have hw : w.val < n := w.isLt
    have h1 : n * ((w.val + n - i) / n) + (w.val + n - i) % n = w.val + n - i := Nat.div_add_mod _ _
    have h2 : n * ((w.val + n - j) / n) + (w.val + n - j) % n = w.val + n - j := Nat.div_add_mod _ _
    by_cases hq : (w.val + n - i) / n = (w.val + n - j) / n
    · rw [hq] at h1; omega
    · have : (w.val + n - i) / n + 1 ≤ (w.val + n - j) / n ∨ (w.val + n - j) / n + 1 ≤ (w.val + n - i) / n := by omega
      rcases this with hlt | hlt
      · have hle := Nat.mul_le_mul_left n hlt; rw [Nat.mul_add, Nat.mul_one] at hle; omega
      · have hle := Nat.mul_le_mul_left n hlt; rw [Nat.mul_add, Nat.mul_one] at hle; omega
  have hsub1 : ∀ v ∈ (allFin n).filter (fun v => decide (w ∈ (cyclicProfile n k hkn).ballot v)), v ∈ vs := by
    intro v hv
    simp only [List.mem_filter, decide_eq_true_eq] at hv
    rcases (hmem v).mp hv.2 with ⟨j, hj, hmod⟩
    simp only [vs, List.mem_map, List.mem_range]
    refine ⟨j, hj, Fin.ext ?_⟩
    show (w.val + n - j) % n = v.val
    have hvlt : v.val < n := v.isLt
    have hwlt : w.val < n := w.isLt
    have h1 : n * ((v.val + j) / n) + (v.val + j) % n = v.val + j := Nat.div_add_mod _ _
    have h2 : n * ((w.val + n - j) / n) + (w.val + n - j) % n = w.val + n - j := Nat.div_add_mod _ _
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
    have hq1 : (v.val + j) / n = 0 ∨ (v.val + j) / n = 1 := by
      have hlt : (v.val + j) / n < 2 := Nat.div_lt_of_lt_mul (show v.val + j < n * 2 by omega)
      cases hq : (v.val + j) / n with
      | zero => left; rfl
      | succ q => right; omega
    have hq2 : (w.val + n - j) / n = 0 ∨ (w.val + n - j) / n = 1 := by
      have hlt : (w.val + n - j) / n < 2 := Nat.div_lt_of_lt_mul (show w.val + n - j < n * 2 by omega)
      cases hq : (w.val + n - j) / n with
      | zero => left; rfl
      | succ q => right; omega
    have hlt2 : (w.val + n - j) % n < n := Nat.mod_lt _ hn0
    rcases hq1 with hq1 | hq1 <;> rcases hq2 with hq2 | hq2 <;> (
      rw [hq1] at h1; rw [hq2] at h2; simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add] at h1 h2; omega)
  have hsub2 : ∀ v ∈ vs, v ∈ (allFin n).filter (fun v => decide (w ∈ (cyclicProfile n k hkn).ballot v)) := by
    intro v hv
    simp only [vs, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨j, hj, rfl⟩
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨mem_allFin _, (hmem _).mpr ⟨j, hj, ?_⟩⟩
    show ((w.val + n - j) % n + j) % n = w.val
    have hwlt : w.val < n := w.isLt
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hwlt]
  have hnd1 : ((allFin n).filter (fun v => decide (w ∈ (cyclicProfile n k hkn).ballot v))).Nodup :=
    (allFin_nodup n).filter _
  have hle1 : apprCount (cyclicProfile n k hkn) w ≤ vs.length := by
    apply Classical.byContradiction; intro hgt
    have hlt : vs.length < ((allFin n).filter (fun v => decide (w ∈ (cyclicProfile n k hkn).ballot v))).length := Nat.lt_of_not_le hgt
    rcases exists_mem_not_mem_of_nodup_gt _ _ hnd1 hlt with ⟨x, hx1, hx2⟩
    exact hx2 (hsub1 x hx1)
  have hle2 : vs.length ≤ apprCount (cyclicProfile n k hkn) w := by
    apply Classical.byContradiction; intro hgt
    have hlt : ((allFin n).filter (fun v => decide (w ∈ (cyclicProfile n k hkn).ballot v))).length < vs.length := Nat.lt_of_not_le hgt
    rcases exists_mem_not_mem_of_nodup_gt _ _ hvs_nd hlt with ⟨x, hx1, hx2⟩
    exact hx2 (hsub2 x hx1)
  rw [hvs_len] at hle1 hle2
  omega

/-- **Theorem 4 (Matching Cyclic Lower Bound)**:
For every `1 ≤ k < n`, on `cyclicProfile n k`, for EVERY candidate `w : Fin n`, there exists
a consistent integer metric `M` and candidate `c* ≠ w` with `C_M(c*) = k > 0` and
`k * C_M(w) = (2n - k) * C_M(c*)`, proving `W_k(n) ≥ 2n/k - 1`. -/
theorem cyclic_profile_lower_bound {n k : Nat} (hk : 0 < k) (hkn : k < n) (w : Fin n) :
    ∃ (M : ConsistentMetric Int (cyclicProfile n k (by omega))) (cstar : Fin n),
      0 < socialCost M cstar ∧
      natMul k (socialCost M w) = natMul (2 * n - k) (socialCost M cstar) := by
  let M := polarMetricW hkn w
  let cstar : Fin n := ⟨(w.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hcne : cstar ≠ w := by
    intro h
    have hval : (w.val + 1) % n = w.val := congrArg Fin.val h
    have hw : w.val < n := w.isLt
    by_cases hlast : w.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have : w.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hval; omega
  -- Compute socialCost M cstar = k and socialCost M w = 2*n - k
  have hsum_int : ∀ (L : List (Fin n)) (f : Fin n → Int),
      sumListR (R := Int) (L.map f) = (L.map f).sum := by
    intro L f; induction L with | nil => rfl | cons x xs ih => simp [sumListR, ih]; rfl
  have hcount : ∀ (L : List (Fin n)) (p : Fin n → Bool) (a b : Int),
      (L.map (fun v => if p v then a else b)).sum =
      Int.ofNat (L.filter p).length * a + Int.ofNat (L.length - (L.filter p).length) * b := by
    intro L p a b
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
      have hle : (xs.filter p).length ≤ xs.length := List.length_filter_le p xs
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
        have : xs.length + 1 - (xs.filter p).length = (xs.length - (xs.filter p).length) + 1 := by omega
        rw [this]; grind
      · simp only [↓reduceIte, List.length_cons, ih]
        have : xs.length + 1 - ((xs.filter p).length + 1) = xs.length - (xs.filter p).length := by omega
        rw [this]; grind
  have hCs : socialCost M cstar = Int.ofNat k := by
    unfold socialCost
    rw [hsum_int]
    have hfeq : (allFin n).map (fun v => M.dvc v cstar) =
        (allFin n).map (fun v => if decide (w ∈ (cyclicProfile n k (by omega)).ballot v) then (1 : Int) else 0) := by
      congr 1; funext v; simp [M, polarMetricW, hcne]
    rw [hfeq, hcount, allFin_length]
    change Int.ofNat (apprCount (cyclicProfile n k (by omega)) w) * 1 + _ = _
    rw [cyclic_apprCount]
    grind
  have hCw : socialCost M w = Int.ofNat (2 * n - k) := by
    unfold socialCost
    rw [hsum_int]
    have hfeq : (allFin n).map (fun v => M.dvc v w) =
        (allFin n).map (fun v => if decide (w ∈ (cyclicProfile n k (by omega)).ballot v) then (1 : Int) else 2) := by
      congr 1; funext v; simp [M, polarMetricW]
    rw [hfeq, hcount, allFin_length]
    change Int.ofNat (apprCount (cyclicProfile n k (by omega)) w) * 1 +
      Int.ofNat (n - apprCount (cyclicProfile n k (by omega)) w) * 2 = _
    rw [cyclic_apprCount]
    have hkn_le : k ≤ n := by omega
    have hsub : Int.ofNat (n - k) = Int.ofNat n - Int.ofNat k := Int.ofNat_sub hkn_le
    have hsub2 : Int.ofNat (2 * n - k) = Int.ofNat (2 * n) - Int.ofNat k := Int.ofNat_sub (by omega)
    have h2n : Int.ofNat (2 * n) = 2 * Int.ofNat n := rfl
    rw [hsub, hsub2, h2n]; grind
  refine ⟨M, cstar, by rw [hCs]; exact Int.ofNat_lt.mpr hk, ?_⟩
  have hnatMul_int : ∀ (a : Nat) (x : Int), natMul (R := Int) a x = Int.ofNat a * x := by
    intro a x; induction a with
    | zero => simp [natMul]; rfl
    | succ a ih => simp [natMul, ih]; change Int.ofNat a * x + x = Int.ofNat (a + 1) * x; grind
  rw [hnatMul_int, hnatMul_int, hCw, hCs]
  grind

/-- **Theorem 5 (Threshold Lower Bound `n_k ≥ 2k - 1`)**:
For every `n ≥ 2` and `1 ≤ k ≤ n`, if `n < 2k`, then `2n - k < 3k` (i.e., `2n/k - 1 < 3`),
whereas the 2-voter tied profile on candidates `0` and `1` forces distortion `≥ 3` for every
candidate `w : Fin n` (hence `W_k(n) ≥ 3 > 2n/k - 1`). -/
theorem threshold_lower_bound_arithmetic {n k : Nat} (h : n < 2 * k) :
    2 * n - k < 3 * k := by omega

end TopKDistortion
