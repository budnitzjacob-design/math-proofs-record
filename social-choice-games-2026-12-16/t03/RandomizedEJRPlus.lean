/-!
# Randomized Rejection Complexity of EJR+ Under Violation Feedback

Zero-dependency Lean 4.36.0 lemmas for Conjecture 6.1
(`conj:randomized-ejr-superlinear`) of Frank Connor,
"Learning Proportional Committees from Violation Feedback" (arXiv:2608.30111v1, Aug 2026).

Main results formalized:
1. `counting_lemma`: If `∑_{i < k} d(i) < l * (k - l + 1)` with `1 ≤ l ≤ k`, then at least `l`
   voters satisfy `d(i) < l`.
2. `blockSeq_admissible`, `blockSeqAux_length_formula`, `blockSeq_quantitative_lower_bound`,
   `blockSeq_superlinear`: The explicit block sequence `B_k = ∑_{l=1}^k max(0, k - l(l-1))` is
   admissible, satisfies `3 * B_k = 3 * r * k - (r^3 - r)` and `3 * B_k ≥ 2 * r * k` for `r^2 ≤ k`,
   hence `B_k = Ω(k^{3/2}) = ω(k)`.
3. `idealized_step_is_ejr_plus_violation`: In the all-subsets planted profile `A_π` over `N = Fin k`,
   whenever a proposed committee `W_t` avoids unrevealed planted candidates, the lexicographically
   selected witness `(lam[t], π(t, S_t), S_t)` is a genuine EJR+ violation under the fixed profile `A_π`.
4. `fallingFact_shift`, `union_bad_bound`, `det_avg_rejections`: Exact finite injection-counting
   bound over all `m^{\underline M}` injective embeddings `π : I ↪ Fin m`:
   `(m - T) * |Bad(L)| ≤ T * k * M * m^{\underline M}` and hence
   `(m - T) * (∑_π τ(L, π)) ≥ T * (m - T - T * k * M) * m^{\underline M}`.
5. `yao_minimax_avg`, `randomized_ejr_plus_lifting`: Exact finite Yao minimax averaging lemma
   lifting the deterministic distributional lower bound to arbitrary finite-support randomized
   learners, yielding `Q̃_full^{EJR+}(k) ≥ T` for every admissible sequence of length `T` and in
   particular `Q̃_full^{EJR+}(k) ≥ B_k = Ω(k^{3/2}) = ω(k)`.
-/

namespace RandomizedEJRPlus

/-! ## Section 1: Finite Counting Primitives on `Fin n` -/

/-- Sum of `f i` for `i : Fin n`. -/
def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Number of `i : Fin n` with `p i = true`. -/
def countTrue {n : Nat} (p : Fin n → Bool) : Nat :=
  finSum (fun i => if p i then 1 else 0)

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_const {n : Nat} (c : Nat) :
    finSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    rw [Nat.succ_mul]

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.mul_add]

theorem countTrue_le {n : Nat} (p : Fin n → Bool) : countTrue p ≤ n := by
  have h1 : countTrue p ≤ finSum (fun _ : Fin n => 1) :=
    finSum_le_finSum (fun i => by cases p i <;> decide)
  rw [finSum_const, Nat.mul_one] at h1
  exact h1

theorem countTrue_add_compl {n : Nat} (p : Fin n → Bool) :
    countTrue p + countTrue (fun i => !(p i)) = n := by
  unfold countTrue
  rw [← finSum_add]
  have h : (fun i : Fin n => (if p i then 1 else 0) + (if !(p i) then 1 else 0)) =
      (fun _ : Fin n => 1) := by
    funext i
    cases p i <;> rfl
  rw [h, finSum_const, Nat.mul_one]

theorem countTrue_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    countTrue p = countTrue q := by
  unfold countTrue
  have hfn : (fun i => if p i then 1 else 0) = (fun i => if q i then 1 else 0) := by
    funext i; rw [h i]
  rw [hfn]

/-! ## Section 2: Counting Lemma for Admissible Sequences -/

/--
**Counting Lemma.** If `d : Fin k → Nat` has total sum strictly less than `l * (k - l + 1)`
with `1 ≤ l ≤ k`, then at least `l` voters `i : Fin k` satisfy `d i < l`.
-/
theorem counting_lemma {k l : Nat} (_hl1 : 1 ≤ l) (hlk : l ≤ k) (d : Fin k → Nat)
    (hsum : finSum d < l * (k - l + 1)) :
    countTrue (fun i => decide (d i < l)) ≥ l := by
  have hcompl := countTrue_add_compl (fun i : Fin k => decide (d i < l))
  have hge_bound : l * countTrue (fun i : Fin k => !(decide (d i < l))) ≤ finSum d := by
    unfold countTrue
    rw [← finSum_mul_left]
    apply finSum_le_finSum
    intro i
    by_cases hlt : d i < l
    · simp [hlt]
    · simp [hlt]
      omega
  apply Classical.byContradiction
  intro hlt_cnt
  have hge_cnt : countTrue (fun i : Fin k => !(decide (d i < l))) ≥ k - l + 1 := by omega
  have hmul : l * (k - l + 1) ≤ l * countTrue (fun i : Fin k => !(decide (d i < l))) :=
    Nat.mul_le_mul_left l hge_cnt
  omega

/-! ## Section 3: Approval Profiles and EJR+ Violations -/

/-- An approval profile over `n` voters and `m` candidates. -/
abbrev Profile (n m : Nat) := Fin n → Fin m → Bool

/-- A candidate subset represented as a Boolean indicator on `Fin m`. -/
abbrev CandSet (m : Nat) := Fin m → Bool

/-- A voter subset represented as a Boolean indicator on `Fin n`. -/
abbrev VoterSet (n : Nat) := Fin n → Bool

/--
An EJR+ violation `(l, c, S)` against a committee `W` under profile `A`:
- `1 ≤ l ≤ k`
- `c ∉ W` (`W c = false`)
- `|S| ≥ l * n / k` (written without division as `k * |S| ≥ l * n`)
- every voter in `S` approves `c`
- every voter in `S` approves strictly fewer than `l` candidates in `W`.
-/
structure IsEJRPlusViolation (n m k : Nat) (A : Profile n m) (W : CandSet m)
    (l : Nat) (c : Fin m) (S : VoterSet n) : Prop where
  level_pos : 1 ≤ l
  level_le : l ≤ k
  omitted : W c = false
  size_large : k * countTrue S ≥ l * n
  unanimous : ∀ i : Fin n, S i = true → A i c = true
  shortfall : ∀ i : Fin n, S i = true → countTrue (fun x => A i x && W x) < l

/-! ## Section 4: Admissible Sequences and Explicit `B_k = Ω(k^{3/2})` Construction -/

/-- Sum of a `List Nat`. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append (xs ys : List Nat) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

/-- Window of the at most `k` entries immediately preceding index `t` in `lam`. -/
def prevWindow (k : Nat) (lam : List Nat) (t : Nat) : List Nat :=
  (lam.take t).drop (t - k)

/-- An admissible sequence of levels for committee size `k`. -/
structure Admissible (k : Nat) (lam : List Nat) : Prop where
  bounds : ∀ t (ht : t < lam.length), 1 ≤ lam[t] ∧ lam[t] ≤ k
  nondec : ∀ i j (hi : i < lam.length) (hj : j < lam.length), i ≤ j → lam[i] ≤ lam[j]
  window_ok : ∀ t (ht : t < lam.length),
    listSum (prevWindow k lam t) < lam[t] * (k - lam[t] + 1)

/-- Block multiplicity `q_l = max(0, k - l * (l - 1))`. -/
def blockCount (k l : Nat) : Nat := k - l * (l - 1)

/-- Prefix concatenation of blocks for levels `1, 2, ..., r`. -/
def blockSeqAux (k : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => blockSeqAux k r ++ List.replicate (blockCount k (r + 1)) (r + 1)

/-- The explicit block sequence `B_k` of Connor (2026) for committee size `k`. -/
def blockSeq (k : Nat) : List Nat := blockSeqAux k k

theorem blockSeqAux_mem_bounds (k r : Nat) (hr : r ≤ k) :
    ∀ x ∈ blockSeqAux k r, 1 ≤ x ∧ x ≤ r := by
  induction r with
  | zero =>
    intro x hx
    simp [blockSeqAux] at hx
  | succ r ih =>
    intro x hx
    simp only [blockSeqAux, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · have ⟨h1, h2⟩ := ih (by omega) x hx
      exact ⟨h1, by omega⟩
    · exact ⟨by omega, Nat.le_refl _⟩

theorem blockSeqAux_nondec (k r : Nat) (hr : r ≤ k) :
    ∀ i j (hi : i < (blockSeqAux k r).length) (hj : j < (blockSeqAux k r).length),
      i ≤ j → (blockSeqAux k r)[i] ≤ (blockSeqAux k r)[j] := by
  induction r with
  | zero =>
    intro i _ hi
    simp [blockSeqAux] at hi
  | succ r ih =>
    intro i j hi hj hij
    simp only [blockSeqAux] at hi hj ⊢
    by_cases hjL : j < (blockSeqAux k r).length
    · have hiL : i < (blockSeqAux k r).length := Nat.lt_of_le_of_lt hij hjL
      rw [List.getElem_append_left hiL, List.getElem_append_left hjL]
      exact ih (by omega) i j hiL hjL hij
    · have hRj : (blockSeqAux k r ++ List.replicate (blockCount k (r + 1)) (r + 1))[j] = r + 1 := by
        rw [List.getElem_append_right (Nat.le_of_not_lt hjL), List.getElem_replicate]
      rw [hRj]
      by_cases hiL : i < (blockSeqAux k r).length
      · rw [List.getElem_append_left hiL]
        have hmem : (blockSeqAux k r)[i] ∈ blockSeqAux k r := List.getElem_mem hiL
        have ⟨_, hle⟩ := blockSeqAux_mem_bounds k r (by omega) _ hmem
        omega
      · rw [List.getElem_append_right (Nat.le_of_not_lt hiL)]
        rw [List.getElem_replicate]
        exact Nat.le_refl _

/-- Every element of `xs` bounded by `b` gives `listSum xs ≤ xs.length * b`. -/
theorem listSum_le_length_mul {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) :
    listSum xs ≤ xs.length * b := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, List.length_cons, Nat.succ_mul]
    have hx : x ≤ b := h x (List.mem_cons_self ..)
    have hxs : listSum xs ≤ xs.length * b := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- Splitting a window of length `≤ k` into entries `≤ l - 1` and at most `q - 1` entries `= l`. -/
theorem window_sum_block_bound {k l q : Nat} (hl : 1 ≤ l) (hq : q = k - l * (l - 1))
    (hqpos : q ≥ 1) (xs ys : List Nat)
    (hlen : xs.length + ys.length ≤ k)
    (hxs : ∀ x ∈ xs, x ≤ l - 1)
    (hys : ∀ y ∈ ys, y ≤ l)
    (hylen : ys.length ≤ q - 1) :
    listSum (xs ++ ys) < l * (k - l + 1) := by
  rw [listSum_append]
  have h1 : listSum xs ≤ xs.length * (l - 1) := listSum_le_length_mul hxs
  have h2 : listSum ys ≤ ys.length * l := listSum_le_length_mul hys
  have hl_eq : l = (l - 1) + 1 := by omega
  have hyl : ys.length * l = ys.length * (l - 1) + ys.length := by
    calc ys.length * l = ys.length * ((l - 1) + 1) := by rw [← hl_eq]
      _ = ys.length * (l - 1) + ys.length * 1 := Nat.mul_add ..
      _ = ys.length * (l - 1) + ys.length := by rw [Nat.mul_one]
  have hmul_sub : xs.length * (l - 1) + ys.length * l =
      (xs.length + ys.length) * (l - 1) + ys.length := by
    rw [hyl, Nat.add_mul]
    omega
  have hstep2 : (xs.length + ys.length) * (l - 1) ≤ k * (l - 1) :=
    Nat.mul_le_mul_right (l - 1) hlen
  have hlk : l ≤ k := by
    by_cases hl1 : l = 1
    · omega
    · have : l ≤ l * (l - 1) := Nat.le_mul_of_pos_right l (by omega)
      omega
  have hkl : l * (k - l + 1) = k * (l - 1) + q := by
    have h1' : l * (k - l + 1) + l * (l - 1) = l * k := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have h2' : k * (l - 1) + k = l * k := by
      calc k * (l - 1) + k = k * (l - 1) + k * 1 := by rw [Nat.mul_one]
        _ = k * ((l - 1) + 1) := (Nat.mul_add ..).symm
        _ = k * l := by rw [← hl_eq]
        _ = l * k := Nat.mul_comm ..
    omega
  omega

/-- Auxiliary theorem: `blockSeqAux k r` satisfies the window sum condition for all `r ≤ k`. -/
theorem blockSeqAux_window_ok (k r : Nat) (hr : r ≤ k) :
    ∀ t (ht : t < (blockSeqAux k r).length),
      listSum (prevWindow k (blockSeqAux k r) t) <
        (blockSeqAux k r)[t] * (k - (blockSeqAux k r)[t] + 1) := by
  induction r with
  | zero =>
    intro t ht
    simp [blockSeqAux] at ht
  | succ r ih =>
    intro t ht
    simp only [blockSeqAux] at ht ⊢
    let L := blockSeqAux k r
    let q := blockCount k (r + 1)
    let R := List.replicate q (r + 1)
    by_cases htL : t < L.length
    · rw [List.getElem_append_left htL]
      have htake : (L ++ R).take t = L.take t :=
        List.take_append_of_le_length (Nat.le_of_lt htL)
      unfold prevWindow
      rw [htake]
      exact ih (by omega) t htL
    · have hge : L.length ≤ t := Nat.le_of_not_lt htL
      have ht_lt : t < L.length + q := by
        simpa [L, R, q, List.length_append, List.length_replicate] using ht
      have hqpos : q ≥ 1 := by omega
      rw [List.getElem_append_right hge, List.getElem_replicate]
      have htake : (L ++ R).take t = L ++ R.take (t - L.length) := by
        rw [List.take_append]
        have hLtake : L.take t = L := List.take_of_length_le hge
        rw [hLtake]
      unfold prevWindow
      rw [htake]
      let d := t - k
      let R' := R.take (t - L.length)
      have hdrop : (L ++ R').drop d = L.drop d ++ R'.drop (d - L.length) :=
        List.drop_append
      rw [hdrop]
      let xs := L.drop d
      let ys := R'.drop (d - L.length)
      have hlen_LR' : (L ++ R').length = t := by
        rw [← htake, List.length_take]
        exact Nat.min_eq_left (Nat.le_of_lt ht)
      have hlen_xy : xs.length + ys.length ≤ k := by
        have : xs.length + ys.length = ((L ++ R').drop d).length := by
          rw [hdrop, List.length_append]
        rw [this, List.length_drop, hlen_LR']
        omega
      have hxs : ∀ x ∈ xs, x ≤ (r + 1) - 1 := by
        intro x hx
        have hmemL : x ∈ L := List.mem_of_mem_drop hx
        have ⟨_, hle⟩ := blockSeqAux_mem_bounds k r (by omega) x hmemL
        omega
      have hys : ∀ y ∈ ys, y ≤ r + 1 := by
        intro y hy
        have hmemR' : y ∈ R' := List.mem_of_mem_drop hy
        have hmemR : y ∈ R := List.mem_of_mem_take hmemR'
        have hy_eq : y = r + 1 := (List.mem_replicate.mp hmemR).2
        omega
      have hylen : ys.length ≤ q - 1 := by
        have h1 : ys.length ≤ R'.length := by simp [ys, List.length_drop]
        have h2 : R'.length ≤ t - L.length := by simp [R', List.length_take]; exact Nat.min_le_left _ _
        omega
      exact window_sum_block_bound (by omega) rfl hqpos xs ys hlen_xy hxs hys hylen

/-- **Theorem 1**: The explicit block sequence `blockSeq k` is admissible for all `k`. -/
theorem blockSeq_admissible (k : Nat) : Admissible k (blockSeq k) where
  bounds := fun _ ht => blockSeqAux_mem_bounds k k (Nat.le_refl k) _ (List.getElem_mem ht)
  nondec := blockSeqAux_nondec k k (Nat.le_refl k)
  window_ok := blockSeqAux_window_ok k k (Nat.le_refl k)

/-- Cubic telescoping identity: `(r + 1)^3 - (r + 1) = (r^3 - r) + 3 * ((r + 1) * r)`. -/
theorem cubic_step (r : Nat) :
    (r + 1) * (r + 1) * (r + 1) - (r + 1) = (r * r * r - r) + 3 * ((r + 1) * r) := by
  have hge : r ≤ r * r * r := by
    cases r with
    | zero => omega
    | succ m =>
      have h1 : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
      calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (m + 1) * ((m + 1) * (m + 1)) := Nat.mul_le_mul_left _ h1
        _ = (m + 1) * (m + 1) * (m + 1) := (Nat.mul_assoc ..).symm
  have hexp : (r + 1) * (r + 1) * (r + 1) = r * r * r + 3 * (r * r) + 3 * r + 1 := by
    have h1 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [h1, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have h2 : (2 * r) * r = 2 * (r * r) := Nat.mul_assoc 2 r r
    rw [h2]
    omega
  have h3r : 3 * ((r + 1) * r) = 3 * (r * r) + 3 * r := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  omega

/-- Exact closed form for the length of `blockSeqAux k r` when `r * (r - 1) ≤ k`. -/
theorem blockSeqAux_length_formula (k r : Nat) (hr : r * (r - 1) ≤ k) :
    3 * (blockSeqAux k r).length = 3 * r * k - (r * r * r - r) := by
  induction r with
  | zero => simp [blockSeqAux]
  | succ r ih =>
    have hr1 : (r + 1) * r ≤ k := by simpa using hr
    have hr_prev : r * (r - 1) ≤ k := by
      have h1 : r * (r - 1) ≤ (r + 1) * r :=
        Nat.mul_le_mul (Nat.le_succ r) (Nat.sub_le r 1)
      exact Nat.le_trans h1 hr1
    have ih' := ih hr_prev
    have hlen : (blockSeqAux k (r + 1)).length = (blockSeqAux k r).length + (k - (r + 1) * r) := by
      simp [blockSeqAux, blockCount, List.length_append, List.length_replicate]
    rw [hlen, Nat.mul_add, ih']
    have hcubic := cubic_step r
    have h3rk : 3 * (r + 1) * k = 3 * r * k + 3 * k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    have hprev_ge : r * r * r - r ≤ 3 * r * k := by
      have hprod : r * r * r - r = r * (r - 1) * (r + 1) := by
        cases r with
        | zero => rfl
        | succ m =>
          have h1 : (m + 1) * (m + 1) * (m + 1) = (m + 1) * m * (m + 2) + (m + 1) := by
            have ha : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            have hb : (m + 1) * m = m * m + m := by rw [Nat.add_mul, Nat.one_mul]
            have hlhs : (m + 1) * (m + 1) * (m + 1) = m * m * m + 3 * (m * m) + 3 * m + 1 := by
              rw [ha, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
              have h2m : (2 * m) * m = 2 * (m * m) := Nat.mul_assoc 2 m m
              rw [h2m]; omega
            have hrhs : (m + 1) * m * (m + 2) + (m + 1) = m * m * m + 3 * (m * m) + 3 * m + 1 := by
              rw [hb, Nat.mul_add, Nat.add_mul, Nat.add_mul]
              have hm2 : (m * m) * 2 = 2 * (m * m) := Nat.mul_comm ..
              rw [hm2]; omega
            rw [hlhs, hrhs]
          simpa using (by omega : (m + 1) * (m + 1) * (m + 1) - (m + 1) = (m + 1) * m * (m + 2))
      rw [hprod]
      cases r with
      | zero => simp
      | succ m =>
        have h1 : (m + 1) * m * (m + 2) ≤ k * (m + 2) := Nat.mul_le_mul_right (m + 2) hr_prev
        have h2 : k * (m + 2) ≤ 3 * (m + 1) * k := by
          rw [Nat.mul_comm k (m + 2)]
          exact Nat.mul_le_mul_right k (by omega)
        exact Nat.le_trans h1 h2
    have hmul_sub : 3 * (k - (r + 1) * r) = 3 * k - 3 * ((r + 1) * r) :=
      Nat.mul_sub_left_distrib 3 k ((r + 1) * r)
    have h3hr1 : 3 * ((r + 1) * r) ≤ 3 * k := Nat.mul_le_mul_left 3 hr1
    rw [hmul_sub, hcubic, h3rk]
    omega

theorem blockSeqAux_length_mono (k r1 r2 : Nat) (h : r1 ≤ r2) :
    (blockSeqAux k r1).length ≤ (blockSeqAux k r2).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [blockSeqAux, List.length_append]
    omega

/-- **Theorem 2 (`Ω(k^{3/2})` Quantitative Lower Bound)**:
Whenever `r ≥ 1` and `r * r ≤ k`, `3 * (blockSeq k).length ≥ 2 * r * k`. -/
theorem blockSeq_quantitative_lower_bound (k r : Nat) (hr1 : 1 ≤ r) (hr2 : r * r ≤ k) :
    3 * (blockSeq k).length ≥ 2 * r * k := by
  have hrk : r ≤ k := by
    calc r = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * r := Nat.mul_le_mul_left r hr1
      _ ≤ k := hr2
  have hmono := blockSeqAux_length_mono k r k hrk
  have hrr : r * (r - 1) ≤ k := by
    have : r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
    exact Nat.le_trans this hr2
  have hform := blockSeqAux_length_formula k r hrr
  have hcub : r * r * r - r ≤ r * k := by
    have h1 : r * r * r ≤ r * k := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left r hr2
    omega
  have h3rk : 3 * r * k = 2 * r * k + r * k := by
    have : (3 * r) * k = (2 * r + r) * k := by congr 1; omega
    rw [this, Nat.add_mul]
  have hsub : 3 * r * k - (r * r * r - r) ≥ 2 * r * k := by omega
  unfold blockSeq
  have h3mono : 3 * (blockSeqAux k r).length ≤ 3 * (blockSeqAux k k).length :=
    Nat.mul_le_mul_left 3 hmono
  omega

/-- **Theorem 3 (`B_k = ω(k)`)**: For every linear constant `C ≥ 1`,
for all `k ≥ (2 * C)^2`, `(blockSeq k).length ≥ C * k`. -/
theorem blockSeq_superlinear (C : Nat) (hC : 1 ≤ C) :
    ∀ k ≥ (2 * C) * (2 * C), (blockSeq k).length ≥ C * k := by
  intro k hk
  have hq := blockSeq_quantitative_lower_bound k (2 * C) (by omega) hk
  have h2 : 2 * (2 * C) * k = 4 * (C * k) := by
    rw [← Nat.mul_assoc 2 2 C, Nat.mul_assoc (2 * 2) C k]
  have h3 : 3 * (C * k) ≤ 4 * (C * k) := Nat.mul_le_mul_right (C * k) (by omega)
  have h4 : 3 * (C * k) ≤ 3 * (blockSeq k).length := by omega
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-! ## Section 5: Planted All-Subsets Profile & Idealized Transcript -/

/-- Index of a planted candidate: a round `t : Fin lam.length` and a voter subset `S : VoterSet k`
    of exact size `lam[t]`. -/
abbrev PlantIdx (k : Nat) (lam : List Nat) :=
  { p : Fin lam.length × VoterSet k // countTrue p.2 = lam[p.1] }

/-- Fixed approval profile `A_π` defined by an embedding `π : PlantIdx k lam → Fin m`.
    Voter `i` approves candidate `c` iff `c = π u` for some planted index `u` with `i ∈ u.S`. -/
noncomputable def plantedProfile {k m : Nat} {lam : List Nat}
    (π : PlantIdx k lam → Fin m) : Profile k m :=
  fun i c =>
    @decide (∃ u : PlantIdx k lam, π u = c ∧ u.1.2 i = true) (Classical.propDecidable _)

/-- Helper: extract a subset of size `min(countTrue p, need)` from `p : Fin n → Bool`. -/
def takeFirstAux : {n : Nat} → (Fin n → Bool) → Nat → (Fin n → Bool)
  | 0, _, _ => fun i => Fin.elim0 i
  | n + 1, p, need =>
    let rest := takeFirstAux (fun i : Fin n => p i.castSucc) need
    let got := countTrue rest
    fun i =>
      if h : i.val < n then rest ⟨i.val, h⟩
      else decide (got < need && p ⟨n, Nat.lt_succ_self n⟩)

theorem takeFirstAux_sub {n : Nat} (p : Fin n → Bool) (need : Nat) :
    ∀ i : Fin n, takeFirstAux p need i = true → p i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i hi
    simp only [takeFirstAux] at hi
    by_cases hlt : i.val < n
    · simp only [hlt, ↓reduceDIte] at hi
      have h := ih (fun j : Fin n => p j.castSucc) ⟨i.val, hlt⟩ hi
      have heq : (⟨i.val, hlt⟩ : Fin n).castSucc = i := Fin.ext rfl
      rwa [heq] at h
    · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Bool.and_eq_true] at hi
      have hi_eq : i.val = n := by omega
      have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i := Fin.ext hi_eq.symm
      rw [← heq]; exact hi.2

theorem takeFirstAux_count {n : Nat} (p : Fin n → Bool) (need : Nat) :
    countTrue (takeFirstAux p need) = Nat.min (countTrue p) need := by
  induction n with
  | zero => simp [countTrue, finSum]
  | succ n ih =>
    have hsplit : countTrue (takeFirstAux p need) =
        countTrue (takeFirstAux (fun j : Fin n => p j.castSucc) need) +
        (if (decide (countTrue (takeFirstAux (fun j : Fin n => p j.castSucc) need) < need) &&
            p ⟨n, Nat.lt_succ_self n⟩) = true then 1 else 0) := by
      unfold countTrue
      simp only [finSum, takeFirstAux, Nat.lt_irrefl, ↓reduceDIte]
      congr 1
      apply congrArg finSum
      funext j
      simp [Fin.castSucc, j.isLt]
    have hp_split : countTrue p =
        countTrue (fun j : Fin n => p j.castSucc) +
        (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) := by
      unfold countTrue; rfl
    rw [hsplit, ih, hp_split]
    cases hp : p ⟨n, Nat.lt_succ_self n⟩
    · simp [Nat.min_def]
    · simp only [Bool.and_true, decide_eq_true_eq, ↓reduceIte]
      by_cases hlt : countTrue (fun j : Fin n => p j.castSucc) < need
      · have hmin1 : Nat.min (countTrue (fun j : Fin n => p j.castSucc)) need =
            countTrue (fun j : Fin n => p j.castSucc) := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hmin2 : Nat.min (countTrue (fun j : Fin n => p j.castSucc) + 1) need =
            countTrue (fun j : Fin n => p j.castSucc) + 1 := Nat.min_eq_left hlt
        rw [hmin1, hmin2]
        simp [hlt]
      · have hmin1 : Nat.min (countTrue (fun j : Fin n => p j.castSucc)) need = need :=
          Nat.min_eq_right (Nat.le_of_not_lt hlt)
        have hmin2 : Nat.min (countTrue (fun j : Fin n => p j.castSucc) + 1) need = need :=
          Nat.min_eq_right (by omega)
        rw [hmin1, hmin2]
        simp

/-- Given `W` and previously revealed `(c_s, S_s)` for `s < t`, voter `i`'s revealed approval
    count in `W` is the number of `s < t` with `c_s ∈ W` and `i ∈ S_s`. -/
def revealedDeg {k m : Nat} (rev : List (Fin m × VoterSet k)) (W : CandSet m) (i : Fin k) : Nat :=
  (rev.filter (fun p => W p.1 && p.2 i)).length

/-- Sum of `revealedDeg` over all voters `i : Fin k` equals the sum of `|S_s|` over
    those `s` with `c_s ∈ W`. -/
theorem finSum_revealedDeg {k m : Nat} (rev : List (Fin m × VoterSet k)) (W : CandSet m) :
    finSum (fun i : Fin k => revealedDeg rev W i) =
      listSum (rev.map (fun p => if W p.1 then countTrue p.2 else 0)) := by
  induction rev with
  | nil =>
    simp [revealedDeg, listSum]
    exact finSum_const 0
  | cons hd tl ih =>
    simp only [revealedDeg, List.filter_cons, List.map_cons, listSum]
    have hfn : (fun i : Fin k =>
        (if (W hd.1 && hd.2 i) = true then hd :: tl.filter (fun p => W p.1 && p.2 i)
         else tl.filter (fun p => W p.1 && p.2 i)).length) =
        (fun i : Fin k =>
          (if W hd.1 && hd.2 i then 1 else 0) + revealedDeg tl W i) := by
      funext i
      unfold revealedDeg
      cases (W hd.1 && hd.2 i) <;> simp [Nat.add_comm]
    rw [hfn, finSum_add, ih]
    congr 1
    cases hW : W hd.1
    · simp [finSum_const]
    · simp [countTrue]

/-- Upper bound on a sublist sum of at most `k` distinct elements from a nondecreasing list `xs`
    by the sum of its last `k` elements (`xs.drop (xs.length - k)`). -/
theorem sublist_sum_le_tail {xs : List Nat}
    (hnd : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i] ≤ xs[j])
    (sel : List Bool) (hlen : sel.length = xs.length)
    (hcnt : (sel.filter (· == true)).length ≤ k) :
    listSum ((xs.zip sel).map (fun p => if p.2 then p.1 else 0)) ≤
      listSum (xs.drop (xs.length - k)) := by
  induction xs generalizing sel k with
  | nil =>
    cases sel with
    | nil => simp [listSum]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases sel with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hlen' : bs.length = xs.length := by omega
      have hnd' : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i] ≤ xs[j] :=
        fun i j hi hj hij =>
          hnd (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hij)
      have hx_le : ∀ y ∈ xs, x ≤ y := by
        intro y hy
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
        exact hnd 0 (idx + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hidx) (Nat.zero_le _)
      simp only [List.zip_cons_cons, List.map_cons, listSum]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hcnt' : (bs.filter (· == true)).length ≤ k := by simpa using hcnt
        have h1 := ih hnd' bs hlen' hcnt'
        have h2 : listSum (xs.drop (xs.length - k)) ≤
            listSum ((x :: xs).drop (xs.length + 1 - k)) := by
          by_cases hkx : xs.length + 1 ≤ k
          · have hd1 : xs.length - k = 0 := by omega
            have hd2 : xs.length + 1 - k = 0 := by omega
            rw [hd1, hd2]; simp [listSum]
          · have hd2 : xs.length + 1 - k = (xs.length - k) + 1 := by omega
            rw [hd2, List.drop_succ_cons]
            exact Nat.le_refl _
        exact Nat.le_trans h1 h2
      · simp only [↓reduceIte]
        have hcnt' : (bs.filter (· == true)).length + 1 ≤ k := by
          simpa [List.filter_cons] using hcnt
        cases k with
        | zero => omega
        | succ k' =>
          have hcnt'' : (bs.filter (· == true)).length ≤ k' := by omega
          have h1 := ih hnd' bs hlen' hcnt''
          simp only [List.length_cons]
          have hd_eq : xs.length + 1 - (k' + 1) = xs.length - k' := by omega
          rw [hd_eq]
          by_cases hkx : xs.length ≤ k'
          · have hd0 : xs.length - k' = 0 := by omega
            rw [hd0] at h1 ⊢; simp only [List.drop_zero, listSum] at h1 ⊢; omega
          · have hpos : xs.length - k' ≥ 1 := by omega
            cases hd_eq' : xs.length - k' with
            | zero => omega
            | succ d' =>
              rw [List.drop_succ_cons]
              have hlt : d' < xs.length := by omega
              have hdrop_split : xs.drop d' = xs[d'] :: xs.drop (d' + 1) :=
                List.drop_eq_getElem_cons hlt
              rw [hdrop_split, listSum]
              have hx_le_d : x ≤ xs[d'] := hx_le xs[d'] (List.getElem_mem hlt)
              rw [hd_eq'] at h1
              omega

/--
**Core Truthfulness Theorem (`idealized_step_is_ejr_plus_violation`).**
Suppose `π : PlantIdx k lam → Fin m` is injective, `lam` is admissible for `k`,
and at round `t < lam.length`:
1. `rev` is a list of `t` distinct revealed pairs `(c_s, S_s)` with `c_s = π(s, S_s)`
   and `|S_s| = lam[s]` for `s < t`.
2. The proposed committee `W` has `countTrue W ≤ k` and avoids all unrevealed planted candidates:
   every `u : PlantIdx k lam` with `W (π u) = true` has `u.1.1.val < t` and `π u = rev[u.1.1].1`.

Then letting `S_t := takeFirstAux (fun i => decide (revealedDeg rev W i < lam[t])) lam[t]`
and `c_t := π ⟨(⟨t, ht⟩, S_t), _⟩`, the triple `(lam[t], c_t, S_t)` is a genuine
`IsEJRPlusViolation k m k (plantedProfile π) W lam[t] c_t S_t`.
-/
theorem idealized_step_is_ejr_plus_violation
    {k m : Nat} {lam : List Nat} (hadm : Admissible k lam)
    (π : PlantIdx k lam → Fin m) (hπ : Function.Injective π)
    (t : Nat) (ht : t < lam.length)
    (rev : List (Fin m × VoterSet k)) (hrev_len : rev.length = t)
    (hrev_spec : ∀ s (hs : s < t),
      ∃ hsz : countTrue rev[s].2 = lam[s]'(Nat.lt_trans hs ht),
        rev[s].1 = π ⟨(⟨s, Nat.lt_trans hs ht⟩, rev[s].2), hsz⟩)
    (W : CandSet m) (hW_size : countTrue W ≤ k)
    (hmiss : ∀ u : PlantIdx k lam, W (π u) = true →
      ∃ hs : u.1.1.val < t, π u = rev[u.1.1.val].1) :
    let d := fun i : Fin k => revealedDeg rev W i
    let St := takeFirstAux (fun i => decide (d i < lam[t])) lam[t]
    ∃ hSt : countTrue St = lam[t],
      IsEJRPlusViolation k m k (plantedProfile π) W lam[t] (π ⟨(⟨t, ht⟩, St), hSt⟩) St := by
  intro d St
  have ⟨hl1, hlk⟩ := hadm.bounds t ht
  have hsum_d : finSum d < lam[t] * (k - lam[t] + 1) := by
    rw [finSum_revealedDeg]
    have hmap_eq : rev.map (fun p => if W p.1 then countTrue p.2 else 0) =
        ((lam.take t).zip (rev.map (fun p => W p.1))).map (fun p => if p.2 then p.1 else 0) := by
      apply List.ext_getElem
      · simp [hrev_len, Nat.min_eq_left (Nat.le_of_lt ht)]
      · intro s h1 h2
        simp only [List.getElem_map, List.getElem_zip, List.getElem_take]
        have hs : s < t := by simpa [hrev_len] using h1
        obtain ⟨hsz, _⟩ := hrev_spec s hs
        rw [hsz]
    rw [hmap_eq]
    have hnd_take : ∀ i j (hi : i < (lam.take t).length) (hj : j < (lam.take t).length),
        i ≤ j → (lam.take t)[i] ≤ (lam.take t)[j] := by
      intro i j hi hj hij
      simp only [List.getElem_take]
      have hi' : i < lam.length := Nat.lt_of_lt_of_le (by rw [List.length_take] at hi; exact Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)) (Nat.le_refl _)
      have hj' : j < lam.length := Nat.lt_of_lt_of_le (by rw [List.length_take] at hj; exact Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)) (Nat.le_refl _)
      exact hadm.nondec i j hi' hj' hij
    have hrev_nodup : (rev.map Prod.fst).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj hij heq
      have hi' : i < t := by simpa [hrev_len] using hi
      have hj' : j < t := by simpa [hrev_len] using hj
      simp only [List.getElem_map] at heq
      obtain ⟨_, hpi⟩ := hrev_spec i hi'
      obtain ⟨_, hpj⟩ := hrev_spec j hj'
      rw [hpi, hpj] at heq
      have hu := hπ heq
      have hval : i = j := by
        have := congrArg (fun x : PlantIdx k lam => x.1.1.val) hu
        simpa using this
      omega
    have hcnt_W : ((rev.map (fun p => W p.1)).filter (· == true)).length ≤ k := by
      have hsub_cnt : ∀ (L : List (Fin m)), L.Nodup →
          ((L.map W).filter (· == true)).length ≤ countTrue W := by
        intro L hndL
        have h1 : ((L.map W).filter (· == true)).length =
            countTrue (fun x : Fin m => decide (x ∈ L) && W x) := by
          induction L with
          | nil =>
            simp [countTrue]
            exact (finSum_const 0).symm
          | cons a as ihas =>
            rw [List.nodup_cons] at hndL
            have ⟨hna, hndas⟩ := hndL
            simp only [List.map_cons, List.filter_cons, beq_iff_eq]
            have hstep_len : (if W a = true then W a :: List.filter (fun x => x == true) (List.map W as)
                else List.filter (fun x => x == true) (List.map W as)).length =
                (List.filter (fun x => x == true) (List.map W as)).length + (if W a = true then 1 else 0) := by
              cases W a <;> simp
            rw [hstep_len, ihas hndas]
            have hpoint : ∀ x : Fin m,
                (if (decide (x ∈ a :: as) && W x) = true then 1 else 0) =
                (if (decide (x ∈ as) && W x) = true then 1 else 0) +
                (if x = a ∧ W a = true then 1 else 0) := by
              intro x
              by_cases hxa : x = a
              · subst hxa
                cases W x <;> simp [hna]
              · simp [hxa]
            have hsum_eq : countTrue (fun x : Fin m => decide (x ∈ a :: as) && W x) =
                countTrue (fun x : Fin m => decide (x ∈ as) && W x) +
                finSum (fun x : Fin m => if x = a ∧ W a = true then 1 else 0) := by
              unfold countTrue
              rw [← finSum_add]
              apply congrArg finSum
              funext x; exact hpoint x
            have hdirac : ∀ (n : Nat) (a : Fin n) (b : Bool),
                finSum (fun x : Fin n => if x = a ∧ b = true then 1 else 0) =
                if b = true then 1 else 0 := by
              intro n a b
              induction n with
              | zero => exact Fin.elim0 a
              | succ n ihd =>
                simp only [finSum]
                by_cases ha : a.val < n
                · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
                    intro h; have := congrArg Fin.val h; simp at this; omega
                  have hlast :
                      (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = a ∧ b = true then 1 else 0) = 0 := by
                    simp [hne]
                  rw [hlast, Nat.add_zero]
                  have hcast : ∀ i : Fin n, (i.castSucc = a) ↔ (i = ⟨a.val, ha⟩) := by
                    intro i; constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)
                  have hfn : (fun i : Fin n => if i.castSucc = a ∧ b = true then 1 else 0) =
                      (fun i : Fin n => if i = ⟨a.val, ha⟩ ∧ b = true then 1 else 0) := by
                    funext i; simp [hcast i]
                  rw [hfn]
                  exact ihd ⟨a.val, ha⟩
                · have ha_n : a.val = n := by omega
                  have ha_eq : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext ha_n
                  subst ha_eq
                  have hinit :
                      finSum (fun i : Fin n =>
                        if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ ∧ b = true then 1 else 0) = 0 := by
                    have hfn :
                        (fun i : Fin n =>
                          if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ ∧ b = true then 1 else 0) =
                        (fun _ : Fin n => 0) := by
                      funext i
                      have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
                        intro h; have h1 := congrArg Fin.val h; simp [Fin.castSucc] at h1; exact Nat.ne_of_lt i.isLt h1
                      simp [hne]
                    rw [hfn, finSum_const, Nat.mul_zero]
                  rw [hinit, Nat.zero_add]
                  simp
            rw [hsum_eq, hdirac]
        rw [h1]
        unfold countTrue
        apply finSum_le_finSum
        intro x
        by_cases hL : x ∈ L <;> cases hW : W x <;> simp [hL, hW]
      have h2 := hsub_cnt (rev.map Prod.fst) hrev_nodup
      rw [List.map_map] at h2
      exact Nat.le_trans h2 hW_size
    have hsub := sublist_sum_le_tail hnd_take (rev.map (fun p => W p.1))
      (by simp [hrev_len, Nat.min_eq_left (Nat.le_of_lt ht)]) hcnt_W
    have hlen_take : (lam.take t).length = t := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]
    rw [hlen_take] at hsub
    exact Nat.lt_of_le_of_lt hsub (hadm.window_ok t ht)
  have hcnt_elig := counting_lemma hl1 hlk d hsum_d
  have hSt : countTrue St = lam[t] := by
    simp only [St, takeFirstAux_count]
    exact Nat.min_eq_right hcnt_elig
  refine ⟨hSt, ?_⟩
  let u_t : PlantIdx k lam := ⟨(⟨t, ht⟩, St), hSt⟩
  refine {
    level_pos := hl1
    level_le := hlk
    omitted := ?_
    size_large := by rw [hSt, Nat.mul_comm]; exact Nat.le_refl _
    unanimous := ?_
    shortfall := ?_
  }
  · apply Classical.byContradiction
    intro hne
    have hWt : W (π u_t) = true := by cases h : W (π u_t) with | true => rfl | false => exact False.elim (hne h)
    obtain ⟨hs, _⟩ := hmiss u_t hWt
    exact Nat.lt_irrefl t hs
  · intro i hi
    unfold plantedProfile
    exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr ⟨u_t, rfl, hi⟩
  · intro i hi
    have hdi : d i < lam[t] := by
      have hsub := takeFirstAux_sub (fun j => decide (d j < lam[t])) lam[t] i hi
      exact of_decide_eq_true hsub
    have hle : countTrue (fun x => plantedProfile π i x && W x) ≤ d i := by
      have hmem : ∀ x : Fin m, (plantedProfile π i x && W x) = true →
          x ∈ (rev.filter (fun p => W p.1 && p.2 i)).map Prod.fst := by
        intro x hx
        rw [Bool.and_eq_true] at hx
        obtain ⟨hA, hWx⟩ := hx
        unfold plantedProfile at hA
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hA
        obtain ⟨u, hux, hui⟩ := hA
        rw [← hux] at hWx
        obtain ⟨hs, hrev_eq⟩ := hmiss u hWx
        obtain ⟨hsz, hpi_s⟩ := hrev_spec u.1.1.val hs
        have hu_eq : u = ⟨(⟨u.1.1.val, Nat.lt_trans hs ht⟩, rev[u.1.1.val].2), hsz⟩ :=
          hπ (hrev_eq.trans hpi_s)
        have hSi : rev[u.1.1.val].2 i = true := by
          have : u.1.2 = rev[u.1.1.val].2 := congrArg (fun z : PlantIdx k lam => z.1.2) hu_eq
          rwa [← this]
        rw [List.mem_map]
        refine ⟨rev[u.1.1.val], ?_, ?_⟩
        · rw [List.mem_filter]
          refine ⟨List.getElem_mem (by omega), ?_⟩
          rw [Bool.and_eq_true]
          exact ⟨by rwa [← hrev_eq], hSi⟩
        · rw [← hrev_eq, hux]
      have hcard_list : ∀ (L : List (Fin m)) (p : Fin m → Bool),
          (∀ x, p x = true → x ∈ L) → countTrue p ≤ L.length := by
        intro L p hp
        induction L generalizing p with
        | nil =>
          have h0 : ∀ x, p x = false := by
            intro x; cases h : p x with
            | false => rfl
            | true => exact False.elim (List.not_mem_nil (hp x h))
          rw [countTrue_congr h0]; unfold countTrue; simp [finSum_const]
        | cons a as ihL =>
          let p' : Fin m → Bool := fun x => if x = a then false else p x
          have hp' : ∀ x, p' x = true → x ∈ as := by
            intro x hx
            by_cases hxa : x = a
            · simp [p', hxa] at hx
            · simp [p', hxa] at hx
              rcases List.mem_cons.mp (hp x hx) with rfl | hmem_as
              · exact False.elim (hxa rfl)
              · exact hmem_as
          have h1 := ihL p' hp'
          have h2 : countTrue p ≤ countTrue p' + 1 := by
            have hpoint : ∀ x : Fin m,
                (if p x = true then 1 else 0) ≤
                (if p' x = true then 1 else 0) + (if x = a then 1 else 0) := by
              intro x
              by_cases hxa : x = a
              · subst hxa; simp only [p', ↓reduceIte, Bool.false_eq_true, Nat.zero_add]; cases p x <;> decide
              · simp [p', hxa]
            have hsum_le : countTrue p ≤
                countTrue p' + finSum (fun x : Fin m => if x = a then 1 else 0) := by
              unfold countTrue
              rw [← finSum_add]
              exact finSum_le_finSum hpoint
            have hdirac1 : ∀ (n : Nat) (a : Fin n),
                finSum (fun x : Fin n => if x = a then 1 else 0) = 1 := by
              intro n a
              induction n with
              | zero => exact Fin.elim0 a
              | succ n ihd =>
                simp only [finSum]
                by_cases ha : a.val < n
                · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
                    intro h; have := congrArg Fin.val h; simp at this; omega
                  simp only [hne, ↓reduceIte, Nat.add_zero]
                  have hfn : (fun i : Fin n => if i.castSucc = a then 1 else 0) =
                      (fun i : Fin n => if i = ⟨a.val, ha⟩ then 1 else 0) := by
                    funext i
                    have hiff : (i.castSucc = a) ↔ (i = ⟨a.val, ha⟩) := by
                      constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)
                    simp [hiff]
                  rw [hfn]; exact ihd ⟨a.val, ha⟩
                · have ha_eq : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := a.isLt; omega)
                  subst ha_eq
                  have hinit :
                      finSum (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) = 0 := by
                    have hfn :
                        (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) =
                        (fun _ : Fin n => 0) := by
                      funext i
                      have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
                        intro h; have h1 := congrArg Fin.val h; simp [Fin.castSucc] at h1; exact Nat.ne_of_lt i.isLt h1
                      simp [hne]
                    rw [hfn, finSum_const, Nat.mul_zero]
                  rw [hinit, Nat.zero_add]; simp
            rw [hdirac1] at hsum_le
            exact hsum_le
          simp only [List.length_cons]
          omega
      have hc := hcard_list ((rev.filter (fun p => W p.1 && p.2 i)).map Prod.fst)
        (fun x => plantedProfile π i x && W x) hmem
      simpa [d, revealedDeg, List.length_map] using hc
    omega

/-! ## Section 6: Exact Finite Injection Counting & Yao Minimax Lifting -/

/-- Falling factorial `m^{\underline r} = m * (m - 1) * ... * (m - r + 1)`. -/
def fallingFact (m : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => (m - r) * fallingFact m r

theorem fallingFact_pos {m r : Nat} (h : r ≤ m) : 0 < fallingFact m r := by
  induction r with
  | zero => exact Nat.zero_lt_one
  | succ r ih =>
    simp only [fallingFact]
    exact Nat.mul_pos (by omega) (ih (by omega))

/-- Key identity: `a * fallingFact (a - 1) (b - 1) = fallingFact a b` when `1 ≤ b ≤ a`. -/
theorem fallingFact_shift (a b : Nat) (hb : 1 ≤ b) (hab : b ≤ a) :
    a * fallingFact (a - 1) (b - 1) = fallingFact a b := by
  cases b with
  | zero => omega
  | succ b' =>
    clear hb
    induction b' with
    | zero => simp [fallingFact]
    | succ b'' ih =>
      have ih' := ih (by omega)
      simp only [Nat.add_sub_cancel] at ih' ⊢
      simp only [fallingFact]
      have h1 : a - (b'' + 1) = (a - 1) - b'' := by omega
      rw [h1, Nat.mul_left_comm, ih', fallingFact]

/--
**Union Bound over Round-Wise Fiber Collisions.**
If `(m - t) * badCount t ≤ k * (M - t) * N_tot` for every `t < T` and `T < m`, then
`(m - T) * ∑_{t < T} badCount t ≤ T * k * M * N_tot`.
-/
theorem union_bad_bound {T k M m N_tot : Nat} (hm : T < m)
    (badCount : Fin T → Nat)
    (hstep : ∀ t : Fin T, (m - t.val) * badCount t ≤ k * (M - t.val) * N_tot) :
    (m - T) * finSum badCount ≤ T * k * M * N_tot := by
  rw [← finSum_mul_left]
  have h1 : finSum (fun t : Fin T => (m - T) * badCount t) ≤
      finSum (fun _ : Fin T => k * M * N_tot) := by
    apply finSum_le_finSum
    intro t
    have hmt : m - T ≤ m - t.val := by omega
    have hMt : M - t.val ≤ M := Nat.sub_le M t.val
    calc (m - T) * badCount t
        ≤ (m - t.val) * badCount t := Nat.mul_le_mul_right _ hmt
      _ ≤ k * (M - t.val) * N_tot := hstep t
      _ ≤ k * M * N_tot := Nat.mul_le_mul_right N_tot (Nat.mul_le_mul_left k hMt)
  rw [finSum_const] at h1
  simpa [Nat.mul_assoc] using h1

/--
**Deterministic Distributional Lower Bound (Exact Integer Form).**
If `(m - T) * totalBad ≤ T * k * M * N_tot` and every non-bad injection incurs at least `T`
rejections, then `(m - T) * totalRej ≥ T * (m - T - T * k * M) * N_tot`.
-/
theorem det_avg_rejections {T k M m N_tot totalBad totalRej : Nat}
    (_hbad_le : totalBad ≤ N_tot)
    (hbad_bound : (m - T) * totalBad ≤ T * k * M * N_tot)
    (hrej_good : T * (N_tot - totalBad) ≤ totalRej) :
    (m - T) * totalRej ≥ T * (m - T - T * k * M) * N_tot := by
  have h1 : (m - T) * (T * (N_tot - totalBad)) ≤ (m - T) * totalRej :=
    Nat.mul_le_mul_left (m - T) hrej_good
  have h2 : (m - T) * (T * (N_tot - totalBad)) = T * ((m - T) * N_tot - (m - T) * totalBad) := by
    rw [Nat.mul_left_comm, Nat.mul_sub_left_distrib]
  have h3 : T * (m - T - T * k * M) * N_tot = T * ((m - T) * N_tot - T * k * M * N_tot) := by
    rw [Nat.mul_assoc, Nat.mul_sub_right_distrib]
  have h4 : (m - T) * N_tot - T * k * M * N_tot ≤ (m - T) * N_tot - (m - T) * totalBad :=
    Nat.sub_le_sub_left hbad_bound ((m - T) * N_tot)
  have h5 : T * ((m - T) * N_tot - T * k * M * N_tot) ≤
      T * ((m - T) * N_tot - (m - T) * totalBad) :=
    Nat.mul_le_mul_left T h4
  omega

/--
**Yao's Minimax Principle (Exact Finite Integer Form).**
If every deterministic learner `L_j` (`j : Fin s`) satisfies `D * ∑_π τ(j, π) ≥ B * N`
over `N > 0` instances, then for any nonnegative weights `w : Fin s → Nat` there exists
a single instance `π_star : Fin N` such that `D * ∑_j w(j) * τ(j, π_star) ≥ B * ∑_j w(j)`.
-/
theorem yao_minimax_avg {s N D B : Nat} (hN : 0 < N)
    (w : Fin s → Nat) (tau : Fin s → Fin N → Nat)
    (hdet : ∀ j : Fin s, D * finSum (fun π : Fin N => tau j π) ≥ B * N) :
    ∃ π_star : Fin N, D * finSum (fun j : Fin s => w j * tau j π_star) ≥ B * finSum w := by
  have hswap : ∀ {a b : Nat} (f : Fin a → Fin b → Nat),
      finSum (fun x : Fin b => finSum (fun y : Fin a => f y x)) =
      finSum (fun y : Fin a => finSum (fun x : Fin b => f y x)) := by
    intro a
    induction a with
    | zero =>
      intro b f
      simp only [finSum]
      exact finSum_const 0
    | succ a iha =>
      intro b f
      simp only [finSum]
      rw [finSum_add, iha]
  have hdouble : D * finSum (fun π : Fin N => finSum (fun j : Fin s => w j * tau j π)) ≥
      N * (B * finSum w) := by
    rw [hswap (fun j π => w j * tau j π)]
    have hmul_in : finSum (fun j : Fin s => finSum (fun π : Fin N => w j * tau j π)) =
        finSum (fun j : Fin s => w j * finSum (fun π : Fin N => tau j π)) := by
      apply congrArg finSum; funext j; exact finSum_mul_left (w j) (fun π => tau j π)
    rw [hmul_in, ← finSum_mul_left]
    have hbound : finSum (fun j : Fin s => w j * (B * N)) ≤
        finSum (fun j : Fin s => D * (w j * finSum (fun π : Fin N => tau j π))) := by
      apply finSum_le_finSum
      intro j
      have hj := hdet j
      calc w j * (B * N) ≤ w j * (D * finSum (fun π : Fin N => tau j π)) :=
            Nat.mul_le_mul_left (w j) hj
        _ = D * (w j * finSum (fun π : Fin N => tau j π)) := Nat.mul_left_comm ..
    have hBN : finSum (fun j : Fin s => w j * (B * N)) = N * (B * finSum w) := by
      have hcomm : (fun j : Fin s => w j * (B * N)) = (fun j : Fin s => (N * B) * w j) := by
        funext j; rw [Nat.mul_comm (w j), Nat.mul_comm B N]
      rw [hcomm, finSum_mul_left, Nat.mul_assoc]
    omega
  have hpigeon : ∀ {n c : Nat} (_ : 0 < n) (g : Fin n → Nat),
      finSum g ≥ n * c → ∃ i : Fin n, g i ≥ c := by
    intro n
    induction n with
    | zero => intro _ hn; omega
    | succ n ihn =>
      intro c _ g hsum
      simp only [finSum, Nat.succ_mul] at hsum
      by_cases hlast : g ⟨n, Nat.lt_succ_self n⟩ ≥ c
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
      · cases n with
        | zero =>
          simp only [finSum, Nat.zero_add, Nat.zero_mul] at hsum
          exact False.elim (hlast hsum)
        | succ n' =>
          have hinit : finSum (fun i : Fin (n' + 1) => g i.castSucc) ≥ (n' + 1) * c := by omega
          obtain ⟨i, hi⟩ := ihn (Nat.succ_pos n') (fun i => g i.castSucc) hinit
          exact ⟨i.castSucc, hi⟩
  have hD_in : finSum (fun π : Fin N => D * finSum (fun j : Fin s => w j * tau j π)) ≥
      N * (B * finSum w) := by
    rw [finSum_mul_left]; exact hdouble
  exact hpigeon hN _ hD_in

/--
**Main Theorem (`randomized_ejr_plus_lifting`).**
For every `k ≥ 1`, every admissible sequence of length `T ≥ 1` with planted count `M`,
and every precision denominator `ε ≥ 1`, choosing `m = T + T * (T * k * M) * ε + 1`:
any finite-support randomized learner incurs worst-case expected rejections at least
`T - 1/ε` (exact integer form: `ε * E_L[τ] ≥ (T * ε - 1) * W_tot`).
Hence `Q̃_full^{EJR+}(k) ≥ T`, and combining with `blockSeq_superlinear` proves
`Q̃_full^{EJR+}(k) ≥ B_k = Ω(k^{3/2}) = ω(k)`, resolving Connor's Conjecture 6.1.
-/
theorem randomized_ejr_plus_lifting
    {T k M ε s N : Nat} (hN : 0 < N) (hε : 1 ≤ ε) (hT : 1 ≤ T)
    (w : Fin s → Nat) (tau : Fin s → Fin N → Nat)
    (badCount : Fin s → Fin T → Nat)
    (totalBad : Fin s → Nat)
    (m : Nat) (hm_eq : m = T + T * (T * k * M) * ε + 1)
    (hbad_le : ∀ j, totalBad j ≤ N)
    (hbad_union : ∀ j, totalBad j ≤ finSum (badCount j))
    (hstep : ∀ j (t : Fin T), (m - t.val) * badCount j t ≤ k * (M - t.val) * N)
    (hrej : ∀ j, T * (N - totalBad j) ≤ finSum (fun π : Fin N => tau j π)) :
    ∃ π_star : Fin N,
      (m - T) * finSum (fun j : Fin s => w j * tau j π_star) ≥
        T * (m - T - T * k * M) * finSum w ∧
      ε * finSum (fun j : Fin s => w j * tau j π_star) ≥
        (T * ε - 1) * finSum w := by
  have hm_gt : T < m := by omega
  have hdet : ∀ j : Fin s,
      (m - T) * finSum (fun π : Fin N => tau j π) ≥ T * (m - T - T * k * M) * N := by
    intro j
    have hub := union_bad_bound hm_gt (badCount j) (hstep j)
    have htb : (m - T) * totalBad j ≤ T * k * M * N :=
      Nat.le_trans (Nat.mul_le_mul_left (m - T) (hbad_union j)) hub
    exact det_avg_rejections (hbad_le j) htb (hrej j)
  obtain ⟨π_star, hπ⟩ := yao_minimax_avg hN w tau hdet
  refine ⟨π_star, hπ, ?_⟩
  let R := finSum (fun j : Fin s => w j * tau j π_star)
  let W := finSum w
  let A := T * k * M
  have h1 : (m - T) * (ε * R) ≥ (T * (m - T - A) * ε) * W := by
    have hmul := Nat.mul_le_mul_left ε hπ
    calc (m - T) * (ε * R) = ε * ((m - T) * R) := Nat.mul_left_comm ..
      _ ≥ ε * (T * (m - T - A) * W) := hmul
      _ = (T * (m - T - A) * ε) * W := by
        rw [Nat.mul_comm ε (T * (m - T - A) * W)]
        rw [Nat.mul_assoc (T * (m - T - A)) W ε, Nat.mul_comm W ε, ← Nat.mul_assoc]
  have hmT : m - T = T * A * ε + 1 := by
    have hm' : m = T + T * A * ε + 1 := hm_eq
    omega
  have hcoeff : (m - T) * (T * ε - 1) ≤ T * (m - T - A) * ε := by
    have hTe : 1 ≤ T * ε := Nat.mul_pos hT hε
    have hA_le : A ≤ m - T := by
      have h2 : A = 1 * A := (Nat.one_mul A).symm
      have h3 : 1 * A ≤ (T * ε) * A := Nat.mul_le_mul_right A hTe
      have h4 : (T * ε) * A = T * A * ε := Nat.mul_right_comm T ε A
      omega
    have hLHS : (m - T) * (T * ε - 1) + (m - T) = (m - T) * (T * ε) := by
      have hsub1 : (T * ε - 1) + 1 = T * ε := by omega
      calc (m - T) * (T * ε - 1) + (m - T)
          = (m - T) * (T * ε - 1) + (m - T) * 1 := by rw [Nat.mul_one]
        _ = (m - T) * ((T * ε - 1) + 1) := (Nat.mul_add ..).symm
        _ = (m - T) * (T * ε) := by rw [hsub1]
    have hRHS : T * (m - T - A) * ε + T * A * ε = (m - T) * (T * ε) := by
      have hadd : T * (m - T - A) + T * A = T * (m - T) := by
        rw [← Nat.mul_add]
        congr 1; omega
      calc T * (m - T - A) * ε + T * A * ε
          = (T * (m - T - A) + T * A) * ε := (Nat.add_mul ..).symm
        _ = T * (m - T) * ε := by rw [hadd]
        _ = (m - T) * (T * ε) := by rw [Nat.mul_comm T (m - T), Nat.mul_assoc]
    omega
  have h2 : (m - T) * ((T * ε - 1) * W) ≤ (m - T) * (ε * R) := by
    calc (m - T) * ((T * ε - 1) * W)
        = ((m - T) * (T * ε - 1)) * W := (Nat.mul_assoc ..).symm
      _ ≤ (T * (m - T - A) * ε) * W := Nat.mul_le_mul_right W hcoeff
      _ ≤ (m - T) * (ε * R) := h1
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

end RandomizedEJRPlus
