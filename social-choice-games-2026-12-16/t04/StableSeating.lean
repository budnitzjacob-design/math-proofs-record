/-!
# Exact Minimum-P3 Optimality for Pairwise-Stable Seating Arrangements
# (Affirmative Resolution of Glitzner 2026, arXiv:2607.27102v1, Section 5 Conjecture)

Zero-dependency Lean 4.36.0 formalization.
Uses only core Lean axioms: `[propext, Classical.choice, Quot.sound]`.
-/

namespace StableSeating

/-! ## 1. General Finite-List Counting & Injection Lemmas -/

def countP {α : Type} (p : α → Bool) (l : List α) : Nat :=
  (l.filter p).length

theorem countP_nil {α : Type} (p : α → Bool) : countP p [] = 0 := rfl

theorem countP_cons {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    countP p (x :: xs) = (if p x then 1 else 0) + countP p xs := by
  unfold countP
  cases h : p x <;> simp [List.filter, h] <;> omega

theorem countP_append {α : Type} (p : α → Bool) (l₁ l₂ : List α) :
    countP p (l₁ ++ l₂) = countP p l₁ + countP p l₂ := by
  induction l₁ with
  | nil => simp [countP]
  | cons x xs ih =>
    simp [countP_cons, ih]
    omega

theorem countP_le_length {α : Type} (p : α → Bool) (l : List α) :
    countP p l ≤ l.length := by
  induction l with
  | nil => simp [countP]
  | cons x xs ih =>
    rw [countP_cons]
    cases p x <;> simp <;> omega

theorem countP_zero_of_all_false {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false) : countP p l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [countP_cons, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
    rfl

theorem countP_disjoint_union {α : Type} (p q : α → Bool) (l : List α)
    (hdisj : ∀ x ∈ l, ¬(p x = true ∧ q x = true)) :
    countP (fun x => p x || q x) l = countP p l + countP q l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [countP_cons, countP_cons, countP_cons, ih (fun y hy => hdisj y (List.Mem.tail _ hy))]
    have hx := hdisj x (List.Mem.head _)
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem countP_tripartition {α : Type} (p q r : α → Bool) (l : List α)
    (hcov : ∀ x ∈ l, p x = true ∨ q x = true ∨ r x = true)
    (hpq : ∀ x ∈ l, ¬(p x = true ∧ q x = true))
    (hpr : ∀ x ∈ l, ¬(p x = true ∧ r x = true))
    (hqr : ∀ x ∈ l, ¬(q x = true ∧ r x = true)) :
    countP p l + countP q l + countP r l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [countP_cons, countP_cons, countP_cons]
    have h1 := hcov x (List.Mem.head _)
    have h2 := hpq x (List.Mem.head _)
    have h3 := hpr x (List.Mem.head _)
    have h4 := hqr x (List.Mem.head _)
    have ih' := ih (fun y hy => hcov y (List.Mem.tail _ hy))
                   (fun y hy => hpq y (List.Mem.tail _ hy))
                   (fun y hy => hpr y (List.Mem.tail _ hy))
                   (fun y hy => hqr y (List.Mem.tail _ hy))
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

theorem countP_split_by_pred {α : Type} (p q : α → Bool) (l : List α) :
    countP p l ≤ countP (fun x => p x && !q x) l + countP q l := by
  induction l with
  | nil => simp [countP]
  | cons x xs ih =>
    rw [countP_cons, countP_cons, countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp <;> omega

theorem nodup_filter {α : Type} (p : α → Bool) (l : List α) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    cases hp : p x
    · simp [List.filter, hp]
      exact ih h.2
    · simp [List.filter, hp]
      exact ⟨h.1, ih h.2⟩

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] (l₁ l₂ : List α)
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l₂ := hsub x (List.Mem.head _)
    have hpos : 0 < l₂.length := List.length_pos_of_mem hx
    have hlen : (l₂.erase x).length + 1 = l₂.length := by
      have h1 := List.length_erase_of_mem hx
      omega
    have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.Mem.tail _ hy))
    have ih' := ih (l₂.erase x) hnd.2 hsub'
    simp only [List.length_cons]
    omega

theorem nodup_map_of_injOn {α β : Type} (f : α → β) (l : List α) (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hxy : y = x := hinj y (List.Mem.tail _ hy) x (List.Mem.head _) hfy
    exact hnd.1 (hxy ▸ hy)

theorem countP_le_of_inj_map {α : Type} [DecidableEq α] (p q : α → Bool)
    (l₁ l₂ : List α) (f : α → α)
    (hnd₁ : l₁.Nodup)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, p x = true → p y = true → f x = f y → x = y)
    (hmap : ∀ x ∈ l₁, p x = true → f x ∈ l₂ ∧ q (f x) = true) :
    countP p l₁ ≤ countP q l₂ := by
  unfold countP
  have hnd_f : (l₁.filter p).Nodup := nodup_filter p l₁ hnd₁
  have hnd_m : ((l₁.filter p).map f).Nodup := by
    apply nodup_map_of_injOn f (l₁.filter p) hnd_f
    intro x hx y hy hxy
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_filter.mp hy
    exact hinj x hx'.1 y hy'.1 hx'.2 hy'.2 hxy
  have hsub : ∀ z ∈ (l₁.filter p).map f, z ∈ l₂.filter q := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hx' := List.mem_filter.mp hx
    have hm := hmap x hx'.1 hx'.2
    exact List.mem_filter.mpr hm
  have hle := length_le_of_nodup_subset ((l₁.filter p).map f) (l₂.filter q) hnd_m hsub
  simpa [List.length_map] using hle

/-! ## 2. Strict Preference Systems, Stable Partitions, and Stable Arrangements -/

/-- A complete strict preference system on `n` agents `Fin n`.
`rank i j < rank i k` means agent `i` strictly prefers `j` to `k`.
Self-rank `rank i i` is strictly worst (represents remaining unmatched / null). -/
structure StrictPrefSystem (n : Nat) where
  rank : Fin n → Fin n → Nat
  rank_inj : ∀ i j k, rank i j = rank i k → j = k
  self_worst : ∀ i j, j ≠ i → rank i j < rank i i

theorem StrictPrefSystem.rank_le_self {n : Nat} (I : StrictPrefSystem n) (i j : Fin n) :
    I.rank i j ≤ I.rank i i := by
  by_cases h : j = i
  · subst h; exact Nat.le_refl _
  · exact Nat.le_of_lt (I.self_worst i j h)

theorem StrictPrefSystem.not_lt_self {n : Nat} (I : StrictPrefSystem n) (i j : Fin n) :
    ¬(I.rank i i < I.rank i j) := by
  have := I.rank_le_self i j
  omega

/-- A stable partition `pi` (with inverse `pi_inv`) of a strict preference system `I`
in the sense of Tan (1991). -/
structure StablePartition {n : Nat} (I : StrictPrefSystem n) where
  pi : Fin n → Fin n
  pi_inv : Fin n → Fin n
  left_inv : ∀ i, pi_inv (pi i) = i
  right_inv : ∀ i, pi (pi_inv i) = i
  T1 : ∀ i, I.rank i (pi i) ≤ I.rank i (pi_inv i)
  T2 : ∀ i j, i ≠ j → ¬(I.rank i j < I.rank i (pi_inv i) ∧ I.rank j i < I.rank j (pi_inv j))

/-- A complete pairwise-stable arrangement on an undirected simple graph `G`
represented by its adjacency relation `adj` and best-neighbor map `b : Fin n → Fin n`
(where `b i = i` denotes an isolated vertex, i.e., `b(i) = null`). -/
structure StableArrangement {n : Nat} (I : StrictPrefSystem n) where
  adj : Fin n → Fin n → Prop
  adj_symm : ∀ i j, adj i j → adj j i
  adj_irrefl : ∀ i, ¬adj i i
  b : Fin n → Fin n
  b_adj : ∀ i, b i ≠ i → adj i (b i)
  b_best : ∀ i j, adj i j → I.rank i (b i) ≤ I.rank i j
  stable : ∀ i j, i ≠ j → ¬(I.rank i j < I.rank i (b i) ∧ I.rank j i < I.rank j (b j))

/-! ## 3. Classification of Agents Relative to a Stable Partition & Arrangement -/

section CoreProof

variable {n : Nat} {I : StrictPrefSystem n}
variable (P : StablePartition I) (M : StableArrangement I)

def isBPlus (v : Fin n) : Bool :=
  decide (I.rank v (M.b v) < I.rank v (P.pi_inv v))

def isBMinus (v : Fin n) : Bool :=
  decide (I.rank v (P.pi_inv v) < I.rank v (M.b v))

def isC0Ge3 (v : Fin n) : Bool :=
  decide (P.pi v ≠ P.pi_inv v ∧ M.b v = P.pi_inv v)

def isAsym (v : Fin n) : Bool :=
  decide (M.b v ≠ v ∧ M.b (M.b v) ≠ v)

/-- Lemma 1a: If `v ∈ B_-`, then `pi_inv v ∈ B_+`. -/
theorem pi_inv_in_BPlus_of_BMinus (v : Fin n) (hv : isBMinus P M v = true) :
    isBPlus P M (P.pi_inv v) = true := by
  unfold isBMinus at hv
  rw [decide_eq_true_eq] at hv
  unfold isBPlus
  rw [decide_eq_true_eq]
  have hne : v ≠ P.pi_inv v := by
    intro heq
    rw [← heq] at hv
    exact I.not_lt_self v (M.b v) hv
  have hnot_block := M.stable v (P.pi_inv v) hne
  have hge : I.rank (P.pi_inv v) (M.b (P.pi_inv v)) ≤ I.rank (P.pi_inv v) v := by
    have : ¬(I.rank (P.pi_inv v) v < I.rank (P.pi_inv v) (M.b (P.pi_inv v))) := fun hlt => hnot_block ⟨hv, hlt⟩
    omega
  have hpw : P.pi (P.pi_inv v) = v := P.right_inv v
  have ht1 : I.rank (P.pi_inv v) v ≤ I.rank (P.pi_inv v) (P.pi_inv (P.pi_inv v)) := by
    have h := P.T1 (P.pi_inv v)
    rwa [hpw] at h
  by_cases hcyc : v = P.pi_inv (P.pi_inv v)
  · have hbw_ne : M.b (P.pi_inv v) ≠ v := by
      intro hbw
      have hadj_wv : M.adj (P.pi_inv v) v := by
        have h := M.b_adj (P.pi_inv v) (by rw [hbw]; exact hne)
        rwa [hbw] at h
      have hadj_vw : M.adj v (P.pi_inv v) := M.adj_symm (P.pi_inv v) v hadj_wv
      have hbest_v := M.b_best v (P.pi_inv v) hadj_vw
      omega
    have hlt : I.rank (P.pi_inv v) (M.b (P.pi_inv v)) < I.rank (P.pi_inv v) v := by
      have hneq : I.rank (P.pi_inv v) (M.b (P.pi_inv v)) ≠ I.rank (P.pi_inv v) v := fun heq => hbw_ne (I.rank_inj (P.pi_inv v) _ _ heq)
      omega
    rwa [← hcyc]
  · have hlt : I.rank (P.pi_inv v) v < I.rank (P.pi_inv v) (P.pi_inv (P.pi_inv v)) := by
      have hneq : I.rank (P.pi_inv v) v ≠ I.rank (P.pi_inv v) (P.pi_inv (P.pi_inv v)) := fun heq => hcyc (I.rank_inj (P.pi_inv v) _ _ heq)
      omega
    omega

/-- Lemma 1b: If `v ∈ C0^{>=3}`, then `pi_inv v ∈ B_+`. -/
theorem pi_inv_in_BPlus_of_C0Ge3 (v : Fin n) (hv : isC0Ge3 P M v = true) :
    isBPlus P M (P.pi_inv v) = true := by
  unfold isC0Ge3 at hv
  rw [decide_eq_true_eq] at hv
  rcases hv with ⟨hcyc_v, hbv⟩
  unfold isBPlus
  rw [decide_eq_true_eq]
  have hpw : P.pi (P.pi_inv v) = v := P.right_inv v
  have hne : P.pi_inv v ≠ v := by
    intro heq
    have h1 : P.pi v = v := by rw [← heq, hpw, heq]
    exact hcyc_v (h1.trans heq.symm)
  have hadj_vw : M.adj v (P.pi_inv v) := by
    rw [← hbv]
    exact M.b_adj v (by rw [hbv]; exact hne)
  have hadj_wv : M.adj (P.pi_inv v) v := M.adj_symm v (P.pi_inv v) hadj_vw
  have hbest_w : I.rank (P.pi_inv v) (M.b (P.pi_inv v)) ≤ I.rank (P.pi_inv v) v := M.b_best (P.pi_inv v) v hadj_wv
  have ht1 : I.rank (P.pi_inv v) v ≤ I.rank (P.pi_inv v) (P.pi_inv (P.pi_inv v)) := by
    have h := P.T1 (P.pi_inv v)
    rwa [hpw] at h
  have hcyc_w : v ≠ P.pi_inv (P.pi_inv v) := by
    intro heq
    have h1 : P.pi v = P.pi_inv v := by
      have := congrArg P.pi heq
      rwa [P.right_inv] at this
    exact hcyc_v h1
  have hlt : I.rank (P.pi_inv v) v < I.rank (P.pi_inv v) (P.pi_inv (P.pi_inv v)) := by
    have hneq : I.rank (P.pi_inv v) v ≠ I.rank (P.pi_inv v) (P.pi_inv (P.pi_inv v)) := fun heq => hcyc_w (I.rank_inj (P.pi_inv v) _ _ heq)
    omega
  omega

/-- Lemma 2: If `w ∈ B_+` and `w ∉ R(M)` (i.e., `b` is symmetric at `w`),
then `b (b w) = w` and `b w ∈ B_- ∪ C0^{>=3}`. -/
theorem b_in_BMinus_or_C0Ge3 (w : Fin n)
    (hplus : isBPlus P M w = true) (hnot_asym : isAsym M w = false) :
    M.b (M.b w) = w ∧ (isBMinus P M (M.b w) = true ∨ isC0Ge3 P M (M.b w) = true) := by
  unfold isBPlus at hplus
  rw [decide_eq_true_eq] at hplus
  have hbw_ne : M.b w ≠ w := by
    intro heq
    rw [heq] at hplus
    exact I.not_lt_self w (P.pi_inv w) hplus
  have hsymm : M.b (M.b w) = w := by
    unfold isAsym at hnot_asym
    rw [decide_eq_false_iff_not] at hnot_asym
    exact Classical.byContradiction (fun h => hnot_asym ⟨hbw_ne, h⟩)
  refine ⟨hsymm, ?_⟩
  let u := M.b w
  have hne_wu : w ≠ u := fun h => hbw_ne h.symm
  have ht2 := P.T2 w u hne_wu
  have hle : I.rank u (P.pi_inv u) ≤ I.rank u w := by
    have : ¬(I.rank u w < I.rank u (P.pi_inv u)) := fun hlt => ht2 ⟨hplus, hlt⟩
    omega
  by_cases heq_u : w = P.pi_inv u
  · right
    unfold isC0Ge3
    rw [decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · intro hcyc_u
      -- If P.pi u = P.pi_inv u, then since w = P.pi_inv u, we have P.pi u = w,
      -- so P.pi_inv w = u = M.b w, contradicting rank w (M.b w) < rank w (P.pi_inv w).
      have hpu : P.pi u = w := hcyc_u.trans heq_u.symm
      have hinv_w : P.pi_inv w = u := by
        rw [← hpu, P.left_inv]
      simp [u, hinv_w] at hplus
    · exact hsymm.trans heq_u
  · left
    unfold isBMinus
    rw [decide_eq_true_eq]
    have hlt : I.rank u (P.pi_inv u) < I.rank u w := by
      have hneq : I.rank u (P.pi_inv u) ≠ I.rank u w := fun h => heq_u (I.rank_inj u _ _ h).symm
      omega
    simpa [u, hsymm] using hlt

/-- Disjointness of `B_+`, `B_-`, and `C0^{>=3}` at every agent. -/
theorem BMinus_C0Ge3_disj (v : Fin n) :
    ¬(isBMinus P M v = true ∧ isC0Ge3 P M v = true) := by
  intro ⟨h1, h2⟩
  unfold isBMinus at h1; unfold isC0Ge3 at h2
  rw [decide_eq_true_eq] at h1 h2
  rw [h2.2] at h1
  omega

theorem BPlus_BMinus_disj (v : Fin n) :
    ¬(isBPlus P M v = true ∧ isBMinus P M v = true) := by
  intro ⟨h1, h2⟩
  unfold isBPlus at h1; unfold isBMinus at h2
  rw [decide_eq_true_eq] at h1 h2
  omega

theorem BPlus_C0Ge3_disj (v : Fin n) :
    ¬(isBPlus P M v = true ∧ isC0Ge3 P M v = true) := by
  intro ⟨h1, h2⟩
  unfold isBPlus at h1; unfold isC0Ge3 at h2
  rw [decide_eq_true_eq] at h1 h2
  rw [h2.2] at h1
  omega

/-! ## 4. Upper Bound via Symmetric Best-Neighbor Matching -/

theorem upper_bound_BPlus (l : List (Fin n)) (hnd : l.Nodup)
    (hmem_all : ∀ v : Fin n, v ∈ l) :
    countP (isBPlus P M) l ≤
      countP (isBMinus P M) l + countP (isC0Ge3 P M) l + countP (isAsym M) l := by
  have hsplit := countP_split_by_pred (isBPlus P M) (isAsym M) l
  have hinj_le :
      countP (fun w => isBPlus P M w && !isAsym M w) l ≤
        countP (fun u => isBMinus P M u || isC0Ge3 P M u) l := by
    apply countP_le_of_inj_map _ _ l l M.b hnd
    · intro x _ y _ hx hy hxy
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx hy
      have hxx := (b_in_BMinus_or_C0Ge3 P M x hx.1 hx.2).1
      have hyy := (b_in_BMinus_or_C0Ge3 P M y hy.1 hy.2).1
      calc x = M.b (M.b x) := hxx.symm
        _ = M.b (M.b y) := by rw [hxy]
        _ = y := hyy
    · intro x _ hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
      refine ⟨hmem_all (M.b x), ?_⟩
      have hdisj := (b_in_BMinus_or_C0Ge3 P M x hx.1 hx.2).2
      cases hdisj with
      | inl h => simp [h]
      | inr h => simp [h]
  have hunion :
      countP (fun u => isBMinus P M u || isC0Ge3 P M u) l =
        countP (isBMinus P M) l + countP (isC0Ge3 P M) l :=
    countP_disjoint_union (isBMinus P M) (isC0Ge3 P M) l (fun x _ => BMinus_C0Ge3_disj P M x)
  omega

/-! ## 5. Cycle-by-Cycle Lower Bound & Parity Boost -/

/-- A cycle of a stable partition `P`, represented as a `Nodup` list of agents closed under `pi_inv`
whose length classifies its type (`len = 1` fixed point, `len = 2` transposition, `len ≥ 3` long cycle). -/
structure CycleOf (P : StablePartition I) where
  verts : List (Fin n)
  nodup : verts.Nodup
  closed : ∀ v ∈ verts, P.pi_inv v ∈ verts
  len_ge3_iff : ∀ v ∈ verts, verts.length ≥ 3 ↔ P.pi v ≠ P.pi_inv v

/-- On every cycle `C` of `P`, `|C ∩ B_-| + |C ∩ C0^{>=3}| ≤ |C ∩ B_+|`. -/
theorem cycle_balance (C : CycleOf P) :
    countP (isBMinus P M) C.verts + countP (isC0Ge3 P M) C.verts ≤
      countP (isBPlus P M) C.verts := by
  have hunion :
      countP (fun v => isBMinus P M v || isC0Ge3 P M v) C.verts =
        countP (isBMinus P M) C.verts + countP (isC0Ge3 P M) C.verts :=
    countP_disjoint_union (isBMinus P M) (isC0Ge3 P M) C.verts (fun x _ => BMinus_C0Ge3_disj P M x)
  rw [← hunion]
  apply countP_le_of_inj_map _ _ C.verts C.verts P.pi_inv C.nodup
  · intro x _ y _ _ _ hxy
    calc x = P.pi (P.pi_inv x) := (P.right_inv x).symm
      _ = P.pi (P.pi_inv y) := by rw [hxy]
      _ = y := P.right_inv y
  · intro x hx hpred
    refine ⟨C.closed x hx, ?_⟩
    simp only [Bool.or_eq_true] at hpred
    cases hpred with
    | inl h => exact pi_inv_in_BPlus_of_BMinus P M x h
    | inr h => exact pi_inv_in_BPlus_of_C0Ge3 P M x h

/-- On every odd cycle `C` of length ≥ 3, parity forces a strict surplus of at least 1:
`|C ∩ B_-| + |C ∩ C0^{>=3}| + 1 ≤ |C ∩ B_+|`. -/
theorem odd_ge3_cycle_surplus (C : CycleOf P)
    (hlen : C.verts.length ≥ 3) (hodd : C.verts.length % 2 = 1) :
    countP (isBMinus P M) C.verts + countP (isC0Ge3 P M) C.verts + 1 ≤
      countP (isBPlus P M) C.verts := by
  have hbal := cycle_balance P M C
  have htri :
      countP (isBPlus P M) C.verts + countP (isBMinus P M) C.verts +
        countP (isC0Ge3 P M) C.verts = C.verts.length := by
    apply countP_tripartition (isBPlus P M) (isBMinus P M) (isC0Ge3 P M) C.verts
    · intro v hv
      have hcyc : P.pi v ≠ P.pi_inv v := (C.len_ge3_iff v hv).mp hlen
      have htri_nat :
          I.rank v (M.b v) < I.rank v (P.pi_inv v) ∨
          I.rank v (P.pi_inv v) < I.rank v (M.b v) ∨
          I.rank v (M.b v) = I.rank v (P.pi_inv v) := by omega
      rcases htri_nat with hlt | hgt | heq
      · left; unfold isBPlus; rw [decide_eq_true_eq]; exact hlt
      · right; left; unfold isBMinus; rw [decide_eq_true_eq]; exact hgt
      · right; right; unfold isC0Ge3; rw [decide_eq_true_eq]
        exact ⟨hcyc, I.rank_inj v _ _ heq⟩
    · intro v _; exact BPlus_BMinus_disj P M v
    · intro v _; exact BPlus_C0Ge3_disj P M v
    · intro v _; exact BMinus_C0Ge3_disj P M v
  omega

/-- Number of odd cycles of length ≥ 3 in a cycle decomposition. -/
def numOddGe3 (cycles : List (CycleOf P)) : Nat :=
  (cycles.filter (fun C => decide (C.verts.length ≥ 3 ∧ C.verts.length % 2 = 1))).length

theorem flatten_cycle_lower_bound (cycles : List (CycleOf P)) :
    numOddGe3 P cycles +
      countP (isBMinus P M) (cycles.flatMap (fun C => C.verts)) +
      countP (isC0Ge3 P M) (cycles.flatMap (fun C => C.verts)) ≤
        countP (isBPlus P M) (cycles.flatMap (fun C => C.verts)) := by
  induction cycles with
  | nil => simp [numOddGe3, countP]
  | cons C cs ih =>
    simp only [List.flatMap_cons, countP_append]
    unfold numOddGe3 at ih ⊢
    by_cases hodd : C.verts.length ≥ 3 ∧ C.verts.length % 2 = 1
    · have hsurp := odd_ge3_cycle_surplus P M C hodd.1 hodd.2
      simp only [List.filter_cons, decide_eq_true hodd, ↓reduceIte, List.length_cons]
      omega
    · have hbal := cycle_balance P M C
      simp only [List.filter_cons, decide_eq_false hodd, Bool.false_eq_true, ↓reduceIte]
      omega

/-- A full cycle decomposition of `Fin n` for a stable partition `P`. -/
structure CycleDecomp (P : StablePartition I) where
  cycles : List (CycleOf P)
  nodup_all : (cycles.flatMap (fun C => C.verts)).Nodup
  mem_all : ∀ v : Fin n, v ∈ cycles.flatMap (fun C => C.verts)

/-- **Master Theorem (Asymmetric Best-Neighbor Lower Bound on Arbitrary Graphs)**:
For any strict preference system `I`, any stable partition `P` with cycle decomposition `D`,
and ANY complete pairwise-stable arrangement `M` on ANY undirected simple graph `G`,
the number of agents whose best neighbor does not reciprocate is at least `|O_I^{>=3}|`. -/
theorem master_asymmetric_lower_bound (D : CycleDecomp P) :
    numOddGe3 P D.cycles ≤ countP (isAsym M) (D.cycles.flatMap (fun C => C.verts)) := by
  have hlo := flatten_cycle_lower_bound P M D.cycles
  have hhi := upper_bound_BPlus P M (D.cycles.flatMap (fun C => C.verts)) D.nodup_all D.mem_all
  omega

end CoreProof

/-! ## 6. Bundle Specialization: Affirmative Resolution of Glitzner's Conjecture -/

/-- A `(r1, r2, r3)`-bundle arrangement of a strict preference system `I`:
a partition of `Fin n` into `P_1` singletons, `P_2` pairs, and `P_3` triples `(a, c, d)`
with center `c` adjacent to `a` and `d`, together with a complete stable arrangement `M` on it. -/
structure BundleArrangement {n : Nat} (I : StrictPrefSystem n) where
  p1s : List (Fin n)
  p2s : List (Fin n × Fin n)
  p3s : List (Fin n × Fin n × Fin n)
  M : StableArrangement I
  all_verts : List (Fin n) :=
    p1s ++ (p2s.flatMap (fun p => [p.1, p.2])) ++
      (p3s.flatMap (fun t => [t.1, t.2.1, t.2.2]))
  nodup_verts :
    (p1s ++ (p2s.flatMap (fun p => [p.1, p.2])) ++
      (p3s.flatMap (fun t => [t.1, t.2.1, t.2.2]))).Nodup
  mem_verts :
    ∀ v : Fin n, v ∈ p1s ++ (p2s.flatMap (fun p => [p.1, p.2])) ++
      (p3s.flatMap (fun t => [t.1, t.2.1, t.2.2]))
  p1_b : ∀ a ∈ p1s, M.b a = a
  p2_b : ∀ p ∈ p2s, M.b p.1 = p.2 ∧ M.b p.2 = p.1
  p3_b : ∀ t ∈ p3s,
    t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
    M.b t.1 = t.2.1 ∧ M.b t.2.2 = t.2.1 ∧
    (M.b t.2.1 = t.1 ∨ M.b t.2.1 = t.2.2)

theorem countP_perm_eq {α : Type} [DecidableEq α] (p : α → Bool) (l₁ l₂ : List α)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    countP p l₁ = countP p l₂ := by
  have h1 : countP p l₁ ≤ countP p l₂ := by
    apply countP_le_of_inj_map p p l₁ l₂ id hnd₁
    · intro x _ y _ _ _ h; exact h
    · intro x hx hp; exact ⟨(hiff x).mp hx, hp⟩
  have h2 : countP p l₂ ≤ countP p l₁ := by
    apply countP_le_of_inj_map p p l₂ l₁ id hnd₂
    · intro x _ y _ _ _ h; exact h
    · intro x hx hp; exact ⟨(hiff x).mpr hx, hp⟩
  omega

theorem bundle_asym_count_eq_r3 {n : Nat} {I : StrictPrefSystem n}
    (B : BundleArrangement I) :
    countP (isAsym B.M)
      (B.p1s ++ (B.p2s.flatMap (fun p => [p.1, p.2])) ++
        (B.p3s.flatMap (fun t => [t.1, t.2.1, t.2.2]))) = B.p3s.length := by
  rw [countP_append, countP_append]
  have hp1 : countP (isAsym B.M) B.p1s = 0 := by
    apply countP_zero_of_all_false
    intro a ha
    unfold isAsym
    rw [decide_eq_false_iff_not]
    intro h
    exact h.1 (B.p1_b a ha)
  have hp2 : countP (isAsym B.M) (B.p2s.flatMap (fun p => [p.1, p.2])) = 0 := by
    apply countP_zero_of_all_false
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨p, hp, hxp⟩
    have hpb := B.p2_b p hp
    unfold isAsym
    rw [decide_eq_false_iff_not]
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
    rcases hxp with rfl | rfl
    · exact h.2 (by rw [hpb.1, hpb.2])
    · exact h.2 (by rw [hpb.2, hpb.1])
  have hp3 : ∀ (l : List (Fin n × Fin n × Fin n)),
      (∀ t ∈ l, t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
        B.M.b t.1 = t.2.1 ∧ B.M.b t.2.2 = t.2.1 ∧
        (B.M.b t.2.1 = t.1 ∨ B.M.b t.2.1 = t.2.2)) →
      countP (isAsym B.M) (l.flatMap (fun t => [t.1, t.2.1, t.2.2])) = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons, countP_append, List.length_cons]
      have ht := hl t (List.Mem.head _)
      rcases ht with ⟨hne1, hne2, hne3, hb1, hb2, hbc⟩
      have hts := ih (fun x hx => hl x (List.Mem.tail _ hx))
      have hsingle : countP (isAsym B.M) [t.1, t.2.1, t.2.2] = 1 := by
        rw [countP_cons, countP_cons, countP_cons, countP_nil]
        rcases hbc with hc1 | hc2
        · have h1 : isAsym B.M t.1 = false := by
            unfold isAsym; rw [decide_eq_false_iff_not]; intro h; exact h.2 (by rw [hb1, hc1])
          have h2 : isAsym B.M t.2.1 = false := by
            unfold isAsym; rw [decide_eq_false_iff_not]; intro h; exact h.2 (by rw [hc1, hb1])
          have h3 : isAsym B.M t.2.2 = true := by
            unfold isAsym; rw [decide_eq_true_eq]
            exact ⟨by rw [hb2]; exact fun h => hne2 h.symm, by rw [hb2, hc1]; exact hne3⟩
          simp [h1, h2, h3]
        · have h1 : isAsym B.M t.1 = true := by
            unfold isAsym; rw [decide_eq_true_eq]
            exact ⟨by rw [hb1]; exact fun h => hne1 h.symm, by rw [hb1, hc2]; exact hne3.symm⟩
          have h2 : isAsym B.M t.2.1 = false := by
            unfold isAsym; rw [decide_eq_false_iff_not]; intro h; exact h.2 (by rw [hc2, hb2])
          have h3 : isAsym B.M t.2.2 = false := by
            unfold isAsym; rw [decide_eq_false_iff_not]; intro h; exact h.2 (by rw [hb2, hc2])
          simp [h1, h2, h3]
      omega
  rw [hp1, hp2, hp3 B.p3s B.p3_b]
  omega

/-- **Main Theorem (Affirmative Resolution of Glitzner 2026, Section 5 Conjecture)**:
For every strict preference system `I`, every stable partition `P` with cycle decomposition `D`,
and every `(r1, r2, r3)`-bundle `B` of `I`, we have `r3 ≥ |O_I^{>=3}|`.
Consequently, Algorithm 1 (`alg:klmbundle`), which computes a bundle with `r3 = |O_I^{>=3}|`,
ALWAYS minimizes the number of `P_3` components exactly. -/
theorem glitzner_conjecture_exact_min_P3 {n : Nat} {I : StrictPrefSystem n}
    (P : StablePartition I) (D : CycleDecomp P) (B : BundleArrangement I) :
    numOddGe3 P D.cycles ≤ B.p3s.length := by
  have hmaster := master_asymmetric_lower_bound P B.M D
  have hperm :
      countP (isAsym B.M) (D.cycles.flatMap (fun C => C.verts)) =
        countP (isAsym B.M)
          (B.p1s ++ (B.p2s.flatMap (fun p => [p.1, p.2])) ++
            (B.p3s.flatMap (fun t => [t.1, t.2.1, t.2.2]))) := by
    apply countP_perm_eq (isAsym B.M) _ _ D.nodup_all B.nodup_verts
    intro v
    exact ⟨fun _ => B.mem_verts v, fun _ => D.mem_all v⟩
  have hbundle := bundle_asym_count_eq_r3 B
  omega

/-- **Corollary (Sharpness Witness on 3 Agents)**:
The canonical 3-cycle strict preference system `0: 1 ≻ 2`, `1: 2 ≻ 0`, `2: 0 ≻ 1`
has `|O_I^{>=3}| = 1`, so every `(r1, r2, r3)`-bundle requires `r3 ≥ 1` (achieved by a single `P_3`). -/
def cycle3Rank : Fin 3 → Fin 3 → Nat
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 2

def cycle3Instance : StrictPrefSystem 3 where
  rank := cycle3Rank
  rank_inj := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ h
    match i, j, k with
    | 0, 0, 0 | 0, 1, 1 | 0, 2, 2
    | 1, 0, 0 | 1, 1, 1 | 1, 2, 2
    | 2, 0, 0 | 2, 1, 1 | 2, 2, 2 => rfl
    | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1
    | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1
    | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 =>
      simp [cycle3Rank] at h
  self_worst := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ h
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl h
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp [cycle3Rank]

def cycle3Pi : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

def cycle3PiInv : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩

def cycle3SP : StablePartition cycle3Instance where
  pi := cycle3Pi
  pi_inv := cycle3PiInv
  left_inv := by intro ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  right_inv := by intro ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  T1 := by intro ⟨i, hi⟩; match i with | 0 | 1 | 2 => simp [cycle3Instance, cycle3Rank, cycle3Pi, cycle3PiInv]
  T2 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ h
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl h
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
      simp [cycle3Instance, cycle3Rank, cycle3PiInv]

def cycle3Decomp : CycleDecomp cycle3SP where
  cycles := [{
    verts := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
    nodup := by decide
    closed := by intro ⟨v, hv⟩ _; match v with | 0 | 1 | 2 => simp [cycle3SP, cycle3PiInv]
    len_ge3_iff := by
      intro ⟨v, hv⟩ _
      match v with
      | 0 | 1 | 2 => simp [cycle3SP, cycle3Pi, cycle3PiInv]
  }]
  nodup_all := by decide
  mem_all := by intro ⟨v, hv⟩; match v with | 0 | 1 | 2 => simp

theorem cycle3_requires_P3 (B : BundleArrangement cycle3Instance) :
    1 ≤ B.p3s.length := by
  have h := glitzner_conjecture_exact_min_P3 cycle3SP cycle3Decomp B
  have h1 : numOddGe3 cycle3SP cycle3Decomp.cycles = 1 := by decide
  omega

end StableSeating
