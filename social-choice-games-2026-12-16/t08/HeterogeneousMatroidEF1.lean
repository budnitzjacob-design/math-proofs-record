/-! Cyclic partition matroids and an EF1 obstruction for Conjecture 4. -/

namespace HeterogeneousMatroidEF1

/-! ## 1. Finite Sets as Lists (`Nodup`) and Abstract Matroids -/

/-- A finite subset of `Fin N` represented as a predicate `Fin N → Bool`. -/
abbrev FinSet (N : Nat) := Fin N → Bool

def card {N : Nat} (S : FinSet N) : Nat :=
  ((List.finRange N).filter (fun i => S i)).length

def subSet {N : Nat} (A B : FinSet N) : Prop :=
  ∀ i : Fin N, A i = true → B i = true

def emptySet (N : Nat) : FinSet N := fun _ => false

def insertSet {N : Nat} (S : FinSet N) (x : Fin N) : FinSet N :=
  fun i => if i = x then true else S i

def eraseSet {N : Nat} (S : FinSet N) (x : Fin N) : FinSet N :=
  fun i => if i = x then false else S i

/-- Abstract matroid on `Fin N`: empty independent, hereditary, and augmentation axiom. -/
structure Matroid (N : Nat) where
  indep : FinSet N → Prop
  empty_indep : indep (emptySet N)
  hereditary : ∀ A B : FinSet N, indep B → subSet A B → indep A
  augment : ∀ A B : FinSet N, indep A → indep B → card A < card B →
    ∃ x : Fin N, B x = true ∧ A x = false ∧ indep (insertSet A x)

/-- Chromatic number `χ(M) ≤ n`: `Fin N` can be partitioned into `n` independent sets of `M`. -/
def ChromaticLe {N n : Nat} (M : Matroid N) : Prop :=
  ∃ f : Fin N → Fin n, ∀ a : Fin n, M.indep (fun i => decide (f i = a))

/-- A partition `f : Fin N → Fin n` is feasible for heterogeneous matroids `Ms : Fin n → Matroid N`. -/
def IsFeasible {N n : Nat} (Ms : Fin n → Matroid N) (f : Fin N → Fin n) : Prop :=
  ∀ a : Fin n, (Ms a).indep (fun i => decide (f i = a))

/-- Bundle of agent `a` under partition `f`. -/
def bundle {N n : Nat} (f : Fin N → Fin n) (a : Fin n) : FinSet N :=
  fun i => decide (f i = a)

/-- Additive valuation of a subset `S` under `v : Fin N → Nat`. -/
def valOf {N : Nat} (v : Fin N → Nat) (S : FinSet N) : Nat :=
  ((List.finRange N).filter (fun i => S i)).foldl (fun acc i => acc + v i) 0

/-- `EFr` for goods: for all `i, j`, there is a subset `R ⊆ Xⱼ` of size `≤ r` with `vᵢ(Xᵢ) ≥ vᵢ(Xⱼ \ R)`. -/
def IsEFrGoods {N n : Nat} (v : Fin n → Fin N → Nat) (r : Nat) (f : Fin N → Fin n) : Prop :=
  ∀ i j : Fin n, ∃ R : FinSet N,
    subSet R (bundle f j) ∧ card R ≤ r ∧
    valOf (v i) (bundle f i) ≥ valOf (v i) (fun e => bundle f j e && !R e)

/-- `EFr` for chores: for all `i, j`, there is a subset `R ⊆ Xᵢ` of size `≤ r` with `vᵢ(Xᵢ \ R) ≤ vᵢ(Xⱼ)`. -/
def IsEFrChores {N n : Nat} (v : Fin n → Fin N → Nat) (r : Nat) (f : Fin N → Fin n) : Prop :=
  ∀ i j : Fin n, ∃ R : FinSet N,
    subSet R (bundle f i) ∧ card R ≤ r ∧
    valOf (v i) (fun e => bundle f i e && !R e) ≤ valOf (v i) (bundle f j)

/-- Epistemic `EFr` for goods under heterogeneous matroids `Ms`:
for every agent `i`, there is a feasible partition `g` with `bundle g i = bundle f i`
such that `i` does not envy any `j` up to `r` goods in `g`. -/
def IsEpistemicEFrGoods {N n : Nat} (Ms : Fin n → Matroid N)
    (v : Fin n → Fin N → Nat) (r : Nat) (f : Fin N → Fin n) : Prop :=
  ∀ i : Fin n, ∃ g : Fin N → Fin n,
    IsFeasible Ms g ∧ (∀ e, bundle g i e = bundle f i e) ∧
    ∀ j : Fin n, ∃ R : FinSet N,
      subSet R (bundle g j) ∧ card R ≤ r ∧
      valOf (v i) (bundle g i) ≥ valOf (v i) (fun e => bundle g j e && !R e)

/-- Epistemic `EFr` for chores under heterogeneous matroids `Ms`. -/
def IsEpistemicEFrChores {N n : Nat} (Ms : Fin n → Matroid N)
    (v : Fin n → Fin N → Nat) (r : Nat) (f : Fin N → Fin n) : Prop :=
  ∀ i : Fin n, ∃ g : Fin N → Fin n,
    IsFeasible Ms g ∧ (∀ e, bundle g i e = bundle f i e) ∧
    ∀ j : Fin n, ∃ R : FinSet N,
      subSet R (bundle g i) ∧ card R ≤ r ∧
      valOf (v i) (fun e => bundle g i e && !R e) ≤ valOf (v i) (bundle g j)

/-! ## 2. List Counting & Sum Helpers -/

theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

theorem foldl_add_filter_le_card {α : Type} (l : List α) (p : α → Bool) (v : α → Nat)
    (hv : ∀ x, v x ≤ 1) :
    (l.filter p).foldl (fun acc x => acc + v x) 0 ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_shift]
      have := hv x
      omega

theorem foldl_add_split {α : Type} (l : List α) (p q : α → Bool) (v : α → Nat) :
    (l.filter p).foldl (fun acc x => acc + v x) 0 =
    (l.filter (fun x => p x && q x)).foldl (fun acc x => acc + v x) 0 +
    (l.filter (fun x => p x && !q x)).foldl (fun acc x => acc + v x) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · simp [ih]
    · simp [ih]
    · simp only [Bool.true_and, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (xs.filter p) v (v x), foldl_add_shift (xs.filter (fun x => p x && !q x)) v (v x), ih]
      omega
    · simp only [Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (xs.filter p) v (v x), foldl_add_shift (xs.filter (fun x => p x && q x)) v (v x), ih]
      omega

theorem valOf_sub_ge {N : Nat} (v : Fin N → Nat) (hv : ∀ e, v e ≤ 1)
    (S R : FinSet N) :
    valOf v (fun e => S e && !R e) + card R ≥ valOf v S := by
  have hsplit := foldl_add_split (List.finRange N) S R v
  have hR : ((List.finRange N).filter (fun e => S e && R e)).foldl (fun acc e => acc + v e) 0 ≤
      ((List.finRange N).filter (fun e => S e && R e)).length :=
    foldl_add_filter_le_card _ _ v hv
  have hlen : ((List.finRange N).filter (fun e => S e && R e)).length ≤ card R := by
    unfold card
    clear hsplit hR
    induction List.finRange N with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases S x <;> cases R x <;> simp <;> omega
  have hv1 : valOf v S = ((List.finRange N).filter S).foldl (fun acc x => acc + v x) 0 := rfl
  have hv2 : valOf v (fun e => S e && !R e) = ((List.finRange N).filter (fun x => S x && !R x)).foldl (fun acc x => acc + v x) 0 := rfl
  rw [hv1, hv2, hsplit]
  omega

theorem list_filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    cases hp : p x
    · cases q x <;> simp <;> omega
    · have hq : q x = true := h x (List.mem_cons_self ..) hp
      simp [hq]; omega

theorem list_filter_length_lt_exists {α : Type} (l : List α) (p q : α → Bool)
    (hlt : (l.filter p).length < (l.filter q).length) :
    ∃ x ∈ l, q x = true ∧ p x = false := by
  induction l with
  | nil => simp at hlt
  | cons x xs ih =>
    simp only [List.filter_cons] at hlt
    cases hp : p x <;> cases hq : q x
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte] at hlt
      rcases ih hlt with ⟨y, hy, hqy, hpy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hqy, hpy⟩
    · exact ⟨x, List.mem_cons_self .., hq, hp⟩
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlt
      rcases ih (by omega) with ⟨y, hy, hqy, hpy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hqy, hpy⟩
    · simp only [hp, hq, ↓reduceIte, List.length_cons] at hlt
      rcases ih (by omega) with ⟨y, hy, hqy, hpy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hqy, hpy⟩

/-! ## 3. Unit-Capacity Partition Matroids (Full 3-Axiom Verification) -/

/-- A unit-capacity partition matroid defined by a block assignment `blk : Fin N → Fin B`:
a subset `S` is independent iff `S` contains at most one element in each block. -/
theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

def unitPartIndep {N B : Nat} (blk : Fin N → Fin B) (S : FinSet N) : Prop :=
  ∀ i j : Fin N, S i = true → S j = true → blk i = blk j → i = j

theorem unitPartIndep_card_le {N B : Nat} (blk : Fin N → Fin B) (S : FinSet N)
    (hS : unitPartIndep blk S) :
    card S ≤ ((List.finRange B).filter (fun b => (List.finRange N).any (fun i => S i && decide (blk i = b)))).length := by
  -- Every element `i ∈ S` maps injectively via `blk` into the hit blocks.
  have hsub : ∀ l : List (Fin N), l.Nodup →
      (∀ i ∈ l, S i = true) →
      l.length ≤ ((List.finRange B).filter (fun b => l.any (fun i => decide (blk i = b)))).length := by
    intro l hnd hall
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2 (fun y hy => hall y (List.mem_cons_of_mem x hy))
      -- `blk x` is not hit by any `y ∈ xs` because `S x = true`, `S y = true`, and `x ∉ xs`.
      have hnot : xs.any (fun i => decide (blk i = blk x)) = false := by
        cases h : xs.any (fun i => decide (blk i = blk x))
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨y, hy, hby⟩
          have hbe : blk y = blk x := of_decide_eq_true hby
          have hyx : y = x := hS y x (hall y (List.mem_cons_of_mem x hy)) (hall x (List.mem_cons_self ..)) hbe
          subst hyx
          exact hnd.1 hy
      -- Adding `blk x` strictly increases the number of hit blocks in `List.finRange B`.
      have hinc : ∀ L : List (Fin B), blk x ∈ L → L.Nodup →
          (L.filter (fun b => xs.any (fun i => decide (blk i = b)))).length + 1 ≤
          (L.filter (fun b => (x :: xs).any (fun i => decide (blk i = b)))).length := by
        intro L hmem hLnd
        induction L with
        | nil => cases hmem
        | cons b bs ihL =>
          rw [List.nodup_cons] at hLnd
          simp only [List.filter_cons, List.any_cons]
          by_cases hbx : b = blk x
          · subst hbx
            simp only [decide_true, Bool.true_or, hnot, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have hle : (bs.filter (fun b => xs.any (fun i => decide (blk i = b)))).length ≤
                (bs.filter (fun b => decide (blk x = b) || xs.any (fun i => decide (blk i = b)))).length :=
              list_filter_length_le_of_imp bs _ _ (fun _ _ hp => by simp [hp])
            omega
          · have hmem' : blk x ∈ bs := by
              rcases List.mem_cons.mp hmem with rfl | h
              · exact absurd rfl hbx
              · exact h
            have hstep := ihL hmem' hLnd.2
            have hne : decide (blk x = b) = false := decide_eq_false (fun h => hbx h.symm)
            have hstep' : (bs.filter (fun b => xs.any (fun i => decide (blk i = b)))).length + 1 ≤
                (bs.filter (fun b => decide (blk x = b) || xs.any (fun i => decide (blk i = b)))).length := hstep
            simp only [hne, Bool.false_or]
            cases xs.any (fun i => decide (blk i = b)) <;> simp <;> omega
      have hbx_mem : blk x ∈ List.finRange B := List.mem_finRange _
      have h1 := hinc (List.finRange B) hbx_mem (List.nodup_finRange B)
      simp only [List.length_cons]
      omega
  have hnd : ((List.finRange N).filter (fun i => S i)).Nodup :=
    nodup_filter _ (List.nodup_finRange N)
  have hall : ∀ i ∈ (List.finRange N).filter (fun i => S i), S i = true := by
    intro i hi; exact (List.mem_filter.mp hi).2
  have hmain := hsub _ hnd hall
  have heq : (List.finRange B).filter (fun b => ((List.finRange N).filter (fun i => S i)).any (fun i => decide (blk i = b))) =
      (List.finRange B).filter (fun b => (List.finRange N).any (fun i => S i && decide (blk i = b))) := by
    congr 1; funext b
    induction List.finRange N with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.filter_cons, List.any_cons]
      cases S y <;> simp [ih]
  rw [heq] at hmain
  exact hmain

theorem unitPartIndep_card_eq_hit {N B : Nat} (blk : Fin N → Fin B) (S : FinSet N)
    (hS : unitPartIndep blk S) :
    card S = ((List.finRange B).filter (fun b => (List.finRange N).any (fun i => S i && decide (blk i = b)))).length := by
  have hle := unitPartIndep_card_le blk S hS
  -- Reverse inequality: every hit block has at least one witness in `S` mapped to it.
  have hge : ∀ L : List (Fin B), L.Nodup →
      (L.filter (fun b => (List.finRange N).any (fun i => S i && decide (blk i = b)))).length ≤
      ((List.finRange N).filter (fun i => S i && decide (blk i ∈ L))).length := by
    intro L hnd
    induction L with
    | nil => simp
    | cons b bs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      simp only [List.filter_cons]
      cases hhit : (List.finRange N).any (fun i => S i && decide (blk i = b))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hle2 := list_filter_length_le_of_imp (List.finRange N)
          (fun i => S i && decide (blk i ∈ bs))
          (fun i => S i && decide (blk i ∈ b :: bs))
          (fun i _ hi => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
            exact ⟨hi.1, List.mem_cons_of_mem b hi.2⟩)
        omega
      · simp only [↓reduceIte, List.length_cons]
        rw [List.any_eq_true] at hhit
        rcases hhit with ⟨x, hx, hxb⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hxb
        -- `x` satisfies `S x = true ∧ blk x = b`, so `blk x ∈ b :: bs` but `blk x ∉ bs`.
        have hinc : ∀ M : List (Fin N), x ∈ M → M.Nodup →
            (M.filter (fun i => S i && decide (blk i ∈ bs))).length + 1 ≤
            (M.filter (fun i => S i && decide (blk i ∈ b :: bs))).length := by
          intro M hxm hMnd
          induction M with
          | nil => cases hxm
          | cons y ys ihM =>
            rw [List.nodup_cons] at hMnd
            simp only [List.filter_cons]
            by_cases hyx : y = x
            · subst hyx
              have hnotbs : decide (blk y ∈ bs) = false := decide_eq_false (by rw [hxb.2]; exact hnd.1)
              have hinbbs : decide (blk y ∈ b :: bs) = true := decide_eq_true (by rw [hxb.2]; exact List.mem_cons_self ..)
              simp only [hxb.1, hnotbs, hinbbs, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              have hle3 := list_filter_length_le_of_imp ys
                (fun i => S i && decide (blk i ∈ bs))
                (fun i => S i && decide (blk i ∈ b :: bs))
                (fun i _ hi => by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
                  exact ⟨hi.1, List.mem_cons_of_mem b hi.2⟩)
              omega
            · have hxm' : x ∈ ys := by
                rcases List.mem_cons.mp hxm with rfl | h
                · exact absurd rfl hyx
                · exact h
              have hstep := ihM hxm' hMnd.2
              cases h1 : S y && decide (blk y ∈ bs)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases S y && decide (blk y ∈ b :: bs) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
              · have h2 : (S y && decide (blk y ∈ b :: bs)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
                  exact ⟨h1.1, List.mem_cons_of_mem b h1.2⟩
                simp only [h2, ↓reduceIte, List.length_cons]; omega
        have hstep := hinc (List.finRange N) hx (List.nodup_finRange N)
        omega
  have hge' := hge (List.finRange B) (List.nodup_finRange B)
  have hsimp : (List.finRange N).filter (fun i => S i && decide (blk i ∈ List.finRange B)) =
      (List.finRange N).filter (fun i => S i) := by
    congr 1; funext i
    simp [List.mem_finRange]
  rw [hsimp] at hge'
  unfold card at hle ⊢
  omega

/-- **Theorem 1 (Unit-Capacity Partition Matroids Satisfy All Three Matroid Axioms)**. -/
def unitPartMatroid {N B : Nat} (blk : Fin N → Fin B) : Matroid N where
  indep := unitPartIndep blk
  empty_indep := fun _ _ h => by simp [emptySet] at h
  hereditary := fun A B hB hAB i j hi hj hblk => hB i j (hAB i hi) (hAB j hj) hblk
  augment := fun S T hS hT hlt => by
    rw [unitPartIndep_card_eq_hit blk S hS, unitPartIndep_card_eq_hit blk T hT] at hlt
    rcases list_filter_length_lt_exists (List.finRange B) _ _ hlt with ⟨b, _, hbT, hbS⟩
    rw [List.any_eq_true] at hbT
    rcases hbT with ⟨x, _, hxT⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxT
    have hxS_false : S x = false := by
      cases hSx : S x
      · rfl
      · exfalso
        have : (List.finRange N).any (fun i => S i && decide (blk i = b)) = true :=
          List.any_eq_true.mpr ⟨x, List.mem_finRange x, by simp [hSx, hxT.2]⟩
        rw [this] at hbS; cases hbS
    refine ⟨x, hxT.1, hxS_false, ?_⟩
    intro i j hi hj hblk
    simp only [insertSet] at hi hj
    by_cases hix : i = x <;> by_cases hjx : j = x
    · rw [hix, hjx]
    · subst hix
      simp only [hjx, ↓reduceIte] at hj
      exfalso
      have : (List.finRange N).any (fun k => S k && decide (blk k = b)) = true :=
        List.any_eq_true.mpr ⟨j, List.mem_finRange j, by simp [hj, hblk.symm, hxT.2]⟩
      rw [this] at hbS; cases hbS
    · subst hjx
      simp only [hix, ↓reduceIte] at hi
      exfalso
      have : (List.finRange N).any (fun k => S k && decide (blk k = b)) = true :=
        List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hi, hblk, hxT.2]⟩
      rw [this] at hbS; cases hbS
    · simp only [hix, hjx, ↓reduceIte] at hi hj
      exact hS i j hi hj hblk

/-! ## 4. The Cyclic Shift Construction for ALL `n ≥ 2`, `m ≥ 1` -/

/-- Unshifted block index `i / n` in `Fin m` for `i : Fin (n * m)`. -/
def unshiftedBlk (n m : Nat) (_hn : 0 < n) (i : Fin (n * m)) : Fin m :=
  ⟨i.val / n, Nat.div_lt_of_lt_mul i.isLt⟩

/-- Shifted block index `((i + n * m - 1) % (n * m)) / n` in `Fin m`,
pairing `{n*j + 1, ..., n*j + n - 1, n*(j+1) mod (nm)}`. -/
def shiftedBlk (n m : Nat) (hn : 0 < n) (hm : 0 < m) (i : Fin (n * m)) : Fin m :=
  ⟨((i.val + n * m - 1) % (n * m)) / n, by
    have hpos : 0 < n * m := Nat.mul_pos hn hm
    have hmod : (i.val + n * m - 1) % (n * m) < n * m := Nat.mod_lt _ hpos
    exact Nat.div_lt_of_lt_mul hmod⟩

/-- Heterogeneous matroid profile on `Fin (n * m)`:
agent `0` gets the shifted partition matroid `M₁`, agents `1, ..., n-1` get the unshifted matroid `M₂`. -/
def hetMatroids (n m : Nat) (hn : 0 < n) (hm : 0 < m) : Fin n → Matroid (n * m) :=
  fun a =>
    if a.val = 0 then unitPartMatroid (shiftedBlk n m hn hm)
    else unitPartMatroid (unshiftedBlk n m hn)

/-- **Theorem 2a**: The unshifted matroid `M₂` has chromatic number `≤ n`. -/
theorem unshifted_chromaticLe (n m : Nat) (hn : 0 < n) :
    ChromaticLe (n := n) (unitPartMatroid (unshiftedBlk n m hn)) := by
  refine ⟨fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩, ?_⟩
  intro a i j hi hj hblk
  simp only [decide_eq_true_eq] at hi hj
  have hmod : i.val % n = j.val % n := by
    have h1 : i.val % n = a.val := congrArg Fin.val hi
    have h2 : j.val % n = a.val := congrArg Fin.val hj
    omega
  have hdiv : i.val / n = j.val / n := congrArg Fin.val hblk
  apply Fin.ext
  have hi_eq := Nat.div_add_mod i.val n
  have hj_eq := Nat.div_add_mod j.val n
  rw [hdiv] at hi_eq
  omega

/-- **Theorem 2b**: The shifted matroid `M₁` has chromatic number `≤ n`. -/
theorem shifted_chromaticLe (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    ChromaticLe (n := n) (unitPartMatroid (shiftedBlk n m hn hm)) := by
  refine ⟨fun i => ⟨((i.val + n * m - 1) % (n * m)) % n, Nat.mod_lt _ hn⟩, ?_⟩
  intro a i j hi hj hblk
  simp only [decide_eq_true_eq] at hi hj
  let si := (i.val + n * m - 1) % (n * m)
  let sj := (j.val + n * m - 1) % (n * m)
  have hmod : si % n = sj % n := by
    have h1 : si % n = a.val := congrArg Fin.val hi
    have h2 : sj % n = a.val := congrArg Fin.val hj
    omega
  have hdiv : si / n = sj / n := congrArg Fin.val hblk
  have hseq : si = sj := by
    have h1 := Nat.div_add_mod si n
    have h2 := Nat.div_add_mod sj n
    rw [hdiv] at h1
    omega
  -- `i ↦ (i + nm - 1) % (nm)` is injective on `Fin (nm)`.
  have hpos : 0 < n * m := Nat.mul_pos hn hm
  have hinj : i.val = j.val := by
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · have h1 : si = n * m - 1 := by
        dsimp [si]; rw [hi0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : sj = j.val - 1 := by
        dsimp [sj]
        have : j.val + n * m - 1 = (j.val - 1) + n * m := by omega
        rw [this, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
      have := j.isLt; omega
    · have h1 : si = i.val - 1 := by
        dsimp [si]
        have : i.val + n * m - 1 = (i.val - 1) + n * m := by omega
        rw [this, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
      have h2 : sj = n * m - 1 := by
        dsimp [sj]; rw [hj0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have := i.isLt; omega
    · have h1 : si = i.val - 1 := by
        dsimp [si]
        have : i.val + n * m - 1 = (i.val - 1) + n * m := by omega
        rw [this, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
      have h2 : sj = j.val - 1 := by
        dsimp [sj]
        have : j.val + n * m - 1 = (j.val - 1) + n * m := by omega
        rw [this, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
      omega
  exact Fin.ext hinj

/-- **Theorem 2c**: Every matroid in `hetMatroids n m` has chromatic number `≤ n`. -/
theorem hetMatroids_chromaticLe (n m : Nat) (hn : 0 < n) (hm : 0 < m) (a : Fin n) :
    ChromaticLe (n := n) (hetMatroids n m hn hm a) := by
  unfold hetMatroids
  split
  · exact shifted_chromaticLe n m hn hm
  · exact unshifted_chromaticLe n m hn

/-! ## 5. Exact Feasibility Rigidity Dichotomy -/

/-- Identical binary additive valuation: `v(i) = 1` iff `i % n = 0`, else `0`. -/
def multVal (n m : Nat) : Fin (n * m) → Nat :=
  fun i => if i.val % n = 0 then 1 else 0

theorem multVal_le_one (n m : Nat) (i : Fin (n * m)) : multVal n m i ≤ 1 := by
  unfold multVal; split <;> omega

/-- In any feasible partition `f` of `hetMatroids n m`, every unshifted block `j < m`
contains at most one element of `f⁻¹(a)` for each `a ≠ 0`, and therefore contains AT LEAST
one element of `f⁻¹(0)`. -/
theorem agent0_hits_every_unshifted_block (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (f : Fin (n * m) → Fin n) (hf : IsFeasible (hetMatroids n m hn hm) f)
    (j : Fin m) :
    ∃ r : Fin n, (f ⟨n * j.val + r.val, by
        have hj := j.isLt; have hr := r.isLt
        have : n * (j.val + 1) ≤ n * m := Nat.mul_le_mul_left n hj
        rw [Nat.mul_add, Nat.mul_one] at this; omega⟩).val = 0 := by
  -- Define the map `g : Fin n → Fin n` on block `j` by `g(r) = f(n*j + r)`.
  let elem : Fin n → Fin (n * m) := fun r =>
    ⟨n * j.val + r.val, by
      have hj := j.isLt; have hr := r.isLt
      have : n * (j.val + 1) ≤ n * m := Nat.mul_le_mul_left n hj
      rw [Nat.mul_add, Nat.mul_one] at this; omega⟩
  -- If no `r` maps to `0`, then `r ↦ f(elem r)` maps `Fin n` injectively into `{1, ..., n-1}`,
  -- contradicting pigeonhole (`n ≤ n - 1`).
  apply Classical.byContradiction; intro hnone
  have hne0 : ∀ r : Fin n, (f (elem r)).val ≠ 0 := by
    intro r h0; exact hnone ⟨r, h0⟩
  -- For `r1 ≠ r2`, `f(elem r1) ≠ f(elem r2)` because both lie in unshifted block `j`
  -- and `f(elem r1) ≠ 0` has unshifted independence.
  have hinj : ∀ r1 r2 : Fin n, f (elem r1) = f (elem r2) → r1 = r2 := by
    intro r1 r2 heq
    have ha := hf (f (elem r1))
    unfold hetMatroids at ha
    have h0 : (f (elem r1)).val ≠ 0 := hne0 r1
    simp only [h0, ↓reduceIte] at ha
    have hblk : unshiftedBlk n m hn (elem r1) = unshiftedBlk n m hn (elem r2) := by
      apply Fin.ext
      change (n * j.val + r1.val) / n = (n * j.val + r2.val) / n
      have h1 : (n * j.val + r1.val) / n = j.val := by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt r1.isLt]; omega
      have h2 : (n * j.val + r2.val) / n = j.val := by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt r2.isLt]; omega
      rw [h1, h2]
    have hmem1 : decide (f (elem r1) = f (elem r1)) = true := decide_eq_true rfl
    have hmem2 : decide (f (elem r2) = f (elem r1)) = true := decide_eq_true heq.symm
    have helem := ha (elem r1) (elem r2) hmem1 hmem2 hblk
    apply Fin.ext
    have hval := congrArg Fin.val helem
    dsimp [elem] at hval
    omega
  -- Map `Fin n` into `List.finRange n` avoiding `0`: `(List.finRange n).map (f ∘ elem)` has length `n`,
  -- is `Nodup`, and every element lies in `(List.finRange n).filter (·.val ≠ 0)` which has length `n - 1`.
  let mapped := (List.finRange n).map (fun r => f (elem r))
  have hnd : mapped.Nodup := by
    have hfn : ∀ l : List (Fin n), l.Nodup → (l.map (fun r => f (elem r))).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
        have := hinj y x hyx
        subst this
        exact hl.1 hy
    exact hfn _ (List.nodup_finRange n)
  let nonz := (List.finRange n).filter (fun a => decide (a.val ≠ 0))
  have hsub : ∀ a ∈ mapped, a ∈ nonz := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨r, _, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hne0 r)⟩
  -- `mapped.length ≤ nonz.length`
  have hle : ∀ (l1 l2 : List (Fin n)), l1.Nodup → (∀ a ∈ l1, a ∈ l2) → l1.length ≤ l2.length := by
    intro l1
    induction l1 with
    | nil => intros; simp
    | cons x xs ih =>
      intro l2 hnd1 hsub1
      rw [List.nodup_cons] at hnd1
      have hx : x ∈ l2 := hsub1 x (List.mem_cons_self ..)
      have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
        intro y hy
        have hyne : y ≠ x := fun h => hnd1.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hyne).mpr (hsub1 y (List.mem_cons_of_mem x hy))
      have hlen_er : (l2.erase x).length + 1 = l2.length := by
        rw [List.length_erase_of_mem hx]
        have : 0 < l2.length := List.length_pos_of_mem hx
        omega
      have := ih (l2.erase x) hnd1.2 hsub'
      simp only [List.length_cons]
      omega
  have hlen1 : mapped.length = n := by simp [mapped]
  have hlen2 : nonz.length < n := by
    have h0mem : (⟨0, hn⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
    have hnot : (⟨0, hn⟩ : Fin n) ∉ nonz := by
      intro h; have := (List.mem_filter.mp h).2; simp at this
    have hlt_aux : ∀ (L : List (Fin n)) (x : Fin n), x ∈ L → L.Nodup →
        (L.filter (fun a => decide (a.val ≠ 0))).length < L.length ∨ x.val ≠ 0 := by
      intro L x hx hLnd
      induction L with
      | nil => cases hx
      | cons y ys ih =>
        rw [List.nodup_cons] at hLnd
        simp only [List.filter_cons, List.length_cons]
        rcases List.mem_cons.mp hx with rfl | hmem
        · by_cases hx0 : x.val = 0
          · left
            have hdec : decide (x.val ≠ 0) = false := decide_eq_false (by omega)
            simp only [hdec, Bool.false_eq_true, ↓reduceIte]
            have := List.length_filter_le (fun a : Fin n => decide (a.val ≠ 0)) ys
            omega
          · exact Or.inr hx0
        · rcases ih hmem hLnd.2 with hlt' | hne'
          · left
            cases decide (y.val ≠ 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte, List.length_cons]; omega
          · exact Or.inr hne'
    rcases hlt_aux (List.finRange n) ⟨0, hn⟩ h0mem (List.nodup_finRange n) with hlt' | hne'
    · rw [List.length_finRange] at hlt'; exact hlt'
    · exact absurd rfl hne'
  have h1 := hle mapped nonz hnd hsub
  omega

/-- **Theorem 3 (Exact Feasibility Rigidity Dichotomy)**:
In EVERY feasible partition `f` of `hetMatroids n m`:
either `f(n * j) = 0` for ALL `j < m` (agent 0 captures ALL `m` valuable items),
or `f(n * j) ≠ 0` for ALL `j < m` (agent 0 captures ZERO valuable items). -/
theorem cycle_rigidity_dichotomy (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (f : Fin (n * m) → Fin n) (hf : IsFeasible (hetMatroids n m hn hm) f) :
    (∀ j : Fin m, (f ⟨n * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hn⟩).val = 0) ∨
    (∀ j : Fin m, (f ⟨n * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hn⟩).val ≠ 0) := by
  -- Key step: if `f(n * j) ≠ 0`, then `f(n * ((j + 1) % m)) ≠ 0`.
  have hprop : ∀ j : Fin m,
      (f ⟨n * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hn⟩).val ≠ 0 →
      (f ⟨n * ((j.val + 1) % m), Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hm) hn⟩).val ≠ 0 := by
    intro j hj_ne hnext0
    rcases agent0_hits_every_unshifted_block n m hn hm f hf j with ⟨r, hr0⟩
    have hr_pos : 0 < r.val := by
      apply Classical.byContradiction; intro h0
      have hr0' : r.val = 0 := by omega
      have heq : (⟨n * j.val + r.val, by
          have hj := j.isLt; have hr := r.isLt
          have : n * (j.val + 1) ≤ n * m := Nat.mul_le_mul_left n hj
          rw [Nat.mul_add, Nat.mul_one] at this; omega⟩ : Fin (n * m)) =
          ⟨n * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hn⟩ := by
        apply Fin.ext; simp [hr0']
      rw [heq] at hr0
      exact hj_ne hr0
    let e1 : Fin (n * m) := ⟨n * j.val + r.val, by
      have hj := j.isLt; have hr := r.isLt
      have : n * (j.val + 1) ≤ n * m := Nat.mul_le_mul_left n hj
      rw [Nat.mul_add, Nat.mul_one] at this; omega⟩
    let e2 : Fin (n * m) := ⟨n * ((j.val + 1) % m), Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hm) hn⟩
    -- Both `e1` and `e2` are assigned to agent `0` and lie in shifted block `j`!
    have h0ind : unitPartIndep (shiftedBlk n m hn hm) (bundle f ⟨0, hn⟩) := by
      have := hf ⟨0, hn⟩
      unfold hetMatroids at this
      simp only [↓reduceIte] at this
      exact this
    have he1_mem : bundle f ⟨0, hn⟩ e1 = true := decide_eq_true (Fin.ext hr0)
    have he2_mem : bundle f ⟨0, hn⟩ e2 = true := decide_eq_true (Fin.ext hnext0)
    have hblk1 : (shiftedBlk n m hn hm e1).val = j.val := by
      dsimp [shiftedBlk, e1]
      have hlt : n * j.val + r.val - 1 < n * m := by
        have := e1.isLt; dsimp [e1] at this; omega
      have hmod : (n * j.val + r.val + n * m - 1) % (n * m) = n * j.val + (r.val - 1) := by
        have : n * j.val + r.val + n * m - 1 = (n * j.val + (r.val - 1)) + n * m := by omega
        rw [this, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, Nat.mul_add_div hn, Nat.div_eq_of_lt (by have := r.isLt; omega)]
      omega
    have hblk2 : (shiftedBlk n m hn hm e2).val = j.val := by
      dsimp [shiftedBlk, e2]
      by_cases hlast : j.val + 1 = m
      · have hmod0 : (j.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod0, Nat.mul_zero, Nat.zero_add]
        have hpos : 0 < n * m := Nat.mul_pos hn hm
        rw [Nat.mod_eq_of_lt (by omega)]
        have : n * m - 1 = (n - 1) + n * j.val := by
          have : n * m = n * (j.val + 1) := by rw [hlast]
          rw [this, Nat.mul_add, Nat.mul_one]; omega
        rw [this, Nat.add_comm (n - 1), Nat.mul_add_div hn,
          Nat.div_eq_of_lt (by omega)]
        omega
      · have hjlt : j.val + 1 < m := by have := j.isLt; omega
        rw [Nat.mod_eq_of_lt hjlt]
        have hpos1 : 0 < n * (j.val + 1) := Nat.mul_pos hn (by omega)
        have hlt1 : n * (j.val + 1) - 1 < n * m := by
          have : n * (j.val + 1) ≤ n * m := Nat.mul_le_mul_left n (by omega)
          omega
        have hmod : (n * (j.val + 1) + n * m - 1) % (n * m) = n * j.val + (n - 1) := by
          have : n * (j.val + 1) + n * m - 1 = (n * j.val + (n - 1)) + n * m := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by rw [Nat.mul_add, Nat.mul_one] at hlt1; omega)
        rw [hmod, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega)]
        omega
    have he12 : e1 = e2 := h0ind e1 e2 he1_mem he2_mem (Fin.ext (by rw [hblk1, hblk2]))
    have hval := congrArg Fin.val he12
    dsimp [e1, e2] at hval
    have hmod_eq : (n * j.val + r.val) % n = (n * ((j.val + 1) % m)) % n := congrArg (· % n) hval
    rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt r.isLt] at hmod_eq
    omega
  -- By induction on steps `t`, if ANY `j₀` has `f(n*j₀) ≠ 0`, then ALL `j` have `f(n*j) ≠ 0`.
  by_cases hall : ∀ j : Fin m, (f ⟨n * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hn⟩).val = 0
  · exact Or.inl hall
  · right
    have hex : ∃ j0 : Fin m, (f ⟨n * j0.val, Nat.mul_lt_mul_of_pos_left j0.isLt hn⟩).val ≠ 0 := by
      apply Classical.byContradiction; intro hnone
      apply hall; intro j
      apply Classical.byContradiction; intro hne
      exact hnone ⟨j, hne⟩
    rcases hex with ⟨j0, hj0⟩
    have hstep : ∀ t : Nat,
        (f ⟨n * ((j0.val + t) % m), Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hm) hn⟩).val ≠ 0 := by
      intro t
      induction t with
      | zero =>
        have h0 : (j0.val + 0) % m = j0.val := by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt j0.isLt
        have heq : (⟨n * ((j0.val + 0) % m), Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hm) hn⟩ : Fin (n * m)) =
            ⟨n * j0.val, Nat.mul_lt_mul_of_pos_left j0.isLt hn⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt j0.isLt])
        rw [heq]; exact hj0
      | succ t ih =>
        have h1 := hprop ⟨(j0.val + t) % m, Nat.mod_lt _ hm⟩ ih
        have hmod : ((j0.val + t) % m + 1) % m = (j0.val + (t + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [hmod] using h1
    intro j
    let t := (j.val + m - j0.val) % m
    have hreach : (j0.val + t) % m = j.val := by
      dsimp [t]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : j0.val + (j.val + m - j0.val) = j.val + m := by have := j0.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    simpa [hreach] using hstep t

/-! ## 6. Exact Valuation Totals and Main Refutation Theorems -/

theorem valOf_total_multVal (n m : Nat) (hn : 0 < n) :
    valOf (multVal n m) (fun _ => true) = m := by
  unfold valOf
  have h1 : ∀ (k : Nat) (hk : k ≤ m),
      ((List.finRange (n * m)).filter (fun i => decide (i.val < n * k))).foldl
        (fun acc i => acc + multVal n m i) 0 = k := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (List.finRange (n * m)).filter (fun i => decide (i.val < n * 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _; simp
      rw [this]; rfl
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      -- Split `< n*(k+1)` into `< n*k` and `n*k ≤ i < n*(k+1)`.
      have hsplit := foldl_add_split (List.finRange (n * m))
        (fun i => decide (i.val < n * (k + 1)))
        (fun i => decide (i.val < n * k)) (multVal n m)
      have hleft : (List.finRange (n * m)).filter (fun i => decide (i.val < n * (k + 1)) && decide (i.val < n * k)) =
          (List.finRange (n * m)).filter (fun i => decide (i.val < n * k)) := by
        congr 1; funext i
        by_cases h : i.val < n * k
        · have h2 : i.val < n * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          simp [h, h2]
        · simp [h]
      -- On the slice `[n*k, n*(k+1))`, only `i = n*k` has `multVal = 1`.
      let e0 : Fin (n * m) := ⟨n * k, by
        have : n * (k + 1) ≤ n * m := Nat.mul_le_mul_left n hk
        rw [Nat.mul_add, Nat.mul_one] at this; omega⟩
      have hslice : ∀ L : List (Fin (n * m)), L.Nodup → e0 ∈ L →
          (L.filter (fun i => decide (i.val < n * (k + 1)) && !decide (i.val < n * k))).foldl
            (fun acc i => acc + multVal n m i) 0 = 1 := by
        intro L hnd hmem
        induction L with
        | nil => cases hmem
        | cons x xs ihL =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons]
          by_cases hxe : x = e0
          · subst hxe
            have hcond : (decide (e0.val < n * (k + 1)) && !decide (e0.val < n * k)) = true := by
              dsimp [e0]; rw [Nat.mul_add, Nat.mul_one]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
              omega
            have hv0 : multVal n m e0 = 1 := by
              simp [multVal, e0]
            have hrest : (xs.filter (fun i => decide (i.val < n * (k + 1)) && !decide (i.val < n * k))).foldl
                (fun acc i => acc + multVal n m i) 0 = 0 := by
              have hzero : ∀ y ∈ xs.filter (fun i => decide (i.val < n * (k + 1)) && !decide (i.val < n * k)),
                  multVal n m y = 0 := by
                intro y hy
                have hy' := List.mem_filter.mp hy
                have hyne : y ≠ e0 := fun h => hnd.1 (h ▸ hy'.1)
                have hcondy := hy'.2
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcondy
                have hyval : n * k < y.val := by
                  have : y.val ≠ n * k := fun h => hyne (Fin.ext h)
                  omega
                have hylt : y.val < n * k + n := by rw [Nat.mul_add, Nat.mul_one] at hcondy; omega
                have hmod : y.val % n ≠ 0 := by
                  have : y.val = n * k + (y.val - n * k) := by omega
                  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                  omega
                simp [multVal, hmod]
              have hfold0 : ∀ L : List (Fin (n * m)), (∀ y ∈ L, multVal n m y = 0) →
                  L.foldl (fun acc i => acc + multVal n m i) 0 = 0 := by
                intro L hL
                induction L with
                | nil => rfl
                | cons z zs ihz =>
                  simp only [List.foldl_cons, Nat.zero_add]
                  rw [hL z (List.mem_cons_self ..)]
                  exact ihz (fun w hw => hL w (List.mem_cons_of_mem z hw))
              exact hfold0 _ hzero
            simp only [hcond, ↓reduceIte, List.foldl_cons, Nat.zero_add, hv0]
            rw [foldl_add_shift, hrest]
          · have hmem' : e0 ∈ xs := by
              rcases List.mem_cons.mp hmem with rfl | h
              · exact absurd rfl hxe
              · exact h
            have ihL' := ihL hnd.2 hmem'
            cases hcx : decide (x.val < n * (k + 1)) && !decide (x.val < n * k)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihL'
            · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcx
              have hxval : n * k < x.val := by
                have : x.val ≠ n * k := fun h => hxe (Fin.ext h)
                omega
              have hxlt : x.val < n * k + n := by rw [Nat.mul_add, Nat.mul_one] at hcx; omega
              have hmod : x.val % n ≠ 0 := by
                have : x.val = n * k + (x.val - n * k) := by omega
                rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                omega
              have hvx : multVal n m x = 0 := by simp [multVal, hmod]
              rw [hvx]; exact ihL'
      rw [hsplit, hleft, ih', hslice (List.finRange (n * m)) (List.nodup_finRange _) (List.mem_finRange _)]
  have hfull := h1 m (Nat.le_refl m)
  have hfilt : (List.finRange (n * m)).filter (fun i => decide (i.val < n * m)) =
      (List.finRange (n * m)).filter (fun _ => true) := by
    congr 1; funext i; simp [i.isLt]
  rw [hfilt] at hfull
  exact hfull

theorem valOf_zero_of_all_zero {N : Nat} (v : Fin N → Nat) (S : FinSet N)
    (hz : ∀ i : Fin N, S i = true → v i = 0) :
    valOf v S = 0 := by
  unfold valOf
  have h : ∀ l : List (Fin N), (∀ i ∈ l, S i = true → v i = 0) →
      (l.filter (fun i => S i)).foldl (fun acc i => acc + v i) 0 = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases hS : S x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
      · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add, hl x (List.mem_cons_self ..) hS]
        exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
  exact h _ (fun i _ => hz i)

theorem valOf_eq_of_imp {N : Nat} (v : Fin N → Nat) (S T : FinSet N)
    (h1 : ∀ i : Fin N, v i ≠ 0 → S i = T i) :
    valOf v S = valOf v T := by
  unfold valOf
  have h : ∀ l : List (Fin N),
      (l.filter (fun i => S i)).foldl (fun acc i => acc + v i) 0 =
      (l.filter (fun i => T i)).foldl (fun acc i => acc + v i) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases hv : v x = 0
      · cases S x <;> cases T x <;> simp [hv, ih]
      · have hST := h1 x hv
        rw [hST]
        cases T x
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift _ v (v x), foldl_add_shift _ v (v x), ih]
  exact h _

/-- Sum of `valOf v (bundle f a)` over all agents `a : Fin n` equals `valOf v (fun _ => true)`. -/
theorem sum_valOf_bundles {N n : Nat} (v : Fin N → Nat) (f : Fin N → Fin n) :
    (List.finRange n).foldl (fun acc a => acc + valOf v (bundle f a)) 0 =
    valOf v (fun _ => true) := by
  have hgen : ∀ (k : Nat) (hk : k ≤ n),
      ((List.finRange n).filter (fun a => decide (a.val < k))).foldl
        (fun acc a => acc + valOf v (bundle f a)) 0 =
      valOf v (fun i => decide ((f i).val < k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : (List.finRange n).filter (fun a => decide (a.val < 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro a _; simp
      rw [h1]
      symm
      apply valOf_zero_of_all_zero
      intro i hi; simp at hi
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      let ak : Fin n := ⟨k, hk⟩
      have hsplit_a : ((List.finRange n).filter (fun a => decide (a.val < k + 1))).foldl
          (fun acc a => acc + valOf v (bundle f a)) 0 =
          ((List.finRange n).filter (fun a => decide (a.val < k))).foldl
          (fun acc a => acc + valOf v (bundle f a)) 0 + valOf v (bundle f ak) := by
        have hs := foldl_add_split (List.finRange n)
          (fun a => decide (a.val < k + 1))
          (fun a => decide (a.val < k))
          (fun a => valOf v (bundle f a))
        have hleft : (List.finRange n).filter (fun a => decide (a.val < k + 1) && decide (a.val < k)) =
            (List.finRange n).filter (fun a => decide (a.val < k)) := by
          congr 1; funext a
          by_cases h : a.val < k
          · simp [h, show a.val < k + 1 by omega]
          · simp [h]
        have hright : (List.finRange n).filter (fun a => decide (a.val < k + 1) && !decide (a.val < k)) = [ak] := by
          have haux : ∀ L : List (Fin n), L.Nodup → ak ∈ L →
              L.filter (fun a => decide (a.val < k + 1) && !decide (a.val < k)) = [ak] := by
            intro L hnd hmem
            induction L with
            | nil => cases hmem
            | cons x xs ihL =>
              rw [List.nodup_cons] at hnd
              simp only [List.filter_cons]
              by_cases hxa : x = ak
              · subst hxa
                have hcond : (decide (ak.val < k + 1) && !decide (ak.val < k)) = true := by
                  simp [ak]
                have hnil : xs.filter (fun a => decide (a.val < k + 1) && !decide (a.val < k)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro y hy hcy
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcy
                  have : y = ak := Fin.ext (by dsimp [ak]; omega)
                  exact hnd.1 (this ▸ hy)
                simp [hcond, hnil]
              · have hcond : (decide (x.val < k + 1) && !decide (x.val < k)) = false := by
                  cases hc : decide (x.val < k + 1) && !decide (x.val < k)
                  · rfl
                  · exfalso
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
                    exact hxa (Fin.ext (by dsimp [ak]; omega))
                have hmem' : ak ∈ xs := by
                  rcases List.mem_cons.mp hmem with rfl | h
                  · exact absurd rfl hxa
                  · exact h
                simp [hcond, ihL hnd.2 hmem']
          exact haux _ (List.nodup_finRange n) (List.mem_finRange ak)
        rw [hs, hleft, hright]; simp
      rw [hsplit_a, ih']
      -- Now split `valOf v (fun i => decide ((f i).val < k + 1))` into `< k` and `= k`.
      unfold valOf
      have hsi := foldl_add_split (List.finRange N)
        (fun i => decide ((f i).val < k + 1))
        (fun i => decide ((f i).val < k)) v
      have hl : (List.finRange N).filter (fun i => decide ((f i).val < k + 1) && decide ((f i).val < k)) =
          (List.finRange N).filter (fun i => decide ((f i).val < k)) := by
        congr 1; funext i
        by_cases h : (f i).val < k
        · simp [h, show (f i).val < k + 1 by omega]
        · simp [h]
      have hr : (List.finRange N).filter (fun i => decide ((f i).val < k + 1) && !decide ((f i).val < k)) =
          (List.finRange N).filter (fun i => bundle f ak i) := by
        congr 1; funext i
        unfold bundle
        by_cases h : f i = ak
        · simp [h, ak]
        · have hne : (f i).val ≠ k := fun heq => h (Fin.ext heq)
          simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not,
            Bool.not_eq_false', decide_eq_true_eq]
          omega
      rw [hsi, hl, hr]
  have hfull := hgen n (Nat.le_refl n)
  have h1 : (List.finRange n).filter (fun a => decide (a.val < n)) = List.finRange n := by
    rw [List.filter_eq_self]; intro a _; exact decide_eq_true a.isLt
  have h2 : (fun i : Fin N => decide ((f i).val < n)) = (fun _ => true) := by
    funext i; exact decide_eq_true (f i).isLt
  rw [h1, h2] at hfull
  exact hfull

/-- Pigeonhole on a list of non-negative integers: if `sum > B * L.length`, some element exceeds `B`. -/
theorem exists_gt_of_sum_gt {α : Type} (L : List α) (g : α → Nat) (B : Nat)
    (hsum : B * L.length < L.foldl (fun acc x => acc + g x) 0) :
    ∃ x ∈ L, B < g x := by
  induction L with
  | nil => simp at hsum
  | cons x xs ih =>
    simp only [List.length_cons, List.foldl_cons, Nat.zero_add] at hsum
    rw [foldl_add_shift] at hsum
    by_cases hx : B < g x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · have hrest : B * xs.length < xs.foldl (fun acc y => acc + g y) 0 := by
        rw [Nat.mul_succ] at hsum; omega
      rcases ih hrest with ⟨y, hy, hgy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hgy⟩

/-- **Theorem 4 (Refutation of Conjecture 4 for Goods — ALL `n ≥ 2` and ALL `r ≥ 1`)**:
For every `n ≥ 2` and every `r ≥ 1`, with `m = (r + 1) * (n - 1)`, NO feasible partition of
`hetMatroids n m` is `EFr` for goods under the identical binary additive valuation `multVal n m`. -/
theorem conjecture4_refuted_EFr_goods_gen (n m r : Nat) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hm_ge_prod : (r + 1) * (n - 1) ≤ m) :
    let hn0 : 0 < n := by omega
    let hm0 : 0 < m := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hm_ge_prod
    ∀ f : Fin (n * m) → Fin n,
      IsFeasible (hetMatroids n m hn0 hm0) f →
      ¬ IsEFrGoods (fun _ => multVal n m) r f := by
  intro hn0 hm0 f hf hef
  rcases cycle_rigidity_dichotomy n m hn0 hm0 f hf with hall0 | hnone0
  · -- Agent 0 gets all `m` valuable items; agent 1 gets `0`.
    have hv0 : valOf (multVal n m) (bundle f ⟨0, hn0⟩) = m := by
      have h1 : valOf (multVal n m) (bundle f ⟨0, hn0⟩) = valOf (multVal n m) (fun _ => true) := by
        apply valOf_eq_of_imp
        intro i hne
        have hmod : i.val % n = 0 := by
          unfold multVal at hne; split at hne <;> simp_all
        let j : Fin m := ⟨i.val / n, Nat.div_lt_of_lt_mul i.isLt⟩
        have hi_eq : i = ⟨n * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hn0⟩ := by
          apply Fin.ext; dsimp [j]; have := Nat.div_add_mod i.val n; omega
        rw [hi_eq]; simp [bundle, Fin.ext_iff, hall0 j]
      rw [h1, valOf_total_multVal n m hn0]
    have hv1 : valOf (multVal n m) (bundle f ⟨1, by omega⟩) = 0 := by
      apply valOf_zero_of_all_zero
      intro i hi
      simp only [bundle, decide_eq_true_eq] at hi
      by_cases hmod : i.val % n = 0
      · exfalso
        let j : Fin m := ⟨i.val / n, Nat.div_lt_of_lt_mul i.isLt⟩
        have hi_eq : i = ⟨n * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hn0⟩ := by
          apply Fin.ext; dsimp [j]; have := Nat.div_add_mod i.val n; omega
        have h0 := hall0 j
        rw [← hi_eq, hi] at h0; simp at h0
      · simp [multVal, hmod]
    rcases hef ⟨1, by omega⟩ ⟨0, hn0⟩ with ⟨R, _, hRle, hge⟩
    have hsub := valOf_sub_ge (multVal n m) (multVal_le_one n m) (bundle f ⟨0, hn0⟩) R
    dsimp only at hge; rw [hv0] at hsub; rw [hv1] at hge
    have hm_ge : r + 1 ≤ m := by
      have : 1 ≤ n - 1 := by omega
      have h1 : (r + 1) * 1 ≤ (r + 1) * (n - 1) := Nat.mul_le_mul_left (r + 1) this
      omega
    omega
  · -- Agent 0 gets `0`; the remaining `n - 1` agents split `m = (r + 1) * (n - 1)`,
    -- so some agent `j ≠ 0` gets `≥ r + 1`.
    have hv0 : valOf (multVal n m) (bundle f ⟨0, hn0⟩) = 0 := by
      apply valOf_zero_of_all_zero
      intro i hi
      simp only [bundle, decide_eq_true_eq] at hi
      by_cases hmod : i.val % n = 0
      · exfalso
        let j : Fin m := ⟨i.val / n, Nat.div_lt_of_lt_mul i.isLt⟩
        have hi_eq : i = ⟨n * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hn0⟩ := by
          apply Fin.ext; dsimp [j]; have := Nat.div_add_mod i.val n; omega
        have hne := hnone0 j
        rw [← hi_eq, hi] at hne; exact hne rfl
      · simp [multVal, hmod]
    have htot := sum_valOf_bundles (multVal n m) f
    rw [valOf_total_multVal n m hn0] at htot
    -- Split `List.finRange n` into `a.val = 0` and `a.val ≠ 0`.
    let others := (List.finRange n).filter (fun a => decide (a.val ≠ 0))
    have hsum_others : others.foldl (fun acc a => acc + valOf (multVal n m) (bundle f a)) 0 = m := by
      have hs := foldl_add_split (List.finRange n) (fun _ => true) (fun a => decide (a.val = 0))
        (fun a => valOf (multVal n m) (bundle f a))
      have hfull : (List.finRange n).filter (fun _ => true) = List.finRange n := by
        rw [List.filter_eq_self]; intro _ _; rfl
      have h0list : (List.finRange n).filter (fun a => true && decide (a.val = 0)) = [⟨0, hn0⟩] := by
        have haux : ∀ L : List (Fin n), L.Nodup → (⟨0, hn0⟩ : Fin n) ∈ L →
            L.filter (fun a => decide (a.val = 0)) = [⟨0, hn0⟩] := by
          intro L hnd hmem
          induction L with
          | nil => cases hmem
          | cons x xs ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.filter_cons]
            by_cases hx0 : x = ⟨0, hn0⟩
            · subst hx0
              have hnil : xs.filter (fun a => decide (a.val = 0)) = [] := by
                rw [List.filter_eq_nil_iff]; intro y hy hcy
                have : y = ⟨0, hn0⟩ := Fin.ext (of_decide_eq_true hcy)
                exact hnd.1 (this ▸ hy)
              simp [hnil]
            · have hne : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
              have hmem' : (⟨0, hn0⟩ : Fin n) ∈ xs := by
                rcases List.mem_cons.mp hmem with rfl | h
                · exact absurd rfl hx0
                · exact h
              rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih hnd.2 hmem'
        have hsimp : (List.finRange n).filter (fun a => true && decide (a.val = 0)) =
            (List.finRange n).filter (fun a => decide (a.val = 0)) := by
          congr 1
        rw [hsimp]
        exact haux _ (List.nodup_finRange n) (List.mem_finRange _)
      have hoth : (List.finRange n).filter (fun a => true && !decide (a.val = 0)) = others := by
        dsimp only [others]; congr 1
      rw [hfull, h0list, hoth] at hs
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hv0] at hs
      omega
    have hlen_oth : others.length = n - 1 := by
      have hlen_aux : ∀ L : List (Fin n), L.Nodup → (⟨0, hn0⟩ : Fin n) ∈ L →
          (L.filter (fun a => decide (a.val ≠ 0))).length + 1 = L.length := by
        intro L hnd hmem
        induction L with
        | nil => cases hmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons, List.length_cons]
          by_cases hx0 : x = ⟨0, hn0⟩
          · subst hx0
            have hall : xs.filter (fun a => decide (a.val ≠ 0)) = xs := by
              rw [List.filter_eq_self]; intro y hy
              exact decide_eq_true (fun h => by
                have hy0 : y = ⟨0, hn0⟩ := Fin.ext h
                exact hnd.1 (hy0 ▸ hy))
            simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hall]
          · have hne : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
            have hmem' : (⟨0, hn0⟩ : Fin n) ∈ xs := by
              rcases List.mem_cons.mp hmem with rfl | h
              · exact absurd rfl hx0
              · exact h
            have := ih hnd.2 hmem'
            simp [decide_eq_true hne]; omega
      have h1 := hlen_aux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange _)
      rw [List.length_finRange] at h1
      dsimp only [others]
      omega
    have hgt : r * others.length < others.foldl (fun acc a => acc + valOf (multVal n m) (bundle f a)) 0 := by
      rw [hlen_oth, hsum_others]
      have hmul : (r + 1) * (n - 1) = r * (n - 1) + (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
      have hlt1 : r * (n - 1) < (r + 1) * (n - 1) := by rw [hmul]; omega
      exact Nat.lt_of_lt_of_le hlt1 hm_ge_prod
    rcases exists_gt_of_sum_gt others (fun a => valOf (multVal n m) (bundle f a)) r hgt with ⟨j, _, hj_gt⟩
    rcases hef ⟨0, hn0⟩ j with ⟨R, _, hRle, hge⟩
    have hsub := valOf_sub_ge (multVal n m) (multVal_le_one n m) (bundle f j) R
    dsimp only at hge
    rw [hv0] at hge
    omega

theorem conjecture4_refuted_EFr_goods_all_n (n r : Nat) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    let m := (r + 1) * (n - 1)
    let hn0 : 0 < n := by omega
    let hm0 : 0 < m := Nat.mul_pos (by omega) (by omega)
    ∀ f : Fin (n * m) → Fin n,
      IsFeasible (hetMatroids n m hn0 hm0) f →
      ¬ IsEFrGoods (fun _ => multVal n m) r f :=
  conjecture4_refuted_EFr_goods_gen n ((r + 1) * (n - 1)) r hn hr (Nat.le_refl _)

/-- **Theorem 5 (Refutation of Conjecture 4 for Chores — ALL `n ≥ 2` and ALL `r ≥ 1`)**:
For the exact same instance, NO feasible partition is `EFr` for chores either. -/
theorem conjecture4_refuted_EFr_chores_all_n (n r : Nat) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    let m := (r + 1) * (n - 1)
    let hn0 : 0 < n := by omega
    let hm0 : 0 < m := Nat.mul_pos (by omega) (by omega)
    ∀ f : Fin (n * m) → Fin n,
      IsFeasible (hetMatroids n m hn0 hm0) f →
      ¬ IsEFrChores (fun _ => multVal n m) r f := by
  intro m hn0 hm0 f hf hef
  -- Notice that for IDENTICAL valuations `v_i = v_j = v`, `IsEFrChores` and `IsEFrGoods`
  -- are literally equivalent up to swapping `i` and `j`!
  apply conjecture4_refuted_EFr_goods_all_n n r hn hr f hf
  intro i j
  rcases hef j i with ⟨R, hsub, hcard, hle⟩
  exact ⟨R, hsub, hcard, hle⟩

/-- **Theorem 6a (Refutation of Epistemic `EFr` for Goods — `n = 2`, ALL `r ≥ 1`)**:
For `n = 2` and `m = r + 1`, NO feasible partition is even epistemic `EFr` for goods. -/
theorem conjecture4_refuted_epistemic_EFr_goods (r : Nat) (hr : 1 ≤ r) :
    let m := r + 1
    let hn0 : 0 < 2 := by omega
    let hm0 : 0 < m := by omega
    ∀ f : Fin (2 * m) → Fin 2,
      IsFeasible (hetMatroids 2 m hn0 hm0) f →
      ¬ IsEpistemicEFrGoods (hetMatroids 2 m hn0 hm0) (fun _ => multVal 2 m) r f := by
  intro m hn0 hm0 f hf hepi
  -- In `n = 2`, any feasible `g` with `bundle g i = bundle f i` MUST equal `f` everywhere!
  have huniq : ∀ (i : Fin 2) (g : Fin (2 * m) → Fin 2),
      (∀ e, bundle g i e = bundle f i e) → g = f := by
    intro i g hsame
    funext e
    have h := hsame e
    unfold bundle at h
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hge : (g e).val = 0 ∨ (g e).val = 1 := by omega
    have hfe : (f e).val = 0 ∨ (f e).val = 1 := by omega
    apply Fin.ext
    have hiff : (g e = i) ↔ (f e = i) := by
      constructor
      · intro hgi; exact of_decide_eq_true (h.symm.trans (decide_eq_true hgi))
      · intro hfi; exact of_decide_eq_true (h.trans (decide_eq_true hfi))
    have hiffv : ((g e).val = i.val) ↔ ((f e).val = i.val) := by
      constructor
      · intro hv; exact congrArg Fin.val (hiff.mp (Fin.ext hv))
      · intro hv; exact congrArg Fin.val (hiff.mpr (Fin.ext hv))
    omega
  have hef : IsEFrGoods (fun _ => multVal 2 m) r f := by
    intro i j
    rcases hepi i with ⟨g, _, hsame, hnoenvy⟩
    have hgf : g = f := huniq i g hsame
    subst hgf
    exact hnoenvy j
  exact conjecture4_refuted_EFr_goods_gen 2 m r (by omega) hr (by dsimp [m]; omega) f hf hef

/-- **Theorem 6b (Refutation of Epistemic `EFr` for Chores — `n = 2`, ALL `r ≥ 1`)**. -/
theorem conjecture4_refuted_epistemic_EFr_chores (r : Nat) (hr : 1 ≤ r) :
    let m := r + 1
    let hn0 : 0 < 2 := by omega
    let hm0 : 0 < m := by omega
    ∀ f : Fin (2 * m) → Fin 2,
      IsFeasible (hetMatroids 2 m hn0 hm0) f →
      ¬ IsEpistemicEFrChores (hetMatroids 2 m hn0 hm0) (fun _ => multVal 2 m) r f := by
  intro m hn0 hm0 f hf hepi
  have huniq : ∀ (i : Fin 2) (g : Fin (2 * m) → Fin 2),
      (∀ e, bundle g i e = bundle f i e) → g = f := by
    intro i g hsame
    funext e
    have h := hsame e
    unfold bundle at h
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hge : (g e).val = 0 ∨ (g e).val = 1 := by omega
    have hfe : (f e).val = 0 ∨ (f e).val = 1 := by omega
    apply Fin.ext
    have hiff : (g e = i) ↔ (f e = i) := by
      constructor
      · intro hgi; exact of_decide_eq_true (h.symm.trans (decide_eq_true hgi))
      · intro hfi; exact of_decide_eq_true (h.trans (decide_eq_true hfi))
    have hiffv : ((g e).val = i.val) ↔ ((f e).val = i.val) := by
      constructor
      · intro hv; exact congrArg Fin.val (hiff.mp (Fin.ext hv))
      · intro hv; exact congrArg Fin.val (hiff.mpr (Fin.ext hv))
    omega
  have hef : IsEFrChores (fun _ => multVal 2 m) r f := by
    intro i j
    rcases hepi i with ⟨g, _, hsame, hnoenvy⟩
    have hgf : g = f := huniq i g hsame
    subst hgf
    exact hnoenvy j
  apply conjecture4_refuted_EFr_goods_gen 2 m r (by omega) hr (by dsimp [m]; omega) f hf
  intro i j; rcases hef j i with ⟨R, hsub, hcard, hle⟩; exact ⟨R, hsub, hcard, hle⟩

/-- **Theorem 7 (Minimal 4-Good Refutation of Conjecture 4)**:
On `|E| = 4` goods with `n = 2` agents, `hetMatroids 2 2` satisfies `χ(Mᵢ) ≤ 2`
and admits NO EF1 (or epistemic EF1) partition for either goods or chores. -/
theorem conjecture4_refuted_minimal_4 :
    let hn0 : 0 < 2 := by omega
    let hm0 : 0 < 2 := by omega
    (∀ a : Fin 2, ChromaticLe (n := 2) (hetMatroids 2 2 hn0 hm0 a)) ∧
    (∀ f : Fin 4 → Fin 2, IsFeasible (hetMatroids 2 2 hn0 hm0) f →
      ¬ IsEFrGoods (fun _ => multVal 2 2) 1 f ∧
      ¬ IsEFrChores (fun _ => multVal 2 2) 1 f ∧
      ¬ IsEpistemicEFrGoods (hetMatroids 2 2 hn0 hm0) (fun _ => multVal 2 2) 1 f ∧
      ¬ IsEpistemicEFrChores (hetMatroids 2 2 hn0 hm0) (fun _ => multVal 2 2) 1 f) := by
  refine ⟨fun a => hetMatroids_chromaticLe 2 2 (by omega) (by omega) a, fun f hf => ?_⟩
  exact ⟨conjecture4_refuted_EFr_goods_all_n 2 1 (by omega) (by omega) f hf,
         conjecture4_refuted_EFr_chores_all_n 2 1 (by omega) (by omega) f hf,
         conjecture4_refuted_epistemic_EFr_goods 1 (by omega) f hf,
         conjecture4_refuted_epistemic_EFr_chores 1 (by omega) f hf⟩

/-! Homogeneous contrast for the specified valuation and matroid. -/
theorem homogeneous_partMatroid_EF1 (n m : Nat) (hn : 0 < n) :
    ∃ f : Fin (n * m) → Fin n,
      IsFeasible (fun _ => unitPartMatroid (unshiftedBlk n m hn)) f ∧
      IsEFrGoods (fun _ => multVal n m) 1 f ∧
      IsEFrChores (fun _ => multVal n m) 1 f := by
  -- Assign element `i = n*j + r` to agent `(j + r) % n`:
  -- 1. Within block `j`, `r ↦ (j + r) % n` is bijective, so every bundle is independent!
  -- 2. The `m` valuable elements `n*j` (`r = 0`) go to agents `j % n`, so every agent gets
  --    either `⌊m/n⌋` or `⌈m/n⌉` valuable items — differing by at most `1`!
  let f : Fin (n * m) → Fin n := fun i => ⟨(i.val / n + i.val % n) % n, Nat.mod_lt _ hn⟩
  have hfeas : IsFeasible (fun _ => unitPartMatroid (unshiftedBlk n m hn)) f := by
    intro a i j hi hj hblk
    simp only [decide_eq_true_eq] at hi hj
    have hdiv : i.val / n = j.val / n := congrArg Fin.val hblk
    have hsum : (i.val / n + i.val % n) % n = (j.val / n + j.val % n) % n := by
      have h1 : (i.val / n + i.val % n) % n = a.val := congrArg Fin.val hi
      have h2 : (j.val / n + j.val % n) % n = a.val := congrArg Fin.val hj
      omega
    rw [hdiv] at hsum
    -- Cancel `j.val / n` modulo `n`:
    have hmod_eq : i.val % n = j.val % n := by
      have hi_lt : i.val % n < n := Nat.mod_lt _ hn
      have hj_lt : j.val % n < n := Nat.mod_lt _ hn
      have h1 : ((j.val / n) % n + i.val % n) % n = ((j.val / n) % n + j.val % n) % n := by
        simpa [Nat.add_mod, Nat.mod_mod] using hsum
      have hd : (j.val / n) % n < n := Nat.mod_lt _ hn
      by_cases c1 : (j.val / n) % n + i.val % n < n <;>
      by_cases c2 : (j.val / n) % n + j.val % n < n
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
      · rw [Nat.mod_eq_of_lt c1] at h1
        have hsub : ((j.val / n) % n + j.val % n) % n = (j.val / n) % n + j.val % n - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h1; omega
      · rw [Nat.mod_eq_of_lt c2] at h1
        have hsub : ((j.val / n) % n + i.val % n) % n = (j.val / n) % n + i.val % n - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h1; omega
      · have hsub1 : ((j.val / n) % n + i.val % n) % n = (j.val / n) % n + i.val % n - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hsub2 : ((j.val / n) % n + j.val % n) % n = (j.val / n) % n + j.val % n - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub1, hsub2] at h1; omega
    apply Fin.ext
    have h1 := Nat.div_add_mod i.val n
    have h2 := Nat.div_add_mod j.val n
    rw [hdiv] at h1
    omega
  -- Compute exact `valOf (multVal n m) (bundle f a)` = count of `j < m` with `j % n = a.val`.
  have hval_bounds : ∀ a : Fin n,
      m / n ≤ valOf (multVal n m) (bundle f a) ∧
      valOf (multVal n m) (bundle f a) ≤ m / n + 1 := by
    intro a
    -- Induct on `k ≤ m` counting `{i < n*k : f i = a ∧ i % n = 0}`.
    have hcnt : ∀ (k : Nat) (hk : k ≤ m),
        ((List.finRange (n * m)).filter (fun i => decide (i.val < n * k) && bundle f a i)).foldl
          (fun acc i => acc + multVal n m i) 0 =
        k / n + (if a.val < k % n then 1 else 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hnil : (List.finRange (n * m)).filter (fun i => decide (i.val < n * 0) && bundle f a i) = [] := by
          rw [List.filter_eq_nil_iff]; intro i _; simp
        rw [hnil]; simp
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hsplit := foldl_add_split (List.finRange (n * m))
          (fun i => decide (i.val < n * (k + 1)) && bundle f a i)
          (fun i => decide (i.val < n * k)) (multVal n m)
        have hleft : (List.finRange (n * m)).filter
            (fun i => (decide (i.val < n * (k + 1)) && bundle f a i) && decide (i.val < n * k)) =
            (List.finRange (n * m)).filter (fun i => decide (i.val < n * k) && bundle f a i) := by
          congr 1; funext i
          by_cases h : i.val < n * k
          · have h2 : i.val < n * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            simp [h, h2]
          · simp [h]
        let e0 : Fin (n * m) := ⟨n * k, by
          have : n * (k + 1) ≤ n * m := Nat.mul_le_mul_left n hk
          rw [Nat.mul_add, Nat.mul_one] at this; omega⟩
        have hslice : ((List.finRange (n * m)).filter
            (fun i => (decide (i.val < n * (k + 1)) && bundle f a i) && !decide (i.val < n * k))).foldl
            (fun acc i => acc + multVal n m i) 0 =
            if k % n = a.val then 1 else 0 := by
          have hfe0 : (f e0).val = k % n := by
            dsimp [f, e0]
            rw [Nat.mul_div_cancel_left k hn, Nat.mul_mod_right, Nat.add_zero]
          have haux : ∀ L : List (Fin (n * m)), L.Nodup → e0 ∈ L →
              (L.filter (fun i => (decide (i.val < n * (k + 1)) && bundle f a i) && !decide (i.val < n * k))).foldl
                (fun acc i => acc + multVal n m i) 0 =
              if k % n = a.val then 1 else 0 := by
            intro L hnd hmem
            induction L with
            | nil => cases hmem
            | cons x xs ihL =>
              rw [List.nodup_cons] at hnd
              simp only [List.filter_cons]
              by_cases hxe : x = e0
              · subst hxe
                have hrest : (xs.filter (fun i => (decide (i.val < n * (k + 1)) && bundle f a i) && !decide (i.val < n * k))).foldl
                    (fun acc i => acc + multVal n m i) 0 = 0 := by
                  have hzero : ∀ y ∈ xs.filter (fun i => (decide (i.val < n * (k + 1)) && bundle f a i) && !decide (i.val < n * k)),
                      multVal n m y = 0 := by
                    intro y hy
                    have hy' := List.mem_filter.mp hy
                    have hyne : y ≠ e0 := fun h => hnd.1 (h ▸ hy'.1)
                    have hcy := hy'.2
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcy
                    have hyval : n * k < y.val := by
                      have : y.val ≠ n * k := fun h => hyne (Fin.ext h)
                      omega
                    have hylt : y.val < n * k + n := by rw [Nat.mul_add, Nat.mul_one] at hcy; omega
                    have hmod : y.val % n ≠ 0 := by
                      have : y.val = n * k + (y.val - n * k) := by omega
                      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                      omega
                    simp [multVal, hmod]
                  have hfold0 : ∀ L : List (Fin (n * m)), (∀ y ∈ L, multVal n m y = 0) →
                      L.foldl (fun acc i => acc + multVal n m i) 0 = 0 := by
                    intro L hL
                    induction L with
                    | nil => rfl
                    | cons z zs ihz =>
                      simp only [List.foldl_cons, Nat.zero_add]
                      rw [hL z (List.mem_cons_self ..)]
                      exact ihz (fun w hw => hL w (List.mem_cons_of_mem z hw))
                  exact hfold0 _ hzero
                have hlt1 : e0.val < n * (k + 1) := by dsimp [e0]; rw [Nat.mul_add, Nat.mul_one]; omega
                have hge0 : ¬ e0.val < n * k := by dsimp [e0]; omega
                have hv0 : multVal n m e0 = 1 := by simp [multVal, e0]
                by_cases hka : k % n = a.val
                · have hba : bundle f a e0 = true := decide_eq_true (Fin.ext (by rw [hfe0, hka]))
                  simp only [hlt1, decide_true, hba, Bool.and_true, hge0, decide_false, Bool.not_false,
                    ↓reduceIte, List.foldl_cons, Nat.zero_add, hv0, hka]
                  rw [foldl_add_shift, hrest]
                · have hba : bundle f a e0 = false := decide_eq_false (fun h => hka (by rw [← hfe0, congrArg Fin.val h]))
                  simp only [hlt1, decide_true, hba, Bool.and_false, Bool.false_and, Bool.false_eq_true,
                    ↓reduceIte, hka, hrest]
              · have hmem' : e0 ∈ xs := by
                  rcases List.mem_cons.mp hmem with rfl | h
                  · exact absurd rfl hxe
                  · exact h
                have ihL' := ihL hnd.2 hmem'
                cases hcx : (decide (x.val < n * (k + 1)) && bundle f a x) && !decide (x.val < n * k)
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihL'
                · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcx
                  have hxval : n * k < x.val := by
                    have : x.val ≠ n * k := fun h => hxe (Fin.ext h)
                    omega
                  have hxlt : x.val < n * k + n := by rw [Nat.mul_add, Nat.mul_one] at hcx; omega
                  have hmod : x.val % n ≠ 0 := by
                    have : x.val = n * k + (x.val - n * k) := by omega
                    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                    omega
                  have hvx : multVal n m x = 0 := by simp [multVal, hmod]
                  rw [hvx]; exact ihL'
          exact haux _ (List.nodup_finRange _) (List.mem_finRange _)
        rw [hsplit, hleft, ih', hslice]
        -- Arithmetic step: `k / n + [a < k % n] + [k % n = a] = (k+1) / n + [a < (k+1) % n]`.
        have ha_lt := a.isLt
        by_cases hwrap : k % n + 1 = n
        · have hdiv1 : (k + 1) / n = k / n + 1 := by
            have h1 := Nat.div_add_mod k n
            have : k + 1 = n * (k / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [this, Nat.mul_div_cancel_left _ hn]
          have hmod1 : (k + 1) % n = 0 := by
            have h1 := Nat.div_add_mod k n
            have : k + 1 = n * (k / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [this, Nat.mul_mod_right]
          rw [hdiv1, hmod1]
          by_cases hka : k % n = a.val
          · have hnot : ¬ a.val < k % n := by omega
            simp [hka]
          · have hlt : a.val < k % n := by omega
            simp [hka, hlt]
        · have hlt_mod : k % n + 1 < n := by have := Nat.mod_lt k hn; omega
          have hdiv1 : (k + 1) / n = k / n := by
            have h1 := Nat.div_add_mod k n
            have h2 : k + 1 = n * (k / n) + (k % n + 1) := by omega
            rw [h2, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt_mod, Nat.add_zero]
          have hmod1 : (k + 1) % n = k % n + 1 := by
            have h1 := Nat.div_add_mod k n
            have h2 : k + 1 = n * (k / n) + (k % n + 1) := by omega
            rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_mod]
          rw [hdiv1, hmod1]
          by_cases hka : k % n = a.val
          · simp [hka]
          · by_cases hlt : a.val < k % n
            · have hlt2 : a.val < k % n + 1 := by omega
              simp [hka, hlt, hlt2]
            · have hlt2 : ¬ a.val < k % n + 1 := by omega
              simp [hka, hlt, hlt2]
    have hfull := hcnt m (Nat.le_refl m)
    have hfilt : (List.finRange (n * m)).filter (fun i => decide (i.val < n * m) && bundle f a i) =
        (List.finRange (n * m)).filter (fun i => bundle f a i) := by
      congr 1; funext i; simp [i.isLt]
    rw [hfilt] at hfull
    unfold valOf
    rw [hfull]
    split <;> omega
  -- Helper: if `valOf v B > 0`, we can remove one item `x ∈ B` with `v x = 1` to drop value by `1`.
  have hdrop : ∀ (a : Fin n), 0 < valOf (multVal n m) (bundle f a) →
      ∃ R : FinSet (n * m), subSet R (bundle f a) ∧ card R ≤ 1 ∧
        valOf (multVal n m) (fun e => bundle f a e && !R e) + 1 = valOf (multVal n m) (bundle f a) := by
    intro a hpos
    have hex : ∃ x : Fin (n * m), bundle f a x = true ∧ multVal n m x = 1 := by
      apply Classical.byContradiction; intro hnone
      have hz : valOf (multVal n m) (bundle f a) = 0 := by
        apply valOf_zero_of_all_zero
        intro i hi
        have hle := multVal_le_one n m i
        apply Classical.byContradiction; intro hne
        exact hnone ⟨i, hi, by omega⟩
      omega
    rcases hex with ⟨x, hxa, hvx⟩
    let R : FinSet (n * m) := fun i => decide (i = x)
    refine ⟨R, ?_, ?_, ?_⟩
    · intro i hi; simp only [R, decide_eq_true_eq] at hi; rw [hi]; exact hxa
    · unfold card
      have haux : ∀ L : List (Fin (n * m)), L.Nodup → (L.filter (fun i => decide (i = x))).length ≤ 1 := by
        intro L hnd
        induction L with
        | nil => simp
        | cons y ys ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons]
          by_cases hyx : y = x
          · subst hyx
            have hnil : ys.filter (fun i => decide (i = y)) = [] := by
              rw [List.filter_eq_nil_iff]; intro z hz hzy
              exact hnd.1 (of_decide_eq_true hzy ▸ hz)
            simp [hnil]
          · simp [hyx, ih hnd.2]
      exact haux _ (List.nodup_finRange _)
    · have hsp := foldl_add_split (List.finRange (n * m)) (bundle f a) R (multVal n m)
      have hRx : ((List.finRange (n * m)).filter (fun i => bundle f a i && R i)).foldl
          (fun acc i => acc + multVal n m i) 0 = 1 := by
        have haux : ∀ L : List (Fin (n * m)), L.Nodup → x ∈ L →
            (L.filter (fun i => bundle f a i && decide (i = x))).foldl
              (fun acc i => acc + multVal n m i) 0 = 1 := by
          intro L hnd hmem
          induction L with
          | nil => cases hmem
          | cons y ys ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.filter_cons]
            by_cases hyx : y = x
            · subst hyx
              have hnil : ys.filter (fun i => bundle f a i && decide (i = y)) = [] := by
                rw [List.filter_eq_nil_iff]; intro z hz hzy
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hzy
                exact hnd.1 (hzy.2 ▸ hz)
              simp [hxa, hvx, hnil]
            · have hmem' : x ∈ ys := by
                rcases List.mem_cons.mp hmem with rfl | h
                · exact absurd rfl hyx
                · exact h
              simp [hyx, ih hnd.2 hmem']
        exact haux _ (List.nodup_finRange _) (List.mem_finRange x)
      rw [hRx] at hsp; unfold valOf; change ((List.finRange (n * m)).filter (fun e => bundle f a e && !R e)).foldl (fun acc i => acc + multVal n m i) 0 + 1 = ((List.finRange (n * m)).filter (bundle f a)).foldl (fun acc i => acc + multVal n m i) 0; omega
  refine ⟨f, hfeas, ?_, ?_⟩
  · intro i j
    have hi := hval_bounds i
    have hj := hval_bounds j
    by_cases hle : valOf (multVal n m) (bundle f j) ≤ valOf (multVal n m) (bundle f i)
    · refine ⟨emptySet (n * m), fun _ h => by simp [emptySet] at h, by unfold card emptySet; rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp)]; simp, ?_⟩
      have heq : (fun e => bundle f j e && !emptySet (n * m) e) = bundle f j := by
        funext e; simp [emptySet]
      rw [heq]; omega
    · rcases hdrop j (by omega) with ⟨R, hsub, hcard, hval⟩
      exact ⟨R, hsub, hcard, by dsimp only; omega⟩
  · intro i j
    have hi := hval_bounds i
    have hj := hval_bounds j
    by_cases hle : valOf (multVal n m) (bundle f i) ≤ valOf (multVal n m) (bundle f j)
    · refine ⟨emptySet (n * m), fun _ h => by simp [emptySet] at h, by unfold card emptySet; rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp)]; simp, ?_⟩
      have heq : (fun e => bundle f i e && !emptySet (n * m) e) = bundle f i := by
        funext e; simp [emptySet]
      rw [heq]; omega
    · rcases hdrop i (by omega) with ⟨R, hsub, hcard, hval⟩
      exact ⟨R, hsub, hcard, by dsimp only; omega⟩

end HeterogeneousMatroidEF1
