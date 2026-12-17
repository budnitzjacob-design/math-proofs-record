/-
  CondorcetHalfNOMG.lean
  Zero-dependency Lean 4.36.0 resolution of AFTD #2119 / arXiv:2611.26224 (Sec. 8, p. 23):
  Arribillaga, Bonifacio and Fioravanti (Nov 2026), "Obvious group manipulations in voting".

  Main results proved for EVERY even electorate size `n = 2 * h` (`h ≥ 2`, i.e., `n ≥ 4`)
  and EVERY number of alternatives `m ≥ 3` (including `n = 4, m = 4`):
    1. `majority_no_typeB_ogm`: Under ANY voting rule satisfying the majority criterion,
       no nonempty coalition of size `≤ h` has a Type (B) obvious group manipulation.
    2. `fStar_anonymous`: Our explicit rule `fStar` is anonymous (invariant under all
       bijections of the electorate `Fin (2 * h)`).
    3. `fStar_condorcet` & `fStar_majority`: `fStar` is Condorcet-consistent (and hence
       satisfies the majority criterion).
    4. `fStar_full_option_set`: For EVERY coalition `C` of size `≤ h`, EVERY coalition
       report `Q_C`, and EVERY alternative `x : Fin m`, there exists a completion `P`
       agreeing with `Q_C` on `C` such that `fStar P = x` (so `O_{fStar}(Q_C) = A`).
    5. `fStar_half_nomg`: `fStar` is `(n/2)`-NOMG (immune to both Type (W) and Type (B)
       obvious group manipulations by every coalition of size `≤ n/2`).
    6. `exists_anon_condorcet_half_nomg_4_4`: Direct affirmative resolution of the open
       benchmark question for `n = 4, m = 4` in Arribillaga et al. (2026, Sec. 8).

  Axioms used: strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace CondorcetHalfNOMG

/-! ### 1. Finite Sums and Permutation Invariance (Zero-Dependency) -/

def sumList : List Nat → Nat
  | [] => 0
  | a :: rest => a + sumList rest

theorem sumList_append (L1 L2 : List Nat) : sumList (L1 ++ L2) = sumList L1 + sumList L2 := by
  induction L1 with
  | nil => simp [sumList]
  | cons a rest ih => simp [sumList, ih, Nat.add_assoc]

theorem sumList_perm {L1 L2 : List Nat} (h : List.Perm L1 L2) : sumList L1 = sumList L2 := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [sumList, ih]
  | swap a b rest => simp [sumList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_nodup_sub_perm {α : Type} :
    ∀ {L1 L2 : List α}, L1.Nodup → L2.Nodup → L1.length = L2.length →
      (∀ x, x ∈ L1 → x ∈ L2) → List.Perm L1 L2
  | [], [], _, _, _, _ => List.Perm.nil
  | [], _ :: _, _, _, hlen, _ => nomatch hlen
  | a :: rest, L2, hnd1, hnd2, hlen, hsub => by
    have ha2 : a ∈ L2 := hsub a (List.mem_cons_self ..)
    rcases List.append_of_mem ha2 with ⟨pre, post, rfl⟩
    have hPerm2 : List.Perm (pre ++ a :: post) (a :: (pre ++ post)) :=
      List.perm_middle
    have hnd2' : (a :: (pre ++ post)).Nodup := hPerm2.nodup_iff.mp hnd2
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd1).2
    have ha_not_rest : a ∉ rest := (List.nodup_cons.mp hnd1).1
    have hnd_pp : (pre ++ post).Nodup := (List.nodup_cons.mp hnd2').2
    have hlen' : rest.length = (pre ++ post).length := by
      have h1 : (pre ++ a :: post).length = (pre ++ post).length + 1 := by
        simp [List.length_append]; omega
      simp only [List.length_cons] at hlen
      omega
    have hsub' : ∀ x, x ∈ rest → x ∈ pre ++ post := by
      intro x hx
      have hx2 : x ∈ a :: (pre ++ post) := hPerm2.subset (hsub x (List.mem_cons_of_mem a hx))
      rcases List.mem_cons.mp hx2 with rfl | hmem
      · exact False.elim (ha_not_rest hx)
      · exact hmem
    have ih := list_nodup_sub_perm hnd_rest hnd_pp hlen' hsub'
    exact (List.Perm.cons a ih).trans hPerm2.symm

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  sumList ((List.finRange n).map f)

theorem sumFin_perm {n : Nat} (f : Fin n → Nat) (π πInv : Fin n → Fin n)
    (hL : ∀ i, πInv (π i) = i) :
    sumFin (fun i => f (π i)) = sumFin f := by
  unfold sumFin
  have hInj : Function.Injective π := by
    intro a b hab
    have := congrArg πInv hab
    rw [hL a, hL b] at this
    exact this
  have hPerm : List.Perm ((List.finRange n).map π) (List.finRange n) := by
    apply list_nodup_sub_perm
    · exact List.Pairwise.map π (fun _ _ hne heq => hne (hInj heq)) (List.nodup_finRange n)
    · exact List.nodup_finRange n
    · simp
    · intro x _; exact List.mem_finRange x
  have hMapPerm : List.Perm (((List.finRange n).map π).map f) ((List.finRange n).map f) :=
    hPerm.map f
  rw [List.map_map] at hMapPerm
  exact sumList_perm hMapPerm

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  unfold sumFin
  congr 1
  apply List.map_congr_left
  intro i _
  exact h i

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  unfold sumFin
  have hgen : ∀ L : List (Fin n),
      sumList (L.map fun i => f i + g i) = sumList (L.map f) + sumList (L.map g) := by
    intro L
    induction L with
    | nil => rfl
    | cons a rest ih => simp [sumList, ih]; omega
  exact hgen (List.finRange n)

def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  sumFin (fun i => if p i then 1 else 0)

theorem countFin_perm {n : Nat} (p : Fin n → Bool) (π πInv : Fin n → Fin n)
    (hL : ∀ i, πInv (π i) = i) :
    countFin (fun i => p (π i)) = countFin p :=
  sumFin_perm (fun i => if p i then 1 else 0) π πInv hL

theorem countFin_le {n : Nat} (p : Fin n → Bool) : countFin p ≤ n := by
  unfold countFin sumFin
  have hgen : ∀ L : List (Fin n), sumList (L.map fun i => if p i then 1 else 0) ≤ L.length := by
    intro L
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a rest ih =>
      simp only [List.map_cons, sumList, List.length_cons]
      cases p a <;> simp <;> omega
  have h := hgen (List.finRange n)
  simpa using h

theorem countFin_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    countFin p = countFin q :=
  sumFin_congr (fun i => by rw [h i])

theorem countFin_complement {n : Nat} (p : Fin n → Bool) :
    countFin p + countFin (fun i => !p i) = n := by
  unfold countFin
  rw [← sumFin_add]
  have h1 : sumFin (fun i : Fin n => (if p i then 1 else 0) + (if !p i then 1 else 0)) =
            @sumFin n (fun _ => 1) := by
    apply sumFin_congr; intro i; cases p i <;> rfl
  rw [h1]
  unfold sumFin
  have hgen : ∀ L : List (Fin n), sumList (L.map fun _ => 1) = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons _ rest ih => simp [sumList, ih]; omega
  simpa using hgen (List.finRange n)

theorem countFin_mono {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i, p i = true → q i = true) : countFin p ≤ countFin q := by
  unfold countFin sumFin
  have hgen : ∀ L : List (Fin n),
      sumList (L.map fun i => if p i then 1 else 0) ≤
      sumList (L.map fun i => if q i then 1 else 0) := by
    intro L
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a rest ih =>
      simp only [List.map_cons, sumList]
      cases hp : p a
      · simp; omega
      · have hq := h a hp
        simp [hq]; omega
  exact hgen (List.finRange n)

theorem countFin_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    countFin p = 0 ↔ ∀ i, p i = false := by
  unfold countFin sumFin
  have hgen : ∀ L : List (Fin n),
      sumList (L.map fun i => if p i then 1 else 0) = 0 ↔ ∀ i ∈ L, p i = false := by
    intro L
    induction L with
    | nil => simp [sumList]
    | cons a rest ih =>
      simp only [List.map_cons, sumList, List.mem_cons]
      cases hp : p a
      · simp [hp, ih]
      · simp [hp]
  rw [hgen (List.finRange n)]
  constructor
  · intro h i; exact h i (List.mem_finRange i)
  · intro h i _; exact h i

theorem countFin_disjoint_add {n : Nat} (p q : Fin n → Bool)
    (hdisj : ∀ i, p i = true → q i = false) :
    countFin (fun i => p i || q i) = countFin p + countFin q := by
  unfold countFin
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  cases hp : p i
  · cases hq : q i <;> simp [hp, hq]
  · simp [hp, hdisj i hp]

theorem countFin_pos_exists {n : Nat} {p : Fin n → Bool} (h : countFin p > 0) :
    ∃ i : Fin n, p i = true := by
  apply Classical.byContradiction
  intro hNone
  have hAllFalse : ∀ i, p i = false := by
    intro i
    cases hp : p i
    · rfl
    · exfalso; exact hNone ⟨i, hp⟩
  have hZero := (countFin_eq_zero_iff p).mpr hAllFalse
  omega

theorem sumFin_point_change {n : Nat} (f g : Fin n → Nat) (k : Fin n) (d : Nat)
    (hOther : ∀ i, i ≠ k → g i = f i) (hAt : g k = f k + d) :
    sumFin g = sumFin f + d := by
  unfold sumFin
  have hgen : ∀ L : List (Fin n), L.Nodup → k ∈ L →
      sumList (L.map g) = sumList (L.map f) + d := by
    intro L hnd hmem
    induction L with
    | nil => nomatch hmem
    | cons a rest ih =>
      simp only [List.map_cons, sumList]
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_rest⟩
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hRestEq : rest.map g = rest.map f := by
          apply List.map_congr_left
          intro i hi
          exact hOther i (fun heq => ha_not (heq ▸ hi))
        rw [hRestEq, hAt]
        omega
      · have hne : a ≠ k := fun heq => ha_not (heq ▸ hrest)
        rw [hOther a hne, ih hnd_rest hrest]
        omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange k)

/-! ### 2. Strict Rankings, Profiles, Voting Rules, and Obvious Group Manipulation -/

/-- A strict linear ranking of `m` alternatives, encoded by its position function
    `pos : Fin m → Fin m` (`pos x = 0` means `x` is ranked first / most preferred;
    `pos x < pos y` means `x ≻ y`). -/
structure Ranking (m : Nat) where
  pos : Fin m → Fin m
  inv : Fin m → Fin m
  left_inv : ∀ x, inv (pos x) = x
  right_inv : ∀ k, pos (inv k) = k

namespace Ranking

variable {m : Nat}

def top (hm : m > 0) (r : Ranking m) : Fin m := r.inv ⟨0, hm⟩

theorem pos_top (hm : m > 0) (r : Ranking m) : r.pos (r.top hm) = ⟨0, hm⟩ :=
  r.right_inv ⟨0, hm⟩

theorem top_eq_iff (hm : m > 0) (r : Ranking m) (x : Fin m) :
    r.top hm = x ↔ r.pos x = ⟨0, hm⟩ := by
  constructor
  · rintro rfl; exact r.pos_top hm
  · intro h; unfold top; rw [← h, r.left_inv]

/-- `r.prefers x y` iff `x` is strictly preferred to `y` in ranking `r`. -/
def prefers (r : Ranking m) (x y : Fin m) : Bool :=
  decide ((r.pos x).val < (r.pos y).val)

theorem top_prefers_all (hm : m > 0) (r : Ranking m) {x y : Fin m}
    (htop : r.top hm = x) (hne : x ≠ y) : r.prefers x y = true := by
  unfold prefers
  rw [decide_eq_true_eq]
  have hx : (r.pos x).val = 0 := congrArg Fin.val ((r.top_eq_iff hm x).mp htop)
  have hy : (r.pos y).val ≠ 0 := by
    intro h0
    have hy0 : r.pos y = ⟨0, hm⟩ := Fin.ext h0
    have hyt : r.top hm = y := (r.top_eq_iff hm y).mpr hy0
    exact hne (htop.symm.trans hyt)
  omega

/-- Explicit swap bijection on `Fin m` swapping `a` and `b`. -/
def swapFin (a b x : Fin m) : Fin m :=
  if x = a then b else if x = b then a else x

theorem swapFin_invol (a b x : Fin m) : swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases h1 : x = a
  · rw [h1]
    by_cases hab : a = b
    · rw [hab]; simp
    · simp [Ne.symm hab]
  · by_cases h2 : x = b
    · rw [h2]; simp
    · simp [h1, h2]

/-- Construct a ranking placing `x` at position `0` (top). -/
def mkWithTop (hm : m > 0) (x : Fin m) : Ranking m where
  pos := swapFin x ⟨0, hm⟩
  inv := swapFin x ⟨0, hm⟩
  left_inv y := swapFin_invol x ⟨0, hm⟩ y
  right_inv k := swapFin_invol x ⟨0, hm⟩ k

theorem mkWithTop_top (hm : m > 0) (x : Fin m) : (mkWithTop hm x).top hm = x := by
  rw [top_eq_iff]
  show swapFin x ⟨0, hm⟩ x = ⟨0, hm⟩
  simp [swapFin]

/-- Compose a ranking with a transposition of positions `1` and `2` (for `m ≥ 3`),
    which keeps the top alternative fixed and shifts the positions of the alternatives
    at positions `1` and `2`. -/
def swapPos12 (hm : m ≥ 3) (r : Ranking m) : Ranking m where
  pos y := swapFin ⟨1, by omega⟩ ⟨2, by omega⟩ (r.pos y)
  inv k := r.inv (swapFin ⟨1, by omega⟩ ⟨2, by omega⟩ k)
  left_inv y := by rw [swapFin_invol, r.left_inv]
  right_inv k := by rw [r.right_inv, swapFin_invol]

/-- Construct a ranking with `x` at position `0` and `u` (`u ≠ x`) at position `1` (for `m ≥ 3`). -/
def mkWithTopSecond (hm : m ≥ 3) (x u : Fin m) (_hux : u ≠ x) : Ranking m :=
  let r0 := mkWithTop (by omega) x
  let pU := r0.pos u
  { pos := fun y => swapFin pU ⟨1, by omega⟩ (r0.pos y)
    inv := fun k => r0.inv (swapFin pU ⟨1, by omega⟩ k)
    left_inv := fun y => by rw [swapFin_invol, r0.left_inv]
    right_inv := fun k => by rw [r0.right_inv, swapFin_invol] }

theorem mkWithTopSecond_pos_x (hm : m ≥ 3) (x u : Fin m) (hux : u ≠ x) :
    (mkWithTopSecond hm x u hux).pos x = ⟨0, by omega⟩ := by
  unfold mkWithTopSecond
  dsimp only
  have hx0 : (mkWithTop (by omega) x).pos x = ⟨0, by omega⟩ := by
    show swapFin x ⟨0, by omega⟩ x = ⟨0, by omega⟩; simp [swapFin]
  have hpU_ne0 : (mkWithTop (by omega) x).pos u ≠ ⟨0, by omega⟩ := by
    intro heq
    have h1 := congrArg (mkWithTop (by omega) x).inv heq
    rw [(mkWithTop (by omega) x).left_inv] at h1
    have h2 : (mkWithTop (by omega) x).inv ⟨0, by omega⟩ = x := mkWithTop_top (by omega) x
    exact hux (h1.trans h2)
  rw [hx0]
  unfold swapFin
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; cases h
  simp [Ne.symm hpU_ne0, h01]

theorem mkWithTopSecond_top (hm : m ≥ 3) (x u : Fin m) (hux : u ≠ x) :
    (mkWithTopSecond hm x u hux).top (by omega) = x :=
  (top_eq_iff (by omega) _ x).mpr (mkWithTopSecond_pos_x hm x u hux)

theorem mkWithTopSecond_pos_u (hm : m ≥ 3) (x u : Fin m) (hux : u ≠ x) :
    (mkWithTopSecond hm x u hux).pos u = ⟨1, by omega⟩ := by
  unfold mkWithTopSecond
  dsimp only
  simp [swapFin]

/-- Variant of `mkWithTopSecond` with `x` at position `0` and `u` at position `2`. -/
def mkWithTopThird (hm : m ≥ 3) (x u : Fin m) (hux : u ≠ x) : Ranking m :=
  swapPos12 hm (mkWithTopSecond hm x u hux)

theorem mkWithTopThird_pos_x (hm : m ≥ 3) (x u : Fin m) (hux : u ≠ x) :
    (mkWithTopThird hm x u hux).pos x = ⟨0, by omega⟩ := by
  unfold mkWithTopThird swapPos12
  dsimp only
  rw [mkWithTopSecond_pos_x hm x u hux]
  unfold swapFin
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; cases h
  have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by intro h; cases h
  simp [h01, h02]

theorem mkWithTopThird_top (hm : m ≥ 3) (x u : Fin m) (hux : u ≠ x) :
    (mkWithTopThird hm x u hux).top (by omega) = x :=
  (top_eq_iff (by omega) _ x).mpr (mkWithTopThird_pos_x hm x u hux)

theorem mkWithTopThird_pos_u (hm : m ≥ 3) (x u : Fin m) (hux : u ≠ x) :
    (mkWithTopThird hm x u hux).pos u = ⟨2, by omega⟩ := by
  unfold mkWithTopThird swapPos12
  dsimp only
  rw [mkWithTopSecond_pos_u hm x u hux]
  simp [swapFin]

end Ranking

/-! ### 3. Voting Rules, Condorcet Consistency, Majority Criterion, and NOMG -/

abbrev Profile (n m : Nat) := Fin n → Ranking m

def pairCount {n m : Nat} (P : Profile n m) (x y : Fin m) : Nat :=
  countFin (fun i => (P i).prefers x y)

def topCount {n m : Nat} (hm : m > 0) (P : Profile n m) (x : Fin m) : Nat :=
  countFin (fun i => decide ((P i).top hm = x))

def isCondorcetWinner {n m : Nat} (P : Profile n m) (w : Fin m) : Prop :=
  ∀ y : Fin m, y ≠ w → pairCount P w y > n / 2

theorem condorcet_unique {n m : Nat} {P : Profile n m} {w1 w2 : Fin m}
    (h1 : isCondorcetWinner P w1) (h2 : isCondorcetWinner P w2) : w1 = w2 := by
  apply Classical.byContradiction
  intro hne
  have hw1 := h1 w2 (Ne.symm hne)
  have hw2 := h2 w1 hne
  have hsum : pairCount P w1 w2 + pairCount P w2 w1 ≤ n := by
    have hdisj : ∀ i, (P i).prefers w1 w2 = true → (P i).prefers w2 w1 = false := by
      intro i hp
      unfold Ranking.prefers at hp ⊢
      rw [decide_eq_true_eq] at hp
      rw [decide_eq_false_iff_not]
      omega
    unfold pairCount
    rw [← countFin_disjoint_add (fun i => (P i).prefers w1 w2) (fun i => (P i).prefers w2 w1) hdisj]
    exact countFin_le _
  omega

/-- Majority winner is automatically a Condorcet winner. -/
theorem condorcet_of_majority {n m : Nat} (hm : m > 0) {P : Profile n m} {w : Fin m}
    (hmaj : topCount hm P w > n / 2) : isCondorcetWinner P w := by
  intro y hyw
  have hmono : topCount hm P w ≤ pairCount P w y := by
    apply countFin_mono
    intro i hi
    rw [decide_eq_true_eq] at hi
    exact Ranking.top_prefers_all hm (P i) hi hyw.symm
  omega

/-- A voting rule `f` satisfies the majority criterion. -/
def SatisfiesMajority {n m : Nat} (hm : m > 0) (f : Profile n m → Fin m) : Prop :=
  ∀ P w, topCount hm P w > n / 2 → f P = w

/-- A voting rule `f` is Condorcet-consistent. -/
def SatisfiesCondorcet {n m : Nat} (f : Profile n m → Fin m) : Prop :=
  ∀ P w, isCondorcetWinner P w → f P = w

/-- A voting rule `f` is anonymous. -/
def IsAnonymous {n m : Nat} (f : Profile n m → Fin m) : Prop :=
  ∀ (P : Profile n m) (π πInv : Fin n → Fin n),
    (∀ i, πInv (π i) = i) → f (fun i => P (π i)) = f P

/-- Profile `P` agrees with report `Q` on coalition `C`. -/
def agreesOn {n m : Nat} (C : Fin n → Bool) (Q P : Profile n m) : Prop :=
  ∀ i, C i = true → P i = Q i

/-- Option set membership: `x ∈ O_f(C, Q_C)` iff `f(P) = x` for some `P` agreeing with `Q` on `C`. -/
def inOptionSet {n m : Nat} (f : Profile n m → Fin m) (C : Fin n → Bool)
    (Q : Profile n m) (x : Fin m) : Prop :=
  ∃ P : Profile n m, agreesOn C Q P ∧ f P = x

/-- Type (W) (worst-case) obvious group manipulation by coalition `C` at truthful profile `Q`
    using misreport `Q'`: for every `i ∈ C`, every outcome under `Q'` is strictly preferred
    by `i` to some outcome under `Q`. -/
def HasTypeW_OGM {n m : Nat} (f : Profile n m → Fin m) (C : Fin n → Bool)
    (Q Q' : Profile n m) : Prop :=
  ∀ i, C i = true →
    ∃ w, inOptionSet f C Q w ∧
      ∀ y, inOptionSet f C Q' y → (Q i).prefers y w = true

/-- Type (B) (best-case) obvious group manipulation by coalition `C` at truthful profile `Q`
    using misreport `Q'`: for every `i ∈ C`, some outcome under `Q'` is strictly preferred
    by `i` to every outcome under `Q`. -/
def HasTypeB_OGM {n m : Nat} (f : Profile n m → Fin m) (C : Fin n → Bool)
    (Q Q' : Profile n m) : Prop :=
  ∀ i, C i = true →
    ∃ b, inOptionSet f C Q' b ∧
      ∀ y, inOptionSet f C Q y → (Q i).prefers b y = true

/-- `f` is `k`-NOMG if no nonempty coalition `C` of size `≤ k` has a Type (W) or Type (B) OGM. -/
def IsKNOMG {n m : Nat} (k : Nat) (f : Profile n m → Fin m) : Prop :=
  ∀ (C : Fin n → Bool), countFin C > 0 → countFin C ≤ k →
    ∀ Q Q' : Profile n m, ¬ HasTypeW_OGM f C Q Q' ∧ ¬ HasTypeB_OGM f C Q Q'

/-! ### 4. Universal Type (B) Immunity & Full-Option-Set Sufficiency -/

/-- Theorem 1 (General Type (B) Immunity under Majority Criterion):
    For ANY even `n = 2 * h` and ANY voting rule `f` satisfying the majority criterion,
    no nonempty coalition `C` of size `≤ h` can perform a Type (B) obvious group manipulation. -/
theorem majority_no_typeB_ogm {h m : Nat} (hm : m > 0) (f : Profile (2 * h) m → Fin m)
    (hMaj : SatisfiesMajority hm f)
    (C : Fin (2 * h) → Bool) (hPos : countFin C > 0) (hSize : countFin C ≤ h)
    (Q Q' : Profile (2 * h) m) : ¬ HasTypeB_OGM f C Q Q' := by
  intro hB
  rcases countFin_pos_exists hPos with ⟨i0, hi0⟩
  rcases hB i0 hi0 with ⟨b, _, hBetter⟩
  let t := (Q i0).top hm
  -- Construct completion P where all voters outside C rank t first
  let P : Profile (2 * h) m := fun j => if C j then Q j else Ranking.mkWithTop hm t
  have hAgree : agreesOn C Q P := by
    intro j hj; simp [P, hj]
  have hCount : topCount hm P t > (2 * h) / 2 := by
    have hCompl : countFin (fun j => !C j) ≥ h := by
      have hc := countFin_complement C
      omega
    -- P ranks t first for all j with !C j AND for i0 (where C i0 = true)!
    let S : Fin (2 * h) → Bool := fun j => !C j || decide (j = i0)
    have hDisj : ∀ j, (!C j) = true → decide (j = i0) = false := by
      intro j hj
      rw [decide_eq_false_iff_not]
      rintro rfl
      simp [hi0] at hj
    have hS_cnt : countFin S = countFin (fun j => !C j) + countFin (fun j => decide (j = i0)) :=
      countFin_disjoint_add _ _ hDisj
    have hOne : countFin (fun j : Fin (2 * h) => decide (j = i0)) ≥ 1 := by
      have hne : countFin (fun j : Fin (2 * h) => decide (j = i0)) ≠ 0 := by
        intro hz
        have hf := (countFin_eq_zero_iff _).mp hz i0
        simp at hf
      omega
    have hMono : countFin S ≤ topCount hm P t := by
      apply countFin_mono
      intro j hj
      rw [decide_eq_true_eq]
      simp only [S, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hj
      rcases hj with hjNot | rfl
      · simp [P, hjNot, Ranking.mkWithTop_top]
      · simp [P, hi0, t]
    omega
  have htIn : inOptionSet f C Q t := ⟨P, hAgree, hMaj P t hCount⟩
  have hPref := hBetter t htIn
  unfold Ranking.prefers at hPref
  rw [decide_eq_true_eq, Ranking.pos_top hm (Q i0)] at hPref
  exact Nat.not_lt_zero _ hPref

/-- General Sufficiency Lemma: If every coalition `C` of size `≤ k` has full option set
    `O_f(C, Q_C) = Fin m` for every report `Q_C`, then `f` is `k`-NOMG. -/
theorem nomg_of_full_option_set {n m : Nat} (k : Nat) (f : Profile n m → Fin m)
    (hFull : ∀ C : Fin n → Bool, countFin C ≤ k → ∀ Q x, inOptionSet f C Q x) :
    IsKNOMG k f := by
  intro C hPos hSize Q Q'
  rcases countFin_pos_exists hPos with ⟨i0, hi0⟩
  constructor
  · -- No Type (W) OGM: for i0, the bottom alternative of Q i0 is in O_f(C, Q')!
    intro hW
    rcases hW i0 hi0 with ⟨w, _, hAll⟩
    have hm : m > 0 := Fin.pos w
    let bot := (Q i0).inv ⟨m - 1, by omega⟩
    have hBotIn : inOptionSet f C Q' bot := hFull C hSize Q' bot
    have hPref := hAll bot hBotIn
    unfold Ranking.prefers at hPref
    rw [decide_eq_true_eq, (Q i0).right_inv] at hPref
    change m - 1 < ((Q i0).pos w).val at hPref
    have hwLt : ((Q i0).pos w).val < m := ((Q i0).pos w).isLt
    omega
  · -- No Type (B) OGM: for i0, the top alternative of Q i0 is in O_f(C, Q)!
    intro hB
    rcases hB i0 hi0 with ⟨b, _, hAll⟩
    have hm : m > 0 := Fin.pos b
    let t := (Q i0).top hm
    have hTopIn : inOptionSet f C Q t := hFull C hSize Q t
    have hPref := hAll t hTopIn
    unfold Ranking.prefers at hPref
    rw [decide_eq_true_eq, Ranking.pos_top hm (Q i0)] at hPref
    exact Nat.not_lt_zero _ hPref

/-! ### 5. Explicit Anonymous Condorcet-Consistent `(n/2)`-NOMG Rule `fStar` -/

/-- Decidable check whether `w` is a Condorcet winner of `P`. -/
def isCWBool {n m : Nat} (P : Profile n m) (w : Fin m) : Bool :=
  (List.finRange m).all fun y => decide (y = w) || decide (pairCount P w y > n / 2)

theorem isCWBool_eq_true {n m : Nat} (P : Profile n m) (w : Fin m) :
    isCWBool P w = true ↔ isCondorcetWinner P w := by
  unfold isCWBool isCondorcetWinner
  rw [List.all_eq_true]
  constructor
  · intro h y hyw
    have hy := h y (List.mem_finRange y)
    simp [hyw] at hy
    exact hy
  · intro h y _
    by_cases hyw : y = w
    · simp [hyw]
    · simp [hyw, h y hyw]

def findCW {n m : Nat} (P : Profile n m) : Option (Fin m) :=
  (List.finRange m).find? (isCWBool P)

def halfLeaders {h m : Nat} (hm : m > 0) (P : Profile (2 * h) m) : List (Fin m) :=
  (List.finRange m).filter fun x => decide (topCount hm P x = h)

def posSum {n m : Nat} (P : Profile n m) (x : Fin m) : Nat :=
  sumFin (fun i => ((P i).pos x).val)

/-- Our explicit anonymous, Condorcet-consistent voting rule `fStar` for `n = 2 * h` (`h ≥ 2`)
    and `m ≥ 3`:
    1. If a Condorcet winner exists, elect it.
    2. Else if a unique alternative has `h = n/2` first-place votes, elect it.
    3. Else if two alternatives `u, v` each have `h` first-place votes, elect `u` if
       `posSum P u + posSum P v` is even, and `v` if it is odd.
    4. Else elect `⟨0, _⟩`. -/
def fStar {h m : Nat} (hm : m > 0) (P : Profile (2 * h) m) : Fin m :=
  match findCW P with
  | some w => w
  | none =>
    match halfLeaders hm P with
    | [x] => x
    | [u, v] => if (posSum P u + posSum P v) % 2 == 0 then u else v
    | _ => ⟨0, hm⟩

/-- Theorem 2 (`fStar` is Anonymous): `fStar` is invariant under every permutation of voters. -/
theorem fStar_anonymous {h m : Nat} (hm : m > 0) : IsAnonymous (@fStar h m hm) := by
  intro P π πInv hL
  have hPair : ∀ x y, pairCount (fun i => P (π i)) x y = pairCount P x y :=
    fun x y => countFin_perm (fun i => (P i).prefers x y) π πInv hL
  have hTop : ∀ x, topCount hm (fun i => P (π i)) x = topCount hm P x :=
    fun x => countFin_perm (fun i => decide ((P i).top hm = x)) π πInv hL
  have hPos : ∀ x, posSum (fun i => P (π i)) x = posSum P x :=
    fun x => sumFin_perm (fun i => ((P i).pos x).val) π πInv hL
  have hCW : findCW (fun i => P (π i)) = findCW P := by
    unfold findCW isCWBool
    congr 1; funext w; congr 1; funext y; rw [hPair w y]
  have hHL : halfLeaders hm (fun i => P (π i)) = halfLeaders hm P := by
    unfold halfLeaders
    congr 1; funext x; rw [hTop x]
  unfold fStar
  rw [hCW, hHL]
  cases findCW P with
  | some w => rfl
  | none =>
    cases halfLeaders hm P with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b rest2 =>
        cases rest2 with
        | nil => dsimp only; rw [hPos a, hPos b]
        | cons _ _ => rfl

/-- Theorem 3 (`fStar` is Condorcet-Consistent and satisfies the Majority Criterion). -/
theorem fStar_condorcet {h m : Nat} (hm : m > 0) : SatisfiesCondorcet (@fStar h m hm) := by
  intro P w hw
  unfold fStar
  cases hFind : findCW P with
  | none =>
    exfalso
    have hAllF : ∀ x ∈ List.finRange m, isCWBool P x = false := by
      intro x hx
      cases hb : isCWBool P x
      · rfl
      · exfalso
        have hSome := List.find?_eq_none.mp hFind x hx
        simp [hb] at hSome
    have hTrue := (isCWBool_eq_true P w).mpr hw
    have hFalse := hAllF w (List.mem_finRange w)
    exact Bool.false_ne_true (hFalse.symm.trans hTrue)
  | some w' =>
    have hw' : isCondorcetWinner P w' :=
      (isCWBool_eq_true P w').mp (List.find?_some hFind)
    exact condorcet_unique hw' hw

theorem fStar_majority {h m : Nat} (hm : m > 0) : SatisfiesMajority hm (@fStar h m hm) :=
  fun P w hmaj => fStar_condorcet hm P w (condorcet_of_majority hm hmaj)

/-! ### 6. Full Option Set Proof for `fStar` (All Even `n = 2*h ≥ 4`, All `m ≥ 3`) -/

/-- Helper: If at least `h` voters rank `x` first in a `2 * h`-voter profile `P`, then NO
    other alternative `y ≠ x` can be a Condorcet winner. -/
theorem no_other_cw_of_half_top {h m : Nat} (hm : m > 0) {P : Profile (2 * h) m} {x y : Fin m}
    (hx : topCount hm P x ≥ h) (hyx : y ≠ x) : ¬ isCondorcetWinner P y := by
  intro hCW
  have hyWins := hCW x hyx.symm
  have hxWins : pairCount P x y ≥ h := by
    have hMono : topCount hm P x ≤ pairCount P x y := by
      apply countFin_mono
      intro i hi
      rw [decide_eq_true_eq] at hi
      exact Ranking.top_prefers_all hm (P i) hi hyx.symm
    omega
  have hDisj : ∀ i, (P i).prefers x y = true → (P i).prefers y x = false := by
    intro i hp
    unfold Ranking.prefers at hp ⊢
    rw [decide_eq_true_eq] at hp
    rw [decide_eq_false_iff_not]
    omega
  have hSum : pairCount P x y + pairCount P y x ≤ 2 * h := by
    unfold pairCount
    rw [← countFin_disjoint_add _ _ hDisj]
    exact countFin_le _
  omega

/-- Helper: `halfLeaders hm P` has length at most `2` (for `h ≥ 1`) because top choices
    of distinct alternatives are disjoint. -/
theorem halfLeaders_sum_le {h m : Nat} (hm : m > 0) (P : Profile (2 * h) m) :
    ∀ L : List (Fin m), L.Nodup → (∀ x ∈ L, topCount hm P x = h) → L.length * h ≤ 2 * h := by
  intro L hnd hAll
  have hgen : ∀ (M : List (Fin m)), M.Nodup →
      sumList (M.map (topCount hm P)) ≤ 2 * h := by
    intro M hndM
    have hEq : sumList (M.map (topCount hm P)) =
        countFin (fun i => M.any fun x => decide ((P i).top hm = x)) := by
      induction M with
      | nil =>
        simp [sumList]
        symm
        exact (countFin_eq_zero_iff _).mpr (fun _ => rfl)
      | cons a rest ih =>
        rcases List.nodup_cons.mp hndM with ⟨ha_not, hnd_rest⟩
        simp only [List.map_cons, sumList, ih hnd_rest, List.any_cons]
        symm
        apply countFin_disjoint_add
        intro i hi
        rw [decide_eq_true_eq] at hi
        rw [List.any_eq_false]
        intro b hb
        rw [decide_eq_true_eq]
        intro heq
        exact ha_not (hi.symm.trans heq ▸ hb)
    rw [hEq]
    exact countFin_le _
  have hSumEq : sumList (L.map (topCount hm P)) = L.length * h := by
    have haux : ∀ M : List (Fin m), (∀ x ∈ M, topCount hm P x = h) →
        sumList (M.map (topCount hm P)) = M.length * h := by
      intro M hM
      induction M with
      | nil => simp [sumList]
      | cons a rest ih =>
        simp only [List.map_cons, sumList, List.length_cons]
        rw [hM a (List.mem_cons_self ..), ih (fun x hx => hM x (List.mem_cons_of_mem a hx)),
            Nat.add_mul, Nat.one_mul]
        omega
    exact haux L hAll
  rw [← hSumEq]
  exact hgen L hnd

/-- Helper: If `x ∈ halfLeaders hm P` and `h ≥ 1`, then either `halfLeaders hm P = [x]`
    or `halfLeaders hm P = [u, v]` with `x = u ∨ x = v`. -/
theorem halfLeaders_cases {h m : Nat} (hh : h ≥ 1) (hm : m > 0) (P : Profile (2 * h) m)
    {x : Fin m} (hx : topCount hm P x = h) :
    halfLeaders hm P = [x] ∨
    ∃ u v, halfLeaders hm P = [u, v] ∧ (x = u ∨ x = v) := by
  have hnd : (halfLeaders hm P).Nodup := (List.nodup_finRange m).filter _
  have hMem : x ∈ halfLeaders hm P := by
    unfold halfLeaders
    rw [List.mem_filter]
    exact ⟨List.mem_finRange x, decide_eq_true hx⟩
  have hAll : ∀ y ∈ halfLeaders hm P, topCount hm P y = h := by
    intro y hy
    unfold halfLeaders at hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  have hLen : (halfLeaders hm P).length ≤ 2 := by
    have hMul := halfLeaders_sum_le hm P (halfLeaders hm P) hnd hAll
    have : (halfLeaders hm P).length * h ≤ 2 * h := hMul
    exact Nat.le_of_mul_le_mul_right this (by omega)
  cases hL : halfLeaders hm P with
  | nil => rw [hL] at hMem; nomatch hMem
  | cons a rest =>
    cases rest with
    | nil =>
      left
      rw [hL] at hMem
      rcases List.mem_cons.mp hMem with rfl | h
      · rfl
      · nomatch h
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        right
        refine ⟨a, b, rfl, ?_⟩
        rw [hL] at hMem
        rcases List.mem_cons.mp hMem with rfl | h1
        · exact Or.inl rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact Or.inr rfl
          · nomatch h2
      | cons c rest3 =>
        rw [hL] at hLen
        simp at hLen

/-- Helper: If `findCW P = some w` and `topCount hm P x ≥ h`, then `w = x`. -/
theorem cw_eq_of_half_top {h m : Nat} (hm : m > 0) {P : Profile (2 * h) m} {x w : Fin m}
    (hx : topCount hm P x ≥ h) (hFind : findCW P = some w) : w = x := by
  have hwCW : isCondorcetWinner P w := (isCWBool_eq_true P w).mp (List.find?_some hFind)
  apply Classical.byContradiction
  intro hne
  exact no_other_cw_of_half_top hm hx hne hwCW

/-- Theorem 4 (Full Option Set for `fStar`):
    For EVERY `h ≥ 2` (`n = 2*h ≥ 4`), EVERY `m ≥ 3`, EVERY coalition `C` of size `≤ h`,
    EVERY report `Q`, and EVERY alternative `x : Fin m`, `x ∈ O_{fStar}(C, Q)`. -/
theorem fStar_full_option_set {h m : Nat} (hh : h ≥ 2) (hm : m ≥ 3)
    (C : Fin (2 * h) → Bool) (hSize : countFin C ≤ h)
    (Q : Profile (2 * h) m) (x : Fin m) :
    inOptionSet (@fStar h m (by omega)) C Q x := by
  have hm0 : m > 0 := by omega
  -- Case 1: `countFin C < h`, so `2 * h - countFin C ≥ h + 1`, majority criterion elects `x`.
  by_cases hLt : countFin C < h
  · let P : Profile (2 * h) m := fun j => if C j then Q j else Ranking.mkWithTop hm0 x
    refine ⟨P, fun j hj => by simp [P, hj], ?_⟩
    apply fStar_majority hm0
    have hCompl : countFin (fun j => !C j) ≥ h + 1 := by
      have hc := countFin_complement C
      omega
    have hMono : countFin (fun j => !C j) ≤ topCount hm0 P x := by
      apply countFin_mono
      intro j hj
      simp only [Bool.not_eq_true'] at hj
      rw [decide_eq_true_eq]
      simp [P, hj, Ranking.mkWithTop_top]
    omega
  · -- Case 2: `countFin C = h`, so `countFin (!C) = h ≥ 2`.
    have hEqH : countFin C = h := by omega
    have hComplH : countFin (fun j => !C j) = h := by
      have hc := countFin_complement C
      omega
    -- Try completion P0 where every voter outside C uses `mkWithTop hm0 x`.
    let P0 : Profile (2 * h) m := fun j => if C j then Q j else Ranking.mkWithTop hm0 x
    have hAgree0 : agreesOn C Q P0 := fun j hj => by simp [P0, hj]
    have hxTop0 : topCount hm0 P0 x ≥ h := by
      have hMono : countFin (fun j => !C j) ≤ topCount hm0 P0 x := by
        apply countFin_mono
        intro j hj
        simp only [Bool.not_eq_true'] at hj
        rw [decide_eq_true_eq]
        simp [P0, hj, Ranking.mkWithTop_top]
      omega
    -- Subcase 2a: If `fStar hm0 P0 = x`, we are done!
    by_cases hWin0 : fStar hm0 P0 = x
    · exact ⟨P0, hAgree0, hWin0⟩
    · -- Otherwise, `findCW P0` must be `none`, `topCount hm0 P0 x` must be `h`, and there
      -- must be a second half-leader `u ≠ x` (meaning all `h` voters in `C` rank `u` first!).
      have hNoCW0 : findCW P0 = none := by
        cases hF : findCW P0 with
        | none => rfl
        | some w =>
          exfalso
          have hwx := cw_eq_of_half_top hm0 hxTop0 hF
          apply hWin0
          unfold fStar; rw [hF, hwx]
      have hxEqH0 : topCount hm0 P0 x = h := by
        by_cases hGt : topCount hm0 P0 x > h
        · exfalso
          exact hWin0 (fStar_majority hm0 P0 x (by omega))
        · omega
      rcases halfLeaders_cases (by omega) hm0 P0 hxEqH0 with hSingle | ⟨u1, u2, hPair, hxMem⟩
      · exfalso
        apply hWin0
        unfold fStar; rw [hNoCW0, hSingle]
      · -- There is a second half-leader `u ≠ x`!
        have hnd : ([u1, u2] : List (Fin m)).Nodup := by
          rw [← hPair]; exact (List.nodup_finRange m).filter _
        have hne12 : u1 ≠ u2 := by
          rcases List.nodup_cons.mp hnd with ⟨h1, _⟩
          intro heq; exact h1 (heq ▸ List.mem_cons_self ..)
        let u : Fin m := if x = u1 then u2 else u1
        have hux : u ≠ x := by
          dsimp only [u]
          by_cases hx1 : x = u1
          · simp [hx1, Ne.symm hne12]
          · simp [hx1, Ne.symm hx1]
        rcases countFin_pos_exists (by omega : countFin (fun j => !C j) > 0) with ⟨k, hkNotC⟩
        simp only [Bool.not_eq_true'] at hkNotC
        let r1 := Ranking.mkWithTopSecond hm x u hux
        let r2 := Ranking.mkWithTopThird hm x u hux
        let P1 : Profile (2 * h) m := fun j => if C j then Q j else r1
        let P2 : Profile (2 * h) m := fun j => if C j then Q j else if j = k then r2 else r1
        have hAgree1 : agreesOn C Q P1 := fun j hj => by simp [P1, hj]
        have hAgree2 : agreesOn C Q P2 := fun j hj => by simp [P2, hj]
        have hTopSame1 : ∀ j, (P1 j).top hm0 = (P0 j).top hm0 := by
          intro j
          by_cases hj : C j = true
          · simp [P1, P0, hj]
          · simp only [Bool.not_eq_true] at hj
            simp [P1, P0, hj, r1, Ranking.mkWithTop_top, Ranking.mkWithTopSecond_top]
        have hTopSame2 : ∀ j, (P2 j).top hm0 = (P0 j).top hm0 := by
          intro j
          by_cases hj : C j = true
          · simp [P2, P0, hj]
          · simp only [Bool.not_eq_true] at hj
            by_cases hjk : j = k
            · subst hjk; simp [P2, P0, hkNotC, r2, Ranking.mkWithTop_top, Ranking.mkWithTopThird_top]
            · simp [P2, P0, hj, hjk, r1, Ranking.mkWithTop_top, Ranking.mkWithTopSecond_top]
        have hHL1 : halfLeaders hm0 P1 = [u1, u2] := by
          rw [← hPair]; unfold halfLeaders
          congr 1; funext a
          have hEq : topCount hm0 P1 a = topCount hm0 P0 a :=
            countFin_congr (fun j => by rw [hTopSame1 j])
          rw [hEq]
        have hHL2 : halfLeaders hm0 P2 = [u1, u2] := by
          rw [← hPair]; unfold halfLeaders
          congr 1; funext a
          have hEq : topCount hm0 P2 a = topCount hm0 P0 a :=
            countFin_congr (fun j => by rw [hTopSame2 j])
          rw [hEq]
        have hxTop1 : topCount hm0 P1 x ≥ h := by
          have : topCount hm0 P1 x = topCount hm0 P0 x :=
            countFin_congr (fun j => by rw [hTopSame1 j])
          omega
        have hxTop2 : topCount hm0 P2 x ≥ h := by
          have : topCount hm0 P2 x = topCount hm0 P0 x :=
            countFin_congr (fun j => by rw [hTopSame2 j])
          omega
        cases hCW1 : findCW P1 with
        | some w =>
          refine ⟨P1, hAgree1, ?_⟩
          unfold fStar; rw [hCW1, cw_eq_of_half_top hm0 hxTop1 hCW1]
        | none =>
          cases hCW2 : findCW P2 with
          | some w =>
            refine ⟨P2, hAgree2, ?_⟩
            unfold fStar; rw [hCW2, cw_eq_of_half_top hm0 hxTop2 hCW2]
          | none =>
            have hPosX : posSum P2 x = posSum P1 x := by
              unfold posSum
              apply sumFin_congr
              intro j
              by_cases hj : C j = true
              · simp [P1, P2, hj]
              · simp only [Bool.not_eq_true] at hj
                by_cases hjk : j = k
                · subst hjk; simp [P1, P2, hkNotC, r1, r2,
                        Ranking.mkWithTopSecond_pos_x, Ranking.mkWithTopThird_pos_x]
                · simp [P1, P2, hj, hjk]
            have hPosU : posSum P2 u = posSum P1 u + 1 := by
              unfold posSum
              apply sumFin_point_change _ _ k 1
              · intro j hjk
                by_cases hj : C j = true
                · simp [P1, P2, hj]
                · simp only [Bool.not_eq_true] at hj
                  simp [P1, P2, hj, hjk]
              · simp [P1, P2, hkNotC, r1, r2,
                      Ranking.mkWithTopSecond_pos_u, Ranking.mkWithTopThird_pos_u]
            -- Hence `(posSum P2 u1 + posSum P2 u2) = (posSum P1 u1 + posSum P1 u2) + 1`,
            -- so P1 and P2 have opposite parities and one of them MUST elect `x`!
            have hSumStep : posSum P2 u1 + posSum P2 u2 = posSum P1 u1 + posSum P1 u2 + 1 := by
              rcases hxMem with rfl | rfl
              · have hu : u = u2 := by simp [u]
                rw [hu] at hPosU
                omega
              · have hu : u = u1 := by simp [u, hne12.symm]
                rw [hu] at hPosU
                omega
            by_cases hEven : (posSum P1 u1 + posSum P1 u2) % 2 = 0
            · have hOdd : (posSum P2 u1 + posSum P2 u2) % 2 = 1 := by omega
              rcases hxMem with rfl | rfl
              · refine ⟨P1, hAgree1, ?_⟩
                unfold fStar; rw [hCW1, hHL1]; simp [hEven]
              · refine ⟨P2, hAgree2, ?_⟩
                unfold fStar; rw [hCW2, hHL2]; simp [hOdd]
            · have hOdd1 : (posSum P1 u1 + posSum P1 u2) % 2 = 1 := by omega
              have hEven2 : (posSum P2 u1 + posSum P2 u2) % 2 = 0 := by omega
              rcases hxMem with rfl | rfl
              · refine ⟨P2, hAgree2, ?_⟩
                unfold fStar; rw [hCW2, hHL2]; simp [hEven2]
              · refine ⟨P1, hAgree1, ?_⟩
                unfold fStar; rw [hCW1, hHL1]; simp [hOdd1]

/-- Main Theorem 5 (Resolves AFTD #2119 / arXiv:2611.26224, Sec. 8, p. 23):
    For EVERY even `n = 2 * h ≥ 4` and EVERY `m ≥ 3`, `fStar` is anonymous,
    Condorcet-consistent (hence satisfies the majority criterion), and `(n/2)`-NOMG. -/
theorem fStar_half_nomg {h m : Nat} (hh : h ≥ 2) (hm : m ≥ 3) :
    IsAnonymous (@fStar h m (by omega)) ∧
    SatisfiesCondorcet (@fStar h m (by omega)) ∧
    SatisfiesMajority (by omega) (@fStar h m (by omega)) ∧
    IsKNOMG h (@fStar h m (by omega)) :=
  ⟨fStar_anonymous (by omega),
   fStar_condorcet (by omega),
   fStar_majority (by omega),
   nomg_of_full_option_set h (@fStar h m (by omega)) (fStar_full_option_set hh hm)⟩

/-- Corollary 6 (Explicit Benchmark Case `n = 4, m = 4`):
    There exists an anonymous, Condorcet-consistent voting rule for `n = 4` voters and
    `m = 4` alternatives that is `2`-NOMG. -/
theorem exists_anon_condorcet_half_nomg_4_4 :
    ∃ f : Profile 4 4 → Fin 4,
      IsAnonymous f ∧ SatisfiesCondorcet f ∧ IsKNOMG 2 f := by
  have h := @fStar_half_nomg 2 4 (by omega) (by omega)
  exact ⟨@fStar 2 4 (by omega), h.1, h.2.1, h.2.2.2⟩

end CondorcetHalfNOMG
