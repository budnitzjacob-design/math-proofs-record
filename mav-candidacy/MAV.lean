import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
namespace MAV
-- Candidates are Fin n; separate voters are positions in the ballot list.
abbrev Slate (n : Nat) := Fin n → Bool
abbrev Ballots (n : Nat) := List (List (Fin n))
def toggle {n} (s : Slate n) (i : Fin n) : Slate n :=
  fun j => if j = i then !s j else s j

def distance {n} (s : Slate n) (b : List (Fin n)) (x : Fin n) : Nat :=
  ((List.finRange n).filter fun j => (s j && b.contains j) != decide (j = x)).length

def score {n} (B : Ballots n) (s : Slate n) (x : Fin n) : Nat :=
  B.foldl (fun d b => max d (distance s b x)) 0

-- A right fold over ascending names keeps the earliest minimum.
def winner {n} [NeZero n] (B : Ballots n) (s : Slate n) : Fin n :=
  let active := (List.finRange n).filter s
  match active with
  | [] => 0
  | x :: xs => (x :: xs).foldr (fun y z =>
      if score B s y ≤ score B s z then y else z) x

def unstable {n} [NeZero n] (B : Ballots n) (u : Fin n → Fin n → Nat) (s : Slate n) : Prop :=
  ∃ i : Fin n, u i (winner B s) < u i (winner B (toggle s i))
instance {n} [NeZero n] (B : Ballots n) (u : Fin n → Fin n → Nat) (s : Slate n) :
    Decidable (unstable B u s) := by unfold unstable; infer_instance

def votes4 : Ballots 4 := [[1],[2],[1,3],[0,2,3]]
def rank4 : Fin 4 → Fin 4 → Nat :=
  ![![3,2,1,0], ![2,3,1,0], ![2,0,3,1], ![0,2,1,3]]
def votes5 : Ballots 5 := [[1,3],[0,2,3],[1,4],[2,4],[1,2,4]]
def approvals : Fin 5 → List (Fin 5) :=
  ![[0,2,3,4],[1,4],[2,3,4],[0,1,3],[0,4]]
def binary5 (i j : Fin 5) : Nat := if j ∈ approvals i then 1 else 0

theorem four (s : Slate 4) : unstable votes4 rank4 s := by
  have h : ∀ a b c d : Bool, unstable votes4 rank4 ![a,b,c,d] := by decide +kernel
  have eq : s = ![s 0,s 1,s 2,s 3] := by funext i; fin_cases i <;> rfl
  rw [eq]
  exact h _ _ _ _

theorem five (s : Slate 5) : unstable votes5 binary5 s := by
  have h : ∀ a b c d e : Bool, unstable votes5 binary5 ![a,b,c,d,e] := by decide +kernel
  have eq : s = ![s 0,s 1,s 2,s 3,s 4] := by funext i; fin_cases i <;> rfl
  rw [eq]
  exact h _ _ _ _ _

theorem counterexamples :
    (∀ i j : Fin 4, i ≠ j → rank4 i j < rank4 i i) ∧
    (∀ i j k : Fin 4, j ≠ k → rank4 i j ≠ rank4 i k) ∧
    (∀ s : Slate 4, unstable votes4 rank4 s) ∧
    (∀ i : Fin 5, i ∈ approvals i) ∧
    (∀ s : Slate 5, unstable votes5 binary5 s) :=
  ⟨by decide, by decide, four, by decide, five⟩

-- Project a k-seat committee onto ordinary names and r = k-1 priority names.
-- Voters approve every priority name. Each omitted active priority name
-- contributes one to every distance. Ordinary mismatches are counted below.
variable {n r : Nat} [NeZero n]
def entrants (s : Slate n) : Finset (Fin n) := Finset.univ.filter (fun x => s x)
def mismatch (s : Slate n) (b : List (Fin n)) (T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j => (s j && b.contains j) != decide (j ∈ T)
def radius (B : Ballots n) (s : Slate n) (T : Finset (Fin n)) : Nat :=
  B.toFinset.sup fun b => (mismatch s b T).card

omit [NeZero n] in
theorem exchange (B : Ballots n) (s : Slate n) (T : Finset (Fin n)) (x : Fin n) :
    radius B s (T.erase x) ≤ radius B s T + 1 := by
  apply Finset.sup_le
  intro b hb
  have h : mismatch s b (T.erase x) ⊆ insert x (mismatch s b T) := by
    intro y hy
    by_cases hxy : y = x
    · exact Finset.mem_insert.mpr (.inl hxy)
    · apply Finset.mem_insert.mpr
      right
      simpa [mismatch, Finset.mem_erase, hxy] using hy
  exact (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.le_sup (f := fun b => (mismatch s b T).card) hb) 1))

structure Outcome (n r : Nat) where
  orig : Finset (Fin n)
  extra : Finset (Fin r)

-- A relaxation of lexicographic MAV. In the contested case compare only
-- with single swaps that bring in a running priority name. Such a swap wins
-- ties, so the chosen radius must be strictly smaller. If all priority names
-- run and are seated, selection within this class is exactly the one-seat rule.
def Law (B : Ballots n) (s : Slate n) (D : Finset (Fin r)) (W : Outcome n r) : Prop :=
  W.orig.card + W.extra.card = r + 1 ∧
  (if (entrants s).card + D.card ≤ r + 1 then
     entrants s ⊆ W.orig ∧ D ⊆ W.extra ∧
       (entrants s = ∅ → W.orig = {0})
   else
     W.orig ⊆ entrants s ∧ W.extra ⊆ D ∧
     ∀ e ∈ D, e ∉ W.extra → ∀ x ∈ W.orig,
       radius B s W.orig + (D.card - W.extra.card) <
       radius B s (W.orig.erase x) + (D.card - (W.extra.card + 1))) ∧
  (D = Finset.univ → W.extra = Finset.univ → W.orig = {winner B s})

theorem seated {B : Ballots n} {s : Slate n} {D : Finset (Fin r)} {W : Outcome n r}
    (h : Law B s D W) : D ⊆ W.extra := by
  obtain ⟨hc,hw,_⟩ := h
  split at hw
  · exact hw.2.1
  intro e he
  by_contra hn
  have hec := Finset.card_lt_card (show W.extra ⊂ D from
    ⟨hw.2.1,fun sub => hn (sub he)⟩)
  have hd := Finset.card_le_univ D
  rw [Fintype.card_fin] at hd
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < W.orig.card by omega)
  have ht := hw.2.2 e he hn x hx
  have hg := exchange B s W.orig x
  omega

abbrev Rule (n r : Nat) := Slate n → Finset (Fin r) → Outcome n r
def Improves (u : Fin n → Fin n → Nat) (F : Rule n r) (s : Slate n) (D : Finset (Fin r)) : Prop :=
  (∃ e, e ∉ D ∧ e ∉ (F s D).extra ∧ e ∈ (F s (insert e D)).extra) ∨
  (∃ i, ∃ x ∈ (F (toggle s i) D).orig, ∀ y ∈ (F s D).orig, u i y < u i x)

def SmallGain (u : Fin n → Fin n → Nat) (s : Slate n) : Prop :=
  ∀ y : Fin n, (∀ z : Fin n, s z = true → z = y) →
    ∃ i : Fin n, s i = false ∧ u i y < u i i
instance (u : Fin n → Fin n → Nat) (s : Slate n) : Decidable (SmallGain u s) := by
  unfold SmallGain; infer_instance

def Lift (B : Ballots n) (u : Fin n → Fin n → Nat) : Prop :=
  ∀ (r : Nat) (F : Rule n r), (∀ s D, Law B s D (F s D)) →
    ∀ s D, Improves u F s D

theorem liftRule {B : Ballots n} {u : Fin n → Fin n → Nat}
    (base : ∀ s, unstable B u s) (small : ∀ s, SmallGain u s) : Lift B u := by
  intro r F law s D
  have hall : ∀ t, (F t Finset.univ).extra = Finset.univ :=
    fun t => Finset.eq_univ_of_forall fun e => seated (law t _) (Finset.mem_univ e)
  by_cases full : D = Finset.univ
  · subst D
    have proj : ∀ t, (F t Finset.univ).orig = {winner B t} :=
      fun t => (law t _).2.2 rfl (hall t)
    obtain ⟨i,hi⟩ := base s
    right
    exact ⟨i,winner B (toggle s i),by simp [proj],by simpa [proj] using hi⟩
  by_cases elected : (F s D).extra = Finset.univ
  · right
    obtain ⟨hc,hw,_⟩ := law s D
    rw [elected, Finset.card_univ, Fintype.card_fin] at hc
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (F s D).orig.card = 1 by omega)
    have sub : entrants s ⊆ (F s D).orig := by
      split at hw
      · exact hw.1
      · exact False.elim (full (Finset.eq_univ_of_forall fun z =>
          hw.2.1 (by rw [elected]; exact Finset.mem_univ z)))
    rw [hy] at sub
    obtain ⟨i,hi,g⟩ := small s y (fun z hz =>
      Finset.mem_singleton.mp (sub (by simp [entrants,hz])))
    have hs := Finset.card_le_card sub
    rw [Finset.card_singleton] at hs
    have hd := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr full)
    rw [Finset.card_univ, Fintype.card_fin] at hd
    have ht : entrants (toggle s i) ⊆ insert i (entrants s) := by
      intro j hj
      by_cases h : j = i
      · simp [h]
      · simpa [entrants,toggle,h] using hj
    have hc' := (Finset.card_le_card ht).trans (Finset.card_insert_le _ _)
    have hnew := (law (toggle s i) D).2.1
    rw [ite_eq_left (by omega)] at hnew
    exact ⟨i,i,hnew.1 (by simp [entrants,toggle,hi]),by simpa [hy] using g⟩
  · left
    obtain ⟨e,he⟩ := Classical.not_forall.mp (fun h => elected (Finset.eq_univ_of_forall h))
    exact ⟨e,fun h => he (seated (law s D) h),he,seated (law s _) (Finset.mem_insert_self ..)⟩

theorem everySize : Lift votes4 rank4 ∧ Lift votes5 binary5 := by
  constructor
  · apply liftRule four
    intro s
    have h : ∀ a b c d : Bool, SmallGain rank4 ![a,b,c,d] := by decide +kernel
    have eq : s = ![s 0,s 1,s 2,s 3] := by funext i; fin_cases i <;> rfl
    rw [eq]
    exact h _ _ _ _
  · apply liftRule five
    intro s
    have h : ∀ a b c d e : Bool, SmallGain binary5 ![a,b,c,d,e] := by decide +kernel
    have eq : s = ![s 0,s 1,s 2,s 3,s 4] := by funext i; fin_cases i <;> rfl
    rw [eq]
    exact h _ _ _ _ _

-- Full radius for a feasible committee. In a contested election every
-- elected name is active. All extra entrants appear on every ballot.
def cost (B : Ballots n) (s : Slate n) (D : Finset (Fin r)) (W : Outcome n r) :=
  radius B s W.orig + (D.card - W.extra.card)
def feasible (s : Slate n) (D : Finset (Fin r)) (W : Outcome n r) :=
  W.orig ⊆ entrants s ∧ W.extra ⊆ D ∧ W.orig.card + W.extra.card = r + 1
-- Only impose tie comparisons required by the proof. In particular
-- lexicographic priority (extras first) respects both comparisons.
def earlier (Z W : Outcome n r) : Prop :=
  W.extra ⊂ Z.extra ∨ (Z.extra = W.extra ∧
    ∃ x y, Z.orig = {x} ∧ W.orig = {y} ∧ x < y)
def Minimax (B : Ballots n) (s : Slate n) (D : Finset (Fin r)) (W : Outcome n r) : Prop :=
  W.orig.card + W.extra.card = r + 1 ∧
  if (entrants s).card + D.card ≤ r + 1 then
     entrants s ⊆ W.orig ∧ D ⊆ W.extra ∧ (entrants s = ∅ → W.orig = {0})
  else
     feasible s D W ∧ ∀ Z, feasible s D Z →
       cost B s D W ≤ cost B s D Z ∧ (earlier Z W → cost B s D W < cost B s D Z)

def Single (B : Ballots n) (s : Slate n) : Prop :=
  ∀ x : Fin n, x ∈ entrants s →
    (∀ y : Fin n, y ∈ entrants s → radius B s {x} ≤ radius B s {y} ∧
      (y < x → radius B s {x} < radius B s {y})) → x = winner B s
instance (B : Ballots n) (s : Slate n) : Decidable (Single B s) := by
  unfold Single; infer_instance

theorem toLaw {B : Ballots n} {s : Slate n} {D : Finset (Fin r)} {W : Outcome n r}
    (sing : Single B s) (h : Minimax B s D W) : Law B s D W := by
  obtain ⟨hc,hw⟩ := h
  refine ⟨hc,?_,?_⟩
  · split at hw
    · rw [ite_eq_left (by assumption)]
      exact hw
    · rw [ite_eq_right (by assumption)]
      refine ⟨hw.1.1,hw.1.2.1,?_⟩
      intro e he hn x hx
      let Z : Outcome n r := ⟨W.orig.erase x, insert e W.extra⟩
      have hz : feasible s D Z := by
        refine ⟨(Finset.erase_subset _ _).trans hw.1.1,Finset.insert_subset he hw.1.2.1,?_⟩
        dsimp [Z]
        rw [Finset.card_insert_of_notMem hn]
        have hcard := Finset.card_erase_add_one hx
        omega
      have better : earlier Z W := .inl (Finset.ssubset_insert hn)
      simpa [cost,Z,Finset.card_insert_of_notMem hn] using (hw.2 Z hz).2 better
  intro hd he
  subst D
  rw [he,Finset.card_univ,Fintype.card_fin] at hc
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show W.orig.card = 1 by omega)
  rw [hx]
  split at hw
  · by_cases h0 : entrants s = ∅
    · have hh : (List.finRange n).filter s = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i hi
        have hi' : i ∈ entrants s := by simp [entrants,(List.mem_filter.mp hi).2]
        simp [h0] at hi'
      rw [← hx,hw.2.2 h0]
      simp [winner,hh]
    · have sub := hw.1
      rw [hx] at sub
      obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have ey := Finset.mem_singleton.mp (sub hy)
      subst y
      have ex : x = winner B s := by
        apply sing x hy
        intro z hz
        rw [Finset.mem_singleton.mp (sub hz)]
        simp
      rw [ex]
  · have hm : x ∈ entrants s := hw.1.1 (by simp [hx])
    have ex : x = winner B s := by
      apply sing x hm
      intro y hy
      let Z : Outcome n r := ⟨{y},Finset.univ⟩
      have hz : feasible s Finset.univ Z := by simp [feasible,Z,hy,Nat.add_comm]
      have hz' := hw.2 Z hz
      constructor
      · simpa [cost,Z,he,hx] using hz'.1
      · intro hlt
        have better : earlier Z W := .inr ⟨he.symm,y,x,rfl,hx,hlt⟩
        simpa [cost,Z,he,hx] using hz'.2 better
    rw [ex]

def AllSizes (B : Ballots n) (u : Fin n → Fin n → Nat) : Prop :=
  ∀ (r : Nat) (F : Rule n r), (∀ s D, Minimax B s D (F s D)) →
    ∀ s D, Improves u F s D

theorem minimaxAll : AllSizes votes4 rank4 ∧ AllSizes votes5 binary5 := by
  constructor
  · intro m F hf
    apply everySize.1 m F
    intro s D
    refine toLaw ?_ (hf s D)
    have h : ∀ a b c d : Bool, Single votes4 ![a,b,c,d] := by decide +kernel
    have eq : s = ![s 0,s 1,s 2,s 3] := by funext i; fin_cases i <;> rfl
    rw [eq]
    exact h _ _ _ _
  · intro m F hf
    apply everySize.2 m F
    intro s D
    refine toLaw ?_ (hf s D)
    have h : ∀ a b c d e : Bool, Single votes5 ![a,b,c,d,e] := by decide +kernel
    have eq : s = ![s 0,s 1,s 2,s 3,s 4] := by funext i; fin_cases i <;> rfl
    rw [eq]
    exact h _ _ _ _ _
theorem result : (AllSizes votes4 rank4 ∧ AllSizes votes5 binary5) ∧
    (∀ i j : Fin 4, i ≠ j → rank4 i j < rank4 i i) ∧
    (∀ i j k : Fin 4, j ≠ k → rank4 i j ≠ rank4 i k) ∧
    (∀ s : Slate 4, unstable votes4 rank4 s) ∧
    (∀ i : Fin 5, i ∈ approvals i) ∧
    (∀ s : Slate 5, unstable votes5 binary5 s) :=
  ⟨minimaxAll,counterexamples⟩
end MAV
