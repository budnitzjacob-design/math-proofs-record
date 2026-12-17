/-!
# Tight Exponential Growth of the Chromatic Number of ILMT Tournaments
# (Growth rate previously proved by Bonato et al., arXiv:2611.03843, Theorems 40 and 41)

Zero-dependency Lean 4.36.0 formalization.
Uses only core Lean axioms: `[propext, Classical.choice, Quot.sound]`.
Zero `sorry`, zero `native_decide`.
-/

namespace ILMTChromatic

/-! ## 1. Finite Tournaments, Transitivity, and Acyclic Colorings -/

structure Tournament (V : Type) where
  arc : V → V → Bool
  irrefl : ∀ x, arc x x = false
  complete : ∀ x y, x ≠ y → arc x y = !(arc y x)

def IsTransitiveOrder {V : Type} (T : Tournament V) : List V → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, T.arc x y = true) ∧ IsTransitiveOrder T xs

theorem IsTransitiveOrder.nodup {V : Type} {T : Tournament V} {l : List V}
    (h : IsTransitiveOrder T l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hx
    have := h.1 x hx
    rw [T.irrefl] at this
    cases this

theorem IsTransitiveOrder.filter {V : Type} {T : Tournament V} {l : List V}
    (h : IsTransitiveOrder T l) (p : V → Bool) : IsTransitiveOrder T (l.filter p) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x
    · exact ih h.2
    · exact ⟨fun y hy => h.1 y (List.mem_filter.mp hy).1, ih h.2⟩

theorem IsTransitiveOrder.take_beats_drop {V : Type} {T : Tournament V} {l : List V}
    (h : IsTransitiveOrder T l) (k : Nat) :
    ∀ x ∈ l.take k, ∀ y ∈ l.drop k, T.arc x y = true := by
  induction l generalizing k with
  | nil => intro x hx; simp at hx
  | cons a as ih =>
    cases k with
    | zero => intro x hx; simp at hx
    | succ k' =>
      intro x hx y hy
      simp only [List.take_succ_cons, List.mem_cons] at hx
      simp only [List.drop_succ_cons] at hy
      rcases hx with rfl | hx'
      · exact h.1 y (List.mem_of_mem_drop hy)
      · exact ih h.2 k' x hx' y hy

def IsAcyclicSet {V : Type} (T : Tournament V) (S : V → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → T.arc x y = true → T.arc y z = true → T.arc x z = true

structure AcyclicColoring {V : Type} (T : Tournament V) (c : Nat) where
  color : V → Fin c
  acyclic : ∀ col : Fin c, IsAcyclicSet T (fun v => color v = col)

def insertTour {V : Type} (T : Tournament V) (x : V) : List V → List V
  | [] => [x]
  | y :: ys => if T.arc x y then x :: y :: ys else y :: insertTour T x ys

theorem insertTour_length {V : Type} (T : Tournament V) (x : V) (l : List V) :
    (insertTour T x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih => unfold insertTour; split <;> simp [ih]

theorem mem_insertTour {V : Type} (T : Tournament V) (x a : V) (l : List V) :
    a ∈ insertTour T x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertTour]
  | cons y ys ih =>
    unfold insertTour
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

theorem insertTour_transitive {V : Type} {T : Tournament V} {S : V → Prop}
    (hS : IsAcyclicSet T S) {x : V} {l : List V}
    (hx : S x) (hlS : ∀ y ∈ l, S y) (hxnot : x ∉ l) (hl : IsTransitiveOrder T l) :
    IsTransitiveOrder T (insertTour T x l) := by
  induction l with
  | nil => exact ⟨(fun _ h => nomatch h), trivial⟩
  | cons y ys ih =>
    unfold insertTour
    have hxy_ne : x ≠ y := fun h => hxnot (by simp [h])
    have hyS : S y := hlS y (by simp)
    have hysS : ∀ z ∈ ys, S z := fun z hz => hlS z (by simp [hz])
    have hxnot' : x ∉ ys := fun h => hxnot (by simp [h])
    cases hxy : T.arc x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hyx : T.arc y x = true := by
        have hcomp := T.complete x y hxy_ne
        rw [hxy] at hcomp
        cases hyx' : T.arc y x
        · rw [hyx'] at hcomp; cases hcomp
        · rfl
      refine ⟨?_, ih hysS hxnot' hl.2⟩
      intro z hz
      rw [mem_insertTour] at hz
      rcases hz with rfl | hz
      · exact hyx
      · exact hl.1 z hz
    · simp only [↓reduceIte]
      refine ⟨?_, hl⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hxy
      · exact hS x y z hx hyS (hysS z hz) hxy (hl.1 z hz)

def sortTour {V : Type} (T : Tournament V) : List V → List V
  | [] => []
  | x :: xs => insertTour T x (sortTour T xs)

theorem sortTour_length {V : Type} (T : Tournament V) (l : List V) :
    (sortTour T l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortTour, insertTour_length, ih]

theorem mem_sortTour {V : Type} (T : Tournament V) (a : V) (l : List V) :
    a ∈ sortTour T l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortTour]
  | cons x xs ih => simp [sortTour, mem_insertTour, ih]

theorem sortTour_transitive {V : Type} {T : Tournament V} {S : V → Prop}
    (hS : IsAcyclicSet T S) {l : List V} (hnd : l.Nodup) (hlS : ∀ y ∈ l, S y) :
    IsTransitiveOrder T (sortTour T l) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    apply insertTour_transitive hS (hlS x (by simp))
    · intro y hy; rw [mem_sortTour] at hy; exact hlS y (by simp [hy])
    · rw [mem_sortTour]; exact hnd.1
    · exact ih hnd.2 (fun y hy => hlS y (by simp [hy]))

/-! ## 2. ILMT Step Operations (0-step and 1-step) & Exact Step Bounds -/

def ilmtStep {V : Type} [DecidableEq V] (T : Tournament V) (b : Bool) : Tournament (V × Bool) where
  arc := fun p q =>
    if p.1 = q.1 then
      p.2 && !q.2
    else
      if p.2 && q.2 && !b then T.arc q.1 p.1 else T.arc p.1 q.1
  irrefl := fun ⟨_, _⟩ => by simp
  complete := fun ⟨u, cu⟩ ⟨v, cv⟩ hne => by
    by_cases huv : u = v
    · subst huv
      have hcb : cu ≠ cv := fun h => hne (by rw [h])
      cases cu <;> cases cv <;> simp_all
    · have hvu : v ≠ u := fun h => huv h.symm
      simp only [huv, hvu, ↓reduceIte]
      have hcomp := T.complete u v huv
      have hcomp' := T.complete v u hvu
      cases cu <;> cases cv <;> cases b <;> simp_all

/-- **Theorem 1a**: A 1-step (`b = true`) preserves chromatic number (`χ(step₁(T)) ≤ χ(T)`). -/
def step1_lift_coloring {V : Type} [DecidableEq V] {T : Tournament V} {c : Nat}
    (col : AcyclicColoring T c) : AcyclicColoring (ilmtStep T true) c where
  color := fun p => col.color p.1
  acyclic := fun k ⟨x, cx⟩ ⟨y, cy⟩ ⟨z, cz⟩ hx hy hz hxy hyz => by
    simp only [ilmtStep, Bool.not_true, Bool.and_false] at hxy hyz ⊢
    by_cases h1 : x = y
    · subst h1
      simp only [↓reduceIte] at hxy
      by_cases h2 : x = z
      · subst h2
        simp only [↓reduceIte] at hyz ⊢
        cases cx <;> cases cy <;> cases cz <;> simp_all
      · simp only [h2, ↓reduceIte] at hyz ⊢; exact hyz
    · simp only [h1, ↓reduceIte] at hxy
      by_cases h2 : y = z
      · subst h2
        simp only [h1, ↓reduceIte]; exact hxy
      · simp only [h2, ↓reduceIte] at hyz
        have hxz : T.arc x z = true := col.acyclic k x y z hx hy hz hxy hyz
        have hne : x ≠ z := fun h => by subst h; rw [T.irrefl] at hxz; cases hxz
        simp only [hne, ↓reduceIte]; exact hxz

/-- **Theorem 1b**: Any coloring of `ilmtStep T b` restricts to `T` via parents `(v, false)`. -/
def step_restrict_coloring {V : Type} [DecidableEq V] {T : Tournament V} {b : Bool} {c : Nat}
    (col : AcyclicColoring (ilmtStep T b) c) : AcyclicColoring T c where
  color := fun v => col.color (v, false)
  acyclic := fun k x y z hx hy hz hxy hyz => by
    have h1 : (ilmtStep T b).arc (x, false) (y, false) = true := by
      have hne : x ≠ y := fun h => by subst h; rw [T.irrefl] at hxy; cases hxy
      simp [ilmtStep, hne, hxy]
    have h2 : (ilmtStep T b).arc (y, false) (z, false) = true := by
      have hne : y ≠ z := fun h => by subst h; rw [T.irrefl] at hyz; cases hyz
      simp [ilmtStep, hne, hyz]
    have h3 := col.acyclic k (x, false) (y, false) (z, false) hx hy hz h1 h2
    by_cases hxz : x = z
    · subst hxz; simp [ilmtStep] at h3
    · simp [ilmtStep, hxz] at h3; exact h3

/-- **Theorem 1c**: A 0-step (`b = false`) at most doubles the chromatic number. -/
def step0_double_coloring {V : Type} [DecidableEq V] {T : Tournament V} {c : Nat}
    (col : AcyclicColoring T c) : AcyclicColoring (ilmtStep T false) (2 * c) where
  color := fun p =>
    ⟨(col.color p.1).val + if p.2 then c else 0, by
      have := (col.color p.1).isLt; cases p.2 <;> simp <;> omega⟩
  acyclic := fun k ⟨x, cx⟩ ⟨y, cy⟩ ⟨z, cz⟩ hx hy hz hxy hyz => by
    have hx' : (col.color x).val + (if cx = true then c else 0) = k.val := by simpa using congrArg Fin.val hx
    have hy' : (col.color y).val + (if cy = true then c else 0) = k.val := by simpa using congrArg Fin.val hy
    have hz' : (col.color z).val + (if cz = true then c else 0) = k.val := by simpa using congrArg Fin.val hz
    have hxy_val : (col.color x).val + (if cx = true then c else 0) = (col.color y).val + (if cy = true then c else 0) := hx'.trans hy'.symm
    have hyz_val : (col.color y).val + (if cy = true then c else 0) = (col.color z).val + (if cz = true then c else 0) := hy'.trans hz'.symm
    clear hx hy hz hx' hy' hz'
    have hlt1 := (col.color x).isLt
    have hlt2 := (col.color y).isLt
    have hlt3 := (col.color z).isLt
    have hcx : cx = cy := by cases cx <;> cases cy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy_val <;> first | rfl | (exfalso; omega)
    have hcz : cy = cz := by cases cy <;> cases cz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyz_val <;> first | rfl | (exfalso; omega)
    subst hcx; subst hcz
    have hcolx : col.color x = col.color y := Fin.ext (by cases cx <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy_val <;> omega)
    have hcolz : col.color z = col.color y := Fin.ext (by cases cx <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyz_val <;> omega)
    simp only [ilmtStep, Bool.not_false, Bool.and_true] at hxy hyz ⊢
    have hne1 : x ≠ y := by intro h; subst h; simp at hxy
    have hne2 : y ≠ z := by intro h; subst h; simp at hyz
    simp only [hne1, ↓reduceIte] at hxy
    simp only [hne2, ↓reduceIte] at hyz
    cases cx
    · simp only [Bool.false_and] at hxy hyz ⊢
      have hxz := col.acyclic (col.color y) x y z hcolx rfl hcolz hxy hyz
      have hne3 : x ≠ z := fun h => by subst h; rw [T.irrefl] at hxz; cases hxz
      simp [hne3, hxz]
    · simp only [Bool.true_and, ↓reduceIte] at hxy hyz ⊢
      have hzx := col.acyclic (col.color y) z y x hcolz rfl hcolx hyz hxy
      have hne3 : x ≠ z := fun h => by subst h; rw [T.irrefl] at hzx; cases hzx
      simp [hne3, hzx]

/-! ## 3. F₂^m Vectors and Elementary Orthogonality Bound `|S| * |T| ≤ 2^m` -/

def Vec2 : Nat → Type
  | 0 => Unit
  | n + 1 => Vec2 n × Bool

instance instDecEqVec2 : (n : Nat) → DecidableEq (Vec2 n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd (Vec2 n) Bool (instDecEqVec2 n) inferInstance

def vecDot : {m : Nat} → Vec2 m → Vec2 m → Bool
  | 0, _, _ => false
  | _ + 1, (u, a), (v, b) => xor (vecDot u v) (a && b)

def vecXor : {m : Nat} → Vec2 m → Vec2 m → Vec2 m
  | 0, _, _ => ()
  | _ + 1, (u, a), (v, b) => (vecXor u v, xor a b)

theorem vecDot_comm {m : Nat} (u v : Vec2 m) : vecDot u v = vecDot v u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases u with ⟨u, a⟩; rcases v with ⟨v, b⟩
    simp only [vecDot, ih u v, Bool.and_comm]

theorem vecDot_xor_left {m : Nat} (u v w : Vec2 m) :
    vecDot (vecXor u v) w = xor (vecDot u w) (vecDot v w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases u with ⟨u, a⟩; rcases v with ⟨v, b⟩; rcases w with ⟨w, c⟩
    simp only [vecXor, vecDot, ih u v w]
    cases vecDot u w <;> cases vecDot v w <;> cases a <;> cases b <;> cases c <;> rfl

theorem vecDot_xor_right {m : Nat} (u v w : Vec2 m) :
    vecDot u (vecXor v w) = xor (vecDot u v) (vecDot u w) := by
  rw [vecDot_comm, vecDot_xor_left, vecDot_comm v u, vecDot_comm w u]

theorem vecXor_inj_right {m : Nat} (c u v : Vec2 m) (h : vecXor u c = vecXor v c) : u = v := by
  induction m with
  | zero => cases u; cases v; rfl
  | succ m ih =>
    rcases c with ⟨c, bc⟩; rcases u with ⟨u, bu⟩; rcases v with ⟨v, bv⟩
    simp only [vecXor] at h
    injection h with h1 h2
    have hu := ih c u v h1
    have hb : bu = bv := by cases bu <;> cases bv <;> cases bc <;> simp_all
    rw [hu, hb]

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

/-- **Theorem 3a (Elementary F₂ Orthogonality Bound)**:
For any duplicate-free lists `S, T` of vectors in `F₂^m`, if `vecDot a b = false` for all
`a ∈ S, b ∈ T`, then `S.length * T.length ≤ 2 ^ m`. -/
theorem f2_ortho_bound {m : Nat} (S T : List (Vec2 m)) (hS : S.Nodup) (hT : T.Nodup)
    (hortho : ∀ a ∈ S, ∀ b ∈ T, vecDot a b = false) :
    S.length * T.length ≤ 2 ^ m := by
  induction m with
  | zero =>
    have hlen1 : ∀ L : List (Vec2 0), L.Nodup → L.length ≤ 1 := by
      intro L hL
      cases L with
      | nil => simp
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys =>
          rw [List.nodup_cons] at hL
          have hxy : x = y := by cases x; cases y; rfl
          rw [hxy] at hL
          exact absurd (List.mem_cons_self ..) hL.1
    have h1 := hlen1 S hS
    have h2 := hlen1 T hT
    have : S.length * T.length ≤ 1 * 1 := Nat.mul_le_mul h1 h2
    simpa using this
  | succ m ih =>
    let S0 := S.filter (fun p => !p.2)
    let S1 := S.filter (fun p => p.2)
    have hSsplit : S0.length + S1.length = S.length := by
      clear hortho hS hT ih
      induction S with
      | nil => rfl
      | cons p ps ihs =>
        simp only [S0, S1, List.filter_cons, List.length_cons]
        cases p.2 <;> simp <;> omega
    by_cases hS1empty : S1 = []
    · have hS_false : ∀ a ∈ S, a.2 = false := by
        intro a ha
        cases h : a.2
        · rfl
        · have : a ∈ S1 := List.mem_filter.mpr ⟨ha, h⟩
          rw [hS1empty] at this; cases this
      let S' := S.map Prod.fst
      have hS'_nd : S'.Nodup := by
        apply nodup_map_of_inj_on hS
        intro a ha b hb hfst
        exact Prod.ext hfst (by rw [hS_false a ha, hS_false b hb])
      let T0 := T.filter (fun p => !p.2)
      let T1 := T.filter (fun p => p.2)
      have hTsplit : T0.length + T1.length = T.length := by
        clear hortho hS hT ih hS_false hS1empty hSsplit S' hS'_nd
        induction T with
        | nil => rfl
        | cons p ps iht =>
          simp only [T0, T1, List.filter_cons, List.length_cons]
          cases p.2 <;> simp <;> omega
      let T0' := T0.map Prod.fst
      let T1' := T1.map Prod.fst
      have hT0'_nd : T0'.Nodup := by
        apply nodup_map_of_inj_on (hT.filter _)
        intro a ha b hb hfst
        have ha2 : a.2 = false := by simpa using (List.mem_filter.mp ha).2
        have hb2 : b.2 = false := by simpa using (List.mem_filter.mp hb).2
        exact Prod.ext hfst (by rw [ha2, hb2])
      have hT1'_nd : T1'.Nodup := by
        apply nodup_map_of_inj_on (hT.filter _)
        intro a ha b hb hfst
        have ha2 : a.2 = true := (List.mem_filter.mp ha).2
        have hb2 : b.2 = true := (List.mem_filter.mp hb).2
        exact Prod.ext hfst (by rw [ha2, hb2])
      have ho0 : ∀ a' ∈ S', ∀ b' ∈ T0', vecDot a' b' = false := by
        intro a' ha' b' hb'
        rcases List.mem_map.mp ha' with ⟨⟨a1, a2⟩, ha, rfl⟩
        rcases List.mem_map.mp hb' with ⟨⟨b1, b2⟩, hb, rfl⟩
        have hbT := (List.mem_filter.mp hb).1
        have hdot := hortho (a1, a2) ha (b1, b2) hbT
        have haf : a2 = false := hS_false (a1, a2) ha
        simp only [vecDot, haf, Bool.false_and, Bool.xor_false] at hdot
        exact hdot
      have ho1 : ∀ a' ∈ S', ∀ b' ∈ T1', vecDot a' b' = false := by
        intro a' ha' b' hb'
        rcases List.mem_map.mp ha' with ⟨⟨a1, a2⟩, ha, rfl⟩
        rcases List.mem_map.mp hb' with ⟨⟨b1, b2⟩, hb, rfl⟩
        have hbT := (List.mem_filter.mp hb).1
        have hdot := hortho (a1, a2) ha (b1, b2) hbT
        have haf : a2 = false := hS_false (a1, a2) ha
        simp only [vecDot, haf, Bool.false_and, Bool.xor_false] at hdot
        exact hdot
      have hb0 := ih S' T0' hS'_nd hT0'_nd ho0
      have hb1 := ih S' T1' hS'_nd hT1'_nd ho1
      have hlenS' : S'.length = S.length := List.length_map ..
      have hlenT0' : T0'.length = T0.length := List.length_map ..
      have hlenT1' : T1'.length = T1.length := List.length_map ..
      rw [hlenS', hlenT0'] at hb0
      rw [hlenS', hlenT1'] at hb1
      rw [← hTsplit, Nat.mul_add, Nat.pow_succ]
      omega
    · cases hS1cons : S1 with
      | nil => exact absurd hS1cons hS1empty
      | cons astar rest =>
        have hastar_mem : astar ∈ S1 := by rw [hS1cons]; simp
        have hastarS : astar ∈ S := (List.mem_filter.mp hastar_mem).1
        have hastar2 : astar.2 = true := (List.mem_filter.mp hastar_mem).2
        rcases astar with ⟨as1, as2⟩
        dsimp only at hastar2
        subst hastar2
        let T' := T.map Prod.fst
        have hT'_nd : T'.Nodup := by
          apply nodup_map_of_inj_on hT
          rintro ⟨b1, bb1⟩ hb1 ⟨b2, bb2⟩ hb2 hfst
          dsimp only at hfst
          subst hfst
          have hd1 := hortho (as1, true) hastarS (b1, bb1) hb1
          have hd2 := hortho (as1, true) hastarS (b1, bb2) hb2
          simp only [vecDot, Bool.true_and] at hd1 hd2
          have hb2eq : bb1 = bb2 := by
            cases bb1 <;> cases bb2 <;> cases h : vecDot as1 b1 <;> rw [h] at hd1 hd2 <;> simp_all
          rw [hb2eq]
        let S0' := S0.map Prod.fst
        have hS0'_nd : S0'.Nodup := by
          apply nodup_map_of_inj_on (hS.filter _)
          intro a ha b hb hfst
          have ha2 : a.2 = false := by simpa using (List.mem_filter.mp ha).2
          have hb2 : b.2 = false := by simpa using (List.mem_filter.mp hb).2
          exact Prod.ext hfst (by rw [ha2, hb2])
        have ho0 : ∀ a' ∈ S0', ∀ b' ∈ T', vecDot a' b' = false := by
          intro a' ha' b' hb'
          rcases List.mem_map.mp ha' with ⟨⟨a1, a2⟩, ha, rfl⟩
          rcases List.mem_map.mp hb' with ⟨⟨b1, b2⟩, hb, rfl⟩
          have haS := (List.mem_filter.mp ha).1
          have ha2 : a2 = false := by simpa using (List.mem_filter.mp ha).2
          have hdot := hortho (a1, a2) haS (b1, b2) hb
          simp only [vecDot, ha2, Bool.false_and, Bool.xor_false] at hdot
          exact hdot
        let S1' := S1.map (fun a => vecXor a.1 as1)
        have hS1'_nd : S1'.Nodup := by
          apply nodup_map_of_inj_on (hS.filter _)
          intro a ha b hb hxor
          have ha2 : a.2 = true := (List.mem_filter.mp ha).2
          have hb2 : b.2 = true := (List.mem_filter.mp hb).2
          have hfst := vecXor_inj_right as1 a.1 b.1 hxor
          exact Prod.ext hfst (by rw [ha2, hb2])
        have ho1 : ∀ a' ∈ S1', ∀ b' ∈ T', vecDot a' b' = false := by
          intro a' ha' b' hb'
          rcases List.mem_map.mp ha' with ⟨⟨a1, a2⟩, ha, rfl⟩
          rcases List.mem_map.mp hb' with ⟨⟨b1, b2⟩, hb, rfl⟩
          have haS := (List.mem_filter.mp ha).1
          have ha2 : a2 = true := (List.mem_filter.mp ha).2
          have hd1 := hortho (a1, a2) haS (b1, b2) hb
          have hd2 := hortho (as1, true) hastarS (b1, b2) hb
          simp only [vecDot, ha2, Bool.true_and] at hd1 hd2
          rw [vecDot_xor_left]
          cases h1 : vecDot a1 b1 <;> cases h2 : vecDot as1 b1 <;> cases b2 <;>
            rw [h1] at hd1 <;> rw [h2] at hd2 <;> simp_all
        have hb0 := ih S0' T' hS0'_nd hT'_nd ho0
        have hb1 := ih S1' T' hS1'_nd hT'_nd ho1
        have hlenS0' : S0'.length = S0.length := List.length_map ..
        have hlenS1' : S1'.length = S1.length := List.length_map ..
        have hlenT' : T'.length = T.length := List.length_map ..
        rw [hlenS0', hlenT'] at hb0
        rw [hlenS1', hlenT'] at hb1
        rw [← hSsplit, Nat.add_mul, Nat.pow_succ]
        omega

/-- **Theorem 3b (Constant-Dot-Product Bound)**:
For any `c : Bool`, if `vecDot a b = c` for all `a ∈ S, b ∈ T`, then `S.length * T.length ≤ 2 ^ m`. -/
theorem f2_const_dot_bound {m : Nat} (c : Bool) (S T : List (Vec2 m)) (hS : S.Nodup) (hT : T.Nodup)
    (hconst : ∀ a ∈ S, ∀ b ∈ T, vecDot a b = c) :
    S.length * T.length ≤ 2 ^ m := by
  cases c
  · exact f2_ortho_bound S T hS hT hconst
  · cases T with
    | nil => simp
    | cons b0 bs =>
      let T' := (b0 :: bs).map (fun b => vecXor b b0)
      have hT'_nd : T'.Nodup :=
        nodup_map_of_inj_on hT (fun a _ b _ h => vecXor_inj_right b0 a b h)
      have hortho : ∀ a ∈ S, ∀ b' ∈ T', vecDot a b' = false := by
        intro a ha b' hb'
        rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
        rw [vecDot_xor_right, hconst a ha b hb, hconst a ha b0 (by simp)]
        rfl
      have hb := f2_ortho_bound S T' hS hT'_nd hortho
      simpa [T'] using hb

/-! ## 4. `Q_tour z = ILMT(K₁, 0^z)` and Induced Embedding into Arbitrary `ilmtSeq T s` -/

def K1 : Tournament Unit where
  arc := fun _ _ => false
  irrefl := fun _ => rfl
  complete := fun u v h => by cases u; cases v; exact absurd rfl h

def Q_tour : (n : Nat) → Tournament (Vec2 n)
  | 0 => K1
  | n + 1 => ilmtStep (Q_tour n) false

def ilmtV (V : Type) : List Bool → Type
  | [] => V
  | _ :: s => ilmtV (V × Bool) s

instance instDecEqIlmtV {V : Type} [DecidableEq V] : (s : List Bool) → DecidableEq (ilmtV V s)
  | [] => inferInstanceAs (DecidableEq V)
  | _ :: s => @instDecEqIlmtV (V × Bool) inferInstance s

def ilmtSeq {V : Type} [DecidableEq V] (T : Tournament V) : (s : List Bool) → Tournament (ilmtV V s)
  | [] => T
  | b :: s => ilmtSeq (ilmtStep T b) s

theorem ilmtSeq_embeds_Q_aux (s : List Bool) :
    ∀ {V : Type} [DecidableEq V] (T : Tournament V) (k : Nat) (e : Vec2 k → V),
      (∀ x y, e x = e y → x = y) →
      (∀ x y, T.arc (e x) (e y) = (Q_tour k).arc x y) →
      ∃ f : Vec2 (k + s.count false) → ilmtV V s,
        (∀ x y, f x = f y → x = y) ∧
        (∀ x y, (ilmtSeq T s).arc (f x) (f y) = (Q_tour (k + s.count false)).arc x y) := by
  induction s with
  | nil =>
    intro V _ T k e hinj harc
    exact ⟨e, hinj, harc⟩
  | cons b s ih =>
    intro V _ T k e hinj harc
    cases b
    · have hcnt : k + (false :: s).count false = (k + 1) + s.count false := by simp; omega
      let e' : Vec2 (k + 1) → V × Bool := fun p => (e p.1, p.2)
      have hinj' : ∀ x y, e' x = e' y → x = y := by
        rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h
        simp only [e', Prod.mk.injEq] at h
        exact Prod.ext (hinj x1 y1 h.1) h.2
      have harc' : ∀ x y, (ilmtStep T false).arc (e' x) (e' y) = (Q_tour (k + 1)).arc x y := by
        rintro ⟨x1, x2⟩ ⟨y1, y2⟩
        change (ilmtStep T false).arc (e x1, x2) (e y1, y2) = (ilmtStep (Q_tour k) false).arc (x1, x2) (y1, y2)
        simp only [ilmtStep, Bool.not_false, Bool.and_true]
        by_cases hxy : x1 = y1
        · subst hxy; simp
        · have hexy : e x1 ≠ e y1 := fun h => hxy (hinj x1 y1 h)
          simp only [hxy, hexy, ↓reduceIte]
          split <;> exact harc _ _
      rcases ih (ilmtStep T false) (k + 1) e' hinj' harc' with ⟨f, hfi, hfa⟩
      rw [hcnt]
      exact ⟨f, hfi, hfa⟩
    · have hcnt : k + (true :: s).count false = k + s.count false := by simp
      let e' : Vec2 k → V × Bool := fun x => (e x, false)
      have hinj' : ∀ x y, e' x = e' y → x = y := by
        intro x y h; simp only [e', Prod.mk.injEq] at h; exact hinj x y h.1
      have harc' : ∀ x y, (ilmtStep T true).arc (e' x) (e' y) = (Q_tour k).arc x y := by
        intro x y
        simp only [ilmtStep, e', Bool.not_true, Bool.and_false]
        by_cases hxy : x = y
        · subst hxy; simp [(Q_tour k).irrefl]
        · have hexy : e x ≠ e y := fun h => hxy (hinj x y h)
          simp only [hexy, ↓reduceIte]; exact harc x y
      rcases ih (ilmtStep T true) k e' hinj' harc' with ⟨f, hfi, hfa⟩
      rw [hcnt]
      exact ⟨f, hfi, hfa⟩

/-- **Theorem 2 (General Sequence Induced Embedding)**:
For EVERY non-empty base tournament `T` (`v₀ : V`) and EVERY generating sequence `s : List Bool`,
`ilmtSeq T s` contains `Q_tour (s.count false)` as an induced subtournament. -/
theorem ilmtSeq_embeds_Q {V : Type} [DecidableEq V] (T : Tournament V) (v₀ : V) (s : List Bool) :
    ∃ f : Vec2 (s.count false) → ilmtV V s,
      (∀ x y, f x = f y → x = y) ∧
      (∀ x y, (ilmtSeq T s).arc (f x) (f y) = (Q_tour (s.count false)).arc x y) := by
  have h := ilmtSeq_embeds_Q_aux s T 0 (fun _ => v₀)
    (fun x y _ => by cases x; cases y; rfl)
    (fun _ _ => by simp [Q_tour, K1, T.irrefl])
  rw [Nat.zero_add] at h
  exact h

/-! ## 5. Splitting `Q_tour (m + 1)` by its First Bit & Exact Transitive Bound -/

def firstBit : {m : Nat} → Vec2 (m + 1) → Bool
  | 0, (_, b) => b
  | _ + 1, (u, _) => firstBit u

def tailBits : {m : Nat} → Vec2 (m + 1) → Vec2 m
  | 0, _ => ()
  | _ + 1, (u, b) => (tailBits u, b)

theorem eq_of_firstBit_tailBits {m : Nat} (u v : Vec2 (m + 1))
    (hf : firstBit u = firstBit v) (ht : tailBits u = tailBits v) : u = v := by
  induction m with
  | zero =>
    rcases u with ⟨u0, bu⟩; rcases v with ⟨v0, bv⟩
    cases u0; cases v0
    simp only [firstBit] at hf; rw [hf]
  | succ m ih =>
    rcases u with ⟨u1, bu⟩; rcases v with ⟨v1, bv⟩
    simp only [firstBit] at hf
    simp only [tailBits] at ht
    injection ht with h1 h2
    exact Prod.ext (ih u1 v1 hf h1) h2

theorem Q_arc_same_firstBit {m : Nat} (u v : Vec2 (m + 1))
    (hf : firstBit u = firstBit v) :
    (Q_tour (m + 1)).arc u v = (Q_tour m).arc (tailBits u) (tailBits v) := by
  induction m with
  | zero =>
    have heq : u = v := eq_of_firstBit_tailBits u v hf rfl
    subst heq
    rw [(Q_tour 1).irrefl]
    rfl
  | succ m ih =>
    rcases u with ⟨u1, bu⟩; rcases v with ⟨v1, bv⟩
    simp only [firstBit] at hf
    change (ilmtStep (Q_tour (m + 1)) false).arc (u1, bu) (v1, bv) =
      (ilmtStep (Q_tour m) false).arc (tailBits u1, bu) (tailBits v1, bv)
    simp only [ilmtStep, Bool.not_false, Bool.and_true]
    by_cases huv : u1 = v1
    · subst huv; simp
    · have htne : tailBits u1 ≠ tailBits v1 := fun h => huv (eq_of_firstBit_tailBits u1 v1 hf h)
      simp only [huv, htne, ↓reduceIte]
      split
      · exact ih v1 u1 hf.symm
      · exact ih u1 v1 hf

theorem Q_arc_diff_firstBit {m : Nat} (u v : Vec2 (m + 1))
    (hu : firstBit u = false) (hv : firstBit v = true) :
    (Q_tour (m + 1)).arc u v = vecDot (tailBits u) (tailBits v) ∧
    (Q_tour (m + 1)).arc v u = !(vecDot (tailBits u) (tailBits v)) := by
  induction m with
  | zero =>
    rcases u with ⟨u0, bu⟩; rcases v with ⟨v0, bv⟩
    cases u0; cases v0
    simp only [firstBit] at hu hv; subst hu; subst hv
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    rcases u with ⟨u1, bu⟩; rcases v with ⟨v1, bv⟩
    simp only [firstBit] at hu hv
    have hne : u1 ≠ v1 := fun h => by subst h; rw [hu] at hv; cases hv
    have hne' : v1 ≠ u1 := fun h => hne h.symm
    rcases ih u1 v1 hu hv with ⟨h1, h2⟩
    change (ilmtStep (Q_tour (m + 1)) false).arc (u1, bu) (v1, bv) =
      xor (vecDot (tailBits u1) (tailBits v1)) (bu && bv) ∧
      (ilmtStep (Q_tour (m + 1)) false).arc (v1, bv) (u1, bu) =
      !(xor (vecDot (tailBits u1) (tailBits v1)) (bu && bv))
    simp only [ilmtStep, hne, hne', Bool.not_false, Bool.and_true, ↓reduceIte]
    rw [h1, h2]
    cases vecDot (tailBits u1) (tailBits v1) <;> cases bu <;> cases bv <;> exact ⟨rfl, rfl⟩

def boundQ (z : Nat) : Nat :=
  if z % 2 = 0 then 5 * 2 ^ (z / 2) else 7 * 2 ^ (z / 2)

/-- **Theorem 3c (Split Cross-Product Bound)**:
Splitting any transitive order `A` of `Q_tour (m + 1)` by `firstBit` into `A0` and `A1`,
`(A0.length - 1) * A1.length ≤ 2 ^ (m + 2)` and `(A1.length - 1) * A0.length ≤ 2 ^ (m + 2)`. -/
theorem Q_split_cross_bound {m : Nat} (A : List (Vec2 (m + 1)))
    (hA : IsTransitiveOrder (Q_tour (m + 1)) A) :
    ((A.filter (fun v => !firstBit v)).length - 1) * (A.filter (fun v => firstBit v)).length ≤ 2 ^ (m + 2) ∧
    ((A.filter (fun v => firstBit v)).length - 1) * (A.filter (fun v => !firstBit v)).length ≤ 2 ^ (m + 2) := by
  have hcut : ∀ (k : Nat),
      let L := A.take k
      let R := A.drop k
      (L.filter (fun v => !firstBit v)).length * (R.filter (fun v => firstBit v)).length ≤ 2 ^ m ∧
      (L.filter (fun v => firstBit v)).length * (R.filter (fun v => !firstBit v)).length ≤ 2 ^ m := by
    intro k
    have hndA := hA.nodup
    have hndL : (A.take k).Nodup := hndA.sublist (List.take_sublist k A)
    have hndR : (A.drop k).Nodup := hndA.sublist (List.drop_sublist k A)
    have hbeats := hA.take_beats_drop k
    constructor
    · let L0 := (A.take k).filter (fun v => !firstBit v)
      let R1 := (A.drop k).filter (fun v => firstBit v)
      let L0' := L0.map tailBits
      let R1' := R1.map tailBits
      have hL0'_nd : L0'.Nodup := by
        apply nodup_map_of_inj_on (hndL.filter _)
        intro x hx y hy ht
        have hx2 : firstBit x = false := by simpa using (List.mem_filter.mp hx).2
        have hy2 : firstBit y = false := by simpa using (List.mem_filter.mp hy).2
        exact eq_of_firstBit_tailBits x y (by rw [hx2, hy2]) ht
      have hR1'_nd : R1'.Nodup := by
        apply nodup_map_of_inj_on (hndR.filter _)
        intro x hx y hy ht
        have hx2 : firstBit x = true := (List.mem_filter.mp hx).2
        have hy2 : firstBit y = true := (List.mem_filter.mp hy).2
        exact eq_of_firstBit_tailBits x y (by rw [hx2, hy2]) ht
      have hconst : ∀ a ∈ L0', ∀ b ∈ R1', vecDot a b = true := by
        intro a ha b hb
        rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
        have hx1 := (List.mem_filter.mp hx).1
        have hx2 : firstBit x = false := by simpa using (List.mem_filter.mp hx).2
        have hy1 := (List.mem_filter.mp hy).1
        have hy2 : firstBit y = true := (List.mem_filter.mp hy).2
        have hbxy := hbeats x hx1 y hy1
        have hdiff := (Q_arc_diff_firstBit x y hx2 hy2).1
        rw [← hdiff]; exact hbxy
      have hres := f2_const_dot_bound true L0' R1' hL0'_nd hR1'_nd hconst
      have h1 : L0'.length = L0.length := List.length_map ..
      have h2 : R1'.length = R1.length := List.length_map ..
      rw [h1, h2] at hres; exact hres
    · let L1 := (A.take k).filter (fun v => firstBit v)
      let R0 := (A.drop k).filter (fun v => !firstBit v)
      let L1' := L1.map tailBits
      let R0' := R0.map tailBits
      have hL1'_nd : L1'.Nodup := by
        apply nodup_map_of_inj_on (hndL.filter _)
        intro x hx y hy ht
        have hx2 : firstBit x = true := (List.mem_filter.mp hx).2
        have hy2 : firstBit y = true := (List.mem_filter.mp hy).2
        exact eq_of_firstBit_tailBits x y (by rw [hx2, hy2]) ht
      have hR0'_nd : R0'.Nodup := by
        apply nodup_map_of_inj_on (hndR.filter _)
        intro x hx y hy ht
        have hx2 : firstBit x = false := by simpa using (List.mem_filter.mp hx).2
        have hy2 : firstBit y = false := by simpa using (List.mem_filter.mp hy).2
        exact eq_of_firstBit_tailBits x y (by rw [hx2, hy2]) ht
      have hconst : ∀ a ∈ R0', ∀ b ∈ L1', vecDot a b = false := by
        intro a ha b hb
        rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
        have hx1 := (List.mem_filter.mp hx).1
        have hx2 : firstBit x = false := by simpa using (List.mem_filter.mp hx).2
        have hy1 := (List.mem_filter.mp hy).1
        have hy2 : firstBit y = true := (List.mem_filter.mp hy).2
        have hbyx := hbeats y hy1 x hx1
        have hdiff := (Q_arc_diff_firstBit x y hx2 hy2).2
        rw [hbyx] at hdiff
        cases h : vecDot (tailBits x) (tailBits y)
        · rfl
        · rw [h] at hdiff; cases hdiff
      have hres := f2_const_dot_bound false R0' L1' hR0'_nd hL1'_nd hconst
      have h1 : R0'.length = R0.length := List.length_map ..
      have h2 : L1'.length = L1.length := List.length_map ..
      rw [h1, h2, Nat.mul_comm] at hres; exact hres
  have hexists_cut : ∀ (p : Vec2 (m + 1) → Bool) (target : Nat),
      target ≤ (A.filter p).length →
      ∃ k, ((A.take k).filter p).length = target := by
    intro p
    clear hA hcut
    induction A with
    | nil => intro target ht; simp at ht; exact ⟨0, by simp [ht]⟩
    | cons x xs ih =>
      intro target ht
      cases target with
      | zero => exact ⟨0, by simp⟩
      | succ t' =>
        simp only [List.filter_cons] at ht
        cases hpx : p x
        · simp only [hpx, Bool.false_eq_true, ↓reduceIte] at ht
          rcases ih (t' + 1) ht with ⟨k, hk⟩
          exact ⟨k + 1, by simp [List.take_succ_cons, hpx, hk]⟩
        · simp only [hpx, ↓reduceIte, List.length_cons] at ht
          rcases ih t' (by omega) with ⟨k, hk⟩
          exact ⟨k + 1, by simp [List.take_succ_cons, hpx, hk]⟩
  have htake_drop_filter : ∀ (k : Nat) (p : Vec2 (m + 1) → Bool),
      ((A.take k).filter p).length + ((A.drop k).filter p).length = (A.filter p).length := by
    intro k p
    have h1 : (A.take k ++ A.drop k).filter p = (A.take k).filter p ++ (A.drop k).filter p :=
      List.filter_append (l₁ := A.take k) (l₂ := A.drop k)
    rw [List.take_append_drop] at h1
    have h2 := congrArg List.length h1
    simp only [List.length_append] at h2
    omega
  constructor
  · let a0 := (A.filter (fun v => !firstBit v)).length
    let a1 := (A.filter (fun v => firstBit v)).length
    rcases hexists_cut (fun v => !firstBit v) (a0 / 2) (Nat.div_le_self a0 2) with ⟨k, hk⟩
    have htd0 := htake_drop_filter k (fun v => !firstBit v)
    have htd1 := htake_drop_filter k (fun v => firstBit v)
    rcases hcut k with ⟨hc1, hc2⟩
    have hR0 : a0 / 2 ≤ ((A.drop k).filter (fun v => !firstBit v)).length := by omega
    have hprod : (a0 / 2) * a1 ≤ 2 ^ (m + 1) := by
      have h1 : (a0 / 2) * ((A.take k).filter (fun v => firstBit v)).length ≤
          ((A.drop k).filter (fun v => !firstBit v)).length * ((A.take k).filter (fun v => firstBit v)).length :=
        Nat.mul_le_mul_right _ hR0
      have h2 : (a0 / 2) * a1 =
          (a0 / 2) * ((A.take k).filter (fun v => firstBit v)).length +
          (a0 / 2) * ((A.drop k).filter (fun v => firstBit v)).length := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_comm] at hc2
      rw [hk] at hc1
      have hpow1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      omega
    have ha0 : a0 - 1 ≤ 2 * (a0 / 2) := by omega
    have h2prod : (a0 - 1) * a1 ≤ 2 * ((a0 / 2) * a1) := by
      calc (a0 - 1) * a1 ≤ (2 * (a0 / 2)) * a1 := Nat.mul_le_mul_right a1 ha0
      _ = 2 * ((a0 / 2) * a1) := Nat.mul_assoc 2 (a0 / 2) a1
    have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    calc (a0 - 1) * a1 ≤ 2 * ((a0 / 2) * a1) := h2prod
    _ ≤ 2 * 2 ^ (m + 1) := Nat.mul_le_mul_left 2 hprod
    _ = 2 ^ (m + 2) := hpow2.symm
  · let a0 := (A.filter (fun v => !firstBit v)).length
    let a1 := (A.filter (fun v => firstBit v)).length
    rcases hexists_cut (fun v => firstBit v) (a1 / 2) (Nat.div_le_self a1 2) with ⟨k, hk⟩
    have htd0 := htake_drop_filter k (fun v => !firstBit v)
    have htd1 := htake_drop_filter k (fun v => firstBit v)
    rcases hcut k with ⟨hc1, hc2⟩
    have hL1_le_R1 : a1 / 2 ≤ ((A.drop k).filter (fun v => firstBit v)).length := by omega
    have hprod : (a1 / 2) * a0 ≤ 2 ^ (m + 1) := by
      have h1 : (a1 / 2) * ((A.take k).filter (fun v => !firstBit v)).length ≤
          ((A.drop k).filter (fun v => firstBit v)).length * ((A.take k).filter (fun v => !firstBit v)).length :=
        Nat.mul_le_mul_right _ hL1_le_R1
      have h2 : (a1 / 2) * a0 =
          (a1 / 2) * ((A.take k).filter (fun v => !firstBit v)).length +
          (a1 / 2) * ((A.drop k).filter (fun v => !firstBit v)).length := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_comm] at hc1
      rw [hk] at hc2
      have hpow1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      omega
    have ha1 : a1 - 1 ≤ 2 * (a1 / 2) := by omega
    have h2prod : (a1 - 1) * a0 ≤ 2 * ((a1 / 2) * a0) := by
      calc (a1 - 1) * a0 ≤ (2 * (a1 / 2)) * a0 := Nat.mul_le_mul_right a0 ha1
      _ = 2 * ((a1 / 2) * a0) := Nat.mul_assoc 2 (a1 / 2) a0
    have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    calc (a1 - 1) * a0 ≤ 2 * ((a1 / 2) * a0) := h2prod
    _ ≤ 2 * 2 ^ (m + 1) := Nat.mul_le_mul_left 2 hprod
    _ = 2 ^ (m + 2) := hpow2.symm

/-- Complete enumeration of all `2^n` vectors in `Vec2 n`. -/
def allVec2 : (n : Nat) → List (Vec2 n)
  | 0 => [()]
  | n + 1 => (allVec2 n).map (fun u => ((u, false) : Vec2 (n + 1))) ++
             (allVec2 n).map (fun u => ((u, true) : Vec2 (n + 1)))

theorem allVec2_length (n : Nat) : (allVec2 n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (allVec2 (n + 1)).length =
        ((allVec2 n).map (fun u => ((u, false) : Vec2 (n + 1)))).length +
        ((allVec2 n).map (fun u => ((u, true) : Vec2 (n + 1)))).length :=
      List.length_append
    rw [h1, List.length_map, List.length_map, ih, Nat.pow_succ]; omega

theorem mem_allVec2 {n : Nat} (v : Vec2 n) : v ∈ allVec2 n := by
  induction n with
  | zero =>
    cases v
    exact List.mem_cons_self ..
  | succ n ih =>
    rcases v with ⟨u, b⟩
    apply List.mem_append.mpr
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨u, ih u, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨u, ih u, rfl⟩)

theorem allVec2_nodup (n : Nat) : (allVec2 n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨(by intro h; cases h), List.nodup_nil⟩
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj_on ih (fun a _ b _ h => by injection h)
    · exact nodup_map_of_inj_on ih (fun a _ b _ h => by injection h)
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      injection hxy with _ h2
      cases h2

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    have hx2 : x ∈ l2 := hsub x (by simp)
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => h1.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (by simp [hy]))
    have hle := ih h1.2 hsub'
    have herase : (l2.erase x).length + 1 = l2.length := by
      rw [List.length_erase_of_mem hx2]
      have hpos : 0 < l2.length := List.length_pos_of_mem hx2
      omega
    simp only [List.length_cons]
    omega

/-- **Theorem 4 (Exponential Upper Bound on Transitive Subtournaments of `Q_tour z`)**:
Every transitive subtournament `A` of `Q_tour z` has `A.length ≤ boundQ z`
(`5 * 2^k` for `z = 2k`, and `7 * 2^k` for `z = 2k + 1`). -/
theorem Qz_transitive_bound (z : Nat) (A : List (Vec2 z))
    (hA : IsTransitiveOrder (Q_tour z) A) : A.length ≤ boundQ z := by
  induction z with
  | zero =>
    have hle := nodup_length_le_of_subset hA.nodup (fun x _ => mem_allVec2 x)
    rw [allVec2_length] at hle
    have hbq : boundQ 0 = 5 := rfl
    omega
  | succ m ih =>
    cases m with
    | zero =>
      have hle := nodup_length_le_of_subset hA.nodup (fun x _ => mem_allVec2 x)
      rw [allVec2_length] at hle
      have hbq : boundQ (0 + 1) = 7 := rfl
      omega
    | succ m' =>
      let A0 := A.filter (fun v => !firstBit v)
      let A1 := A.filter (fun v => firstBit v)
      have hsum : A0.length + A1.length = A.length := by
        clear hA ih
        induction A with
        | nil => rfl
        | cons x xs ihx =>
          simp only [A0, A1, List.filter_cons, List.length_cons]
          cases firstBit x <;> simp <;> omega
      have hmap_trans : ∀ (L : List (Vec2 (m' + 2))) (b : Bool),
          IsTransitiveOrder (Q_tour (m' + 2)) L →
          (∀ x ∈ L, firstBit x = b) →
          IsTransitiveOrder (Q_tour (m' + 1)) (L.map tailBits) := by
        intro L b hL hb
        induction L with
        | nil => trivial
        | cons x xs ihL =>
          simp only [List.map_cons, IsTransitiveOrder]
          refine ⟨?_, ihL hL.2 (fun y hy => hb y (by simp [hy]))⟩
          intro y' hy'
          rcases List.mem_map.mp hy' with ⟨y, hy, rfl⟩
          have hfx := hb x (by simp)
          have hfy := hb y (by simp [hy])
          rw [← Q_arc_same_firstBit x y (by rw [hfx, hfy])]
          exact hL.1 y hy
      have hA0_le : A0.length ≤ boundQ (m' + 1) := by
        have ht := hmap_trans A0 false (hA.filter _)
          (fun x hx => by simpa using (List.mem_filter.mp hx).2)
        have hres := ih (A0.map tailBits) ht
        rwa [List.length_map] at hres
      have hA1_le : A1.length ≤ boundQ (m' + 1) := by
        have ht := hmap_trans A1 true (hA.filter _)
          (fun x hx => (List.mem_filter.mp hx).2)
        have hres := ih (A1.map tailBits) ht
        rwa [List.length_map] at hres
      rcases Q_split_cross_bound A hA with ⟨hc0, hc1⟩
      have hxy : ∃ x y, x ≤ boundQ (m' + 1) ∧ y ≤ x ∧
          (y - 1) * x ≤ 2 ^ (m' + 3) ∧ A.length = x + y := by
        by_cases h : A0.length ≤ A1.length
        · exact ⟨A1.length, A0.length, hA1_le, h, hc0, by omega⟩
        · exact ⟨A0.length, A1.length, hA0_le, by omega, hc1, by omega⟩
      rcases hxy with ⟨x, y, hx, hyx, hprod, hlen⟩
      rw [hlen]
      by_cases heven : (m' + 1) % 2 = 0
      · let k := (m' + 1) / 2
        let p := 2 ^ (k - 1)
        have hp_pos : 1 ≤ p := Nat.one_le_two_pow
        have h2k : 2 ^ k = 2 * p := by
          have hk1 : k = (k - 1) + 1 := by omega
          have h1 : 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) hk1
          rw [h1, Nat.pow_succ]; omega
        have hbm : boundQ (m' + 1) = 10 * p := by
          simp only [boundQ, heven, ↓reduceIte]
          change 5 * 2 ^ k = 10 * p; rw [h2k]; omega
        have hbm1 : boundQ (m' + 2) = 14 * p := by
          have hodd : (m' + 2) % 2 ≠ 0 := by omega
          have hdiv : (m' + 2) / 2 = k := by omega
          simp only [boundQ, hodd, ↓reduceIte, hdiv]; rw [h2k]; omega
        have hpow : 2 ^ (m' + 3) = 16 * (p * p) := by
          have h1 : m' + 3 = (k - 1) + (k - 1) + 4 := by omega
          rw [h1, Nat.pow_add, Nat.pow_add]
          change p * p * 16 = 16 * (p * p)
          omega
        rw [hbm] at hx
        rw [hpow] at hprod
        rw [hbm1]
        by_cases hle : x + y ≤ 14 * p
        · exact hle
        · have hx_lo : 7 * p ≤ x := by omega
          have hy_lo : 4 * p ≤ y - 1 := by omega
          have hmul_lo : (4 * p) * (7 * p) ≤ (y - 1) * x := Nat.mul_le_mul hy_lo hx_lo
          have h28 : (4 * p) * (7 * p) = 28 * (p * p) := by
            calc (4 * p) * (7 * p) = 4 * (p * (7 * p)) := Nat.mul_assoc 4 p (7 * p)
            _ = 4 * (7 * (p * p)) := by rw [← Nat.mul_assoc p 7 p, Nat.mul_comm p 7, Nat.mul_assoc 7 p p]
            _ = (4 * 7) * (p * p) := (Nat.mul_assoc 4 7 (p * p)).symm
            _ = 28 * (p * p) := rfl
          have hpp : 1 ≤ p * p := Nat.mul_le_mul hp_pos hp_pos
          omega
      · let k := (m' + 1) / 2
        let p := 2 ^ k
        have hp_pos : 1 ≤ p := Nat.one_le_two_pow
        have hbm : boundQ (m' + 1) = 7 * p := by
          simp only [boundQ, heven, ↓reduceIte]; rfl
        have hbm1 : boundQ (m' + 2) = 10 * p := by
          have hev1 : (m' + 2) % 2 = 0 := by omega
          have hdiv1 : (m' + 2) / 2 = k + 1 := by omega
          simp only [boundQ, hev1, ↓reduceIte, hdiv1, Nat.pow_succ]
          change 5 * (p * 2) = 10 * p; omega
        have hpow : 2 ^ (m' + 3) = 8 * (p * p) := by
          have h1 : m' + 3 = k + k + 3 := by omega
          rw [h1, Nat.pow_add, Nat.pow_add]
          change p * p * 8 = 8 * (p * p)
          omega
        rw [hbm] at hx
        rw [hpow] at hprod
        rw [hbm1]
        by_cases hle : x + y ≤ 10 * p
        · exact hle
        · have hx_lo : 5 * p ≤ x := by omega
          have hy_lo : 3 * p ≤ y - 1 := by omega
          have hmul_lo : (3 * p) * (5 * p) ≤ (y - 1) * x := Nat.mul_le_mul hy_lo hx_lo
          have h15 : (3 * p) * (5 * p) = 15 * (p * p) := by
            calc (3 * p) * (5 * p) = 3 * (p * (5 * p)) := Nat.mul_assoc 3 p (5 * p)
            _ = 3 * (5 * (p * p)) := by rw [← Nat.mul_assoc p 5 p, Nat.mul_comm p 5, Nat.mul_assoc 5 p p]
            _ = (3 * 5) * (p * p) := (Nat.mul_assoc 3 5 (p * p)).symm
            _ = 15 * (p * p) := rfl
          have hpp : 1 ≤ p * p := Nat.mul_le_mul hp_pos hp_pos
          omega

/-! ## 6. Main Theorem: Exponential Chromatic Lower Bound for ALL ILMT Sequences -/

theorem list_pigeonhole_bound {α : Type} (c B : Nat) (f : α → Fin c) (L : List α)
    (hB : ∀ col : Fin c, (L.filter (fun x => decide (f x = col))).length ≤ B) :
    L.length ≤ c * B := by
  have hsum : ∀ (k : Nat) (hk : k ≤ c),
      (L.filter (fun x => decide ((f x).val < k))).length ≤ k * B := by
    intro k hk
    induction k with
    | zero => simp
    | succ k' ih =>
      have hsplit : (L.filter (fun x => decide ((f x).val < k' + 1))).length =
          (L.filter (fun x => decide ((f x).val < k'))).length +
          (L.filter (fun x => decide (f x = ⟨k', hk⟩))).length := by
        clear ih hB
        induction L with
        | nil => rfl
        | cons x xs ihl =>
          simp only [List.filter_cons]
          by_cases h1 : (f x).val < k'
          · have h2 : (f x).val < k' + 1 := by omega
            have h3 : f x ≠ ⟨k', hk⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
            simp [h1, h2, h3]; omega
          · by_cases h2 : (f x).val = k'
            · have h3 : (f x).val < k' + 1 := by omega
              have h4 : f x = ⟨k', hk⟩ := Fin.ext h2
              simp [h4]; omega
            · have h3 : ¬((f x).val < k' + 1) := by omega
              have h4 : f x ≠ ⟨k', hk⟩ := fun h => h2 (congrArg Fin.val h)
              simp [h1, h3, h4]; omega
      have h1 := ih (by omega)
      have h2 := hB ⟨k', hk⟩
      rw [hsplit, Nat.succ_mul]
      omega
  have hall := hsum c (Nat.le_refl c)
  have hfilt : L.filter (fun x => decide ((f x).val < c)) = L := by
    clear hsum hB hall
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, (f x).isLt, decide_true, ↓reduceIte, ih]
  rw [hfilt] at hall
  exact hall

/-- **Theorem 5a (Exponential Lower Bound on `χ(Q_tour z)`)**:
Every acyclic `c`-coloring of `Q_tour z` satisfies `2^z ≤ c * boundQ z`. -/
theorem Qz_chromatic_lower_bound (z c : Nat) (col : AcyclicColoring (Q_tour z) c) :
    2 ^ z ≤ c * boundQ z := by
  have h1 := list_pigeonhole_bound c (boundQ z) col.color (allVec2 z) (fun k => by
    let classL := (allVec2 z).filter (fun v => decide (col.color v = k))
    have hnd : classL.Nodup := (allVec2_nodup z).filter _
    have hmem : ∀ v ∈ classL, col.color v = k := by
      intro v hv; simpa [classL] using (List.mem_filter.mp hv).2
    have htrans := sortTour_transitive (col.acyclic k) hnd hmem
    have hbd := Qz_transitive_bound z (sortTour (Q_tour z) classL) htrans
    rwa [sortTour_length] at hbd)
  rwa [allVec2_length] at h1

/-- **Theorem 5b (Main Theorem — Tight Exponential Lower Bound for General ILMT Sequences)**:
For EVERY non-empty base tournament `T` (`v₀ : V`), EVERY generating sequence `s : List Bool`
with `z = s.count false` zero-steps, and EVERY acyclic `c`-coloring of `ilmtSeq T s`:
- `2^z ≤ c * boundQ z`,
- if `z = 2k` is even, `2^k ≤ 5 * c`,
- if `z = 2k + 1` is odd, `2^(k + 1) ≤ 7 * c`. -/
theorem ilmt_chromatic_exponential_lower_bound {V : Type} [DecidableEq V]
    (T : Tournament V) (v₀ : V) (s : List Bool) (c : Nat)
    (col : AcyclicColoring (ilmtSeq T s) c) :
    let z := s.count false
    2 ^ z ≤ c * boundQ z ∧
    (z % 2 = 0 → 2 ^ (z / 2) ≤ 5 * c) ∧
    (z % 2 = 1 → 2 ^ (z / 2 + 1) ≤ 7 * c) := by
  intro z
  rcases ilmtSeq_embeds_Q T v₀ s with ⟨f, _, hfarc⟩
  let qcol : AcyclicColoring (Q_tour z) c := {
    color := fun u => col.color (f u)
    acyclic := fun k x y w hx hy hw hxy hyw => by
      rw [← hfarc] at hxy hyw ⊢
      exact col.acyclic k (f x) (f y) (f w) hx hy hw hxy hyw
  }
  have hmain := Qz_chromatic_lower_bound z c qcol
  refine ⟨hmain, ?_, ?_⟩
  · intro hev
    have hbm : boundQ z = 5 * 2 ^ (z / 2) := by simp [boundQ, hev]
    have hpow : 2 ^ z = 2 ^ (z / 2) * 2 ^ (z / 2) := by
      have h1 : 2 ^ z = 2 ^ (z / 2 + z / 2) := congrArg (2 ^ ·) (by omega)
      rw [h1, Nat.pow_add]
    rw [hbm, hpow] at hmain
    have hpos : 0 < 2 ^ (z / 2) := Nat.two_pow_pos (z / 2)
    have hmain' : 2 ^ (z / 2) * 2 ^ (z / 2) ≤ (5 * c) * 2 ^ (z / 2) := by
      calc 2 ^ (z / 2) * 2 ^ (z / 2) ≤ c * (5 * 2 ^ (z / 2)) := hmain
      _ = (c * 5) * 2 ^ (z / 2) := (Nat.mul_assoc c 5 _).symm
      _ = (5 * c) * 2 ^ (z / 2) := by rw [Nat.mul_comm c 5]
    exact Nat.le_of_mul_le_mul_right hmain' hpos
  · intro hodd
    have hne : z % 2 ≠ 0 := by omega
    have hbm : boundQ z = 7 * 2 ^ (z / 2) := by simp [boundQ, hne]
    have hpow : 2 ^ z = 2 ^ (z / 2 + 1) * 2 ^ (z / 2) := by
      have h1 : 2 ^ z = 2 ^ ((z / 2 + 1) + z / 2) := congrArg (2 ^ ·) (by omega)
      rw [h1, Nat.pow_add]
    rw [hbm, hpow] at hmain
    have hpos : 0 < 2 ^ (z / 2) := Nat.two_pow_pos (z / 2)
    have hmain' : 2 ^ (z / 2 + 1) * 2 ^ (z / 2) ≤ (7 * c) * 2 ^ (z / 2) := by
      calc 2 ^ (z / 2 + 1) * 2 ^ (z / 2) ≤ c * (7 * 2 ^ (z / 2)) := hmain
      _ = (c * 7) * 2 ^ (z / 2) := (Nat.mul_assoc c 7 _).symm
      _ = (7 * c) * 2 ^ (z / 2) := by rw [Nat.mul_comm c 7]
    exact Nat.le_of_mul_le_mul_right hmain' hpos

/-! ## 7. Constructive Proof of Theorem 13 of arXiv:2601.23246:
        `χ(step₀^(2k)(T)) ≤ (2^(k+1) - 1) * χ(T)` -/

def iterStep0 {V : Type} [DecidableEq V] (T : Tournament V) : (n : Nat) → Tournament (V × Vec2 n)
  | 0 => {
      arc := fun p q => T.arc p.1 q.1
      irrefl := fun p => T.irrefl p.1
      complete := fun ⟨u, u0⟩ ⟨v, v0⟩ hne => by
        cases u0; cases v0
        have huv : u ≠ v := fun h => hne (by subst h; rfl)
        exact T.complete u v huv
    }
  | n + 1 => {
      arc := fun ⟨u, (w1, b1)⟩ ⟨v, (w2, b2)⟩ =>
        (ilmtStep (iterStep0 T n) false).arc ((u, w1), b1) ((v, w2), b2)
      irrefl := fun ⟨u, (w1, b1)⟩ => (ilmtStep (iterStep0 T n) false).irrefl ((u, w1), b1)
      complete := fun ⟨u, (w1, b1)⟩ ⟨v, (w2, b2)⟩ hne => by
        have hne' : ((u, w1), b1) ≠ ((v, w2), b2) := by
          intro h; apply hne
          injection h with h1 h2; injection h1 with hu hw
          subst hu; subst hw; subst h2; rfl
        exact (ilmtStep (iterStep0 T n) false).complete _ _ hne'
    }

def diffVec : {k : Nat} → Vec2 (2 * k) → Vec2 k
  | 0, _ => ()
  | _ + 1, ((u, b0), b1) => (diffVec u, xor b0 b1)

def oddVec : {k : Nat} → Vec2 (2 * k) → Vec2 k
  | 0, _ => ()
  | _ + 1, ((u, _), b1) => (oddVec u, b1)

def vec2ToNat : {k : Nat} → Vec2 k → Nat
  | 0, _ => 0
  | _ + 1, (u, b) => 2 * vec2ToNat u + if b then 1 else 0

theorem vec2ToNat_lt {k : Nat} (u : Vec2 k) : vec2ToNat u < 2 ^ k := by
  induction k with
  | zero => simp [vec2ToNat]
  | succ k ih =>
    rcases u with ⟨u, b⟩
    have := ih u
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [vec2ToNat]
    cases b <;> simp <;> omega

theorem vec2ToNat_inj {k : Nat} (u v : Vec2 k) (h : vec2ToNat u = vec2ToNat v) : u = v := by
  induction k with
  | zero => cases u; cases v; rfl
  | succ k ih =>
    rcases u with ⟨u, bu⟩; rcases v with ⟨v, bv⟩
    change 2 * vec2ToNat u + (if bu then 1 else 0) = 2 * vec2ToNat v + (if bv then 1 else 0) at h
    have hb : bu = bv := by
      cases bu <;> cases bv <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | (exfalso; omega)
    subst hb
    have hu : vec2ToNat u = vec2ToNat v := by
      cases bu <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
    rw [ih u v hu]

theorem vecDot_zero_left {k : Nat} (a x : Vec2 k) (h : vec2ToNat a = 0) : vecDot a x = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases a with ⟨a, ba⟩; rcases x with ⟨x, bx⟩
    change 2 * vec2ToNat a + (if ba then 1 else 0) = 0 at h
    have hba : ba = false := by
      cases ba <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | (exfalso; omega)
    have ha0 : vec2ToNat a = 0 := by
      rw [hba] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    simp [vecDot, hba, ih a x ha0]

def cosetArc {V : Type} [DecidableEq V] (T : Tournament V) :
    {k : Nat} → (V × Vec2 (2 * k)) → (V × Vec2 (2 * k)) → Bool
  | 0, (u, _), (v, _) => T.arc u v
  | _ + 1, (u, ((w1, b10), b11)), (v, ((w2, b20), b21)) =>
    let flip := xor (b10 && b20) (b11 && b21)
    if (u, w1) = (v, w2) then
      if b10 = b20 then b11 && !b21
      else xor (b10 && !b20) (b11 && b21)
    else
      xor (cosetArc T (u, w1) (v, w2)) flip

theorem iterStep0_2k_arc_eq {V : Type} [DecidableEq V] (T : Tournament V) :
    ∀ {k : Nat} (p q : V × Vec2 (2 * k)),
      (iterStep0 T (2 * k)).arc p q = cosetArc T p q
  | 0, (_, _), (_, _) => rfl
  | k + 1, (u, ((w1, b10), b11)), (v, ((w2, b20), b21)) => by
    have hstep1 : (iterStep0 T (2 * (k + 1))).arc (u, ((w1, b10), b11)) (v, ((w2, b20), b21)) =
        (if (u, (w1, b10)) = (v, (w2, b20)) then b11 && !b21
         else if b11 && b21 then (iterStep0 T (2 * k + 1)).arc (v, (w2, b20)) (u, (w1, b10))
         else (iterStep0 T (2 * k + 1)).arc (u, (w1, b10)) (v, (w2, b20))) := by
      change (ilmtStep (iterStep0 T (2 * k + 1)) false).arc ((u, (w1, b10)), b11) ((v, (w2, b20)), b21) = _
      simp only [ilmtStep, Bool.not_false, Bool.and_true]; rfl
    have hstep2 : ∀ (p1 p2 : V × Vec2 (2 * k)) (c1 c2 : Bool),
        (iterStep0 T (2 * k + 1)).arc (p1.1, (p1.2, c1)) (p2.1, (p2.2, c2)) =
        (if p1 = p2 then c1 && !c2
         else if c1 && c2 then (iterStep0 T (2 * k)).arc p2 p1
         else (iterStep0 T (2 * k)).arc p1 p2) := by
      intro p1 p2 c1 c2
      change (ilmtStep (iterStep0 T (2 * k)) false).arc (p1, c1) (p2, c2) = _
      simp only [ilmtStep, Bool.not_false, Bool.and_true]
    rw [hstep1]
    simp only [cosetArc]
    by_cases h1 : (u, w1) = (v, w2)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      by_cases hb : b10 = b20
      · subst hb; simp
      · have hne2 : (u, (w1, b10)) ≠ (u, (w1, b20)) := fun h => hb (by injection h with _ hw; injection hw)
        simp only [hb, hne2, ↓reduceIte]
        rw [hstep2 (u, w1) (u, w1) b20 b10, hstep2 (u, w1) (u, w1) b10 b20]
        simp only [↓reduceIte]
        cases b10 <;> cases b20 <;> cases b11 <;> cases b21 <;> simp_all
    · have hne2 : (u, (w1, b10)) ≠ (v, (w2, b20)) := fun h => by
        apply h1; injection h with hu hw; injection hw with hw1 _; exact Prod.ext hu hw1
      have hne_rev : (v, w2) ≠ (u, w1) := fun h => h1 h.symm
      simp only [h1, hne2, ↓reduceIte]
      rw [hstep2 (v, w2) (u, w1) b20 b10, hstep2 (u, w1) (v, w2) b10 b20]
      simp only [h1, hne_rev, ↓reduceIte]
      have ih1 := iterStep0_2k_arc_eq T (u, w1) (v, w2)
      have ih2 := iterStep0_2k_arc_eq T (v, w2) (u, w1)
      have hcomp := (iterStep0 T (2 * k)).complete (u, w1) (v, w2) h1
      rw [ih1, ih2] at hcomp
      rw [ih1, ih2]
      have hcomp' : cosetArc T (u, w1) (v, w2) = !cosetArc T (v, w2) (u, w1) := by
        cases hc1 : cosetArc T (u, w1) (v, w2) <;> cases hc2 : cosetArc T (v, w2) (u, w1) <;> simp_all
      rw [hcomp']
      cases cosetArc T (v, w2) (u, w1) <;> cases b10 <;> cases b20 <;> cases b11 <;> cases b21 <;> rfl

def adjArc {V : Type} [DecidableEq V] (T : Tournament V) {k : Nat} (a : Vec2 k)
    (p q : V × Vec2 (2 * k)) : Bool :=
  xor (cosetArc T p q) (xor (vecDot a (oddVec p.2)) (vecDot a (oddVec q.2)))

theorem adjArc_irrefl {V : Type} [DecidableEq V] (T : Tournament V) {k : Nat} (a : Vec2 k)
    (p : V × Vec2 (2 * k)) : adjArc T a p p = false := by
  simp only [adjArc, ← iterStep0_2k_arc_eq, (iterStep0 T (2 * k)).irrefl]
  cases vecDot a (oddVec p.2) <;> rfl

theorem adjArc_complete {V : Type} [DecidableEq V] (T : Tournament V) {k : Nat} (a : Vec2 k)
    (p q : V × Vec2 (2 * k)) (hne : p ≠ q) : adjArc T a p q = !(adjArc T a q p) := by
  simp only [adjArc, ← iterStep0_2k_arc_eq]
  have hcomp := (iterStep0 T (2 * k)).complete p q hne
  rw [hcomp]
  cases (iterStep0 T (2 * k)).arc q p <;> cases vecDot a (oddVec p.2) <;>
    cases vecDot a (oddVec q.2) <;> rfl

theorem adjArc_transitive {V : Type} [DecidableEq V] {T : Tournament V} {c : Nat}
    (col : AcyclicColoring T c) (k : Nat) (c0 : Fin c) (a : Vec2 k) :
    ∀ x y z : V × Vec2 (2 * k),
      col.color x.1 = c0 → col.color y.1 = c0 → col.color z.1 = c0 →
      diffVec x.2 = a → diffVec y.2 = a → diffVec z.2 = a →
      adjArc T a x y = true → adjArc T a y z = true → adjArc T a x z = true := by
  induction k with
  | zero =>
    rintro ⟨u, u0⟩ ⟨v, v0⟩ ⟨w, w0⟩ hu hv hw _ _ _ huv hvw
    cases u0; cases v0; cases w0
    simp only [adjArc, cosetArc, vecDot, Bool.xor_false] at huv hvw ⊢
    exact col.acyclic c0 u v w hu hv hw huv hvw
  | succ k ih =>
    rcases a with ⟨a', at_⟩
    rintro ⟨u, ⟨⟨w1, b10⟩, b11⟩⟩ ⟨v, ⟨⟨w2, b20⟩, b21⟩⟩ ⟨z, ⟨⟨w3, b30⟩, b31⟩⟩
      hu hv hz hda1 hda2 hda3 huv hvz
    simp only [diffVec] at hda1 hda2 hda3
    injection hda1 with hd1 hb1
    injection hda2 with hd2 hb2
    injection hda3 with hd3 hb3
    have hbool_ne : ∀ (c d1 d2 a p0 p1 q0 q1 : Bool),
        xor p0 p1 = a → xor q0 q1 = a →
        xor (xor c (xor (p0 && q0) (p1 && q1)))
            (xor (xor d1 (a && p1)) (xor d2 (a && q1))) =
        xor (xor c (xor d1 d2)) a := by
      intro c d1 d2 a p0 p1 q0 q1 hp hq
      cases c <;> cases d1 <;> cases d2 <;> cases a <;> cases p0 <;> cases p1 <;> cases q0 <;> cases q1 <;>
        first | rfl | contradiction
    have hbool_eq : ∀ (d a p0 p1 q0 q1 : Bool),
        xor p0 p1 = a → xor q0 q1 = a →
        xor (if p0 = q0 then p1 && !q1 else xor (p0 && !q0) (p1 && q1))
            (xor (xor d (a && p1)) (xor d (a && q1))) = (p1 && !q1) := by
      intro d a p0 p1 q0 q1 hp hq
      cases d <;> cases a <;> cases p0 <;> cases p1 <;> cases q0 <;> cases q1 <;>
        first | rfl | contradiction
    have hstep_ne : ∀ (p q : V × Vec2 (2 * k)) (p0 p1 q0 q1 : Bool),
        p ≠ q → xor p0 p1 = at_ → xor q0 q1 = at_ →
        @adjArc V _ T (k + 1) (a', at_)
          (p.1, ((p.2, p0), p1))
          (q.1, ((q.2, q0), q1)) =
        xor (adjArc T a' p q) at_ := by
      intro ⟨pu, pw⟩ ⟨qu, qw⟩ p0 p1 q0 q1 hne hp hq
      simp only [adjArc, cosetArc, hne, ↓reduceIte, oddVec, vecDot]
      exact hbool_ne (cosetArc T (pu, pw) (qu, qw)) (vecDot a' (oddVec pw)) (vecDot a' (oddVec qw)) at_ p0 p1 q0 q1 hp hq
    have hstep_eq : ∀ (p : V × Vec2 (2 * k)) (p0 p1 q0 q1 : Bool),
        xor p0 p1 = at_ → xor q0 q1 = at_ →
        @adjArc V _ T (k + 1) (a', at_)
          (p.1, ((p.2, p0), p1))
          (p.1, ((p.2, q0), q1)) = (p1 && !q1) := by
      intro ⟨pu, pw⟩ p0 p1 q0 q1 hp hq
      simp only [adjArc, cosetArc, ↓reduceIte, oddVec, vecDot]
      exact hbool_eq (vecDot a' (oddVec pw)) at_ p0 p1 q0 q1 hp hq
    by_cases h12 : (u, w1) = (v, w2)
    · rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
      rw [hstep_eq (u, w1) b10 b11 b20 b21 hb1 hb2] at huv
      have hb21_f : b21 = false := by cases b11 <;> cases b21 <;> simp_all
      by_cases h23 : (u, w1) = (z, w3)
      · rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        rw [hstep_eq (u, w1) b20 b21 b30 b31 hb2 hb3] at hvz
        rw [hb21_f] at hvz; simp at hvz
      · rw [hstep_ne (u, w1) (z, w3) b20 b21 b30 b31 h23 hb2 hb3] at hvz
        rw [hstep_ne (u, w1) (z, w3) b10 b11 b30 b31 h23 hb1 hb3]
        exact hvz
    · rw [hstep_ne (u, w1) (v, w2) b10 b11 b20 b21 h12 hb1 hb2] at huv
      by_cases h23 : (v, w2) = (z, w3)
      · rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
        rw [hstep_ne (u, w1) (v, w2) b10 b11 b30 b31 h12 hb1 hb3]
        exact huv
      · rw [hstep_ne (v, w2) (z, w3) b20 b21 b30 b31 h23 hb2 hb3] at hvz
        cases at_
        · simp only [Bool.xor_false] at huv hvz
          have h13 := ih a' (u, w1) (v, w2) (z, w3) hu hv hz hd1 hd2 hd3 huv hvz
          have hne13 : (u, w1) ≠ (z, w3) := fun h => by
            rw [h, adjArc_irrefl] at h13; cases h13
          rw [hstep_ne (u, w1) (z, w3) b10 b11 b30 b31 hne13 hb1 hb3]
          simpa using h13
        · simp only [Bool.xor_true] at huv hvz
          have h21 : adjArc T a' (v, w2) (u, w1) = true := by
            have hc := adjArc_complete T a' (u, w1) (v, w2) h12
            cases h : adjArc T a' (v, w2) (u, w1) <;> rw [h] at hc <;> simp_all
          have h32 : adjArc T a' (z, w3) (v, w2) = true := by
            have hc := adjArc_complete T a' (v, w2) (z, w3) h23
            cases h : adjArc T a' (z, w3) (v, w2) <;> rw [h] at hc <;> simp_all
          have h31 := ih a' (z, w3) (v, w2) (u, w1) hz hv hu hd3 hd2 hd1 h32 h21
          have hne13 : (u, w1) ≠ (z, w3) := fun h => by
            rw [h, adjArc_irrefl] at h31; cases h31
          rw [hstep_ne (u, w1) (z, w3) b10 b11 b30 b31 hne13 hb1 hb3]
          have hc := adjArc_complete T a' (u, w1) (z, w3) hne13
          rw [hc, h31]; rfl

def cosetIdx {k : Nat} (a : Vec2 k) (p : Bool) : Nat :=
  if vec2ToNat a = 0 then 0 else 2 * vec2ToNat a - if p then 0 else 1

theorem cosetIdx_lt {k : Nat} (a : Vec2 k) (p : Bool) : cosetIdx a p < 2 ^ (k + 1) - 1 := by
  have hlt := vec2ToNat_lt a
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold cosetIdx
  by_cases h0 : vec2ToNat a = 0
  · simp only [h0, ↓reduceIte]; omega
  · simp only [h0, ↓reduceIte]; cases p <;> simp <;> omega

theorem cosetIdx_inj {k : Nat} (a1 a2 : Vec2 k) (p1 p2 : Bool)
    (h : cosetIdx a1 p1 = cosetIdx a2 p2) :
    a1 = a2 ∧ (vec2ToNat a1 ≠ 0 → p1 = p2) := by
  unfold cosetIdx at h
  by_cases h1 : vec2ToNat a1 = 0 <;> by_cases h2 : vec2ToNat a2 = 0
  · exact ⟨vec2ToNat_inj a1 a2 (by omega), fun hn => absurd h1 hn⟩
  · simp only [h1, h2, ↓reduceIte] at h
    cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega
  · simp only [h1, h2, ↓reduceIte] at h
    cases p1 <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega
  · simp only [h1, h2, ↓reduceIte] at h
    have ha : vec2ToNat a1 = vec2ToNat a2 := by cases p1 <;> cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega
    have hp : p1 = p2 := by cases p1 <;> cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | (exfalso; omega)
    exact ⟨vec2ToNat_inj a1 a2 ha, fun _ => hp⟩

/-- **Theorem 6 (Constructive Proof of Theorem 13 of arXiv:2601.23246)**:
For EVERY base tournament `T`, EVERY acyclic `c`-coloring of `T`, and EVERY `k : Nat`,
`iterStep0 T (2 * k)` admits an explicit acyclic coloring with `c * (2^(k + 1) - 1)` colors. -/
def ilmt_0step_upper_bound {V : Type} [DecidableEq V] {T : Tournament V} {c : Nat}
    (col : AcyclicColoring T c) (k : Nat) :
    AcyclicColoring (iterStep0 T (2 * k)) (c * (2 ^ (k + 1) - 1)) where
  color := fun p =>
    let M := 2 ^ (k + 1) - 1
    let ci := cosetIdx (diffVec p.2) (vecDot (diffVec p.2) (oddVec p.2))
    ⟨(col.color p.1).val * M + ci, by
      have h1 : (col.color p.1).val + 1 ≤ c := (col.color p.1).isLt
      have h2 : ci < M := cosetIdx_lt (diffVec p.2) _
      have h3 : ((col.color p.1).val + 1) * M ≤ c * M := Nat.mul_le_mul_right M h1
      rw [Nat.add_mul, Nat.one_mul] at h3
      change (col.color p.1).val * M + ci < c * M
      omega⟩
  acyclic := fun _ x y z hx hy hz hxy hyz => by
    have hMpos : 0 < (2 ^ (k + 1) - 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have hdiv : ∀ p q : V × Vec2 (2 * k),
        (col.color p.1).val * (2 ^ (k + 1) - 1) + cosetIdx (diffVec p.2) (vecDot (diffVec p.2) (oddVec p.2)) =
        (col.color q.1).val * (2 ^ (k + 1) - 1) + cosetIdx (diffVec q.2) (vecDot (diffVec q.2) (oddVec q.2)) →
        col.color p.1 = col.color q.1 ∧
        diffVec p.2 = diffVec q.2 ∧
        vecDot (diffVec p.2) (oddVec p.2) = vecDot (diffVec q.2) (oddVec q.2) := by
      intro p q heq
      have hp := cosetIdx_lt (diffVec p.2) (vecDot (diffVec p.2) (oddVec p.2))
      have hq := cosetIdx_lt (diffVec q.2) (vecDot (diffVec q.2) (oddVec q.2))
      have hcol_val : (col.color p.1).val = (col.color q.1).val := by
        have h1 : (cosetIdx (diffVec p.2) (vecDot (diffVec p.2) (oddVec p.2)) + (col.color p.1).val * (2 ^ (k + 1) - 1)) / (2 ^ (k + 1) - 1) =
            (col.color p.1).val := by
          rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hp, Nat.zero_add]
        have h2 : (cosetIdx (diffVec q.2) (vecDot (diffVec q.2) (oddVec q.2)) + (col.color q.1).val * (2 ^ (k + 1) - 1)) / (2 ^ (k + 1) - 1) =
            (col.color q.1).val := by
          rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hq, Nat.zero_add]
        have heq' : cosetIdx (diffVec p.2) (vecDot (diffVec p.2) (oddVec p.2)) + (col.color p.1).val * (2 ^ (k + 1) - 1) =
            cosetIdx (diffVec q.2) (vecDot (diffVec q.2) (oddVec q.2)) + (col.color q.1).val * (2 ^ (k + 1) - 1) := by
          omega
        rw [← h1, ← h2, heq']
      have hci : cosetIdx (diffVec p.2) (vecDot (diffVec p.2) (oddVec p.2)) =
          cosetIdx (diffVec q.2) (vecDot (diffVec q.2) (oddVec q.2)) := by
        rw [hcol_val] at heq; omega
      rcases cosetIdx_inj _ _ _ _ hci with ⟨hd, hp_eq⟩
      refine ⟨Fin.ext hcol_val, hd, ?_⟩
      by_cases hz0 : vec2ToNat (diffVec p.2) = 0
      · rw [vecDot_zero_left _ _ hz0, vecDot_zero_left _ _ (hd ▸ hz0)]
      · exact hp_eq hz0
    have hx' := congrArg Fin.val hx
    have hy' := congrArg Fin.val hy
    have hz' := congrArg Fin.val hz
    dsimp only at hx' hy' hz'
    have hxy_eq := hdiv x y (by omega)
    have hyz_eq := hdiv y z (by omega)
    rcases hxy_eq with ⟨hc1, hd1, hdot1⟩
    rcases hyz_eq with ⟨hc2, hd2, hdot2⟩
    let a := diffVec x.2
    have hdx : diffVec x.2 = a := rfl
    have hdy : diffVec y.2 = a := hd1.symm
    have hdz : diffVec z.2 = a := (hd1.trans hd2).symm
    have hdot_y : vecDot a (oddVec y.2) = vecDot a (oddVec x.2) := by
      simpa [a, hdy] using hdot1.symm
    have hdot_z : vecDot a (oddVec z.2) = vecDot a (oddVec x.2) := by
      have : vecDot a (oddVec z.2) = vecDot a (oddVec y.2) := by simpa [a, hdy, hdz] using hdot2.symm
      exact this.trans hdot_y
    have hadj_xy : adjArc T a x y = true := by
      simp only [adjArc, hdot_y, ← iterStep0_2k_arc_eq]
      rw [hxy]; cases vecDot a (oddVec x.2) <;> rfl
    have hadj_yz : adjArc T a y z = true := by
      simp only [adjArc, hdot_y, hdot_z, ← iterStep0_2k_arc_eq]
      rw [hyz]; cases vecDot a (oddVec x.2) <;> rfl
    have hadj_xz := adjArc_transitive col k (col.color x.1) a x y z
      rfl hc1.symm (hc1.trans hc2).symm hdx hdy hdz hadj_xy hadj_yz
    simp only [adjArc, hdot_z, ← iterStep0_2k_arc_eq] at hadj_xz
    cases h : (iterStep0 T (2 * k)).arc x z <;> cases vecDot a (oddVec x.2) <;> simp_all

end ILMTChromatic
