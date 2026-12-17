/-
  ContractLattice.lean
  Zero-dependency Lean 4.36.0 resolution of AFTD #3039 / arXiv:2612.05955v1 (Sec. 4):
  Bonifacio, Juarez, and Manasero (Dec 2026), "The lattice of worker-quasi-stable
  matchings under strong substitutability for firms".

  Main results proved for arbitrary finite many-to-many matching markets with contracts
  (allowing parallel contracts between the same firm and worker), assuming workers have
  substitutable preferences and firms have strongly substitutable preferences:
    1. `firm_subst_of_strong_subst`: Strong substitutability implies substitutability.
    2. `choice_path_indep_firm`: Revealed-preference choice + substitutability implies
       Plott path independence.
    3. `geF_partial_order`: The firms' unanimous order `≥_F` is a partial order on outcomes.
    4. `empty_wqs` & `empty_le_wqs`: `∅` is the least element of `(Q_W, ≥_F)`.
    5. `joinO_wqs` & `joinO_is_lub`: The firm-wise pointwise maximum `Y ∨_F Y'` belongs to
       `Q_W` and is the exact least upper bound of `Y` and `Y'` in `(Q_W, ≥_F)`.
    6. `meetO_is_glb`: Every pair `Y, Y' ∈ Q_W` has a greatest lower bound in `(Q_W, ≥_F)`.
    7. `wqs_is_lattice`: `(Q_W, ≥_F)` is a nonempty finite lattice (resolving AFTD #3039).
    8. `tarskiF_wqs`, `tarskiF_extensive`, `tarskiF_isotone`: The Tarski operator `T_F` maps
       `Q_W` to `Q_W`, is extensive, and is isotone under `≥_F`.
    9. `tarskiF_fixed_iff_stable`: Fixed points of `T_F` in `Q_W` are precisely stable outcomes.
   10. `stable_is_nonempty_lattice`: The set of stable outcomes `(S, ≥_F)` is a nonempty
       finite lattice.

  Axioms used: strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace ContractLattice

/-! ### 0. Zero-Dependency Classical Boolean Helper -/

noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

theorem propBool_eq_true {P : Prop} : propBool P = true ↔ P := by
  unfold propBool
  exact @decide_eq_true_iff P (Classical.propDecidable P)

theorem propBool_eq_false {P : Prop} : propBool P = false ↔ ¬ P := by
  unfold propBool
  exact @decide_eq_false_iff_not P (Classical.propDecidable P)

/-! ### 1. Finite Sets of Outcomes and Basic Set Algebra -/

/-- An outcome in a contract market with `nX` contracts is a decidable subset of `Fin nX`. -/
abbrev Outcome (nX : Nat) := Fin nX → Bool

def emptyO (nX : Nat) : Outcome nX := fun _ => false

def unionO {nX : Nat} (A B : Outcome nX) : Outcome nX := fun x => A x || B x

def interO {nX : Nat} (A B : Outcome nX) : Outcome nX := fun x => A x && B x

def insertO {nX : Nat} (x : Fin nX) (A : Outcome nX) : Outcome nX :=
  fun y => decide (y = x) || A y

def subO {nX : Nat} (A B : Outcome nX) : Prop :=
  ∀ x : Fin nX, A x = true → B x = true

theorem extO {nX : Nat} {A B : Outcome nX} (h : ∀ x, A x = true ↔ B x = true) : A = B := by
  funext x
  cases hA : A x <;> cases hB : B x
  · rfl
  · exfalso; exact Bool.false_ne_true (hA ▸ (h x).mpr hB)
  · exfalso; exact Bool.false_ne_true (hB ▸ (h x).mp hA)
  · rfl

theorem subO_refl {nX : Nat} (A : Outcome nX) : subO A A := fun _ hx => hx

theorem subO_trans {nX : Nat} {A B C : Outcome nX} (h1 : subO A B) (h2 : subO B C) :
    subO A C := fun x hx => h2 x (h1 x hx)

theorem subO_antisymm {nX : Nat} {A B : Outcome nX} (h1 : subO A B) (h2 : subO B A) :
    A = B := extO fun x => ⟨h1 x, h2 x⟩

theorem subO_empty {nX : Nat} (A : Outcome nX) : subO (emptyO nX) A := by
  intro x hx; cases hx

theorem mem_unionO {nX : Nat} {A B : Outcome nX} {x : Fin nX} :
    unionO A B x = true ↔ A x = true ∨ B x = true := by
  simp [unionO]

theorem mem_insertO {nX : Nat} {A : Outcome nX} {x y : Fin nX} :
    insertO x A y = true ↔ y = x ∨ A y = true := by
  simp [insertO]

theorem subO_union_left {nX : Nat} (A B : Outcome nX) : subO A (unionO A B) := by
  intro x hx; exact mem_unionO.mpr (Or.inl hx)

theorem subO_union_right {nX : Nat} (A B : Outcome nX) : subO B (unionO A B) := by
  intro x hx; exact mem_unionO.mpr (Or.inr hx)

theorem unionO_sub {nX : Nat} {A B C : Outcome nX} (hA : subO A C) (hB : subO B C) :
    subO (unionO A B) C := by
  intro x hx
  rcases mem_unionO.mp hx with h | h
  · exact hA x h
  · exact hB x h

theorem insertO_self {nX : Nat} {A : Outcome nX} {x : Fin nX} (hx : A x = true) :
    insertO x A = A := by
  apply extO
  intro y
  rw [mem_insertO]
  constructor
  · rintro (rfl | h)
    · exact hx
    · exact h
  · exact Or.inr

/-! ### 2. Explicit Enumeration of All Outcomes on `Fin nX` -/

/-- Complete list of all `2^n` functions `Fin n → Bool`. -/
def allOutcomes : (n : Nat) → List (Outcome n)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    let rest := allOutcomes n
    rest.map (fun f i => Fin.cases false f i) ++
    rest.map (fun f i => Fin.cases true f i)

theorem mem_allOutcomes : ∀ {n : Nat} (Y : Outcome n), Y ∈ allOutcomes n
  | 0, Y => by
    simp only [allOutcomes, List.mem_singleton]
    funext i; exact i.elim0
  | n + 1, Y => by
    let Y' : Outcome n := fun i => Y i.succ
    have hY' : Y' ∈ allOutcomes n := mem_allOutcomes Y'
    simp only [allOutcomes, List.mem_append, List.mem_map]
    cases h0 : Y ⟨0, Nat.zero_lt_succ n⟩
    · left
      refine ⟨Y', hY', ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h0.symm
      · intro j; rfl
    · right
      refine ⟨Y', hY', ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h0.symm
      · intro j; rfl

/-! ### 3. Many-to-Many Matching Market with Contracts -/

/-- A finite many-to-many matching market with contracts. Multiple contracts may share
    the same `(firm, worker)` pair. -/
structure ContractMarket where
  nF : Nat
  nW : Nat
  nX : Nat
  firm : Fin nX → Fin nF
  worker : Fin nX → Fin nW
  /-- Strict preference `Pf f A B` over bundles in `X_f` (`A` strictly preferred to `B`). -/
  Pf : Fin nF → Outcome nX → Outcome nX → Prop
  Pf_irrefl : ∀ f A, ¬ Pf f A A
  Pf_trans : ∀ f A B C, Pf f A B → Pf f B C → Pf f A C
  Pf_total : ∀ f A B,
    (∀ x, A x = true → firm x = f) →
    (∀ x, B x = true → firm x = f) →
    A ≠ B → Pf f A B ∨ Pf f B A
  /-- Strict preference `Pw w A B` over bundles in `X_w`. -/
  Pw : Fin nW → Outcome nX → Outcome nX → Prop
  Pw_irrefl : ∀ w A, ¬ Pw w A A
  Pw_trans : ∀ w A B C, Pw w A B → Pw w B C → Pw w A C
  Pw_total : ∀ w A B,
    (∀ x, A x = true → worker x = w) →
    (∀ x, B x = true → worker x = w) →
    A ≠ B → Pw w A B ∨ Pw w B A
  /-- Induced choice functions `Cf f Y = max_{Pf f} {S ⊆ Y ∩ X_f}` and similarly `Cw`. -/
  Cf : Fin nF → Outcome nX → Outcome nX
  Cf_sub : ∀ f Y, subO (Cf f Y) (fun x => Y x && decide (firm x = f))
  Cf_max : ∀ f Y S, subO S (fun x => Y x && decide (firm x = f)) →
    Pf f (Cf f Y) S ∨ Cf f Y = S
  Cw : Fin nW → Outcome nX → Outcome nX
  Cw_sub : ∀ w Y, subO (Cw w Y) (fun x => Y x && decide (worker x = w))
  Cw_max : ∀ w Y S, subO S (fun x => Y x && decide (worker x = w)) →
    Pw w (Cw w Y) S ∨ Cw w Y = S
  /-- Workers' preferences are substitutable: if `x ∈ Cw w Z` and `x ∈ Y ⊆ Z`, then `x ∈ Cw w Y`. -/
  worker_subst : ∀ w Y Z, subO Y Z → ∀ x, Cw w Z x = true → Y x = true → Cw w Y x = true
  /-- Firms' preferences are strongly substitutable: if `S, S' ⊆ X_f` are individually
      rational with `S' R_f S` and `x ∈ Cf f (S' ∪ {x})`, then `x ∈ Cf f (S ∪ {x})`. -/
  firm_strong_subst : ∀ f S S',
    (∀ x, S x = true → firm x = f) →
    (∀ x, S' x = true → firm x = f) →
    Cf f S = S → Cf f S' = S' →
    (Pf f S' S ∨ S' = S) →
    ∀ x, firm x = f → Cf f (insertO x S') x = true → Cf f (insertO x S) x = true

namespace ContractMarket

variable (M : ContractMarket)

def restrictFirm (f : Fin M.nF) (Y : Outcome M.nX) : Outcome M.nX :=
  fun x => Y x && decide (M.firm x = f)

def restrictWorker (w : Fin M.nW) (Y : Outcome M.nX) : Outcome M.nX :=
  fun x => Y x && decide (M.worker x = w)

def isFirmBundle (f : Fin M.nF) (S : Outcome M.nX) : Prop :=
  ∀ x, S x = true → M.firm x = f

def isWorkerBundle (w : Fin M.nW) (S : Outcome M.nX) : Prop :=
  ∀ x, S x = true → M.worker x = w

def Rf (f : Fin M.nF) (A B : Outcome M.nX) : Prop := M.Pf f A B ∨ A = B

def Rw (w : Fin M.nW) (A B : Outcome M.nX) : Prop := M.Pw w A B ∨ A = B

theorem mem_restrictFirm {f : Fin M.nF} {Y : Outcome M.nX} {x : Fin M.nX} :
    M.restrictFirm f Y x = true ↔ Y x = true ∧ M.firm x = f := by
  simp [restrictFirm]

theorem mem_restrictWorker {w : Fin M.nW} {Y : Outcome M.nX} {x : Fin M.nX} :
    M.restrictWorker w Y x = true ↔ Y x = true ∧ M.worker x = w := by
  simp [restrictWorker]

theorem restrictFirm_isFirmBundle (f : Fin M.nF) (Y : Outcome M.nX) :
    M.isFirmBundle f (M.restrictFirm f Y) := by
  intro x hx; exact (M.mem_restrictFirm.mp hx).2

theorem restrictWorker_isWorkerBundle (w : Fin M.nW) (Y : Outcome M.nX) :
    M.isWorkerBundle w (M.restrictWorker w Y) := by
  intro x hx; exact (M.mem_restrictWorker.mp hx).2

theorem restrictFirm_eq_self {f : Fin M.nF} {S : Outcome M.nX} (hS : M.isFirmBundle f S) :
    M.restrictFirm f S = S := by
  apply extO; intro x; rw [M.mem_restrictFirm]
  exact ⟨fun h => h.1, fun h => ⟨h, hS x h⟩⟩

theorem restrictWorker_eq_self {w : Fin M.nW} {S : Outcome M.nX} (hS : M.isWorkerBundle w S) :
    M.restrictWorker w S = S := by
  apply extO; intro x; rw [M.mem_restrictWorker]
  exact ⟨fun h => h.1, fun h => ⟨h, hS x h⟩⟩

theorem Cf_isFirmBundle (f : Fin M.nF) (Y : Outcome M.nX) : M.isFirmBundle f (M.Cf f Y) := by
  intro x hx; exact (M.mem_restrictFirm.mp (M.Cf_sub f Y x hx)).2

theorem Cw_isWorkerBundle (w : Fin M.nW) (Y : Outcome M.nX) : M.isWorkerBundle w (M.Cw w Y) := by
  intro x hx; exact (M.mem_restrictWorker.mp (M.Cw_sub w Y x hx)).2

theorem Pf_asymm {f : Fin M.nF} {A B : Outcome M.nX} (h1 : M.Pf f A B) (h2 : M.Pf f B A) :
    False := M.Pf_irrefl f A (M.Pf_trans f A B A h1 h2)

theorem Rf_refl (f : Fin M.nF) (A : Outcome M.nX) : M.Rf f A A := Or.inr rfl

theorem Rf_trans {f : Fin M.nF} {A B C : Outcome M.nX}
    (h1 : M.Rf f A B) (h2 : M.Rf f B C) : M.Rf f A C := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (M.Pf_trans f A B C h1 h2)
    · exact Or.inl h1
  · exact h2

theorem Rf_antisymm {f : Fin M.nF} {A B : Outcome M.nX}
    (h1 : M.Rf f A B) (h2 : M.Rf f B A) : A = B := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact False.elim (M.Pf_asymm h1 h2)
    · exact h2.symm
  · exact h1

theorem Rf_total {f : Fin M.nF} {A B : Outcome M.nX}
    (hA : M.isFirmBundle f A) (hB : M.isFirmBundle f B) : M.Rf f A B ∨ M.Rf f B A := by
  by_cases hEq : A = B
  · exact Or.inl (Or.inr hEq)
  · rcases M.Pf_total f A B hA hB hEq with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

/-- Choice depends only on the restricted set `Y ∩ X_f`, and is uniquely determined by maximality. -/
theorem Cf_eq_of_sub_max {f : Fin M.nF} {Y S : Outcome M.nX}
    (hS : subO S (M.restrictFirm f Y))
    (hMax : ∀ T, subO T (M.restrictFirm f Y) → M.Rf f S T) : M.Cf f Y = S := by
  apply M.Rf_antisymm
  · exact M.Cf_max f Y S hS
  · exact hMax (M.Cf f Y) (M.Cf_sub f Y)

theorem Cf_restrictFirm (f : Fin M.nF) (Y : Outcome M.nX) :
    M.Cf f (M.restrictFirm f Y) = M.Cf f Y := by
  have hEq : M.restrictFirm f (M.restrictFirm f Y) = M.restrictFirm f Y :=
    M.restrictFirm_eq_self (M.restrictFirm_isFirmBundle f Y)
  apply M.Cf_eq_of_sub_max
  · rw [hEq]; exact M.Cf_sub f Y
  · intro T hT; rw [hEq] at hT; exact M.Cf_max f Y T hT

/-- Idempotence of revealed-preference firm choice: `Cf f (Cf f Y) = Cf f Y`. -/
theorem Cf_idem (f : Fin M.nF) (Y : Outcome M.nX) : M.Cf f (M.Cf f Y) = M.Cf f Y := by
  have hR : M.restrictFirm f (M.Cf f Y) = M.Cf f Y :=
    M.restrictFirm_eq_self (M.Cf_isFirmBundle f Y)
  apply M.Cf_eq_of_sub_max
  · rw [hR]; exact subO_refl _
  · intro T hT
    rw [hR] at hT
    exact M.Cf_max f Y T (subO_trans hT (M.Cf_sub f Y))

/-- WARP / IIA for firm choice: if `Cf f Z ⊆ Y ⊆ Z`, then `Cf f Y = Cf f Z`. -/
theorem Cf_warp {f : Fin M.nF} {Y Z : Outcome M.nX}
    (hYZ : subO Y Z) (hCZ : subO (M.Cf f Z) Y) : M.Cf f Y = M.Cf f Z := by
  have hSub : subO (M.Cf f Z) (M.restrictFirm f Y) := by
    intro x hx
    exact M.mem_restrictFirm.mpr ⟨hCZ x hx, M.Cf_isFirmBundle f Z x hx⟩
  apply M.Cf_eq_of_sub_max hSub
  intro T hT
  apply M.Cf_max f Z T
  intro x hx
  have hx' := M.mem_restrictFirm.mp (hT x hx)
  exact M.mem_restrictFirm.mpr ⟨hYZ x hx'.1, hx'.2⟩

theorem Cf_empty (f : Fin M.nF) : M.Cf f (emptyO M.nX) = emptyO M.nX := by
  apply subO_antisymm
  · intro x hx
    exact (M.mem_restrictFirm.mp (M.Cf_sub f (emptyO M.nX) x hx)).1
  · exact subO_empty _

theorem Cw_empty (w : Fin M.nW) : M.Cw w (emptyO M.nX) = emptyO M.nX := by
  apply subO_antisymm
  · intro x hx
    exact (M.mem_restrictWorker.mp (M.Cw_sub w (emptyO M.nX) x hx)).1
  · exact subO_empty _

/-! ### 4. Strong Substitutability Implies Substitutability and Path Independence -/

/-- Theorem 1: Strong substitutability for firms implies ordinary substitutability. -/
theorem firm_subst_of_strong_subst (f : Fin M.nF) (Y Z : Outcome M.nX) (hYZ : subO Y Z) :
    ∀ x, M.Cf f Z x = true → Y x = true → M.Cf f Y x = true := by
  intro x hxZ hxY
  have hfx : M.firm x = f := M.Cf_isFirmBundle f Z x hxZ
  have hCZ_ge_CY : M.Rf f (M.Cf f Z) (M.Cf f Y) := by
    apply M.Cf_max f Z (M.Cf f Y)
    intro y hy
    have hy' := M.mem_restrictFirm.mp (M.Cf_sub f Y y hy)
    exact M.mem_restrictFirm.mpr ⟨hYZ y hy'.1, hy'.2⟩
  have hx_in_CZ_ins : M.Cf f (insertO x (M.Cf f Z)) x = true := by
    rw [insertO_self hxZ, M.Cf_idem]
    exact hxZ
  have hx_in_CY_ins : M.Cf f (insertO x (M.Cf f Y)) x = true :=
    M.firm_strong_subst f (M.Cf f Y) (M.Cf f Z)
      (M.Cf_isFirmBundle f Y) (M.Cf_isFirmBundle f Z)
      (M.Cf_idem f Y) (M.Cf_idem f Z) hCZ_ge_CY x hfx hx_in_CZ_ins
  have hInsSub : subO (insertO x (M.Cf f Y)) Y := by
    intro y hy
    rcases mem_insertO.mp hy with rfl | hy'
    · exact hxY
    · exact (M.mem_restrictFirm.mp (M.Cf_sub f Y y hy')).1
  have hCY_sub_ins : subO (M.Cf f Y) (insertO x (M.Cf f Y)) := by
    intro y hy; exact mem_insertO.mpr (Or.inr hy)
  have hEq : M.Cf f (insertO x (M.Cf f Y)) = M.Cf f Y :=
    M.Cf_warp hInsSub hCY_sub_ins
  rw [hEq] at hx_in_CY_ins
  exact hx_in_CY_ins

/-- Theorem 2: Plott path independence for firm choice under strong substitutability:
    `Cf f (Cf f A ∪ B) = Cf f (A ∪ B)`. -/
theorem choice_path_indep_firm (f : Fin M.nF) (A B : Outcome M.nX) :
    M.Cf f (unionO (M.Cf f A) B) = M.Cf f (unionO A B) := by
  have hSub : subO (unionO (M.Cf f A) B) (unionO A B) := by
    intro x hx
    rcases mem_unionO.mp hx with h | h
    · exact mem_unionO.mpr (Or.inl (M.mem_restrictFirm.mp (M.Cf_sub f A x h)).1)
    · exact mem_unionO.mpr (Or.inr h)
  have hC_sub : subO (M.Cf f (unionO A B)) (unionO (M.Cf f A) B) := by
    intro x hx
    have hxAB := (M.mem_restrictFirm.mp (M.Cf_sub f (unionO A B) x hx)).1
    rcases mem_unionO.mp hxAB with hxA | hxB
    · exact mem_unionO.mpr (Or.inl (M.firm_subst_of_strong_subst f A (unionO A B)
        (subO_union_left A B) x hx hxA))
    · exact mem_unionO.mpr (Or.inr hxB)
  exact M.Cf_warp hSub hC_sub

/-! ### 5. Individual Rationality, Willing-Firm Sets, Worker-Quasi-Stability, and `≥_F` -/

/-- Outcome `Y` is firm-individually rational. -/
def FirmIR (Y : Outcome M.nX) : Prop :=
  ∀ f : Fin M.nF, M.Cf f (M.restrictFirm f Y) = M.restrictFirm f Y

/-- Outcome `Y` is worker-individually rational. -/
def WorkerIR (Y : Outcome M.nX) : Prop :=
  ∀ w : Fin M.nW, M.Cw w (M.restrictWorker w Y) = M.restrictWorker w Y

/-- Outcome `Y` is individually rational. -/
def IR (Y : Outcome M.nX) : Prop := M.FirmIR Y ∧ M.WorkerIR Y

/-- `Fw Y w` is the set of contracts `x ∈ X_w` that firm `x_F` is willing to sign with `w`
    given its current bundle `Y ∩ X_{x_F}`: `x ∈ Cf (x_F) ((Y ∩ X_{x_F}) ∪ {x})`. -/
def Fw (Y : Outcome M.nX) (w : Fin M.nW) : Outcome M.nX :=
  fun x =>
    decide (M.worker x = w) &&
    M.Cf (M.firm x) (insertO x (M.restrictFirm (M.firm x) Y)) x

theorem mem_Fw {Y : Outcome M.nX} {w : Fin M.nW} {x : Fin M.nX} :
    M.Fw Y w x = true ↔
      M.worker x = w ∧ M.Cf (M.firm x) (insertO x (M.restrictFirm (M.firm x) Y)) x = true := by
  simp [Fw]

/-- Worker-quasi-stability: `Y` is individually rational and for every worker `w` and
    every `T ⊆ F_w^Y`, `(Y ∩ X_w) ⊆ C_w((Y ∩ X_w) ∪ T)`. -/
def WQS (Y : Outcome M.nX) : Prop :=
  M.IR Y ∧ ∀ w : Fin M.nW, ∀ T : Outcome M.nX,
    subO T (M.Fw Y w) →
    subO (M.restrictWorker w Y) (M.Cw w (unionO (M.restrictWorker w Y) T))

/-- Firms' unanimous order: `Y ≥_F Y'` iff `(Y ∩ X_f) R_f (Y' ∩ X_f)` for every firm `f`. -/
def geF (Y Y' : Outcome M.nX) : Prop :=
  ∀ f : Fin M.nF, M.Rf f (M.restrictFirm f Y) (M.restrictFirm f Y')

theorem geF_refl (Y : Outcome M.nX) : M.geF Y Y := fun f => M.Rf_refl f _

theorem geF_trans {Y1 Y2 Y3 : Outcome M.nX} (h1 : M.geF Y1 Y2) (h2 : M.geF Y2 Y3) :
    M.geF Y1 Y3 := fun f => M.Rf_trans (h1 f) (h2 f)

theorem geF_antisymm {Y1 Y2 : Outcome M.nX} (h1 : M.geF Y1 Y2) (h2 : M.geF Y2 Y1) :
    Y1 = Y2 := by
  apply extO
  intro x
  have hEq : M.restrictFirm (M.firm x) Y1 = M.restrictFirm (M.firm x) Y2 :=
    M.Rf_antisymm (h1 (M.firm x)) (h2 (M.firm x))
  have hx := congrFun hEq x
  simp only [restrictFirm, decide_true, Bool.and_true] at hx
  rw [hx]

/-- Every contract in a firm-IR outcome `Y` belongs to `F_w^Y` for its worker `w`. -/
theorem restrictWorker_sub_Fw {Y : Outcome M.nX} (hFIR : M.FirmIR Y) (w : Fin M.nW) :
    subO (M.restrictWorker w Y) (M.Fw Y w) := by
  intro x hx
  rcases M.mem_restrictWorker.mp hx with ⟨hxY, hwx⟩
  rw [M.mem_Fw]
  refine ⟨hwx, ?_⟩
  have hxRf : M.restrictFirm (M.firm x) Y x = true :=
    M.mem_restrictFirm.mpr ⟨hxY, rfl⟩
  rw [insertO_self hxRf, hFIR (M.firm x)]
  exact hxRf

/-- Monotonicity (antitonicity) of `F_w^Y`: if `Y, Y'` are firm-IR and `Y ≥_F Y'`,
    then `F_w^Y ⊆ F_w^{Y'}` by strong substitutability of firms. -/
theorem Fw_antitone {Y Y' : Outcome M.nX} (hY : M.FirmIR Y) (hY' : M.FirmIR Y')
    (hge : M.geF Y Y') (w : Fin M.nW) : subO (M.Fw Y w) (M.Fw Y' w) := by
  intro x hx
  rcases M.mem_Fw.mp hx with ⟨hwx, hCf⟩
  rw [M.mem_Fw]
  refine ⟨hwx, ?_⟩
  exact M.firm_strong_subst (M.firm x)
    (M.restrictFirm (M.firm x) Y') (M.restrictFirm (M.firm x) Y)
    (M.restrictFirm_isFirmBundle _ _) (M.restrictFirm_isFirmBundle _ _)
    (hY' (M.firm x)) (hY (M.firm x)) (hge (M.firm x)) x rfl hCf

/-- The empty outcome `∅` is worker-quasi-stable. -/
theorem empty_wqs : M.WQS (emptyO M.nX) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f
    have hR : M.restrictFirm f (emptyO M.nX) = emptyO M.nX := by
      apply extO; intro x; simp [restrictFirm, emptyO]
    rw [hR, M.Cf_empty]
  · intro w
    have hR : M.restrictWorker w (emptyO M.nX) = emptyO M.nX := by
      apply extO; intro x; simp [restrictWorker, emptyO]
    rw [hR, M.Cw_empty]
  · intro w T _ x hx
    simp [restrictWorker, emptyO] at hx

/-- The empty outcome `∅` is the least element among all firm-IR (hence all WQS) outcomes. -/
theorem empty_le_firmIR {Y : Outcome M.nX} (hFIR : M.FirmIR Y) : M.geF Y (emptyO M.nX) := by
  intro f
  have hR : M.restrictFirm f (emptyO M.nX) = emptyO M.nX := by
    apply extO; intro x; simp [restrictFirm, emptyO]
  rw [hR, ← hFIR f]
  exact M.Cf_max f (M.restrictFirm f Y) (emptyO M.nX) (subO_empty _)

theorem empty_le_wqs {Y : Outcome M.nX} (hY : M.WQS Y) : M.geF Y (emptyO M.nX) :=
  M.empty_le_firmIR hY.1.1

/-! ### 6. Pointwise Firm-Maximum Join and Lattice Structure of `(Q_W, ≥_F)` -/

/-- For two outcomes `Y, Y'`, `joinO Y Y'` assigns each firm `f` its preferred bundle
    among `Y ∩ X_f` and `Y' ∩ X_f`. -/
noncomputable def joinO (Y Y' : Outcome M.nX) : Outcome M.nX :=
  fun x =>
    if propBool (M.Rf (M.firm x) (M.restrictFirm (M.firm x) Y) (M.restrictFirm (M.firm x) Y')) then
      Y x
    else
      Y' x

theorem restrictFirm_joinO_pos {Y Y' : Outcome M.nX} {f : Fin M.nF}
    (h : M.Rf f (M.restrictFirm f Y) (M.restrictFirm f Y')) :
    M.restrictFirm f (M.joinO Y Y') = M.restrictFirm f Y := by
  apply extO; intro x
  rw [M.mem_restrictFirm, M.mem_restrictFirm]
  constructor
  · rintro ⟨hJ, rfl⟩
    unfold joinO at hJ
    rw [propBool_eq_true.mpr h] at hJ
    exact ⟨hJ, rfl⟩
  · rintro ⟨hxY, rfl⟩
    refine ⟨?_, rfl⟩
    unfold joinO
    rw [propBool_eq_true.mpr h]
    exact hxY

theorem restrictFirm_joinO_neg {Y Y' : Outcome M.nX} {f : Fin M.nF}
    (h : ¬ M.Rf f (M.restrictFirm f Y) (M.restrictFirm f Y')) :
    M.restrictFirm f (M.joinO Y Y') = M.restrictFirm f Y' := by
  apply extO; intro x
  rw [M.mem_restrictFirm, M.mem_restrictFirm]
  constructor
  · rintro ⟨hJ, rfl⟩
    unfold joinO at hJ
    rw [propBool_eq_false.mpr h] at hJ
    exact ⟨hJ, rfl⟩
  · rintro ⟨hxY', rfl⟩
    refine ⟨?_, rfl⟩
    unfold joinO
    rw [propBool_eq_false.mpr h]
    exact hxY'

theorem joinO_mem_or {Y Y' : Outcome M.nX} {x : Fin M.nX} (hx : M.joinO Y Y' x = true) :
    Y x = true ∨ Y' x = true := by
  unfold joinO at hx
  cases h : propBool (M.Rf (M.firm x) (M.restrictFirm (M.firm x) Y) (M.restrictFirm (M.firm x) Y'))
  · rw [h] at hx; exact Or.inr hx
  · rw [h] at hx; exact Or.inl hx

theorem joinO_firmIR {Y Y' : Outcome M.nX} (hY : M.FirmIR Y) (hY' : M.FirmIR Y') :
    M.FirmIR (M.joinO Y Y') := by
  intro f
  by_cases h : M.Rf f (M.restrictFirm f Y) (M.restrictFirm f Y')
  · rw [M.restrictFirm_joinO_pos h]; exact hY f
  · rw [M.restrictFirm_joinO_neg h]; exact hY' f

theorem joinO_ge_left (Y Y' : Outcome M.nX) : M.geF (M.joinO Y Y') Y := by
  intro f
  by_cases h : M.Rf f (M.restrictFirm f Y) (M.restrictFirm f Y')
  · rw [M.restrictFirm_joinO_pos h]; exact M.Rf_refl f _
  · rw [M.restrictFirm_joinO_neg h]
    rcases M.Rf_total (M.restrictFirm_isFirmBundle f Y) (M.restrictFirm_isFirmBundle f Y') with
      h1 | h2
    · exact False.elim (h h1)
    · exact h2

theorem joinO_ge_right (Y Y' : Outcome M.nX) : M.geF (M.joinO Y Y') Y' := by
  intro f
  by_cases h : M.Rf f (M.restrictFirm f Y) (M.restrictFirm f Y')
  · rw [M.restrictFirm_joinO_pos h]; exact h
  · rw [M.restrictFirm_joinO_neg h]; exact M.Rf_refl f _

theorem joinO_le_of_ge {Y Y' Z : Outcome M.nX} (hZY : M.geF Z Y) (hZY' : M.geF Z Y') :
    M.geF Z (M.joinO Y Y') := by
  intro f
  by_cases h : M.Rf f (M.restrictFirm f Y) (M.restrictFirm f Y')
  · rw [M.restrictFirm_joinO_pos h]; exact hZY f
  · rw [M.restrictFirm_joinO_neg h]; exact hZY' f

/-- Core Theorem: If `Y, Y' ∈ Q_W`, then their pointwise firm-maximum `joinO Y Y'` is in `Q_W`. -/
theorem joinO_wqs {Y Y' : Outcome M.nX} (hY : M.WQS Y) (hY' : M.WQS Y') :
    M.WQS (M.joinO Y Y') := by
  let S := M.joinO Y Y'
  have hSFIR : M.FirmIR S := M.joinO_firmIR hY.1.1 hY'.1.1
  have hFwY : ∀ w, subO (M.Fw S w) (M.Fw Y w) :=
    fun w => M.Fw_antitone hSFIR hY.1.1 (M.joinO_ge_left Y Y') w
  have hFwY' : ∀ w, subO (M.Fw S w) (M.Fw Y' w) :=
    fun w => M.Fw_antitone hSFIR hY'.1.1 (M.joinO_ge_right Y Y') w
  have hWQS_cond : ∀ w T, subO T (M.Fw S w) →
      subO (M.restrictWorker w S) (M.Cw w (unionO (M.restrictWorker w S) T)) := by
    intro w T hT x hxS
    have hS_sub_Fw : subO (M.restrictWorker w S) (M.Fw S w) := M.restrictWorker_sub_Fw hSFIR w
    let T' := unionO (M.restrictWorker w S) T
    have hT'_sub_FwS : subO T' (M.Fw S w) := unionO_sub hS_sub_Fw hT
    rcases M.mem_restrictWorker.mp hxS with ⟨hxS_raw, hwx⟩
    rcases M.joinO_mem_or hxS_raw with hxY | hxY'
    · have hT'_sub_FwY : subO T' (M.Fw Y w) := subO_trans hT'_sub_FwS (hFwY w)
      have hx_in_C : M.Cw w (unionO (M.restrictWorker w Y) T') x = true :=
        hY.2 w T' hT'_sub_FwY x (M.mem_restrictWorker.mpr ⟨hxY, hwx⟩)
      exact M.worker_subst w T' (unionO (M.restrictWorker w Y) T')
        (subO_union_right _ _) x hx_in_C (mem_unionO.mpr (Or.inl hxS))
    · have hT'_sub_FwY' : subO T' (M.Fw Y' w) := subO_trans hT'_sub_FwS (hFwY' w)
      have hx_in_C : M.Cw w (unionO (M.restrictWorker w Y') T') x = true :=
        hY'.2 w T' hT'_sub_FwY' x (M.mem_restrictWorker.mpr ⟨hxY', hwx⟩)
      exact M.worker_subst w T' (unionO (M.restrictWorker w Y') T')
        (subO_union_right _ _) x hx_in_C (mem_unionO.mpr (Or.inl hxS))
  refine ⟨⟨hSFIR, ?_⟩, hWQS_cond⟩
  intro w
  apply subO_antisymm
  · intro x hx; exact (M.mem_restrictWorker.mp (M.Cw_sub w _ x hx)).1
  · have hEmp := hWQS_cond w (emptyO M.nX) (subO_empty _)
    have hU : unionO (M.restrictWorker w S) (emptyO M.nX) = M.restrictWorker w S := by
      apply extO; intro x; simp [unionO, emptyO]
    rw [hU] at hEmp
    exact hEmp

/-- `joinO Y Y'` is the exact least upper bound (join) of `Y` and `Y'` in `(Q_W, ≥_F)`. -/
theorem joinO_is_lub {Y Y' : Outcome M.nX} (hY : M.WQS Y) (hY' : M.WQS Y') :
    M.WQS (M.joinO Y Y') ∧
    M.geF (M.joinO Y Y') Y ∧
    M.geF (M.joinO Y Y') Y' ∧
    ∀ Z, M.WQS Z → M.geF Z Y → M.geF Z Y' → M.geF Z (M.joinO Y Y') :=
  ⟨M.joinO_wqs hY hY', M.joinO_ge_left Y Y', M.joinO_ge_right Y Y',
    fun _ _ h1 h2 => M.joinO_le_of_ge h1 h2⟩

/-! ### 7. Finite Join-Fold Construction of Meets and Complete Lattice Theorem (AFTD #3039) -/

/-- Fold `joinO` over all outcomes in `L` satisfying a predicate `P`. -/
noncomputable def joinFilter (P : Outcome M.nX → Prop) : List (Outcome M.nX) → Outcome M.nX
  | [] => emptyO M.nX
  | Z :: rest =>
    if propBool (P Z) then
      M.joinO Z (joinFilter P rest)
    else
      joinFilter P rest

theorem joinFilter_wqs (P : Outcome M.nX → Prop) (hPW : ∀ Z, P Z → M.WQS Z) :
    ∀ L : List (Outcome M.nX), M.WQS (M.joinFilter P L)
  | [] => M.empty_wqs
  | Z :: rest => by
    simp only [joinFilter]
    cases h : propBool (P Z)
    · exact joinFilter_wqs P hPW rest
    · exact M.joinO_wqs (hPW Z (propBool_eq_true.mp h)) (joinFilter_wqs P hPW rest)

theorem joinFilter_ge_mem (P : Outcome M.nX → Prop) :
    ∀ (L : List (Outcome M.nX)) {Z : Outcome M.nX}, Z ∈ L → P Z → M.geF (M.joinFilter P L) Z
  | [], _, hMem, _ => nomatch hMem
  | A :: rest, Z, hMem, hPZ => by
    simp only [joinFilter]
    rcases List.mem_cons.mp hMem with rfl | hRest
    · rw [propBool_eq_true.mpr hPZ]
      exact M.joinO_ge_left Z _
    · cases h : propBool (P A)
      · exact joinFilter_ge_mem P rest hRest hPZ
      · exact M.geF_trans (M.joinO_ge_right A _) (joinFilter_ge_mem P rest hRest hPZ)

theorem joinFilter_le_ub (P : Outcome M.nX → Prop) {U : Outcome M.nX} (hUFIR : M.FirmIR U)
    (hUB : ∀ Z, P Z → M.geF U Z) :
    ∀ L : List (Outcome M.nX), M.geF U (M.joinFilter P L)
  | [] => M.empty_le_firmIR hUFIR
  | Z :: rest => by
    simp only [joinFilter]
    cases h : propBool (P Z)
    · exact joinFilter_le_ub P hUFIR hUB rest
    · exact M.joinO_le_of_ge (hUB Z (propBool_eq_true.mp h)) (joinFilter_le_ub P hUFIR hUB rest)

/-- Meet of `Y` and `Y'` in `(Q_W, ≥_F)`: join of all common lower bounds in `Q_W`. -/
noncomputable def meetO (Y Y' : Outcome M.nX) : Outcome M.nX :=
  M.joinFilter (fun Z => M.WQS Z ∧ M.geF Y Z ∧ M.geF Y' Z) (allOutcomes M.nX)

theorem meetO_is_glb {Y Y' : Outcome M.nX} (hY : M.WQS Y) (hY' : M.WQS Y') :
    M.WQS (M.meetO Y Y') ∧
    M.geF Y (M.meetO Y Y') ∧
    M.geF Y' (M.meetO Y Y') ∧
    ∀ Z, M.WQS Z → M.geF Y Z → M.geF Y' Z → M.geF (M.meetO Y Y') Z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact M.joinFilter_wqs _ (fun _ h => h.1) (allOutcomes M.nX)
  · exact M.joinFilter_le_ub _ hY.1.1 (fun _ h => h.2.1) (allOutcomes M.nX)
  · exact M.joinFilter_le_ub _ hY'.1.1 (fun _ h => h.2.2) (allOutcomes M.nX)
  · intro Z hZ hYZ hY'Z
    exact M.joinFilter_ge_mem _ (allOutcomes M.nX) (mem_allOutcomes Z) ⟨hZ, hYZ, hY'Z⟩

/-- Main Theorem (Resolves AFTD #3039 / arXiv:2612.05955v1, Sec. 4):
    Under substitutable worker preferences and strongly substitutable firm preferences,
    the set of worker-quasi-stable outcomes `Q_W` forms a nonempty finite lattice under
    the firms' unanimous order `≥_F`, with least element `∅` and firm-wise maximum join. -/
theorem wqs_is_lattice :
    M.WQS (emptyO M.nX) ∧
    (∀ Y, M.WQS Y → M.geF Y (emptyO M.nX)) ∧
    (∀ Y Y', M.WQS Y → M.WQS Y' →
      ∃ J, M.WQS J ∧ M.geF J Y ∧ M.geF J Y' ∧
        ∀ Z, M.WQS Z → M.geF Z Y → M.geF Z Y' → M.geF Z J) ∧
    (∀ Y Y', M.WQS Y → M.WQS Y' →
      ∃ G, M.WQS G ∧ M.geF Y G ∧ M.geF Y' G ∧
        ∀ Z, M.WQS Z → M.geF Y Z → M.geF Y' Z → M.geF G Z) :=
  ⟨M.empty_wqs, fun _ h => M.empty_le_wqs h,
   fun Y Y' hY hY' => ⟨M.joinO Y Y', M.joinO_is_lub hY hY'⟩,
   fun Y Y' hY hY' => ⟨M.meetO Y Y', M.meetO_is_glb hY hY'⟩⟩

/-! ### 8. Tarski Re-Equilibration Operator `T_F` and Lattice of Stable Outcomes -/

/-- The pool `B_f^Y` of firm `f`'s current contracts together with contracts `x ∈ X_f`
    chosen by worker `x_W` from `F_{x_W}^Y`. -/
def Bf (Y : Outcome M.nX) (f : Fin M.nF) : Outcome M.nX :=
  fun x =>
    decide (M.firm x = f) &&
    (Y x || M.Cw (M.worker x) (M.Fw Y (M.worker x)) x)

theorem mem_Bf {Y : Outcome M.nX} {f : Fin M.nF} {x : Fin M.nX} :
    M.Bf Y f x = true ↔
      M.firm x = f ∧ (Y x = true ∨ M.Cw (M.worker x) (M.Fw Y (M.worker x)) x = true) := by
  simp [Bf]

theorem Bf_isFirmBundle (Y : Outcome M.nX) (f : Fin M.nF) : M.isFirmBundle f (M.Bf Y f) := by
  intro x hx; exact (M.mem_Bf.mp hx).1

theorem restrictFirm_sub_Bf (Y : Outcome M.nX) (f : Fin M.nF) :
    subO (M.restrictFirm f Y) (M.Bf Y f) := by
  intro x hx
  rcases M.mem_restrictFirm.mp hx with ⟨hxY, hfx⟩
  exact M.mem_Bf.mpr ⟨hfx, Or.inl hxY⟩

/-- The Tarski operator `T_F(Y) = ⋃_{f ∈ F} C_f(B_f^Y)`. -/
def tarskiF (Y : Outcome M.nX) : Outcome M.nX :=
  fun x => M.Cf (M.firm x) (M.Bf Y (M.firm x)) x

theorem restrictFirm_tarskiF (Y : Outcome M.nX) (f : Fin M.nF) :
    M.restrictFirm f (M.tarskiF Y) = M.Cf f (M.Bf Y f) := by
  apply extO; intro x
  rw [M.mem_restrictFirm]
  constructor
  · rintro ⟨hT, rfl⟩; exact hT
  · intro hC
    have hfx : M.firm x = f := M.Cf_isFirmBundle f _ x hC
    refine ⟨?_, hfx⟩
    unfold tarskiF; rw [hfx]; exact hC

theorem tarskiF_firmIR (Y : Outcome M.nX) : M.FirmIR (M.tarskiF Y) := by
  intro f
  rw [M.restrictFirm_tarskiF, M.Cf_idem]

/-- `T_F` is extensive: `T_F(Y) ≥_F Y` for every outcome `Y`. -/
theorem tarskiF_extensive (Y : Outcome M.nX) : M.geF (M.tarskiF Y) Y := by
  intro f
  rw [M.restrictFirm_tarskiF]
  apply M.Cf_max f (M.Bf Y f) (M.restrictFirm f Y)
  intro x hx
  exact M.mem_restrictFirm.mpr ⟨M.restrictFirm_sub_Bf Y f x hx, (M.mem_restrictFirm.mp hx).2⟩

/-- Every contract in `B_f^Y` (for `Y ∈ Q_W`) is chosen by its worker from `F_w^Y`. -/
theorem Bf_sub_Cw_Fw {Y : Outcome M.nX} (hY : M.WQS Y) {f : Fin M.nF} {x : Fin M.nX}
    (hx : M.Bf Y f x = true) : M.Cw (M.worker x) (M.Fw Y (M.worker x)) x = true := by
  rcases M.mem_Bf.mp hx with ⟨_, hxY | hxC⟩
  · have hSub : subO (M.restrictWorker (M.worker x) Y) (M.Fw Y (M.worker x)) :=
      M.restrictWorker_sub_Fw hY.1.1 (M.worker x)
    have hU : unionO (M.restrictWorker (M.worker x) Y) (M.Fw Y (M.worker x)) =
        M.Fw Y (M.worker x) := by
      apply extO; intro y; rw [mem_unionO]
      exact ⟨fun h => h.elim (hSub y) id, Or.inr⟩
    have hW := hY.2 (M.worker x) (M.Fw Y (M.worker x)) (subO_refl _) x
      (M.mem_restrictWorker.mpr ⟨hxY, rfl⟩)
    rw [hU] at hW
    exact hW
  · exact hxC

/-- `T_F` maps `Q_W` into `Q_W`. -/
theorem tarskiF_wqs {Y : Outcome M.nX} (hY : M.WQS Y) : M.WQS (M.tarskiF Y) := by
  let Z := M.tarskiF Y
  have hZFIR : M.FirmIR Z := M.tarskiF_firmIR Y
  have hFw_sub : ∀ w, subO (M.Fw Z w) (M.Fw Y w) :=
    fun w => M.Fw_antitone hZFIR hY.1.1 (M.tarskiF_extensive Y) w
  have hZ_sub_Cw : ∀ w, subO (M.restrictWorker w Z) (M.Cw w (M.Fw Y w)) := by
    intro w x hx
    rcases M.mem_restrictWorker.mp hx with ⟨hxZ, hwx⟩
    have hxBf : M.Bf Y (M.firm x) x = true :=
      (M.mem_restrictFirm.mp (M.Cf_sub (M.firm x) (M.Bf Y (M.firm x)) x hxZ)).1
    exact hwx ▸ M.Bf_sub_Cw_Fw hY hxBf
  have hWQS_cond : ∀ w T, subO T (M.Fw Z w) →
      subO (M.restrictWorker w Z) (M.Cw w (unionO (M.restrictWorker w Z) T)) := by
    intro w T hT x hxZ
    have hU_sub : subO (unionO (M.restrictWorker w Z) T) (M.Fw Y w) :=
      unionO_sub (subO_trans (M.restrictWorker_sub_Fw hZFIR w) (hFw_sub w))
                 (subO_trans hT (hFw_sub w))
    exact M.worker_subst w (unionO (M.restrictWorker w Z) T) (M.Fw Y w) hU_sub x
      (hZ_sub_Cw w x hxZ) (mem_unionO.mpr (Or.inl hxZ))
  refine ⟨⟨hZFIR, ?_⟩, hWQS_cond⟩
  intro w
  apply subO_antisymm
  · intro x hx; exact (M.mem_restrictWorker.mp (M.Cw_sub w _ x hx)).1
  · have hEmp := hWQS_cond w (emptyO M.nX) (subO_empty _)
    have hU : unionO (M.restrictWorker w Z) (emptyO M.nX) = M.restrictWorker w Z := by
      apply extO; intro x; simp [unionO, emptyO]
    rw [hU] at hEmp
    exact hEmp

/-- `T_F` is isotone on `(Q_W, ≥_F)`: if `Y' ≥_F Y` in `Q_W`, then `T_F(Y') ≥_F T_F(Y)`. -/
theorem tarskiF_isotone {Y Y' : Outcome M.nX} (hY : M.WQS Y) (hY' : M.WQS Y')
    (hge : M.geF Y' Y) : M.geF (M.tarskiF Y') (M.tarskiF Y) := by
  intro f
  rw [M.restrictFirm_tarskiF, M.restrictFirm_tarskiF]
  let S := M.Cf f (M.Bf Y' f)
  let S' := M.Cf f (M.Bf Y f)
  rcases M.Rf_total (M.Cf_isFirmBundle f (M.Bf Y' f)) (M.Cf_isFirmBundle f (M.Bf Y f)) with
    hOK | hBad
  · exact hOK
  · rcases hBad with hStrict | hEq
    · exfalso
      have hNotSub : ¬ subO S' (M.Bf Y' f) := by
        intro hSub
        have hSge : M.Rf f S S' := by
          apply M.Cf_max f (M.Bf Y' f) S'
          intro x hx
          exact M.mem_restrictFirm.mpr ⟨hSub x hx, M.Cf_isFirmBundle f _ x hx⟩
        have hEq' : S = S' := M.Rf_antisymm hSge (Or.inl hStrict)
        have hSelf : M.Pf f S' S' := by
          change M.Pf f S' S at hStrict
          rw [hEq'] at hStrict
          exact hStrict
        exact M.Pf_irrefl f S' hSelf
      have hEx : ∃ x, S' x = true ∧ M.Bf Y' f x = false := by
        apply Classical.byContradiction
        intro hAll
        apply hNotSub
        intro x hx
        cases hB : M.Bf Y' f x
        · exfalso; exact hAll ⟨x, hx, hB⟩
        · rfl
      rcases hEx with ⟨x, hxS', hxNotBf'⟩
      have hfx : M.firm x = f := M.Cf_isFirmBundle f _ x hxS'
      have hx_ins_S' : M.Cf f (insertO x S') x = true := by
        rw [insertO_self hxS', M.Cf_idem]; exact hxS'
      have hx_ins_S : M.Cf f (insertO x S) x = true :=
        M.firm_strong_subst f S S'
          (M.Cf_isFirmBundle f _) (M.Cf_isFirmBundle f _)
          (M.Cf_idem f _) (M.Cf_idem f _) (Or.inl hStrict) x hfx hx_ins_S'
      have hInsUnion : ∀ A : Outcome M.nX, insertO x A = unionO A (fun y => decide (y = x)) := by
        intro A; apply extO; intro y; simp [insertO, unionO, Bool.or_comm]
      have hPI : M.Cf f (insertO x S) = M.Cf f (insertO x (M.Bf Y' f)) := by
        rw [hInsUnion S, hInsUnion (M.Bf Y' f)]
        exact M.choice_path_indep_firm f (M.Bf Y' f) (fun y => decide (y = x))
      rw [hPI] at hx_ins_S
      have hSubIns : subO (insertO x (M.restrictFirm f Y')) (insertO x (M.Bf Y' f)) := by
        intro y hy
        rcases mem_insertO.mp hy with rfl | hy'
        · exact mem_insertO.mpr (Or.inl rfl)
        · exact mem_insertO.mpr (Or.inr (M.restrictFirm_sub_Bf Y' f y hy'))
      have hx_in_Fw' : M.Fw Y' (M.worker x) x = true := by
        rw [M.mem_Fw]
        refine ⟨rfl, ?_⟩
        rw [hfx]
        exact M.firm_subst_of_strong_subst f (insertO x (M.restrictFirm f Y'))
          (insertO x (M.Bf Y' f)) hSubIns x hx_ins_S (mem_insertO.mpr (Or.inl rfl))
      have hxBf : M.Bf Y f x = true := (M.mem_restrictFirm.mp (M.Cf_sub f _ x hxS')).1
      have hxCw : M.Cw (M.worker x) (M.Fw Y (M.worker x)) x = true := M.Bf_sub_Cw_Fw hY hxBf
      have hxCw' : M.Cw (M.worker x) (M.Fw Y' (M.worker x)) x = true :=
        M.worker_subst (M.worker x) (M.Fw Y' (M.worker x)) (M.Fw Y (M.worker x))
          (M.Fw_antitone hY'.1.1 hY.1.1 hge (M.worker x)) x hxCw hx_in_Fw'
      have hxInBf' : M.Bf Y' f x = true := M.mem_Bf.mpr ⟨hfx, Or.inr hxCw'⟩
      exact Bool.false_ne_true (hxNotBf' ▸ hxInBf')
    · exact Or.inr hEq.symm

/-- Stability of an outcome `Y`: `Y` is worker-quasi-stable and no worker wants to add any
    additional contract from `F_w^Y`, i.e., `C_w(F_w^Y) = Y ∩ X_w` for all `w ∈ W`. -/
def Stable (Y : Outcome M.nX) : Prop :=
  M.WQS Y ∧ ∀ w : Fin M.nW, M.Cw w (M.Fw Y w) = M.restrictWorker w Y

/-- Fixed points of `T_F` in `Q_W` are precisely the stable outcomes. -/
theorem tarskiF_fixed_iff_stable {Y : Outcome M.nX} (hY : M.WQS Y) :
    M.tarskiF Y = Y ↔ M.Stable Y := by
  constructor
  · intro hFix
    refine ⟨hY, ?_⟩
    intro w
    apply subO_antisymm
    · intro x hxCw
      have hwx : M.worker x = w := M.Cw_isWorkerBundle w _ x hxCw
      have hxFw : M.Fw Y w x = true :=
        (M.mem_restrictWorker.mp (M.Cw_sub w _ x hxCw)).1
      have hxCf_ins : M.Cf (M.firm x) (insertO x (M.restrictFirm (M.firm x) Y)) x = true :=
        (M.mem_Fw.mp hxFw).2
      have hxBf : M.Bf Y (M.firm x) x = true :=
        M.mem_Bf.mpr ⟨rfl, Or.inr (hwx.symm ▸ hxCw)⟩
      have hInsSub : subO (insertO x (M.restrictFirm (M.firm x) Y)) (M.Bf Y (M.firm x)) := by
        intro y hy
        rcases mem_insertO.mp hy with rfl | hy'
        · exact hxBf
        · exact M.restrictFirm_sub_Bf Y (M.firm x) y hy'
      have hFixF : M.Cf (M.firm x) (M.Bf Y (M.firm x)) = M.restrictFirm (M.firm x) Y := by
        rw [← M.restrictFirm_tarskiF Y (M.firm x), hFix]
      have hWarp : M.Cf (M.firm x) (insertO x (M.restrictFirm (M.firm x) Y)) =
          M.restrictFirm (M.firm x) Y := by
        have hC_sub : subO (M.Cf (M.firm x) (M.Bf Y (M.firm x)))
            (insertO x (M.restrictFirm (M.firm x) Y)) := by
          rw [hFixF]; intro y hy; exact mem_insertO.mpr (Or.inr hy)
        rw [M.Cf_warp hInsSub hC_sub, hFixF]
      rw [hWarp] at hxCf_ins
      exact M.mem_restrictWorker.mpr ⟨(M.mem_restrictFirm.mp hxCf_ins).1, hwx⟩
    · have hSub := M.restrictWorker_sub_Fw hY.1.1 w
      have hU : unionO (M.restrictWorker w Y) (M.Fw Y w) = M.Fw Y w := by
        apply extO; intro y; rw [mem_unionO]
        exact ⟨fun h => h.elim (hSub y) id, Or.inr⟩
      have hW := hY.2 w (M.Fw Y w) (subO_refl _)
      rw [hU] at hW
      exact hW
  · rintro ⟨_, hSt⟩
    apply extO; intro x
    have hBf_eq : M.Bf Y (M.firm x) = M.restrictFirm (M.firm x) Y := by
      apply extO; intro y
      rw [M.mem_Bf, M.mem_restrictFirm, hSt (M.worker y)]
      constructor
      · rintro ⟨hfy, hyY | hyRW⟩
        · exact ⟨hyY, hfy⟩
        · exact ⟨(M.mem_restrictWorker.mp hyRW).1, hfy⟩
      · rintro ⟨hyY, hfy⟩
        exact ⟨hfy, Or.inl hyY⟩
    change M.Cf (M.firm x) (M.Bf Y (M.firm x)) x = true ↔ Y x = true
    rw [hBf_eq, hY.1.1 (M.firm x), M.mem_restrictFirm]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-! ### 9. Tarski Fixed-Point Iteration: Nonempty Lattice of Stable Outcomes -/

/-- `k`-fold iteration of `T_F`. -/
def iterT : Nat → Outcome M.nX → Outcome M.nX
  | 0, Y => Y
  | k + 1, Y => M.tarskiF (iterT k Y)

theorem iterT_wqs {Y : Outcome M.nX} (hY : M.WQS Y) : ∀ k, M.WQS (M.iterT k Y)
  | 0 => hY
  | k + 1 => M.tarskiF_wqs (iterT_wqs hY k)

theorem iterT_extensive (Y : Outcome M.nX) : ∀ k, M.geF (M.iterT k Y) Y
  | 0 => M.geF_refl Y
  | k + 1 => M.geF_trans (M.tarskiF_extensive _) (iterT_extensive Y k)

theorem iterT_mono_step (Y : Outcome M.nX) : ∀ k, M.geF (M.iterT (k + 1) Y) (M.iterT k Y) :=
  fun k => M.tarskiF_extensive (M.iterT k Y)

theorem iterT_mono {Y : Outcome M.nX} : ∀ {a b}, a ≤ b → M.geF (M.iterT b Y) (M.iterT a Y) := by
  intro a b hab
  induction hab with
  | refl => exact M.geF_refl _
  | @step m _ ih => exact M.geF_trans (M.iterT_mono_step Y m) ih

theorem iterT_le_fixed {Y F : Outcome M.nX} (hY : M.WQS Y) (hF : M.WQS F)
    (hFix : M.tarskiF F = F) (hFY : M.geF F Y) : ∀ k, M.geF F (M.iterT k Y)
  | 0 => hFY
  | k + 1 => by
    have ih := iterT_le_fixed hY hF hFix hFY k
    have hIso := M.tarskiF_isotone (M.iterT_wqs hY k) hF ih
    rw [hFix] at hIso
    exact hIso

/-- Pigeonhole on a finite list: if `f : Nat → α` maps `0..L.length` into `L`,
    then two distinct indices have the same image. -/
private theorem pigeonhole_list {α : Type} :
    ∀ (L : List α) (f : Nat → α), (∀ i ≤ L.length, f i ∈ L) →
      ∃ i j, i < j ∧ j ≤ L.length ∧ f i = f j
  | [], f, h => nomatch h 0 (Nat.le_refl 0)
  | a :: rest, f, h => by
    by_cases hHit : ∃ i j, i < j ∧ j ≤ rest.length + 1 ∧ f i = a ∧ f j = a
    · rcases hHit with ⟨i, j, hij, hj, hi, hj'⟩
      exact ⟨i, j, hij, hj, hi.trans hj'.symm⟩
    · by_cases hOne : ∃ k ≤ rest.length + 1, f k = a
      · rcases hOne with ⟨k, hk, hfk⟩
        let g : Nat → α := fun i => if i < k then f i else f (i + 1)
        have hg : ∀ i ≤ rest.length, g i ∈ rest := by
          intro i hi
          dsimp only [g]
          by_cases hlt : i < k
          · simp only [hlt, ↓reduceIte]
            have hIn := h i (Nat.le_trans hi (Nat.le_succ _))
            rcases List.mem_cons.mp hIn with heq | hmem
            · exfalso; exact hHit ⟨i, k, hlt, hk, heq, hfk⟩
            · exact hmem
          · simp only [hlt, ↓reduceIte]
            have hIn := h (i + 1) (Nat.succ_le_succ hi)
            rcases List.mem_cons.mp hIn with heq | hmem
            · exfalso
              have hklt : k < i + 1 := Nat.lt_succ_of_le (Nat.le_of_not_lt hlt)
              exact hHit ⟨k, i + 1, hklt, Nat.succ_le_succ hi, hfk, heq⟩
            · exact hmem
        rcases pigeonhole_list rest g hg with ⟨i, j, hij, hj, hEq⟩
        dsimp only [g] at hEq
        by_cases hi_lt : i < k
        · simp only [hi_lt, ↓reduceIte] at hEq
          by_cases hj_lt : j < k
          · simp only [hj_lt, ↓reduceIte] at hEq
            exact ⟨i, j, hij, Nat.le_trans hj (Nat.le_succ _), hEq⟩
          · simp only [hj_lt, ↓reduceIte] at hEq
            exact ⟨i, j + 1, Nat.lt_succ_of_lt hij, Nat.succ_le_succ hj, hEq⟩
        · simp only [hi_lt, ↓reduceIte] at hEq
          have hj_not : ¬ j < k := fun hj_lt => hi_lt (Nat.lt_trans hij hj_lt)
          simp only [hj_not, ↓reduceIte] at hEq
          exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_le_succ hj, hEq⟩
      · have hg : ∀ i ≤ rest.length, f i ∈ rest := by
          intro i hi
          rcases List.mem_cons.mp (h i (Nat.le_trans hi (Nat.le_succ _))) with heq | hmem
          · exfalso; exact hOne ⟨i, Nat.le_trans hi (Nat.le_succ _), heq⟩
          · exact hmem
        rcases pigeonhole_list rest f hg with ⟨i, j, hij, hj, hEq⟩
        exact ⟨i, j, hij, Nat.le_trans hj (Nat.le_succ _), hEq⟩

/-- From any `Y ∈ Q_W`, iterating `T_F` reaches a least stable outcome above `Y`. -/
theorem exists_least_stable_above {Y : Outcome M.nX} (hY : M.WQS Y) :
    ∃ S, M.Stable S ∧ M.geF S Y ∧ ∀ Z, M.Stable Z → M.geF Z Y → M.geF Z S := by
  have hMem : ∀ i ≤ (allOutcomes M.nX).length, M.iterT i Y ∈ allOutcomes M.nX :=
    fun i _ => mem_allOutcomes _
  rcases pigeonhole_list (allOutcomes M.nX) (fun i => M.iterT i Y) hMem with
    ⟨i, j, hij, _, hEq⟩
  have hStep : M.iterT (i + 1) Y = M.iterT i Y := by
    apply M.geF_antisymm
    · exact M.iterT_mono_step Y i
    · rw [hEq]; exact M.iterT_mono hij
  have hFix : M.tarskiF (M.iterT i Y) = M.iterT i Y := hStep
  have hSt : M.Stable (M.iterT i Y) := (M.tarskiF_fixed_iff_stable (M.iterT_wqs hY i)).mp hFix
  refine ⟨M.iterT i Y, hSt, M.iterT_extensive Y i, ?_⟩
  intro Z hZ hZY
  have hZFix : M.tarskiF Z = Z := (M.tarskiF_fixed_iff_stable hZ.1).mpr hZ
  exact M.iterT_le_fixed hY hZ.1 hZFix hZY i

/-- Bonus Theorem (Tarski Lattice of Stable Outcomes with Contracts):
    The set of stable outcomes `S` is nonempty and forms a lattice under `≥_F`. -/
theorem stable_is_nonempty_lattice :
    (∃ S, M.Stable S) ∧
    (∀ Y Y', M.Stable Y → M.Stable Y' →
      ∃ J, M.Stable J ∧ M.geF J Y ∧ M.geF J Y' ∧
        ∀ Z, M.Stable Z → M.geF Z Y → M.geF Z Y' → M.geF Z J) ∧
    (∀ Y Y', M.Stable Y → M.Stable Y' →
      ∃ G, M.Stable G ∧ M.geF Y G ∧ M.geF Y' G ∧
        ∀ Z, M.Stable Z → M.geF Y Z → M.geF Y' Z → M.geF G Z) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases M.exists_least_stable_above M.empty_wqs with ⟨S, hS, _, _⟩
    exact ⟨S, hS⟩
  · intro Y Y' hY hY'
    have hJW : M.WQS (M.joinO Y Y') := M.joinO_wqs hY.1 hY'.1
    rcases M.exists_least_stable_above hJW with ⟨J, hJSt, hJge, hJmin⟩
    refine ⟨J, hJSt, M.geF_trans hJge (M.joinO_ge_left Y Y'),
            M.geF_trans hJge (M.joinO_ge_right Y Y'), ?_⟩
    intro Z hZ hZY hZY'
    exact hJmin Z hZ (M.joinO_le_of_ge hZY hZY')
  · intro Y Y' hY hY'
    let L := M.joinFilter (fun Z => M.Stable Z ∧ M.geF Y Z ∧ M.geF Y' Z) (allOutcomes M.nX)
    have hLW : M.WQS L := M.joinFilter_wqs _ (fun _ h => h.1.1) (allOutcomes M.nX)
    have hYL : M.geF Y L := M.joinFilter_le_ub _ hY.1.1.1 (fun _ h => h.2.1) (allOutcomes M.nX)
    have hY'L : M.geF Y' L := M.joinFilter_le_ub _ hY'.1.1.1 (fun _ h => h.2.2) (allOutcomes M.nX)
    rcases M.exists_least_stable_above hLW with ⟨G, hGSt, hGgeL, hGmin⟩
    refine ⟨G, hGSt, hGmin Y hY hYL, hGmin Y' hY' hY'L, ?_⟩
    intro Z hZ hYZ hY'Z
    exact M.geF_trans hGgeL (M.joinFilter_ge_mem _ (allOutcomes M.nX) (mem_allOutcomes Z) ⟨hZ, hYZ, hY'Z⟩)

end ContractMarket
end ContractLattice
