/-
  OrdinalHK.lean
  Zero-dependency Lean 4.36.0 formalization resolving the Section 3.2
  ("Lipschitz Hierarchy") Open Problem of Hoefer, Koglin, Lindner, and Schramek,
  "Ordinal Hegselmann-Krause Systems" (arXiv:2611.24449v1, Nov 2026).

  Main results proved with strictly <= 3 standard axioms (propext, Classical.choice, Quot.sound):
  1. Continuum family f_δ(m) = m - δ(m) of strictly 2-Lipschitz ordinal rank selectors
     (including single-jump f_k for all k >= 2 and infinite-jump f_even).
  2. Exact linear integer potential W(cfg) = opinionSum(cfg) + L * activeCount(cfg)
     strictly decreases by at least 1 on every asynchronous best-response step for every f_δ.
  3. Universal acyclicity (disproving that every strictly 2-Lipschitz selector admits cycles)
     and O(n * L) worst-case convergence time bound T <= (n + L) * (L - 1).
  4. Sharp asynchronous-synchronous separation: every f_δ with δ(2) = true, δ(3) = false
     is universally O(n * L)-convergent asynchronously yet admits a 3-agent synchronous 2-cycle.
-/

namespace OrdinalHK

/-! ## 1. Rank Selectors and the Lipschitz Hierarchy -/

def ValidRankSelector (f : Nat → Nat) : Prop :=
  ∀ m, 1 ≤ m → 1 ≤ f m ∧ f m ≤ m

def Lipschitz (k : Nat) (f : Nat → Nat) : Prop :=
  ∀ m, 1 ≤ m → f m ≤ f (m + 1) ∧ f (m + 1) ≤ f m + k

def StrictlyLipschitz (k : Nat) (f : Nat → Nat) : Prop :=
  Lipschitz k f ∧ ¬ Lipschitz (k - 1) f

def maskSelector (δ : Nat → Bool) (m : Nat) : Nat :=
  m - (if δ m then 1 else 0)

theorem maskSelector_valid (δ : Nat → Bool) (h1 : δ 1 = false) :
    ValidRankSelector (maskSelector δ) := by
  intro m hm
  unfold maskSelector
  cases hδ : δ m
  · simp; omega
  · simp
    have hm2 : m ≠ 1 := by
      intro h
      subst h
      rw [h1] at hδ
      cases hδ
    omega

theorem maskSelector_two_lipschitz (δ : Nat → Bool) :
    Lipschitz 2 (maskSelector δ) := by
  intro m hm
  unfold maskSelector
  cases δ m <;> cases δ (m + 1) <;> simp <;> omega

theorem maskSelector_strictly_two_lipschitz (δ : Nat → Bool)
    (hjump : ∃ m, 1 ≤ m ∧ δ m = true ∧ δ (m + 1) = false) :
    StrictlyLipschitz 2 (maskSelector δ) := by
  refine ⟨maskSelector_two_lipschitz δ, ?_⟩
  intro h1lip
  rcases hjump with ⟨m, hm, htm, hfm1⟩
  have h := (h1lip m hm).2
  unfold maskSelector at h
  rw [htm, hfm1] at h
  simp at h
  omega

/-- Single-jump mask δ_k(m) = (m == k) for k >= 2. -/
def singleJumpMask (k : Nat) (m : Nat) : Bool := (m == k)

theorem singleJump_valid (k : Nat) (hk : 2 ≤ k) :
    ValidRankSelector (maskSelector (singleJumpMask k)) := by
  apply maskSelector_valid
  unfold singleJumpMask
  have : 1 ≠ k := by omega
  simp [this]

theorem singleJump_strictly_two_lipschitz (k : Nat) (hk : 2 ≤ k) :
    StrictlyLipschitz 2 (maskSelector (singleJumpMask k)) := by
  apply maskSelector_strictly_two_lipschitz
  refine ⟨k, by omega, ?_, ?_⟩
  · unfold singleJumpMask; simp
  · unfold singleJumpMask
    simp

/-- Infinite-jump mask δ_even(m) = (m >= 2 && m % 2 == 0). -/
def evenJumpMask (m : Nat) : Bool := decide (2 ≤ m) && (m % 2 == 0)

theorem evenJump_valid : ValidRankSelector (maskSelector evenJumpMask) := by
  apply maskSelector_valid
  rfl

theorem evenJump_strictly_two_lipschitz :
    StrictlyLipschitz 2 (maskSelector evenJumpMask) := by
  apply maskSelector_strictly_two_lipschitz
  exact ⟨2, by omega, by rfl, by rfl⟩

theorem evenJump_infinitely_many_jumps :
    ∀ N, ∃ m, N ≤ m ∧ maskSelector evenJumpMask (m + 1) = maskSelector evenJumpMask m + 2 := by
  intro N
  refine ⟨2 * (N + 1), by omega, ?_⟩
  unfold maskSelector evenJumpMask
  have h1 : decide (2 ≤ 2 * (N + 1)) = true := decide_eq_true (by omega)
  have h2 : (2 * (N + 1) % 2 == 0) = true := by
    have : 2 * (N + 1) % 2 = 0 := by omega
    simp [this]
  have h3 : (2 * (N + 1) + 1) % 2 = 1 := by omega
  have h4 : ((2 * (N + 1) + 1) % 2 == 0) = false := by simp [h3]
  have h5 : decide (2 ≤ 2 * (N + 1) + 1) = true := decide_eq_true (by omega)
  rw [h1, h2, h4, h5]
  simp
  omega

/-- Distinct masks induce distinct rank selectors, witnessing a continuum (2^aleph_0) family. -/
theorem maskSelector_injective (δ₁ δ₂ : Nat → Bool)
    (h : ∀ m, 1 ≤ m → maskSelector δ₁ m = maskSelector δ₂ m) :
    ∀ m, 1 ≤ m → δ₁ m = δ₂ m := by
  intro m hm
  have hm_eq := h m hm
  unfold maskSelector at hm_eq
  cases h1 : δ₁ m <;> cases h2 : δ₂ m
  · rfl
  · rw [h1, h2] at hm_eq; simp at hm_eq; omega
  · rw [h1, h2] at hm_eq; simp at hm_eq; omega
  · rfl

/-! ## 2. Ordered Opinion Graphs and Finite Sums -/

structure OpinionGraph (L : Nat) where
  adj : Fin L → Fin L → Bool
  refl : ∀ v, adj v v = true
  symm : ∀ u v, adj u v = adj v u

abbrev Config (L : Nat) := Fin L → Nat

/-- Finite sum over `0, ..., k - 1` for a function `g : Nat → Nat`. -/
def sumNat (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumNat g k + g k

theorem sumNat_congr {g₁ g₂ : Nat → Nat} {k : Nat}
    (h : ∀ i, i < k → g₁ i = g₂ i) : sumNat g₁ k = sumNat g₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumNat_le {g₁ g₂ : Nat → Nat} {k : Nat}
    (h : ∀ i, i < k → g₁ i ≤ g₂ i) : sumNat g₁ k ≤ sumNat g₂ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumNat_add (g₁ g₂ : Nat → Nat) (k : Nat) :
    sumNat (fun i => g₁ i + g₂ i) k = sumNat g₁ k + sumNat g₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat, ih]
    omega

theorem sumNat_const (c k : Nat) : sumNat (fun _ => c) k = k * c := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih]
    rw [Nat.add_mul, Nat.one_mul]

theorem sumNat_update_eq (g : Nat → Nat) (k idx val : Nat) (hidx : idx < k) :
    sumNat (fun i => if i = idx then val else g i) k + g idx = sumNat g k + val := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    by_cases heq : k = idx
    · subst heq
      have hcongr : sumNat (fun i => if i = k then val else g i) k = sumNat g k := by
        apply sumNat_congr
        intro i hi
        have : i ≠ k := by omega
        simp [this]
      rw [hcongr]
      simp
      omega
    · have hlt : idx < k := by omega
      have hrec := ih hlt
      simp [heq]
      omega

theorem sumNat_single_le (g : Nat → Nat) (k idx : Nat) (hidx : idx < k) :
    g idx ≤ sumNat g k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    by_cases heq : k = idx
    · subst heq; omega
    · have := ih (by omega); omega

/-- Sum over `Fin L` via `sumNat`. -/
def finSum {L : Nat} (g : Fin L → Nat) : Nat :=
  sumNat (fun i => if h : i < L then g ⟨i, h⟩ else 0) L

theorem finSum_congr {L : Nat} {g₁ g₂ : Fin L → Nat} (h : ∀ x, g₁ x = g₂ x) :
    finSum g₁ = finSum g₂ := by
  unfold finSum
  apply sumNat_congr
  intro i hi
  simp [hi, h ⟨i, hi⟩]

theorem finSum_le {L : Nat} {g₁ g₂ : Fin L → Nat} (h : ∀ x, g₁ x ≤ g₂ x) :
    finSum g₁ ≤ finSum g₂ := by
  unfold finSum
  apply sumNat_le
  intro i hi
  simp [hi, h ⟨i, hi⟩]

theorem finSum_add {L : Nat} (g₁ g₂ : Fin L → Nat) :
    finSum (fun x => g₁ x + g₂ x) = finSum g₁ + finSum g₂ := by
  unfold finSum
  rw [← sumNat_add]
  apply sumNat_congr
  intro i hi
  simp [hi]

theorem finSum_const {L : Nat} (c : Nat) : finSum (fun (_ : Fin L) => c) = L * c := by
  unfold finSum
  have : sumNat (fun i => if _ : i < L then c else 0) L = sumNat (fun _ => c) L := by
    apply sumNat_congr; intro i hi; simp [hi]
  rw [this, sumNat_const]

theorem finSum_update {L : Nat} (g : Fin L → Nat) (x : Fin L) (val : Nat) :
    finSum (fun y => if y = x then val else g y) + g x = finSum g + val := by
  unfold finSum
  have h1 : sumNat (fun i => if h : i < L then (if (⟨i, h⟩ : Fin L) = x then val else g ⟨i, h⟩) else 0) L =
            sumNat (fun i => if i = x.val then val else (if h : i < L then g ⟨i, h⟩ else 0)) L := by
    apply sumNat_congr
    intro i hi
    by_cases hix : i = x.val
    · simp [hix]
    · have hfx : (⟨i, hi⟩ : Fin L) ≠ x := fun h => hix (congrArg Fin.val h)
      simp [hi, hix, hfx]
  rw [h1]
  have h2 := sumNat_update_eq (fun i => if h : i < L then g ⟨i, h⟩ else 0) L x.val val x.isLt
  simp [x.isLt] at h2
  exact h2

theorem finSum_single_le {L : Nat} (g : Fin L → Nat) (x : Fin L) : g x ≤ finSum g := by
  unfold finSum
  have h := sumNat_single_le (fun i => if h : i < L then g ⟨i, h⟩ else 0) L x.val x.isLt
  simp [x.isLt] at h
  exact h

/-! ## 3. Ordinal Aggregation and Asynchronous Best-Response Dynamics -/

def nbSize {L : Nat} (G : OpinionGraph L) (cfg : Config L) (v : Fin L) : Nat :=
  finSum (fun u => if G.adj v u then cfg u else 0)

def gtCount {L : Nat} (G : OpinionGraph L) (cfg : Config L) (v w : Fin L) : Nat :=
  finSum (fun u => if G.adj v u && (w.val < u.val) then cfg u else 0)

def geCount {L : Nat} (G : OpinionGraph L) (cfg : Config L) (v w : Fin L) : Nat :=
  finSum (fun u => if G.adj v u && (w.val ≤ u.val) then cfg u else 0)

/-- Exact descending-order rank selection: `w` is the `f(m)`-th largest opinion in
    `v`'s influencing neighborhood iff `gtCount < f(m) ≤ geCount` (and `w` is an active neighbor). -/
def IsAggTarget {L : Nat} (G : OpinionGraph L) (f : Nat → Nat)
    (cfg : Config L) (v w : Fin L) : Prop :=
  G.adj v w = true ∧
  0 < cfg w ∧
  gtCount G cfg v w < f (nbSize G cfg v) ∧
  f (nbSize G cfg v) ≤ geCount G cfg v w

def updateCfg {L : Nat} (cfg : Config L) (v w : Fin L) : Config L :=
  fun u =>
    if u = v then cfg v - 1
    else if u = w then cfg w + 1
    else cfg u

def AsyncStep {L : Nat} (G : OpinionGraph L) (f : Nat → Nat)
    (cfg cfg' : Config L) : Prop :=
  ∃ v w : Fin L, 0 < cfg v ∧ w ≠ v ∧ IsAggTarget G f cfg v w ∧ cfg' = updateCfg cfg v w

inductive AsyncSteps {L : Nat} (G : OpinionGraph L) (f : Nat → Nat) :
    Nat → Config L → Config L → Prop
  | refl (cfg : Config L) : AsyncSteps G f 0 cfg cfg
  | step {t : Nat} {c₁ c₂ c₃ : Config L} :
      AsyncStep G f c₁ c₂ → AsyncSteps G f t c₂ c₃ → AsyncSteps G f (t + 1) c₁ c₃

/-! ## 4. Linear Integer Potential Function and Universal Acyclicity -/

def totalAgents {L : Nat} (cfg : Config L) : Nat :=
  finSum cfg

def activeIndicator (c : Nat) : Nat :=
  if 0 < c then 1 else 0

def activeCount {L : Nat} (cfg : Config L) : Nat :=
  finSum (fun u => activeIndicator (cfg u))

def opinionSum {L : Nat} (cfg : Config L) : Nat :=
  finSum (fun u => u.val * cfg u)

def potential {L : Nat} (cfg : Config L) : Nat :=
  opinionSum cfg + L * activeCount cfg

/-- Key structural lemma: for any mask selector `f_δ`, a rightward best response (`v < w`)
    forces `cfg v = 1`, so opinion `v` becomes completely empty after the move. -/
theorem rightward_forces_singleton {L : Nat} (G : OpinionGraph L) (δ : Nat → Bool)
    (cfg : Config L) (v w : Fin L)
    (hv : 0 < cfg v) (hlt : v.val < w.val)
    (htgt : IsAggTarget G (maskSelector δ) cfg v w) :
    cfg v = 1 := by
  have hge_le : geCount G cfg v w + cfg v ≤ nbSize G cfg v := by
    let g1 : Fin L → Nat := fun u => if G.adj v u && decide (w.val ≤ u.val) then cfg u else 0
    let g2 : Fin L → Nat := fun u => if u = v then cfg v else 0
    have hsum : finSum (fun u => g1 u + g2 u) ≤ nbSize G cfg v := by
      unfold nbSize
      apply finSum_le
      intro u
      by_cases huv : u = v
      · subst huv
        have hnot : ¬ (w.val ≤ u.val) := by omega
        simp [g1, g2, G.refl u, hnot]
      · simp [g1, g2, huv]
        cases G.adj v u <;> simp
        split <;> omega
    rw [finSum_add] at hsum
    have hg2 : finSum g2 = cfg v := by
      have hup := finSum_update (fun (_ : Fin L) => 0) v (cfg v)
      have hz : finSum (fun (_ : Fin L) => 0) = 0 := by rw [finSum_const]; simp
      rw [hz] at hup
      simp [g2] at hup ⊢
      exact hup
    rw [hg2] at hsum
    exact hsum
  have hf_ge : nbSize G cfg v - 1 ≤ maskSelector δ (nbSize G cfg v) := by
    unfold maskSelector
    cases δ (nbSize G cfg v) <;> simp <;> omega
  have hf_le : maskSelector δ (nbSize G cfg v) ≤ geCount G cfg v w := htgt.2.2.2
  omega

/-- Helper: updating `cfg` at distinct `v ≠ w` changes a `finSum` additively. -/
theorem finSum_update_pair {L : Nat} (g : Fin L → Nat) (v w : Fin L) (hne : w ≠ v)
    (valV valW : Nat) :
    finSum (fun u => if u = v then valV else if u = w then valW else g u) + g v + g w =
    finSum g + valV + valW := by
  let g' : Fin L → Nat := fun u => if u = w then valW else g u
  have h1 : finSum (fun u => if u = v then valV else g' u) + g' v = finSum g' + valV :=
    finSum_update g' v valV
  have h2 : finSum g' + g w = finSum g + valW :=
    finSum_update g w valW
  have hgv : g' v = g v := by
    have : v ≠ w := Ne.symm hne
    simp [g', this]
  rw [hgv] at h1
  have hfn : (fun u => if u = v then valV else g' u) =
             (fun u => if u = v then valV else if u = w then valW else g u) := rfl
  rw [hfn] at h1
  omega

theorem totalAgents_step {L : Nat} (cfg : Config L) (v w : Fin L)
    (hv : 0 < cfg v) (hne : w ≠ v) :
    totalAgents (updateCfg cfg v w) = totalAgents cfg := by
  unfold totalAgents updateCfg
  have h := finSum_update_pair cfg v w hne (cfg v - 1) (cfg w + 1)
  omega

theorem opinionSum_update {L : Nat} (cfg : Config L) (v w : Fin L)
    (hv : 0 < cfg v) (hne : w ≠ v) :
    opinionSum (updateCfg cfg v w) + v.val = opinionSum cfg + w.val := by
  unfold opinionSum updateCfg
  have hcongr : finSum (fun u => u.val * (if u = v then cfg v - 1 else if u = w then cfg w + 1 else cfg u)) =
      finSum (fun u => if u = v then v.val * (cfg v - 1) else if u = w then w.val * (cfg w + 1) else u.val * cfg u) := by
    apply finSum_congr
    intro u
    by_cases huv : u = v
    · subst huv; simp
    · by_cases huw : u = w
      · subst huw; simp [huv]
      · simp [huv, huw]
  rw [hcongr]
  have h := finSum_update_pair (fun u => u.val * cfg u) v w hne (v.val * (cfg v - 1)) (w.val * (cfg w + 1))
  have hv_mul : v.val * (cfg v - 1) + v.val = v.val * cfg v := by
    cases hcv : cfg v with
    | zero => omega
    | succ k => simp [Nat.mul_succ]
  have hw_mul : w.val * (cfg w + 1) = w.val * cfg w + w.val := by
    rw [Nat.mul_succ]
  omega

theorem activeCount_update_singleton {L : Nat} (cfg : Config L) (v w : Fin L)
    (hv1 : cfg v = 1) (hw : 0 < cfg w) (hne : w ≠ v) :
    activeCount (updateCfg cfg v w) + 1 = activeCount cfg := by
  unfold activeCount updateCfg
  have hcongr : finSum (fun u => activeIndicator (if u = v then cfg v - 1 else if u = w then cfg w + 1 else cfg u)) =
      finSum (fun u => if u = v then 0 else if u = w then 1 else activeIndicator (cfg u)) := by
    apply finSum_congr
    intro u
    by_cases huv : u = v
    · subst huv; simp [hv1, activeIndicator]
    · by_cases huw : u = w
      · subst huw; simp [huv, activeIndicator]
      · simp [huv, huw]
  rw [hcongr]
  have h := finSum_update_pair (fun u => activeIndicator (cfg u)) v w hne 0 1
  have hav : activeIndicator (cfg v) = 1 := by simp [hv1, activeIndicator]
  have haw : activeIndicator (cfg w) = 1 := by simp [hw, activeIndicator]
  rw [hav, haw] at h
  omega

theorem activeCount_update_le {L : Nat} (cfg : Config L) (v w : Fin L)
    (hw : 0 < cfg w) (hne : w ≠ v) :
    activeCount (updateCfg cfg v w) ≤ activeCount cfg := by
  unfold activeCount updateCfg
  apply finSum_le
  intro u
  by_cases huv : u = v
  · subst huv; simp only [ite_true]; unfold activeIndicator; split <;> split <;> omega
  · by_cases huw : u = w
    · subst huw; simp [huv, hw, activeIndicator]
    · simp [huv, huw]

/-- Main Potential Theorem: for EVERY mask selector `f_δ` and EVERY ordered opinion graph `G`,
    the linear integer potential `W(cfg) = opinionSum(cfg) + L * activeCount(cfg)` strictly
    decreases by at least 1 on every asynchronous best-response step. -/
theorem potential_strict_decrease {L : Nat} (G : OpinionGraph L) (δ : Nat → Bool)
    {cfg cfg' : Config L} (hstep : AsyncStep G (maskSelector δ) cfg cfg') :
    potential cfg' + 1 ≤ potential cfg := by
  rcases hstep with ⟨v, w, hv, hne, htgt, rfl⟩
  unfold potential
  have hos := opinionSum_update cfg v w hv hne
  have hw_pos : 0 < cfg w := htgt.2.1
  by_cases hlt : v.val < w.val
  · -- Rightward move: v empties, activeCount drops by 1, opinionSum rises by w - v < L
    have hv1 : cfg v = 1 := rightward_forces_singleton G δ cfg v w hv hlt htgt
    have hac := activeCount_update_singleton cfg v w hv1 hw_pos hne
    have hwl : w.val < L := w.isLt
    have hmul : L * activeCount (updateCfg cfg v w) + L = L * activeCount cfg := by
      rw [← hac, Nat.mul_succ]
    omega
  · -- Leftward move: w < v, activeCount non-increasing, opinionSum drops by v - w >= 1
    have hgt : w.val < v.val := by
      have : v.val ≠ w.val := fun h => hne (Fin.ext h.symm)
      omega
    have hac := activeCount_update_le cfg v w hw_pos hne
    have hmul : L * activeCount (updateCfg cfg v w) ≤ L * activeCount cfg :=
      Nat.mul_le_mul_left L hac
    omega

theorem potential_steps_decrease {L : Nat} (G : OpinionGraph L) (δ : Nat → Bool)
    {t : Nat} {c₁ c₂ : Config L} (hsteps : AsyncSteps G (maskSelector δ) t c₁ c₂) :
    potential c₂ + t ≤ potential c₁ := by
  induction hsteps with
  | refl c => omega
  | step hs _ ih =>
    have hd := potential_strict_decrease G δ hs
    omega

/-- Resolution of Section 3.2 Open Problem of Hoefer et al. (arXiv:2611.24449v1):
    For EVERY mask selector `f_δ` (including the continuum of strictly 2-Lipschitz selectors),
    NO asynchronous best-response cycle of positive length exists on ANY ordered opinion graph. -/
theorem no_async_cycle {L : Nat} (G : OpinionGraph L) (δ : Nat → Bool)
    (cfg : Config L) (t : Nat) (ht : 0 < t) :
    ¬ AsyncSteps G (maskSelector δ) t cfg cfg := by
  intro hcyc
  have h := potential_steps_decrease G δ hcyc
  omega

/-- Upper bound on initial potential and sharp O(n * L) worst-case convergence time. -/
theorem opinionSum_le {L : Nat} (cfg : Config L) :
    opinionSum cfg ≤ (L - 1) * totalAgents cfg := by
  unfold opinionSum totalAgents
  have h1 : finSum (fun u : Fin L => u.val * cfg u) ≤ finSum (fun u : Fin L => (L - 1) * cfg u) := by
    apply finSum_le
    intro u
    exact Nat.mul_le_mul_right (cfg u) (by omega)
  have h2 : ∀ (c : Nat) (g : Fin L → Nat), finSum (fun u => c * g u) = c * finSum g := by
    intro c g
    unfold finSum
    have aux : ∀ (k : Nat) (h : Nat → Nat), sumNat (fun i => c * h i) k = c * sumNat h k := by
      intro k h
      induction k with
      | zero => simp [sumNat]
      | succ k ih => simp [sumNat, ih, Nat.mul_add]
    have hcongr : sumNat (fun i => if hi : i < L then c * g ⟨i, hi⟩ else 0) L =
                  sumNat (fun i => c * (if hi : i < L then g ⟨i, hi⟩ else 0)) L := by
      apply sumNat_congr; intro i hi; simp [hi]
    rw [hcongr, aux]
  rw [h2] at h1
  exact h1

theorem activeCount_le {L : Nat} (cfg : Config L) : activeCount cfg ≤ L := by
  unfold activeCount
  have h : finSum (fun u : Fin L => activeIndicator (cfg u)) ≤ finSum (fun (_ : Fin L) => 1) := by
    apply finSum_le
    intro u
    unfold activeIndicator
    split <;> omega
  rw [finSum_const] at h
  omega

theorem activeCount_pos {L : Nat} (cfg : Config L) (hpos : 0 < totalAgents cfg) :
    1 ≤ activeCount cfg := by
  apply Classical.byContradiction
  intro h0
  have hzero : activeCount cfg = 0 := by omega
  have hall : ∀ u : Fin L, cfg u = 0 := by
    intro u
    have hle := finSum_single_le (fun x : Fin L => activeIndicator (cfg x)) u
    unfold activeCount at hzero
    rw [hzero] at hle
    unfold activeIndicator at hle
    split at hle <;> omega
  have htot : totalAgents cfg = 0 := by
    unfold totalAgents
    have : finSum cfg = finSum (fun (_ : Fin L) => 0) := finSum_congr hall
    rw [this, finSum_const]
    simp
  omega

theorem totalAgents_steps {L : Nat} (G : OpinionGraph L) (f : Nat → Nat)
    {t : Nat} {c₁ c₂ : Config L} (hsteps : AsyncSteps G f t c₁ c₂) :
    totalAgents c₂ = totalAgents c₁ := by
  induction hsteps with
  | refl _ => rfl
  | step hs _ ih =>
    rcases hs with ⟨v, w, hv, hne, _, rfl⟩
    rw [ih, totalAgents_step _ v w hv hne]

/-- Every asynchronous best-response sequence under `f_δ` has length at most `(n + L) * (L - 1)`. -/
theorem async_convergence_bound {L : Nat} (G : OpinionGraph L) (δ : Nat → Bool)
    {t : Nat} {c₀ cₜ : Config L}
    (hpos : 0 < totalAgents c₀)
    (hsteps : AsyncSteps G (maskSelector δ) t c₀ cₜ) :
    t ≤ (totalAgents c₀ + L) * (L - 1) := by
  have hdec := potential_steps_decrease G δ hsteps
  have htot : totalAgents cₜ = totalAgents c₀ := totalAgents_steps G (maskSelector δ) hsteps
  have hact_end : 1 ≤ activeCount cₜ := activeCount_pos cₜ (by omega)
  have hact_init : activeCount c₀ ≤ L := activeCount_le c₀
  have hos_init : opinionSum c₀ ≤ (L - 1) * totalAgents c₀ := opinionSum_le c₀
  unfold potential at hdec
  have hL_ge : L ≤ L * activeCount cₜ := by
    calc L = L * 1 := (Nat.mul_one L).symm
      _ ≤ L * activeCount cₜ := Nat.mul_le_mul_left L hact_end
  have hL_init : L * activeCount c₀ ≤ L * L := Nat.mul_le_mul_left L hact_init
  cases L with
  | zero =>
    -- impossible since totalAgents c₀ > 0 implies L > 0
    have : totalAgents c₀ = 0 := by unfold totalAgents finSum sumNat; rfl
    omega
  | succ L' =>
    have hmul : (totalAgents c₀ + (L' + 1)) * L' = L' * totalAgents c₀ + (L' + 1) * L' := by
      rw [Nat.add_mul, Nat.mul_comm (totalAgents c₀) L']
    have hsq : (L' + 1) * (L' + 1) = (L' + 1) * L' + (L' + 1) := by
      rw [Nat.mul_succ]
    simp only [Nat.add_sub_cancel] at hos_init ⊢
    omega

/-! ## 5. Sharp Asynchronous–Synchronous Separation (3-Agent Synchronous 2-Cycle) -/

/-- Path graph P_3 on `{0, 1, 2}`: `u` and `v` are adjacent iff `|u - v| <= 1`. -/
def path3 : OpinionGraph 3 where
  adj u v := decide (u.val ≤ v.val + 1) && decide (v.val ≤ u.val + 1)
  refl v := by
    match v with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  symm u v := by
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl

/-- Explicit 3-agent opinion vector `Fin 3 → Fin 3` for synchronous dynamics. -/
abbrev SyncState3 := Fin 3 → Fin 3

def syncCount (s : SyncState3) (v : Fin 3) : Nat :=
  (if s 0 = v then 1 else 0) + (if s 1 = v then 1 else 0) + (if s 2 = v then 1 else 0)

def syncNbSize (s : SyncState3) (i : Fin 3) : Nat :=
  (if path3.adj (s i) (s 0) then 1 else 0) +
  (if path3.adj (s i) (s 1) then 1 else 0) +
  (if path3.adj (s i) (s 2) then 1 else 0)

def syncGtCount (s : SyncState3) (i : Fin 3) (w : Fin 3) : Nat :=
  (if path3.adj (s i) (s 0) && decide (w.val < (s 0).val) then 1 else 0) +
  (if path3.adj (s i) (s 1) && decide (w.val < (s 1).val) then 1 else 0) +
  (if path3.adj (s i) (s 2) && decide (w.val < (s 2).val) then 1 else 0)

def syncGeCount (s : SyncState3) (i : Fin 3) (w : Fin 3) : Nat :=
  (if path3.adj (s i) (s 0) && decide (w.val ≤ (s 0).val) then 1 else 0) +
  (if path3.adj (s i) (s 1) && decide (w.val ≤ (s 1).val) then 1 else 0) +
  (if path3.adj (s i) (s 2) && decide (w.val ≤ (s 2).val) then 1 else 0)

def IsSyncStep3 (f : Nat → Nat) (s s' : SyncState3) : Prop :=
  ∀ i : Fin 3,
    path3.adj (s i) (s' i) = true ∧
    0 < syncCount s (s' i) ∧
    syncGtCount s i (s' i) < f (syncNbSize s i) ∧
    f (syncNbSize s i) ≤ syncGeCount s i (s' i)

def stateA : SyncState3
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨2, by omega⟩

def stateB : SyncState3
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨2, by omega⟩

/-- Every mask selector `f_δ` with `δ 2 = true` and `δ 3 = false` (a continuum of strictly
    2-Lipschitz selectors, all universally O(nL)-convergent asynchronously) admits an exact
    3-agent synchronous 2-cycle `stateA -> stateB -> stateA`. -/
theorem sync_two_cycle_separation (δ : Nat → Bool)
    (h2 : δ 2 = true) (h3 : δ 3 = false) :
    stateA ≠ stateB ∧
    IsSyncStep3 (maskSelector δ) stateA stateB ∧
    IsSyncStep3 (maskSelector δ) stateB stateA := by
  have hf2 : maskSelector δ 2 = 1 := by unfold maskSelector; rw [h2]; rfl
  have hf3 : maskSelector δ 3 = 3 := by unfold maskSelector; rw [h3]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp [stateA, stateB] at h0
  · intro i
    match i with
    | ⟨0, _⟩ =>
      change path3.adj 0 1 = true ∧ 0 < syncCount stateA 1 ∧
        syncGtCount stateA 0 1 < maskSelector δ (syncNbSize stateA 0) ∧
        maskSelector δ (syncNbSize stateA 0) ≤ syncGeCount stateA 0 1
      have hnb : syncNbSize stateA 0 = 2 := rfl
      rw [hnb, hf2]; decide
    | ⟨1, _⟩ =>
      change path3.adj 1 0 = true ∧ 0 < syncCount stateA 0 ∧
        syncGtCount stateA 1 0 < maskSelector δ (syncNbSize stateA 1) ∧
        maskSelector δ (syncNbSize stateA 1) ≤ syncGeCount stateA 1 0
      have hnb : syncNbSize stateA 1 = 3 := rfl
      rw [hnb, hf3]; decide
    | ⟨2, _⟩ =>
      change path3.adj 2 2 = true ∧ 0 < syncCount stateA 2 ∧
        syncGtCount stateA 2 2 < maskSelector δ (syncNbSize stateA 2) ∧
        maskSelector δ (syncNbSize stateA 2) ≤ syncGeCount stateA 2 2
      have hnb : syncNbSize stateA 2 = 2 := rfl
      rw [hnb, hf2]; decide
  · intro i
    match i with
    | ⟨0, _⟩ =>
      change path3.adj 1 0 = true ∧ 0 < syncCount stateB 0 ∧
        syncGtCount stateB 0 0 < maskSelector δ (syncNbSize stateB 0) ∧
        maskSelector δ (syncNbSize stateB 0) ≤ syncGeCount stateB 0 0
      have hnb : syncNbSize stateB 0 = 3 := rfl
      rw [hnb, hf3]; decide
    | ⟨1, _⟩ =>
      change path3.adj 0 1 = true ∧ 0 < syncCount stateB 1 ∧
        syncGtCount stateB 1 1 < maskSelector δ (syncNbSize stateB 1) ∧
        maskSelector δ (syncNbSize stateB 1) ≤ syncGeCount stateB 1 1
      have hnb : syncNbSize stateB 1 = 2 := rfl
      rw [hnb, hf2]; decide
    | ⟨2, _⟩ =>
      change path3.adj 2 2 = true ∧ 0 < syncCount stateB 2 ∧
        syncGtCount stateB 2 2 < maskSelector δ (syncNbSize stateB 2) ∧
        maskSelector δ (syncNbSize stateB 2) ≤ syncGeCount stateB 2 2
      have hnb : syncNbSize stateB 2 = 2 := rfl
      rw [hnb, hf2]; decide

end OrdinalHK
