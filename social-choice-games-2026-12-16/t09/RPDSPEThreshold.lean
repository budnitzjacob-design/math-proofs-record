/-
Exact Semi-Perfect Equilibrium Threshold in the Repeated Prisoner's Dilemma
with State Costs (Resolution of the semi-perfect conjecture of Muhammad & Joseph, arXiv:2611.36033).

Zero-dependency Lean 4.36.0 formalization (standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`).

Main Theorem (`spe_threshold_exact`):
For every Prisoner's Dilemma payoff matrix (T > R > P > S, 2R > T + S)
and every positive rational per-state maintenance cost λ > 0, there exists
a semi-perfect equilibrium (SPE) of finite Moore machines yielding a payoff
profile distinct from (P, P) if and only if:
  T + S > 2P   and   λ ≤ min((T - R) / 2, (T + S) / 2 - P).
In particular, λ₃ = max(0, min((T - R) / 2, (T + S) / 2 - P)) unconditionally
for arbitrary finite machine sizes and all Prisoner's Dilemma payoffs.
-/

namespace RPDSPEThreshold

/-! ### Section 1: Exact Rational Numbers (Zero-Dependency) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def pos (a : Q) : Prop := 0 < a.num

theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hb) h1

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have ha : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have hb : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have hc : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr c.den_pos
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1
      _ = b.num * (c.den : Int) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := h2
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.le_of_mul_le_mul_right h3 hb

theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := Int.le_of_eq h

theorem lt_of_le_of_lt {a b c : Q} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le lt at *
  have ha : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have hb : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have hc : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr c.den_pos
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1
      _ = b.num * (c.den : Int) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ < c.num * (b.den : Int) * (a.den : Int) := h2
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem sub_eqv_congr {a a' b b' : Q} (ha : eqv a a') (hb : eqv b b') :
    eqv (sub a b) (sub a' b') := by
  unfold eqv sub at *
  simp only [Int.natCast_mul]
  calc (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int))
        - (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
          rw [Int.sub_mul]; congr 1 <;> ac_rfl
    _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int))
        - (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [ha, hb]
    _ = (a'.num * (b'.den : Int) - b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.sub_mul]; congr 1 <;> ac_rfl

theorem sub_le_sub_of_le_of_eqv {a b c : Q} (h : le a b) : le (sub a c) (sub b c) := by
  unfold le sub at *
  simp only [Int.natCast_mul]
  have hc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h1 : (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int))
          ≤ (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h hc
  have lhs_eq : (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((b.den : Int) * (c.den : Int))
      = (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int))
        - c.num * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    rw [Int.sub_mul]; congr 1 <;> ac_rfl
  have rhs_eq : (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int))
      = (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int))
        - c.num * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    rw [Int.sub_mul]; congr 1 <;> ac_rfl
  rw [lhs_eq, rhs_eq]; omega

end Q

/-! ### Section 2: Prisoner's Dilemma and Moore Machine Model -/

inductive Action where
  | C
  | D
  deriving DecidableEq, Repr

def Action.flip : Action → Action
  | .C => .D
  | .D => .C

structure PDParams where
  T : Int
  R : Int
  P : Int
  S : Int
  hTR : R < T
  hRP : P < R
  hPS : S < P
  h2R : T + S < 2 * R

def PDParams.u1 (g : PDParams) : Action → Action → Int
  | .C, .C => g.R
  | .C, .D => g.S
  | .D, .C => g.T
  | .D, .D => g.P

def PDParams.u2 (g : PDParams) (a1 a2 : Action) : Int := g.u1 a2 a1

theorem PDParams.u1_D_ge_P (g : PDParams) (a2 : Action) : g.P ≤ g.u1 .D a2 := by
  cases a2 <;> simp [PDParams.u1] <;> have := g.hTR; have := g.hRP; omega

theorem PDParams.u1_D_gt_C (g : PDParams) (a2 : Action) : g.u1 .C a2 < g.u1 .D a2 := by
  cases a2 <;> simp [PDParams.u1]
  · exact g.hTR
  · exact g.hPS

structure Moore (n : Nat) where
  n_pos : 0 < n
  init : Fin n
  out : Fin n → Action
  trans : Fin n → Action → Fin n

def Moore.restart {n : Nat} (M : Moore n) (q : Fin n) : Moore n :=
  { M with init := q }

def step {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (s : Fin n1 × Fin n2) : Fin n1 × Fin n2 :=
  (M1.trans s.1 (M2.out s.2), M2.trans s.2 (M1.out s.1))

def run {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (s0 : Fin n1 × Fin n2) : Nat → Fin n1 × Fin n2
  | 0 => s0
  | t + 1 => step M1 M2 (run M1 M2 s0 t)

theorem run_add {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (s0 : Fin n1 × Fin n2) (a b : Nat) :
    run M1 M2 s0 (a + b) = run M1 M2 (run M1 M2 s0 a) b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [run, ih]

theorem run_periodic {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (s0 : Fin n1 × Fin n2)
    {pre per : Nat} (hcyc : run M1 M2 s0 (pre + per) = run M1 M2 s0 pre) :
    ∀ k, run M1 M2 s0 (pre + k + per) = run M1 M2 s0 (pre + k) := by
  intro k
  induction k with
  | zero => simpa using hcyc
  | succ k ih =>
    have h1 : pre + (k + 1) + per = (pre + k + per) + 1 := by omega
    have h2 : pre + (k + 1) = (pre + k) + 1 := by omega
    rw [h1, h2, run, run, ih]

/-! ### Section 3: Pigeonhole Principle and Eventual Periodicity -/

theorem exists_repeat_fin {N : Nat} (f : Nat → Fin N) :
    ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  apply Classical.byContradiction; intro h
  have hinj : ∀ a b, a ≤ N → b ≤ N → f a = f b → a = b := by
    intro a b ha hb hab
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact h ⟨a, b, hlt, hb, hab⟩
    · exact h ⟨b, a, hgt, ha, hab.symm⟩
  have no_inj : ∀ (m : Nat) (g : Nat → Fin m),
      (∀ a b, a ≤ m → b ≤ m → g a = g b → a = b) → False := by
    intro m
    induction m with
    | zero =>
      intro g _
      exact Fin.elim0 (g 0)
    | succ m ih =>
      intro g hginj
      let lastVal : Fin (m + 1) := g (m + 1)
      let g' : Nat → Fin m := fun x =>
        let v := g x
        if hv : v.val < m then ⟨v.val, hv⟩
        else
          if hl : lastVal.val < m then ⟨lastVal.val, hl⟩
          else ⟨0, by
            have : m = 0 ∨ 0 < m := by omega
            cases this with
            | inl hm0 =>
              exfalso
              have h01 : g 0 = g 1 := Fin.ext (by omega)
              have := hginj 0 1 (by omega) (by omega) h01
              omega
            | inr hmp => exact hmp⟩
      apply ih g'
      intro a b ha hb hab
      have hne_a : g a ≠ lastVal := by
        intro heq; have := hginj a (m + 1) (by omega) (Nat.le_refl _) heq; omega
      have hne_b : g b ≠ lastVal := by
        intro heq; have := hginj b (m + 1) (by omega) (Nat.le_refl _) heq; omega
      dsimp only [g'] at hab
      split at hab
      · rename_i hva
        split at hab
        · rename_i hvb
          have hv := congrArg Fin.val hab; dsimp only at hv; exact hginj a b (by omega) (by omega) (Fin.ext hv)
        · rename_i hvb
          have hl : lastVal.val < m := by
            apply Classical.byContradiction; intro hnl; exact hne_b (Fin.ext (by omega))
          simp only [hl, ↓reduceDIte] at hab
          have hv := congrArg Fin.val hab; dsimp only at hv; exact absurd (Fin.ext hv) hne_a
      · rename_i hva
        have hl : lastVal.val < m := by
          apply Classical.byContradiction; intro hnl; exact hne_a (Fin.ext (by omega))
        simp only [hl, ↓reduceDIte] at hab
        split at hab
        · rename_i hvb
          have hv := congrArg Fin.val hab; dsimp only at hv; exact absurd (Fin.ext hv).symm hne_b
        · rename_i hvb
          exact hginj a b (by omega) (by omega) (Fin.ext (by omega))
  exact no_inj N f hinj

theorem exists_eventual_cycle {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    (s0 : Fin n1 × Fin n2) :
    ∃ pre per, 0 < per ∧ run M1 M2 s0 (pre + per) = run M1 M2 s0 pre := by
  let enc : Fin n1 × Fin n2 → Fin (n1 * n2) := fun p =>
    ⟨p.1.val * n2 + p.2.val, by
      have h1 : p.1.val + 1 ≤ n1 := p.1.isLt
      have h2 : p.2.val < n2 := p.2.isLt
      calc p.1.val * n2 + p.2.val < p.1.val * n2 + n2 := Nat.add_lt_add_left h2 _
        _ = (p.1.val + 1) * n2 := by rw [Nat.succ_mul]
        _ ≤ n1 * n2 := Nat.mul_le_mul_right n2 h1⟩
  have hrep := exists_repeat_fin (fun t => enc (run M1 M2 s0 t))
  rcases hrep with ⟨i, j, hij, _, heq⟩
  refine ⟨i, j - i, by omega, ?_⟩
  have hadd : i + (j - i) = j := by omega
  rw [hadd]
  have hval : (enc (run M1 M2 s0 i)).val = (enc (run M1 M2 s0 j)).val := congrArg Fin.val heq
  dsimp only [enc] at hval
  have hn2 : 0 < n2 := M2.n_pos
  have h1 : (run M1 M2 s0 i).1.val = (run M1 M2 s0 j).1.val := by
    have hdiv1 : ((run M1 M2 s0 i).1.val * n2 + (run M1 M2 s0 i).2.val) / n2 = (run M1 M2 s0 i).1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn2, Nat.div_eq_of_lt (run M1 M2 s0 i).2.isLt, Nat.add_zero]
    have hdiv2 : ((run M1 M2 s0 j).1.val * n2 + (run M1 M2 s0 j).2.val) / n2 = (run M1 M2 s0 j).1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn2, Nat.div_eq_of_lt (run M1 M2 s0 j).2.isLt, Nat.add_zero]
    rw [← hdiv1, hval, hdiv2]
  have h2 : (run M1 M2 s0 i).2.val = (run M1 M2 s0 j).2.val := by
    rw [h1] at hval; omega
  exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)

/-! ### Section 4: Supergame Payoffs, Utilities, NE, and SPE -/

def segSum (f : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => segSum f start k + f (start + k)

theorem segSum_add (f : Nat → Int) (start a b : Nat) :
    segSum f start (a + b) = segSum f start a + segSum f (start + a) b := by
  induction b with
  | zero => simp [segSum]
  | succ b ih =>
    rw [Nat.add_succ, segSum, segSum, ih, Int.add_assoc, Nat.add_assoc]

theorem segSum_congr {f g : Nat → Int} {s1 s2 k : Nat}
    (h : ∀ i, i < k → f (s1 + i) = g (s2 + i)) :
    segSum f s1 k = segSum g s2 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [segSum]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem segSum_shift_periodic (f : Nat → Int) {pre per : Nat}
    (hper : ∀ k, f (pre + k + per) = f (pre + k)) :
    ∀ t, segSum f (pre + t) per = segSum f pre per := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : segSum f (pre + t) (per + 1) = segSum f (pre + t) per + f (pre + t + per) := rfl
    have h2 : segSum f (pre + t) (1 + per) = segSum f (pre + t) 1 + segSum f (pre + t + 1) per :=
      segSum_add f (pre + t) 1 per
    have h3 : per + 1 = 1 + per := by omega
    rw [h3] at h1
    have h4 : segSum f (pre + t) 1 = f (pre + t) := by simp [segSum]
    rw [h4] at h2
    have h5 : f (pre + t + per) = f (pre + t) := hper t
    have h6 : pre + (t + 1) = pre + t + 1 := by omega
    rw [h6]
    omega

theorem segSum_mul_periodic (f : Nat → Int) {pre per : Nat}
    (hper : ∀ k, f (pre + k + per) = f (pre + k)) :
    ∀ m, segSum f pre (m * per) = (m : Int) * segSum f pre per := by
  intro m
  induction m with
  | zero => simp [segSum]
  | succ m ih =>
    rw [Nat.succ_mul, segSum_add, ih, segSum_shift_periodic f hper (m * per)]
    simp only [Int.natCast_add, Int.natCast_one]
    rw [Int.add_mul, Int.one_mul]

def stagePay1 (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    (s0 : Fin n1 × Fin n2) (t : Nat) : Int :=
  let st := run M1 M2 s0 t
  g.u1 (M1.out st.1) (M2.out st.2)

def stagePay2 (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    (s0 : Fin n1 × Fin n2) (t : Nat) : Int :=
  let st := run M1 M2 s0 t
  g.u2 (M1.out st.1) (M2.out st.2)

theorem stagePay1_periodic (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    (s0 : Fin n1 × Fin n2) {pre per : Nat}
    (hcyc : run M1 M2 s0 (pre + per) = run M1 M2 s0 pre) :
    ∀ k, stagePay1 g M1 M2 s0 (pre + k + per) = stagePay1 g M1 M2 s0 (pre + k) := by
  intro k; simp only [stagePay1, run_periodic M1 M2 s0 hcyc k]

theorem stagePay2_periodic (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    (s0 : Fin n1 × Fin n2) {pre per : Nat}
    (hcyc : run M1 M2 s0 (pre + per) = run M1 M2 s0 pre) :
    ∀ k, stagePay2 g M1 M2 s0 (pre + k + per) = stagePay2 g M1 M2 s0 (pre + k) := by
  intro k; simp only [stagePay2, run_periodic M1 M2 s0 hcyc k]

noncomputable def payoff1 (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) : Q :=
  let h := exists_eventual_cycle M1 M2 (M1.init, M2.init)
  let pre := Classical.choose h
  let h2 := Classical.choose_spec h
  let per := Classical.choose h2
  let h3 := Classical.choose_spec h2
  ⟨segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre per, per, h3.1⟩

noncomputable def payoff2 (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) : Q :=
  let h := exists_eventual_cycle M1 M2 (M1.init, M2.init)
  let pre := Classical.choose h
  let h2 := Classical.choose_spec h
  let per := Classical.choose h2
  let h3 := Classical.choose_spec h2
  ⟨segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre per, per, h3.1⟩

theorem cycle_avg_eqv (f : Nat → Int) {pre1 per1 pre2 per2 : Nat}
    (hp1 : 0 < per1) (hp2 : 0 < per2)
    (h1 : ∀ k, f (pre1 + k + per1) = f (pre1 + k))
    (h2 : ∀ k, f (pre2 + k + per2) = f (pre2 + k)) :
    Q.eqv ⟨segSum f pre1 per1, per1, hp1⟩ ⟨segSum f pre2 per2, per2, hp2⟩ := by
  unfold Q.eqv
  let t0 := max pre1 pre2
  have ht1 : pre1 ≤ t0 := Nat.le_max_left _ _
  have ht2 : pre2 ≤ t0 := Nat.le_max_right _ _
  have hper1' : ∀ k, f (t0 + k + per1) = f (t0 + k) := by
    intro k; have heq : t0 + k = pre1 + ((t0 - pre1) + k) := by omega
    rw [heq]; exact h1 _
  have hper2' : ∀ k, f (t0 + k + per2) = f (t0 + k) := by
    intro k; have heq : t0 + k = pre2 + ((t0 - pre2) + k) := by omega
    rw [heq]; exact h2 _
  have hs1 : segSum f t0 per1 = segSum f pre1 per1 := by
    have heq : t0 = pre1 + (t0 - pre1) := by omega
    rw [heq]; exact segSum_shift_periodic f h1 _
  have hs2 : segSum f t0 per2 = segSum f pre2 per2 := by
    have heq : t0 = pre2 + (t0 - pre2) := by omega
    rw [heq]; exact segSum_shift_periodic f h2 _
  have hm1 := segSum_mul_periodic f hper1' per2
  have hm2 := segSum_mul_periodic f hper2' per1
  rw [Nat.mul_comm per2 per1] at hm1
  rw [hs1] at hm1; rw [hs2] at hm2
  have heq : (per2 : Int) * segSum f pre1 per1 = (per1 : Int) * segSum f pre2 per2 := by
    rw [← hm1, hm2]
  rw [Int.mul_comm (segSum f pre1 per1), Int.mul_comm (segSum f pre2 per2)]
  exact heq

theorem payoff1_eqv_of_cycle (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    {pre per : Nat} (hper : 0 < per)
    (hcyc : run M1 M2 (M1.init, M2.init) (pre + per) = run M1 M2 (M1.init, M2.init) pre) :
    Q.eqv (payoff1 g M1 M2) ⟨segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre per, per, hper⟩ := by
  unfold payoff1
  have h3 := Classical.choose_spec (Classical.choose_spec (exists_eventual_cycle M1 M2 (M1.init, M2.init)))
  exact cycle_avg_eqv (stagePay1 g M1 M2 (M1.init, M2.init)) h3.1 hper
    (stagePay1_periodic g M1 M2 (M1.init, M2.init) h3.2)
    (stagePay1_periodic g M1 M2 (M1.init, M2.init) hcyc)

theorem payoff2_eqv_of_cycle (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    {pre per : Nat} (hper : 0 < per)
    (hcyc : run M1 M2 (M1.init, M2.init) (pre + per) = run M1 M2 (M1.init, M2.init) pre) :
    Q.eqv (payoff2 g M1 M2) ⟨segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre per, per, hper⟩ := by
  unfold payoff2
  have h3 := Classical.choose_spec (Classical.choose_spec (exists_eventual_cycle M1 M2 (M1.init, M2.init)))
  exact cycle_avg_eqv (stagePay2 g M1 M2 (M1.init, M2.init)) h3.1 hper
    (stagePay2_periodic g M1 M2 (M1.init, M2.init) h3.2)
    (stagePay2_periodic g M1 M2 (M1.init, M2.init) hcyc)

theorem Moore.restart_init {n : Nat} (M : Moore n) : M.restart M.init = M := by
  cases M; rfl

theorem run_restart {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    (r1 : Fin n1) (r2 : Fin n2) (s0 : Fin n1 × Fin n2) (k : Nat) :
    run (M1.restart r1) (M2.restart r2) s0 k = run M1 M2 s0 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, ih]; rfl

theorem payoff1_restart_eqv (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    (t : Nat) :
    let st := run M1 M2 (M1.init, M2.init) t
    Q.eqv (payoff1 g (M1.restart st.1) (M2.restart st.2)) (payoff1 g M1 M2) := by
  intro st
  rcases exists_eventual_cycle M1 M2 (M1.init, M2.init) with ⟨pre, per, hper, hcyc⟩
  have hcyc_t : run (M1.restart st.1) (M2.restart st.2) ((M1.restart st.1).init, (M2.restart st.2).init) (pre + per) =
      run (M1.restart st.1) (M2.restart st.2) ((M1.restart st.1).init, (M2.restart st.2).init) pre := by
    rw [run_restart, run_restart]
    simp only [Moore.restart]
    have hst : (st.1, st.2) = run M1 M2 (M1.init, M2.init) t := rfl
    rw [hst, ← run_add, ← run_add]
    have h1 : t + (pre + per) = pre + t + per := by omega
    have h2 : t + pre = pre + t := by omega
    rw [h1, h2]
    exact run_periodic M1 M2 (M1.init, M2.init) hcyc t
  have hA := payoff1_eqv_of_cycle g (M1.restart st.1) (M2.restart st.2) hper hcyc_t
  have hB := payoff1_eqv_of_cycle g M1 M2 hper hcyc
  have hsum : segSum (stagePay1 g (M1.restart st.1) (M2.restart st.2) ((M1.restart st.1).init, (M2.restart st.2).init)) pre per =
      segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre per := by
    have hshift := segSum_shift_periodic _ (stagePay1_periodic g M1 M2 (M1.init, M2.init) hcyc) t
    rw [← hshift]
    apply segSum_congr
    intro i _
    simp only [stagePay1]
    rw [run_restart]
    simp only [Moore.restart]
    have hst : (st.1, st.2) = run M1 M2 (M1.init, M2.init) t := rfl
    rw [hst, ← run_add]
    have heq : t + (pre + i) = pre + t + i := by omega
    rw [heq]
  rw [hsum] at hA
  exact Q.eqv_trans hA (Q.eqv_symm hB)

noncomputable def util1 (g : PDParams) (lam : Q) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) : Q :=
  Q.sub (payoff1 g M1 M2) (Q.mul lam (Q.ofNat n1))

noncomputable def util2 (g : PDParams) (lam : Q) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) : Q :=
  Q.sub (payoff2 g M1 M2) (Q.mul lam (Q.ofNat n2))

def IsNE (g : PDParams) (lam : Q) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) : Prop :=
  (∀ (m1 : Nat) (M1' : Moore m1), Q.le (util1 g lam M1' M2) (util1 g lam M1 M2)) ∧
  (∀ (m2 : Nat) (M2' : Moore m2), Q.le (util2 g lam M1 M2') (util2 g lam M1 M2))

def IsSPE (g : PDParams) (lam : Q) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) : Prop :=
  ∀ t : Nat,
    let st := run M1 M2 (M1.init, M2.init) t
    IsNE g lam (M1.restart st.1) (M2.restart st.2)

/-! ### Section 5: Canonical Machines (M_D, M_C, M_alt) -/

def M_D : Moore 1 where
  n_pos := by omega
  init := ⟨0, by omega⟩
  out := fun _ => .D
  trans := fun _ _ => ⟨0, by omega⟩

def M_C : Moore 1 where
  n_pos := by omega
  init := ⟨0, by omega⟩
  out := fun _ => .C
  trans := fun _ _ => ⟨0, by omega⟩

def M_alt (initState : Fin 2) : Moore 2 where
  n_pos := by omega
  init := initState
  out := fun q => if q.val = 0 then .C else .D
  trans := fun q a =>
    if q.val = 0 then ⟨1, by omega⟩
    else match a with
      | .C => ⟨0, by omega⟩
      | .D => ⟨1, by omega⟩

theorem payoff1_M_D_ge_P (g : PDParams) {n2 : Nat} (M2 : Moore n2) :
    Q.le (Q.ofInt g.P) (payoff1 g M_D M2) := by
  rcases exists_eventual_cycle M_D M2 (M_D.init, M2.init) with ⟨pre, per, hper, hcyc⟩
  have hEq := payoff1_eqv_of_cycle g M_D M2 hper hcyc
  apply Q.le_trans _ (Q.le_of_eqv (Q.eqv_symm hEq))
  unfold Q.le Q.ofInt
  simp only [Int.natCast_one, Int.mul_one]
  suffices h : (per : Int) * g.P ≤ segSum (stagePay1 g M_D M2 (M_D.init, M2.init)) pre per by
    rw [Int.mul_comm]; exact h
  clear hcyc hEq hper
  induction per with
  | zero => simp [segSum]
  | succ k ih =>
    simp only [segSum]
    have hstep : g.P ≤ stagePay1 g M_D M2 (M_D.init, M2.init) (pre + k) := by
      simp only [stagePay1, M_D]; exact g.u1_D_ge_P _
    simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; omega

theorem run_swap {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (s1 : Fin n1) (s2 : Fin n2) (t : Nat) :
    run M2 M1 (s2, s1) t = ((run M1 M2 (s1, s2) t).2, (run M1 M2 (s1, s2) t).1) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, step, ih]

theorem payoff2_eqv_payoff1_swap (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) :
    Q.eqv (payoff2 g M1 M2) (payoff1 g M2 M1) := by
  rcases exists_eventual_cycle M1 M2 (M1.init, M2.init) with ⟨pre, per, hper, hcyc⟩
  have hcyc2 : run M2 M1 (M2.init, M1.init) (pre + per) = run M2 M1 (M2.init, M1.init) pre := by
    rw [run_swap M1 M2 M1.init M2.init (pre + per), run_swap M1 M2 M1.init M2.init pre, hcyc]
  have h1 := payoff2_eqv_of_cycle g M1 M2 hper hcyc
  have h2 := payoff1_eqv_of_cycle g M2 M1 hper hcyc2
  have hsum : segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre per =
      segSum (stagePay1 g M2 M1 (M2.init, M1.init)) pre per := by
    apply segSum_congr; intro i _
    simp only [stagePay1, stagePay2, PDParams.u2, run_swap M1 M2 M1.init M2.init (pre + i)]
  rw [hsum] at h1
  exact Q.eqv_trans h1 (Q.eqv_symm h2)

theorem IsSPE.swap {g : PDParams} {lam : Q} {n1 n2 : Nat} {M1 : Moore n1} {M2 : Moore n2}
    (hspe : IsSPE g lam M1 M2) : IsSPE g lam M2 M1 := by
  intro t
  have hne := hspe t
  have hsw := run_swap M1 M2 M1.init M2.init t
  dsimp only
  rw [hsw]
  let st := run M1 M2 (M1.init, M2.init) t
  constructor
  · intro m2 M2'
    have h2 := hne.2 m2 M2'
    have hA := Q.sub_eqv_congr (payoff2_eqv_payoff1_swap g (M1.restart st.1) M2') (Q.eqv_refl (Q.mul lam (Q.ofNat m2)))
    have hB := Q.sub_eqv_congr (payoff2_eqv_payoff1_swap g (M1.restart st.1) (M2.restart st.2)) (Q.eqv_refl (Q.mul lam (Q.ofNat n2)))
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm hA)) (Q.le_trans h2 (Q.le_of_eqv hB))
  · intro m1 M1'
    have h1 := hne.1 m1 M1'
    have hA := Q.sub_eqv_congr (payoff2_eqv_payoff1_swap g (M2.restart st.2) M1') (Q.eqv_refl (Q.mul lam (Q.ofNat m1)))
    have hB := Q.sub_eqv_congr (payoff2_eqv_payoff1_swap g (M2.restart st.2) (M1.restart st.1)) (Q.eqv_refl (Q.mul lam (Q.ofNat n1)))
    exact Q.le_trans (Q.le_of_eqv hA) (Q.le_trans h1 (Q.le_of_eqv (Q.eqv_symm hB)))

theorem always_defect_is_spe (g : PDParams) (lam : Q) (hnonneg : 0 ≤ lam.num) :
    IsSPE g lam M_D M_D := by
  have hne : IsNE g lam M_D M_D := by
    have hpay : Q.eqv (payoff1 g M_D M_D) (Q.ofInt g.P) := by
      have hcyc : run M_D M_D (M_D.init, M_D.init) (0 + 1) = run M_D M_D (M_D.init, M_D.init) 0 := rfl
      simpa [segSum, stagePay1, M_D, PDParams.u1, Q.ofInt] using
        payoff1_eqv_of_cycle g M_D M_D (by omega : 0 < 1) hcyc
    have hle_P : ∀ (m : Nat) (M' : Moore m), Q.le (payoff1 g M' M_D) (Q.ofInt g.P) := by
      intro m M'
      rcases exists_eventual_cycle M' M_D (M'.init, M_D.init) with ⟨pre, per, hper, hcyc⟩
      have hEq := payoff1_eqv_of_cycle g M' M_D hper hcyc
      apply Q.le_trans (Q.le_of_eqv hEq)
      unfold Q.le Q.ofInt; simp only [Int.natCast_one, Int.mul_one]
      suffices h : segSum (stagePay1 g M' M_D (M'.init, M_D.init)) pre per ≤ (per : Int) * g.P by
        rw [Int.mul_comm] at h; exact h
      clear hcyc hEq hper
      induction per with
      | zero => simp [segSum]
      | succ k ih =>
        simp only [segSum]
        have hst : stagePay1 g M' M_D (M'.init, M_D.init) (pre + k) ≤ g.P := by
          simp only [stagePay1, M_D]
          cases M'.out _ <;> simp [PDParams.u1] <;> (have := g.hPS; omega)
        simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; omega
    have hbest : ∀ (m : Nat) (M' : Moore m), Q.le (util1 g lam M' M_D) (util1 g lam M_D M_D) := by
      intro m M'
      have h1 := Q.sub_le_sub_of_le_of_eqv (c := Q.mul lam (Q.ofNat m)) (hle_P m M')
      have h2 : Q.le (Q.sub (Q.ofInt g.P) (Q.mul lam (Q.ofNat m)))
                     (Q.sub (Q.ofInt g.P) (Q.mul lam (Q.ofNat 1))) := by
        unfold Q.le Q.sub Q.mul Q.ofInt Q.ofNat
        simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
        have hm : (1 : Int) ≤ (m : Int) := Int.ofNat_le.mpr M'.n_pos
        have hd : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
        have hlm : lam.num ≤ lam.num * (m : Int) := by
          have := Int.mul_le_mul_of_nonneg_left hm hnonneg
          simpa [Int.mul_one] using this
        have hdiff : g.P * (lam.den : Int) - lam.num * (m : Int) ≤ g.P * (lam.den : Int) - lam.num := by omega
        exact Int.mul_le_mul_of_nonneg_right hdiff (Int.le_of_lt hd)
      have h3 := Q.sub_eqv_congr (Q.eqv_symm hpay) (Q.eqv_refl (Q.mul lam (Q.ofNat 1)))
      exact Q.le_trans h1 (Q.le_trans h2 (Q.le_of_eqv h3))
    refine ⟨hbest, ?_⟩
    intro m2 M2'
    have hsw1 := Q.sub_eqv_congr (payoff2_eqv_payoff1_swap g M_D M2') (Q.eqv_refl (Q.mul lam (Q.ofNat m2)))
    have hsw2 := Q.sub_eqv_congr (payoff2_eqv_payoff1_swap g M_D M_D) (Q.eqv_refl (Q.mul lam (Q.ofNat 1)))
    exact Q.le_trans (Q.le_of_eqv hsw1) (Q.le_trans (hbest m2 M2') (Q.le_of_eqv (Q.eqv_symm hsw2)))
  intro t
  have hrun : run M_D M_D (M_D.init, M_D.init) t = (M_D.init, M_D.init) := by
    induction t with
    | zero => rfl
    | succ t ih => simp [run, step, M_D]
  dsimp only
  rw [hrun]
  exact hne

/-! ### Section 6: Opponent Graph Walks and Simple Cycle Decomposition -/

def IsWalk {n2 : Nat} (M2 : Moore n2) : List (Fin n2 × Action) → Prop
  | [] => True
  | [_] => True
  | (q1, a1) :: (q2, a2) :: rest =>
      M2.trans q1 a1 = q2 ∧ IsWalk M2 ((q2, a2) :: rest)

def IsClosedWalk {n2 : Nat} (M2 : Moore n2) (w : List (Fin n2 × Action)) : Prop :=
  match w with
  | [] => False
  | (q0, _) :: _ =>
      IsWalk M2 w ∧
      match w.getLast? with
      | some (ql, al) => M2.trans ql al = q0
      | none => False

def walkWeight (g : PDParams) {n2 : Nat} (M2 : Moore n2) : List (Fin n2 × Action) → Int
  | [] => 0
  | (q, a) :: rest => g.u1 a (M2.out q) + walkWeight g M2 rest

def IsSimpleCycle {n2 : Nat} (M2 : Moore n2) (w : List (Fin n2 × Action)) : Prop :=
  IsClosedWalk M2 w ∧ (w.map Prod.fst).Nodup

def walkToMoore {n2 : Nat} (w : List (Fin n2 × Action)) (hw : 0 < w.length) : Moore w.length where
  n_pos := hw
  init := ⟨0, hw⟩
  out := fun i => (w.get i).2
  trans := fun i _ => ⟨(i.val + 1) % w.length, Nat.mod_lt _ hw⟩

theorem walk_get_trans {n2 : Nat} (M2 : Moore n2) {w : List (Fin n2 × Action)}
    (hw : IsWalk M2 w) (i : Nat) (hi : i + 1 < w.length) :
    M2.trans (w.get ⟨i, by omega⟩).1 (w.get ⟨i, by omega⟩).2 = (w.get ⟨i + 1, hi⟩).1 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases tl with
    | nil => simp at hi
    | cons hd2 tl2 =>
      rcases hd with ⟨q1, a1⟩; rcases hd2 with ⟨q2, a2⟩; rcases hw with ⟨htr, hrest⟩
      cases i with
      | zero => exact htr
      | succ i => exact ih hrest i (by simp at hi ⊢; omega)

theorem closedWalk_last_trans {n2 : Nat} (M2 : Moore n2) {w : List (Fin n2 × Action)}
    (hw : IsClosedWalk M2 w) (hlen : 0 < w.length) :
    M2.trans (w.get ⟨w.length - 1, by omega⟩).1 (w.get ⟨w.length - 1, by omega⟩).2 =
      (w.get ⟨0, hlen⟩).1 := by
  cases w with
  | nil => simp at hlen
  | cons hd tl =>
    rcases hd with ⟨q0, a0⟩; rcases hw with ⟨_, hlast⟩
    have hgl : ((q0, a0) :: tl).getLast? = some (((q0, a0) :: tl).get ⟨((q0, a0) :: tl).length - 1, by simp⟩) := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      congr 1; rw [List.getLast_eq_getElem]; rfl
    rw [hgl] at hlast; exact hlast

theorem walkToMoore_run {n2 : Nat} (M2 : Moore n2) {w : List (Fin n2 × Action)}
    (hw : IsClosedWalk M2 w) (hlen : 0 < w.length) :
    ∀ t, run (walkToMoore w hlen) (M2.restart (w.get ⟨0, hlen⟩).1)
      ((walkToMoore w hlen).init, (w.get ⟨0, hlen⟩).1) t =
      (⟨t % w.length, Nat.mod_lt _ hlen⟩, (w.get ⟨t % w.length, Nat.mod_lt _ hlen⟩).1) := by
  intro t
  induction t with
  | zero => simp [run, walkToMoore, Nat.zero_mod]
  | succ t ih =>
    rw [run, ih]
    simp only [step, walkToMoore, Moore.restart]
    have hmod : (t % w.length + 1) % w.length = (t + 1) % w.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    refine Prod.ext (Fin.ext hmod) ?_
    have hlt : t % w.length < w.length := Nat.mod_lt _ hlen
    by_cases hlast : t % w.length + 1 < w.length
    · have hmod2 : (t + 1) % w.length = t % w.length + 1 := by
        rw [← hmod, Nat.mod_eq_of_lt hlast]
      have hw1 : IsWalk M2 w := by
        cases w with | nil => simp at hlen | cons _ _ => exact hw.1
      rw [walk_get_trans M2 hw1 (t % w.length) hlast]
      exact congrArg (fun idx => (w.get idx).1) (Fin.ext hmod2.symm)
    · have heq : t % w.length = w.length - 1 := by omega
      have hmod2 : (t + 1) % w.length = 0 := by
        rw [← hmod, heq]; have : w.length - 1 + 1 = w.length := by omega
        rw [this, Nat.mod_self]
      have hget_eq : w.get ⟨t % w.length, hlt⟩ = w.get ⟨w.length - 1, by omega⟩ := by
        congr 1; exact Fin.ext heq
      rw [hget_eq, closedWalk_last_trans M2 hw hlen]
      exact congrArg (fun idx => (w.get idx).1) (Fin.ext hmod2.symm)

theorem walkWeight_eq_segSum (g : PDParams) {n2 : Nat} (M2 : Moore n2)
    (w : List (Fin n2 × Action)) :
    walkWeight g M2 w = segSum (fun i => if hi : i < w.length then g.u1 (w.get ⟨i, hi⟩).2 (M2.out (w.get ⟨i, hi⟩).1) else 0) 0 w.length := by
  induction w with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, a⟩
    simp only [walkWeight, List.length_cons]
    have hsplit := segSum_add (fun i => if hi : i < tl.length + 1 then g.u1 (((q, a) :: tl).get ⟨i, hi⟩).2 (M2.out (((q, a) :: tl).get ⟨i, hi⟩).1) else 0) 0 1 tl.length
    have hcomm : 1 + tl.length = tl.length + 1 := by omega
    rw [hcomm] at hsplit
    rw [hsplit]
    have h0 : segSum (fun i => if hi : i < tl.length + 1 then g.u1 (((q, a) :: tl).get ⟨i, hi⟩).2 (M2.out (((q, a) :: tl).get ⟨i, hi⟩).1) else 0) 0 1 =
        g.u1 a (M2.out q) := by simp [segSum]
    rw [h0, ih]
    congr 1
    apply segSum_congr
    intro i hi
    have hi1 : 0 + 1 + i < tl.length + 1 := by omega
    simp only [hi, hi1, ↓reduceDIte, Nat.zero_add]
    have hget : ((q, a) :: tl).get ⟨1 + i, hi1⟩ = tl.get ⟨i, hi⟩ := by
      have : 1 + i = i + 1 := by omega
      simp [this]
    rw [hget]

theorem walkWeight_eq_segSum_of_len (g : PDParams) {n2 m : Nat} (M2 : Moore n2)
    (w : List (Fin n2 × Action)) (hlen : w.length = m) :
    walkWeight g M2 w = segSum (fun i => if hi : i < m then g.u1 (w.get ⟨i, hlen ▸ hi⟩).2 (M2.out (w.get ⟨i, hlen ▸ hi⟩).1) else 0) 0 m := by
  subst hlen; exact walkWeight_eq_segSum g M2 w

theorem walkToMoore_payoff (g : PDParams) {n2 : Nat} (M2 : Moore n2)
    {w : List (Fin n2 × Action)} (hw : IsClosedWalk M2 w) (hlen : 0 < w.length) :
    Q.eqv (payoff1 g (walkToMoore w hlen) (M2.restart (w.get ⟨0, hlen⟩).1))
      ⟨walkWeight g M2 w, w.length, hlen⟩ := by
  let M1' := walkToMoore w hlen
  let M2' := M2.restart (w.get ⟨0, hlen⟩).1
  have hcyc : run M1' M2' (M1'.init, M2'.init) (0 + w.length) =
      run M1' M2' (M1'.init, M2'.init) 0 := by
    have hL := walkToMoore_run M2 hw hlen w.length
    have h0 := walkToMoore_run M2 hw hlen 0
    change run (walkToMoore w hlen) (M2.restart (w.get ⟨0, hlen⟩).1) ((walkToMoore w hlen).init, (M2.restart (w.get ⟨0, hlen⟩).1).init) (0 + w.length) =
      run (walkToMoore w hlen) (M2.restart (w.get ⟨0, hlen⟩).1) ((walkToMoore w hlen).init, (M2.restart (w.get ⟨0, hlen⟩).1).init) 0
    rw [Nat.zero_add]
    exact Eq.trans hL (by simpa [Nat.mod_self, Moore.restart] using h0.symm)
  have hEq := payoff1_eqv_of_cycle g M1' M2' hlen hcyc
  have hsum : segSum (stagePay1 g M1' M2' (M1'.init, M2'.init)) 0 w.length = walkWeight g M2 w := by
    rw [walkWeight_eq_segSum g M2 w]
    apply segSum_congr
    intro i hi
    simp only [stagePay1, Nat.zero_add, hi, ↓reduceDIte]
    have hrun := walkToMoore_run M2 hw hlen i
    have hinit : (M1'.init, M2'.init) = (⟨0, hlen⟩, (w.get ⟨0, hlen⟩).1) := rfl
    rw [hinit, show run M1' M2' (⟨0, hlen⟩, (w.get ⟨0, hlen⟩).1) i = (⟨i % w.length, Nat.mod_lt _ hlen⟩, (w.get ⟨i % w.length, Nat.mod_lt _ hlen⟩).1) from hrun]
    simp only [M1', M2', walkToMoore, Moore.restart]
    have hfin : (⟨i % w.length, Nat.mod_lt _ hlen⟩ : Fin w.length) = ⟨i, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hfin]
  rw [hsum] at hEq
  exact hEq

theorem walk_drop {n2 : Nat} (M2 : Moore n2) {w : List (Fin n2 × Action)}
    (hw : IsWalk M2 w) (k : Nat) : IsWalk M2 (w.drop k) := by
  induction w generalizing k with
  | nil => simp [IsWalk]
  | cons hd tl ih =>
    cases k with
    | zero => exact hw
    | succ k => cases tl with | nil => simp [IsWalk] | cons _ _ => exact ih hw.2 k

theorem walk_take {n2 : Nat} (M2 : Moore n2) {w : List (Fin n2 × Action)}
    (hw : IsWalk M2 w) (k : Nat) : IsWalk M2 (w.take k) := by
  induction w generalizing k with
  | nil => simp [IsWalk]
  | cons hd tl ih =>
    cases k with
    | zero => simp [IsWalk]
    | succ k =>
      cases tl with
      | nil => simp [IsWalk]
      | cons _ _ =>
        cases k with
        | zero => simp [IsWalk]
        | succ k => exact ⟨hw.1, ih hw.2 (k + 1)⟩

theorem walk_append {n2 : Nat} (M2 : Moore n2) {w1 w2 : List (Fin n2 × Action)}
    (h1 : IsWalk M2 w1) (h2 : IsWalk M2 w2)
    (hlink : ∀ ql al q2 a2, w1.getLast? = some (ql, al) → w2.head? = some (q2, a2) → M2.trans ql al = q2) :
    IsWalk M2 (w1 ++ w2) := by
  induction w1 with
  | nil => simpa using h2
  | cons hd tl ih =>
    cases tl with
    | nil =>
      cases w2 with
      | nil => simp [IsWalk]
      | cons hd2 tl2 => exact ⟨hlink hd.1 hd.2 hd2.1 hd2.2 rfl rfl, h2⟩
    | cons _ _ =>
      exact ⟨h1.1, ih h1.2 (fun ql al q2 a2 hl hh => hlink ql al q2 a2 (by simpa using hl) hh)⟩

theorem walkWeight_append (g : PDParams) {n2 : Nat} (M2 : Moore n2) (w1 w2 : List (Fin n2 × Action)) :
    walkWeight g M2 (w1 ++ w2) = walkWeight g M2 w1 + walkWeight g M2 w2 := by
  induction w1 with
  | nil => simp [walkWeight]
  | cons hd tl ih => simp [walkWeight, ih, Int.add_assoc]

theorem exists_dup_indices {α : Type} [DecidableEq α] {l : List α} (h : ¬ l.Nodup) :
    ∃ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j ∧ l.get ⟨i, hi⟩ = l.get ⟨j, hj⟩ := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a tl ih =>
    rw [List.nodup_cons] at h
    by_cases hmem : a ∈ tl
    · rcases List.mem_iff_get.mp hmem with ⟨⟨j, hj⟩, heq⟩
      exact ⟨0, j + 1, by simp, by simp; omega, by omega, by simpa using heq.symm⟩
    · have hnt : ¬ tl.Nodup := fun hnd => h ⟨hmem, hnd⟩
      rcases ih hnt with ⟨i, j, hi, hj, hij, heq⟩
      exact ⟨i + 1, j + 1, by simp; omega, by simp; omega, by omega, by simpa using heq⟩

theorem split_closed_walk (g : PDParams) {n2 : Nat} (M2 : Moore n2)
    {w : List (Fin n2 × Action)} (hw : IsClosedWalk M2 w) (hnd : ¬ (w.map Prod.fst).Nodup) :
    ∃ w1 w2 : List (Fin n2 × Action),
      IsClosedWalk M2 w1 ∧ IsClosedWalk M2 w2 ∧
      w1.length < w.length ∧ w2.length < w.length ∧
      w1.length + w2.length = w.length ∧
      walkWeight g M2 w1 + walkWeight g M2 w2 = walkWeight g M2 w ∧
      (∀ e, e ∈ w1 → e ∈ w) ∧ (∀ e, e ∈ w2 → e ∈ w) ∧
      (∀ e, e ∈ w → e ∈ w1 ∨ e ∈ w2) := by
  rcases exists_dup_indices hnd with ⟨i, j, hi_map, hj_map, hij, heq_map⟩
  have hj : j < w.length := by simpa using hj_map
  have hi : i < w.length := by omega
  have hst : (w.get ⟨i, hi⟩).1 = (w.get ⟨j, hj⟩).1 := by simpa using heq_map
  have hw_walk : IsWalk M2 w := by
    cases w with | nil => exact False.elim hw | cons _ _ => exact hw.1
  let w1 := (w.drop i).take (j - i)
  let w2 := w.take i ++ w.drop j
  have hw1_len : w1.length = j - i := by simp only [w1, List.length_take, List.length_drop]; omega
  have hw2_len : w2.length = i + (w.length - j) := by
    simp only [w2, List.length_append, List.length_take, List.length_drop]; omega
  have hlen_w1_pos : 0 < w1.length := by omega
  have hlen_w2_pos : 0 < w2.length := by omega
  have hw1_walk : IsWalk M2 w1 := walk_take M2 (walk_drop M2 hw_walk i) (j - i)
  have hw1_closed : IsClosedWalk M2 w1 := by
    cases hw1_eq : w1 with
    | nil => simp [hw1_eq] at hlen_w1_pos
    | cons hd1 tl1 =>
      refine ⟨hw1_eq ▸ hw1_walk, ?_⟩
      have hhd1 : hd1 = w.get ⟨i, hi⟩ := by
        have h0 : w1.get ⟨0, hlen_w1_pos⟩ = hd1 := by simp [hw1_eq]
        rw [← h0]; simp [w1]
      have hlast1 : (hd1 :: tl1).getLast? = some (w.get ⟨j - 1, by omega⟩) := by
        rw [← hw1_eq, List.getLast?_eq_some_getLast (by intro h; simp [h] at hlen_w1_pos)]
        congr 1; rw [List.getLast_eq_getElem]
        simp only [w1, List.getElem_take, List.getElem_drop, List.get_eq_getElem, List.length_take, List.length_drop]
        congr 1; omega
      rw [hlast1]
      dsimp only
      have htr := walk_get_trans M2 hw_walk (j - 1) (by omega)
      have hj1 : j - 1 + 1 = j := by omega
      have htr' : M2.trans (w.get ⟨j - 1, by omega⟩).1 (w.get ⟨j - 1, by omega⟩).2 = (w.get ⟨j, hj⟩).1 := by
        simpa [hj1] using htr
      rw [htr', ← hst, hhd1]
  have hw2_walk : IsWalk M2 w2 := by
    apply walk_append M2 (walk_take M2 hw_walk i) (walk_drop M2 hw_walk j)
    intro ql al q2 a2 hlast hhead
    by_cases hi0 : i = 0
    · simp [hi0] at hlast
    · have hlast' : (w.take i).getLast? = some (w.get ⟨i - 1, by omega⟩) := by
        rw [List.getLast?_eq_some_getLast (by intro h; have hl := congrArg List.length h; simp only [List.length_take, List.length_nil] at hl; omega)]
        congr 1; rw [List.getLast_eq_getElem]
        have hl : (w.take i).length = i := by simp; omega
        simp [hl]
      have hhead' : (w.drop j).head? = some (w.get ⟨j, hj⟩) := by
        rw [List.head?_eq_some_head (by intro h; have := congrArg List.length h; simp at this; omega)]
        congr 1; rw [List.head_eq_getElem]; simp
      rw [hlast'] at hlast; rw [hhead'] at hhead
      injection hlast with he1; injection hhead with he2
      have htr := walk_get_trans M2 hw_walk (i - 1) (by omega)
      have hi1 : i - 1 + 1 = i := by omega
      have htr' : M2.trans (w.get ⟨i - 1, by omega⟩).1 (w.get ⟨i - 1, by omega⟩).2 = (w.get ⟨i, hi⟩).1 := by
        simpa [hi1] using htr
      have he1' : (ql, al) = w.get ⟨i - 1, by omega⟩ := he1.symm
      have he2' : (q2, a2) = w.get ⟨j, hj⟩ := he2.symm
      rw [show ql = (w.get ⟨i - 1, by omega⟩).1 from congrArg Prod.fst he1',
          show al = (w.get ⟨i - 1, by omega⟩).2 from congrArg Prod.snd he1',
          htr', hst, show q2 = (w.get ⟨j, hj⟩).1 from congrArg Prod.fst he2']
  have hw2_closed : IsClosedWalk M2 w2 := by
    cases hw2_eq : w2 with
    | nil => simp [hw2_eq] at hlen_w2_pos
    | cons hd2 tl2 =>
      refine ⟨hw2_eq ▸ hw2_walk, ?_⟩
      have hlast2 : (hd2 :: tl2).getLast? = some (w.get ⟨w.length - 1, by omega⟩) := by
        have hne_dj : w.drop j ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        rw [← hw2_eq, List.getLast?_eq_some_getLast (by intro h; simp [h] at hlen_w2_pos)]
        congr 1; simp only [w2, List.getLast_append_of_ne_nil _ hne_dj, List.getLast_eq_getElem, List.getElem_drop, List.get_eq_getElem]
        congr 1; simp; omega
      rw [hlast2]
      dsimp only
      rw [closedWalk_last_trans M2 hw (by omega)]
      by_cases hi0 : i = 0
      · have hhd2 : hd2 = w.get ⟨j, hj⟩ := by
          have h0 : w2.get ⟨0, hlen_w2_pos⟩ = hd2 := by simp [hw2_eq]
          rw [← h0]; simp [w2, hi0]
        rw [hhd2, ← hst]; exact congrArg (fun idx => (w.get idx).1) (Fin.ext hi0.symm)
      · have hhd2 : hd2 = w.get ⟨0, by omega⟩ := by
          have h0 : w2.get ⟨0, hlen_w2_pos⟩ = hd2 := by simp [hw2_eq]
          rw [← h0]
          have hti : 0 < (w.take i).length := by simp; omega
          simp only [w2, List.get_eq_getElem, List.getElem_append_left hti, List.getElem_take]
        rw [hhd2]
  have hw_eq : w = w.take i ++ w1 ++ w.drop j := by
    calc w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
      _ = w.take i ++ (w1 ++ (w.drop i).drop (j - i)) := by conv => rhs; dsimp only [w1]; rw [List.take_append_drop]
      _ = w.take i ++ (w1 ++ w.drop j) := by rw [List.drop_drop, show i + (j - i) = j by omega]
      _ = w.take i ++ w1 ++ w.drop j := (List.append_assoc _ _ _).symm
  have hwt : walkWeight g M2 w1 + walkWeight g M2 w2 = walkWeight g M2 w := by
    conv => rhs; rw [hw_eq]
    simp only [w2, walkWeight_append]; omega
  refine ⟨w1, w2, hw1_closed, hw2_closed, by omega, by omega, by omega, hwt, ?_, ?_, ?_⟩
  · intro e he; rw [hw_eq]; exact List.mem_append_left _ (List.mem_append_right _ he)
  · intro e he; rw [hw_eq]
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  · intro e he; rw [hw_eq] at he
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact Or.inr (List.mem_append_left _ h1)
      · exact Or.inl h2
    · exact Or.inr (List.mem_append_right _ h3)

theorem closedWalk_exists_simple_cycle_ge (g : PDParams) {n2 : Nat} (M2 : Moore n2) (v : Q) :
    ∀ (k : Nat) (w : List (Fin n2 × Action)), w.length ≤ k → IsClosedWalk M2 w →
      v.num * (w.length : Int) ≤ walkWeight g M2 w * (v.den : Int) →
      ∃ c, IsSimpleCycle M2 c ∧ (∀ e, e ∈ c → e ∈ w) ∧
        v.num * (c.length : Int) ≤ walkWeight g M2 c * (v.den : Int) := by
  intro k
  induction k with
  | zero =>
    intro w hlen hw _
    cases w with | nil => exact False.elim hw | cons _ _ => simp at hlen
  | succ k ih =>
    intro w hlen hw hge
    by_cases hnd : (w.map Prod.fst).Nodup
    · exact ⟨w, ⟨hw, hnd⟩, fun _ h => h, hge⟩
    · rcases split_closed_walk g M2 hw hnd with
        ⟨w1, w2, hw1, hw2, hl1, hl2, hsumL, hsumW, hsub1, hsub2, _⟩
      have htot : v.num * ((w1.length : Int) + (w2.length : Int)) ≤
          (walkWeight g M2 w1 + walkWeight g M2 w2) * (v.den : Int) := by
        rw [← Int.natCast_add, hsumL, hsumW]; exact hge
      rw [Int.mul_add, Int.add_mul] at htot
      by_cases h1 : v.num * (w1.length : Int) ≤ walkWeight g M2 w1 * (v.den : Int)
      · rcases ih w1 (by omega) hw1 h1 with ⟨c, hsc, hsub, hcge⟩
        exact ⟨c, hsc, fun e he => hsub1 e (hsub e he), hcge⟩
      · have h2 : v.num * (w2.length : Int) ≤ walkWeight g M2 w2 * (v.den : Int) := by omega
        rcases ih w2 (by omega) hw2 h2 with ⟨c, hsc, hsub, hcge⟩
        exact ⟨c, hsc, fun e he => hsub2 e (hsub e he), hcge⟩

/-- If every simple cycle inside w has mean ≤ v, and w has mean ≥ v,
    then EVERY edge e ∈ w lies in some simple cycle c ⊆ w of mean = v! -/
theorem closedWalk_edge_in_equal_mean_simple_cycle (g : PDParams) {n2 : Nat} (M2 : Moore n2)
    (w0 : List (Fin n2 × Action)) (v : Q) (hall : ∀ c, IsSimpleCycle M2 c → (∀ e, e ∈ c → e ∈ w0) →
      walkWeight g M2 c * (v.den : Int) ≤ v.num * (c.length : Int)) :
    ∀ (k : Nat) (w : List (Fin n2 × Action)), w.length ≤ k → IsClosedWalk M2 w →
      (∀ e, e ∈ w → e ∈ w0) →
      v.num * (w.length : Int) ≤ walkWeight g M2 w * (v.den : Int) →
      ∀ e0, e0 ∈ w → ∃ c, IsSimpleCycle M2 c ∧ e0 ∈ c ∧ (∀ e, e ∈ c → e ∈ w) ∧
        walkWeight g M2 c * (v.den : Int) = v.num * (c.length : Int) := by
  intro k
  induction k with
  | zero =>
    intro w hlen hw _ _ _ _
    cases w with | nil => exact False.elim hw | cons _ _ => simp at hlen
  | succ k ih =>
    intro w hlen hw hsub0 hge e0 he0
    by_cases hnd : (w.map Prod.fst).Nodup
    · have hle := hall w ⟨hw, hnd⟩ hsub0
      exact ⟨w, ⟨hw, hnd⟩, he0, fun _ h => h, by omega⟩
    · rcases split_closed_walk g M2 hw hnd with
        ⟨w1, w2, hw1, hw2, hl1, hl2, hsumL, hsumW, hsub1, hsub2, hcov⟩
      -- Show BOTH w1 and w2 have mean ≤ v (otherwise they'd contain a simple cycle of mean > v)
      have hle1 : walkWeight g M2 w1 * (v.den : Int) ≤ v.num * (w1.length : Int) := by
        apply Classical.byContradiction; intro hgt
        -- Extract a simple cycle from w1 with mean > v (using closedWalk_exists_simple_cycle_ge on a shifted or direct? No, just notice mean ≥ v and use strict!)
        have hgt1 : v.num * (w1.length : Int) < walkWeight g M2 w1 * (v.den : Int) := by omega
        -- Actually prove general: any closed walk w' ⊆ w0 has mean ≤ v!
        suffices ∀ (m : Nat) (u : List (Fin n2 × Action)), u.length ≤ m → IsClosedWalk M2 u →
            (∀ e, e ∈ u → e ∈ w0) → walkWeight g M2 u * (v.den : Int) ≤ v.num * (u.length : Int) from
          absurd (this w1.length w1 (Nat.le_refl _) hw1 (fun e he => hsub0 e (hsub1 e he))) hgt
        intro m
        induction m with
        | zero => intro u hl hu _; cases u with | nil => exact False.elim hu | cons _ _ => simp at hl
        | succ m ihm =>
          intro u hl hu hsu
          by_cases hndu : (u.map Prod.fst).Nodup
          · exact hall u ⟨hu, hndu⟩ hsu
          · rcases split_closed_walk g M2 hu hndu with
              ⟨u1, u2, hu1, hu2, hlu1, hlu2, hsl, hsw, hsu1, hsu2, _⟩
            have ha := ihm u1 (by omega) hu1 (fun e he => hsu e (hsu1 e he))
            have hb := ihm u2 (by omega) hu2 (fun e he => hsu e (hsu2 e he))
            rw [← hsw, ← hsl, Int.natCast_add, Int.add_mul, Int.mul_add]; omega
      have hle2 : walkWeight g M2 w2 * (v.den : Int) ≤ v.num * (w2.length : Int) := by
        suffices ∀ (m : Nat) (u : List (Fin n2 × Action)), u.length ≤ m → IsClosedWalk M2 u →
            (∀ e, e ∈ u → e ∈ w0) → walkWeight g M2 u * (v.den : Int) ≤ v.num * (u.length : Int) from
          this w2.length w2 (Nat.le_refl _) hw2 (fun e he => hsub0 e (hsub2 e he))
        intro m
        induction m with
        | zero => intro u hl hu _; cases u with | nil => exact False.elim hu | cons _ _ => simp at hl
        | succ m ihm =>
          intro u hl hu hsu
          by_cases hndu : (u.map Prod.fst).Nodup
          · exact hall u ⟨hu, hndu⟩ hsu
          · rcases split_closed_walk g M2 hu hndu with
              ⟨u1, u2, hu1, hu2, hlu1, hlu2, hsl, hsw, hsu1, hsu2, _⟩
            have ha := ihm u1 (by omega) hu1 (fun e he => hsu e (hsu1 e he))
            have hb := ihm u2 (by omega) hu2 (fun e he => hsu e (hsu2 e he))
            rw [← hsw, ← hsl, Int.natCast_add, Int.add_mul, Int.mul_add]; omega
      have htot : v.num * ((w1.length : Int) + (w2.length : Int)) ≤
          (walkWeight g M2 w1 + walkWeight g M2 w2) * (v.den : Int) := by
        rw [← Int.natCast_add, hsumL, hsumW]; exact hge
      rw [Int.mul_add, Int.add_mul] at htot
      have hge1 : v.num * (w1.length : Int) ≤ walkWeight g M2 w1 * (v.den : Int) := by omega
      have hge2 : v.num * (w2.length : Int) ≤ walkWeight g M2 w2 * (v.den : Int) := by omega
      rcases hcov e0 he0 with h1 | h2
      · rcases ih w1 (by omega) hw1 (fun e he => hsub0 e (hsub1 e he)) hge1 e0 h1 with
          ⟨c, hsc, hec, hsubc, heqc⟩
        exact ⟨c, hsc, hec, fun e he => hsub1 e (hsubc e he), heqc⟩
      · rcases ih w2 (by omega) hw2 (fun e he => hsub0 e (hsub2 e he)) hge2 e0 h2 with
          ⟨c, hsc, hec, hsubc, heqc⟩
        exact ⟨c, hsc, hec, fun e he => hsub2 e (hsubc e he), heqc⟩

theorem nodup_fin_length_le {n : Nat} : ∀ (l : List (Fin n)), l.Nodup → l.length ≤ n := by
  intro l hnd
  induction n with
  | zero => cases l with | nil => simp | cons x _ => exact Fin.elim0 x
  | succ n ih =>
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let l' := l.filter (fun x => x != top)
    have hsub : ∀ x, x ∈ l' → x.val < n := by
      intro x hx
      have hmem := List.mem_filter.mp hx
      have hne : x ≠ top := by simpa using hmem.2
      have hlt := x.isLt
      have hvn : x.val ≠ n := fun h => hne (Fin.ext h)
      omega
    let castList : List (Fin (n + 1)) → List (Fin n) := fun xs =>
      xs.filterMap (fun x => if h : x.val < n then some ⟨x.val, h⟩ else none)
    have hcl_len : (castList l').length = l'.length := by
      suffices ∀ xs : List (Fin (n + 1)), (∀ x ∈ xs, x.val < n) → (castList xs).length = xs.length from
        this l' hsub
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a tl ih2 =>
        have ha : a.val < n := hxs a (List.mem_cons_self)
        simp only [castList, List.filterMap_cons, ha, ↓reduceDIte, List.length_cons]
        rw [ih2 (fun x hx => hxs x (List.mem_cons_of_mem _ hx))]
    have hcl_nd : (castList l').Nodup := by
      have hl'_nd : l'.Nodup := by
        have aux : ∀ (p : Fin (n + 1) → Bool) (xs : List (Fin (n + 1))), xs.Nodup → (xs.filter p).Nodup := by
          intro p xs
          induction xs with
          | nil => intro _; exact List.nodup_nil
          | cons a tl ihf =>
            intro hxs; rw [List.nodup_cons] at hxs
            simp only [List.filter_cons]
            split
            · rw [List.nodup_cons]; exact ⟨fun hm => hxs.1 (List.mem_filter.mp hm).1, ihf hxs.2⟩
            · exact ihf hxs.2
        exact aux _ l hnd
      suffices ∀ xs : List (Fin (n + 1)), xs.Nodup → (∀ x ∈ xs, x.val < n) → (castList xs).Nodup from
        this l' hl'_nd hsub
      intro xs hxs hlt
      induction xs with
      | nil => exact List.nodup_nil
      | cons a tl ih2 =>
        rw [List.nodup_cons] at hxs
        have ha : a.val < n := hlt a (List.mem_cons_self)
        simp only [castList, List.filterMap_cons, ha, ↓reduceDIte]
        rw [List.nodup_cons]
        refine ⟨?_, ih2 hxs.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
        intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨b, hb_mem, hb_eq⟩
        split at hb_eq
        · rename_i hblt
          injection hb_eq with hfeq
          have : a = b := Fin.ext (congrArg Fin.val hfeq).symm
          exact hxs.1 (this ▸ hb_mem)
        · contradiction
    have hle_n : l'.length ≤ n := hcl_len ▸ ih (castList l') hcl_nd
    have hlen_diff : ∀ (xs : List (Fin (n + 1))), xs.Nodup →
        xs.length ≤ (xs.filter (fun x => x != top)).length + 1 := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a tl ih3 =>
        rw [List.nodup_cons] at hxs
        by_cases hat : a = top
        · subst hat
          have hflt : tl.filter (fun x => x != top) = tl := by
            rw [List.filter_eq_self]; intro x hx; have : x ≠ top := fun h => hxs.1 (h ▸ hx); simp [this]
          simp [hflt]
        · have hne : (a != top) = true := by simp [hat]
          simp only [List.filter_cons, hne, ↓reduceIte, List.length_cons]
          have := ih3 hxs.2; omega
    have hld := hlen_diff l hnd
    have hle_n' : (l.filter (fun x => x != top)).length ≤ n := hle_n
    omega

/-- A Nodup list of Fin n of length n contains every element of Fin n! -/
theorem nodup_fin_mem_all {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) (hlen : l.length = n) :
    ∀ x : Fin n, x ∈ l := by
  intro x
  apply Classical.byContradiction; intro hnot
  have hnd2 : (x :: l).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hle := nodup_fin_length_le (x :: l) hnd2
  simp [hlen] at hle; omega

theorem simpleCycle_length_le {n2 : Nat} (M2 : Moore n2) {c : List (Fin n2 × Action)}
    (hc : IsSimpleCycle M2 c) : c.length ≤ n2 := by
  simpa using nodup_fin_length_le (c.map Prod.fst) hc.2

theorem simpleCycle_length_pos {n2 : Nat} (M2 : Moore n2) {c : List (Fin n2 × Action)}
    (hc : IsSimpleCycle M2 c) : 0 < c.length := by
  cases c with | nil => exact False.elim hc.1 | cons _ _ => simp

/-! ### Section 7: Lower Bound — Exact Survival Threshold of the 2-State Alternator -/

def lambdaAlt (g : PDParams) : Q :=
  let a : Q := ⟨g.T - g.R, 2, by omega⟩
  let b : Q := ⟨g.T + g.S - 2 * g.P, 2, by omega⟩
  if g.T - g.R ≤ g.T + g.S - 2 * g.P then a else b

theorem lambdaAlt_le_half_TR (g : PDParams) :
    Q.le (lambdaAlt g) ⟨g.T - g.R, 2, by omega⟩ := by
  unfold lambdaAlt Q.le; dsimp only; split <;> (dsimp only; omega)

theorem lambdaAlt_le_half_TS_sub_P (g : PDParams) :
    Q.le (lambdaAlt g) ⟨g.T + g.S - 2 * g.P, 2, by omega⟩ := by
  unfold lambdaAlt Q.le; dsimp only; split <;> (dsimp only; omega)

theorem le_lambdaAlt_of_both (g : PDParams) (lam : Q)
    (h1 : Q.le lam ⟨g.T - g.R, 2, by omega⟩)
    (h2 : Q.le lam ⟨g.T + g.S - 2 * g.P, 2, by omega⟩) :
    Q.le lam (lambdaAlt g) := by
  unfold lambdaAlt; split
  · exact h1
  · exact h2

theorem payoff1_against_M_alt_le (g : PDParams) (hTS : 2 * g.P < g.T + g.S)
    (init : Fin 2) {m : Nat} (M' : Moore m) :
    Q.le (payoff1 g M' (M_alt init)) ⟨g.T + g.S, 2, by omega⟩ := by
  rcases exists_eventual_cycle M' (M_alt init) (M'.init, init) with ⟨pre, per, hper, hcyc⟩
  have hEq := payoff1_eqv_of_cycle g M' (M_alt init) hper hcyc
  apply Q.le_trans (Q.le_of_eqv hEq)
  unfold Q.le
  let phi : Fin 2 → Int := fun q => if q.val = 0 then g.T - g.S else 0
  have hedge : ∀ (q : Fin 2) (a : Action),
      2 * g.u1 a ((M_alt init).out q) + phi ((M_alt init).trans q a) - phi q ≤ g.T + g.S := by
    intro ⟨qv, hq⟩ a
    have hcases : qv = 0 ∨ qv = 1 := by omega
    rcases hcases with rfl | rfl <;> cases a <;>
      simp [M_alt, phi, PDParams.u1] <;> have := g.hTR <;> omega
  have htele : ∀ k, 2 * segSum (stagePay1 g M' (M_alt init) (M'.init, init)) pre k +
      phi (run M' (M_alt init) (M'.init, init) (pre + k)).2 -
      phi (run M' (M_alt init) (M'.init, init) pre).2 ≤ (k : Int) * (g.T + g.S) := by
    intro k
    induction k with
    | zero => simp [segSum]
    | succ k ih =>
      simp only [segSum]
      have hstep : (run M' (M_alt init) (M'.init, init) (pre + (k + 1))).2 =
          (M_alt init).trans (run M' (M_alt init) (M'.init, init) (pre + k)).2
            (M'.out (run M' (M_alt init) (M'.init, init) (pre + k)).1) := by
        rw [← Nat.add_assoc]; rfl
      have he := hedge (run M' (M_alt init) (M'.init, init) (pre + k)).2
        (M'.out (run M' (M_alt init) (M'.init, init) (pre + k)).1)
      rw [← hstep] at he
      change 2 * stagePay1 g M' (M_alt init) (M'.init, init) (pre + k) +
        phi (run M' (M_alt init) (M'.init, init) (pre + (k + 1))).2 -
        phi (run M' (M_alt init) (M'.init, init) (pre + k)).2 ≤ g.T + g.S at he
      simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; omega
  have hper_le := htele per
  rw [hcyc] at hper_le
  change segSum (stagePay1 g M' (M_alt init) (M'.init, init)) pre per * 2 ≤ (g.T + g.S) * (per : Int)
  rw [Int.mul_comm _ 2, Int.mul_comm (g.T + g.S)]
  omega

theorem one_state_against_M_alt (g : PDParams) (init : Fin 2) (M' : Moore 1) :
    Q.eqv (payoff1 g M' (M_alt init)) ⟨g.R + g.S, 2, by omega⟩ ∨
    Q.eqv (payoff1 g M' (M_alt init)) (Q.ofInt g.P) := by
  have hinit : M'.init = (0 : Fin 1) := Fin.ext (by omega)
  have htrans : ∀ (q : Fin 1) (a : Action), M'.trans q a = (0 : Fin 1) := fun _ _ => Fin.ext (by omega)
  cases hout : M'.out (0 : Fin 1) with
  | C =>
    left
    have hcyc : run M' (M_alt init) (M'.init, (M_alt init).init) (0 + 2) =
        run M' (M_alt init) (M'.init, (M_alt init).init) 0 := by
      rcases init with ⟨iv, hi⟩
      have hic : iv = 0 ∨ iv = 1 := by omega
      rcases hic with rfl | rfl <;>
        simp [run, step, M_alt, hinit, htrans, hout]
    have hEq := payoff1_eqv_of_cycle g M' (M_alt init) (by omega : 0 < 2) hcyc
    rcases init with ⟨iv, hi⟩
    have hic : iv = 0 ∨ iv = 1 := by omega
    rcases hic with rfl | rfl
    · have hsum : segSum (stagePay1 g M' (M_alt ⟨0, hi⟩) (M'.init, (M_alt ⟨0, hi⟩).init)) 0 2 = g.R + g.S := by
        simp [segSum, stagePay1, run, step, M_alt, hinit, htrans, hout, PDParams.u1]
      rw [hsum] at hEq; exact hEq
    · have hsum : segSum (stagePay1 g M' (M_alt ⟨1, hi⟩) (M'.init, (M_alt ⟨1, hi⟩).init)) 0 2 = g.R + g.S := by
        simp [segSum, stagePay1, run, step, M_alt, hinit, htrans, hout, PDParams.u1]; omega
      rw [hsum] at hEq; exact hEq
  | D =>
    right
    have hcyc : run M' (M_alt init) (M'.init, (M_alt init).init) (1 + 1) =
        run M' (M_alt init) (M'.init, (M_alt init).init) 1 := by
      rcases init with ⟨iv, hi⟩
      have hic : iv = 0 ∨ iv = 1 := by omega
      rcases hic with rfl | rfl <;>
        simp [run, step, M_alt, hinit, htrans, hout]
    have hEq := payoff1_eqv_of_cycle g M' (M_alt init) (by omega : 0 < 1) hcyc
    rcases init with ⟨iv, hi⟩
    have hic : iv = 0 ∨ iv = 1 := by omega
    rcases hic with rfl | rfl
    · have hsum : segSum (stagePay1 g M' (M_alt ⟨0, hi⟩) (M'.init, (M_alt ⟨0, hi⟩).init)) 1 1 = g.P := by
        simp [segSum, stagePay1, run, step, M_alt, hinit, htrans, hout, PDParams.u1]
      rw [hsum] at hEq; exact hEq
    · have hsum : segSum (stagePay1 g M' (M_alt ⟨1, hi⟩) (M'.init, (M_alt ⟨1, hi⟩).init)) 1 1 = g.P := by
        simp [segSum, stagePay1, run, step, M_alt, hinit, htrans, hout, PDParams.u1]
      rw [hsum] at hEq; exact hEq

theorem alternator_payoffs (g : PDParams) :
    Q.eqv (payoff1 g (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩)) ⟨g.T + g.S, 2, by omega⟩ ∧
    Q.eqv (payoff2 g (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩)) ⟨g.T + g.S, 2, by omega⟩ ∧
    Q.eqv (payoff1 g (M_alt ⟨1, by omega⟩) (M_alt ⟨0, by omega⟩)) ⟨g.T + g.S, 2, by omega⟩ ∧
    Q.eqv (payoff2 g (M_alt ⟨1, by omega⟩) (M_alt ⟨0, by omega⟩)) ⟨g.T + g.S, 2, by omega⟩ := by
  have hc01 : run (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) (0 + 2) =
      run (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) 0 := rfl
  have hc10 : run (M_alt ⟨1, by omega⟩) (M_alt ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) (0 + 2) =
      run (M_alt ⟨1, by omega⟩) (M_alt ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := payoff1_eqv_of_cycle g (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) (by omega : 0 < 2) hc01
    have hs : segSum (stagePay1 g (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) ((M_alt ⟨0, by omega⟩).init, (M_alt ⟨1, by omega⟩).init)) 0 2 = g.T + g.S := by
      simp [segSum, stagePay1, run, step, M_alt, PDParams.u1]; omega
    rw [hs] at h; exact h
  · have h := payoff2_eqv_of_cycle g (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) (by omega : 0 < 2) hc01
    have hs : segSum (stagePay2 g (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) ((M_alt ⟨0, by omega⟩).init, (M_alt ⟨1, by omega⟩).init)) 0 2 = g.T + g.S := by
      simp [segSum, stagePay2, run, step, M_alt, PDParams.u2, PDParams.u1]
    rw [hs] at h; exact h
  · have h := payoff1_eqv_of_cycle g (M_alt ⟨1, by omega⟩) (M_alt ⟨0, by omega⟩) (by omega : 0 < 2) hc10
    have hs : segSum (stagePay1 g (M_alt ⟨1, by omega⟩) (M_alt ⟨0, by omega⟩) ((M_alt ⟨1, by omega⟩).init, (M_alt ⟨0, by omega⟩).init)) 0 2 = g.T + g.S := by
      simp [segSum, stagePay1, run, step, M_alt, PDParams.u1]
    rw [hs] at h; exact h
  · have h := payoff2_eqv_of_cycle g (M_alt ⟨1, by omega⟩) (M_alt ⟨0, by omega⟩) (by omega : 0 < 2) hc10
    have hs : segSum (stagePay2 g (M_alt ⟨1, by omega⟩) (M_alt ⟨0, by omega⟩) ((M_alt ⟨1, by omega⟩).init, (M_alt ⟨0, by omega⟩).init)) 0 2 = g.T + g.S := by
      simp [segSum, stagePay2, run, step, M_alt, PDParams.u2, PDParams.u1]; omega
    rw [hs] at h; exact h

theorem alternator_is_spe (g : PDParams) (lam : Q)
    (hTS : 2 * g.P < g.T + g.S) (hpos : Q.pos lam) (hle : Q.le lam (lambdaAlt g)) :
    IsSPE g lam (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) := by
  have hTR := Q.le_trans hle (lambdaAlt_le_half_TR g)
  have hTSP := Q.le_trans hle (lambdaAlt_le_half_TS_sub_P g)
  have hNE_pair : ∀ (i1 i2 : Fin 2), i1 ≠ i2 → IsNE g lam (M_alt i1) (M_alt i2) := by
    intro i1 i2 hne
    have hpay : Q.eqv (payoff1 g (M_alt i1) (M_alt i2)) ⟨g.T + g.S, 2, by omega⟩ ∧
                Q.eqv (payoff2 g (M_alt i1) (M_alt i2)) ⟨g.T + g.S, 2, by omega⟩ := by
      rcases i1 with ⟨v1, hv1⟩; rcases i2 with ⟨v2, hv2⟩
      have h1 : v1 = 0 ∨ v1 = 1 := by omega
      have h2 : v2 = 0 ∨ v2 = 1 := by omega
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨(alternator_payoffs g).1, (alternator_payoffs g).2.1⟩
      · exact ⟨(alternator_payoffs g).2.2.1, (alternator_payoffs g).2.2.2⟩
      · exact absurd rfl hne
    have hbest : ∀ (j : Fin 2) (m : Nat) (M' : Moore m),
        Q.le (util1 g lam M' (M_alt j))
          (Q.sub ⟨g.T + g.S, 2, by omega⟩ (Q.mul lam (Q.ofNat 2))) := by
      intro j m M'
      by_cases hm : m = 1
      · subst hm
        rcases one_state_against_M_alt g j M' with hC | hD
        · have hsub := Q.sub_eqv_congr hC (Q.eqv_refl (Q.mul lam (Q.ofNat 1)))
          apply Q.le_trans (Q.le_of_eqv hsub)
          unfold Q.le Q.sub Q.mul Q.ofNat at *
          simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at *
          have hd : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
          have hdiff : ((g.R + g.S) * (lam.den : Int) - lam.num * 2) ≤
                       ((g.T + g.S) * (lam.den : Int) - lam.num * 2 * 2) := by
            have hA : (g.R + g.S) * (lam.den : Int) + (g.T - g.R) * (lam.den : Int) = (g.T + g.S) * (lam.den : Int) := by
              rw [← Int.add_mul]; congr 1; omega
            omega
          exact Int.mul_le_mul_of_nonneg_right hdiff (by omega)
        · have hsub := Q.sub_eqv_congr hD (Q.eqv_refl (Q.mul lam (Q.ofNat 1)))
          apply Q.le_trans (Q.le_of_eqv hsub)
          unfold Q.le Q.sub Q.mul Q.ofNat Q.ofInt at *
          simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at *
          have hd : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
          have hdiff : 2 * (g.P * (lam.den : Int) - lam.num) ≤
                       (g.T + g.S) * (lam.den : Int) - lam.num * 2 * 2 := by
            have hA : (g.T + g.S - 2 * g.P) * (lam.den : Int) =
                (g.T + g.S) * (lam.den : Int) - 2 * (g.P * (lam.den : Int)) := by
              rw [Int.sub_mul, Int.mul_assoc]
            omega
          have h2 := Int.mul_le_mul_of_nonneg_right hdiff (Int.le_of_lt hd)
          have hl : (g.P * (lam.den : Int) - lam.num) * (2 * (lam.den : Int)) =
                    2 * (g.P * (lam.den : Int) - lam.num) * (lam.den : Int) := by ac_rfl
          have hr : ((g.T + g.S) * (lam.den : Int) - lam.num * 2 * 2) * (lam.den : Int) =
                    ((g.T + g.S) * (lam.den : Int) - lam.num * 2 * 2) * (lam.den : Int) := rfl
          exact Int.le_trans (Int.le_of_eq hl) h2
      · have hm2 : 2 ≤ m := by have := M'.n_pos; omega
        have h1 : Q.le (util1 g lam M' (M_alt j))
            (Q.sub ⟨g.T + g.S, 2, by omega⟩ (Q.mul lam (Q.ofNat m))) :=
          Q.sub_le_sub_of_le_of_eqv (payoff1_against_M_alt_le g hTS j M')
        apply Q.le_trans h1
        unfold Q.le Q.sub Q.mul Q.ofNat Q.pos at *
        simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at *
        have hd : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
        have hlm : lam.num * 2 ≤ lam.num * (m : Int) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hdiff : (g.T + g.S) * (lam.den : Int) - lam.num * (m : Int) * 2 ≤
                     (g.T + g.S) * (lam.den : Int) - lam.num * 2 * 2 := by omega
        exact Int.mul_le_mul_of_nonneg_right hdiff (by omega)
    constructor
    · intro m1 M1'
      have h1 := hbest i2 m1 M1'
      have h2 := Q.sub_eqv_congr (Q.eqv_symm hpay.1) (Q.eqv_refl (Q.mul lam (Q.ofNat 2)))
      exact Q.le_trans h1 (Q.le_of_eqv h2)
    · intro m2 M2'
      have hswap := payoff2_eqv_payoff1_swap g (M_alt i1) M2'
      have hu := Q.sub_eqv_congr hswap (Q.eqv_refl (Q.mul lam (Q.ofNat m2)))
      have h1 := hbest i1 m2 M2'
      have h2 := Q.sub_eqv_congr (Q.eqv_symm hpay.2) (Q.eqv_refl (Q.mul lam (Q.ofNat 2)))
      exact Q.le_trans (Q.le_of_eqv hu) (Q.le_trans h1 (Q.le_of_eqv h2))
  intro t
  have hrun : ∀ k, run (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) k =
      if k % 2 = 0 then (⟨0, by omega⟩, ⟨1, by omega⟩) else (⟨1, by omega⟩, ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [run, ih]
      split
      · rename_i heven; have hodd : ¬ ((k + 1) % 2 = 0) := by omega
        rw [ite_eq_right hodd]; rfl
      · rename_i hodd; have heven : (k + 1) % 2 = 0 := by omega
        rw [ite_eq_left heven]; rfl
  dsimp only
  change IsNE g lam ((M_alt ⟨0, by omega⟩).restart (run (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) t).1)
    ((M_alt ⟨1, by omega⟩).restart (run (M_alt ⟨0, by omega⟩) (M_alt ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) t).2)
  rw [hrun t]
  split
  · exact hNE_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)
  · exact hNE_pair ⟨1, by omega⟩ ⟨0, by omega⟩ (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)

/-! ### Section 8: Structural Lemmas for Positive-Cost SPEs -/

theorem spe_cycle_bound (g : PDParams) (lam : Q) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2)
    (hspe : IsSPE g lam M1 M2) {w : List (Fin n2 × Action)} (hw : IsClosedWalk M2 w)
    (hlen : 0 < w.length)
    (hreach : ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (w.get ⟨0, hlen⟩).1) :
    Q.le (Q.sub ⟨walkWeight g M2 w, w.length, hlen⟩ (Q.mul lam (Q.ofNat w.length)))
         (util1 g lam M1 M2) := by
  rcases hreach with ⟨t, ht⟩
  have hne := (hspe t).1 w.length (walkToMoore w hlen)
  have hwt := walkToMoore_payoff g M2 hw hlen
  have hwt' : Q.eqv (payoff1 g (walkToMoore w hlen) (M2.restart (run M1 M2 (M1.init, M2.init) t).2))
      ⟨walkWeight g M2 w, w.length, hlen⟩ := by
    rw [ht]; exact hwt
  have h1 := Q.sub_eqv_congr (Q.eqv_symm hwt') (Q.eqv_refl (Q.mul lam (Q.ofNat w.length)))
  have h2 := Q.sub_eqv_congr (payoff1_restart_eqv g M1 M2 t) (Q.eqv_refl (Q.mul lam (Q.ofNat n1)))
  exact Q.le_trans (Q.le_of_eqv h1) (Q.le_trans hne (Q.le_of_eqv h2))

theorem spe_simpleCycle_le (g : PDParams) (lam : Q) (hpos : Q.pos lam)
    {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (hspe : IsSPE g lam M1 M2)
    {c : List (Fin n2 × Action)} (hc : IsClosedWalk M2 c) (hlen : 0 < c.length)
    (hsize : c.length ≤ n1)
    (hreach : ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (c.get ⟨0, hlen⟩).1) :
    Q.le ⟨walkWeight g M2 c, c.length, hlen⟩ (payoff1 g M1 M2) := by
  have hb := spe_cycle_bound g lam M1 M2 hspe hc hlen hreach
  unfold util1 Q.le Q.sub Q.mul Q.ofNat Q.pos at *
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at *
  have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
  have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
  have hcl : (0 : Int) < (c.length : Int) := Int.natCast_pos.mpr hlen
  have hcl_le : (c.length : Int) ≤ (n1 : Int) := Int.ofNat_le.mpr hsize
  have h1 : (walkWeight g M2 c * (payoff1 g M1 M2).den - (payoff1 g M1 M2).num * (c.length : Int)) * ((lam.den : Int) * (lam.den : Int))
      ≤ lam.num * ((c.length : Int) - (n1 : Int)) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
    have hl : (walkWeight g M2 c * (lam.den : Int) - lam.num * (c.length : Int) * (c.length : Int)) * (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
        walkWeight g M2 c * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
        lam.num * (c.length : Int) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    have hr : ((payoff1 g M1 M2).num * (lam.den : Int) - lam.num * (n1 : Int) * ((payoff1 g M1 M2).den : Int)) * ((c.length : Int) * (lam.den : Int)) =
        (payoff1 g M1 M2).num * (c.length : Int) * ((lam.den : Int) * (lam.den : Int)) -
        lam.num * (n1 : Int) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    rw [hl, hr] at hb
    have hfact : lam.num * ((c.length : Int) - (n1 : Int)) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
        lam.num * (c.length : Int) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) -
        lam.num * (n1 : Int) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [Int.sub_mul, hfact]; omega
  have hrhs_le : lam.num * ((c.length : Int) - (n1 : Int)) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) ≤ 0 := by
    have hprod_pos : 0 ≤ (c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hcl) (Int.le_of_lt hdp)) (Int.le_of_lt hld)
    have hneg : lam.num * ((c.length : Int) - (n1 : Int)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    exact Int.mul_nonpos_of_nonpos_of_nonneg hneg hprod_pos
  have h2 := Int.le_trans h1 hrhs_le
  have hdd : 0 < (lam.den : Int) * (lam.den : Int) := Int.mul_pos hld hld
  have h3 : walkWeight g M2 c * (payoff1 g M1 M2).den - (payoff1 g M1 M2).num * (c.length : Int) ≤ 0 := by
    apply Classical.byContradiction; intro hgt
    have := Int.mul_pos (by omega : 0 < walkWeight g M2 c * (payoff1 g M1 M2).den - (payoff1 g M1 M2).num * (c.length : Int)) hdd
    omega
  omega

theorem spe_simpleCycle_lt (g : PDParams) (lam : Q) (hpos : Q.pos lam)
    {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (hspe : IsSPE g lam M1 M2)
    {c : List (Fin n2 × Action)} (hc : IsClosedWalk M2 c) (hlen : 0 < c.length)
    (hsize : c.length < n1)
    (hreach : ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (c.get ⟨0, hlen⟩).1) :
    Q.lt ⟨walkWeight g M2 c, c.length, hlen⟩ (payoff1 g M1 M2) := by
  have hb := spe_cycle_bound g lam M1 M2 hspe hc hlen hreach
  unfold util1 Q.le Q.lt Q.sub Q.mul Q.ofNat Q.pos at *
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at *
  have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
  have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
  have hcl : (0 : Int) < (c.length : Int) := Int.natCast_pos.mpr hlen
  have hcl_lt : (c.length : Int) < (n1 : Int) := Int.ofNat_lt.mpr hsize
  have h1 : (walkWeight g M2 c * (payoff1 g M1 M2).den - (payoff1 g M1 M2).num * (c.length : Int)) * ((lam.den : Int) * (lam.den : Int))
      ≤ lam.num * ((c.length : Int) - (n1 : Int)) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
    have hl : (walkWeight g M2 c * (lam.den : Int) - lam.num * (c.length : Int) * (c.length : Int)) * (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
        walkWeight g M2 c * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
        lam.num * (c.length : Int) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    have hr : ((payoff1 g M1 M2).num * (lam.den : Int) - lam.num * (n1 : Int) * ((payoff1 g M1 M2).den : Int)) * ((c.length : Int) * (lam.den : Int)) =
        (payoff1 g M1 M2).num * (c.length : Int) * ((lam.den : Int) * (lam.den : Int)) -
        lam.num * (n1 : Int) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    rw [hl, hr] at hb
    have hfact : lam.num * ((c.length : Int) - (n1 : Int)) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
        lam.num * (c.length : Int) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) -
        lam.num * (n1 : Int) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [Int.sub_mul, hfact]; omega
  have hrhs_lt : lam.num * ((c.length : Int) - (n1 : Int)) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) < 0 := by
    have hprod_pos : 0 < (c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int) :=
      Int.mul_pos (Int.mul_pos hcl hdp) hld
    have hneg : lam.num * ((c.length : Int) - (n1 : Int)) < 0 := by
      have : 0 < lam.num * ((n1 : Int) - (c.length : Int)) := Int.mul_pos hpos (by omega)
      have hmul : lam.num * ((c.length : Int) - (n1 : Int)) = -(lam.num * ((n1 : Int) - (c.length : Int))) := by
        rw [← Int.mul_neg]; congr 1; omega
      omega
    have : 0 < (-(lam.num * ((c.length : Int) - (n1 : Int)))) * ((c.length : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) :=
      Int.mul_pos (by omega) hprod_pos
    rw [Int.neg_mul] at this; omega
  have h2 := Int.lt_of_le_of_lt h1 hrhs_lt
  have hdd : 0 < (lam.den : Int) * (lam.den : Int) := Int.mul_pos hld hld
  have h3 : walkWeight g M2 c * (payoff1 g M1 M2).den - (payoff1 g M1 M2).num * (c.length : Int) < 0 := by
    apply Classical.byContradiction; intro hge
    have := Int.mul_nonneg (by omega : 0 ≤ walkWeight g M2 c * (payoff1 g M1 M2).den - (payoff1 g M1 M2).num * (c.length : Int)) (Int.le_of_lt hdd)
    omega
  omega

def eqWalk {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (pre per : Nat) : List (Fin n2 × Action) :=
  (List.range per).map (fun k =>
    let st := run M1 M2 (M1.init, M2.init) (pre + k)
    (st.2, M1.out st.1))

theorem eqWalk_length {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (pre per : Nat) :
    (eqWalk M1 M2 pre per).length = per := by simp [eqWalk]

theorem eqWalk_closed {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) {pre per : Nat}
    (hper : 0 < per) (hcyc : run M1 M2 (M1.init, M2.init) (pre + per) = run M1 M2 (M1.init, M2.init) pre) :
    IsClosedWalk M2 (eqWalk M1 M2 pre per) := by
  have hwalk_seg : ∀ (s len : Nat),
      IsWalk M2 ((List.range len).map (fun k =>
        let st := run M1 M2 (M1.init, M2.init) (s + k)
        (st.2, M1.out st.1))) := by
    intro s len
    induction len generalizing s with
    | zero => simp [IsWalk]
    | succ len ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      cases len with
      | zero => simp [IsWalk]
      | succ len2 =>
        have hstep_map : (List.range (len2 + 1)).map
            ((fun k => let st := run M1 M2 (M1.init, M2.init) (s + k); (st.2, M1.out st.1)) ∘ Nat.succ) =
            (List.range (len2 + 1)).map
            (fun k => let st := run M1 M2 (M1.init, M2.init) ((s + 1) + k); (st.2, M1.out st.1)) := by
          apply List.map_congr_left; intro k _; simp only [Function.comp_apply]
          have : s + (k + 1) = s + 1 + k := by omega
          rw [this]
        rw [hstep_map]
        have ih' := ih (s + 1)
        rw [List.range_succ_eq_map, List.map_cons] at ih' ⊢
        refine ⟨?_, ih'⟩
        simp only [Nat.add_zero]; rfl
  have hlen : 0 < (eqWalk M1 M2 pre per).length := by simp [eqWalk]; exact hper
  cases hw_eq : eqWalk M1 M2 pre per with
  | nil => simp [hw_eq] at hlen
  | cons hd tl =>
    refine ⟨hw_eq ▸ hwalk_seg pre per, ?_⟩
    have hhd : hd = ((run M1 M2 (M1.init, M2.init) pre).2, M1.out (run M1 M2 (M1.init, M2.init) pre).1) := by
      have h0 : (eqWalk M1 M2 pre per).get ⟨0, hlen⟩ = hd := by simp [hw_eq]
      rw [← h0]; simp [eqWalk]
    have hlast : (hd :: tl).getLast? =
        some ((run M1 M2 (M1.init, M2.init) (pre + (per - 1))).2,
              M1.out (run M1 M2 (M1.init, M2.init) (pre + (per - 1))).1) := by
      rw [← hw_eq, List.getLast?_eq_some_getLast (by intro h; simp [h] at hlen)]
      congr 1; rw [List.getLast_eq_getElem]; simp [eqWalk]
    rw [hlast, hhd]
    dsimp only
    have htr : M2.trans (run M1 M2 (M1.init, M2.init) (pre + (per - 1))).2
        (M1.out (run M1 M2 (M1.init, M2.init) (pre + (per - 1))).1) =
        (run M1 M2 (M1.init, M2.init) (pre + per)).2 := by
      have heq : pre + per = (pre + (per - 1)) + 1 := by omega
      rw [heq]; rfl
    rw [htr, hcyc]

theorem eqWalk_weight (g : PDParams) {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (pre per : Nat) :
    walkWeight g M2 (eqWalk M1 M2 pre per) = segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre per := by
  rw [walkWeight_eq_segSum]; simp only [eqWalk_length]
  apply segSum_congr; intro i hi
  simp only [Nat.zero_add, hi, ↓reduceDIte, eqWalk, stagePay1, List.get_eq_getElem, List.getElem_map, List.getElem_range]

theorem eqWalk_mem_reach {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (pre per : Nat)
    {e : Fin n2 × Action} (he : e ∈ eqWalk M1 M2 pre per) :
    ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = e.1 := by
  rcases List.mem_map.mp he with ⟨k, _, rfl⟩
  exact ⟨pre + k, rfl⟩

theorem spe_size_le (g : PDParams) (lam : Q) (hpos : Q.pos lam)
    {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (hspe : IsSPE g lam M1 M2) :
    n1 ≤ n2 := by
  rcases exists_eventual_cycle M1 M2 (M1.init, M2.init) with ⟨pre, per, hper, hcyc⟩
  let w := eqWalk M1 M2 pre per
  have hwc := eqWalk_closed M1 M2 hper hcyc
  have hEq := payoff1_eqv_of_cycle g M1 M2 hper hcyc
  have hge : (payoff1 g M1 M2).num * (w.length : Int) ≤
      walkWeight g M2 w * ((payoff1 g M1 M2).den : Int) := by
    rw [eqWalk_length, eqWalk_weight]; exact Int.le_of_eq hEq
  rcases closedWalk_exists_simple_cycle_ge g M2 (payoff1 g M1 M2) w.length w (Nat.le_refl _) hwc hge with
    ⟨c, hsc, hsub, hcge⟩
  have hcl_pos := simpleCycle_length_pos M2 hsc
  have hcl_le := simpleCycle_length_le M2 hsc
  have hreach := eqWalk_mem_reach M1 M2 pre per (hsub _ (List.get_mem c ⟨0, hcl_pos⟩))
  apply Classical.byContradiction; intro hgt
  have hlt := spe_simpleCycle_lt g lam hpos M1 M2 hspe hsc.1 hcl_pos (by omega) hreach
  unfold Q.lt at hlt; dsimp only at hlt; omega

theorem spe_equal_size (g : PDParams) (lam : Q) (hpos : Q.pos lam)
    {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (hspe : IsSPE g lam M1 M2) :
    n1 = n2 :=
  Nat.le_antisymm (spe_size_le g lam hpos M1 M2 hspe) (spe_size_le g lam hpos M2 M1 hspe.swap)

theorem spe_size_ge_two (g : PDParams) (lam : Q) (_hpos : Q.pos lam)
    {n : Nat} (M1 M2 : Moore n) (hspe : IsSPE g lam M1 M2)
    (hneq : ¬ (Q.eqv (payoff1 g M1 M2) (Q.ofInt g.P) ∧ Q.eqv (payoff2 g M1 M2) (Q.ofInt g.P))) :
    2 ≤ n := by
  apply Classical.byContradiction; intro hlt
  have hn1 : n = 1 := by have := M1.n_pos; omega
  subst hn1
  have hall : ∀ q : Fin 1, q = (0 : Fin 1) := fun q => Fin.ext (by omega)
  have hi1 : M1.init = (0 : Fin 1) := hall _
  have hi2 : M2.init = (0 : Fin 1) := hall _
  have hcontra : ∀ (A B : Moore 1), IsSPE g lam A B → A.out (0 : Fin 1) = .C → False := by
    intro A B hsp hA
    have hAi : A.init = (0 : Fin 1) := hall _
    have hBi : B.init = (0 : Fin 1) := hall _
    have hcyc1 : run A B (A.init, B.init) (0 + 1) = run A B (A.init, B.init) 0 := by
      simp [run, step, hAi, hBi, hall (A.trans _ _), hall (B.trans _ _)]
    have hcycD : run M_D B (M_D.init, B.init) (0 + 1) = run M_D B (M_D.init, B.init) 0 := by
      simp [run, step, M_D, hBi, hall (B.trans _ _)]
    have hp1 := payoff1_eqv_of_cycle g A B (by omega : 0 < 1) hcyc1
    have hpD := payoff1_eqv_of_cycle g M_D B (by omega : 0 < 1) hcycD
    have hne : Q.le (util1 g lam M_D B) (util1 g lam A B) := by
      have h0 := (hsp 0).1 1 M_D
      simpa only [run, Moore.restart_init] using h0
    have hlt_u : Q.lt (payoff1 g A B) (payoff1 g M_D B) := by
      have hX : Q.eqv (payoff1 g A B) (Q.ofInt (g.u1 .C (B.out (0 : Fin 1)))) := by
        have hs : segSum (stagePay1 g A B (A.init, B.init)) 0 1 = g.u1 .C (B.out (0 : Fin 1)) := by
          simp [segSum, stagePay1, run, hAi, hBi, hA]
        rw [hs] at hp1; exact hp1
      have hY : Q.eqv (payoff1 g M_D B) (Q.ofInt (g.u1 .D (B.out (0 : Fin 1)))) := by
        have hs : segSum (stagePay1 g M_D B (M_D.init, B.init)) 0 1 = g.u1 .D (B.out (0 : Fin 1)) := by
          simp [segSum, stagePay1, run, M_D, hBi]
        rw [hs] at hpD; exact hpD
      have hgt := g.u1_D_gt_C (B.out (0 : Fin 1))
      exact Q.lt_of_le_of_lt (Q.le_of_eqv hX) (by
        unfold Q.lt Q.eqv Q.ofInt at *
        simp only [Int.natCast_one, Int.mul_one] at *
        have hd : (0 : Int) < ((payoff1 g M_D B).den : Int) := Int.natCast_pos.mpr (payoff1 g M_D B).den_pos
        have := Int.mul_lt_mul_of_pos_right hgt hd; omega)
    unfold util1 Q.le Q.sub Q.mul Q.ofNat at hne
    unfold Q.lt at hlt_u
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at hne hlt_u
    have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
    have hdd : 0 < (lam.den : Int) * (lam.den : Int) := Int.mul_pos hld hld
    have hl : ((payoff1 g M_D B).num * (lam.den : Int) - lam.num * ((payoff1 g M_D B).den : Int)) *
              (((payoff1 g A B).den : Int) * (lam.den : Int)) =
              (payoff1 g M_D B).num * ((payoff1 g A B).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
              lam.num * (((payoff1 g M_D B).den : Int) * ((payoff1 g A B).den : Int) * (lam.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    have hr : ((payoff1 g A B).num * (lam.den : Int) - lam.num * ((payoff1 g A B).den : Int)) *
              (((payoff1 g M_D B).den : Int) * (lam.den : Int)) =
              (payoff1 g A B).num * ((payoff1 g M_D B).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
              lam.num * (((payoff1 g M_D B).den : Int) * ((payoff1 g A B).den : Int) * (lam.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    rw [hl, hr] at hne
    have := Int.mul_lt_mul_of_pos_right hlt_u hdd
    omega
  cases h1 : M1.out (0 : Fin 1) with
  | C => exact hcontra M1 M2 hspe h1
  | D =>
    cases h2 : M2.out (0 : Fin 1) with
    | C => exact hcontra M2 M1 hspe.swap h2
    | D =>
      have hcyc : run M1 M2 (M1.init, M2.init) (0 + 1) = run M1 M2 (M1.init, M2.init) 0 := by
        simp [run, step, hi1, hi2, hall (M1.trans _ _), hall (M2.trans _ _)]
      have hp1 := payoff1_eqv_of_cycle g M1 M2 (by omega : 0 < 1) hcyc
      have hp2 := payoff2_eqv_of_cycle g M1 M2 (by omega : 0 < 1) hcyc
      have hs1 : segSum (stagePay1 g M1 M2 (M1.init, M2.init)) 0 1 = g.P := by
        simp [segSum, stagePay1, run, hi1, hi2, h1, h2, PDParams.u1]
      have hs2 : segSum (stagePay2 g M1 M2 (M1.init, M2.init)) 0 1 = g.P := by
        simp [segSum, stagePay2, run, hi1, hi2, h1, h2, PDParams.u2, PDParams.u1]
      rw [hs1] at hp1; rw [hs2] at hp2
      exact hneq ⟨hp1, hp2⟩

/-- In any positive-cost SPE of size n ≥ 2, payoff1 > P (since M_D guarantees P with 1 state). -/
theorem spe_payoff1_gt_P (g : PDParams) (lam : Q) (hpos : Q.pos lam)
    {n : Nat} (hn : 2 ≤ n) (M1 M2 : Moore n) (hspe : IsSPE g lam M1 M2) :
    Q.lt (Q.ofInt g.P) (payoff1 g M1 M2) := by
  have hne : Q.le (util1 g lam M_D M2) (util1 g lam M1 M2) := by simpa only [run, Moore.restart_init] using (hspe 0).1 1 M_D
  have hMD := payoff1_M_D_ge_P g M2
  have h1 := Q.le_trans (Q.sub_le_sub_of_le_of_eqv (c := Q.mul lam (Q.ofNat 1)) hMD) hne
  unfold util1 Q.le Q.lt Q.sub Q.mul Q.ofInt Q.ofNat Q.pos at *
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at *
  have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
  have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
  have hdd : 0 < (lam.den : Int) * (lam.den : Int) := Int.mul_pos hld hld
  have hl : (g.P * (lam.den : Int) - lam.num) * (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
      g.P * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
      lam.num * (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
    rw [Int.sub_mul]; congr 1 <;> ac_rfl
  have hr : ((payoff1 g M1 M2).num * (lam.den : Int) - lam.num * (n : Int) * ((payoff1 g M1 M2).den : Int)) * (lam.den : Int) =
      (payoff1 g M1 M2).num * ((lam.den : Int) * (lam.den : Int)) -
      lam.num * (n : Int) * (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
    rw [Int.sub_mul]; congr 1 <;> ac_rfl
  rw [hl, hr] at h1
  have hpos_gap : 0 < lam.num * ((n : Int) - 1) * (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) :=
    Int.mul_pos (Int.mul_pos hpos (by omega)) (Int.mul_pos hdp hld)
  have hfact : lam.num * ((n : Int) - 1) * (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
      lam.num * (n : Int) * (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) -
      lam.num * (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
  have h2 : g.P * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) <
            (payoff1 g M1 M2).num * ((lam.den : Int) * (lam.den : Int)) := by omega
  exact Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hdd)

/-! ### Section 9: Cyclic Raney Prefix-Sum Maximizer & State-Merge Constructions -/

/-- Cyclic arc sum from `j` to `u` (inclusive, wrapping mod `n`), length `L = (u + n - j) % n + 1`. -/
def arcLen (n j u : Nat) : Nat := (u + n - j) % n + 1

def arcSum (n : Nat) (f : Fin n → Int) (hn : 0 < n) (j u : Nat) : Int :=
  segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn⟩) j (arcLen n j u)

/-- Raney / Rotation Maximizer Lemma:
    If `f : Fin n → Int` sums to `0` over `0..n-1`, then there exists `u* : Fin n`
    such that for EVERY `j : Fin n`, `arcSum n f hn j.val u*.val ≥ 0`! -/
theorem exists_raney_max {n : Nat} (hn : 0 < n) (f : Fin n → Int)
    (hsum0 : segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn⟩) 0 n = 0) :
    ∃ u : Fin n, ∀ j : Fin n, 0 ≤ arcSum n f hn j.val u.val := by
  let P : Nat → Int := fun k => segSum (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩) 0 k
  -- Pick k* ∈ {0..n-1} maximizing P(k)!
  have hex_max : ∀ m, 0 < m → ∃ km, km < m ∧ ∀ k, k < m → P k ≤ P km := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact ⟨0, by omega, fun k hk => by have hk0 : k = 0 := by omega
                                                   rw [hk0]; exact Int.le_refl _⟩
      | succ m =>
        rcases ih (by omega) with ⟨km, hkm, hmax⟩
        by_cases hcmp : P km ≤ P (m + 1)
        · refine ⟨m + 1, by omega, fun k hk => ?_⟩
          by_cases hkl : k < m + 1
          · exact Int.le_trans (hmax k hkl) hcmp
          · have hkm1 : k = m + 1 := by omega
            rw [hkm1]; exact Int.le_refl _
        · refine ⟨km, by omega, fun k hk => ?_⟩
          by_cases hkl : k < m + 1
          · exact hmax k hkl
          · have hkm1 : k = m + 1 := by omega
            rw [hkm1]; omega
  rcases hex_max n hn with ⟨km, hkm, hmax⟩
  -- Let u* = (km + n - 1) % n! Wait: if km = 0, then P(n) = P(0) = 0 is the max, so u* = n - 1!
  -- In general, let u* = if km = 0 then n - 1 else km - 1!
  -- Check: P(u* + 1) = P(km) (since P(n) = 0 = P(0))!
  let uVal : Nat := if km = 0 then n - 1 else km - 1
  have hu_lt : uVal < n := by dsimp only [uVal]; split <;> omega
  have hPu1 : P (uVal + 1) = P km := by
    dsimp only [uVal]
    split
    · rename_i h0
      have : n - 1 + 1 = n := by omega
      rw [this, h0]; simp only [P, segSum]; exact hsum0
    · rename_i hne
      have : km - 1 + 1 = km := by omega
      rw [this]
  -- Periodicity of segSum (fun t => f ⟨t % n, _⟩) with period n:
  have hf_per : ∀ k, (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩) (0 + k + n) =
      (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩) (0 + k) := by
    intro k; simp only [Nat.zero_add]; congr 1; apply Fin.ext; simp [Nat.add_mod_right]
  refine ⟨⟨uVal, hu_lt⟩, fun j => ?_⟩
  unfold arcSum arcLen
  by_cases hju : j.val ≤ uVal
  · have hlen : (uVal + n - j.val) % n + 1 = uVal + 1 - j.val := by
      have h1 : uVal + n - j.val = (uVal - j.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hlen]
    have hadd := segSum_add (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩) 0 j.val (uVal + 1 - j.val)
    have heq : j.val + (uVal + 1 - j.val) = uVal + 1 := by omega
    rw [heq, Nat.zero_add] at hadd
    have hPj : P j.val ≤ P km := hmax j.val j.isLt
    change P (uVal + 1) = P j.val + segSum (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩) j.val (uVal + 1 - j.val) at hadd
    omega
  · have hlen : (uVal + n - j.val) % n + 1 = (n - j.val) + (uVal + 1) := by
      have hlt : uVal + n - j.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    rw [hlen, segSum_add]
    -- First part: segSum j (n - j) = P(n) - P(j) = -P(j)
    have h1 := segSum_add (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩) 0 j.val (n - j.val)
    have heq1 : j.val + (n - j.val) = n := by omega
    rw [heq1, Nat.zero_add] at h1
    -- Second part: segSum (j + (n - j)) (uVal + 1) = segSum n (uVal + 1) = P(uVal + 1)
    have h2 : segSum (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩) (j.val + (n - j.val)) (uVal + 1) =
        P (uVal + 1) := by
      rw [heq1]
      apply segSum_congr; intro i _
      congr 1; apply Fin.ext; simp [Nat.add_mod_left]
    rw [h2]
    have hPj : P j.val ≤ P km := hmax j.val j.isLt
    change P n = P j.val + segSum (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩) j.val (n - j.val) at h1
    have hPn : P n = 0 := hsum0
    omega

/-- State-Merge Lemma 1 (1-to-1 Action Correspondence on a Hamiltonian simple cycle c):
    Given a simple cycle `c` of length `n ≥ 2`, if there exist `i ≠ j` in `Fin n` with
    `(c.get i).2 = (c.get j).2` (same action of P1) and `M2.out (c.get i).1 ≠ M2.out (c.get j).1`
    (different outputs of M2), then there exists an `(n - 1)`-state Moore machine `M1'`
    achieving the EXACT same payoff `walkWeight g M2 c / n` against `M2.restart (c.get 0).1`! -/
theorem merge_same_action_diff_opp (g : PDParams) {n : Nat} (hn : 2 ≤ n) (M2 : Moore n)
    {c : List (Fin n × Action)} (hc : IsClosedWalk M2 c) (hclen : c.length = n)
    (i j : Fin n) (hij : i ≠ j)
    (hact : (c.get ⟨i.val, by omega⟩).2 = (c.get ⟨j.val, by omega⟩).2)
    (hopp : M2.out (c.get ⟨i.val, by omega⟩).1 ≠ M2.out (c.get ⟨j.val, by omega⟩).1) :
    ∃ M1' : Moore (n - 1),
      Q.eqv (payoff1 g M1' (M2.restart (c.get ⟨0, by omega⟩).1))
            ⟨walkWeight g M2 c, n, by omega⟩ := by
  -- WLOG assume i.val < j.val (swap if needed)
  suffices hlt_case : ∀ (a b : Fin n), a.val < b.val →
      (c.get ⟨a.val, by omega⟩).2 = (c.get ⟨b.val, by omega⟩).2 →
      M2.out (c.get ⟨a.val, by omega⟩).1 ≠ M2.out (c.get ⟨b.val, by omega⟩).1 →
      ∃ M1' : Moore (n - 1),
        Q.eqv (payoff1 g M1' (M2.restart (c.get ⟨0, by omega⟩).1))
              ⟨walkWeight g M2 c, n, by omega⟩ by
    rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
    · exact hlt_case i j h hact hopp
    · exact hlt_case j i h hact.symm hopp.symm
  intro a b hab hact_ab hopp_ab
  -- Map `Fin n → Fin (n - 1)` merging `b` into `a`:
  --   k < b   ↦ k
  --   k = b   ↦ a
  --   k > b   ↦ k - 1
  let proj : Fin n → Fin (n - 1) := fun k =>
    if h1 : k.val < b.val then ⟨k.val, by omega⟩
    else if h2 : k.val = b.val then ⟨a.val, by omega⟩
    else ⟨k.val - 1, by omega⟩
  -- Right inverse for k ≠ b: `lift : Fin (n - 1) → Fin n`
  --   r < b   ↦ r
  --   r ≥ b   ↦ r + 1
  let lift : Fin (n - 1) → Fin n := fun r =>
    if h : r.val < b.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
  have hproj_lift : ∀ r : Fin (n - 1), proj (lift r) = r := by
    intro r; dsimp only [proj, lift]
    split
    · rename_i h; dsimp only
    · rename_i h
      have h1 : ¬ (r.val + 1 < b.val) := by omega
      have h2 : ¬ (r.val + 1 = b.val) := by omega
      simp only [h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
  have hlift_proj_ne : ∀ k : Fin n, k ≠ b → lift (proj k) = k := by
    intro k hne; dsimp only [proj, lift]
    split
    · rename_i h; dsimp only
    · rename_i h1
      have h2 : k.val ≠ b.val := fun he => hne (Fin.ext he)
      have h3 : ¬ (k.val - 1 < b.val) := by omega
      simp only [h2, h3, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
  let nextIdx : Fin n → Fin n := fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let oa : Action := M2.out (c.get ⟨a.val, by omega⟩).1
  let M1' : Moore (n - 1) := {
    n_pos := by omega
    init := proj ⟨0, by omega⟩
    out := fun r => (c.get ⟨(lift r).val, by omega⟩).2
    trans := fun r act =>
      if r = proj a then
        if act = oa then proj (nextIdx a) else proj (nextIdx b)
      else proj (nextIdx (lift r))
  }
  have hproj_b : proj b = proj a := by
    dsimp only [proj]
    have hnb : ¬ (b.val < b.val) := by omega
    simp only [hnb, hab, ↓reduceDIte]
  have hab_ne : a ≠ b := fun h => by have hv := congrArg Fin.val h; omega
  have hout_proj : ∀ k : Fin n, M1'.out (proj k) = (c.get ⟨k.val, by omega⟩).2 := by
    intro k
    by_cases hkb : k = b
    · rw [hkb]
      have hl : lift (proj b) = a := by rw [hproj_b, hlift_proj_ne a hab_ne]
      change (c.get ⟨(lift (proj b)).val, by omega⟩).2 = _
      have hget : c.get ⟨(lift (proj b)).val, by omega⟩ = c.get ⟨a.val, by omega⟩ := by
        congr 1; exact Fin.ext (congrArg (Fin.val (n := n)) hl)
      rw [hget]; exact hact_ab
    · change (c.get ⟨(lift (proj k)).val, by omega⟩).2 = _
      have hget : c.get ⟨(lift (proj k)).val, by omega⟩ = c.get ⟨k.val, by omega⟩ := by
        congr 1; exact Fin.ext (congrArg (Fin.val (n := n)) (hlift_proj_ne k hkb))
      rw [hget]
  have htrans_proj : ∀ k : Fin n,
      M1'.trans (proj k) (M2.out (c.get ⟨k.val, by omega⟩).1) = proj (nextIdx k) := by
    intro k
    change (if proj k = proj a then
              if M2.out (c.get ⟨k.val, by omega⟩).1 = oa then proj (nextIdx a) else proj (nextIdx b)
            else proj (nextIdx (lift (proj k)))) = proj (nextIdx k)
    by_cases hka : k = a
    · rw [hka]; simp [oa]
    · by_cases hkb : k = b
      · rw [hkb, ite_eq_left hproj_b, ite_eq_right (Ne.symm hopp_ab)]
      · have hne : proj k ≠ proj a := by
          intro heq
          have hl := congrArg lift heq
          rw [hlift_proj_ne k hkb, hlift_proj_ne a hab_ne] at hl
          exact hka hl
        rw [ite_eq_right hne, hlift_proj_ne k hkb]
  have hrun : ∀ t, run M1' (M2.restart (c.get ⟨0, by omega⟩).1) (M1'.init, (M2.restart (c.get ⟨0, by omega⟩).1).init) t =
      (proj ⟨t % n, Nat.mod_lt _ (by omega)⟩, (c.get ⟨t % n, by have := Nat.mod_lt t (by omega : 0 < n); omega⟩).1) := by
    intro t
    induction t with
    | zero => simp [run, M1', Moore.restart, Nat.zero_mod]
    | succ t ih =>
      rw [run, ih]
      simp only [step, Moore.restart]
      have hmod : (t % n + 1) % n = (t + 1) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      apply Prod.ext
      · dsimp only
        rw [htrans_proj ⟨t % n, Nat.mod_lt _ (by omega)⟩]
        congr 1; apply Fin.ext; exact hmod
      · dsimp only
        rw [hout_proj ⟨t % n, Nat.mod_lt _ (by omega)⟩]
        by_cases hlast : t % n + 1 < n
        · have hmod2 : (t + 1) % n = t % n + 1 := by rw [← hmod, Nat.mod_eq_of_lt hlast]
          have hw1 : IsWalk M2 c := by cases c with | nil => simp at hclen; omega | cons _ _ => exact hc.1
          rw [walk_get_trans M2 hw1 (t % n) (by omega)]
          exact congrArg (fun idx => (c.get idx).1) (Fin.ext hmod2.symm)
        · have heq : t % n = n - 1 := by have := Nat.mod_lt t (by omega : 0 < n); omega
          have hmod2 : (t + 1) % n = 0 := by
            rw [← hmod, heq]
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          have hget_eq : c.get ⟨t % n, by have := Nat.mod_lt t (by omega : 0 < n); omega⟩ = c.get ⟨c.length - 1, by omega⟩ := by
            congr 1; apply Fin.ext; dsimp only; omega
          rw [hget_eq, closedWalk_last_trans M2 hc (by omega)]
          exact congrArg (fun idx => (c.get idx).1) (Fin.ext hmod2.symm)
  refine ⟨M1', ?_⟩
  have hcyc : run M1' (M2.restart (c.get ⟨0, by omega⟩).1) (M1'.init, (M2.restart (c.get ⟨0, by omega⟩).1).init) (0 + n) =
      run M1' (M2.restart (c.get ⟨0, by omega⟩).1) (M1'.init, (M2.restart (c.get ⟨0, by omega⟩).1).init) 0 := by
    rw [Nat.zero_add, hrun n, hrun 0]; simp [Nat.mod_self]
  have hEq := payoff1_eqv_of_cycle g M1' (M2.restart (c.get ⟨0, by omega⟩).1) (by omega : 0 < n) hcyc
  have hsum : segSum (stagePay1 g M1' (M2.restart (c.get ⟨0, by omega⟩).1) (M1'.init, (M2.restart (c.get ⟨0, by omega⟩).1).init)) 0 n =
      walkWeight g M2 c := by
    rw [walkWeight_eq_segSum]
    have hcl_seg : segSum (fun i => if hi : i < c.length then g.u1 (c.get ⟨i, hi⟩).2 (M2.out (c.get ⟨i, hi⟩).1) else 0) 0 c.length =
        segSum (fun i => if hi : i < c.length then g.u1 (c.get ⟨i, hi⟩).2 (M2.out (c.get ⟨i, hi⟩).1) else 0) 0 n :=
      congrArg (segSum _ 0) hclen
    rw [hcl_seg]
    apply segSum_congr; intro i hi
    have hic : i < c.length := by omega
    simp only [stagePay1, Nat.zero_add, hic, ↓reduceDIte]
    rw [hrun i, hout_proj ⟨i % n, Nat.mod_lt _ (by omega)⟩]
    simp only [Moore.restart]
    have hmi : i % n = i := Nat.mod_eq_of_lt hi
    have hget_i : c.get ⟨i % n, by omega⟩ = c.get ⟨i, hic⟩ := by congr 1; exact Fin.ext hmi
    rw [hget_i]
  rw [hsum] at hEq
  exact hEq

/-- State-Merge Lemma 2 (Case A of the main upper bound):
    Given a simple cycle `c` of length `n ≥ 2` and index `u : Fin n` such that:
      - at `u`: P1 plays `D`, M2 outputs `C`, AND `M2.trans q_u C = q_{u+1}`
      - at `u+1`: P1 plays `C`, M2 outputs `D`,
    then merging `u` and `u+1` into a single `C`-output state yields an `(n - 1)`-state
    Moore machine `M1'` achieving payoff `(walkWeight g M2 c - (T - R)) / n` against
    `M2.restart q_u`! -/
theorem merge_DC_CD_deviation (g : PDParams) {n : Nat} (hn : 2 ≤ n) (M2 : Moore n)
    {c : List (Fin n × Action)} (hc : IsClosedWalk M2 c) (hclen : c.length = n)
    (u : Fin n)
    (hu_act : (c.get ⟨u.val, by omega⟩).2 = .D)
    (hu_opp : M2.out (c.get ⟨u.val, by omega⟩).1 = .C)
    (hu1_act : (c.get ⟨(u.val + 1) % n, by have := Nat.mod_lt (u.val + 1) (by omega : 0 < n); omega⟩).2 = .C)
    (hu1_opp : M2.out (c.get ⟨(u.val + 1) % n, by have := Nat.mod_lt (u.val + 1) (by omega : 0 < n); omega⟩).1 = .D)
    (hjump : M2.trans (c.get ⟨u.val, by omega⟩).1 .C = (c.get ⟨(u.val + 1) % n, by have := Nat.mod_lt (u.val + 1) (by omega : 0 < n); omega⟩).1) :
    ∃ M1' : Moore (n - 1),
      Q.eqv (payoff1 g M1' (M2.restart (c.get ⟨0, by omega⟩).1))
            ⟨walkWeight g M2 c - (g.T - g.R), n, by omega⟩ := by
  -- Build the modified walk `c'` identical to `c` except at index `u` where action is `C`!
  -- Because `M2.trans q_u C = q_{u+1}`, `c'` is STILL a closed walk of length `n` in `M2`!
  -- AND in `c'`, at `u` P1 plays `C` (M2 plays `C`), at `u+1` P1 plays `C` (M2 plays `D`)!
  -- SO WE JUST APPLY `merge_same_action_diff_opp` TO `c'`!!
  -- WAIT A SECOND!! THAT'S LITERALLY 15 LINES!!
  have hn_pos : 0 < n := by omega
  let c' : List (Fin n × Action) :=
    (List.range n).map (fun k =>
      let e := c.get ⟨k % n, by have := Nat.mod_lt k hn_pos; omega⟩
      if k = u.val then (e.1, .C) else e)
  have hc'_len : c'.length = n := by simp [c']
  have hc'_get : ∀ k (hk : k < n), c'.get ⟨k, by omega⟩ =
      if k = u.val then ((c.get ⟨k, by omega⟩).1, .C) else c.get ⟨k, by omega⟩ := by
    intro k hk
    simp only [c', List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have hm : k % n = k := Nat.mod_eq_of_lt hk
    simp [hm]
  have hc'_closed : IsClosedWalk M2 c' := by
    have hstep_tr : ∀ k (hk : k < n),
        M2.trans (c'.get ⟨k, by omega⟩).1 (c'.get ⟨k, by omega⟩).2 =
          (c'.get ⟨(k + 1) % n, by have := Nat.mod_lt (k + 1) hn_pos; omega⟩).1 := by
      intro k hk
      rw [hc'_get k hk, hc'_get ((k + 1) % n) (Nat.mod_lt _ hn_pos)]
      have hfst_next : (if (k + 1) % n = u.val then ((c.get ⟨(k + 1) % n, by have := Nat.mod_lt (k + 1) hn_pos; omega⟩).1, Action.C)
                        else c.get ⟨(k + 1) % n, by have := Nat.mod_lt (k + 1) hn_pos; omega⟩).1 =
                       (c.get ⟨(k + 1) % n, by have := Nat.mod_lt (k + 1) hn_pos; omega⟩).1 := by
        split <;> rfl
      rw [hfst_next]
      by_cases hku : k = u.val
      · subst hku; simp only [↓reduceIte]; exact hjump
      · simp only [hku, ↓reduceIte]
        by_cases hlast : k + 1 < n
        · have hm : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt hlast
          have hw1 : IsWalk M2 c := by cases c with | nil => simp at hclen; omega | cons _ _ => exact hc.1
          have htr := walk_get_trans M2 hw1 k (by omega)
          rw [htr]; exact congrArg (fun idx => (c.get idx).1) (Fin.ext hm.symm)
        · have heq : k = n - 1 := by omega
          have hm : (k + 1) % n = 0 := by
            have : k + 1 = n := by omega
            rw [this, Nat.mod_self]
          have hget_eq : c.get ⟨k, by omega⟩ = c.get ⟨c.length - 1, by omega⟩ := by
            congr 1; apply Fin.ext; dsimp only; omega
          rw [hget_eq, closedWalk_last_trans M2 hc (by omega)]
          exact congrArg (fun idx => (c.get idx).1) (Fin.ext hm.symm)
    have hwalk : ∀ (s len : Nat), s + len ≤ n →
        IsWalk M2 ((List.range len).map (fun i => c'.get ⟨(s + i) % n, by have := Nat.mod_lt (s + i) hn_pos; omega⟩)) := by
      intro s len hsl
      induction len generalizing s with
      | zero => simp [IsWalk]
      | succ len ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        cases len with
        | zero => simp [IsWalk]
        | succ len2 =>
          have hmap : (List.range (len2 + 1)).map ((fun i => c'.get ⟨(s + i) % n, by have := Nat.mod_lt (s + i) hn_pos; omega⟩) ∘ Nat.succ) =
              (List.range (len2 + 1)).map (fun i => c'.get ⟨((s + 1) + i) % n, by have := Nat.mod_lt ((s + 1) + i) hn_pos; omega⟩) := by
            apply List.map_congr_left; intro i _; simp only [Function.comp_apply]
            have ha : (s + (i + 1)) % n = (s + 1 + i) % n := by congr 1; omega
            exact congrArg c'.get (Fin.ext ha)
          rw [hmap]
          have ih' := ih (s + 1) (by omega)
          rw [List.range_succ_eq_map, List.map_cons] at ih' ⊢
          refine ⟨?_, ih'⟩
          have htr := hstep_tr s (by omega)
          have hms : (s + 0) % n = s := by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
          have hms2 : s % n = s := Nat.mod_eq_of_lt (by omega)
          have hm1 : (s + 1 + 0) % n = (s + 1) % n := by rw [Nat.add_zero]
          simpa [hms, hms2, hm1] using htr
    have hself : c' = (List.range n).map (fun i => c'.get ⟨(0 + i) % n, by have := Nat.mod_lt (0 + i) hn_pos; omega⟩) := by
      apply List.ext_get (by simp [hc'_len])
      intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
      congr 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hw_c' : IsWalk M2 c' := hself ▸ hwalk 0 n (by omega)
    cases hce : c' with
    | nil => simp [hce] at hc'_len; omega
    | cons hd tl =>
      refine ⟨hce ▸ hw_c', ?_⟩
      have hhd : hd = c'.get ⟨0, by omega⟩ := by
        have h0 : c'.get ⟨0, by omega⟩ = hd := by simp [hce]
        exact h0.symm
      have hlast : (hd :: tl).getLast? = some (c'.get ⟨n - 1, by omega⟩) := by
        rw [← hce, List.getLast?_eq_some_getLast (by intro h; simp [h] at hc'_len; omega)]
        congr 1; rw [List.getLast_eq_getElem, List.get_eq_getElem]; simp only [hc'_len]
      rw [hlast, hhd]
      dsimp only
      have htr := hstep_tr (n - 1) (by omega)
      have hm : (n - 1 + 1) % n = 0 := by
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      simpa [hm] using htr
  -- Compute walkWeight g M2 c' = walkWeight g M2 c - (T - R)
  have hwt_c' : walkWeight g M2 c' = walkWeight g M2 c - (g.T - g.R) := by
    rw [walkWeight_eq_segSum, walkWeight_eq_segSum]
    let f1 : Nat → Int := fun i => if hi : i < c'.length then g.u1 (c'.get ⟨i, hi⟩).2 (M2.out (c'.get ⟨i, hi⟩).1) else 0
    let f2 : Nat → Int := fun i => if hi : i < c.length then g.u1 (c.get ⟨i, hi⟩).2 (M2.out (c.get ⟨i, hi⟩).1) else 0
    change segSum f1 0 c'.length = segSum f2 0 c.length - (g.T - g.R)
    rw [hc'_len, hclen]
    have hsplit : ∀ (f : Nat → Int), segSum f 0 n = segSum f 0 u.val + f u.val + segSum f (u.val + 1) (n - u.val - 1) := by
      intro f
      have h1 : n = u.val + (1 + (n - u.val - 1)) := by omega
      conv => lhs; arg 3; rw [h1]
      rw [segSum_add, segSum_add]
      have h0 : segSum f (0 + u.val) 1 = f u.val := by simp [segSum]
      rw [h0]; simp only [Nat.zero_add]; omega
    rw [hsplit f1, hsplit f2]
    have hpre : segSum f1 0 u.val = segSum f2 0 u.val := by
      apply segSum_congr; intro i hi
      have hin : i < n := by omega
      have h1 : i < c'.length := by omega
      have h2 : i < c.length := by omega
      simp only [f1, f2, Nat.zero_add, h1, h2, ↓reduceDIte]
      rw [hc'_get i hin, ite_eq_right (by omega)]
    have hpost : segSum f1 (u.val + 1) (n - u.val - 1) = segSum f2 (u.val + 1) (n - u.val - 1) := by
      apply segSum_congr; intro i hi
      have hin : u.val + 1 + i < n := by omega
      have h1 : u.val + 1 + i < c'.length := by omega
      have h2 : u.val + 1 + i < c.length := by omega
      simp only [f1, f2, h1, h2, ↓reduceDIte]
      rw [hc'_get (u.val + 1 + i) hin, ite_eq_right (by omega)]
    have hmid1 : f1 u.val = g.R := by
      have h1 : u.val < c'.length := by omega
      simp only [f1, h1, ↓reduceDIte, hc'_get u.val u.isLt, ↓reduceIte, hu_opp, PDParams.u1]
    have hmid2 : f2 u.val = g.T := by
      have h2 : u.val < c.length := by omega
      simp only [f2, h2, ↓reduceDIte, hu_act, hu_opp, PDParams.u1]
    rw [hpre, hpost, hmid1, hmid2]; omega
  -- Apply `merge_same_action_diff_opp` to `c'` at indices `u` and `u+1 mod n`!
  let u1 : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hne : u ≠ u1 := by
    intro heq
    have hv : u.val = (u.val + 1) % n := congrArg Fin.val heq
    by_cases hlast : u.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : u.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hact' : (c'.get ⟨u.val, by omega⟩).2 = (c'.get ⟨u1.val, by omega⟩).2 := by
    rw [hc'_get u.val u.isLt, ite_eq_left rfl, hc'_get u1.val u1.isLt, ite_eq_right (fun h => hne (Fin.ext h.symm))]
    exact hu1_act.symm
  have hopp' : M2.out (c'.get ⟨u.val, by omega⟩).1 ≠ M2.out (c'.get ⟨u1.val, by omega⟩).1 := by
    rw [hc'_get u.val u.isLt, ite_eq_left rfl, hc'_get u1.val u1.isLt, ite_eq_right (fun h => hne (Fin.ext h.symm))]
    dsimp only [u1]
    rw [hu_opp, hu1_opp]; decide
  rcases merge_same_action_diff_opp g hn M2 hc'_closed hc'_len u u1 hne hact' hopp' with ⟨M1', hpay'⟩
  have hq0 : (c'.get ⟨0, by omega⟩).1 = (c.get ⟨0, by omega⟩).1 := by
    rw [hc'_get 0 (by omega)]; split <;> rfl
  rw [hq0, hwt_c'] at hpay'
  exact ⟨M1', hpay'⟩

/-! ### Section 10: Shortcut Cycle Construction & Rubinstein Off-Diagonal Theorem -/

/-- Build the shortcut closed walk `Γ(c, j, u, a_alt)` from index `j` around `c` to `u`,
    replacing the action at `u` by `a_alt`, assuming `M2.trans q_u a_alt = q_j`.
    Its length is `L = arcLen n j u ∈ [1, n]`, and its weight is
    `arcSum(c) - u1(a_u, out(q_u)) + u1(a_alt, out(q_u))`. -/
def shortcutWalk {n : Nat} (c : List (Fin n × Action)) (hclen : c.length = n) (hn : 0 < n)
    (j u : Fin n) (a_alt : Action) : List (Fin n × Action) :=
  let L := arcLen n j.val u.val
  (List.range L).map (fun i =>
    let idx := (j.val + i) % n
    let e := c.get ⟨idx, by have := Nat.mod_lt (j.val + i) hn; omega⟩
    if i = L - 1 then (e.1, a_alt) else e)

theorem arcLen_pos (n j u : Nat) : 0 < arcLen n j u := by
  unfold arcLen; omega

theorem arcLen_le {n : Nat} (hn : 0 < n) (j u : Nat) : arcLen n j u ≤ n := by
  unfold arcLen; have := Nat.mod_lt (u + n - j) hn; omega

theorem arcLen_end_mod {n : Nat} (hn : 0 < n) (j u : Fin n) :
    (j.val + (arcLen n j.val u.val - 1)) % n = u.val := by
  unfold arcLen
  have h1 : (u.val + n - j.val) % n + 1 - 1 = (u.val + n - j.val) % n := by omega
  rw [h1]
  by_cases hju : j.val ≤ u.val
  · have h2 : u.val + n - j.val = (u.val - j.val) + n := by omega
    have hlt : u.val - j.val < n := by have := u.isLt; omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h3 : j.val + (u.val - j.val) = u.val := by omega
    rw [h3, Nat.mod_eq_of_lt u.isLt]
  · have h2 : u.val + n - j.val < n := by omega
    rw [Nat.mod_eq_of_lt h2]
    have h3 : j.val + (u.val + n - j.val) = u.val + n := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]

theorem arcLen_lt_of_ne_next {n : Nat} (hn : 0 < n) (j u : Fin n)
    (hne : j.val ≠ (u.val + 1) % n) : arcLen n j.val u.val < n := by
  have hle := arcLen_le hn j.val u.val
  apply Classical.byContradiction; intro hge
  have heq : arcLen n j.val u.val = n := by omega
  -- Then (j + (n - 1)) % n = u => (u + 1) % n = j!
  have hend := arcLen_end_mod hn j u
  rw [heq] at hend
  have h1 : (u.val + 1) % n = ((j.val + (n - 1)) % n + 1) % n := by rw [hend]
  conv at h1 => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : j.val + (n - 1) + 1 = j.val + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at h1
  exact hne h1.symm

theorem shortcutWalk_length {n : Nat} (c : List (Fin n × Action)) (hclen : c.length = n) (hn : 0 < n)
    (j u : Fin n) (a_alt : Action) :
    (shortcutWalk c hclen hn j u a_alt).length = arcLen n j.val u.val := by
  simp [shortcutWalk]

theorem shortcutWalk_closed {n : Nat} (M2 : Moore n) {c : List (Fin n × Action)}
    (hc : IsClosedWalk M2 c) (hclen : c.length = n) (hn : 0 < n)
    (j u : Fin n) (a_alt : Action)
    (hjump : M2.trans (c.get ⟨u.val, by omega⟩).1 a_alt = (c.get ⟨j.val, by omega⟩).1) :
    IsClosedWalk M2 (shortcutWalk c hclen hn j u a_alt) := by
  let L := arcLen n j.val u.val
  have hL_pos : 0 < L := arcLen_pos n j.val u.val
  let sw := shortcutWalk c hclen hn j u a_alt
  have hsw_len : sw.length = L := shortcutWalk_length c hclen hn j u a_alt
  have hc_step : ∀ k (hk : k < n),
      M2.trans (c.get ⟨k, by omega⟩).1 (c.get ⟨k, by omega⟩).2 =
        (c.get ⟨(k + 1) % n, by have := Nat.mod_lt (k + 1) hn; omega⟩).1 := by
    intro k hk
    by_cases hlast : k + 1 < n
    · have hm : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt hlast
      have hw1 : IsWalk M2 c := by cases c with | nil => simp at hclen; omega | cons _ _ => exact hc.1
      have htr := walk_get_trans M2 hw1 k (by omega)
      rw [htr]; exact congrArg (fun idx => (c.get idx).1) (Fin.ext hm.symm)
    · have hm : (k + 1) % n = 0 := by
        have : k + 1 = n := by omega
        rw [this, Nat.mod_self]
      have hget_eq : c.get ⟨k, by omega⟩ = c.get ⟨c.length - 1, by omega⟩ := by
        congr 1; apply Fin.ext; dsimp only; omega
      rw [hget_eq, closedWalk_last_trans M2 hc (by omega)]
      exact congrArg (fun idx => (c.get idx).1) (Fin.ext hm.symm)
  let item : Nat → Fin n × Action := fun t =>
    let e := c.get ⟨(j.val + t) % n, by have := Nat.mod_lt (j.val + t) hn; omega⟩
    if t = L - 1 then (e.1, a_alt) else e
  have hitem_fst : ∀ t, (item t).1 = (c.get ⟨(j.val + t) % n, by have := Nat.mod_lt (j.val + t) hn; omega⟩).1 := by
    intro t; dsimp only [item]; split <;> rfl
  have hitem_ne : ∀ t, t ≠ L - 1 → item t = c.get ⟨(j.val + t) % n, by have := Nat.mod_lt (j.val + t) hn; omega⟩ := by
    intro t ht; dsimp only [item]; simp only [ht, ↓reduceIte]
  have hwalk : ∀ (s len : Nat), s + len ≤ L →
      IsWalk M2 ((List.range len).map (fun i => item (s + i))) := by
    intro s len hsl
    induction len generalizing s with
    | zero => simp [IsWalk]
    | succ len ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      cases len with
      | zero => simp [IsWalk]
      | succ len2 =>
        have hmap : (List.range (len2 + 1)).map ((fun i => item (s + i)) ∘ Nat.succ) =
            (List.range (len2 + 1)).map (fun i => item ((s + 1) + i)) := by
          apply List.map_congr_left; intro i _; simp only [Function.comp_apply]
          have ha : s + (i + 1) = (s + 1) + i := by omega
          rw [ha]
        rw [hmap]
        have ih' := ih (s + 1) (by omega)
        rw [List.range_succ_eq_map, List.map_cons] at ih' ⊢
        refine ⟨?_, ih'⟩
        change M2.trans (item s).1 (item s).2 = (item (s + 1)).1
        rw [hitem_ne s (by omega), hitem_fst (s + 1)]
        have htr := hc_step ((j.val + s) % n) (Nat.mod_lt _ hn)
        have hidx_eq : ((j.val + s) % n + 1) % n = (j.val + (s + 1)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hgoal_eq : (c.get ⟨((j.val + s) % n + 1) % n, by have := Nat.mod_lt ((j.val + s) % n + 1) hn; omega⟩).1 =
            (c.get ⟨(j.val + (s + 1)) % n, by have := Nat.mod_lt (j.val + (s + 1)) hn; omega⟩).1 :=
          congrArg (fun idx => (c.get idx).1) (Fin.ext hidx_eq)
        exact htr.trans hgoal_eq
  have hsw_walk : IsWalk M2 sw := by
    simpa [sw, shortcutWalk, item] using hwalk 0 L (by omega)
  change IsClosedWalk M2 sw
  cases hswe : sw with
  | nil => simp [hswe] at hsw_len; omega
  | cons hd tl =>
    refine ⟨hswe ▸ hsw_walk, ?_⟩
    have hhd : hd.1 = (c.get ⟨j.val, by omega⟩).1 := by
      have h0 : sw.get ⟨0, by omega⟩ = hd := by simp [hswe]
      rw [← h0]; simp only [sw, shortcutWalk, List.get_eq_getElem, List.getElem_map, List.getElem_range]
      have hm : (j.val + 0) % n = j.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
      split <;> exact congrArg (fun idx => (c.get idx).1) (Fin.ext hm)
    have hlast : (hd :: tl).getLast? = some ((c.get ⟨u.val, by omega⟩).1, a_alt) := by
      rw [← hswe, List.getLast?_eq_some_getLast (by intro h; simp [h] at hsw_len; omega)]
      congr 1; rw [List.getLast_eq_getElem]
      simp only [sw, shortcutWalk, List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range, ↓reduceIte]
      have hend := arcLen_end_mod hn j u
      change ((c.get ⟨(j.val + (L - 1)) % n, _⟩).1, a_alt) = _
      exact congrArg (fun idx => ((c.get idx).1, a_alt)) (Fin.ext hend)
    rw [hlast, hhd]
    dsimp only
    exact hjump

theorem shortcutWalk_head_state {n : Nat} (c : List (Fin n × Action)) (hclen : c.length = n) (hn : 0 < n)
    (j u : Fin n) (a_alt : Action) :
    ((shortcutWalk c hclen hn j u a_alt).get ⟨0, by rw [shortcutWalk_length]; exact arcLen_pos n j.val u.val⟩).1 =
      (c.get ⟨j.val, by omega⟩).1 := by
  simp only [shortcutWalk, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  have hm : (j.val + 0) % n = j.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
  split <;> exact congrArg (fun idx => (c.get idx).1) (Fin.ext hm)

theorem shortcutWalk_weight (g : PDParams) {n : Nat} (M2 : Moore n)
    (c : List (Fin n × Action)) (hclen : c.length = n) (hn : 0 < n)
    (j u : Fin n) (a_alt : Action) :
    let f : Fin n → Int := fun k => g.u1 (c.get ⟨k.val, by omega⟩).2 (M2.out (c.get ⟨k.val, by omega⟩).1)
    walkWeight g M2 (shortcutWalk c hclen hn j u a_alt) =
      arcSum n f hn j.val u.val -
        g.u1 (c.get ⟨u.val, by omega⟩).2 (M2.out (c.get ⟨u.val, by omega⟩).1) +
        g.u1 a_alt (M2.out (c.get ⟨u.val, by omega⟩).1) := by
  intro f
  let L := arcLen n j.val u.val
  have hsw_len : (shortcutWalk c hclen hn j u a_alt).length = L := shortcutWalk_length c hclen hn j u a_alt
  rw [walkWeight_eq_segSum_of_len g M2 _ hsw_len]
  have hL_pos : 0 < L := arcLen_pos n j.val u.val
  have hL_eq : L = (L - 1) + 1 := by omega
  unfold arcSum
  change segSum _ 0 L = segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn⟩) j.val L - _ + _
  conv => lhs; arg 3; rw [hL_eq]
  conv => rhs; arg 1; arg 1; arg 3; rw [hL_eq]
  simp only [segSum]
  have hpre : segSum (fun i => if hi : i < L then
        g.u1 ((shortcutWalk c hclen hn j u a_alt).get ⟨i, hsw_len ▸ hi⟩).2 (M2.out ((shortcutWalk c hclen hn j u a_alt).get ⟨i, hsw_len ▸ hi⟩).1) else 0) 0 (L - 1) =
      segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn⟩) j.val (L - 1) := by
    apply segSum_congr; intro i hi
    have hiL : i < L := by omega
    simp only [Nat.zero_add, hiL, ↓reduceDIte, shortcutWalk, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have hne : i ≠ arcLen n j.val u.val - 1 := by omega
    simp only [hne, ↓reduceIte, f, List.get_eq_getElem]
  rw [hpre]
  have hlast_lt : L - 1 < L := by omega
  simp only [Nat.zero_add, hlast_lt, ↓reduceDIte, shortcutWalk, List.get_eq_getElem, List.getElem_map, List.getElem_range, L, ↓reduceIte]
  have hend := arcLen_end_mod hn j u
  have hfin : (⟨(j.val + (arcLen n j.val u.val - 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) = u := Fin.ext hend
  have hf_end : f ⟨(j.val + (arcLen n j.val u.val - 1)) % n, Nat.mod_lt _ hn⟩ =
      g.u1 (c.get ⟨u.val, by omega⟩).2 (M2.out (c.get ⟨u.val, by omega⟩).1) := by
    rw [hfin]
  rw [hf_end]
  simp only [hend, List.get_eq_getElem]
  omega

/-- Every Hamiltonian simple cycle `c` of mean `payoff1` in a positive-cost SPE (with n ≥ 2)
    is purely off-diagonal: at every index k, M2.out q_k = (a_k).flip, and both (C,D) and (D,C) occur! -/
theorem spe_hamiltonian_off_diagonal (g : PDParams) (lam : Q) (hpos : Q.pos lam)
    {n : Nat} (hn : 2 ≤ n) (M1 M2 : Moore n) (hspe : IsSPE g lam M1 M2)
    {c : List (Fin n × Action)} (hsc : IsSimpleCycle M2 c) (hclen : c.length = n)
    (hreach_all : ∀ k : Fin n, ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (c.get ⟨k.val, by omega⟩).1)
    (hmean : Q.eqv ⟨walkWeight g M2 c, n, by omega⟩ (payoff1 g M1 M2)) :
    (∀ k : Fin n, M2.out (c.get ⟨k.val, by omega⟩).1 = (c.get ⟨k.val, by omega⟩).2.flip) ∧
    (∃ k : Fin n, (c.get ⟨k.val, by omega⟩).2 = .C) ∧
    (∃ k : Fin n, (c.get ⟨k.val, by omega⟩).2 = .D) := by
  have hn_pos : 0 < n := by omega
  -- Step 1: 1-to-1 action correspondence (for any i, j: a_i = a_j → b_i = b_j)
  have h1to1 : ∀ i j : Fin n,
      (c.get ⟨i.val, by omega⟩).2 = (c.get ⟨j.val, by omega⟩).2 →
      M2.out (c.get ⟨i.val, by omega⟩).1 = M2.out (c.get ⟨j.val, by omega⟩).1 := by
    intro i j hact
    apply Classical.byContradiction; intro hopp
    have hij : i ≠ j := fun h => hopp (by rw [h])
    rcases merge_same_action_diff_opp g hn M2 hsc.1 hclen i j hij hact hopp with ⟨M1', hpay'⟩
    -- Contradicts SPE at q_0 (M1' has n-1 < n states and same payoff = payoff1!)
    rcases hreach_all ⟨0, hn_pos⟩ with ⟨t, ht⟩
    have hne := (hspe t).1 (n - 1) M1'
    have hpay'' : Q.eqv (payoff1 g M1' (M2.restart (run M1 M2 (M1.init, M2.init) t).2)) ⟨walkWeight g M2 c, n, by omega⟩ := by
      rw [ht]; exact hpay'
    have hpeq := Q.eqv_trans hpay'' hmean
    have h1 := Q.sub_eqv_congr (Q.eqv_symm hpeq) (Q.eqv_refl (Q.mul lam (Q.ofNat (n - 1))))
    have h2 := Q.sub_eqv_congr (payoff1_restart_eqv g M1 M2 t) (Q.eqv_refl (Q.mul lam (Q.ofNat n)))
    have hle := Q.le_trans (Q.le_of_eqv h1) (Q.le_trans hne (Q.le_of_eqv h2))
    -- payoff1 - (n-1)*lam ≤ payoff1 - n*lam contradicts lam > 0!
    simp only [Q.le, Q.sub, Q.mul, Q.ofNat, Q.pos] at hle hpos
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at hle
    have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
    have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
    have hl : ((payoff1 g M1 M2).num * (lam.den : Int) - lam.num * ((n - 1 : Nat) : Int) * ((payoff1 g M1 M2).den : Int)) *
              (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
              (payoff1 g M1 M2).num * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
              lam.num * ((n - 1 : Nat) : Int) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    have hr : ((payoff1 g M1 M2).num * (lam.den : Int) - lam.num * (n : Int) * ((payoff1 g M1 M2).den : Int)) *
              (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
              (payoff1 g M1 M2).num * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
              lam.num * (n : Int) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    rw [hl, hr] at hle
    have hpos_prod : 0 < lam.num * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) :=
      Int.mul_pos hpos (Int.mul_pos (Int.mul_pos hdp hdp) hld)
    have hdiff : ((n - 1 : Nat) : Int) + 1 = (n : Int) := by omega
    have hmul : lam.num * (n : Int) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
        lam.num * ((n - 1 : Nat) : Int) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) +
        lam.num * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
      rw [← hdiff, Int.mul_add, Int.mul_one, Int.add_mul]
    omega
  -- Helper: cannot have all M2.out q_k = C (then M_D gets T ≥ payoff1 with 1 < n states!)
  -- and cannot have all (c.get k).2 = C and all M2.out q_k = C (then M_C gets R = payoff1 with 1 < n states!)
  have hnot_all_same_action : (∃ k : Fin n, (c.get ⟨k.val, by omega⟩).2 = .C) ∧
                              (∃ k : Fin n, (c.get ⟨k.val, by omega⟩).2 = .D) := by
    constructor
    · apply Classical.byContradiction; intro hnoC
      -- Every k has a_k = D! Then M_D (1 state) produces the EXACT SAME actions on c,
      -- wait: M_D against M2.restart q_0 follows c identically and gets payoff1 with 1 < n states!
      have hallD : ∀ k : Fin n, (c.get ⟨k.val, by omega⟩).2 = .D := by
        intro k; cases h : (c.get ⟨k.val, by omega⟩).2
        · exact absurd ⟨k, h⟩ hnoC
        · rfl
      -- Wait: M_D achieves the EXACT same run on M2.restart q_0 as walkToMoore c!
      have hrunMD : ∀ t, (run M_D (M2.restart (c.get ⟨0, by omega⟩).1) (M_D.init, (c.get ⟨0, by omega⟩).1) t).2 =
          (c.get ⟨t % n, by have := Nat.mod_lt t hn_pos; omega⟩).1 := by
        intro t
        induction t with
        | zero => simp [run, Nat.zero_mod]
        | succ t ih =>
          rw [run, step, ih]
          simp only [Moore.restart, M_D]
          have hd : Action.D = (c.get ⟨t % n, by have := Nat.mod_lt t hn_pos; omega⟩).2 :=
            (hallD ⟨t % n, Nat.mod_lt t hn_pos⟩).symm
          rw [hd]
          by_cases hlast : t % n + 1 < n
          · have hmod : (t + 1) % n = t % n + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlast]
            have hw1 : IsWalk M2 c := by cases c with | nil => simp at hclen; omega | cons _ _ => exact hsc.1.1
            rw [walk_get_trans M2 hw1 (t % n) (by omega)]
            exact congrArg (fun idx => (c.get idx).1) (Fin.ext hmod.symm)
          · have heq : t % n = n - 1 := by have := Nat.mod_lt t hn_pos; omega
            have hmod : (t + 1) % n = 0 := by
              rw [Nat.add_mod, heq, Nat.mod_eq_of_lt (by omega : 1 < n)]
              have : n - 1 + 1 = n := by omega
              rw [this, Nat.mod_self]
            have hidx : (⟨t % n, by have := Nat.mod_lt t hn_pos; omega⟩ : Fin c.length) = ⟨c.length - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx, closedWalk_last_trans M2 hsc.1 (by omega)]
            exact congrArg (fun idx => (c.get idx).1) (Fin.ext hmod.symm)
      have hcycMD : run M_D (M2.restart (c.get ⟨0, by omega⟩).1) (M_D.init, (c.get ⟨0, by omega⟩).1) (0 + n) =
          run M_D (M2.restart (c.get ⟨0, by omega⟩).1) (M_D.init, (c.get ⟨0, by omega⟩).1) 0 := by
        apply Prod.ext (Fin.ext (by omega))
        rw [Nat.zero_add, hrunMD n, hrunMD 0]; simp [Nat.mod_self]
      have hpMD := payoff1_eqv_of_cycle g M_D (M2.restart (c.get ⟨0, by omega⟩).1) hn_pos hcycMD
      have hsumMD : segSum (stagePay1 g M_D (M2.restart (c.get ⟨0, by omega⟩).1) (M_D.init, (M2.restart (c.get ⟨0, by omega⟩).1).init)) 0 n =
          walkWeight g M2 c := by
        rw [walkWeight_eq_segSum_of_len g M2 c hclen]
        apply segSum_congr; intro i hi
        simp only [stagePay1, Nat.zero_add, hi, ↓reduceDIte]
        have hinit : (M2.restart (c.get ⟨0, by omega⟩).1).init = (c.get ⟨0, by omega⟩).1 := rfl
        rw [hinit, hrunMD i]
        simp only [M_D, Moore.restart]
        have hm : i % n = i := Nat.mod_eq_of_lt hi
        have hget : c.get ⟨i % n, by have := Nat.mod_lt i hn_pos; omega⟩ = c.get ⟨i, hclen.symm ▸ hi⟩ :=
          congrArg c.get (Fin.ext hm)
        rw [hget, ← hallD ⟨i, hi⟩]
      rw [hsumMD] at hpMD
      -- Contradicts SPE (1 < n states achieving payoff1!)
      rcases hreach_all ⟨0, hn_pos⟩ with ⟨t, ht⟩
      have hne := (hspe t).1 1 M_D
      have hpMD' : Q.eqv (payoff1 g M_D (M2.restart (run M1 M2 (M1.init, M2.init) t).2)) ⟨walkWeight g M2 c, n, hn_pos⟩ := by
        rw [ht]; exact hpMD
      have hpeq := Q.eqv_trans hpMD' hmean
      have h1 := Q.sub_eqv_congr (Q.eqv_symm hpeq) (Q.eqv_refl (Q.mul lam (Q.ofNat 1)))
      have h2 := Q.sub_eqv_congr (payoff1_restart_eqv g M1 M2 t) (Q.eqv_refl (Q.mul lam (Q.ofNat n)))
      have hle := Q.le_trans (Q.le_of_eqv h1) (Q.le_trans hne (Q.le_of_eqv h2))
      simp only [Q.le, Q.sub, Q.mul, Q.ofNat, Q.pos] at hle hpos
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at hle
      have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
      have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
      have hl : ((payoff1 g M1 M2).num * (lam.den : Int) - lam.num * ((payoff1 g M1 M2).den : Int)) *
                (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
                (payoff1 g M1 M2).num * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
                lam.num * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
        rw [Int.sub_mul]; congr 1 <;> ac_rfl
      have hr : ((payoff1 g M1 M2).num * (lam.den : Int) - lam.num * (n : Int) * ((payoff1 g M1 M2).den : Int)) *
                (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
                (payoff1 g M1 M2).num * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
                lam.num * (n : Int) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
        rw [Int.sub_mul]; congr 1 <;> ac_rfl
      rw [hl, hr] at hle
      have hpos_gap : 0 < lam.num * ((n : Int) - 1) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) :=
        Int.mul_pos (Int.mul_pos hpos (by omega)) (Int.mul_pos (Int.mul_pos hdp hdp) hld)
      have hmul : lam.num * ((n : Int) - 1) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
          lam.num * (n : Int) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) -
          lam.num * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
      omega
    · apply Classical.byContradiction; intro hnoD
      -- Every k has a_k = C! Then M_C (1 state) follows c identically and gets payoff1 with 1 < n states!
      have hallC : ∀ k : Fin n, (c.get ⟨k.val, by omega⟩).2 = .C := by
        intro k; cases h : (c.get ⟨k.val, by omega⟩).2
        · rfl
        · exact absurd ⟨k, h⟩ hnoD
      have hrunMC : ∀ t, (run M_C (M2.restart (c.get ⟨0, by omega⟩).1) (M_C.init, (c.get ⟨0, by omega⟩).1) t).2 =
          (c.get ⟨t % n, by have := Nat.mod_lt t hn_pos; omega⟩).1 := by
        intro t
        induction t with
        | zero => simp [run, Nat.zero_mod]
        | succ t ih =>
          rw [run, step, ih]
          simp only [Moore.restart, M_C]
          have hc_a : Action.C = (c.get ⟨t % n, by have := Nat.mod_lt t hn_pos; omega⟩).2 :=
            (hallC ⟨t % n, Nat.mod_lt t hn_pos⟩).symm
          rw [hc_a]
          by_cases hlast : t % n + 1 < n
          · have hmod : (t + 1) % n = t % n + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlast]
            have hw1 : IsWalk M2 c := by cases c with | nil => simp at hclen; omega | cons _ _ => exact hsc.1.1
            rw [walk_get_trans M2 hw1 (t % n) (by omega)]
            exact congrArg (fun idx => (c.get idx).1) (Fin.ext hmod.symm)
          · have heq : t % n = n - 1 := by have := Nat.mod_lt t hn_pos; omega
            have hmod : (t + 1) % n = 0 := by
              rw [Nat.add_mod, heq, Nat.mod_eq_of_lt (by omega : 1 < n)]
              have : n - 1 + 1 = n := by omega
              rw [this, Nat.mod_self]
            have hidx : (⟨t % n, by have := Nat.mod_lt t hn_pos; omega⟩ : Fin c.length) = ⟨c.length - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx, closedWalk_last_trans M2 hsc.1 (by omega)]
            exact congrArg (fun idx => (c.get idx).1) (Fin.ext hmod.symm)
      have hcycMC : run M_C (M2.restart (c.get ⟨0, by omega⟩).1) (M_C.init, (c.get ⟨0, by omega⟩).1) (0 + n) =
          run M_C (M2.restart (c.get ⟨0, by omega⟩).1) (M_C.init, (c.get ⟨0, by omega⟩).1) 0 := by
        apply Prod.ext (Fin.ext (by omega))
        rw [Nat.zero_add, hrunMC n, hrunMC 0]; simp [Nat.mod_self]
      have hpMC := payoff1_eqv_of_cycle g M_C (M2.restart (c.get ⟨0, by omega⟩).1) hn_pos hcycMC
      have hsumMC : segSum (stagePay1 g M_C (M2.restart (c.get ⟨0, by omega⟩).1) (M_C.init, (M2.restart (c.get ⟨0, by omega⟩).1).init)) 0 n =
          walkWeight g M2 c := by
        rw [walkWeight_eq_segSum_of_len g M2 c hclen]
        apply segSum_congr; intro i hi
        simp only [stagePay1, Nat.zero_add, hi, ↓reduceDIte]
        have hinit : (M2.restart (c.get ⟨0, by omega⟩).1).init = (c.get ⟨0, by omega⟩).1 := rfl
        rw [hinit, hrunMC i]
        simp only [M_C, Moore.restart]
        have hm : i % n = i := Nat.mod_eq_of_lt hi
        have hget : c.get ⟨i % n, by have := Nat.mod_lt i hn_pos; omega⟩ = c.get ⟨i, hclen.symm ▸ hi⟩ :=
          congrArg c.get (Fin.ext hm)
        rw [hget, ← hallC ⟨i, hi⟩]
      rw [hsumMC] at hpMC
      rcases hreach_all ⟨0, hn_pos⟩ with ⟨t, ht⟩
      have hne := (hspe t).1 1 M_C
      have hpMC' : Q.eqv (payoff1 g M_C (M2.restart (run M1 M2 (M1.init, M2.init) t).2)) ⟨walkWeight g M2 c, n, hn_pos⟩ := by
        rw [ht]; exact hpMC
      have hpeq := Q.eqv_trans hpMC' hmean
      have h1 := Q.sub_eqv_congr (Q.eqv_symm hpeq) (Q.eqv_refl (Q.mul lam (Q.ofNat 1)))
      have h2 := Q.sub_eqv_congr (payoff1_restart_eqv g M1 M2 t) (Q.eqv_refl (Q.mul lam (Q.ofNat n)))
      have hle := Q.le_trans (Q.le_of_eqv h1) (Q.le_trans hne (Q.le_of_eqv h2))
      simp only [Q.le, Q.sub, Q.mul, Q.ofNat, Q.pos] at hle hpos
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at hle
      have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
      have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
      have hl : ((payoff1 g M1 M2).num * (lam.den : Int) - lam.num * ((payoff1 g M1 M2).den : Int)) *
                (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
                (payoff1 g M1 M2).num * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
                lam.num * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
        rw [Int.sub_mul]; congr 1 <;> ac_rfl
      have hr : ((payoff1 g M1 M2).num * (lam.den : Int) - lam.num * (n : Int) * ((payoff1 g M1 M2).den : Int)) *
                (((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
                (payoff1 g M1 M2).num * ((payoff1 g M1 M2).den : Int) * ((lam.den : Int) * (lam.den : Int)) -
                lam.num * (n : Int) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
        rw [Int.sub_mul]; congr 1 <;> ac_rfl
      rw [hl, hr] at hle
      have hpos_gap : 0 < lam.num * ((n : Int) - 1) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) :=
        Int.mul_pos (Int.mul_pos hpos (by omega)) (Int.mul_pos (Int.mul_pos hdp hdp) hld)
      have hmul : lam.num * ((n : Int) - 1) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) =
          lam.num * (n : Int) * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) -
          lam.num * (((payoff1 g M1 M2).den : Int) * ((payoff1 g M1 M2).den : Int) * (lam.den : Int)) := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
      omega
  rcases hnot_all_same_action with ⟨⟨kC, hkC⟩, ⟨kD, hkD⟩⟩
  -- Step 2: By h1to1, M2.out at all C-indices is a constant bC, and at all D-indices is a constant bD.
  -- Check the 4 cases for (bC, bD):
  --   (C, C): M2 ALWAYS outputs C => M_D gets T ≥ payoff1 with 1 < n states (contradiction)!
  --   (D, D): M2 ALWAYS outputs D => payoff1 ≤ P, contradicting spe_payoff1_gt_P!
  --   (C, D): Diagonal ((C,C) and (D,D)) => Raney maximizer u* has (C,C), shortcut on D adds T - R > 0!
  --   (D, C): Off-diagonal ((C,D) and (D,C)) => DONE!
  have hnot_bC_eq_C : M2.out (c.get ⟨kC.val, by omega⟩).1 ≠ .C := by
    intro hbC
    -- Check bD = M2.out (c.get kD).1
    cases hbD : M2.out (c.get ⟨kD.val, by omega⟩).1 with
    | C =>
      -- M2 outputs C at EVERY state in c (hence EVERY state of M2)!
      have hall_outC : ∀ q : Fin n, M2.out q = .C := by
        intro q
        have hmem : q ∈ c.map Prod.fst := nodup_fin_mem_all hsc.2 (by simp [hclen]) q
        rcases List.mem_iff_get.mp hmem with ⟨⟨idx, hidx⟩, hqeq⟩
        have hq : q = (c.get ⟨idx, by simp at hidx; exact hidx⟩).1 := by simpa using hqeq.symm
        rw [hq]
        cases ha : (c.get ⟨idx, by simp at hidx; exact hidx⟩).2
        · rw [h1to1 ⟨idx, by simp at hidx; omega⟩ kC (by rw [ha, hkC])]; exact hbC
        · rw [h1to1 ⟨idx, by simp at hidx; omega⟩ kD (by rw [ha, hkD])]; exact hbD
      -- Then M_D gets T at EVERY round, while payoff1 ≤ T (and M_D has 1 < n states)!
      have hMD_T : Q.eqv (payoff1 g M_D M2) (Q.ofInt g.T) := by
        rcases exists_eventual_cycle M_D M2 (M_D.init, M2.init) with ⟨pre, per, hper, hcyc⟩
        have hEq := payoff1_eqv_of_cycle g M_D M2 hper hcyc
        apply Q.eqv_trans hEq
        unfold Q.eqv Q.ofInt; simp only [Int.natCast_one, Int.mul_one]
        suffices h : segSum (stagePay1 g M_D M2 (M_D.init, M2.init)) pre per = (per : Int) * g.T by
          rw [Int.mul_comm]; exact h
        clear hcyc hEq hper
        induction per with
        | zero => simp [segSum]
        | succ k ih =>
          simp only [segSum]
          have hst : stagePay1 g M_D M2 (M_D.init, M2.init) (pre + k) = g.T := by
            simp only [stagePay1, M_D, hall_outC, PDParams.u1]
          simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; omega
      have hpay_le_T : Q.le (payoff1 g M1 M2) (Q.ofInt g.T) := by
        apply Q.le_trans (Q.le_of_eqv (Q.eqv_symm hmean))
        unfold Q.le Q.ofInt; simp only [Int.natCast_one, Int.mul_one]
        rw [walkWeight_eq_segSum_of_len g M2 c hclen]
        suffices h : segSum (fun i => if hi : i < n then g.u1 (c.get ⟨i, hclen.symm ▸ hi⟩).2 (M2.out (c.get ⟨i, hclen.symm ▸ hi⟩).1) else 0) 0 n ≤ (n : Int) * g.T by
          rw [Int.mul_comm]; exact h
        have : ∀ k, k ≤ n → segSum (fun i => if hi : i < n then g.u1 (c.get ⟨i, by omega⟩).2 (M2.out (c.get ⟨i, by omega⟩).1) else 0) 0 k ≤ (k : Int) * g.T := by
          intro k hk
          induction k with
          | zero => simp [segSum]
          | succ k ih =>
            simp only [segSum, Nat.zero_add]
            have hlt : k < n := by omega
            simp only [hlt, ↓reduceDIte]
            have hstep : g.u1 (c.get ⟨k, by omega⟩).2 (M2.out (c.get ⟨k, by omega⟩).1) ≤ g.T := by
              cases (c.get ⟨k, by omega⟩).2 <;> cases M2.out (c.get ⟨k, by omega⟩).1 <;>
                simp [PDParams.u1] <;> have := g.hTR <;> have := g.hRP <;> have := g.hPS <;> omega
            simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; have := ih (by omega); omega
        exact this n (Nat.le_refl n)
      -- M_D gets T - lam > payoff1 - n*lam, contradicting NE at t = 0!
      have hne : Q.le (util1 g lam M_D M2) (util1 g lam M1 M2) := by simpa only [run, Moore.restart_init] using (hspe 0).1 1 M_D
      have hle := Q.le_trans (Q.le_of_eqv (Q.sub_eqv_congr (Q.eqv_symm hMD_T) (Q.eqv_refl (Q.mul lam (Q.ofNat 1)))))
                  (Q.le_trans hne (Q.sub_le_sub_of_le_of_eqv (c := Q.mul lam (Q.ofNat n)) hpay_le_T))
      simp only [Q.le, Q.sub, Q.mul, Q.ofInt, Q.ofNat, Q.pos] at hle hpos
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at hle
      have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
      have h1 : (g.T * (lam.den : Int) - lam.num) * (lam.den : Int) ≤ (g.T * (lam.den : Int) - lam.num * (n : Int)) * (lam.den : Int) := hle
      have h2 := Int.le_of_mul_le_mul_right h1 hld
      have h3 : lam.num * (n : Int) ≤ lam.num := by omega
      have h4 : 2 * lam.num ≤ lam.num * (n : Int) := by
        rw [Int.mul_comm 2]; exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    | D =>
      -- DIAGONAL CASE: every C-index is (C,C) (payoff R) and every D-index is (D,D) (payoff P)!
      -- Apply Raney maximizer to f(k) = n * u1(a_k, b_k) - walkWeight(c)!
      let W : Int := walkWeight g M2 c
      let uval : Fin n → Int := fun k => g.u1 (c.get ⟨k.val, by omega⟩).2 (M2.out (c.get ⟨k.val, by omega⟩).1)
      let f : Fin n → Int := fun k => (n : Int) * uval k - W
      have hsum0 : segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 n = 0 := by
        have hW : W = segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 n := by
          dsimp only [W]
          rw [walkWeight_eq_segSum_of_len g M2 c hclen]
          apply segSum_congr; intro i hi
          simp only [Nat.zero_add, hi, ↓reduceDIte, uval]
          have hm : i % n = i := Nat.mod_eq_of_lt hi
          have hget : c.get ⟨i, hclen.symm ▸ hi⟩ = c.get ⟨i % n, by have := Nat.mod_lt i hn_pos; omega⟩ :=
            congrArg c.get (Fin.ext hm.symm)
          rw [hget]
        suffices ∀ m, segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 m =
            (n : Int) * segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 m - (m : Int) * W by
          rw [this n, ← hW]; omega
        intro m
        induction m with
        | zero => simp [segSum]
        | succ m ih =>
          simp only [segSum, Nat.zero_add, f] at ih ⊢
          simp only [Int.natCast_add, Int.natCast_one]; rw [Int.mul_add, Int.add_mul, Int.one_mul]; omega
      rcases exists_raney_max hn_pos f hsum0 with ⟨u, hu_max⟩
      -- At u, f u ≥ 0 (take j = u)!
      have hfu_nonneg : 0 ≤ f u := by
        have h1 := hu_max u
        unfold arcSum arcLen at h1
        have h2 : (u.val + n - u.val) % n + 1 = 1 := by
          have : u.val + n - u.val = n := by omega
          rw [this, Nat.mod_self]
        rw [h2] at h1
        simp only [segSum, Nat.add_zero] at h1
        have hm : u.val % n = u.val := Nat.mod_eq_of_lt u.isLt
        have hfin : (⟨u.val % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = u := Fin.ext hm
        rw [hfin] at h1; omega
      -- Since both (C,C) (payoff R) and (D,D) (payoff P) occur, n * P < W < n * R!
      have hW_gt : (n : Int) * g.P < W := by
        have hgtP := spe_payoff1_gt_P g lam hpos hn M1 M2 hspe
        simp only [Q.lt, Q.eqv, Q.ofInt, Int.natCast_one, Int.mul_one] at hgtP hmean
        have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
        have h1 : g.P * ((payoff1 g M1 M2).den : Int) * (n : Int) < (payoff1 g M1 M2).num * (n : Int) :=
          Int.mul_lt_mul_of_pos_right hgtP (Int.natCast_pos.mpr hn_pos)
        rw [← hmean] at h1
        have h3 : ((n : Int) * g.P) * ((payoff1 g M1 M2).den : Int) < W * ((payoff1 g M1 M2).den : Int) := by
          calc ((n : Int) * g.P) * ((payoff1 g M1 M2).den : Int)
              = g.P * ((payoff1 g M1 M2).den : Int) * (n : Int) := by ac_rfl
            _ < _ := h1
        exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hdp)
      -- Therefore uval u cannot be P, so (c.get u).2 = C and M2.out (c.get u).1 = C!
      have hu_C : (c.get ⟨u.val, by omega⟩).2 = .C := by
        cases ha : (c.get ⟨u.val, by omega⟩).2
        · rfl
        · have hb : M2.out (c.get ⟨u.val, by omega⟩).1 = .D := by
            rw [h1to1 u kD (by rw [ha, hkD])]; exact hbD
          have huv : uval u = g.P := by dsimp only [uval]; rw [ha, hb]; rfl
          simp only [f, huv] at hfu_nonneg; omega
      have hu_outC : M2.out (c.get ⟨u.val, by omega⟩).1 = .C := by
        rw [h1to1 u kC (by rw [hu_C, hkC])]; exact hbC
      -- Now let q_j = M2.trans (c.get u).1 D! Since c is Hamiltonian, q_j = (c.get j).1 for some j : Fin n!
      let qTarget := M2.trans (c.get ⟨u.val, by omega⟩).1 .D
      have hmem_t : qTarget ∈ c.map Prod.fst := nodup_fin_mem_all hsc.2 (by simp [hclen]) qTarget
      rcases List.mem_iff_get.mp hmem_t with ⟨⟨jVal, hjVal⟩, hjeq⟩
      have hj_lt : jVal < n := by simp [hclen] at hjVal; exact hjVal
      let j : Fin n := ⟨jVal, hj_lt⟩
      have hjump : M2.trans (c.get ⟨u.val, by omega⟩).1 .D = (c.get ⟨j.val, by omega⟩).1 := by
        simpa [qTarget, j] using hjeq.symm
      -- Build shortcutWalk c j u D: closed walk of length L ≤ n with weight ≥ L*W/n + (T - R) > L*W/n!
      let sw := shortcutWalk c hclen hn_pos j u .D
      have hsw_closed := shortcutWalk_closed M2 hsc.1 hclen hn_pos j u .D hjump
      have hsw_len := shortcutWalk_length c hclen hn_pos j u .D
      have hL_pos : 0 < sw.length := by rw [hsw_len]; exact arcLen_pos n j.val u.val
      have hL_le : sw.length ≤ n := by rw [hsw_len]; exact arcLen_le hn_pos j.val u.val
      have hreach_sw : ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (sw.get ⟨0, hL_pos⟩).1 := by
        rw [shortcutWalk_head_state c hclen hn_pos j u .D]
        exact hreach_all j
      have hle_pay := spe_simpleCycle_le g lam hpos M1 M2 hspe hsw_closed hL_pos hL_le hreach_sw
      have hle_W := Q.le_trans hle_pay (Q.le_of_eqv (Q.eqv_symm hmean))
      unfold Q.le at hle_W
      dsimp only at hle_W
      rw [hsw_len] at hle_W
      -- Now compute walkWeight g M2 sw * n > W * L!
      have hwt := shortcutWalk_weight g M2 c hclen hn_pos j u .D
      have harc : 0 ≤ arcSum n f hn_pos j.val u.val := hu_max j
      -- Relation: arcSum n f = n * arcSum n uval - L * W
      have harc_rel : arcSum n f hn_pos j.val u.val =
          (n : Int) * arcSum n uval hn_pos j.val u.val - (arcLen n j.val u.val : Int) * W := by
        unfold arcSum
        suffices ∀ m, segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) j.val m =
            (n : Int) * segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) j.val m - (m : Int) * W from
          this (arcLen n j.val u.val)
        intro m
        induction m with
        | zero => simp [segSum]
        | succ m ih =>
          simp only [segSum, f] at ih ⊢
          simp only [Int.natCast_add, Int.natCast_one]; rw [Int.mul_add, Int.add_mul, Int.one_mul]; omega
      have hwt_eq : walkWeight g M2 sw = arcSum n uval hn_pos j.val u.val + (g.T - g.R) := by
        dsimp only [sw]
        rw [hwt]
        have harc_eq : arcSum n (fun k => g.u1 (c.get ⟨k.val, by omega⟩).2 (M2.out (c.get ⟨k.val, by omega⟩).1)) hn_pos j.val u.val =
            arcSum n uval hn_pos j.val u.val := rfl
        rw [harc_eq]
        simp only [hu_C, hu_outC, PDParams.u1]
        omega
      have hTR_pos : 0 < (n : Int) * (g.T - g.R) := Int.mul_pos (Int.natCast_pos.mpr hn_pos) (by have := g.hTR; omega)
      have hmul_wt : walkWeight g M2 sw * (n : Int) =
          (n : Int) * arcSum n uval hn_pos j.val u.val + (n : Int) * (g.T - g.R) := by
        rw [hwt_eq, Int.add_mul, Int.mul_comm _ (n : Int), Int.mul_comm (g.T - g.R)]
      dsimp only [W] at harc_rel
      dsimp only [sw] at hmul_wt
      have hW_comm : walkWeight g M2 c * (arcLen n j.val u.val : Int) = (arcLen n j.val u.val : Int) * walkWeight g M2 c := Int.mul_comm _ _
      omega
  have hbC_D : M2.out (c.get ⟨kC.val, by omega⟩).1 = .D := by
    cases h : M2.out (c.get ⟨kC.val, by omega⟩).1
    · exact absurd h hnot_bC_eq_C
    · rfl
  have hbD_C : M2.out (c.get ⟨kD.val, by omega⟩).1 = .C := by
    cases h : M2.out (c.get ⟨kD.val, by omega⟩).1
    · rfl
    · -- Both bC = D and bD = D => M2 ALWAYS outputs D => walkWeight ≤ n * P, contradicting spe_payoff1_gt_P!
      exfalso
      have hall_outD : ∀ k : Fin n, M2.out (c.get ⟨k.val, by omega⟩).1 = .D := by
        intro k
        cases ha : (c.get ⟨k.val, by omega⟩).2
        · rw [h1to1 k kC (by rw [ha, hkC])]; exact hbC_D
        · rw [h1to1 k kD (by rw [ha, hkD])]; exact h
      have hW_le : walkWeight g M2 c ≤ (n : Int) * g.P := by
        rw [walkWeight_eq_segSum_of_len g M2 c hclen]
        suffices ∀ m, m ≤ n → segSum (fun i => if hi : i < n then g.u1 (c.get ⟨i, hclen.symm ▸ hi⟩).2 (M2.out (c.get ⟨i, hclen.symm ▸ hi⟩).1) else 0) 0 m ≤ (m : Int) * g.P from
          this n (Nat.le_refl n)
        intro m hm
        induction m with
        | zero => simp [segSum]
        | succ m ih =>
          simp only [segSum, Nat.zero_add]
          have hlt : m < n := by omega
          simp only [hlt, ↓reduceDIte]
          have hd := hall_outD ⟨m, hlt⟩
          rw [hd]
          have hst : g.u1 (c.get ⟨m, by omega⟩).2 .D ≤ g.P := by
            cases (c.get ⟨m, by omega⟩).2 <;> simp [PDParams.u1] <;> have := g.hPS <;> omega
          simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; have := ih (by omega); omega
      have hgtP := spe_payoff1_gt_P g lam hpos hn M1 M2 hspe
      have hlt2 : Q.lt (Q.ofInt g.P) ⟨walkWeight g M2 c, n, hn_pos⟩ := by
        simp only [Q.lt, Q.eqv, Q.ofInt, Int.natCast_one, Int.mul_one] at hgtP hmean ⊢
        have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
        have h1 := Int.mul_lt_mul_of_pos_right hgtP (Int.natCast_pos.mpr hn_pos)
        rw [← hmean] at h1
        have h3 : (g.P * (n : Int)) * ((payoff1 g M1 M2).den : Int) < walkWeight g M2 c * ((payoff1 g M1 M2).den : Int) := by
          calc (g.P * (n : Int)) * ((payoff1 g M1 M2).den : Int)
              = g.P * ((payoff1 g M1 M2).den : Int) * (n : Int) := by ac_rfl
            _ < _ := h1
        exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hdp)
      unfold Q.lt Q.ofInt at hlt2
      simp only [Int.natCast_one, Int.mul_one] at hlt2
      rw [Int.mul_comm] at hW_le; omega
  refine ⟨fun k => ?_, ⟨kC, hkC⟩, ⟨kD, hkD⟩⟩
  cases ha : (c.get ⟨k.val, by omega⟩).2
  · rw [h1to1 k kC (by rw [ha, hkC])]; exact hbC_D
  · rw [h1to1 k kD (by rw [ha, hkD])]; exact hbD_C

/-! ### Section 11: Main Upper Bound Theorems (`λ ≤ (T - R)/2` and `λ ≤ (T + S)/2 - P`) -/

/-- Upper Bound 1 (Main Breakthrough Theorem):
    In ANY positive-cost SPE of size n ≥ 2 (for ANY Prisoner's Dilemma payoffs),
    λ ≤ (T - R) / 2! -/
theorem spe_upper_bound_half_TR (g : PDParams) (lam : Q) (hpos : Q.pos lam)
    {n : Nat} (hn : 2 ≤ n) (M1 M2 : Moore n) (hspe : IsSPE g lam M1 M2) :
    Q.le lam ⟨g.T - g.R, 2, by omega⟩ := by
  have hn_pos : 0 < n := by omega
  rcases exists_eventual_cycle M1 M2 (M1.init, M2.init) with ⟨pre, per, hper, hcyc⟩
  let w := eqWalk M1 M2 pre per
  have hwc := eqWalk_closed M1 M2 hper hcyc
  have hEq := payoff1_eqv_of_cycle g M1 M2 hper hcyc
  have hge : (payoff1 g M1 M2).num * (w.length : Int) ≤
      walkWeight g M2 w * ((payoff1 g M1 M2).den : Int) := by
    rw [eqWalk_length, eqWalk_weight]; exact Int.le_of_eq hEq
  rcases closedWalk_exists_simple_cycle_ge g M2 (payoff1 g M1 M2) w.length w (Nat.le_refl _) hwc hge with
    ⟨c, hsc, hsub, hcge⟩
  have hcl_pos := simpleCycle_length_pos M2 hsc
  have hcl_le := simpleCycle_length_le M2 hsc
  have hreach_all : ∀ k : Fin c.length, ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (c.get k).1 :=
    fun k => eqWalk_mem_reach M1 M2 pre per (hsub _ (List.get_mem c k))
  have hcl_eq : c.length = n := by
    apply Classical.byContradiction; intro hne
    have hlt := spe_simpleCycle_lt g lam hpos M1 M2 hspe hsc.1 hcl_pos (by omega) (hreach_all ⟨0, hcl_pos⟩)
    unfold Q.lt at hlt; dsimp only at hlt; omega
  have hmean : Q.eqv ⟨walkWeight g M2 c, n, hn_pos⟩ (payoff1 g M1 M2) := by
    have hle := spe_simpleCycle_le g lam hpos M1 M2 hspe hsc.1 hcl_pos (by omega) (hreach_all ⟨0, hcl_pos⟩)
    simp only [Q.le, Q.eqv] at hle ⊢
    rw [hcl_eq] at hle hcge; omega
  have hreach_n : ∀ k : Fin n, ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (c.get ⟨k.val, by omega⟩).1 :=
    fun k => hreach_all ⟨k.val, by omega⟩
  rcases spe_hamiltonian_off_diagonal g lam hpos hn M1 M2 hspe hsc hcl_eq hreach_n hmean with
    ⟨hoff, ⟨kC, hkC⟩, ⟨kD, hkD⟩⟩
  -- Apply Raney maximizer to f(k) = n * u1(a_k, b_k) - W on c!
  let W : Int := walkWeight g M2 c
  let uval : Fin n → Int := fun k => g.u1 (c.get ⟨k.val, by omega⟩).2 (M2.out (c.get ⟨k.val, by omega⟩).1)
  let f : Fin n → Int := fun k => (n : Int) * uval k - W
  have hW_seg : W = segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 n := by
    dsimp only [W]
    rw [walkWeight_eq_segSum_of_len g M2 c hcl_eq]
    apply segSum_congr; intro i hi
    simp only [Nat.zero_add, hi, ↓reduceDIte, uval]
    have hm : i % n = i := Nat.mod_eq_of_lt hi
    have hget : c.get ⟨i, hcl_eq.symm ▸ hi⟩ = c.get ⟨i % n, by have := Nat.mod_lt i hn_pos; omega⟩ :=
      congrArg c.get (Fin.ext hm.symm)
    rw [hget]
  have hsum0 : segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 n = 0 := by
    suffices ∀ m, segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 m =
        (n : Int) * segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 m - (m : Int) * W by
      rw [this n, ← hW_seg]; omega
    intro m
    induction m with
    | zero => simp [segSum]
    | succ m ih =>
      simp only [segSum, Nat.zero_add, f] at ih ⊢
      simp only [Int.natCast_add, Int.natCast_one]; rw [Int.mul_add, Int.add_mul, Int.one_mul]; omega
  rcases exists_raney_max hn_pos f hsum0 with ⟨u, hu_max⟩
  -- Since both (C,D) (payoff S) and (D,C) (payoff T) occur in c, n * S < W < n * T!
  have huval_cases : ∀ k : Fin n, uval k = g.S ∨ uval k = g.T := by
    intro k
    have hfk := hoff k
    cases ha : (c.get ⟨k.val, by omega⟩).2
    · left; dsimp only [uval]; rw [hfk, ha]; rfl
    · right; dsimp only [uval]; rw [hfk, ha]; rfl
  have hW_bounds : (n : Int) * g.S < W ∧ W < (n : Int) * g.T := by
    have hsplit : ∀ (idx : Fin n),
        segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 n =
        segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 idx.val + uval idx +
        segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) (idx.val + 1) (n - idx.val - 1) := by
      intro idx
      have h1 : n = idx.val + (1 + (n - idx.val - 1)) := by omega
      conv => lhs; arg 3; rw [h1]
      rw [segSum_add, segSum_add]
      have h0 : segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) (0 + idx.val) 1 = uval idx := by
        simp only [segSum, Nat.zero_add, Nat.add_zero, Int.zero_add]
        congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt idx.isLt
      rw [h0]; simp only [Nat.zero_add]; omega
    have hseg_ge : ∀ (s m : Nat), (m : Int) * g.S ≤ segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) s m := by
      intro s m
      induction m with
      | zero => simp [segSum]
      | succ m ih =>
        simp only [segSum]
        have hst : g.S ≤ uval ⟨(s + m) % n, Nat.mod_lt _ hn_pos⟩ := by
          rcases huval_cases ⟨(s + m) % n, Nat.mod_lt _ hn_pos⟩ with h | h <;>
            (rw [h]; have := g.hTR; have := g.hRP; have := g.hPS; omega)
        simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; omega
    have hseg_le : ∀ (s m : Nat), segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) s m ≤ (m : Int) * g.T := by
      intro s m
      induction m with
      | zero => simp [segSum]
      | succ m ih =>
        simp only [segSum]
        have hst : uval ⟨(s + m) % n, Nat.mod_lt _ hn_pos⟩ ≤ g.T := by
          rcases huval_cases ⟨(s + m) % n, Nat.mod_lt _ hn_pos⟩ with h | h <;>
            (rw [h]; have := g.hTR; have := g.hRP; have := g.hPS; omega)
        simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; omega
    have hST : g.S < g.T := by have := g.hTR; have := g.hRP; have := g.hPS; omega
    constructor
    · rw [hW_seg, hsplit kD]
      have h1 := hseg_ge 0 kD.val
      have h2 := hseg_ge (kD.val + 1) (n - kD.val - 1)
      have h3 : uval kD = g.T := by dsimp only [uval]; rw [hoff kD, hkD]; rfl
      have hsum_n : (kD.val : Int) * g.S + g.S + ((n - kD.val - 1 : Nat) : Int) * g.S = (n : Int) * g.S := by
        have : (kD.val : Int) + 1 + ((n - kD.val - 1 : Nat) : Int) = (n : Int) := by omega
        rw [← this, Int.add_mul, Int.add_mul, Int.one_mul]
      omega
    · rw [hW_seg, hsplit kC]
      have h1 := hseg_le 0 kC.val
      have h2 := hseg_le (kC.val + 1) (n - kC.val - 1)
      have h3 : uval kC = g.S := by dsimp only [uval]; rw [hoff kC, hkC]; rfl
      have hsum_n : (kC.val : Int) * g.T + g.T + ((n - kC.val - 1 : Nat) : Int) * g.T = (n : Int) * g.T := by
        have : (kC.val : Int) + 1 + ((n - kC.val - 1 : Nat) : Int) = (n : Int) := by omega
        rw [← this, Int.add_mul, Int.add_mul, Int.one_mul]
      omega
  -- Deduce: at u, (a_u, b_u) = (D, C); at u1 = (u+1)%n, (a_{u1}, b_{u1}) = (C, D)!
  have hfu_nonneg : 0 ≤ f u := by
    have h1 := hu_max u
    unfold arcSum arcLen at h1
    have h2 : (u.val + n - u.val) % n + 1 = 1 := by
      have : u.val + n - u.val = n := by omega
      rw [this, Nat.mod_self]
    rw [h2] at h1; simp only [segSum, Nat.add_zero] at h1
    have hfin : (⟨u.val % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    rw [hfin] at h1; omega
  have hu_act : (c.get ⟨u.val, by omega⟩).2 = .D := by
    cases ha : (c.get ⟨u.val, by omega⟩).2
    · have huv : uval u = g.S := by dsimp only [uval]; rw [hoff u, ha]; rfl
      simp only [f, huv] at hfu_nonneg; omega
    · rfl
  have hu_opp : M2.out (c.get ⟨u.val, by omega⟩).1 = .C := by
    rw [hoff u, hu_act]; rfl
  let u1 : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ hn_pos⟩
  have hfu1_nonpos : f u1 ≤ 0 := by
    -- arcSum(u1, u) = full sum (0) - 0? Wait: arcLen n u1.val u.val = n, so arcSum(u1, u) = 0,
    -- AND arcSum(u2, u) ≥ 0, where arcSum(u1, u) = f(u1) + arcSum(u2, u)!
    let u2 : Fin n := ⟨(u.val + 2) % n, Nat.mod_lt _ hn_pos⟩
    have hlen1 : arcLen n u1.val u.val = n := by
      unfold arcLen; dsimp only [u1]
      by_cases hlast : u.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlast]
        have : u.val + n - (u.val + 1) = n - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      · have h0 : (u.val + 1) % n = 0 := by
          have : u.val + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [h0]
        have : u.val + n - 0 = (n - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hfull : arcSum n f hn_pos u1.val u.val = 0 := by
      unfold arcSum; rw [hlen1]
      have hper_f : ∀ k, (fun t => f ⟨t % n, Nat.mod_lt _ hn_pos⟩) (0 + k + n) =
          (fun t => f ⟨t % n, Nat.mod_lt _ hn_pos⟩) (0 + k) := by
        intro k; simp only [Nat.zero_add]; congr 1; apply Fin.ext; simp [Nat.add_mod_right]
      have hsh := segSum_shift_periodic (fun t => f ⟨t % n, Nat.mod_lt _ hn_pos⟩) hper_f u1.val
      simp only [Nat.zero_add] at hsh; rw [hsh]; exact hsum0
    have hlen2 : arcLen n u2.val u.val = n - 1 := by
      unfold arcLen; dsimp only [u2]
      have hmod2 : (u.val + n - (u.val + 2) % n) % n = n - 2 := by
        by_cases h2 : u.val + 2 < n
        · rw [Nat.mod_eq_of_lt h2]
          have : u.val + n - (u.val + 2) = n - 2 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        · have hsub : (u.val + 2) % n = u.val + 2 - n := by
            have hlt2 : u.val + 2 - n < n := by have := u.isLt; omega
            have hsum2 : u.val + 2 = (u.val + 2 - n) + n := by omega
            conv => lhs; rw [hsum2]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hsub]
          have hsum3 : u.val + n - (u.val + 2 - n) = (n - 2) + n := by omega
          rw [hsum3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod2]; omega
    have hsplit_u1 : arcSum n f hn_pos u1.val u.val = f u1 + arcSum n f hn_pos u2.val u.val := by
      unfold arcSum; rw [hlen1, hlen2]
      have hn_eq : n = 1 + (n - 1) := by omega
      conv => lhs; arg 3; rw [hn_eq]
      rw [segSum_add]
      have h0 : segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) u1.val 1 = f u1 := by
        simp only [segSum, Nat.add_zero, Int.zero_add]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt u1.isLt
      rw [h0]; congr 1
      have hseg_shift : ∀ m, segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) (u1.val + 1) m =
          segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) u2.val m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [segSum, ih]
          apply congrArg (segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) u2.val m + ·)
          congr 1; apply Fin.ext
          dsimp only [u1, u2]
          have h1 : ((u.val + 1) % n + 1) % n = (u.val + 2) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_mod ((u.val + 1) % n + 1), h1, ← Nat.add_mod]
          conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hseg_shift (n - 1)
    have hge2 := hu_max u2
    omega
  have hu1_act : (c.get ⟨u1.val, by omega⟩).2 = .C := by
    cases ha : (c.get ⟨u1.val, by omega⟩).2
    · rfl
    · have huv : uval u1 = g.T := by dsimp only [uval]; rw [hoff u1, ha]; rfl
      simp only [f, huv] at hfu1_nonpos; omega
  have hu1_opp : M2.out (c.get ⟨u1.val, by omega⟩).1 = .D := by
    rw [hoff u1, hu1_act]; rfl
  -- Now look at qTarget = M2.trans (c.get u).1 C! Since c is Hamiltonian, qTarget = (c.get j).1 for some j : Fin n!
  let qTarget := M2.trans (c.get ⟨u.val, by omega⟩).1 .C
  have hmem_t : qTarget ∈ c.map Prod.fst := nodup_fin_mem_all hsc.2 (by simp [hcl_eq]) qTarget
  rcases List.mem_iff_get.mp hmem_t with ⟨⟨jVal, hjVal⟩, hjeq⟩
  have hj_lt : jVal < n := by simp [hcl_eq] at hjVal; exact hjVal
  let j : Fin n := ⟨jVal, hj_lt⟩
  have hjump : M2.trans (c.get ⟨u.val, by omega⟩).1 .C = (c.get ⟨j.val, by omega⟩).1 := by
    simpa [qTarget, j] using hjeq.symm
  -- Split into Case A (j = u1) and Case B (j ≠ u1)!
  by_cases hcaseA : j.val = (u.val + 1) % n
  · -- CASE A: j = u1 => Apply merge_DC_CD_deviation!
    have hjumpA : M2.trans (c.get ⟨u.val, by omega⟩).1 .C = (c.get ⟨(u.val + 1) % n, by have := Nat.mod_lt (u.val + 1) hn_pos; omega⟩).1 := by
      rw [hjump]; exact congrArg (fun idx => (c.get idx).1) (Fin.ext hcaseA)
    rcases merge_DC_CD_deviation g hn M2 hsc.1 hcl_eq u hu_act hu_opp hu1_act hu1_opp hjumpA with ⟨M1', hpay'⟩
    rcases hreach_n ⟨0, hn_pos⟩ with ⟨t, ht⟩
    have hne := (hspe t).1 (n - 1) M1'
    have hpay'' : Q.eqv (payoff1 g M1' (M2.restart (run M1 M2 (M1.init, M2.init) t).2)) ⟨walkWeight g M2 c - (g.T - g.R), n, by omega⟩ := by
      rw [ht]; exact hpay'
    have h1 := Q.sub_eqv_congr (Q.eqv_symm hpay'') (Q.eqv_refl (Q.mul lam (Q.ofNat (n - 1))))
    have h2 := Q.sub_eqv_congr (Q.eqv_trans (payoff1_restart_eqv g M1 M2 t) (Q.eqv_symm hmean))
                 (Q.eqv_refl (Q.mul lam (Q.ofNat n)))
    have hle := Q.le_trans (Q.le_of_eqv h1) (Q.le_trans hne (Q.le_of_eqv h2))
    -- (W - (T - R))/n - (n - 1)*lam ≤ W/n - n*lam  ==>  lam ≤ (T - R)/n ≤ (T - R)/2!
    simp only [Q.le, Q.sub, Q.mul, Q.ofNat] at hle ⊢
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at hle
    have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
    have hn_i : (0 : Int) < (n : Int) := Int.natCast_pos.mpr hn_pos
    have hnl : 0 < (n : Int) * (lam.den : Int) := Int.mul_pos hn_i hld
    have hcancel := Int.le_of_mul_le_mul_right hle hnl
    have hdiff_n : ((n - 1 : Nat) : Int) + 1 = (n : Int) := by omega
    have hmul : lam.num * (n : Int) * (n : Int) = lam.num * ((n - 1 : Nat) : Int) * (n : Int) + lam.num * (n : Int) := by
      calc lam.num * (n : Int) * (n : Int)
          = lam.num * (((n - 1 : Nat) : Int) + 1) * (n : Int) := by rw [hdiff_n]
        _ = (lam.num * ((n - 1 : Nat) : Int) + lam.num) * (n : Int) := by rw [Int.mul_add, Int.mul_one]
        _ = lam.num * ((n - 1 : Nat) : Int) * (n : Int) + lam.num * (n : Int) := by rw [Int.add_mul]
    dsimp only [W] at *
    have hsub_tr : (walkWeight g M2 c - (g.T - g.R)) * (lam.den : Int) = walkWeight g M2 c * (lam.den : Int) - (g.T - g.R) * (lam.den : Int) :=
      Int.sub_mul (walkWeight g M2 c) (g.T - g.R) (lam.den : Int)
    have hlam_n : lam.num * (n : Int) ≤ (g.T - g.R) * (lam.den : Int) := by omega
    have hlam_2 : lam.num * 2 ≤ lam.num * (n : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by unfold Q.pos at hpos; omega)
    omega
  · -- CASE B: j ≠ u1 => Shortcut cycle sw = shortcutWalk c j u C has length L ∈ [1, n - 1]!
    let sw := shortcutWalk c hcl_eq hn_pos j u .C
    let L := arcLen n j.val u.val
    have hsw_closed := shortcutWalk_closed M2 hsc.1 hcl_eq hn_pos j u .C hjump
    have hsw_len : sw.length = L := shortcutWalk_length c hcl_eq hn_pos j u .C
    have hL_pos : 0 < L := arcLen_pos n j.val u.val
    have hL_lt : L < n := arcLen_lt_of_ne_next hn_pos j u hcaseA
    have hreach_sw : ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (sw.get ⟨0, by rw [hsw_len]; exact hL_pos⟩).1 := by
      rw [shortcutWalk_head_state c hcl_eq hn_pos j u .C]; exact hreach_n j
    -- Compute walkWeight g M2 sw * n ≥ L * W - n * (T - R)
    have hwt := shortcutWalk_weight g M2 c hcl_eq hn_pos j u .C
    have harc : 0 ≤ arcSum n f hn_pos j.val u.val := hu_max j
    have harc_rel : arcSum n f hn_pos j.val u.val =
        (n : Int) * arcSum n uval hn_pos j.val u.val - (L : Int) * W := by
      unfold arcSum
      suffices ∀ m, segSum (fun k => f ⟨k % n, Nat.mod_lt _ hn_pos⟩) j.val m =
          (n : Int) * segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) j.val m - (m : Int) * W from
        this L
      intro m
      induction m with
      | zero => simp [segSum]
      | succ m ih =>
        simp only [segSum, f] at ih ⊢
        simp only [Int.natCast_add, Int.natCast_one]; rw [Int.mul_add, Int.add_mul, Int.one_mul]; omega
    have hwt_eq : walkWeight g M2 sw = arcSum n uval hn_pos j.val u.val - (g.T - g.R) := by
      dsimp only [sw]
      rw [hwt]
      rw [hu_act, hu_opp]
      change arcSum n uval hn_pos j.val u.val - g.T + g.R = _
      omega
    -- Subcase B2: n = 2 => L = 1, sw is a 1-state self-loop with payoff R > (T+S)/2 = W/2, contradiction!
    by_cases hn2 : n = 2
    · exfalso
      have hL1 : L = 1 := by omega
      -- When n = 2 and both kC, kD exist, W = T + S!
      have hW_TS : W = g.T + g.S := by
        rw [hW_seg]
        have hk01 : kC.val ≠ kD.val := by
          intro heq
          have : kC = kD := Fin.ext heq
          rw [this, hkD] at hkC; cases hkC
        have hsum2 : segSum (fun k => uval ⟨k % n, Nat.mod_lt _ hn_pos⟩) 0 n =
            uval ⟨0, hn_pos⟩ + uval ⟨1, by omega⟩ := by
          subst hn2; simp [segSum]
        rw [hsum2]
        have hkc_val : kC.val = 0 ∨ kC.val = 1 := by omega
        have hkd_val : kD.val = 0 ∨ kD.val = 1 := by omega
        have huC : uval kC = g.S := by dsimp only [uval]; rw [hoff kC, hkC]; rfl
        have huD : uval kD = g.T := by dsimp only [uval]; rw [hoff kD, hkD]; rfl
        rcases hkc_val with h1 | h1 <;> rcases hkd_val with h2 | h2
        · omega
        · have e1 : kC = ⟨0, hn_pos⟩ := Fin.ext h1
          have e2 : kD = ⟨1, by omega⟩ := Fin.ext h2
          rw [← e1, ← e2, huC, huD]; omega
        · have e1 : kC = ⟨1, by omega⟩ := Fin.ext h1
          have e2 : kD = ⟨0, hn_pos⟩ := Fin.ext h2
          rw [← e1, ← e2, huC, huD]
        · omega
      -- Since L = 1, walkWeight g M2 sw = uval u - (T - R) = T - (T - R) = R!
      have hwt_R : walkWeight g M2 sw = g.R := by
        have hju : j = u := by
          have hend := arcLen_end_mod hn_pos j u
          change (j.val + (L - 1)) % n = u.val at hend
          rw [hL1] at hend; simp only [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt j.isLt] at hend
          exact Fin.ext hend
        have harc1 : arcSum n uval hn_pos j.val u.val = g.T := by
          unfold arcSum; change segSum _ j.val L = g.T
          rw [hL1]; simp only [segSum, Nat.add_zero, Int.zero_add]
          have hfin : (⟨j.val % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = u := by
            rw [hju]; exact Fin.ext (Nat.mod_eq_of_lt u.isLt)
          rw [hfin]; dsimp only [uval]; rw [hu_act, hu_opp]; rfl
        rw [hwt_eq, harc1]; omega
      have hlt_sw := spe_simpleCycle_lt g lam hpos M1 M2 hspe hsw_closed (by rw [hsw_len]; exact hL_pos) (by rw [hsw_len]; omega) hreach_sw
      have hlt_W : walkWeight g M2 sw * (n : Int) < W * (sw.length : Int) := by
        simp only [Q.lt, Q.eqv] at hlt_sw hmean
        have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
        have ha := Int.mul_lt_mul_of_pos_right hlt_sw (Int.natCast_pos.mpr hn_pos)
        have hb : (payoff1 g M1 M2).num * (sw.length : Int) * (n : Int) =
            W * (sw.length : Int) * ((payoff1 g M1 M2).den : Int) := by
          calc (payoff1 g M1 M2).num * (sw.length : Int) * (n : Int)
              = ((payoff1 g M1 M2).num * (n : Int)) * (sw.length : Int) := by ac_rfl
            _ = (W * ((payoff1 g M1 M2).den : Int)) * (sw.length : Int) := by rw [← hmean]
            _ = W * (sw.length : Int) * ((payoff1 g M1 M2).den : Int) := by ac_rfl
        rw [hb] at ha
        have hc : (walkWeight g M2 sw * (n : Int)) * ((payoff1 g M1 M2).den : Int) <
            (W * (sw.length : Int)) * ((payoff1 g M1 M2).den : Int) := by
          calc (walkWeight g M2 sw * (n : Int)) * ((payoff1 g M1 M2).den : Int)
              = walkWeight g M2 sw * ((payoff1 g M1 M2).den : Int) * (n : Int) := by ac_rfl
            _ < _ := ha
        exact Int.lt_of_mul_lt_mul_right hc (Int.le_of_lt hdp)
      rw [hsw_len, hL1, hwt_R, hW_TS, hn2] at hlt_W
      have := g.h2R; omega
    · -- Subcase B1: n ≥ 3 => 1 ≤ L ≤ n - 1 => L * (n - L) ≥ n - 1 ≥ 2!
      -- Apply spe_cycle_bound to sw!
      have hb := spe_cycle_bound g lam M1 M2 hspe hsw_closed (by rw [hsw_len]; exact hL_pos) hreach_sw
      have hb' := Q.le_trans hb (Q.le_of_eqv (Q.sub_eqv_congr (Q.eqv_symm hmean) (Q.eqv_refl (Q.mul lam (Q.ofNat n)))))
      simp only [Q.le, Q.sub, Q.mul, Q.ofNat] at hb' ⊢
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at hb'
      rw [hsw_len] at hb'
      have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
      have hn_i : (0 : Int) < (n : Int) := Int.natCast_pos.mpr hn_pos
      have hL_i : (0 : Int) < (L : Int) := Int.natCast_pos.mpr hL_pos
      -- Cancel lam.den > 0 from hb'
      have hl : (walkWeight g M2 sw * (lam.den : Int) - lam.num * (L : Int) * (L : Int)) * ((n : Int) * (lam.den : Int)) =
          (walkWeight g M2 sw * (n : Int) * (lam.den : Int) - lam.num * (L : Int) * (L : Int) * (n : Int)) * (lam.den : Int) := by
        rw [Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
      have hr : (W * (lam.den : Int) - lam.num * (n : Int) * (n : Int)) * ((L : Int) * (lam.den : Int)) =
          (W * (L : Int) * (lam.den : Int) - lam.num * (n : Int) * (n : Int) * (L : Int)) * (lam.den : Int) := by
        rw [Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
      rw [hl, hr] at hb'
      have hcancel := Int.le_of_mul_le_mul_right hb' hld
      -- From harc and hwt_eq: walkWeight g M2 sw * n ≥ L * W - n * (T - R)
      have hwt_lb : (L : Int) * W - (n : Int) * (g.T - g.R) ≤ walkWeight g M2 sw * (n : Int) := by
        have h1 : walkWeight g M2 sw * (n : Int) = (n : Int) * arcSum n uval hn_pos j.val u.val - (n : Int) * (g.T - g.R) := by
          rw [hwt_eq, Int.sub_mul, Int.mul_comm _ (n : Int), Int.mul_comm (g.T - g.R)]
        omega
      have hwt_lb_ld := Int.mul_le_mul_of_nonneg_right hwt_lb (Int.le_of_lt hld)
      rw [Int.sub_mul] at hwt_lb_ld
      have hW_comm : (L : Int) * W * (lam.den : Int) = W * (L : Int) * (lam.den : Int) := by ac_rfl
      -- Combine hwt_lb_ld and hcancel:
      -- lam.num * n * L * (n - L) ≤ n * (T - R) * lam.den
      have hfact_lhs : lam.num * ((L : Int) * ((n : Int) - (L : Int))) * (n : Int) =
          lam.num * (n : Int) * (n : Int) * (L : Int) - lam.num * (L : Int) * (L : Int) * (n : Int) := by
        rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
        congr 1 <;> ac_rfl
      have hineq_n : lam.num * ((L : Int) * ((n : Int) - (L : Int))) * (n : Int) ≤
          (g.T - g.R) * (lam.den : Int) * (n : Int) := by
        have hcomm_r : (n : Int) * (g.T - g.R) * (lam.den : Int) = (g.T - g.R) * (lam.den : Int) * (n : Int) := by ac_rfl
        omega
      have hineq := Int.le_of_mul_le_mul_right hineq_n hn_i
      -- Since n ≥ 3 and 1 ≤ L ≤ n - 1, L * (n - L) ≥ 2!
      have hprod_ge2 : (2 : Int) ≤ (L : Int) * ((n : Int) - (L : Int)) := by
        have h1 : (L : Int) = 1 ∨ 2 ≤ (L : Int) := by omega
        rcases h1 with hL1 | hL2
        · rw [hL1, Int.one_mul]; omega
        · have h2 : 1 ≤ (n : Int) - (L : Int) := by omega
          have := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ (L : Int))
          omega
      have hlam_ge : lam.num * 2 ≤ lam.num * ((L : Int) * ((n : Int) - (L : Int))) :=
        Int.mul_le_mul_of_nonneg_left hprod_ge2 (by unfold Q.pos at hpos; omega)
      omega

/-- Upper Bound 2 (Rubinstein Sum Bound):
    In ANY positive-cost SPE of size n ≥ 2, no step on the eventual cycle can be (C, C),
    hence T + S > 2P and λ ≤ (T + S)/2 - P! -/
theorem spe_upper_bound_sum (g : PDParams) (lam : Q) (hpos : Q.pos lam)
    {n : Nat} (hn : 2 ≤ n) (M1 M2 : Moore n) (hspe : IsSPE g lam M1 M2) :
    2 * g.P < g.T + g.S ∧ Q.le lam ⟨g.T + g.S - 2 * g.P, 2, by omega⟩ := by
  have hn_pos : 0 < n := by omega
  rcases exists_eventual_cycle M1 M2 (M1.init, M2.init) with ⟨pre, per, hper, hcyc⟩
  let w := eqWalk M1 M2 pre per
  have hwc := eqWalk_closed M1 M2 hper hcyc
  have hEq1 := payoff1_eqv_of_cycle g M1 M2 hper hcyc
  have hEq2 := payoff2_eqv_of_cycle g M1 M2 hper hcyc
  -- Show NO step k < per on the cycle can be (C, C)!
  have hno_CC : ∀ k, k < per →
      let st := run M1 M2 (M1.init, M2.init) (pre + k)
      ¬ (M1.out st.1 = .C ∧ M2.out st.2 = .C) := by
    intro k hk st ⟨h1C, h2C⟩
    -- (st.2, C) ∈ w! By closedWalk_edge_in_equal_mean_simple_cycle, it lies in a simple cycle c ⊆ w of mean = payoff1!
    have hall_le : ∀ c, IsSimpleCycle M2 c → (∀ e, e ∈ c → e ∈ w) →
        walkWeight g M2 c * ((payoff1 g M1 M2).den : Int) ≤ (payoff1 g M1 M2).num * (c.length : Int) := by
      intro c hsc hsub
      have hcl_pos := simpleCycle_length_pos M2 hsc
      have hcl_le := simpleCycle_length_le M2 hsc
      have hreach := eqWalk_mem_reach M1 M2 pre per (hsub _ (List.get_mem c ⟨0, hcl_pos⟩))
      exact spe_simpleCycle_le g lam hpos M1 M2 hspe hsc.1 hcl_pos hcl_le hreach
    have hge : (payoff1 g M1 M2).num * (w.length : Int) ≤
        walkWeight g M2 w * ((payoff1 g M1 M2).den : Int) := by
      rw [eqWalk_length, eqWalk_weight]; exact Int.le_of_eq hEq1
    have hmem_e : (st.2, Action.C) ∈ w := by
      apply List.mem_map.mpr
      refine ⟨k, List.mem_range.mpr hk, ?_⟩
      simp [st, h1C]
    rcases closedWalk_edge_in_equal_mean_simple_cycle g M2 w (payoff1 g M1 M2) hall_le
        w.length w (Nat.le_refl _) hwc (fun _ h => h) hge (st.2, .C) hmem_e with
      ⟨c, hsc, hec, hsubc, heqc⟩
    have hcl_pos := simpleCycle_length_pos M2 hsc
    have hcl_le := simpleCycle_length_le M2 hsc
    have hreach_all : ∀ idx : Fin c.length, ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (c.get idx).1 :=
      fun idx => eqWalk_mem_reach M1 M2 pre per (hsubc _ (List.get_mem c idx))
    have hcl_eq : c.length = n := by
      apply Classical.byContradiction; intro hne
      have hlt := spe_simpleCycle_lt g lam hpos M1 M2 hspe hsc.1 hcl_pos (by omega) (hreach_all ⟨0, hcl_pos⟩)
      unfold Q.lt at hlt; dsimp only at hlt; omega
    have hmean : Q.eqv ⟨walkWeight g M2 c, n, hn_pos⟩ (payoff1 g M1 M2) := by
      unfold Q.eqv; dsimp only; have hcl_i : (c.length : Int) = (n : Int) := by omega
      rw [← hcl_i]; exact heqc
    have hreach_n : ∀ idx : Fin n, ∃ t, (run M1 M2 (M1.init, M2.init) t).2 = (c.get ⟨idx.val, by omega⟩).1 :=
      fun idx => hreach_all ⟨idx.val, by omega⟩
    have hoff := (spe_hamiltonian_off_diagonal g lam hpos hn M1 M2 hspe hsc hcl_eq hreach_n hmean).1
    rcases List.mem_iff_get.mp hec with ⟨⟨idx, hidx⟩, hget⟩
    have h1 := hoff ⟨idx, by omega⟩
    have h2 : c.get ⟨idx, hidx⟩ = (st.2, .C) := hget
    rw [h2] at h1
    simp [h2C, Action.flip] at h1
  -- Therefore at every step k < per, stagePay1 + stagePay2 ≤ max(T + S, 2 * P)!
  -- First show 2 * P < T + S:
  have hgtP1 := spe_payoff1_gt_P g lam hpos hn M1 M2 hspe
  have hgtP2 : Q.lt (Q.ofInt g.P) (payoff2 g M1 M2) := by
    have hsw := spe_payoff1_gt_P g lam hpos hn M2 M1 hspe.swap
    have heqv := payoff2_eqv_payoff1_swap g M1 M2
    exact Q.lt_of_le_of_lt (Q.le_refl _) (by
      simp only [Q.lt, Q.eqv, Q.ofInt, Int.natCast_one, Int.mul_one] at hsw heqv ⊢
      have hdp : (0 : Int) < ((payoff1 g M2 M1).den : Int) := Int.natCast_pos.mpr (payoff1 g M2 M1).den_pos
      have h1 := Int.mul_lt_mul_of_pos_right hsw (Int.natCast_pos.mpr (payoff2 g M1 M2).den_pos)
      rw [← heqv] at h1
      have h3 : (g.P * ((payoff2 g M1 M2).den : Int)) * ((payoff1 g M2 M1).den : Int) <
          (payoff2 g M1 M2).num * ((payoff1 g M2 M1).den : Int) := by
        calc (g.P * ((payoff2 g M1 M2).den : Int)) * ((payoff1 g M2 M1).den : Int)
            = g.P * ((payoff1 g M2 M1).den : Int) * ((payoff2 g M1 M2).den : Int) := by ac_rfl
          _ < _ := h1
      exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hdp))
  -- From hgtP1 and hgtP2 on the cycle of length per:
  have hS1_gt : (per : Int) * g.P < segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre per := by
    simp only [Q.lt, Q.eqv, Q.ofInt, Int.natCast_one, Int.mul_one] at hgtP1 hEq1
    have hdp : (0 : Int) < ((payoff1 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff1 g M1 M2).den_pos
    have h1 := Int.mul_lt_mul_of_pos_right hgtP1 (Int.natCast_pos.mpr hper)
    rw [hEq1] at h1
    have h3 : ((per : Int) * g.P) * ((payoff1 g M1 M2).den : Int) <
        segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre per * ((payoff1 g M1 M2).den : Int) := by
      calc ((per : Int) * g.P) * ((payoff1 g M1 M2).den : Int)
          = g.P * ((payoff1 g M1 M2).den : Int) * (per : Int) := by ac_rfl
        _ < _ := h1
    exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hdp)
  have hS2_gt : (per : Int) * g.P < segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre per := by
    simp only [Q.lt, Q.eqv, Q.ofInt, Int.natCast_one, Int.mul_one] at hgtP2 hEq2
    have hdp : (0 : Int) < ((payoff2 g M1 M2).den : Int) := Int.natCast_pos.mpr (payoff2 g M1 M2).den_pos
    have h1 := Int.mul_lt_mul_of_pos_right hgtP2 (Int.natCast_pos.mpr hper)
    rw [hEq2] at h1
    have h3 : ((per : Int) * g.P) * ((payoff2 g M1 M2).den : Int) <
        segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre per * ((payoff2 g M1 M2).den : Int) := by
      calc ((per : Int) * g.P) * ((payoff2 g M1 M2).den : Int)
          = g.P * ((payoff2 g M1 M2).den : Int) * (per : Int) := by ac_rfl
        _ < _ := h1
    exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hdp)
  have hTS : 2 * g.P < g.T + g.S := by
    apply Classical.byContradiction; intro hle_TS
    -- If T + S ≤ 2*P, then EVERY non-(C,C) step has stagePay1 + stagePay2 ≤ 2*P!
    have hsum_le : segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre per +
                   segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre per ≤ (per : Int) * (2 * g.P) := by
      suffices ∀ m, m ≤ per → segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre m +
          segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre m ≤ (m : Int) * (2 * g.P) from
        this per (Nat.le_refl per)
      intro m hm
      induction m with
      | zero => simp [segSum]
      | succ m ih =>
        simp only [segSum]
        have hstep : stagePay1 g M1 M2 (M1.init, M2.init) (pre + m) +
                     stagePay2 g M1 M2 (M1.init, M2.init) (pre + m) ≤ 2 * g.P := by
          have hnc := hno_CC m (by omega)
          simp only [stagePay1, stagePay2, PDParams.u2]
          cases h1 : M1.out (run M1 M2 (M1.init, M2.init) (pre + m)).1 <;>
          cases h2 : M2.out (run M1 M2 (M1.init, M2.init) (pre + m)).2
          · exact absurd ⟨h1, h2⟩ hnc
          · simp [PDParams.u1]; omega
          · simp [PDParams.u1]; omega
          · simp [PDParams.u1]; omega
        simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; have := ih (by omega); omega
    have : (per : Int) * (2 * g.P) = (per : Int) * g.P + (per : Int) * g.P := by
      have h2p : 2 * g.P = g.P + g.P := by omega
      rw [h2p, Int.mul_add]
    omega
  -- Now since T + S > 2*P and no step is (C,C), EVERY step has stagePay1 + stagePay2 ≤ T + S!
  have hsum_le_TS : segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre per +
                    segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre per ≤ (per : Int) * (g.T + g.S) := by
    suffices ∀ m, m ≤ per → segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre m +
        segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre m ≤ (m : Int) * (g.T + g.S) from
      this per (Nat.le_refl per)
    intro m hm
    induction m with
    | zero => simp [segSum]
    | succ m ih =>
      simp only [segSum]
      have hstep : stagePay1 g M1 M2 (M1.init, M2.init) (pre + m) +
                   stagePay2 g M1 M2 (M1.init, M2.init) (pre + m) ≤ g.T + g.S := by
        have hnc := hno_CC m (by omega)
        simp only [stagePay1, stagePay2, PDParams.u2]
        cases h1 : M1.out (run M1 M2 (M1.init, M2.init) (pre + m)).1 <;>
        cases h2 : M2.out (run M1 M2 (M1.init, M2.init) (pre + m)).2
        · exact absurd ⟨h1, h2⟩ hnc
        · simp [PDParams.u1]; omega
        · simp [PDParams.u1]
        · simp [PDParams.u1]; omega
      simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]; have := ih (by omega); omega
  -- Combine with M_D bounds:
  -- S1/per - n*lam ≥ P - lam  and  S2/per - n*lam ≥ P - lam
  have hMD_bound : ∀ (Sval : Int),
      Q.le (Q.sub (Q.ofInt g.P) (Q.mul lam (Q.ofNat 1)))
           (Q.sub ⟨Sval, per, hper⟩ (Q.mul lam (Q.ofNat n))) →
      (per : Int) * (g.P * (lam.den : Int)) + (per : Int) * (lam.num * ((n : Int) - 1)) ≤ Sval * (lam.den : Int) := by
    intro Sval hle
    unfold Q.le Q.sub Q.mul Q.ofInt Q.ofNat at hle
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at hle
    have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
    have hl : (g.P * (lam.den : Int) - lam.num) * ((per : Int) * (lam.den : Int)) =
        ((per : Int) * (g.P * (lam.den : Int)) - (per : Int) * lam.num) * (lam.den : Int) := by
      rw [Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
    have hr : (Sval * (lam.den : Int) - lam.num * (n : Int) * (per : Int)) * (lam.den : Int) =
        (Sval * (lam.den : Int) - (per : Int) * (lam.num * (n : Int))) * (lam.den : Int) := by
      rw [Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
    rw [hl, hr] at hle
    have hc := Int.le_of_mul_le_mul_right hle hld
    have hmul : (per : Int) * (lam.num * ((n : Int) - 1)) =
        (per : Int) * (lam.num * (n : Int)) - (per : Int) * lam.num := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_sub]
    omega
  have hb1 : (per : Int) * (g.P * (lam.den : Int)) + (per : Int) * (lam.num * ((n : Int) - 1)) ≤
      segSum (stagePay1 g M1 M2 (M1.init, M2.init)) pre per * (lam.den : Int) := by
    apply hMD_bound
    have hne : Q.le (util1 g lam M_D M2) (util1 g lam M1 M2) := by simpa only [run, Moore.restart_init] using (hspe 0).1 1 M_D
    exact Q.le_trans (Q.sub_le_sub_of_le_of_eqv (c := Q.mul lam (Q.ofNat 1)) (payoff1_M_D_ge_P g M2))
          (Q.le_trans hne (Q.le_of_eqv (Q.sub_eqv_congr hEq1 (Q.eqv_refl (Q.mul lam (Q.ofNat n))))))
  have hb2 : (per : Int) * (g.P * (lam.den : Int)) + (per : Int) * (lam.num * ((n : Int) - 1)) ≤
      segSum (stagePay2 g M1 M2 (M1.init, M2.init)) pre per * (lam.den : Int) := by
    apply hMD_bound
    have hne : Q.le (util1 g lam M_D M1) (util1 g lam M2 M1) := by simpa only [run, Moore.restart_init] using (hspe.swap 0).1 1 M_D
    have hEq2' := Q.eqv_trans (Q.eqv_symm (payoff2_eqv_payoff1_swap g M1 M2)) hEq2
    exact Q.le_trans (Q.sub_le_sub_of_le_of_eqv (c := Q.mul lam (Q.ofNat 1)) (payoff1_M_D_ge_P g M1))
          (Q.le_trans hne (Q.le_of_eqv (Q.sub_eqv_congr hEq2' (Q.eqv_refl (Q.mul lam (Q.ofNat n))))))
  -- Add hb1 and hb2, compare with hsum_le_TS * lam.den!
  refine ⟨hTS, ?_⟩
  unfold Q.le
  have hld : (0 : Int) < (lam.den : Int) := Int.natCast_pos.mpr lam.den_pos
  have hper_i : (0 : Int) < (per : Int) := Int.natCast_pos.mpr hper
  have hsum_ld := Int.mul_le_mul_of_nonneg_right hsum_le_TS (Int.le_of_lt hld)
  rw [Int.add_mul] at hsum_ld
  have hlam_ge : (per : Int) * lam.num ≤ (per : Int) * (lam.num * ((n : Int) - 1)) := by
    have h1n : (1 : Int) ≤ (n : Int) - 1 := by omega
    have hln : 0 ≤ lam.num := by unfold Q.pos at hpos; omega
    have : lam.num ≤ lam.num * ((n : Int) - 1) := by
      have := Int.mul_le_mul_of_nonneg_left h1n hln
      simpa [Int.mul_one] using this
    exact Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hper_i)
  have hcomb : (per : Int) * (lam.num * 2) ≤ (per : Int) * ((g.T + g.S - 2 * g.P) * (lam.den : Int)) := by
    have h1 : (per : Int) * (lam.num * 2) = (per : Int) * lam.num + (per : Int) * lam.num := by
      rw [(by omega : ∀ x : Int, x * 2 = x + x), Int.mul_add]
    have h2 : (per : Int) * ((g.T + g.S - 2 * g.P) * (lam.den : Int)) =
        (per : Int) * (g.T + g.S) * (lam.den : Int) - 2 * ((per : Int) * (g.P * (lam.den : Int))) := by
      rw [Int.sub_mul, Int.mul_sub]; congr 1 <;> ac_rfl
    omega
  rw [Int.mul_comm (per : Int) (lam.num * 2), Int.mul_comm (per : Int)] at hcomb
  exact Int.le_of_mul_le_mul_right hcomb hper_i

/-- Master Upper Bound: Any positive-cost SPE with payoff ≠ (P, P) requires
    T + S > 2P and λ ≤ λ_alt = min((T - R)/2, (T + S)/2 - P). -/
theorem spe_upper_bound_lambdaAlt (g : PDParams) (lam : Q) (hpos : Q.pos lam)
    {n1 n2 : Nat} (M1 : Moore n1) (M2 : Moore n2) (hspe : IsSPE g lam M1 M2)
    (hneq : ¬ (Q.eqv (payoff1 g M1 M2) (Q.ofInt g.P) ∧ Q.eqv (payoff2 g M1 M2) (Q.ofInt g.P))) :
    2 * g.P < g.T + g.S ∧ Q.le lam (lambdaAlt g) := by
  have heq := spe_equal_size g lam hpos M1 M2 hspe
  subst heq
  have hn2 := spe_size_ge_two g lam hpos M1 M2 hspe hneq
  have hTR := spe_upper_bound_half_TR g lam hpos hn2 M1 M2 hspe
  rcases spe_upper_bound_sum g lam hpos hn2 M1 M2 hspe with ⟨hTS, hTSP⟩
  exact ⟨hTS, le_lambdaAlt_of_both g lam hTR hTSP⟩

/-- MASTER THEOREM (Exact Characterization of λ₃ — Resolves the semi-perfect conjecture of
    Muhammad & Joseph, arXiv:2611.36033, for ALL machine sizes and ALL PD payoffs):
    For any Prisoner's Dilemma payoff matrix (T > R > P > S, 2R > T + S) and any
    positive rational state cost λ > 0, there exists an SPE yielding a payoff profile
    distinct from (P, P) if and only if T + S > 2P and λ ≤ λ_alt. -/
theorem spe_threshold_exact (g : PDParams) (lam : Q) (hpos : Q.pos lam) :
    (∃ (n1 n2 : Nat) (M1 : Moore n1) (M2 : Moore n2),
      IsSPE g lam M1 M2 ∧
      ¬ (Q.eqv (payoff1 g M1 M2) (Q.ofInt g.P) ∧ Q.eqv (payoff2 g M1 M2) (Q.ofInt g.P))) ↔
    (2 * g.P < g.T + g.S ∧ Q.le lam (lambdaAlt g)) := by
  constructor
  · rintro ⟨n1, n2, M1, M2, hspe, hneq⟩
    exact spe_upper_bound_lambdaAlt g lam hpos M1 M2 hspe hneq
  · rintro ⟨hTS, hle⟩
    refine ⟨2, 2, M_alt ⟨0, by omega⟩, M_alt ⟨1, by omega⟩,
      alternator_is_spe g lam hTS hpos hle, ?_⟩
    intro ⟨h1, _⟩
    have hp := (alternator_payoffs g).1
    have heq := Q.eqv_trans (Q.eqv_symm hp) h1
    unfold Q.eqv Q.ofInt at heq
    simp only [Int.natCast_one, Int.mul_one] at heq
    omega

/-- Corollary (Regular Regime 2P ≤ R + S):
    In the regular regime 2P ≤ R + S, λ_alt = (T - R)/2, so a non-defection SPE
    exists at λ > 0 if and only if λ ≤ (T - R)/2 (since 2P ≤ R + S < T + S). -/
theorem spe_threshold_regular_regime (g : PDParams) (hreg : 2 * g.P ≤ g.R + g.S)
    (lam : Q) (hpos : Q.pos lam) :
    (∃ (n1 n2 : Nat) (M1 : Moore n1) (M2 : Moore n2),
      IsSPE g lam M1 M2 ∧
      ¬ (Q.eqv (payoff1 g M1 M2) (Q.ofInt g.P) ∧ Q.eqv (payoff2 g M1 M2) (Q.ofInt g.P))) ↔
    Q.le lam ⟨g.T - g.R, 2, by omega⟩ := by
  rw [spe_threshold_exact g lam hpos]
  have hTS : 2 * g.P < g.T + g.S := by have := g.hTR; omega
  have halt : lambdaAlt g = ⟨g.T - g.R, 2, by omega⟩ := by
    unfold lambdaAlt
    have hcmp : g.T - g.R ≤ g.T + g.S - 2 * g.P := by omega
    rw [ite_eq_left hcmp]
  rw [halt]
  exact ⟨fun h => h.2, fun h => ⟨hTS, h⟩⟩

/-- Corollary (Sub-regular Regime T + S ≤ 2P):
    When T + S ≤ 2P, no non-defection SPE exists for ANY λ > 0 (so λ₃ = 0). -/
theorem spe_threshold_zero_regime (g : PDParams) (hsub : g.T + g.S ≤ 2 * g.P)
    (lam : Q) (hpos : Q.pos lam) :
    ¬ ∃ (n1 n2 : Nat) (M1 : Moore n1) (M2 : Moore n2),
      IsSPE g lam M1 M2 ∧
      ¬ (Q.eqv (payoff1 g M1 M2) (Q.ofInt g.P) ∧ Q.eqv (payoff2 g M1 M2) (Q.ofInt g.P)) := by
  rw [spe_threshold_exact g lam hpos]
  intro ⟨hTS, _⟩; omega

end RPDSPEThreshold
