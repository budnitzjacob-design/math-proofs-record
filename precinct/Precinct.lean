import Mathlib.Data.Nat.Basic
import Mathlib.Order.Bounds.Defs

namespace Precinct

/-- Multiplicities of all complete strict rankings of A, B and C. -/
structure Profile where
  abc : Nat
  acb : Nat
  bac : Nat
  bca : Nat
  cab : Nat
  cba : Nat
  deriving DecidableEq

def pool (p q : Profile) : Profile :=
  ⟨p.abc + q.abc, p.acb + q.acb, p.bac + q.bac, p.bca + q.bca,
    p.cab + q.cab, p.cba + q.cba⟩

def a (p : Profile) := p.abc + p.acb
def b (p : Profile) := p.bac + p.bca
def c (p : Profile) := p.cab + p.cba
def size (p : Profile) := a p + b p + c p
def ab (p : Profile) := a p + p.cab
def ac (p : Profile) := a p + p.bac
def bc (p : Profile) := b p + p.abc

/-- w, x, y are first-preference counts. wx and wy count ballots preferring w
to x and y respectively. Ties for the minimum or for the runoff do not win.
With early=true, a strict first-round majority also decides the election. -/
abbrev wins (early : Bool) (n w x y wx wy : Nat) : Prop :=
  (early = true ∧ n < 2 * w) ∨
  (x < w ∧ x < y ∧ n < 2 * wy) ∨ (y < w ∧ y < x ∧ n < 2 * wx)

abbrev winsA (early : Bool) (p : Profile) : Prop :=
  wins early (size p) (a p) (b p) (c p) (ab p) (ac p)

abbrev losesA (early : Bool) (p : Profile) : Prop :=
  wins early (size p) (b p) (a p) (c p) (size p - ab p) (bc p) ∨
  wins early (size p) (c p) (a p) (b p) (size p - ac p) (size p - bc p)

/-- The predicate holds initially and after removal of any existing ballot. -/
abbrev stable (P : Profile → Prop) (p : Profile) : Prop :=
  P p ∧
  (0 < p.abc → P {p with abc := p.abc - 1}) ∧
  (0 < p.acb → P {p with acb := p.acb - 1}) ∧
  (0 < p.bac → P {p with bac := p.bac - 1}) ∧
  (0 < p.bca → P {p with bca := p.bca - 1}) ∧
  (0 < p.cab → P {p with cab := p.cab - 1}) ∧
  (0 < p.cba → P {p with cba := p.cba - 1})

/-- Every available ballot in the pool belongs to at least one precinct.
Deleting it changes only that precinct and the pooled count. -/
abbrev paradox (early : Bool) (p q : Profile) : Prop :=
  stable (winsA early) p ∧ stable (winsA early) q ∧ stable (losesA early) (pool p q)

abbrev localBound (p : Profile) : Prop :=
  size p + 2 ≤ 2 * a p ∨
  (b p + 2 ≤ a p ∧ b p < c p ∧ size p + 2 ≤ 2 * ac p) ∨
  (c p + 2 ≤ a p ∧ c p < b p ∧ size p + 2 ≤ 2 * ab p)

/-- Removing just an A-first ballot gives a necessary condition. -/
private theorem local_bound (early : Bool) (p : Profile) (h : stable (winsA early) p) :
    localBound p := by
  obtain ⟨initial, removeABC, removeACB, _⟩ := h
  by_cases pos : 0 < p.abc
  · specialize removeABC pos
    clear initial removeACB
    rcases removeABC with h | h | h
    · left; simp only [size, a, b, c] at *; omega
    · right; left; simp only [size, ac, a, b, c] at *; omega
    · right; right; simp only [size, ab, a, b, c] at *; omega
  · by_cases pos' : 0 < p.acb
    · specialize removeACB pos'
      clear initial removeABC
      rcases removeACB with h | h | h
      · left; simp only [size, a, b, c] at *; omega
      · right; left; simp only [size, ac, a, b, c] at *; omega
      · right; right; simp only [size, ab, a, b, c] at *; omega
    · exfalso
      clear removeABC removeACB
      rcases initial with h | h | h <;> simp only [size, a, b, c] at h <;> omega

abbrev globalBound (p : Profile) : Prop :=
  size p < 2 * b p ∨ size p < 2 * c p ∨
  (a p ≤ b p ∧ a p ≤ c p) ∨
  (b p ≤ a p ∧ b p ≤ c p ∧ 2 * ac p < size p) ∨
  (c p ≤ a p ∧ c p ≤ b p ∧ 2 * ab p < size p)

/-- The initial pooled result suffices for the lower bound. -/
private theorem global_bound (early : Bool) (p : Profile) (h : losesA early p) :
    globalBound p := by
  simp only [losesA, wins, globalBound, size, a, b, c, ab, ac, bc] at *
  omega

set_option maxHeartbeats 10000000 in
theorem lower_bound (early : Bool) (p q : Profile)
    (equalSize : size q = size p) (h : paradox early p q) : 14 ≤ size p := by
  obtain ⟨hp, hq, hpq⟩ := h
  have hp' := local_bound early p hp
  have hq' := local_bound early q hq
  have hpq' := global_bound early _ hpq.1
  clear hp hq hpq
  rcases hp' with hp | hp | hp <;> rcases hq' with hq | hq | hq <;>
    rcases hpq' with hpq | hpq | hpq | hpq | hpq <;>
    simp only [pool, size, ab, ac, a, b, c] at * <;> omega

def north : Profile := ⟨7, 0, 1, 0, 0, 6⟩
def south : Profile := ⟨5, 0, 0, 6, 3, 0⟩

theorem minimum (early : Bool) :
    IsLeast {n : Nat | ∃ p q : Profile, size p = n ∧ size q = n ∧ paradox early p q} 14 := by
  constructor
  · refine ⟨north, south, rfl, rfl, ?_⟩
    cases early <;>
      simp +decide [paradox, stable]
  · rintro n ⟨p, q, hp, hq, holds⟩
    exact hp ▸ lower_bound early p q (hq.trans hp.symm) holds

#print axioms minimum

end Precinct
