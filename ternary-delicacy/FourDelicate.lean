import Mathlib

namespace FourDelicate

abbrev Letter := Fin 3
abbrev Word := List Letter

def startsOK (w : Word) : Bool :=
  (List.range (w.length / 2)).all fun q =>
    let p := q+1
    w.take p != (w.drop p).take p

def free : Word → Bool
  | [] => true
  | a::w => startsOK (a::w) && free w

def dist : Word → Word → Nat
  | a::u,b::v => (if a=b then 0 else 1) + dist u v
  | _,_ => 0

def letters : List Letter := [0,1,2]
theorem mem_letters (x : Letter) : x ∈ letters := by fin_cases x <;> decide

def layer (k : Nat) : Word → List (Word × Nat)
  | [] => [([],0)]
  | a::u => (layer k u).flatMap fun z => letters.filterMap fun b =>
      let v := b :: z.1
      let d := (if a=b then 0 else 1) + z.2
      if d ≤ k ∧ startsOK v then some (v,d) else none

theorem complete (k : Nat) (u v : Word) (hlen : u.length = v.length)
    (hf : free v) (hd : dist u v ≤ k) : (v,dist u v) ∈ layer k u := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp_all [dist,layer]
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have h := Bool.and_eq_true_iff.mp hf
      have hd' : dist u v ≤ k := by unfold dist at hd; omega
      apply List.mem_flatMap.mpr
      refine ⟨(v,dist u v), ih v (by simpa using hlen) h.2 hd', ?_⟩
      apply List.mem_filterMap.mpr
      refine ⟨b,mem_letters b,?_⟩
      simp [dist] at hd ⊢
      simp_all

def seed : Word := [
0,1,2,0,2,1,2,0,1,0,2,1,2,0,2,1,0,1,2,0,2,1,2,0,1,0,2,1,0,1,2,0,1,0,2,1,2,0,2,1,0,1,2,0,2,1,2,0,1,0,2,1,2,0,2,1]

theorem seed_length : seed.length = 56 := by decide
theorem seed_free : free seed = true := by native_decide
theorem certificate : layer 4 seed = [(seed,0)] := by native_decide
theorem four_delicate (v : Word) (len : v.length = seed.length)
    (hf : free v = true) (hd : dist seed v ≤ 4) : v = seed := by
  have h := complete 4 seed v len.symm hf hd
  rw [certificate] at h
  simpa using (congrArg Prod.fst (List.mem_singleton.mp h))

def shortestSeed : Word := [0,1,2,1,0,1,2,0,2,1,0,1,2,1,0,2,0,1,2,1,0,1,2,0,2,1,0,2,0,1,2,0,2,1,0,1,2,1,0,2,0,1,2,1,0,1,2,0,2,1,0,1,2,1,0]

theorem shortestSeed_length : shortestSeed.length = 55 := by decide
theorem shortestSeed_free : free shortestSeed = true := by native_decide
theorem shortestSeed_certificate : layer 4 shortestSeed = [(shortestSeed,0)] := by native_decide
theorem shortestSeed_four_delicate (v : Word) (len : v.length = shortestSeed.length)
    (hf : free v = true) (hd : dist shortestSeed v ≤ 4) : v = shortestSeed := by
  have h := complete 4 shortestSeed v len.symm hf hd
  rw [shortestSeed_certificate] at h
  simpa using (congrArg Prod.fst (List.mem_singleton.mp h))

def seedFive : Word := [1,0,1,2,0,2,1,2,0,1,0,2,1,2,0,2,1,0,1,2,0,2,1,2,0,1,0,2,1,0,1,2,0,1,0,2,1,2,0,2,1,0,1,2,0,2,1,2,0,1,0,2,1,2,0,2,1,0,2,0,1,2,0,2,1,2,0,1,0,2,1,2,0,2,1,0,1,2,0,2,1,2,0,1,0,2,1,0,1,2,0,1,0,2,1,2,0,2,1,0,1,2,0,2,1,2,0,1,0,2,1,2,0,2,1,0,1]

theorem seedFive_length : seedFive.length = 117 := by decide
theorem seedFive_free : free seedFive = true := by native_decide
theorem seedFive_certificate : layer 5 seedFive = [(seedFive,0)] := by native_decide
theorem five_delicate (v : Word) (len : v.length = seedFive.length)
    (hf : free v = true) (hd : dist seedFive v ≤ 5) : v = seedFive := by
  have h := complete 5 seedFive v len.symm hf hd
  rw [seedFive_certificate] at h
  simpa using (congrArg Prod.fst (List.mem_singleton.mp h))

/-- Every pair of adjacent length-p factors, at every starting position. -/
def SquareFree (w : Word) : Prop :=
  ∀ i p : Nat, 0 < p → 2*p ≤ (w.drop i).length →
    (w.drop i).take p ≠ ((w.drop i).drop p).take p

theorem startsOK_iff (w : Word) : startsOK w = true ↔
    ∀ p : Nat, 0 < p → 2*p ≤ w.length → w.take p ≠ (w.drop p).take p := by
  simp only [startsOK, List.all_eq_true, List.mem_range, bne_iff_ne]
  constructor
  · intro h p hp hfit
    cases p with
    | zero => omega
    | succ q => exact h q (by omega)
  · intro h q hq
    exact h (q+1) (by omega) (by omega)

theorem free_iff (w : Word) : free w = true ↔ SquareFree w := by
  induction w with
  | nil => simp [free,SquareFree]; omega
  | cons a u ih =>
    rw [free, Bool.and_eq_true_iff, startsOK_iff, ih]
    constructor
    · rintro ⟨h,ht⟩ i
      cases i with
      | zero => simpa using h
      | succ i => simpa using ht i
    · intro h
      exact ⟨by simpa using h 0, fun i => by simpa using h (i+1)⟩

theorem exact_five_statement :
    SquareFree seedFive ∧ ∀ v, v.length = seedFive.length → SquareFree v →
      dist seedFive v ≤ 5 → v = seedFive :=
  ⟨(free_iff _).mp seedFive_free, fun v hv hf hd =>
    five_delicate v hv ((free_iff _).mpr hf) hd⟩

def hallBlock : Nat → Word
  | 0 => [0]
  | n+1 => (hallBlock n).flatMap fun x =>
    if x = 0 then [0,1,2] else if x = 1 then [0,2] else [1]

def hallFactor : Word := ((hallBlock 8).drop 84).take 55
theorem hallFactor_length : hallFactor.length = 55 := by native_decide
theorem hallFactor_free : free hallFactor = true := by native_decide
theorem hallFactor_certificate : layer 4 hallFactor = [(hallFactor,0)] := by native_decide
theorem exact_hall_witness :
    SquareFree hallFactor ∧ ∀ v, v.length = hallFactor.length → SquareFree v →
      dist hallFactor v ≤ 4 → v = hallFactor := by
  refine ⟨(free_iff _).mp hallFactor_free, ?_⟩
  intro v hv hf hd
  have h := complete 4 hallFactor v hv.symm ((free_iff _).mpr hf) hd
  rw [hallFactor_certificate] at h
  simpa using (congrArg Prod.fst (List.mem_singleton.mp h))

end FourDelicate
