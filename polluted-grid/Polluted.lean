import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace Polluted
open Finset
def box (m n : ℕ) := range (m*n)
def gap (a b : ℕ) := max a b - min a b
-- Row-major numbering, with n columns.
def adjacent (n u v : ℕ) : Bool :=
  gap (u/n) (v/n) + gap (u%n) (v%n) == 1

-- An activation time gives an ordering of synchronous rounds (or single steps).
def Fills (n : ℕ) (live seed : Finset ℕ) : Prop :=
  seed ⊆ live ∧ ∃ time : ℕ → ℕ, ∀ v ∈ live, v ∉ seed →
    ∃ a ∈ live, ∃ b ∈ live, a ≠ b ∧ adjacent n a v ∧ adjacent n b v ∧
      time a < time v ∧ time b < time v

-- Universal upper bound, the missing direction of the published equality.
def SharpUpper : Prop := ∀ m n : ℕ, 2 ≤ n → n ≤ m →
  ∀ holes : Finset ℕ, holes ⊆ box m n → 1 ≤ holes.card →
    holes.card ≤ ((n-2)*(m-2)+1)/2 →
    ∃ seed : Finset ℕ, seed.card ≤ (m+n+1)/2 + holes.card ∧
      Fills n (box m n \ holes) seed

def radius (u : ℕ) := gap (u/7) 3 + gap (u%7) 3
def blocked := (box 7 7).filter (fun u => radius u = 2)
def live := box 7 7 \ blocked
def leaves := (box 7 7).filter (fun u => radius u = 1)
def exterior := (box 7 7).filter (fun u => 2 < radius u)
def edge (a b : ℕ) : ℕ × ℕ := (min a b, max a b)
def exteriorEdges := exterior.biUnion fun a =>
  (({a+1, a+7} : Finset ℕ).filter (fun b => b ∈ exterior ∧ adjacent 7 a b)).image (edge a)
def later (t : ℕ → ℕ) (e : ℕ × ℕ) := if t e.1 < t e.2 then e.2 else e.1

private theorem later_edge (t : ℕ → ℕ) {a v : ℕ} (h : t a < t v) :
    later t (edge a v) = v := by
  rcases le_total a v with hav | hva
  · simp [later,edge,min_eq_left hav,max_eq_right hav,h]
  · simp [later,edge,min_eq_right hva,max_eq_left hva, Nat.not_lt_of_ge h.le]

private theorem different_edges {a b v : ℕ} (h : a ≠ b) : edge a v ≠ edge b v := by
  intro eq
  have h₁ := congrArg Prod.fst eq
  have h₂ := congrArg Prod.snd eq
  simp only [edge] at h₁ h₂
  omega

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem exterior_incidence :
    ∀ v ∈ exterior, ∀ a ∈ live, adjacent 7 a v = true → edge a v ∈ exteriorEdges := by decide +kernel

private theorem leaf_neighbors :
    ∀ v ∈ leaves, ∀ a ∈ live, adjacent 7 a v = true → a = 24 := by decide +kernel

theorem seed_lower (seed : Finset ℕ) (fills : Fills 7 live seed) : 16 ≤ seed.card := by
  obtain ⟨_, time, causes⟩ := fills
  have leLive : leaves ⊆ live := by decide +kernel
  have exLive : exterior ⊆ live := by decide +kernel
  have force : leaves ⊆ seed := by
    intro v hv
    by_contra h
    obtain ⟨a,ha,b,hb,hne,h1,h2,_,_⟩ := causes v (leLive hv) h
    exact hne ((leaf_neighbors v hv a ha h1).trans (leaf_neighbors v hv b hb h2).symm)
  let missing := exterior \ seed
  have two (v : ℕ) (hm : v ∈ missing) :
      2 ≤ (exteriorEdges.filter (fun e => later time e = v)).card := by
    obtain ⟨hv,hs⟩ := mem_sdiff.mp hm
    obtain ⟨a,ha,b,hb,hne,h1,h2,hta,htb⟩ := causes v (exLive hv) hs
    exact one_lt_card.mpr ⟨edge a v, mem_filter.mpr ⟨exterior_incidence v hv a ha h1,
      later_edge time hta⟩, edge b v, mem_filter.mpr ⟨exterior_incidence v hv b hb h2,
      later_edge time htb⟩, different_edges hne⟩
  have budget : missing.card * 2 ≤ exteriorEdges.card := calc
    _ = ∑ _v ∈ missing, (2 : ℕ) := by simp
    _ ≤ ∑ v ∈ missing, (exteriorEdges.filter (fun e => later time e = v)).card :=
      sum_le_sum two
    _ = _ := sum_card_fiberwise_eq_card_filter exteriorEdges missing (later time)
    _ ≤ _ := card_le_card (filter_subset _ _)
  have cnt := card_sdiff_add_card_inter exterior seed
  have unionSub : leaves ∪ (exterior ∩ seed) ⊆ seed := union_subset force inter_subset_right
  have dj : Disjoint leaves exterior := by decide +kernel
  have size := card_le_card unionSub
  rw [card_union_of_disjoint (dj.mono_right inter_subset_left)] at size
  have hE : exteriorEdges.card = 48 := by decide +kernel
  have hO : exterior.card = 36 := by decide +kernel
  have hL : leaves.card = 4 := by decide +kernel
  change (exterior \ seed).card * 2 ≤ exteriorEdges.card at budget
  omega

theorem refutes_sharpness : ¬ SharpUpper := by
  intro h
  obtain ⟨s,hs,hfill⟩ := h 7 7 (by decide) (by decide) blocked (filter_subset _ _)
    (by decide +kernel) (by decide +kernel)
  have count : blocked.card = 8 := by decide +kernel
  have lower := seed_lower s hfill
  omega

-- Direct synchronous dynamics, independent of the chronological certificate.
def activeAt (n : ℕ) (live seed : Finset ℕ) : ℕ → Finset ℕ
  | 0 => seed
  | k+1 =>
    let old := activeAt n live seed k
    old ∪ live.filter (fun v => 2 ≤ (old.filter (fun u => adjacent n u v)).card)

def Percolates (n : ℕ) (live seed : Finset ℕ) : Prop :=
  seed ⊆ live ∧ ∃ k, live ⊆ activeAt n live seed k

private theorem active_subset {n : ℕ} {l s : Finset ℕ} (hs : s ⊆ l) (k : ℕ) :
    activeAt n l s k ⊆ l := by
  induction k with
  | zero => exact hs
  | succ k ih => exact union_subset ih (filter_subset _ _)

private theorem times_of_percolation {n : ℕ} {l s : Finset ℕ} (h : Percolates n l s) :
    Fills n l s := by
  classical
  obtain ⟨sub,k,hk⟩ := h
  let seen (v : ℕ) := ∃ j, v ∈ activeAt n l s j
  let t (v : ℕ) := if hv : seen v then Nat.find hv else 0
  have first (v : ℕ) (hv : v ∈ l) : v ∈ activeAt n l s (t v) := by
    have seen_v : seen v := ⟨k,hk hv⟩
    simpa [t,seen_v] using Nat.find_spec seen_v
  have early (v j : ℕ) (hv : v ∈ activeAt n l s j) : t v ≤ j := by
    have seen_v : seen v := ⟨j,hv⟩
    simpa [t,seen_v] using Nat.find_min' seen_v hv
  refine ⟨sub,t,?_⟩
  intro v hv hseed
  have hfirst := first v hv
  cases eqt : t v with
  | zero =>
      rw [eqt] at hfirst
      exact (hseed hfirst).elim
  | succ j =>
      rw [eqt] at hfirst
      have absent : v ∉ activeAt n l s j := by
        intro present
        have := early v j present
        omega
      have two := (mem_filter.mp ((mem_union.mp hfirst).resolve_left absent)).2
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp two
      obtain ⟨pa,aa⟩ := mem_filter.mp ha
      obtain ⟨pb,ab⟩ := mem_filter.mp hb
      exact ⟨a,active_subset sub j pa,b,active_subset sub j pb,hab,aa,ab,
        Nat.lt_succ_of_le (early a j pa),Nat.lt_succ_of_le (early b j pb)⟩

def seeds16 : Finset ℕ := {3, 9, 11, 15, 17, 19, 21, 23, 25, 27, 31, 37, 41, 42, 45, 47}

theorem witness_exact :
    (∀ s, Percolates 7 live s → 16 ≤ s.card) ∧
    (seeds16.card = 16 ∧ Percolates 7 live seeds16) := by
  refine ⟨fun s h => seed_lower s (times_of_percolation h), by decide,
    by decide +kernel, 25, ?_⟩
  -- Each update contains the previous round, so a synchronous check also
  -- validates the independently supplied seed configuration.
  decide +kernel

def UniversalSharpUpper : Prop := ∀ m n : ℕ, 2 ≤ n → n ≤ m →
  ∀ holes : Finset ℕ, holes ⊆ box m n → 1 ≤ holes.card →
    holes.card ≤ ((n-2)*(m-2)+1)/2 →
    ∃ seed : Finset ℕ, seed.card ≤ (m+n+1)/2 + holes.card ∧
      Percolates n (box m n \ holes) seed

theorem counterexample : ¬ UniversalSharpUpper := by
  intro universal
  apply refutes_sharpness
  intro m n hn hm holes inside positive admissible
  obtain ⟨s,size,fill⟩ := universal m n hn hm holes inside positive admissible
  exact ⟨s,size,times_of_percolation fill⟩

theorem exact_counterexample :
    ¬ UniversalSharpUpper ∧
    (∀ s, Percolates 7 live s → 16 ≤ s.card) ∧
    seeds16.card = 16 ∧ Percolates 7 live seeds16 :=
  ⟨counterexample, witness_exact⟩

end Polluted
