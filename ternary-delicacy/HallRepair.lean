import Mathlib.Tactic

namespace HallRepair

abbrev Word := Nat → Nat
def Free (w : Word) (n : Nat) : Prop :=
  ∀ s p, 0 < p → s + 2*p ≤ n → ∃ i < p, w (s+i) ≠ w (s+p+i)

def patch (w : Word) (v : List Nat) : Word :=
  fun i => if i < v.length then v[i]! else w i

def window (w : Word) (s m : Nat) : List Nat :=
  (List.range m).map (fun j => w (s+j))

/-- A certificate proves every square beginning in the edited prefix is impossible. -/
theorem exclude_squares {w : Word} {v : List Nat} {n L : Nat}
    (hf : Free w n) (hL : v.length ≤ L)
    (short : ∀ s < v.length, ∀ p, 0 < p → p < L → s + 2*p ≤ n →
      ∃ i < p, patch w v (s+i) ≠ patch w v (s+p+i))
    (marker : ∀ s < v.length, ∀ t, v.length ≤ t → t+L ≤ n →
      window (patch w v) s L ≠ window w t L) :
    Free (patch w v) n := by
  intro s p hp hend
  by_cases hs : s < v.length
  · by_cases hsmall : p < L
    · exact short s hs p hp hsmall hend
    · by_contra! he
      apply marker s hs (s+p) (by omega) (by omega)
      unfold window
      apply List.map_congr_left
      intro j hj
      have hj' : j < L := List.mem_range.mp hj
      have hh := he j (by omega)
      simpa [patch,show ¬ (s+p+j < v.length) by omega] using hh
  · obtain ⟨i, hi, h⟩ := hf s p hp hend
    exact ⟨i, hi, by simpa [patch,show ¬ (s+i < v.length) by omega,
      show ¬ (s+p+i < v.length) by omega] using h⟩

end HallRepair
