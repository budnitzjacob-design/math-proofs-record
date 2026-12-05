import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace GridParity
-- A point can be padded by zero coordinates beyond the grid dimension.
abbrev Point := ℕ → ℕ
abbrev Edge := Point × ℕ
def bump (x : Point) (i : ℕ) : Point := fun k => x k + if k=i then 1 else 0
def weight (e : Edge) : ℕ := ∑ k ∈ Finset.range e.2, e.1 k

structure Square where
  base : Point
  i : ℕ
  j : ℕ
  increasing : i < j

def boundary (s : Square) : List Edge :=
  [(s.base,s.i), (bump s.base s.i,s.j), (bump s.base s.j,s.i), (s.base,s.j)]

private theorem weight_bump (p : Point) (i j : ℕ) :
    weight (bump p i,j) = weight (p,j) + if i<j then 1 else 0 := by
  simp [weight,bump, Finset.sum_add_distrib]

theorem square_parity (s : Square) : ((s |> boundary).map weight).sum % 2 = 1 := by
  have lt := s.increasing
  simp [boundary, weight_bump, lt, Nat.not_lt_of_ge lt.le]
  omega

private theorem boundary_sum (faces : List Square) :
    (((faces.flatMap boundary).map weight).sum) % 2 = faces.length % 2 := by
  induction faces with
  | nil => rfl
  | cons s rest ih =>
    have hs := square_parity s
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons]
    omega

-- The incidence premise counts both sides of every edge, including the outer face.
theorem even_faces (faces : List Square) (edges : List Edge)
    (inc : (faces.flatMap boundary).Perm (edges ++ edges)) :
    faces.length % 2 = 0 := by
  have h := (inc.map weight).sum_eq
  rw [List.map_append,List.sum_append] at h
  have hf := boundary_sum faces
  omega

theorem odd_order_obstruction {vertices : ℕ} (oddOrder : vertices % 2 = 1)
    (faces : List Square) (edges : List Edge) (euler : faces.length + 2 = vertices) :
    ¬ (faces.flatMap boundary).Perm (edges ++ edges) := by
  intro inc
  have h := even_faces faces edges inc
  omega
-- This interface keeps the two published graph-embedding inputs explicit.
-- The port of those results to Lean is separate from the new obstruction.
theorem exact_from_published_bounds (vertices skew pi : ℕ)
    (oddOrder : vertices % 2 = 1) (lower : pi ≤ skew) (upper : skew ≤ pi+1)
    (equality_map : skew = pi → ∃ (faces : List Square) (edges : List Edge),
      faces.length + 2 = vertices ∧ (faces.flatMap boundary).Perm (edges ++ edges)) :
    skew = pi+1 := by
  by_contra unequal
  have eq : skew = pi := by omega
  obtain ⟨faces, edges, euler, inc⟩ := equality_map eq
  exact odd_order_obstruction oddOrder faces edges euler inc
end GridParity
