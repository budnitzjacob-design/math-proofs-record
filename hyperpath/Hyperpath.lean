import Mathlib

namespace Hyperpath

/-- Edge e of the q+1-uniform hyperpath has the consecutive vertices qe,...,q(e+1). -/
def OnEdge (q e x : ℕ) : Prop := q*e ≤ x ∧ x ≤ q*(e+1)

/-- Two increasing positions are independent precisely when a junction lies strictly between them. -/
def Apart (q x y : ℕ) : Prop := ∃ c : ℕ, x < q*c ∧ q*c < y

theorem apart_iff {n q x y : ℕ} (hq : 0 < q) (hy : y ≤ n*q) :
    Apart q x y ↔ x < y ∧ ∀ e < n, ¬(OnEdge q e x ∧ OnEdge q e y) := by
  constructor
  · rintro ⟨c,hx,hcy⟩
    refine ⟨hx.trans hcy, ?_⟩
    intro e _ he
    rcases he with ⟨⟨hex,_⟩,⟨_,hey⟩⟩
    by_cases hc : c ≤ e
    · exact (not_lt_of_ge ((Nat.mul_le_mul_left q hc).trans hex)) hx
    · have h := Nat.mul_le_mul_left q (show e+1 ≤ c by omega)
      omega
  · rintro ⟨hxy,h⟩
    let e := x / q
    have hen : e < n := (Nat.div_lt_iff_lt_mul hq).mpr (hxy.trans_le hy)
    have hl : q*e ≤ x := by simpa [e, Nat.mul_comm] using Nat.div_mul_le_self x q
    have hu : x < q*(e+1) := by
      rw [Nat.mul_comm q]
      exact (Nat.div_lt_iff_lt_mul hq).mp (show x/q < e+1 by omega)
    refine ⟨e+1,hu,?_⟩
    by_contra! hbad
    exact h e hen ⟨⟨hl,hu.le⟩,⟨hl.trans hxy.le,hbad⟩⟩

abbrev Middle (n q r : ℕ) := Fin r → Fin (n*q+1)
abbrev Frame (n q r : ℕ) := Fin n × Middle n q r × Fin n
abbrev Raw (n q r : ℕ) := Fin (n*q) × Middle n q r × Fin (n*q)

/-- Bounding cuts for the first and last points; all middle pairs must also be independent. -/
def Conditions {n q r : ℕ} (l u : ℕ → Prop) (m : Middle n q r) : Prop :=
  (∃ c, l c ∧ u c) ∧
  (∀ i, ∃ c, l c ∧ q*c < (m i).val) ∧
  (∀ i, ∃ c, (m i).val < q*c ∧ u c) ∧
  ∀ i j, i < j → Apart q (m i).val (m j).val

/-- A size-(r+2) set in increasing vertex order. The first point is x and the last is y+1. -/
def Independent {n q r : ℕ} (s : Raw n q r) : Prop :=
  Conditions (fun c => s.1.val < q*c) (fun c => q*c < s.2.2.val+1) s.2.1

def Admissible {n q r : ℕ} (f : Frame n q r) : Prop :=
  Conditions (fun c => f.1.val < c) (fun c => c ≤ f.2.2.val) f.2.1

private def unpack (n q r : ℕ) : Frame n q r × (Fin q × Fin q) ≃ Raw n q r where
  toFun := fun ⟨⟨i,m,j⟩,a,b⟩ => (finProdFinEquiv (i,a),m,finProdFinEquiv (j,b))
  invFun := fun ⟨x,m,y⟩ =>
    (((finProdFinEquiv.symm x).1,m,(finProdFinEquiv.symm y).1),
     (finProdFinEquiv.symm x).2,(finProdFinEquiv.symm y).2)
  left_inv := by rintro ⟨⟨i,m,j⟩,a,b⟩; simp
  right_inv := by
    rintro ⟨x,m,y⟩
    change (finProdFinEquiv (finProdFinEquiv.symm x),m,finProdFinEquiv (finProdFinEquiv.symm y)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem left_cut {q c i a : ℕ} (ha : a < q) :
    a+q*i < q*c ↔ i < c := by
  constructor
  · intro h
    by_contra! hh
    have := Nat.mul_le_mul_left q hh
    omega
  · intro h
    have h' := Nat.mul_le_mul_left q (show i+1 ≤ c by omega)
    rw [Nat.mul_add, Nat.mul_one] at h'
    omega

private theorem right_cut {q c j b : ℕ} (hb : b < q) :
    q*c < b+q*j+1 ↔ c ≤ j := by
  constructor
  · intro h
    by_contra! hh
    have h' := Nat.mul_le_mul_left q (show j+1 ≤ c by omega)
    rw [Nat.mul_add, Nat.mul_one] at h'
    omega
  · intro h
    have := Nat.mul_le_mul_left q h
    omega

private theorem unpack_valid {n q r : ℕ} (s : Frame n q r × (Fin q × Fin q)) :
    Independent (unpack n q r s) ↔ Admissible s.1 := by
  rcases s with ⟨⟨i,m,j⟩,a,b⟩
  change Conditions (fun c => a.val+q*i.val < q*c) (fun c => q*c < b.val+q*j.val+1) m ↔ _
  simp only [left_cut a.isLt, right_cut b.isLt]
  rfl

/-- The two labels are free in every fiber, even when the middle is empty. -/
def endpointEquiv (n q r : ℕ) :
    {s : Raw n q r // Independent s} ≃ {f : Frame n q r // Admissible f} × (Fin q × Fin q) :=
  let e := unpack n q r
  { toFun := fun s =>
      let z := e.symm s.val
      (⟨z.1,(unpack_valid z).mp (by simpa [z,e] using s.property)⟩,z.2)
    invFun := fun z => ⟨e (z.1.val,z.2),(unpack_valid _).mpr z.1.property⟩
    left_inv := by intro s; apply Subtype.ext; exact e.apply_symm_apply _
    right_inv := by
      rintro ⟨⟨f,hf⟩,labels⟩
      simp [e] }

theorem square_dvd (n q r : ℕ) :
    q^2 ∣ Nat.card {s : Raw n q r // Independent s} := by
  rw [Nat.card_congr (endpointEquiv n q r), Nat.card_prod, Nat.card_prod]
  simp [pow_two]

end Hyperpath
