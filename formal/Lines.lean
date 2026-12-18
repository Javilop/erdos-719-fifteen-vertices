import Nine

/- A Boolean test for lists of blocks. Its soundness does not use external code. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links


structure LineBlock (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n

namespace LineBlock
variable {n : ℕ}
def row (x : LineBlock n) : Finset (Fin n) := {x.a,x.b,x.c}
def ordered (x : LineBlock n) : Bool :=
  x.a.val < x.b.val && x.b.val < x.c.val
def out (u : Fin n) (y : LineBlock n) : Bool :=
  u.val != y.a.val && u.val != y.b.val && u.val != y.c.val
def far (x y : LineBlock n) : Bool :=
  let p := out x.a y
  let q := out x.b y
  let r := out x.c y
  (p && (q || r)) || (q && r)
def valid : List (LineBlock n) → Bool
  | [] => true
  | x :: xs => ordered x && xs.all (far x) && valid xs

theorem order_iff (x : LineBlock n) : x.ordered = true ↔
    x.a < x.b ∧ x.b < x.c := by
  simp [ordered]

theorem out_iff (x : Fin n) (y : LineBlock n) : out x y = true ↔ x ∉ y.row := by
  simp [out,row,Fin.ext_iff,and_assoc]

theorem card_row (x : LineBlock n) (hx : x.ordered) : x.row.card = 3 := by
  obtain ⟨a,b⟩ := (order_iff x).mp hx
  simp [row,card_insert_of_notMem,ne_of_lt a,ne_of_lt b,ne_of_lt (a.trans b)]

theorem far_apart (x y : LineBlock n) (hx : x.ordered) (z : x.far y) :
    ¬ Touch x.row y.row := by
  intro t
  obtain ⟨a,b⟩ := (order_iff x).mp hx
  simp only [far,Bool.or_eq_true,Bool.and_eq_true,out_iff] at z
  have r : x.a ∈ x.row := by simp [row]
  have s : x.b ∈ x.row := by simp [row]
  have w : x.c ∈ x.row := by simp [row]
  rcases z with ⟨p,q|q⟩|⟨p,q⟩
  · exact (ne_of_lt a) (t.unique r p s q)
  · exact (ne_of_lt (a.trans b)) (t.unique r p w q)
  · exact (ne_of_lt b) (t.unique s p w q)

def family (xs : List (LineBlock n)) : Family (Fin n) := (xs.map row).toFinset

theorem sound (xs : List (LineBlock n)) (v : valid xs) :
    (family xs).card = xs.length ∧ Uniform 3 (family xs) ∧ Packed (family xs) := by
  induction xs with
  | nil => simp [family,Uniform,Packed]
  | cons x xs ih =>
    simp only [valid,Bool.and_eq_true,List.all_eq_true] at v
    obtain ⟨⟨ord,g⟩,s⟩ := v
    obtain ⟨ct,h,p⟩ := ih s
    have sep : ∀ Y ∈ family xs, ¬ Touch x.row Y := by
      intro Y y
      obtain ⟨z,u,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp y)
      exact x.far_apart z ord (g z u)
    have fresh : x.row ∉ family xs := fun u => sep _ u (self_touch _)
    rw [show family (x::xs) = insert x.row (family xs) by simp [family]]
    refine ⟨by rw [card_insert_of_notMem fresh,ct,List.length_cons], ?_, p.add (fun _ z w => sep _ z w.symm)⟩
    intro Y y
    rcases mem_insert.mp y with rfl|a
    · exact x.card_row ord
    · exact h _ a

end LineBlock


def linesList : List (LineBlock 15) :=
  [⟨0,1,2⟩,
   ⟨0,3,4⟩,
   ⟨0,5,6⟩,
   ⟨0,7,8⟩,
   ⟨0,9,10⟩,
   ⟨0,11,12⟩,
   ⟨0,13,14⟩,
   ⟨1,3,5⟩,
   ⟨1,4,6⟩,
   ⟨1,7,9⟩,
   ⟨1,8,10⟩,
   ⟨1,11,13⟩,
   ⟨1,12,14⟩,
   ⟨2,3,6⟩,
   ⟨2,4,5⟩,
   ⟨2,7,10⟩,
   ⟨2,8,9⟩,
   ⟨2,11,14⟩,
   ⟨2,12,13⟩,
   ⟨3,7,11⟩,
   ⟨3,8,12⟩,
   ⟨3,9,13⟩,
   ⟨3,10,14⟩,
   ⟨4,7,12⟩,
   ⟨4,8,11⟩,
   ⟨4,9,14⟩,
   ⟨4,10,13⟩,
   ⟨5,7,13⟩,
   ⟨5,8,14⟩,
   ⟨5,9,11⟩,
   ⟨5,10,12⟩,
   ⟨6,7,14⟩,
   ⟨6,8,13⟩,
   ⟨6,9,12⟩,
   ⟨6,10,11⟩]

def lines15 := LineBlock.family linesList

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem lines_spec :
    lines15.card = 35 ∧ Uniform 3 lines15 ∧ Packed lines15 := by
  have v : LineBlock.valid linesList = true := by decide +kernel
  exact LineBlock.sound linesList v

end Sauer.Links
