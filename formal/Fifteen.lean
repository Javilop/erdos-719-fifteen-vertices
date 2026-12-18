import InactiveTotals

/- Eliminate all three cases and close the induction at order fifteen. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

variable {J : Family (Fin 15)} {u v : Fin 15}

theorem exclude12 (h : Critical J) (i : Inputs) (e : (active J).card = 12) : False := by
  have g : (outer J).card = 3 := by have := outer_count J; omega
  have f := lost12 h e
  have l := internal_eq J
  have s := mixed_lower h i
  have d := combined_single (J:=J) (by omega) 42
  have t := combined_pairs J
  rw [e,show Nat.choose 12 3 = 220 by decide] at l
  rw [e] at s
  rw [e,g,show (12:ℕ)^2 = 144 by decide,show (42:ℕ)^2 = 1764 by decide] at d
  rw [e,g,show Nat.choose 12 2 = 66 by decide,show Nat.choose 3 2 = 3 by decide,
    show 3-1=2 by decide] at t
  omega

theorem exclude13 (h : Critical J) (i : Inputs) (e : (active J).card = 13) : False := by
  have g : (outer J).card = 2 := by have := outer_count J; omega
  have f := lost13 h e
  have l := internal_eq J
  have s := mixed_lower h i
  have d := combined_single (J:=J) (by omega) 51
  have t := combined_pairs J
  rw [e,show Nat.choose 13 3 = 286 by decide] at l
  rw [e] at s
  rw [e,g,show (13:ℕ)^2 = 169 by decide,show (51:ℕ)^2 = 2601 by decide] at d
  rw [e,g,show Nat.choose 13 2 = 78 by decide,show Nat.choose 2 2 = 1 by decide,
    show 2-1=1 by decide] at t
  by_cases low : lost J ≤ 45
  · have := integral_thirteen e low
    omega
  omega

theorem exclude14 (h : Critical J) (i : Inputs) (e : (active J).card = 14) : False := by
  have g : (outer J).card = 1 := by have := outer_count J; omega
  have f := lost14 h e
  have l := internal_eq J
  have s := mixed_lower h i
  have d := combined_single (J:=J) (by omega) 61
  have t := combined_pairs J
  rw [e,show Nat.choose 14 3 = 364 by decide] at l
  rw [e] at s
  rw [e,g,show (14:ℕ)^2 = 196 by decide,show (61:ℕ)^2 = 3721 by decide] at d
  rw [e,g,show Nat.choose 14 2 = 91 by decide,show Nat.choose 1 2 = 0 by decide,
    show 1-1=0 by decide] at t
  omega

theorem exclude (h : Critical J) (i : Inputs) : False := by
  have p := h.size i
  rcases (show (active J).card = 12 ∨ (active J).card = 13 ∨ (active J).card = 14 by omega) with a|a|a
  · exact exclude12 h i a
  · exact exclude13 h i a
  · exact exclude14 h i a

theorem numeric_fifteen (i : Inputs) (p : J.IsUniform 3) : costOK J := by
  classical
  by_contra v
  let L := J.powerset.filter fun X => ¬ costOK X
  have e : J ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),v⟩
  obtain ⟨G,g,m⟩ := exists_min_image L Finset.card ⟨J,e⟩
  obtain ⟨s,a⟩ := mem_filter.mp g
  have b := mem_powerset.mp s
  apply exclude (J:=G) _ i
  refine ⟨fun _ h => p _ (b h),a,?_⟩
  intro K t
  by_contra h
  have w : K ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (t.1.trans b),h⟩
  exact (not_lt_of_ge (m K w)) (card_lt_card t)

end Fifteen

end Sauer.Links
