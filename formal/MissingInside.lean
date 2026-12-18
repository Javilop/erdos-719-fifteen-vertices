import Active

/- Counting nonedges carried by the active points. -/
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

def lost (G : Family (Fin n)) := (active G).card.choose 3 - (internal G).card

theorem internal_eq (G : Family (Fin n)) : lost G + (internal G).card = (active G).card.choose 3 :=
  Nat.sub_add_cancel (internal_size G)

theorem lost12 (h : Critical J) (e : (active J).card = 12) : 27 ≤ lost J := by
  obtain ⟨K,u,w,p⟩ := internal_limited h e (by decide)
  have f := four_eq K
  have t := comp_size u
  have s := internal_eq J
  obtain ⟨x,y,b⟩ := tangent_bounds (comp_uniform K) (by rw [Fintype.card_fin]; decide)
  have a := block_inequality K (by decide) (by decide : 0 < 51) blocksTwelve_spec
  rw [Fintype.card_fin,show Nat.choose 12 2 = 66 by decide] at x y
  rw [e] at s
  rw [show Nat.choose 12 3 = 220 by decide] at s t
  rw [show Nat.choose 12 4 = 495 by decide] at a f
  omega

theorem lost13 (h : Critical J) (e : (active J).card = 13) : 45 ≤ lost J := by
  obtain ⟨K,u,w,p⟩ := internal_limited h e (by decide)
  have f := four_eq K
  have t := comp_size u
  have s := internal_eq J
  obtain ⟨x,y,b⟩ := tangent_bounds (comp_uniform K) (by rw [Fintype.card_fin]; decide)
  have a := block_inequality K (by decide) (by decide : 0 < 65) blocksThirteen_spec
  rw [Fintype.card_fin,show Nat.choose 13 2 = 78 by decide] at x y
  rw [e] at s
  rw [show Nat.choose 13 3 = 286 by decide] at s t
  rw [show Nat.choose 13 4 = 715 by decide] at a f
  omega

theorem lost14 (h : Critical J) (e : (active J).card = 14) : 71 ≤ lost J := by
  obtain ⟨K,u,w,p⟩ := internal_limited h e (by decide)
  have f := four_eq K
  have t := comp_size u
  have s := internal_eq J
  obtain ⟨x,y,b⟩ := tangent_bounds (comp_uniform K) (by rw [Fintype.card_fin]; decide)
  have a := block_inequality K (by decide) (by decide : 0 < 91) blocksFourteen_spec
  rw [Fintype.card_fin,show Nat.choose 14 2 = 91 by decide] at x y
  rw [e] at s
  rw [show Nat.choose 14 3 = 364 by decide] at s t
  rw [show Nat.choose 14 4 = 1001 by decide] at a f
  omega


end Fifteen

end Sauer.Links
