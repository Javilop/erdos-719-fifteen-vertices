import Goodman
import MissingInside

/- A triangle in the pair graph of an inactive point is a missing triple. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

def outer (G : Family (Fin n)) := univ \ active G
def graph (G : Family (Fin n)) (x : Fin n) := Link x G ∩ (active G).powersetCard 2
def holes (G : Family (Fin n)) := (active G).powersetCard 3 \ G

theorem outer_count (G : Family (Fin n)) : (outer G).card + (active G).card = n := by
  rw [outer,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]

theorem holes_card (G : Family (Fin n)) : (holes G).card = lost G := by
  have t := card_sdiff_add_card_inter ((active G).powersetCard 3) G
  rw [card_powersetCard,inter_comm] at t
  unfold holes lost internal
  omega

theorem not_active (o : x ∈ outer G) : x ∉ active G := (mem_sdiff.mp o).2

theorem graph_sz (G : Family (Fin n)) (x : Fin n) : Uniform 2 (graph G x) :=
  fun _ t => (mem_powersetCard.mp (mem_inter.mp t).2).2

theorem graph_in (G : Family (Fin n)) (x : Fin n) : Inside (active G) (graph G x) :=
  fun _ t => (mem_powersetCard.mp (mem_inter.mp t).2).1

theorem missing_triangle (o : x ∈ outer G) (p : A ⊆ active G) (t : A.card = 3)
    (l : A.powersetCard 2 ⊆ Link x G) : A ∈ holes G := by
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨p,t⟩,?_⟩
  intro a
  exact not_active o (point_iff.mpr ⟨_,join_simplex t a (fun h => not_active o (p h)) l,mem_insert_self _ _⟩)

theorem triangle_pairs {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (e : ({a,b} : Finset α) ∈ F)
    (f : ({a,c} : Finset α) ∈ F) (g : ({b,c} : Finset α) ∈ F) :
    ({a,b,c} : Finset α).powersetCard 2 ⊆ F := by
  intro I h
  obtain ⟨s,w⟩ := mem_powersetCard.mp h
  by_cases u : a ∈ I
  · by_cases v : b ∈ I
    · have l : ({a,b} : Finset α) ⊆ I := insert_subset u (singleton_subset_iff.mpr v)
      have t := eq_of_subset_of_card_le l (by rw [w,card_eq_two.mpr ⟨_,_,ab,rfl⟩])
      exact t ▸ e
    have d : I ⊆ ({a,c} : Finset α) := by
      intro i m
      have r : i ≠ b := fun y => v (y ▸ m)
      simpa [r] using s m
    exact (eq_of_subset_of_card_le d (by rw [w,card_eq_two.mpr ⟨_,_,ac,rfl⟩])).symm ▸ f
  have d : I ⊆ ({b,c} : Finset α) := fun i m =>
    (mem_insert.mp (s m)).resolve_left (fun y => u (y ▸ m))
  exact (eq_of_subset_of_card_le d (by rw [w,card_eq_two.mpr ⟨_,_,bc,rfl⟩])).symm ▸ g

end Fifteen

end Sauer.Links
