import ExteriorGraph

/- Bounding the edges at one inactive point using just the holes on the active set. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

open GreedyCut

theorem holes_sz (G : Family (Fin n)) : Uniform 3 (holes G) :=
  fun _ h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2

theorem nbrs (G : Family (Fin n)) (x a : Fin n) : adj (graph G x) a ⊆ active G :=
  (adj_sub (graph_in G x) a).trans (erase_subset _ _)

theorem holes_at_edge (o : x ∈ outer G) {a b : Fin n} (d : a ≠ b)
    (e : ({a,b} : Finset (Fin n)) ∈ graph G x) :
    (adj (graph G x) a ∩ adj (graph G x) b).card ≤ valence (holes G) {a,b} := by
  rw [←valence_points (holes_sz G) (card_eq_two.mpr ⟨_,_,d,rfl⟩)]
  apply card_le_card
  intro c h
  obtain ⟨l,r⟩ := mem_inter.mp h
  obtain ⟨ac,f⟩ := (mem_adj (graph_sz G x)).mp l
  obtain ⟨bc,g⟩ := (mem_adj (graph_sz G x)).mp r
  have p := graph_in G x _ e
  have q : c ∈ active G := nbrs G x a l
  have s : ({a,b,c} : Finset (Fin n)) ⊆ active G := by
    simp only [insert_subset_iff,singleton_subset_iff] at p ⊢
    exact ⟨p.1,p.2,q⟩
  have u := missing_triangle o s (card_eq_three.mpr ⟨_,_,_,d,ac,bc,rfl⟩)
    ((triangle_pairs d ac bc e f g).trans inter_subset_left)
  refine mem_filter.mpr ⟨mem_univ _,at_link.mpr ⟨by simp [ac.symm,bc.symm],?_⟩⟩
  rwa [show insert c ({a,b} : Finset (Fin n)) = {a,b,c} by ext; simp [or_comm,or_left_comm]]

theorem degree_pair (o : x ∈ outer G) (T : Finset (Fin n)) (t : T ∈ graph G x) :
    (∑ a ∈ T, deg (graph G x) a) ≤ (active G).card + valence (holes G) T := by
  obtain ⟨a,b,d,rfl⟩ := card_eq_two.mp (graph_sz G x _ t)
  rw [sum_insert (by simpa using d),sum_singleton,deg,deg,←card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset (nbrs G x a) (nbrs G x b))) (holes_at_edge o d t)

theorem graph_limit (o : x ∈ outer G) (p : 0 < (active G).card) (k : ℕ) :
    8*k*(graph G x).card ≤ (active G).card^2*(graph G x).card + 4*k^2 + 3*(active G).card*Fifteen.lost G := by
  have h := goodman (graph_sz G x) (graph_in G x) p _ (holes_sz G) (degree_pair o) k
  rwa [holes_card] at h

end Fifteen

end Sauer.Links
