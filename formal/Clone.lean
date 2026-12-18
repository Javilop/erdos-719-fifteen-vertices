import Adjoin

/- The two extra triples through a vertex and its clone. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

def clonePairs (x : α) (H : Family α) (W : Finset α) :=
  addPoint x (Link x H) (W.powersetCard 1)

theorem avoid_self : v ∉ pts (Link v F) := by
  intro t
  obtain ⟨_,u,x⟩ := point_iff.mp t
  exact (at_link.mp u).1 x

theorem clone_avoid (u : G.IsUniform 3) (z : simplices G 3 = ∅)
    (miss : ∀ I ∈ A.powersetCard 2, I ∉ Link x G) :
    ∀ T ∈ G, ¬ T.powersetCard 2 ⊆ clonePairs x G A := by
  intro T t inc
  by_cases k : x ∈ T
  · have s : T.erase x ∈ A.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem k,u _ t]⟩
      intro w q
      obtain ⟨d,f⟩ := mem_erase.mp q
      have j : ({x,w} : Finset (Fin n)) ∈ T.powersetCard 2 :=
        mem_powersetCard.mpr ⟨insert_subset k (singleton_subset_iff.mpr f),card_eq_two.mpr ⟨_,_,d.symm,rfl⟩⟩
      rcases mem_union.mp (inc j) with l|l
      · exact ((at_link.mp l).1 (mem_insert_self _ _)).elim
      obtain ⟨I,i,e⟩ := mem_image.mp l
      have r : w ∈ insert x I := by rw [e]; simp
      exact (mem_powersetCard.mp i).1 ((mem_insert.mp r).resolve_left d)
    exact miss _ s (at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase k]⟩)
  have f : T.powersetCard 2 ⊆ Link x G := by
    intro I i
    rcases mem_union.mp (inc i) with l|l
    · exact l
    obtain ⟨U,_,rfl⟩ := mem_image.mp l
    exact (k ((mem_powersetCard.mp i).1 (mem_insert_self _ _))).elim
  have p := join_simplex (u _ t) t k f
  rw [z] at p
  exact notMem_empty _ p

theorem clone_step (u : G.IsUniform 3) (z : simplices G 3 = ∅) (a : y ∉ pts G)
    (d : x ≠ y) (out : x ∉ A) (ex : y ∉ A) (miss : ∀ I ∈ A.powersetCard 2, I ∉ Link x G) :
    ∃ J : Family (Fin n), J.IsUniform 3 ∧ simplices J 3 = ∅ ∧
      J.card = G.card + ((Link x G).card+A.card) := by
  let L := clonePairs x G A
  have m : x ∉ pts (A.powersetCard 1) := by
    intro h
    obtain ⟨I,i,w⟩ := point_iff.mp h
    exact out ((mem_powersetCard.mp i).1 w)
  have w : y ∉ pts L := by
    intro l
    obtain ⟨I,i,p⟩ := point_iff.mp l
    rcases mem_union.mp i with h|h
    · exact a (point_iff.mpr ⟨_,(at_link.mp h).2,mem_insert_of_mem p⟩)
    obtain ⟨J,j,rfl⟩ := mem_image.mp h
    exact ex ((mem_powersetCard.mp j).1 ((mem_insert.mp p).resolve_left d.symm))
  have s : Uniform 2 L := adjoin_size (at_link_size u) (fun _ t => (mem_powersetCard.mp t).2) m
  have c : L.card = (Link x G).card+A.card := by
    rw [show L = addPoint x (Link x G) (A.powersetCard 1) from rfl,adjoin_count avoid_self m,
      card_powersetCard,Nat.choose_one_right]
  exact ⟨addPoint y G L,adjoin_size u s w,adjoin_free a w z (clone_avoid u z miss),
    (adjoin_count a w).trans (congrArg (G.card + ·) c)⟩

end Fifteen

end Sauer.Links
