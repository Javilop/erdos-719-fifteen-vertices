import Relabel

/- Adjoining an isolated point with a prescribed pair link. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

def addPoint (x : α) (H D : Family α) := H ∪ D.image (insert x)

theorem adjoin_count (a : v ∉ pts H) (b : v ∉ pts D) :
    (addPoint v H D).card = H.card + D.card := by
  have dj : Disjoint H (D.image (insert v)) := by
    refine disjoint_left.mpr ?_
    intro T t u
    obtain ⟨U,_,rfl⟩ := mem_image.mp u
    exact a (point_iff.mpr ⟨_,t,mem_insert_self _ _⟩)
  have f : D ⊆ Link v (addPoint v H D) := by
    intro T t
    exact at_link.mpr ⟨fun h => b (point_iff.mpr ⟨T,t,h⟩),
      mem_union_right _ (mem_image_of_mem _ t)⟩
  rw [addPoint,card_union_of_disjoint dj,cone_size f]

theorem adjoin_size (u : Uniform (r+1) H) (w : Uniform r D) (b : v ∉ pts D) :
    Uniform (r+1) (addPoint v H D) := by
  intro T t
  rcases mem_union.mp t with p|p
  · exact u _ p
  obtain ⟨U,z,rfl⟩ := mem_image.mp p
  rw [card_insert_of_notMem (show v ∉ U from fun i => b (point_iff.mpr ⟨U,z,i⟩)),w U z]

theorem join_simplex (s : A.card = 3) (a : A ∈ G) (p : x ∉ A) (d : A.powersetCard 2 ⊆ Link x G) :
    insert x A ∈ simplices G 3 := by
  refine simplex.mpr ⟨by rw [card_insert_of_notMem p,s],?_⟩
  intro T t
  obtain ⟨z,l⟩ := mem_powersetCard.mp t
  by_cases e : x ∈ T
  · have w : T.erase x ∈ A.powersetCard 2 := mem_powersetCard.mpr
      ⟨fun _ h => (mem_insert.mp (z (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1,
        by rw [card_erase_of_mem e,l]⟩
    exact (insert_erase e) ▸ (at_link.mp (d w)).2
  have q : T ⊆ A := fun _ h => (mem_insert.mp (z h)).resolve_left (fun f => e (f ▸ h))
  rwa [eq_of_subset_of_card_le q (by omega)]

theorem adjoin_free (a : x ∉ pts G) (b : x ∉ pts K) (z : simplices G 3 = ∅)
    (avoid : ∀ T ∈ G, ¬ T.powersetCard 2 ⊆ K) : simplices (addPoint x G K) 3 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro A h
  obtain ⟨s,e⟩ := simplex.mp h
  have old : ∀ T ∈ addPoint x G K, x ∉ T → T ∈ G := by
    intro T t o
    rcases mem_union.mp t with p|p
    · exact p
    obtain ⟨U,_,rfl⟩ := mem_image.mp p
    exact (o (mem_insert_self _ _)).elim
  by_cases p : x ∈ A
  · apply avoid (A.erase x) (old _ (face_mem h p) (notMem_erase _ _))
    intro I i
    obtain ⟨u,d⟩ := mem_powersetCard.mp i
    have out : x ∉ I := fun m => notMem_erase _ _ (u m)
    have w : insert x I ∈ A.powersetCard 3 := mem_powersetCard.mpr
      ⟨insert_subset p (u.trans (erase_subset _ _)),by rw [card_insert_of_notMem out,d]⟩
    rcases mem_union.mp (e w) with t|t
    · exact (a (point_iff.mpr ⟨_,t,mem_insert_self _ _⟩)).elim
    obtain ⟨J,j,f⟩ := mem_image.mp t
    have y := congrArg (fun S : Finset (Fin n) => S.erase x) f
    have no : x ∉ J := fun m => b (point_iff.mpr ⟨J,j,m⟩)
    simp only [erase_insert no,erase_insert out] at y
    exact y ▸ j
  have q : A ∈ simplices G 3 := simplex.mpr ⟨s,fun _ t =>
    old _ (e t) (fun m => p ((mem_powersetCard.mp t).1 m))⟩
  rw [z] at q
  exact notMem_empty _ q

end Fifteen

end Sauer.Links
