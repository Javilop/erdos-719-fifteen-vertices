import VertexSum

/- Moving the active points of a triple family onto a smaller ground set. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

theorem face_mem (a : B ∈ simplices G 3) (z : x ∈ B) : B.erase x ∈ G :=
  (simplex.mp a).2 (mem_powersetCard.mpr ⟨erase_subset _ _,by
    rw [card_erase_of_mem z,(simplex.mp a).1]⟩)

theorem pts_inside : pts (simplices G 3) ⊆ pts G := by
  intro u h
  obtain ⟨T,t,v⟩ := point_iff.mp h
  have b : 0 < (T.erase u).card := by rw [card_erase_of_mem v,(simplex.mp t).1]; decide
  obtain ⟨x,g⟩ := card_pos.mp b
  exact point_iff.mpr ⟨_,face_mem t (mem_erase.mp g).2,
    mem_erase.mpr ⟨(mem_erase.mp g).1.symm,v⟩⟩

theorem relabel_sub {f : Fin n → Fin q} (g : Good f (pts G)) :
    simplices (ren f G) 3 ⊆ ren f (simplices G 3) := by
  intro B b
  obtain ⟨z,l⟩ := simplex.mp b
  have s : B ⊆ (pts G).image f := by
    intro u h
    obtain ⟨T,t,w⟩ := point_iff.mp (pts_inside (point_iff.mpr ⟨B,b,h⟩))
    obtain ⟨U,p,rfl⟩ := mem_image.mp t
    exact image_mono f (inside_pts _ p) w
  let A := takeBack f (pts G) B
  have e : A.image f = B := take_image s
  have v : A ⊆ pts G := filter_subset _ _
  refine mem_image.mpr ⟨A,simplex.mpr ⟨by rw [←g.size v,e,z],?_⟩,e⟩
  intro T t
  obtain ⟨a,c⟩ := mem_powersetCard.mp t
  have h : T.image f ∈ B.powersetCard 3 := mem_powersetCard.mpr
    ⟨(image_mono f a).trans e.subset,(g.size (a.trans v)).trans c⟩
  obtain ⟨Y,y,same⟩ := mem_image.mp (l h)
  exact (g.row_eq (inside_pts _ y) (a.trans v) same) ▸ y

theorem compress (u : G.IsUniform 3) (p : 0 < q) (c : (pts G).card ≤ q) :
    ∃ K : Family (Fin q), K.IsUniform 3 ∧ K.card = G.card ∧
      nup (simplices K 3) ≤ nup (simplices G 3) := by
  obtain ⟨f,g⟩ := assign p c
  refine ⟨ren f G,g.uniform inside_pts u,g.row_count inside_pts,?_⟩
  exact (nup_mono (relabel_sub g)).trans
    (nup_bound.mp (on_renamed (g.sub pts_inside) (nup_bound.mpr le_rfl)))

end Fifteen

end Sauer.Links
