import Turangap

/- The two deletions at a point of a least counterexample. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

def costOK (G : Family (Fin n)) :=
  G.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 + 3*nup (simplices G 3)

structure Critical (J : Family (Fin 15)) : Prop where
  sz : J.IsUniform 3
  bad : ¬ costOK J
  prev : ∀ K ⊂ J, costOK K

theorem after_cut {Y D : Family (Fin n)}
    (p : MaximalSize (Link x (simplices G 3)) D) (u : K = G \ (D ∪ Y))
    (v : x ∉ pts (simplices K 3)) :
    G.card ≤ K.card + nup (Link x (simplices G 3)) + Y.card ∧
    nup (Link x (simplices G 3)) + nup (simplices K 3) ≤ nup (simplices G 3) := by
  have b : simplices K 3 ⊆ Residue x (simplices G 3) D := by
    intro T t
    obtain ⟨z,s⟩ := simplex.mp t
    have d := s.trans u.subset
    refine at_residue.mpr ⟨simplex.mpr ⟨z,d.trans sdiff_subset⟩,
      fun h => v (point_iff.mpr ⟨T,t,h⟩),?_⟩
    rintro ⟨W,w,h⟩
    have r : W.card = 3 :=
      at_link_size (v:=x) (r:=3) (F:=simplices G 3) (fun _ q => (simplex.mp q).1) W (p.1 w)
    exact (mem_sdiff.mp (d (mem_powersetCard.mpr ⟨h,r⟩))).2 (mem_union_left _ w)
  rw [max_nup p]
  refine ⟨?_,(Nat.add_le_add_left (nup_mono b) _).trans (cone_bound p.1 p.2.1)⟩
  have e := card_sdiff_add_card_inter G (D ∪ Y)
  have f := (card_le_card (show G ∩ (D ∪ Y) ⊆ D ∪ Y from inter_subset_right)).trans (card_union_le _ _)
  rw [u]
  omega

variable {J : Family (Fin 15)} {u v : Fin 15}

theorem Critical.degree (h : Critical J) (i : Inputs) (x : Fin 15) :
    52+2*nup (Link x (simplices J 3)) ≤ (Link x J).card := by
  obtain ⟨D,p⟩ := pack_exists (Link x (simplices J 3))
  let Y := (Link x J).image (insert x)
  let K := J \ (D ∪ Y)
  have out : x ∉ pts K := by
    intro w
    obtain ⟨T,t,a⟩ := point_iff.mp w
    exact (mem_sdiff.mp t).2 (mem_union_right _ (mem_image.mpr
      ⟨T.erase x,at_link.mpr ⟨notMem_erase _ _,by rw [insert_erase a]; exact (mem_sdiff.mp t).1⟩,
        insert_erase a⟩))
  obtain ⟨b,c⟩ := after_cut (Y:=Y) (K:=K) p rfl (fun m => out (pts_inside m))
  have sz : K.IsUniform 3 := fun _ q => h.sz _ (mem_sdiff.mp q).1
  have e := one_less i sz out
  have d : Y.card = (Link x J).card := cone_size (Subset.refl _)
  have a := h.bad
  unfold costOK at a
  omega

theorem Critical.expensive (h : Critical J) (pt : v ∈ pts (simplices J 3)) :
    2*nup (Link v (simplices J 3)) < tau 2 (Link v (simplices J 3)) := by
  obtain ⟨D,p⟩ := pack_exists (Link v (simplices J 3))
  have z : Uniform 4 (simplices J 3) := fun _ t => (simplex.mp t).1
  obtain ⟨C,c,d,t⟩ := tau_witness (r:=2) (at_link_size (v:=v) z)
  let Y := C.image (insert v)
  let K := J \ (D ∪ Y)
  have out : v ∉ pts (simplices K 3) := by
    intro w
    obtain ⟨T,l,a⟩ := point_iff.mp w
    obtain ⟨n,f⟩ := simplex.mp l
    have q : T ∈ simplices J 3 := simplex.mpr ⟨n,f.trans sdiff_subset⟩
    have r : T.erase v ∈ Link v (simplices J 3) :=
      at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase a]⟩
    obtain ⟨I,m,g⟩ := d _ r
    have no : v ∉ I := fun b => notMem_erase _ _ (g b)
    have j : insert v I ∈ T.powersetCard 3 := mem_powersetCard.mpr
      ⟨insert_subset a (g.trans (erase_subset _ _)),by rw [card_insert_of_notMem no,c _ m]⟩
    exact (mem_sdiff.mp (f j)).2 (mem_union_right _ (mem_image_of_mem _ m))
  have lt : K ⊂ J := by
    obtain ⟨_,s⟩ := point_link pt
    obtain ⟨T,w,_⟩ := p.hit s
    exact ⟨sdiff_subset,fun a => (mem_sdiff.mp (a (links_inside J v (p.1 w)))).2 (mem_union_left _ w)⟩
  obtain ⟨b,e⟩ := after_cut (Y:=Y) (K:=K) p rfl out
  have s : Y.card ≤ C.card := card_image_le
  have r := h.prev _ lt
  have a := h.bad
  unfold costOK at r a
  omega

end Fifteen

end Sauer.Links
