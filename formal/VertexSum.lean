import ResidualCount

/- Counting weighted triple incidences by the deleted point. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

theorem valence_points (sz : Uniform (r+1) F) (z : T.card = r) :
    (univ.filter fun v => T ∈ Link v F).card = valence F T := by
  let S := univ.filter fun v => T ∈ Link v F
  have eq : S.image (fun v => insert v T) = supers F T := by
    ext B
    constructor
    · intro b
      obtain ⟨v,x,rfl⟩ := mem_image.mp b
      exact mem_filter.mpr ⟨(at_link.mp (mem_filter.mp x).2).2,subset_insert _ _⟩
    intro b
    obtain ⟨h,s⟩ := mem_filter.mp b
    have d : 0 < (B \ T).card := by rw [card_sdiff_of_subset s,sz _ h,z]; omega
    obtain ⟨v,y⟩ := card_pos.mp d
    obtain ⟨w,e⟩ := mem_sdiff.mp y
    have f : insert v T = B := eq_of_subset_of_card_le (insert_subset w s)
      (by rw [card_insert_of_notMem e,z,sz _ h])
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,at_link.mpr ⟨e,by rwa [f]⟩⟩,f⟩
  have inj : Set.InjOn (fun v => insert v T) ↑S := by
    intro x h y _ g
    change insert x T = insert y T at g
    have w : x ∈ insert y T := g ▸ (mem_insert_self x T)
    exact (mem_insert.mp w).resolve_right (at_link.mp (mem_filter.mp h).2).1
  unfold valence
  rw [←eq,card_image_of_injOn inj]

theorem total_links (sz : Uniform r F) : (∑ v, (Link v F).card) = F.card*r := by
  rw [link_count,←smul_eq_mul,←sum_const]
  refine sum_congr rfl ?_
  intro B b
  rw [show (univ.filter fun v => v ∈ B) = B by ext; simp,sz _ b]

theorem weighted_links (sz : Uniform (r+1) F) (u : Uniform r H)
    (s : ∀ v, Link v F ⊆ H) (w : Finset α → ℕ) :
    (∑ v, ∑ T ∈ Link v F, w T) = ∑ T ∈ H, valence F T * w T := by
  have eq : ∀ v, (∑ T ∈ Link v F, w T) = ∑ T ∈ H, if T ∈ Link v F then w T else 0 := by
    intro v
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (s v)]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro T t
  rw [←sum_filter,sum_const,smul_eq_mul,valence_points sz (u _ t)]

variable {n : ℕ} {G : Family (Fin n)} {A : Finset (Fin n)}

theorem links_inside (G : Family (Fin n)) (v : Fin n) : Link v (simplices G 3) ⊆ G := by
  intro T t
  have sz : Uniform 4 (simplices G 3) := fun _ h => (simplex.mp h).1
  exact (simplex.mp (at_link.mp t).2).2
    (mem_powersetCard.mpr ⟨subset_insert _ _,at_link_size sz _ t⟩)

end Missing

end Sauer.Links
