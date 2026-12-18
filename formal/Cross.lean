import ExteriorLimit

/- The active-incidence count by the two types of mixed triples. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

def oneSide (G : Family α) (S : Finset α) :=
  G.filter fun T => (T ∩ S).card = 1

theorem single_left {x : α} (e : x ∈ T) (s : x ∈ U) :
    (T ∩ U).card = 1 ↔ Disjoint (T.erase x) U := by
  constructor
  · intro l
    have q : ({x} : Finset α) ⊆ T ∩ U := singleton_subset_iff.mpr (mem_inter.mpr ⟨e,s⟩)
    have a := eq_of_subset_of_card_le q (by rw [l,card_singleton])
    refine disjoint_left.mpr ?_
    intro z b c
    have t : z ∈ T ∩ U := mem_inter.mpr ⟨(mem_erase.mp b).2,c⟩
    rw [←a] at t
    exact (mem_erase.mp b).1 (mem_singleton.mp t)
  intro h
  have g : T ∩ U = {x} := by
    ext y
    rw [mem_inter,mem_singleton]
    exact ⟨fun p => by
      by_contra v
      exact disjoint_left.mp h (mem_erase.mpr ⟨v,p.1⟩) p.2,by rintro rfl; exact ⟨e,s⟩⟩
  rw [g,card_singleton]

theorem cross_link (p : G.IsUniform 3) (e : x ∈ A) :
    Link x (oneSide G A) = Link x G ∩ (univ \ A).powersetCard 2 := by
  ext T
  have a : T ⊆ univ \ A ↔ Disjoint T A := by simp [disjoint_left,subset_iff]
  constructor
  · intro m
    obtain ⟨d,w⟩ := at_link.mp m
    obtain ⟨u,h⟩ := mem_filter.mp w
    have b : T ∈ Link x G := at_link.mpr ⟨d,u⟩
    rw [single_left (mem_insert_self _ _) e,erase_insert d] at h
    exact mem_inter.mpr ⟨b,mem_powersetCard.mpr ⟨a.mpr h,at_link_size (r:=2) p _ b⟩⟩
  intro t
  obtain ⟨v,g⟩ := mem_inter.mp t
  obtain ⟨d,w⟩ := at_link.mp v
  refine at_link.mpr ⟨d,mem_filter.mpr ⟨w,?_⟩⟩
  rw [single_left (mem_insert_self _ _) e,erase_insert d]
  exact a.mp (mem_powersetCard.mp g).1

theorem cross_total (p : G.IsUniform 3) (S : Finset (Fin n)) :
    (∑ x ∈ S, (Link x G ∩ (univ \ S).powersetCard 2).card) =
      ∑ T ∈ G, if (T ∩ S).card = 1 then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  have z : (∑ x ∈ S, (Link x G ∩ (univ \ S).powersetCard 2).card) =
      ∑ x ∈ S, (Link x (oneSide G S)).card :=
    sum_congr rfl fun _ x => congrArg card (cross_link p x).symm
  rw [z,link_count]
  change _ = (oneSide G S).card
  conv_rhs => rw [←mul_one (oneSide G S).card,←smul_eq_mul,←sum_const (s:=oneSide G S) (b:=1)]
  refine sum_congr rfl ?_
  intro T t
  rw [filter_mem_eq_inter,inter_comm]
  exact (mem_filter.mp t).2

def edges (G : Family (Fin n)) := ∑ x ∈ outer G, (graph G x).card
def both (G : Family (Fin n)) := ∑ x ∈ active G, (Link x G ∩ (outer G).powersetCard 2).card

theorem edges_eq (p : G.IsUniform 3) :
    edges G = ∑ T ∈ G, if (T ∩ outer G).card = 1 then 1 else 0 := by
  have w : univ \ outer G = active G := by ext; simp [outer]
  have t := cross_total p (outer G)
  rwa [w] at t

end Fifteen

end Sauer.Links
