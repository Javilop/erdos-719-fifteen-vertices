import Across

/- An edge present at two inactive points excludes a pair of common neighbours. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

theorem common_link (d : x ≠ y) (a : x ∈ outer G) {z : Fin n} (h : z ∈ common G {x,y}) :
    ({y,z} : Finset (Fin n)) ∈ Link x G := by
  obtain ⟨p,q⟩ := mem_filter.mp h
  have e : x ≠ z := fun t => not_active a (t.symm ▸ p)
  refine at_link.mpr ⟨by simp [d,e],?_⟩
  have t := (at_link.mp q).2
  rwa [show insert x ({y,z} : Finset (Fin n)) = insert z {x,y} by ext; simp [or_comm,or_left_comm]]

theorem common_forbidden (d : x ≠ y) (a : x ∈ outer G) (b : y ∈ outer G) :
    Disjoint (graph G x ∩ graph G y) ((common G {x,y}).powersetCard 2) := by
  refine disjoint_left.mpr ?_
  intro T t i
  obtain ⟨l,r⟩ := mem_inter.mp t
  obtain ⟨m,e⟩ := mem_powersetCard.mp i
  obtain ⟨u,v,f,rfl⟩ := card_eq_two.mp e
  have h := (mem_inter.mp r).1
  have g : ({y,u,v} : Finset (Fin n)) ∈ G := (at_link.mp h).2
  have nu : y ≠ u := fun s => (at_link.mp h).1 (s.symm ▸ mem_insert_self _ _)
  have nv : y ≠ v := fun s => (at_link.mp h).1 (s.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have p := triangle_pairs nu nv f (common_link d a (m (mem_insert_self _ _)))
    (common_link d a (m (mem_insert_of_mem (mem_singleton_self _)))) (mem_inter.mp l).1
  have out : x ∉ ({y,u,v} : Finset (Fin n)) :=
    fun z => (at_link.mp (mem_inter.mp l).1).1 ((mem_insert.mp z).resolve_left d)
  have c := join_simplex (card_eq_three.mpr ⟨_,_,_,nu,nv,f,rfl⟩) g out p
  exact not_active b (point_iff.mpr ⟨_,c,mem_insert_of_mem (mem_insert_self _ _)⟩)

variable {J : Family (Fin 15)} {u v : Fin 15}

theorem common_bound (o : u ∈ outer J) (p : v ∈ outer J) (d : u ≠ v) :
    (graph J u).card+(graph J v).card+9*(common J {u,v}).card ≤
      2*(active J).card.choose 2+45 := by
  let L := (active J).powersetCard 2
  let C := common J {u,v}
  have x : graph J u ⊆ L := inter_subset_right
  have y : graph J v ⊆ L := inter_subset_right
  have f : C.powersetCard 2 ⊆ L := fun _ h => mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp h).1.trans (filter_subset _ _),(mem_powersetCard.mp h).2⟩
  have t := card_le_card (union_subset x y)
  have s := card_le_card (union_subset ((show graph J u ∩ graph J v ⊆ graph J u from inter_subset_left).trans x) f)
  rw [card_union_of_disjoint (common_forbidden d o p),card_powersetCard] at s
  have e := card_union_add_card_inter (graph J u) (graph J v)
  have w : ∀ i : Fin 16, 9*i.val ≤ i.val.choose 2 + 45 := by decide +kernel
  have b : C.card ≤ 15 := by simpa only [Fintype.card_fin] using card_le_univ C
  have g : 9*C.card ≤ C.card.choose 2+45 := w ⟨C.card,Nat.lt_succ_of_le b⟩
  have q : L.card = (active J).card.choose 2 := card_powersetCard _ _
  unfold C at g
  omega

end Fifteen

end Sauer.Links
