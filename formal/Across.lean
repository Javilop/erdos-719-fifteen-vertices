import Cross

/- Degrees on the active set and pairs in the complement. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

theorem one_triple (p : G.IsUniform 3) (t : A ∈ G) :
    ((active G).filter fun x => x ∈ A).card =
      3 * (if A ∈ (active G).powersetCard 3 then 1 else 0) +
      2 * (if (A ∩ outer G).card = 1 then 1 else 0) +
      (if (A ∩ active G).card = 1 then 1 else 0) := by
  rw [filter_mem_eq_inter,inter_comm,show A ∩ outer G = A \ active G by ext; simp [outer]]
  have a := card_sdiff_add_card_inter A (active G)
  have w := p A t
  have b : A ∈ (active G).powersetCard 3 ↔ (A ∩ active G).card = 3 := by
    rw [mem_powersetCard,and_iff_left w]
    exact ⟨fun s => by rw [inter_eq_left.mpr s,w],
      fun x => inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))⟩
  simp only [b]
  split_ifs <;> omega

theorem degree_identity (p : G.IsUniform 3) :
    (∑ x ∈ active G, (Link x G).card) = 3*(internal G).card + 2*edges G + both G := by
  have y : both G = ∑ T ∈ G, if (T ∩ active G).card = 1 then 1 else 0 := cross_total p _
  rw [link_count,edges_eq p,y]
  have z := sum_congr (s₁:=G) rfl (fun _ t => one_triple p t)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter] at z
  exact z

variable {J : Family (Fin 15)} {u v : Fin 15}

theorem mixed_lower (h : Critical J) (i : Inputs) :
    72*(active J).card ≤ 3*(internal J).card + 2*edges J + both J := by
  rw [←degree_identity h.sz,mul_comm,←smul_eq_mul,←sum_const]
  exact sum_le_sum (fun _ q => h.high i q)

def common (G : Family (Fin n)) (I : Finset (Fin n)) :=
  (active G).filter fun x => I ∈ Link x G

theorem common_eq (G : Family (Fin n)) :
    both G = ∑ I ∈ (outer G).powersetCard 2, (common G I).card := by
  unfold both common
  simp only [inter_comm (Link _ _),←filter_mem_eq_inter,card_filter]
  rw [sum_comm]

end Fifteen

end Sauer.Links
