import TwoOutside

/- Aggregate the bounds over inactive points and over their pairs. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

theorem pair_size (vU : v ∈ U) :
    (Link v (U.powersetCard 2)).card = U.card-1 := by
  have e : Link v (U.powersetCard 2) = (U.erase v).powersetCard 1 := by
    ext I
    rw [at_link,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨p,h,t⟩
      rw [card_insert_of_notMem p] at t
      refine ⟨?_,by omega⟩
      intro x s
      exact mem_erase.mpr ⟨fun a => p (a ▸ s),h (mem_insert_of_mem s)⟩
    rintro ⟨p,h⟩
    have d : v ∉ I := fun t => notMem_erase _ _ (p t)
    exact ⟨d,insert_subset vU (p.trans (erase_subset _ _)),by rw [card_insert_of_notMem d,h]⟩
  rw [e,card_powersetCard,Nat.choose_one_right,card_erase_of_mem vU]

theorem pair_total (U : Finset α) (w : α → ℕ) :
    (∑ T ∈ U.powersetCard 2, ∑ x ∈ T, w x) = (U.card-1) * ∑ x ∈ U, w x := by
  have i : Inside U (U.powersetCard 2) := fun _ h => (mem_powersetCard.mp h).1
  rw [point_incidence i w,mul_sum]
  exact sum_congr rfl fun _ t => by rw [pair_size t]

variable {J : Family (Fin 15)} {u v : Fin 15}

theorem combined_pairs (J : Family (Fin 15)) :
    ((outer J).card-1)*edges J + 9*both J ≤
      (outer J).card.choose 2 * (2*(active J).card.choose 2+45) := by
  have a : ∀ I ∈ (outer J).powersetCard 2,
      (∑ x ∈ I, (graph J x).card)+9*(common J I).card ≤ 2*(active J).card.choose 2+45 := by
    intro I i
    obtain ⟨s,e⟩ := mem_powersetCard.mp i
    obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp e
    rw [sum_insert (by simpa using d),sum_singleton]
    exact common_bound (s (mem_insert_self _ _)) (s (mem_insert_of_mem (mem_singleton_self _))) d
  have q := sum_le_sum (s:=(outer J).powersetCard 2) a
  rw [sum_add_distrib,pair_total,←mul_sum,←common_eq,sum_const,smul_eq_mul,card_powersetCard] at q
  exact q

theorem combined_single (p : 0 < (active J).card) (k : ℕ) :
    8*k*edges J ≤ (active J).card^2*edges J + (outer J).card*(4*k^2 + 3*(active J).card*lost J) := by
  have q := sum_le_sum (s:=outer J) (fun _ x => graph_limit x p k)
  simp_rw [add_assoc] at q
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at q
  exact q

theorem integral_thirteen (e : (active J).card = 13) (l : lost J ≤ 45) : edges J ≤ 100 := by
  have b : (∑ x ∈ outer J, (graph J x).card) ≤ ∑ _x ∈ outer J, 50 := by
    refine sum_le_sum ?_
    intro x h
    have t := graph_limit h (by omega) 51
    rw [e,show (13:ℕ)^2 = 169 by decide,show (51:ℕ)^2 = 2601 by decide] at t
    omega
  have a := outer_count J
  rw [sum_const,smul_eq_mul] at b
  unfold edges
  omega

end Fifteen

end Sauer.Links
