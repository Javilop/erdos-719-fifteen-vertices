import Deletions
import DenseFifteen

/- Every active point has large degree. There are twelve to fourteen active points. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

def active (G : Family (Fin n)) := pts (simplices G 3)

variable {J : Family (Fin 15)} {u v : Fin 15}

theorem Critical.caps (h : Critical J) :
    nup (simplices J 3) ≤ 27 ∧ J.card ≤ 357 := by
  have t := Turan.lower15
  have a := h.bad
  unfold costOK at a
  have b := fifteen_inequality h.sz
  omega

theorem Critical.high (h : Critical J) (i : Inputs) (pt : v ∈ active J) :
    72 ≤ (Link v J).card := by
  have z : Uniform 4 (simplices J 3) := fun _ t => (simplex.mp t).1
  have a := h.degree i v
  have b := h.expensive pt
  by_contra! less
  have l : Limited 9 (Link v (simplices J 3)) := nup_bound.mpr (by omega)
  have := (paid_iff (at_link_size z)).mp (nine_transfer i.nine _ (at_link_size z) l)
  omega

theorem Critical.size (h : Critical J) (i : Inputs) :
    12 ≤ (active J).card ∧ (active J).card ≤ 14 := by
  have z : Uniform 4 (simplices J 3) := fun _ t => (simplex.mp t).1
  constructor
  · by_contra! t
    have d : Paid 3 (simplices J 3) := four_twenty_bound i _ z (Or.inr (Nat.le_of_lt_succ t))
    obtain ⟨_,u,f,a⟩ := tau_witness (r:=3) z
    exact h.bad ((after_cover h.sz u f).trans (Nat.add_le_add_left (a.trans ((paid_iff z).mp d)) _))
  have b : (∑ _v ∈ active J, 72) ≤ ∑ v ∈ active J, (Link v J).card :=
    sum_le_sum (fun _ x => h.high i x)
  have c := b.trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_const,smul_eq_mul,total_links (r:=3) h.sz] at c
  have q := h.caps.2
  omega

def internal (G : Family (Fin n)) := G ∩ (active G).powersetCard 3

theorem internal_size (G : Family (Fin n)) : (internal G).card ≤ (active G).card.choose 3 := by
  rw [←card_powersetCard]
  exact card_le_card inter_subset_right

theorem internal_limited (h : Critical J) {m : ℕ} (p : (active J).card = m) (pos : 0 < m) :
    ∃ B : Family (Fin m), B.IsUniform 3 ∧ B.card = (internal J).card ∧ nup (simplices B 3) ≤ 27 := by
  have ht : pts (internal J) ⊆ active J := by
    intro x w
    obtain ⟨T,t,v⟩ := point_iff.mp w
    exact (mem_powersetCard.mp (mem_inter.mp t).2).1 v
  have s : simplices (internal J) 3 ⊆ simplices J 3 := by
    intro T t
    obtain ⟨b,w⟩ := simplex.mp t
    exact simplex.mpr ⟨b,w.trans inter_subset_left⟩
  have u : (internal J).IsUniform 3 := fun _ q => h.sz _ (mem_inter.mp q).1
  obtain ⟨K,a,c,d⟩ := compress u pos ((card_le_card ht).trans p.le)
  exact ⟨K,a,c,d.trans ((nup_mono s).trans h.caps.1)⟩

end Fifteen

end Sauer.Links
