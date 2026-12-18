import Clone
import LowerFifteen

/- At least fifty-one additional triples from an isolated point. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

theorem absent_bound (w : x ∉ pts G) : (pts G).card ≤ n-1 := by
  have t := card_le_card (show pts G ⊆ univ.erase x from
    fun _ h => mem_erase.mpr ⟨fun e => w (e ▸ h),mem_univ _⟩)
  rwa [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at t

theorem free_bound (p : G.IsUniform 3) (z : simplices G 3 = ∅) :
    G.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  have c : Uniform 3 (∅ : Family (Fin n)) := fun _ h => (notMem_empty _ h).elim
  have f : Covers (simplices G 3) ∅ := by rw [z]; simp [Covers]
  simpa only [card_empty,Nat.add_zero] using after_cover p c f

variable {J : Family (Fin 15)} {u v : Fin 15}

theorem choose_extra (d : u ≠ v) (hi : 49 ≤ (Link u J).card) :
    ∃ W : Finset (Fin 15), u ∉ W ∧ v ∉ W ∧
      (∀ I ∈ W.powersetCard 2, I ∉ Link u J) ∧ 51 ≤ (Link u J).card + W.card := by
  let S := (univ.erase u).erase v
  have s : S.card = 13 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨d.symm,mem_univ v⟩),
      card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]
  have out : u ∉ S := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have ex : v ∉ S := notMem_erase _ _
  by_cases a : (Link u J).card ≥ 50
  · obtain ⟨w,h⟩ := card_pos.mp (show 0 < S.card by omega)
    have sub : ({w} : Finset (Fin 15)) ⊆ S := singleton_subset_iff.mpr h
    refine ⟨{w},fun t => out (sub t),fun t => ex (sub t),?_,by rw [card_singleton]; omega⟩
    intro I i
    have := card_le_card (mem_powersetCard.mp i).1
    rw [card_singleton,(mem_powersetCard.mp i).2] at this
    omega
  have miss : ¬ S.powersetCard 2 ⊆ Link u J := by
    intro h
    have t := card_le_card h
    rw [card_powersetCard,s,show Nat.choose 13 2 = 78 by decide] at t
    omega
  obtain ⟨W,w,y⟩ := not_subset.mp miss
  obtain ⟨p,e⟩ := mem_powersetCard.mp w
  refine ⟨W,fun g => out (p g),fun g => ex (p g),?_,by omega⟩
  intro I i
  rwa [eq_of_subset_of_card_le (mem_powersetCard.mp i).1 (by rw [e,(mem_powersetCard.mp i).2])]

theorem clone_gain (p : J.IsUniform 3) (z : simplices J 3 = ∅) (a : v ∉ pts J) :
    J.card + 51 ≤ Hypergraph.cliqueExtremalNumber 15 3 4 := by
  by_cases l : J.card ≤ 224
  · have := Turan.lower15
    omega
  have high : ∃ u ∈ pts J, 49 ≤ (Link u J).card := by
    by_contra! h
    have c := absent_bound a
    have b : (∑ u ∈ pts J, (Link u J).card) ≤ ∑ _u ∈ pts J, 48 :=
      sum_le_sum (fun u y => Nat.le_of_lt_succ (h u y))
    rw [link_card_sum (r:=3) p,sum_const,smul_eq_mul] at b
    omega
  obtain ⟨w,t,g⟩ := high
  have d : w ≠ v := fun e => a (e ▸ t)
  obtain ⟨W,o,e,m,r⟩ := choose_extra d g
  obtain ⟨L,h,z',eq⟩ := clone_step p z a d o e m
  have q := free_bound h z'
  omega

end Fifteen

end Sauer.Links
