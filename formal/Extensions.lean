import SquareBound

/- Missing pair incidences through a present triple. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

def valence (F : Family α) (T : Finset α) := (supers F T).card
def squareSum (F H : Family α) := ∑ T ∈ H, (valence F T)^2
def sqPairs (D : Family α) := ∑ I ∈ layer α 2, (deg2 D I)^2

variable {n : ℕ} {G : Family (Fin n)} {A : Finset (Fin n)}

theorem extend_pair (u : G.IsUniform 3) (a : A.card = 2) :
    deg2 (layer (Fin n) 3 \ G) A + (supers G A).card = n-2 := by
  have e : supers (layer (Fin n) 3 \ G) A = supers (layer (Fin n) 3) A \ supers G A := by
    ext I
    simp only [supers,mem_filter,mem_sdiff]
    tauto
  have h : supers G A ⊆ supers (layer (Fin n) 3) A :=
    fun _ t => mem_filter.mpr ⟨on_layer.mpr (u _ (mem_filter.mp t).1),(mem_filter.mp t).2⟩
  rw [deg2,e,card_sdiff_add_card_eq_card h,extensions a (by decide),Fintype.card_fin]
  exact Nat.choose_one_right _

theorem extend_triple (u : G.IsUniform 3) (t : A ∈ G) :
    n-3 ≤ valence (simplices G 3) A +
      ∑ I ∈ A.powersetCard 2, deg2 (layer (Fin n) 3 \ G) I := by
  let D := layer (Fin n) 3 \ G
  let K := supers (layer (Fin n) 4) A
  let F := simplices G 3
  have h : ∑ B ∈ K, (subrows D B).card = ∑ I ∈ A.powersetCard 2, deg2 D I := by
    unfold deg2
    rw [←incidence,incidence (A.powersetCard 2)]
    refine sum_congr rfl ?_
    intro U s
    exact common_ext (u _ t) (comp_uniform G _ s) (fun e => (mem_sdiff.mp s).2 (e ▸ t))
  have s : K.filter (· ∈ F) = supers F A := by
    ext B
    simp only [K,supers,mem_filter,on_layer]
    exact ⟨fun q => ⟨q.2,q.1.2⟩,fun q => ⟨⟨(simplex.mp q.1).1,q.2⟩,q.1⟩⟩
  have b : (∑ _B ∈ K, 1) ≤ ∑ B ∈ K, ((if B ∈ F then 1 else 0) + (subrows D B).card) := by
    refine sum_le_sum ?_
    intro B m
    rw [show (if B ∈ F then 1 else 0) + (subrows D B).card = _ from
      zero_wt G B (on_layer.mp (mem_filter.mp m).1)]
    exact Nat.le_add_right _ _
  have ck : K.card = n-3 := by
    unfold K
    rw [extensions (u _ t) (by decide),Fintype.card_fin]
    exact Nat.choose_one_right _
  rw [sum_const,smul_eq_mul,mul_one,ck,sum_add_distrib,sum_boole,Nat.cast_id,s,h] at b
  exact b

theorem total_valence (u : G.IsUniform 3) :
    (∑ A ∈ G, valence (simplices G 3) A) = (simplices G 3).card*4 := by
  unfold valence
  rw [incidence,←smul_eq_mul,←sum_const]
  refine sum_congr rfl ?_
  intro B b
  obtain ⟨h,z⟩ := simplex.mp b
  have e : B.powersetCard 3 ⊆ subrows G B :=
    fun _ q => mem_filter.mpr ⟨z q,(mem_powersetCard.mp q).1⟩
  have l := card_le_card e
  rw [card_powersetCard,h,show Nat.choose 4 3 = 4 by decide] at l
  have a := down_bound (F:=G) (k:=3) (fun X x => u X x) h
  rw [show Nat.choose 4 3 = 4 by decide] at a
  exact Nat.le_antisymm a l

end Missing

end Sauer.Links
