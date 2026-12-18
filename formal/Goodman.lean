import Active
import Neighbors

/- Degree sums and the quadratic bound for triangles with prescribed support. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

open GreedyCut

theorem point_count (F : Family α) (v : α) : (F.filter fun T => v ∈ T).card = (Link v F).card := by
  symm
  unfold Link
  apply card_image_of_injOn
  intro U u V w eq
  exact (insert_erase (mem_filter.mp u).2).symm.trans
      ((congrArg (insert v) eq).trans (insert_erase (mem_filter.mp w).2))

theorem point_incidence (ins : Inside U F) (w : α → ℕ) :
    (∑ T ∈ F, ∑ x ∈ T, w x) = ∑ x ∈ U, (Link x F).card * w x := by
  have b : ∀ T ∈ F, (∑ x ∈ T, w x) = ∑ x ∈ U, if x ∈ T then w x else 0 := by
    intro T t
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (ins T t)]
  rw [sum_congr rfl b,sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [←sum_filter,sum_const,smul_eq_mul,point_count]

theorem link_total_on (ins : Inside U F) (s : Uniform r F) :
    (∑ v ∈ U, (Link v F).card) = F.card*r := by
  have q := point_incidence ins (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at q
  rw [←q,←smul_eq_mul,←sum_const]
  exact sum_congr rfl s

theorem goodman (s : Uniform 2 F) (ins : Inside U F) (pos : 0 < U.card) (D : Family α) (u : Uniform 3 D)
    (b : ∀ T ∈ F, (∑ x ∈ T, deg F x) ≤ U.card + valence D T)
    (k : ℕ) : 8*k*F.card ≤ U.card^2*F.card + 4*k^2 + 3*U.card*D.card := by
  have t := sum_le_sum (s:=F) b
  rw [point_incidence ins,sum_add_distrib,sum_const,smul_eq_mul] at t
  have h : (∑ T ∈ F, valence D T) ≤ D.card * 3 := by
    unfold valence
    rw [incidence,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro X x
    have := down_bound s (u _ x)
    rwa [show Nat.choose 3 2 = 3 by decide] at this
  have low : (∑ x ∈ U, 4*U.card*k*(Link x F).card) ≤
      ∑ x ∈ U, (U.card^2*((Link x F).card * deg F x) + 4*k^2) := by
    refine sum_le_sum ?_
    intro x _
    rw [deg_link s x]
    nlinarith [sq_nonneg ((U.card : ℤ)*(Link x F).card-2*k)]
  rw [←mul_sum,link_total_on ins s,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at low
  have up := Nat.mul_le_mul_left (U.card^2) (t.trans (Nat.add_le_add_left h _))
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [up,low]

end Fifteen

end Sauer.Links
