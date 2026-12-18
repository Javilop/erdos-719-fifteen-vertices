import Extensions

/- Two tangent bounds for squared pair degrees through order fifteen. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

theorem tangent_bounds (sz : Uniform 3 D) (nn : Fintype.card α ≤ 15) :
    9*D.card ≤ sqPairs D + 2*(Fintype.card α).choose 2 ∧
    15*D.card ≤ sqPairs D + 6*(Fintype.card α).choose 2 ∧
    sqPairs D ≤ 4*allWt D+3*D.card := by
  have t : ∀ i : Fin 14,
      3*i.val ≤ i.val^2+2 ∧ 5*i.val ≤ i.val^2+6 ∧
      i.val^2 = 2*i.val.choose 2 + i.val := by decide +kernel
  have low : ∀ I ∈ layer α 2, (supers D I).card < 14 := by
    intro I i
    have u := up_bound sz (on_layer.mp i) (by decide : 2 ≤ 3)
    rw [show 3-2=1 by decide,Nat.choose_one_right] at u
    omega
  have p : (∑ I ∈ layer α 2, 3 * (supers D I).card) ≤
    ∑ I ∈ layer α 2, ((supers D I).card^2+2) :=
    sum_le_sum (fun I i => (t ⟨_,low I i⟩).1)
  have q : (∑ I ∈ layer α 2, 5 * (supers D I).card) ≤
    ∑ I ∈ layer α 2, ((supers D I).card^2+6) :=
    sum_le_sum (fun I i => (t ⟨_,low I i⟩).2.1)
  have r : (∑ I ∈ layer α 2, (supers D I).card^2) =
    ∑ I ∈ layer α 2, (2*(supers D I).card.choose 2 + (supers D I).card) :=
    sum_congr rfl (fun I i => (t ⟨_,low I i⟩).2.2)
  rw [←mul_sum,sum_add_distrib,up_sum sz,sum_const,smul_eq_mul,layer_size] at p q
  rw [sum_add_distrib,←mul_sum,←second_moment sz,up_sum sz] at r
  have h : (∑ T ∈ layer α 4, (subrows D T).card.choose 2) ≤ ∑ T ∈ layer α 4, 2 * wt D T := by
    refine sum_le_sum ?_
    intro T a
    have b := down_bound sz (on_layer.mp a)
    rw [show Nat.choose 4 3 = 4 by decide] at b
    have m : ∀ i : Fin 5, i.val.choose 2 ≤ 2 * (i.val-1) := by decide +kernel
    exact m ⟨_,Nat.lt_succ_of_le b⟩
  rw [←mul_sum] at h
  rw [show Nat.choose 3 2 = 3 by decide] at p q r
  unfold sqPairs deg2 allWt
  omega

end Missing

end Sauer.Links
