import PairVariance

/- Relating the second moments on the two layers. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

variable {G : Family (Fin 15)} {A : Finset (Fin 15)}

theorem triple_bound (u : G.IsUniform 3) (t : A ∈ G) :
    3*(valence (simplices G 3) A)^2 + 624 ≤
    72*valence (simplices G 3) A + ∑ I ∈ A.powersetCard 2, (9*(deg2 (layer (Fin 15) 3 \ G) I)^2+64) := by
  let D := layer (Fin 15) 3 \ G
  have c : (A.powersetCard 2).card = 3 := by rw [card_powersetCard,u _ t]; decide
  have f : Uniform 4 (simplices G 3) := fun _ h => (simplex.mp h).1
  have w := up_bound f (u _ t) (by decide : 3 ≤ 4)
  rw [Fintype.card_fin,show (15-3 : ℕ).choose (4-3) = 12 by decide] at w
  have z := one_square w (extend_triple u t) (square_on_three (deg2 D) c)
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,c]
  unfold valence
  unfold D at z
  omega

theorem triple_variance (u : G.IsUniform 3) :
    3*squareSum (simplices G 3) G + 624*G.card ≤
    288*(simplices G 3).card + 87360+69*sqPairs (layer (Fin 15) 3 \ G) := by
  let D := layer (Fin 15) 3 \ G
  have x := sum_le_sum (s:=G) (fun _ x => triple_bound u x)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,smul_eq_mul,
    total_valence u,on_pairs] at x
  have b : (∑ I ∈ layer (Fin 15) 2, (9*(deg2 D I)^2+64)*(supers G I).card) ≤
      ∑ I ∈ layer (Fin 15) 2, (832+69*(deg2 D I)^2) := by
    refine sum_le_sum ?_
    intro I i
    exact pair_square (extend_pair u (on_layer.mp i))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,layer_size,Fintype.card_fin,
    show Nat.choose 15 2 = 105 by decide] at b
  unfold D at b
  unfold squareSum sqPairs
  omega

theorem combine_variances (u : G.IsUniform 3)
    (x : 191*(simplices G 3).card ≤ 2145*nup (simplices G 3) + squareSum (simplices G 3) G) :
    2816*G.card ≤ 891835+4290*nup (simplices G 3) := by
  have h := triple_variance u
  obtain ⟨_,p,q⟩ := tangent_bounds (comp_uniform G) (Fintype.card_fin 15).le
  have s := comp_size u
  have d := four_eq G
  rw [Fintype.card_fin,show Nat.choose 15 2 = 105 by decide] at p
  rw [show Nat.choose 15 3 = 455 by decide] at s
  rw [show Nat.choose 15 4 = 1365 by decide] at d
  omega

end Missing

end Sauer.Links
