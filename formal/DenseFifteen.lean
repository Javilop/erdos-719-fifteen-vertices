import VertexSum
import WeightedOrbit
import TripleVariance

/- The fifteen-point packing inequality. No finite-check hypotheses. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

variable {G : Family (Fin 15)} {A : Finset (Fin 15)}

theorem averaged_cone (u : G.IsUniform 3) :
    191*(simplices G 3).card ≤ 2145*nup (simplices G 3) + squareSum (simplices G 3) G := by
  let F := simplices G 3
  let w := fun T => 12-valence F T
  have sz : Uniform 4 F := fun _ h => (simplex.mp h).1
  have q : ∀ v, (∑ T ∈ Link v F, w T) + 13*F.card ≤ 13*(11*nup F+(Link v F).card) := by
    intro v
    exact average_lines (at_link_size sz) w
      (fun _ s p => residue_weight sz (Fintype.card_fin 15) s p)
  have z := sum_le_sum (s:=univ) (fun v _ => q v)
  have e : Uniform 3 G := fun _ h => u _ h
  rw [sum_add_distrib,weighted_links sz e (links_inside G) w,sum_const,←mul_sum,sum_add_distrib,
    total_links sz,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at z
  have b : (∑ T ∈ G, valence F T * w T) + squareSum F G = 12 * (F.card*4) := by
    unfold squareSum
    rw [←sum_add_distrib,←show (∑ T ∈ G, valence F T) = F.card*4 from total_valence u,mul_sum]
    refine sum_congr rfl ?_
    intro T t
    have d := up_bound sz (u _ t) (by decide)
    rw [Fintype.card_fin,show (15-3 : ℕ).choose (4-3) = 12 by decide] at d
    unfold w
    rw [sq,←mul_add,Nat.sub_add_cancel (show valence F T ≤ 12 from d),mul_comm]
  change 191*F.card ≤ 2145*nup F + squareSum F G
  omega

theorem fifteen_inequality (u : G.IsUniform 3) :
    2816*G.card ≤ 891835+4290*nup (simplices G 3) :=
  combine_variances u (averaged_cone u)

theorem twenty_nine (u : G.IsUniform 3) (big : 360 ≤ G.card) :
    29 ≤ nup (simplices G 3) := by
  have h := fifteen_inequality u
  omega

end Missing

end Sauer.Links
