import Lines
import Orbit

/- Nonnegative weights on triples under a uniformly relabelled packing. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

variable [Fintype α] {k : ℕ}

theorem weighted_hits (D : Family α) (sz : Uniform k F) (e : U.card = k) (w : Finset α → ℕ) :
    (∑ p : Equiv.Perm α, ∑ Y ∈ F ∩ ren p D, w Y) = hits D U * ∑ Y ∈ F, w Y := by
  simp only [←filter_mem_eq_inter,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl ?_
  intro Y y
  rw [←hits_eq D ((sz _ y).trans e.symm),hits,sum_mul]
  simp only [ite_mul,one_mul,zero_mul]

theorem freq (ud : Uniform k D) (u : U ∈ D) :
    Fintype.card (Equiv.Perm α) * D.card = (Fintype.card α).choose k * hits D U := by
  let A := univ.powersetCard k (α:=α)
  let c := hits D U
  have ass : Inside univ D := fun _ _ => subset_univ _
  let t := Fintype.card (Equiv.Perm α)
  change t * D.card = (Fintype.card α).choose k * c
  have sa : Uniform k A := fun _ y => (mem_powersetCard.mp y).2
  have ra : A.card = (Fintype.card α).choose k := by simp [A,card_powersetCard]
  rw [←ra,show c = hits D U from rfl,← total_hits D sa (ud _ u)]
  symm
  calc
    _ = ∑ _p : Equiv.Perm α, D.card := by
      refine sum_congr rfl ?_
      intro p _
      have good : Good p univ := p.injective.injOn
      have inc : ren p D ⊆ A :=
        fun _ y => mem_powersetCard.mpr ⟨subset_univ _,good.uniform ass ud _ y⟩
      rw [inter_eq_right.mpr inc,good.row_count ass]
    _ = _ := by simp [t]

theorem average_lines {L : Family (Fin 15)} {a b : ℕ} (sz : Uniform 3 L) (w : Finset (Fin 15) → ℕ)
    (test : ∀ M ⊆ L, Packed M → (∑ T ∈ M, w T)+a ≤ b) :
    (∑ T ∈ L, w T)+13*a ≤ 13*b := by
  obtain ⟨len,ud,pk⟩ := lines_spec
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < lines15.card by omega)
  let c := hits lines15 X
  let t := Fintype.card (Equiv.Perm (Fin 15))
  have g : t = c*13 := by
    have e := freq ud x
    rw [len,Fintype.card_fin,show Nat.choose 15 3 = 455 by decide] at e
    unfold c t
    omega
  have tp : 0 < t := Fintype.card_pos
  have h : (∑ p : Equiv.Perm (Fin 15), ((∑ Y ∈ L ∩ ren p lines15, w Y) + a)) ≤
      ∑ _p : Equiv.Perm (Fin 15), b := by
    refine sum_le_sum ?_
    intro p _
    apply test _ inter_subset_left
    have good : Good p univ := p.injective.injOn
    have r := good.pack (M:=lines15) (fun _ _ => subset_univ _) pk
    exact fun _ y _ z => r _ (mem_inter.mp y).2 _ (mem_inter.mp z).2
  rw [sum_add_distrib,weighted_hits lines15 sz (ud _ x),sum_const,sum_const,
    card_univ,smul_eq_mul,smul_eq_mul] at h
  change c * (∑ T ∈ L, w T) + t*a ≤ t*b at h
  rw [g] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c by omega)
  rw [mul_add,←mul_assoc,←mul_assoc]
  exact h

end Sauer.Links
