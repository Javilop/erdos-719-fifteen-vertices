import Extensions
import SQS
import Ceiling
import Obstruction

/- Removing a cone from an arbitrary uniform family. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

omit [Fintype α] in
theorem cone_bound (s : M ⊆ Link v F) (p : Packed M) :
    M.card + nup (Residue v F M) ≤ nup F := by
  obtain ⟨N,n⟩ := pack_exists (Residue v F M)
  obtain ⟨f,g,a,_⟩ := glue_max s n.1 p n.2.1
  have t := nup_ge f g
  rw [max_nup n,←a]
  exact t

omit [Fintype α] in
theorem residue_count (s : M ⊆ Link v F) :
    F.card + M.card ≤ (Residue v F M).card + (Link v F).card + ∑ T ∈ M, valence F T := by
  let L := (Link v F).image (insert v)
  let A := fun T => (supers F T).erase (insert v T)
  have f : F ⊆ (Residue v F M ∪ L) ∪ M.biUnion A := by
    intro B h
    by_cases w : v ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨B.erase v,at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase w]⟩,insert_erase w⟩))
    by_cases y : Pays M B
    · obtain ⟨T,t,z⟩ := y
      have n : B ≠ insert v T := fun e => w (e.symm ▸ mem_insert_self _ _)
      exact mem_union_right _ (mem_biUnion.mpr ⟨T,t,mem_erase.mpr ⟨n,mem_filter.mpr ⟨h,z⟩⟩⟩)
    exact mem_union_left _ (mem_union_left _ (at_residue.mpr ⟨h,w,y⟩))
  have g : F.card ≤ (Residue v F M).card + L.card + ∑ T ∈ M, (A T).card :=
    (card_le_card f).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
  have d : (∑ T ∈ M, (A T).card) + M.card = ∑ T ∈ M, valence F T := by
    conv_lhs => rhs; rw [←mul_one M.card,←smul_eq_mul,←sum_const (s:=M) (b:=1)]
    rw [←sum_add_distrib]
    refine sum_congr rfl ?_
    intro T t
    have e : insert v T ∈ supers F T :=
      mem_filter.mpr ⟨(at_link.mp (s t)).2,subset_insert _ _⟩
    exact card_erase_add_one e
  have m : L.card = (Link v F).card := cone_size (Subset.refl _)
  omega

theorem residue_weight (sz : Uniform 4 F) (nn : Fintype.card α = 15) (s : M ⊆ Link v F)
    (p : Packed M) : (∑ T ∈ M, (12-valence F T)) + F.card ≤ 11*nup F+(Link v F).card := by
  let R := Residue v F M
  have r : Uniform 4 R := fun _ h => sz _ (at_residue.mp h).1
  have c : (pts R).card ≤ 14 := by
    have sub : pts R ⊆ univ.erase v := by
      intro x t
      obtain ⟨B,b,i⟩ := mem_biUnion.mp t
      exact mem_erase.mpr ⟨fun e => (at_residue.mp b).2.1 (e ▸ (show x ∈ B from i)),mem_univ _⟩
    have z := card_le_card sub
    rwa [card_erase_of_mem (mem_univ v),card_univ,nn] at z
  obtain ⟨len,us,pk⟩ := blocksFourteen_spec
  have u := cap_by_blocks (by decide) r c (nup_bound.mpr le_rfl) len (by decide) us pk
  rw [show Nat.choose 14 4 = 1001 by decide] at u
  have d : (∑ T ∈ M, (12-valence F T)) + (∑ T ∈ M, valence F T) = M.card * 12 := by
    rw [←sum_add_distrib,←smul_eq_mul,←sum_const]
    refine sum_congr rfl ?_
    intro T t
    have b := up_bound sz (at_link_size sz T (s t)) (by decide)
    rw [nn,show (15-3 : ℕ).choose (4-3) = 12 by decide] at b
    exact Nat.sub_add_cancel b
  have w := cone_bound s p
  have z := residue_count s
  unfold R at u
  omega

end Missing

end Sauer.Links
