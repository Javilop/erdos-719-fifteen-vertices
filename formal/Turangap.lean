import CloneGain
import ThroughFourteen

/- The gap at order fifteen, and the bound after deleting any one point. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Fifteen
open Missing
variable {n q : ℕ} {G K : Family (Fin n)} {A B : Finset (Fin n)} {x y : Fin n}

theorem free_step {J : Family (Fin 14)} (p : J.IsUniform 3)
    (z : ¬J.ContainsCompleteHypergraph 3 4) :
    J.card + 51 ≤ Hypergraph.cliqueExtremalNumber 15 3 4 := by
  let f : Fin 14 → Fin 15 := Fin.castSucc
  have g : Good f (pts J) := Fin.castSucc_injective 14 |>.injOn
  have old : simplices J 3 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun A a => z ⟨A,simplex.mp a⟩
  have e : simplices (ren f J) 3 = ∅ := by
    have s := relabel_sub g
    rw [old,show ren f (∅ : Family (Fin 14)) = ∅ by simp [ren]] at s
    exact subset_empty.mp s
  have w : (14 : Fin 15) ∉ pts (ren f J) := by
    intro q
    obtain ⟨U,u,a⟩ := point_iff.mp q
    obtain ⟨V,_,rfl⟩ := mem_image.mp u
    obtain ⟨x,_,h⟩ := mem_image.mp a
    have : x.val = 14 := congrArg Fin.val h
    omega
  have b := clone_gain (g.uniform inside_pts p) e w
  rwa [g.row_count inside_pts] at b

theorem gap : Hypergraph.cliqueExtremalNumber 14 3 4 + 51 ≤
    Hypergraph.cliqueExtremalNumber 15 3 4 := by
  classical
  have gen : ∀ P : Family (Fin 14) → Prop, (∀ J : Family (Fin 14), J.IsUniform 3 → P J →
      J.card + 51 ≤ Hypergraph.cliqueExtremalNumber 15 3 4) →
      Hypergraph.extremalNumber 14 3 P ≤ Hypergraph.cliqueExtremalNumber 15 3 4 - 51 := by
    intro P b
    unfold Hypergraph.extremalNumber
    apply Finset.sup_le
    intro H h
    obtain ⟨a,z⟩ := mem_filter.mp h
    have u : H.IsUniform 3 := fun _ t => (mem_powersetCard.mp (mem_powerset.mp a t)).2
    exact Nat.le_sub_of_add_le (b _ u z)
  have q : Hypergraph.cliqueExtremalNumber 14 3 4 ≤
      Hypergraph.cliqueExtremalNumber 15 3 4 - 51 :=
    gen (fun H => ¬H.ContainsCompleteHypergraph 3 4) (fun _ u z => free_step u z)
  have := Turan.lower15
  omega

theorem numeric_fourteen (i : Inputs) {J : Family (Fin 14)} (p : J.IsUniform 3) :
    J.card ≤ Hypergraph.cliqueExtremalNumber 14 3 4 + 3*nup (simplices J 3) := by
  by_cases k : nup (simplices J 3) ≤ 20
  · have s : Uniform 4 (simplices J 3) := fun _ t => (simplex.mp t).1
    have b := (paid_iff s).mp (through_twenty i _ s (nup_bound.mpr k))
    obtain ⟨_,u,f,a⟩ := tau_witness (r:=3) s
    exact (after_cover p u f).trans (Nat.add_le_add_left (a.trans b) _)
  exact dense14 p (by omega)

theorem one_less (i : Inputs) {J : Family (Fin 15)} {u : Fin 15}
    (j : J.IsUniform 3) (z : u ∉ pts J) :
    J.card + 51 ≤ Hypergraph.cliqueExtremalNumber 15 3 4 + 3*nup (simplices J 3) := by
  obtain ⟨K,s,c,p⟩ := compress j (by decide : 0 < 14) (absent_bound z)
  have b := numeric_fourteen i s
  have d := gap
  omega

end Fifteen

end Sauer.Links
