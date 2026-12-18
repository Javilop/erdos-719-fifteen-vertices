import AroundTriple

/- The link variance bounds, with the overlap parameter eliminated. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Missing
variable [Fintype α] {x y : α} {k l : ℕ}

theorem three_squares (a b c : ℕ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg ((a : ℤ)-b),sq_nonneg ((a : ℤ)-c),sq_nonneg ((b : ℤ)-c)]

theorem square_on_three {β : Type*} (p : β → ℕ) {S : Finset β} (hs : S.card = 3) :
    (∑ i ∈ S, p i)^2 ≤ 3 * ∑ i ∈ S, (p i)^2 := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hs
  simpa only [sum_insert (show a ∉ ({b,c} : Finset β) by simp [ab,ac]),
    sum_insert (show b ∉ ({c} : Finset β) by simp [bc]),sum_singleton,←add_assoc] using
    three_squares (p a) (p b) (p c)

theorem one_square {c a x : ℕ} (u : c ≤ 12) (l : 12 ≤ c+a) (t : a^2 ≤ 3*x) :
    3*c^2+432 ≤ 72*c+9*x := by
  have b : 12-c ≤ a := by omega
  have w := Nat.pow_le_pow_left b 2
  have s : 12 - c + c = 12 := by omega
  have p := congrArg (fun z : ℕ => z^2) s
  change (12-c+c)^2 = (12 : ℕ)^2 at p
  nlinarith [congrArg (fun z : ℕ => z*c) s]

theorem pair_square {a b : ℕ} (s : a+b = 13) :
    (9*a^2+64)*b ≤ 832+69*a^2 := by
  have t : ∀ i : Fin 14, (9*i.val^2+64)*(13-i.val) ≤ 832+69*i.val^2 := by decide +kernel
  rw [show b = 13-a by omega]
  exact t ⟨a,by omega⟩

end Missing

end Sauer.Links
