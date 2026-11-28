import OMAStatements.S_mse_1696714
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
An extraspecial group of order 32 used to disprove Math.SE question 1696714.
The group is a Heisenberg group with two x-coordinates, two y-coordinates,
and one central coordinate over the field with two elements.

The negative answer is known from the original discussion: Derek Holt gave
order-72 counterexamples on 14 March 2016, and bfhaha reported order-32
counterexamples on 15 March 2016. This file supplies a formal verification
of an explicit order-32 construction and makes no claim of new mathematics.
Sources: https://math.stackexchange.com/questions/1696714#comment3463079_1696714
and https://math.stackexchange.com/questions/1696714#comment3465779_1696714
-/

namespace MSE1696714

structure G1 where
  x₁ : ZMod 2
  x₂ : ZMod 2
  y₁ : ZMod 2
  y₂ : ZMod 2
  z : ZMod 2
  deriving DecidableEq, Fintype

theorem g1_ext {a b : G1} (hx₁ : a.x₁ = b.x₁) (hx₂ : a.x₂ = b.x₂)
    (hy₁ : a.y₁ = b.y₁) (hy₂ : a.y₂ = b.y₂) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  cases hx₁
  cases hx₂
  cases hy₁
  cases hy₂
  cases hz
  rfl

def g1Mul (a b : G1) : G1 :=
  ⟨a.x₁ + b.x₁, a.x₂ + b.x₂, a.y₁ + b.y₁, a.y₂ + b.y₂,
    a.z + b.z + a.x₁ * b.y₁ + a.x₂ * b.y₂⟩

def g1One : G1 := ⟨0, 0, 0, 0, 0⟩

def g1Inv (a : G1) : G1 :=
  ⟨-a.x₁, -a.x₂, -a.y₁, -a.y₂, -a.z + a.x₁ * a.y₁ + a.x₂ * a.y₂⟩

instance g1Group : Group G1 where
  mul := g1Mul
  one := g1One
  inv := g1Inv
  mul_assoc a b c := by
    change g1Mul (g1Mul a b) c = g1Mul a (g1Mul b c)
    apply g1_ext <;> dsimp [g1Mul] <;> ring
  one_mul a := by
    change g1Mul g1One a = a
    apply g1_ext <;> dsimp [g1Mul, g1One] <;> ring
  mul_one a := by
    change g1Mul a g1One = a
    apply g1_ext <;> dsimp [g1Mul, g1One] <;> ring
  inv_mul_cancel a := by
    change g1Mul (g1Inv a) a = g1One
    apply g1_ext <;> dsimp [g1Mul, g1Inv, g1One] <;> ring

theorem g1_card : Nat.card G1 = 32 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The subgroup supported on the final coordinate. -/
def g1Central : Subgroup G1 where
  carrier := {a | a.x₁ = 0 ∧ a.x₂ = 0 ∧ a.y₁ = 0 ∧ a.y₂ = 0}
  one_mem' := by decide +kernel
  mul_mem' := by decide +kernel
  inv_mem' := by decide +kernel

instance : DecidablePred (· ∈ g1Central) :=
  fun a => inferInstanceAs (Decidable (a.x₁ = 0 ∧ a.x₂ = 0 ∧ a.y₁ = 0 ∧ a.y₂ = 0))

open scoped commutatorElement

/-- Every commutator lies on the final coordinate axis. -/
theorem g1_commutator_le : commutator G1 ≤ g1Central := by
  change ⁅(⊤ : Subgroup G1), ⊤⁆ ≤ g1Central
  apply Subgroup.commutator_le.mpr
  have h : ∀ a b : G1, ⁅a, b⁆ ∈ g1Central := by decide +kernel
  exact fun a _ b _ => h a b

/-- Every element on the final axis is itself one commutator. -/
theorem g1_le_commutator : g1Central ≤ commutator G1 := by
  have h : ∀ a : G1, a ∈ g1Central →
      a = ⁅(⟨1, 0, 0, 0, 0⟩ : G1), (⟨0, 0, a.z, 0, 0⟩ : G1)⁆ := by
    decide +kernel
  intro a ha
  rw [h a ha]
  exact Subgroup.commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤)
    (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem g1_commutator_eq : commutator G1 = g1Central :=
  le_antisymm g1_commutator_le g1_le_commutator

/-- Testing commutation with all elements identifies the same final axis. -/
theorem g1_center_eq : Subgroup.center G1 = g1Central := by
  ext a
  rw [Subgroup.mem_center_iff]
  have h : ∀ a : G1, (∀ b : G1, b * a = a * b) ↔ a ∈ g1Central := by
    decide +kernel
  exact h a

theorem g1_central_card : Nat.card g1Central = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem g1_commutator_card : Nat.card (commutator G1) = 2 := by
  rw [g1_commutator_eq]
  exact g1_central_card

theorem g1_center_card : Nat.card (Subgroup.center G1) = 2 := by
  rw [g1_center_eq]
  exact g1_central_card

end MSE1696714

namespace MSE1696714

open DihedralGroup
open scoped commutatorElement

abbrev G2 := DihedralGroup 8 × Multiplicative (ZMod 2)

-- The derived subgroup consists of the four even rotations, with trivial C₂ coordinate.
def g2Derived : Subgroup G2 where
  carrier := {a | a = (r 0, 1) ∨ a = (r 2, 1) ∨ a = (r 4, 1) ∨ a = (r 6, 1)}
  one_mem' := by decide
  mul_mem' := by decide
  inv_mem' := by decide

instance : DecidablePred (· ∈ g2Derived) :=
  fun a => inferInstanceAs (Decidable
    (a = (r 0, 1) ∨ a = (r 2, 1) ∨ a = (r 4, 1) ∨ a = (r 6, 1)))

-- The identity and half-turn commute with every symmetry; the C₂ coordinate is free.
def g2Center : Subgroup G2 where
  carrier := {a | a.1 = r 0 ∨ a.1 = r 4}
  one_mem' := by decide
  mul_mem' := by decide
  inv_mem' := by decide

instance : DecidablePred (· ∈ g2Center) :=
  fun a => inferInstanceAs (Decidable (a.1 = r 0 ∨ a.1 = r 4))

theorem g2_card : Nat.card G2 = 32 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem g2_commutator : commutator G2 = g2Derived := by
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro a _ b _
    exact (by decide : ∀ a b : G2, ⁅a, b⁆ ∈ g2Derived) a b
  · -- In this group each member of the derived subgroup is already a single commutator.
    have h : ∀ g : G2, g ∈ g2Derived → ∃ a b : G2, ⁅a, b⁆ = g := by decide
    intro g hg
    obtain ⟨a, b, rfl⟩ := h g hg
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

theorem g2_center : Subgroup.center G2 = g2Center := by
  ext g
  rw [Subgroup.mem_center_iff]
  exact (by decide : ∀ g : G2, (∀ h : G2, h * g = g * h) ↔ g ∈ g2Center) g

theorem g2_commutator_card : Nat.card (commutator G2) = 4 := by
  rw [g2_commutator, Nat.card_eq_fintype_card]
  decide

theorem g2_center_card : Nat.card (Subgroup.center G2) = 4 := by
  rw [g2_center, Nat.card_eq_fintype_card]
  decide

end MSE1696714

theorem MSE1696714.question_is_false :
    ¬ (∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂],
      Nat.card G₁ = Nat.card G₂ →
      Nat.card (commutator G₁) < Nat.card (commutator G₂) →
      Nat.card (Subgroup.center G₂) ≤ Nat.card (Subgroup.center G₁)) := by
  intro h
  have hbad := h MSE1696714.G1 MSE1696714.G2
    (by rw [MSE1696714.g1_card, MSE1696714.g2_card])
    (by rw [MSE1696714.g1_commutator_card, MSE1696714.g2_commutator_card]; decide)
  rw [MSE1696714.g2_center_card, MSE1696714.g1_center_card] at hbad
  omega

/-- Counterexample to the exact reviewed statement. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1696714.main) := by
  exact MSE1696714.question_is_false
