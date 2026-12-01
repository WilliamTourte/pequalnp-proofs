import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4002

def x3 : Fin 7 → Bool := fun i => decide (i.val < 2)

def e0 : Fin 7 → Bool := fun i => decide (i.val = 0)
def e1 : Fin 7 → Bool := fun i => decide (i.val = 1)
def z : Fin 7 → Bool := fun _ => false

def coef : (Fin 7 → Bool) → ZMod 4 := fun p =>
  if p = e0 then 1 else if p = e1 then 1 else if p = z then 3 else 0

end PEqualNP.Outside.L_lib_4002

open PEqualNP.Outside.L_lib_4002 in
theorem PEqualNP.Outside.L_lib_4002 :
¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 16, 17, 18, 20, 22, 24, 25, 40, 41, 56, 57, 70, 71, 86, 87, 102, 103, 105, 107, 109, 110, 111, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 4 rel = rel) := by
  intro h
  dsimp only at h
  have e := congrArg (fun A => x3 ∈ A) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at e
  have hx := e.mp ⟨coef, by decide +kernel, by decide +kernel⟩
  revert hx
  decide +kernel
