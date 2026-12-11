import Mathlib

def wishpool_target_prop : Prop :=
  let swapAB : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let swapAC : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let swapBC : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let cycle : Equiv.Perm (Fin 3) := swapAB * swapBC
  let profiles : List (List ℕ × List ℕ) :=
    [([6, 0, 0], [0, 0, 0]),
     ([4, 1, 1], [0, 0, 0]),
     ([3, 3, 0], [0, 0, 0]),
     ([2, 2, 2], [0, 0, 0]),
     ([4, 0, 0], [2, 0, 0]),
     ([3, 1, 0], [1, 1, 0]),
     ([2, 2, 0], [2, 0, 0]),
     ([2, 2, 0], [1, 1, 0]),
     ([2, 1, 1], [2, 0, 0]),
     ([2, 1, 1], [1, 1, 0])]
  ∀ A : Multiset (Equiv.Perm (Fin 3)), A.card = 6 →
    let evenCounts : List ℕ := [A.count 1, A.count cycle, A.count cycle⁻¹]
    let oddCounts : List ℕ := [A.count swapAB, A.count swapAC, A.count swapBC]
    (∃ b c : Fin 6 → Equiv.Perm (Fin 3),
      Function.Bijective b ∧ Function.Bijective c ∧
        A = Finset.univ.val.map (fun i => b i * (c i)⁻¹)) ↔
      ∃ profile ∈ profiles,
        (List.Perm evenCounts profile.1 ∧ List.Perm oddCounts profile.2) ∨
        (List.Perm evenCounts profile.2 ∧ List.Perm oddCounts profile.1)
