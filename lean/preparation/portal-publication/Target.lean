import Mathlib

def wishpool_target_prop : Prop :=
  ∀ a h d k : ℕ, 0 < d → Nat.Coprime a d → 1 < h → 3 ≤ k → k + 2 ≤ a →
    let generators : Fin (k + 1) → ℕ := fun i =>
      if i = 0 then a else a * h + i.val * d
    let factorizations (n : ℕ) : Type :=
      {z : Fin (k + 1) → ℕ // (Finset.univ.sum fun i => z i * generators i) = n}
    let distance (z w : Fin (k + 1) → ℕ) : ℕ :=
      max
        (Finset.univ.sum fun i => z i - min (z i) (w i))
        (Finset.univ.sum fun i => w i - min (z i) (w i))
    let connects (n bound : ℕ) : Prop :=
      ∀ z w : factorizations n,
        Relation.ReflTransGen
          (fun u v : factorizations n => distance u.val v.val ≤ bound) z w
    let spectrum : Set ℕ :=
      {degree | ∃ n : ℕ, Nonempty (factorizations n) ∧
        IsLeast {bound | connects n bound} degree}
    spectrum ∩ Set.Icc 0 (h + 1) ⊆ ({0, 2, h + 1} : Set ℕ)
