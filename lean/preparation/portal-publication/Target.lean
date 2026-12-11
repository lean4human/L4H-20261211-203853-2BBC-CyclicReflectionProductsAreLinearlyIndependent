import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ x : Fin (d - 1) → ℝ,
      Finset.univ.sum (fun i => (x i) ^ 2) = 1 ∧
        let t : ℂ := -(1 : ℂ) / ((d - 1 : ℕ) : ℂ)
        let B : Matrix (Fin d) (Fin d) ℂ := fun i j =>
          if hi : i.val = 0 then
            if j.val = 0 then t else 0
          else if hj : j.val = 0 then
            0
          else
            let row : Fin (d - 1) := ⟨i.val - 1, by
              have bound := i.isLt
              omega⟩
            let col : Fin (d - 1) := ⟨j.val - 1, by
              have bound := j.isLt
              omega⟩
            2 * (x row : ℂ) * (x col : ℂ) - (if row = col then 1 else 0)
        let shiftIndex (m i : Fin d) : Fin d :=
          ⟨(i.val + d - m.val) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let A (m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
          fun i j => B (shiftIndex m i) (shiftIndex m j)
        LinearIndependent ℂ (fun p : Fin d × Fin d => A p.1 * A p.2)
