import Target

private lemma det_intCast_ne_zero_of_zmod_inv {n p : ℕ} [NeZero p] (hp : 1 < p)
    (M : Matrix (Fin n) (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) (ZMod p))
    (h : M.map (Int.cast : ℤ → ZMod p) * N = 1) :
    (M.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
  have h1 : (M.map (Int.cast : ℤ → ZMod p)).det * N.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  have hmapZ : (M.map (Int.cast : ℤ → ZMod p)).det = (M.det : ZMod p) :=
    (RingHom.map_det (Int.castRingHom (ZMod p)) M).symm
  have hneZ : (M.det : ZMod p) ≠ 0 := by
    intro h0
    rw [hmapZ, h0, zero_mul] at h1
    have h10 : (1 : ZMod p) ≠ 0 := by
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
      exact one_ne_zero
    exact h10 h1.symm
  have hneInt : M.det ≠ 0 := by
    intro h0
    exact hneZ (by simp [h0])
  have hmapC : (M.map (Int.cast : ℤ → ℂ)).det = (M.det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) M).symm
  rw [hmapC]
  exact Int.cast_ne_zero.mpr hneInt

private def M3_zmod : Matrix (Fin 9) (Fin 9) (ZMod 7) := ![
  ![4, 0, 0, 0, 2, 0, 0, 0, 2],
  ![2, 0, 5, 1, 5, 1, 6, 5, 6],
  ![5, 5, 0, 1, 6, 5, 1, 6, 2],
  ![2, 1, 6, 0, 5, 5, 5, 1, 6],
  ![2, 0, 0, 0, 4, 0, 0, 0, 2],
  ![6, 6, 5, 5, 2, 0, 1, 1, 5],
  ![5, 1, 1, 5, 6, 6, 0, 5, 2],
  ![6, 5, 1, 6, 2, 1, 5, 0, 5],
  ![2, 0, 0, 0, 2, 0, 0, 0, 4]
]

private def inv3_zmod : Matrix (Fin 9) (Fin 9) (ZMod 7) := ![
  ![3, 0, 0, 0, 6, 0, 0, 0, 6],
  ![1, 0, 0, 2, 1, 4, 3, 0, 0],
  ![1, 0, 0, 4, 0, 0, 2, 3, 1],
  ![1, 2, 3, 0, 1, 0, 0, 4, 0],
  ![6, 0, 0, 0, 3, 0, 0, 0, 6],
  ![0, 3, 0, 0, 1, 0, 4, 2, 1],
  ![1, 4, 2, 0, 0, 3, 0, 0, 1],
  ![0, 0, 4, 3, 1, 2, 0, 0, 1],
  ![6, 0, 0, 0, 6, 0, 0, 0, 3]
]

private def M4_zmod : Matrix (Fin 16) (Fin 16) (ZMod 11) := ![
  ![1, 0, 0, 0, 0, 9, 0, 0, 0, 0, 9, 0, 0, 0, 0, 9],
  ![0, 0, 0, 8, 0, 3, 0, 0, 9, 0, 0, 0, 0, 0, 2, 0],
  ![0, 8, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 8, 0],
  ![3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 8, 0, 9, 0, 0],
  ![0, 0, 9, 0, 0, 3, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0],
  ![9, 0, 0, 0, 0, 1, 0, 0, 0, 0, 9, 0, 0, 0, 0, 9],
  ![0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 3, 0, 0, 9, 0, 0],
  ![0, 0, 0, 8, 0, 0, 8, 0, 0, 2, 0, 0, 2, 0, 0, 0],
  ![0, 2, 0, 0, 8, 0, 0, 0, 0, 0, 0, 8, 0, 0, 2, 0],
  ![0, 8, 0, 0, 0, 0, 0, 9, 0, 0, 3, 0, 2, 0, 0, 0],
  ![9, 0, 0, 0, 0, 9, 0, 0, 0, 0, 1, 0, 0, 0, 0, 9],
  ![0, 0, 9, 0, 2, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 3],
  ![3, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 0, 0, 0, 8, 0],
  ![0, 0, 0, 2, 0, 0, 2, 0, 0, 8, 0, 0, 8, 0, 0, 0],
  ![0, 2, 0, 0, 0, 0, 8, 0, 9, 0, 0, 0, 0, 0, 0, 3],
  ![9, 0, 0, 0, 0, 9, 0, 0, 0, 0, 9, 0, 0, 0, 0, 1]
]

private def inv4_zmod : Matrix (Fin 16) (Fin 16) (ZMod 11) := ![
  ![9, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5],
  ![2, 7, 3, 6, 9, 6, 5, 0, 2, 8, 9, 2, 3, 0, 4, 5],
  ![2, 0, 2, 0, 8, 5, 0, 8, 3, 0, 2, 8, 0, 1, 0, 5],
  ![6, 8, 0, 7, 5, 9, 4, 3, 0, 2, 5, 6, 9, 2, 3, 2],
  ![2, 9, 2, 3, 7, 6, 8, 0, 3, 5, 9, 4, 6, 0, 2, 5],
  ![5, 0, 0, 0, 0, 9, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5],
  ![5, 3, 0, 4, 6, 2, 7, 3, 0, 9, 6, 5, 2, 2, 8, 9],
  ![5, 0, 1, 0, 0, 2, 0, 2, 8, 8, 5, 0, 8, 3, 0, 2],
  ![2, 8, 3, 0, 0, 5, 0, 1, 2, 0, 2, 0, 0, 8, 8, 5],
  ![5, 6, 0, 2, 3, 2, 9, 2, 0, 7, 6, 8, 4, 3, 5, 9],
  ![5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 9, 0, 0, 0, 0, 5],
  ![9, 2, 2, 8, 4, 5, 3, 0, 3, 6, 2, 7, 5, 0, 9, 6],
  ![6, 5, 0, 9, 8, 9, 2, 2, 0, 4, 5, 3, 7, 3, 6, 2],
  ![5, 0, 8, 8, 0, 2, 8, 3, 1, 0, 5, 0, 0, 2, 0, 2],
  ![9, 4, 3, 5, 2, 5, 6, 0, 2, 3, 2, 9, 8, 0, 7, 6],
  ![5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, 9]
]

private def M5S_zmod : Matrix (Fin 10) (Fin 10) (ZMod 7) := ![
  ![0, 2, 0, 0, 3, 2, 2, 6, 6, 0],
  ![0, 0, 2, 0, 2, 0, 6, 0, 0, 6],
  ![0, 0, 0, 2, 6, 2, 0, 0, 6, 0],
  ![3, 2, 2, 0, 6, 6, 2, 0, 0, 0],
  ![0, 2, 6, 0, 0, 2, 0, 3, 2, 6],
  ![0, 6, 0, 6, 0, 0, 2, 2, 0, 0],
  ![2, 0, 6, 0, 0, 0, 0, 6, 2, 0],
  ![0, 0, 2, 6, 0, 2, 6, 0, 2, 3],
  ![6, 2, 0, 0, 0, 6, 0, 0, 0, 2],
  ![6, 6, 2, 3, 0, 0, 2, 0, 2, 0]
]

private def inv5S_zmod : Matrix (Fin 10) (Fin 10) (ZMod 7) := ![
  ![4, 2, 1, 1, 4, 4, 2, 3, 2, 4],
  ![2, 2, 4, 6, 6, 2, 6, 0, 4, 5],
  ![0, 4, 2, 6, 5, 4, 2, 6, 6, 2],
  ![4, 4, 2, 4, 3, 2, 2, 4, 1, 1],
  ![1, 2, 2, 4, 4, 2, 1, 4, 4, 3],
  ![6, 6, 4, 5, 2, 2, 4, 6, 2, 0],
  ![6, 2, 6, 2, 0, 4, 2, 5, 4, 6],
  ![4, 1, 4, 3, 1, 2, 2, 4, 2, 4],
  ![5, 4, 2, 0, 6, 6, 4, 2, 2, 6],
  ![3, 2, 2, 4, 4, 1, 4, 1, 2, 4]
]

private def M6S_zmod : Matrix (Fin 15) (Fin 15) (ZMod 7) := ![
  ![0, 1, 0, 0, 0, 4, 1, 1, 1, 4, 4, 4, 0, 0, 0],
  ![0, 0, 1, 0, 0, 1, 0, 4, 4, 0, 0, 0, 4, 4, 0],
  ![0, 0, 0, 1, 0, 4, 1, 0, 4, 0, 4, 0, 0, 0, 4],
  ![0, 0, 0, 0, 1, 4, 4, 1, 0, 0, 0, 4, 0, 4, 0],
  ![4, 1, 1, 1, 0, 4, 4, 4, 1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 4, 0, 0, 0, 1, 0, 0, 4, 1, 1, 4, 4, 0],
  ![0, 4, 0, 4, 0, 0, 0, 1, 0, 1, 0, 4, 0, 0, 4],
  ![0, 4, 0, 0, 4, 0, 0, 0, 1, 4, 1, 0, 0, 4, 0],
  ![1, 0, 4, 4, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 0],
  ![0, 0, 1, 4, 0, 0, 1, 4, 0, 0, 1, 0, 4, 1, 4],
  ![0, 0, 4, 0, 4, 0, 4, 0, 4, 0, 0, 1, 1, 0, 0],
  ![4, 1, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 4, 1, 0],
  ![0, 0, 0, 1, 4, 0, 0, 1, 4, 0, 1, 4, 0, 1, 4],
  ![4, 4, 1, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 1],
  ![4, 4, 4, 1, 4, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0]
]

private def inv6S_zmod : Matrix (Fin 15) (Fin 15) (ZMod 7) := ![
  ![0, 2, 5, 3, 2, 0, 5, 3, 1, 1, 0, 4, 6, 2, 6],
  ![4, 4, 2, 0, 0, 4, 5, 1, 2, 4, 2, 5, 5, 6, 6],
  ![3, 6, 0, 3, 3, 1, 3, 1, 3, 3, 3, 5, 3, 6, 1],
  ![4, 2, 5, 4, 4, 5, 6, 2, 5, 6, 0, 1, 0, 2, 4],
  ![0, 5, 3, 1, 0, 1, 0, 4, 2, 6, 2, 5, 6, 3, 2],
  ![2, 1, 4, 2, 6, 0, 2, 5, 3, 0, 5, 3, 1, 0, 6],
  ![0, 2, 5, 6, 6, 4, 4, 2, 0, 4, 5, 1, 4, 2, 5],
  ![3, 3, 5, 6, 1, 3, 6, 0, 3, 1, 3, 1, 3, 3, 3],
  ![4, 5, 1, 2, 4, 4, 2, 5, 4, 5, 6, 2, 6, 0, 0],
  ![6, 3, 3, 0, 6, 2, 1, 4, 2, 0, 2, 5, 0, 5, 1],
  ![6, 0, 1, 2, 5, 0, 2, 5, 6, 4, 4, 2, 4, 5, 4],
  ![1, 3, 1, 3, 3, 3, 3, 5, 6, 3, 6, 0, 1, 3, 3],
  ![6, 2, 5, 5, 1, 6, 3, 3, 0, 2, 1, 4, 0, 2, 0],
  ![5, 6, 2, 5, 4, 6, 0, 1, 2, 0, 2, 5, 4, 4, 4],
  ![1, 0, 4, 2, 0, 6, 2, 5, 5, 6, 3, 3, 2, 1, 0]
]


private def shiftIdx (d : ℕ) (m i : Fin d) : Fin d :=
  ⟨(i.val + d - m.val) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private lemma shiftIdx_eq_sub {d : ℕ} [NeZero d] (m i : Fin d) :
    shiftIdx d m i = i - m := by
  ext
  simp only [shiftIdx, Fin.val_sub]
  have hm := m.isLt
  have hi := i.isLt
  congr 1
  omega

private def B3_int : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![-5, 0, 0], ![0, 6, -8], ![0, -8, -6]]

private def M3_int : Matrix (Fin 9) (Fin 9) ℤ := fun p q =>
  let m : Fin 3 := ⟨p.val / 3, by omega⟩
  let n : Fin 3 := ⟨p.val % 3, by omega⟩
  let i : Fin 3 := ⟨q.val / 3, by omega⟩
  let j : Fin 3 := ⟨q.val % 3, by omega⟩
  let Am : Matrix (Fin 3) (Fin 3) ℤ := fun a b => B3_int (shiftIdx 3 m a) (shiftIdx 3 m b)
  let An : Matrix (Fin 3) (Fin 3) ℤ := fun a b => B3_int (shiftIdx 3 n a) (shiftIdx 3 n b)
  (Am * An) i j

private lemma M3_zmod_eq : M3_int.map (Int.cast : ℤ → ZMod 7) = M3_zmod := by decide
private lemma M3_zmod_mul : M3_zmod * inv3_zmod = 1 := by decide
private lemma M3_zmod_inv : M3_int.map (Int.cast : ℤ → ZMod 7) * inv3_zmod = 1 := by
  rw [M3_zmod_eq, M3_zmod_mul]

private def B4_int : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -3, 0, 0], ![0, 0, 0, 3], ![0, 0, 3, 0]]

private def M4_int : Matrix (Fin 16) (Fin 16) ℤ := fun p q =>
  let m : Fin 4 := ⟨p.val / 4, by omega⟩
  let n : Fin 4 := ⟨p.val % 4, by omega⟩
  let i : Fin 4 := ⟨q.val / 4, by omega⟩
  let j : Fin 4 := ⟨q.val % 4, by omega⟩
  let Am : Matrix (Fin 4) (Fin 4) ℤ := fun a b => B4_int (shiftIdx 4 m a) (shiftIdx 4 m b)
  let An : Matrix (Fin 4) (Fin 4) ℤ := fun a b => B4_int (shiftIdx 4 n a) (shiftIdx 4 n b)
  (Am * An) i j

private lemma M4_zmod_eq : M4_int.map (Int.cast : ℤ → ZMod 11) = M4_zmod := by
  ext i j; fin_cases i <;> decide +revert
private lemma M4_zmod_mul : M4_zmod * inv4_zmod = 1 := by
  ext i j; fin_cases i <;> decide +revert
private lemma M4_zmod_inv : M4_int.map (Int.cast : ℤ → ZMod 11) * inv4_zmod = 1 := by
  rw [M4_zmod_eq, M4_zmod_mul]

private lemma M5S_zmod_mul : M5S_zmod * inv5S_zmod = 1 := by
  ext i j; fin_cases i <;> decide +revert
private lemma M6S_zmod_mul : M6S_zmod * inv6S_zmod = 1 := by
  ext i j; fin_cases i <;> decide +revert

private lemma linearIndependent_of_matrix_det_ne_zero {d : ℕ}
    (f : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)
    (hdet : M.det ≠ 0)
    (hM : ∀ (m n i j : Fin d) (p q : Fin (d * d)),
      p.val = m.val * d + n.val → q.val = i.val * d + j.val →
      M p q = f (m, n) i j) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_cases hd : d = 0
  · subst hd
    intro p
    exact Fin.elim0 p.1
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  have hdiv : ∀ m n : Fin d, (m.val * d + n.val) / d = m.val := by
    intro m n
    rw [Nat.mul_comm, Nat.mul_add_div hdpos, Nat.div_eq_of_lt n.isLt, add_zero]
  have hmod : ∀ m n : Fin d, (m.val * d + n.val) % d = n.val := by
    intro m n
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt n.isLt]
  let v : Fin (d * d) → ℂ := fun p =>
    c (⟨p.val / d, Nat.div_lt_of_lt_mul (by simp)⟩,
       ⟨p.val % d, Nat.mod_lt _ hdpos⟩)
  have hvM : Matrix.vecMul v M = 0 := by
    ext q
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    let i : Fin d := ⟨q.val / d, Nat.div_lt_of_lt_mul (by simp)⟩
    let j : Fin d := ⟨q.val % d, Nat.mod_lt _ hdpos⟩
    have hq : q.val = i.val * d + j.val := by
      dsimp [i, j]
      have := Nat.div_add_mod q.val d
      linarith
    have hsum : ∑ p : Fin (d * d), v p * M p q =
        ∑ mn : Fin d × Fin d, c mn * f mn i j := by
      let e : Fin d × Fin d ≃ Fin (d * d) :=
        { toFun := fun mn => ⟨mn.1.val * d + mn.2.val, by
            have h1 := mn.1.isLt
            have h2 := mn.2.isLt
            nlinarith⟩
          invFun := fun p => (⟨p.val / d, Nat.div_lt_of_lt_mul (by simp)⟩,
                              ⟨p.val % d, Nat.mod_lt _ hdpos⟩)
          left_inv := fun mn => by
            ext
            · exact hdiv mn.1 mn.2
            · exact hmod mn.1 mn.2
          right_inv := fun p => by
            ext
            have := Nat.div_add_mod p.val d
            dsimp
            linarith }
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro mn _
      have hp : (e mn).val = mn.1.val * d + mn.2.val := rfl
      have hv : v (e mn) = c mn := by
        dsimp [v, e]
        congr 1
        ext
        · exact hdiv mn.1 mn.2
        · exact hmod mn.1 mn.2
      rw [hv, hM mn.1 mn.2 i j (e mn) q hp hq]
    rw [hsum]
    have hci := congr_fun (congr_fun hc i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hci
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hv0 : v = 0 := by
    have hmul : Matrix.vecMul (Matrix.vecMul v M) M⁻¹ = 0 := by rw [hvM, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hunit, Matrix.vecMul_one] at hmul
    exact hmul
  intro mn
  let p : Fin (d * d) := ⟨mn.1.val * d + mn.2.val, by
    have h1 := mn.1.isLt
    have h2 := mn.2.isLt
    nlinarith⟩
  have hp0 := congr_fun hv0 p
  have hvp : v p = c mn := by
    dsimp [v, p]
    congr 1
    ext
    · exact hdiv mn.1 mn.2
    · exact hmod mn.1 mn.2
  rw [← hvp]
  exact hp0

private lemma case_d3 :
    ∃ x : Fin (3 - 1) → ℝ,
      Finset.univ.sum (fun i => (x i) ^ 2) = 1 ∧
        let t : ℂ := -(1 : ℂ) / ((3 - 1 : ℕ) : ℂ)
        let B : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
          if hi : i.val = 0 then
            if j.val = 0 then t else 0
          else if hj : j.val = 0 then
            0
          else
            let row : Fin (3 - 1) := ⟨i.val - 1, by have bound := i.isLt; omega⟩
            let col : Fin (3 - 1) := ⟨j.val - 1, by have bound := j.isLt; omega⟩
            2 * (x row : ℂ) * (x col : ℂ) - (if row = col then 1 else 0)
        let shiftIndex (m i : Fin 3) : Fin 3 :=
          ⟨(i.val + 3 - m.val) % 3, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let A (m : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
          fun i j => B (shiftIndex m i) (shiftIndex m j)
        LinearIndependent ℂ (fun p : Fin 3 × Fin 3 => A p.1 * A p.2) := by
  let x : Fin 2 → ℝ := ![-2 / Real.sqrt 5, 1 / Real.sqrt 5]
  refine ⟨x, ?_, ?_⟩
  · have hsum : Finset.univ.sum (fun i : Fin 2 => (x i) ^ 2) = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [Fin.sum_univ_two]
    rw [hsum]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hs5]
    norm_num
  · dsimp only
    let t : ℂ := -(1 : ℂ) / ((3 - 1 : ℕ) : ℂ)
    let B : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
      if hi : i.val = 0 then
        if j.val = 0 then t else 0
      else if hj : j.val = 0 then
        0
      else
        let row : Fin (3 - 1) := ⟨i.val - 1, by have bound := i.isLt; omega⟩
        let col : Fin (3 - 1) := ⟨j.val - 1, by have bound := j.isLt; omega⟩
        2 * (x row : ℂ) * (x col : ℂ) - (if row = col then 1 else 0)
    let A (m : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
      fun i j => B (shiftIdx 3 m i) (shiftIdx 3 m j)
    have hB : ∀ i j : Fin 3, (10 : ℂ) * B i j = (B3_int i j : ℂ) := by
      intro i j
      have hs5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      have hs5ne : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
        intro h0
        rw [h0] at hs5
        norm_num at hs5
      fin_cases i <;> fin_cases j <;>
        simp [B, B3_int, t, x] <;> field_simp [hs5ne] <;> (try rw [hs5]) <;> norm_num
    have hdet : (M3_int.map (Int.cast : ℤ → ℂ)).det ≠ 0 :=
      det_intCast_ne_zero_of_zmod_inv (by norm_num) M3_int inv3_zmod M3_zmod_inv
    have hscale : LinearIndependent ℂ (fun p : Fin 3 × Fin 3 => (100 : ℂ) • (A p.1 * A p.2)) := by
      apply linearIndependent_of_matrix_det_ne_zero _ (M3_int.map (Int.cast : ℤ → ℂ)) hdet
      intro m n i j p q hp hq
      have hpm : p.val / 3 = m.val := by
        rw [hp, Nat.mul_comm, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt n.isLt, add_zero]
      have hpn : p.val % 3 = n.val := by
        rw [hp, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt n.isLt]
      have hqi : q.val / 3 = i.val := by
        rw [hq, Nat.mul_comm, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt j.isLt, add_zero]
      have hqj : q.val % 3 = j.val := by
        rw [hq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simp only [Matrix.map_apply, M3_int, Matrix.smul_apply, smul_eq_mul]
      have hm_eq : (⟨p.val / 3, by omega⟩ : Fin 3) = m := Fin.ext hpm
      have hn_eq : (⟨p.val % 3, by omega⟩ : Fin 3) = n := Fin.ext hpn
      have hi_eq : (⟨q.val / 3, by omega⟩ : Fin 3) = i := Fin.ext hqi
      have hj_eq : (⟨q.val % 3, by omega⟩ : Fin 3) = j := Fin.ext hqj
      rw [hm_eq, hn_eq, hi_eq, hj_eq]
      change ((∑ k : Fin 3, B3_int (shiftIdx 3 m i) (shiftIdx 3 m k) *
        B3_int (shiftIdx 3 n k) (shiftIdx 3 n j) : ℤ) : ℂ) =
        100 * ∑ k : Fin 3, B (shiftIdx 3 m i) (shiftIdx 3 m k) *
          B (shiftIdx 3 n k) (shiftIdx 3 n j)
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← hB, ← hB]
      ring
    rw [Fintype.linearIndependent_iff] at hscale ⊢
    intro c hc
    apply hscale c
    have hsm : ∑ p : Fin 3 × Fin 3, c p • (100 : ℂ) • (A p.1 * A p.2) =
        (100 : ℂ) • ∑ p : Fin 3 × Fin 3, c p • (A p.1 * A p.2) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [smul_comm]
    rw [hsm]
    have hceq : ∑ p : Fin 3 × Fin 3, c p • (A p.1 * A p.2) = 0 := hc
    rw [hceq, smul_zero]

private lemma case_d4 :
    ∃ x : Fin (4 - 1) → ℝ,
      Finset.univ.sum (fun i => (x i) ^ 2) = 1 ∧
        let t : ℂ := -(1 : ℂ) / ((4 - 1 : ℕ) : ℂ)
        let B : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
          if hi : i.val = 0 then
            if j.val = 0 then t else 0
          else if hj : j.val = 0 then
            0
          else
            let row : Fin (4 - 1) := ⟨i.val - 1, by have bound := i.isLt; omega⟩
            let col : Fin (4 - 1) := ⟨j.val - 1, by have bound := j.isLt; omega⟩
            2 * (x row : ℂ) * (x col : ℂ) - (if row = col then 1 else 0)
        let shiftIndex (m i : Fin 4) : Fin 4 :=
          ⟨(i.val + 4 - m.val) % 4, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let A (m : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
          fun i j => B (shiftIndex m i) (shiftIndex m j)
        LinearIndependent ℂ (fun p : Fin 4 × Fin 4 => A p.1 * A p.2) := by
  let x : Fin 3 → ℝ := ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]
  refine ⟨x, ?_, ?_⟩
  · have hsum : Finset.univ.sum (fun i : Fin 3 => (x i) ^ 2) =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      rw [Fin.sum_univ_three]
    rw [hsum]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hs2]
    norm_num
  · dsimp only
    let t : ℂ := -(1 : ℂ) / ((4 - 1 : ℕ) : ℂ)
    let B : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
      if hi : i.val = 0 then
        if j.val = 0 then t else 0
      else if hj : j.val = 0 then
        0
      else
        let row : Fin (4 - 1) := ⟨i.val - 1, by have bound := i.isLt; omega⟩
        let col : Fin (4 - 1) := ⟨j.val - 1, by have bound := j.isLt; omega⟩
        2 * (x row : ℂ) * (x col : ℂ) - (if row = col then 1 else 0)
    let A (m : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
      fun i j => B (shiftIdx 4 m i) (shiftIdx 4 m j)
    have hB : ∀ i j : Fin 4, (3 : ℂ) * B i j = (B4_int i j : ℂ) := by
      intro i j
      have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hs2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0
        rw [h0] at hs2
        norm_num at hs2
      fin_cases i <;> fin_cases j <;>
        simp [B, B4_int, t, x] <;> field_simp [hs2ne] <;> (try rw [hs2]) <;> norm_num
    have hdet : (M4_int.map (Int.cast : ℤ → ℂ)).det ≠ 0 :=
      det_intCast_ne_zero_of_zmod_inv (by norm_num) M4_int inv4_zmod M4_zmod_inv
    have hscale : LinearIndependent ℂ (fun p : Fin 4 × Fin 4 => (9 : ℂ) • (A p.1 * A p.2)) := by
      apply linearIndependent_of_matrix_det_ne_zero _ (M4_int.map (Int.cast : ℤ → ℂ)) hdet
      intro m n i j p q hp hq
      have hpm : p.val / 4 = m.val := by
        rw [hp, Nat.mul_comm, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt n.isLt, add_zero]
      have hpn : p.val % 4 = n.val := by
        rw [hp, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt n.isLt]
      have hqi : q.val / 4 = i.val := by
        rw [hq, Nat.mul_comm, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt j.isLt, add_zero]
      have hqj : q.val % 4 = j.val := by
        rw [hq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simp only [Matrix.map_apply, M4_int, Matrix.smul_apply, smul_eq_mul]
      have hm_eq : (⟨p.val / 4, by omega⟩ : Fin 4) = m := Fin.ext hpm
      have hn_eq : (⟨p.val % 4, by omega⟩ : Fin 4) = n := Fin.ext hpn
      have hi_eq : (⟨q.val / 4, by omega⟩ : Fin 4) = i := Fin.ext hqi
      have hj_eq : (⟨q.val % 4, by omega⟩ : Fin 4) = j := Fin.ext hqj
      rw [hm_eq, hn_eq, hi_eq, hj_eq]
      change ((∑ k : Fin 4, B4_int (shiftIdx 4 m i) (shiftIdx 4 m k) *
        B4_int (shiftIdx 4 n k) (shiftIdx 4 n j) : ℤ) : ℂ) =
        9 * ∑ k : Fin 4, B (shiftIdx 4 m i) (shiftIdx 4 m k) *
          B (shiftIdx 4 n k) (shiftIdx 4 n j)
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← hB, ← hB]
      ring
    rw [Fintype.linearIndependent_iff] at hscale ⊢
    intro c hc
    apply hscale c
    have hsm : ∑ p : Fin 4 × Fin 4, c p • (9 : ℂ) • (A p.1 * A p.2) =
        (9 : ℂ) • ∑ p : Fin 4 × Fin 4, c p • (A p.1 * A p.2) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [smul_comm]
    rw [hsm]
    have hceq : ∑ p : Fin 4 × Fin 4, c p • (A p.1 * A p.2) = 0 := hc
    rw [hceq, smul_zero]

private noncomputable def B0_mat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := fun i j =>
  if i = j then
    if i.val = 0 then -(1 : ℂ) / ((d - 1 : ℕ) : ℂ)
    else if i.val = 1 then 1 else -1
  else 0

private def B1h_mat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := fun i j =>
  if (i.val = 1 ∧ 2 ≤ j.val) ∨ (j.val = 1 ∧ 2 ≤ i.val) then 1 else 0

private noncomputable def B2_mat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := fun i j =>
  if i.val = 0 then
    if j.val = 0 then ((d - 2 : ℕ) : ℂ) * (-(1 : ℂ) / ((d - 1 : ℕ) : ℂ)) else 0
  else if j.val = 0 then 0
  else if i.val = 1 then
    if j.val = 1 then -((d - 2 : ℕ) : ℂ) else 0
  else if j.val = 1 then 0
  else 2 - (if i = j then ((d - 2 : ℕ) : ℂ) else 0)

private noncomputable def A0_mat (d : ℕ) (m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => B0_mat d (shiftIdx d m i) (shiftIdx d m j)

private def A1h_mat (d : ℕ) (m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => B1h_mat d (shiftIdx d m i) (shiftIdx d m j)

private noncomputable def A2_mat (d : ℕ) (m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => B2_mat d (shiftIdx d m i) (shiftIdx d m j)

private noncomputable def A_poly (d : ℕ) (m : Fin d) : Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
  (A0_mat d m).map Polynomial.C +
  (Polynomial.X : Polynomial ℂ) • ((2 : ℂ) • A1h_mat d m).map Polynomial.C +
  (Polynomial.X : Polynomial ℂ) ^ 2 • (A2_mat d m).map Polynomial.C

private lemma A0_mat_diag {d : ℕ} (m i j : Fin d) (hij : i ≠ j) :
    A0_mat d m i j = 0 := by
  simp only [A0_mat, B0_mat]
  have hne : shiftIdx d m i ≠ shiftIdx d m j := by
    intro heq
    apply hij
    have : NeZero d := ⟨by have := i.isLt; omega⟩
    rw [shiftIdx_eq_sub, shiftIdx_eq_sub] at heq
    exact sub_left_injective heq
  simp [hne]

private lemma A0_mul_A0_offdiag {d : ℕ} (m n i j : Fin d) (hij : i ≠ j) :
    (A0_mat d m * A0_mat d n) i j = 0 := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i = k
  · subst hik
    rw [A0_mat_diag n i j hij, mul_zero]
  · rw [A0_mat_diag m i k hik, zero_mul]

private lemma exists_nat_pos_eval_ne_zero (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ P.eval (k : ℂ) ≠ 0 := by
  by_contra h
  push Not at h
  have hinf : Set.Infinite {z : ℂ | P.IsRoot z} := by
    apply Set.Infinite.mono (s := Set.range (fun k : ℕ => ((k + 1 : ℕ) : ℂ)))
    · rintro _ ⟨k, rfl⟩
      exact h (k + 1) (by omega)
    · apply Set.infinite_range_of_injective
      intro a b hab
      have hab' : ((a + 1 : ℕ) : ℂ) = ((b + 1 : ℕ) : ℂ) := hab
      have : a + 1 = b + 1 := Nat.cast_injective hab'
      omega
  exact hP (Polynomial.eq_zero_of_infinite_isRoot P hinf)

private lemma poly_eq_zero_of_eval_nat_eq_zero (P : Polynomial ℂ)
    (h : ∀ k : ℕ, P.eval (k : ℂ) = 0) : P = 0 := by
  by_contra hne
  obtain ⟨k, _, hk⟩ := exists_nat_pos_eval_ne_zero P hne
  exact hk (h k)

private lemma det_diagBlock_ne_zero {d : ℕ} (hd : 5 ≤ d) :
    (Matrix.of (fun m i : Fin d => (A0_mat d m * A0_mat d m) i i)).det ≠ 0 := by
  have : NeZero d := ⟨by omega⟩
  let t : ℂ := -(1 : ℂ) / ((d - 1 : ℕ) : ℂ)
  have hd1 : ((d - 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show d - 1 ≠ 0 by omega)
  have ht2 : t ^ 2 - 1 ≠ 0 := by
    dsimp [t]
    field_simp [hd1]
    intro h0
    have h1 : ((d - 1 : ℕ) : ℂ) ^ 2 = 1 := by linear_combination -h0
    have hnat : (d - 1) ^ 2 = 1 := by exact_mod_cast h1
    have : 4 ≤ d - 1 := by omega
    nlinarith
  have hsum_ne : (d : ℂ) + (t ^ 2 - 1) ≠ 0 := by
    dsimp [t]
    field_simp [hd1]
    intro h0
    have h0' : (((d * (d - 1) ^ 2 + 1 : ℕ) : ℂ)) = (((d - 1) ^ 2 : ℕ) : ℂ) := by
      push_cast
      linear_combination h0
    have hnat : d * (d - 1) ^ 2 + 1 = (d - 1) ^ 2 := Nat.cast_injective h0'
    nlinarith
  have hentry : ∀ m i : Fin d, (A0_mat d m * A0_mat d m) i i =
      1 + (if m = i then t ^ 2 - 1 else 0) := by
    intro m i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp only [A0_mat, B0_mat, ↓reduceIte]
      rw [shiftIdx_eq_sub]
      by_cases hmi : m = i
      · subst hmi
        simp [t, pow_two]
      · have hne0 : (i - m).val ≠ 0 := by
          intro h0
          apply hmi
          have : i - m = 0 := Fin.ext h0
          exact (sub_eq_zero.mp this).symm
        simp only [hne0, ↓reduceIte, hmi]
        split_ifs <;> ring
    · intro k _ hki
      rw [A0_mat_diag m i k hki.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  intro hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have heq : ∀ m : Fin d, (∑ i : Fin d, v i) + (t ^ 2 - 1) * v m = 0 := by
    intro m
    have hm := congr_fun hv_mul m
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hm
    have hrew : ∑ i : Fin d, (A0_mat d m * A0_mat d m) i i * v i =
        (∑ i : Fin d, v i) + (t ^ 2 - 1) * v m := by
      calc ∑ i : Fin d, (A0_mat d m * A0_mat d m) i i * v i
          = ∑ i : Fin d, (v i + (if m = i then (t ^ 2 - 1) * v i else 0)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hentry m i]
              split_ifs <;> ring
        _ = (∑ i : Fin d, v i) + ∑ i : Fin d, (if m = i then (t ^ 2 - 1) * v i else 0) :=
              Finset.sum_add_distrib
        _ = (∑ i : Fin d, v i) + (t ^ 2 - 1) * v m := by simp
    rw [hrew] at hm
    exact hm
  have hsum_v : ∑ i : Fin d, v i = 0 := by
    have htot : ∑ m : Fin d, ((∑ i : Fin d, v i) + (t ^ 2 - 1) * v m) = 0 :=
      Finset.sum_eq_zero (fun m _ => heq m)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at htot
    have hfac : ((d : ℂ) + (t ^ 2 - 1)) * (∑ i : Fin d, v i) = 0 := by
      linear_combination htot
    exact (mul_eq_zero.mp hfac).resolve_left hsum_ne
  apply hv_ne
  ext m
  have hm := heq m
  rw [hsum_v, zero_add] at hm
  exact (mul_eq_zero.mp hm).resolve_left ht2

private lemma perturbation_lemma {d : ℕ} (hd : 5 ≤ d)
    (hR : ∀ Y : Matrix (Fin d) (Fin d) ℂ, (∀ i, Y i i = 0) →
      (∀ m n : Fin d, m ≠ n →
        Matrix.trace (Y * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) = 0) →
      Y = 0) :
    ∃ x : Fin (d - 1) → ℝ,
      Finset.univ.sum (fun i => (x i) ^ 2) = 1 ∧
        let t : ℂ := -(1 : ℂ) / ((d - 1 : ℕ) : ℂ)
        let B : Matrix (Fin d) (Fin d) ℂ := fun i j =>
          if hi : i.val = 0 then
            if j.val = 0 then t else 0
          else if hj : j.val = 0 then
            0
          else
            let row : Fin (d - 1) := ⟨i.val - 1, by have bound := i.isLt; omega⟩
            let col : Fin (d - 1) := ⟨j.val - 1, by have bound := j.isLt; omega⟩
            2 * (x row : ℂ) * (x col : ℂ) - (if row = col then 1 else 0)
        let shiftIndex (m i : Fin d) : Fin d :=
          ⟨(i.val + d - m.val) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let A (m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
          fun i j => B (shiftIndex m i) (shiftIndex m j)
        LinearIndependent ℂ (fun p : Fin d × Fin d => A p.1 * A p.2) := by
  have : NeZero d := ⟨by omega⟩
  let t : ℂ := -(1 : ℂ) / ((d - 1 : ℕ) : ℂ)
  let x_of (ε : ℝ) : Fin (d - 1) → ℝ := fun i =>
    (if i.val = 0 then 1 else ε) / Real.sqrt (1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2)
  have hs_pos : ∀ ε : ℝ, 0 < 1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2 := by
    intro ε
    have : (0 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) * ε ^ 2 := by positivity
    linarith
  have hx_unit : ∀ ε : ℝ, Finset.univ.sum (fun i : Fin (d - 1) => (x_of ε i) ^ 2) = 1 := by
    intro ε
    have hsp := hs_pos ε
    have hsq : (Real.sqrt (1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2)) ^ 2 =
        1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2 := Real.sq_sqrt hsp.le
    have h0 : (⟨0, by omega⟩ : Fin (d - 1)) ∈ (Finset.univ : Finset (Fin (d - 1))) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have herase : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (d - 1)), (x_of ε i) ^ 2 =
        ((d - 2 : ℕ) : ℝ) * (ε ^ 2 / (1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2)) := by
      have hconst : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (d - 1)),
          (x_of ε i) ^ 2 = ε ^ 2 / (1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2) := by
        intro i hi
        have hne : i.val ≠ 0 := by
          intro h0'
          exact (Finset.mem_erase.mp hi).1 (Fin.ext h0')
        simp only [x_of, hne, ↓reduceIte, div_pow, hsq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem h0,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : d - 1 - 1 = d - 2 := by omega
      rw [this]
    rw [herase]
    simp only [x_of, ↓reduceIte, div_pow, one_pow, hsq]
    have hne : 1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2 ≠ 0 := hsp.ne'
    field_simp [hne]
  let B_of (ε : ℝ) : Matrix (Fin d) (Fin d) ℂ := fun i j =>
    if hi : i.val = 0 then
      if j.val = 0 then t else 0
    else if hj : j.val = 0 then
      0
    else
      let row : Fin (d - 1) := ⟨i.val - 1, by have bound := i.isLt; omega⟩
      let col : Fin (d - 1) := ⟨j.val - 1, by have bound := j.isLt; omega⟩
      2 * (x_of ε row : ℂ) * (x_of ε col : ℂ) - (if row = col then 1 else 0)
  let A_of (ε : ℝ) (m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
    fun i j => B_of ε (shiftIdx d m i) (shiftIdx d m j)
  have hB_eval : ∀ (ε : ℝ) (i j : Fin d),
      (B0_mat d i j + (ε : ℂ) * (2 * B1h_mat d i j) + (ε : ℂ) ^ 2 * B2_mat d i j) =
      ((1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2 : ℝ) : ℂ) * B_of ε i j := by
    intro ε i j
    have hsp := hs_pos ε
    have hsqC : ((Real.sqrt (1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2) : ℝ) : ℂ) ^ 2 =
        ((1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hsp.le
    have hsqne : ((Real.sqrt (1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hsp).ne'
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        simp only [B0_mat, B1h_mat, B2_mat, B_of, hi0, hj0, hij, ↓reduceIte, ↓reduceDIte]
        have hno : ¬((0 = 1 ∧ 2 ≤ 0) ∨ (0 = 1 ∧ 2 ≤ 0)) := by omega
        simp only [hno, ↓reduceIte]
        dsimp only [t]
        push_cast
        ring
      · have hij : i ≠ j := fun h => hj0 (by rw [← h]; exact hi0)
        simp only [B0_mat, B1h_mat, B2_mat, B_of, hi0, hj0, hij, ↓reduceIte, ↓reduceDIte]
        have : ¬((0 = 1 ∧ 2 ≤ j.val) ∨ (j.val = 1 ∧ 2 ≤ 0)) := by omega
        simp [this]
    · by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
        simp only [B0_mat, B1h_mat, B2_mat, B_of, hi0, hj0, hij, ↓reduceIte, ↓reduceDIte]
        have : ¬((i.val = 1 ∧ 2 ≤ 0) ∨ (0 = 1 ∧ 2 ≤ i.val)) := by omega
        simp [this]
      · simp only [B_of, hi0, hj0, ↓reduceDIte]
        have hrc : (⟨i.val - 1, by omega⟩ : Fin (d - 1)) = ⟨j.val - 1, by omega⟩ ↔ i = j := by
          constructor
          · intro h; apply Fin.ext; have := congr_arg Fin.val h; dsimp at this; omega
          · intro h; subst h; rfl
        rw [if_congr hrc rfl rfl]
        by_cases hi1 : i.val = 1
        · by_cases hj1 : j.val = 1
          · have hij : i = j := Fin.ext (by omega)
            simp only [B0_mat, B1h_mat, B2_mat, hi0, hj0, hi1, hj1, hij, ↓reduceIte, x_of]
            norm_num
            field_simp [hsqne]
            rw [hsqC]
            push_cast
            ring
          · have hij : i ≠ j := fun h => hj1 (by rw [← h]; exact hi1)
            have hj2 : 2 ≤ j.val := by omega
            have hj10 : j.val - 1 ≠ 0 := by omega
            have hor : (i.val = 1 ∧ 2 ≤ j.val) ∨ (j.val = 1 ∧ 2 ≤ i.val) := Or.inl ⟨hi1, hj2⟩
            simp only [B0_mat, B1h_mat, B2_mat, hi0, hj0, hi1, hj1, hij, hj2, ↓reduceIte, true_and, true_or,
              x_of, hj10, Nat.sub_self, Complex.ofReal_div, Complex.ofReal_one]
            field_simp [hsqne]
            rw [hsqC]
            push_cast
            ring
        · by_cases hj1 : j.val = 1
          · have hij : i ≠ j := fun h => hi1 (by rw [h]; exact hj1)
            have hi2 : 2 ≤ i.val := by omega
            have hi10 : i.val - 1 ≠ 0 := by omega
            have hor : (i.val = 1 ∧ 2 ≤ j.val) ∨ (j.val = 1 ∧ 2 ≤ i.val) := Or.inr ⟨hj1, hi2⟩
            simp only [B0_mat, B1h_mat, B2_mat, hi0, hj0, hi1, hj1, hij, hi2, ↓reduceIte, true_and, or_true,
              x_of, hi10, Nat.sub_self, Complex.ofReal_div, Complex.ofReal_one]
            field_simp [hsqne]
            rw [hsqC]
            push_cast
            ring
          · have hi10 : i.val - 1 ≠ 0 := by omega
            have hj10 : j.val - 1 ≠ 0 := by omega
            have hno : ¬((i.val = 1 ∧ 2 ≤ j.val) ∨ (j.val = 1 ∧ 2 ≤ i.val)) := by omega
            simp only [B0_mat, B1h_mat, B2_mat, hi0, hj0, hi1, hj1, hno, ↓reduceIte, false_and,
              or_self, x_of, hi10, hj10, Complex.ofReal_div]
            by_cases hij : i = j
            · simp only [hij, ↓reduceIte]
              field_simp [hsqne]
              rw [hsqC]
              push_cast
              ring
            · simp only [hij, ↓reduceIte]
              field_simp [hsqne]
              rw [hsqC]
              push_cast
              ring
  have hA_eval : ∀ (ε : ℝ) (m : Fin d),
      (A_poly d m).map (Polynomial.eval (ε : ℂ)) =
      ((1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2 : ℝ) : ℂ) • A_of ε m := by
    intro ε m
    ext i j
    simp only [Matrix.map_apply, A_poly, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, A0_mat, A_of]
    exact hB_eval ε (shiftIdx d m i) (shiftIdx d m j)
  have hB_sq_offdiag : ∀ (ε : ℝ) (i j : Fin d), i ≠ j → (B_of ε * B_of ε) i j = 0 := by
    intro ε i j hij
    simp only [Matrix.mul_apply]
    by_cases hi0 : i.val = 0
    · apply Finset.sum_eq_zero
      intro k _
      by_cases hk0 : k.val = 0
      · have hj0 : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
        simp only [B_of, hi0, hk0, hj0, ↓reduceDIte, ↓reduceIte, mul_zero]
      · simp only [B_of, hi0, hk0, ↓reduceDIte, ↓reduceIte, zero_mul]
    · by_cases hj0 : j.val = 0
      · apply Finset.sum_eq_zero
        intro k _
        by_cases hk0 : k.val = 0
        · simp only [B_of, hi0, hk0, ↓reduceDIte, zero_mul]
        · simp only [B_of, hk0, hj0, ↓reduceDIte, mul_zero]
      · have h0in : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0in]
        have hterm0 : B_of ε i ⟨0, by omega⟩ * B_of ε ⟨0, by omega⟩ j = 0 := by
          simp only [B_of, hi0, ↓reduceDIte, zero_mul]
        rw [hterm0, zero_add]
        let row : Fin (d - 1) := ⟨i.val - 1, by omega⟩
        let col : Fin (d - 1) := ⟨j.val - 1, by omega⟩
        have hrc : row ≠ col := by
          intro h; apply hij; apply Fin.ext; have := congr_arg Fin.val h; dsimp [row, col] at this; omega
        let e : Fin (d - 1) ≃ {k : Fin d // k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d)} :=
          { toFun := fun r => ⟨⟨r.val + 1, by omega⟩, by
              rw [Finset.mem_erase]
              exact ⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩⟩
            invFun := fun k => ⟨k.1.val - 1, by
              have hne : k.1.val ≠ 0 := fun h => (Finset.mem_erase.mp k.2).1 (Fin.ext h)
              omega⟩
            left_inv := fun r => by ext; simp
            right_inv := fun k => by
              ext; dsimp
              have hne : k.1.val ≠ 0 := fun h => (Finset.mem_erase.mp k.2).1 (Fin.ext h)
              omega }
        rw [← Finset.sum_coe_sort (Finset.univ.erase (⟨0, by omega⟩ : Fin d)), ← Equiv.sum_comp e]
        have hsum_eq : ∑ r : Fin (d - 1),
            B_of ε i (e r).1 * B_of ε (e r).1 j =
            ∑ r : Fin (d - 1),
              (2 * (x_of ε row : ℂ) * (x_of ε r : ℂ) - (if row = r then 1 else 0)) *
              (2 * (x_of ε r : ℂ) * (x_of ε col : ℂ) - (if r = col then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro r _
          have hr0 : (e r).1.val ≠ 0 := by change r.val + 1 ≠ 0; omega
          have hrv : (⟨(e r).1.val - 1, by have := (e r).1.isLt; omega⟩ : Fin (d - 1)) = r := by
            ext; change (r.val + 1) - 1 = r.val; omega
          simp only [B_of, hi0, hj0, hr0, ↓reduceDIte, hrv, row, col]
        rw [hsum_eq]
        have hunitC : ∑ r : Fin (d - 1), (x_of ε r : ℂ) ^ 2 = 1 := by
          exact_mod_cast hx_unit ε
        have hexp : ∀ r : Fin (d - 1),
            (2 * (x_of ε row : ℂ) * (x_of ε r : ℂ) - (if row = r then 1 else 0)) *
            (2 * (x_of ε r : ℂ) * (x_of ε col : ℂ) - (if r = col then 1 else 0)) =
            4 * (x_of ε row : ℂ) * (x_of ε col : ℂ) * (x_of ε r : ℂ) ^ 2
            - (if r = col then 2 * (x_of ε row : ℂ) * (x_of ε r : ℂ) else 0)
            - (if row = r then 2 * (x_of ε r : ℂ) * (x_of ε col : ℂ) else 0) := by
          intro r
          by_cases h1 : row = r <;> by_cases h2 : r = col
          · exfalso; exact hrc (h1.trans h2)
          · subst h1; simp [h2]; ring
          · subst h2; simp [h1]; ring
          · simp [h1, h2]; ring
        simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hunitC]
        have hs1 : ∑ r : Fin (d - 1), (if r = col then 2 * (x_of ε row : ℂ) * (x_of ε r : ℂ) else 0) =
            2 * (x_of ε row : ℂ) * (x_of ε col : ℂ) := by simp
        have hs2 : ∑ r : Fin (d - 1), (if row = r then 2 * (x_of ε r : ℂ) * (x_of ε col : ℂ) else 0) =
            2 * (x_of ε row : ℂ) * (x_of ε col : ℂ) := by simp
        rw [hs1, hs2]
        ring
  have hA_sq_poly_offdiag : ∀ (m i j : Fin d), i ≠ j → (A_poly d m * A_poly d m) i j = 0 := by
    intro m i j hij
    apply poly_eq_zero_of_eval_nat_eq_zero
    intro k
    have hev : ((A_poly d m * A_poly d m) i j).eval (k : ℂ) =
        (((A_poly d m).map (Polynomial.eval (k : ℂ)) *
          (A_poly d m).map (Polynomial.eval (k : ℂ))) i j) := by
      simp only [Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul]
    have hev' : ((A_poly d m * A_poly d m) i j).eval ((k : ℝ) : ℂ) =
        (((A_poly d m).map (Polynomial.eval ((k : ℝ) : ℂ)) *
          (A_poly d m).map (Polynomial.eval ((k : ℝ) : ℂ))) i j) := by
      simpa using hev
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by simp, hev', hA_eval (k : ℝ) m, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hA_sq : (A_of (k : ℝ) m * A_of (k : ℝ) m) i j = 0 := by
      let e : Fin d ≃ Fin d := Equiv.subRight m
      have hshift : ∀ a : Fin d, shiftIdx d m a = e a := fun a => shiftIdx_eq_sub m a
      change ∑ r : Fin d, B_of (k : ℝ) (shiftIdx d m i) (shiftIdx d m r) *
        B_of (k : ℝ) (shiftIdx d m r) (shiftIdx d m j) = 0
      simp_rw [hshift]
      rw [Equiv.sum_comp e (fun r => B_of (k : ℝ) (e i) r * B_of (k : ℝ) r (e j))]
      have hne : e i ≠ e j := e.injective.ne hij
      exact hB_sq_offdiag (k : ℝ) (e i) (e j) hne
    rw [hA_sq, mul_zero, mul_zero]
  let rest_poly (m n : Fin d) : Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
    (A0_mat d m * A2_mat d n + ((2 : ℂ) • A1h_mat d m) * ((2 : ℂ) • A1h_mat d n) +
      A2_mat d m * A0_mat d n).map Polynomial.C +
    (Polynomial.X : Polynomial ℂ) • (((2 : ℂ) • A1h_mat d m) * A2_mat d n +
      A2_mat d m * ((2 : ℂ) • A1h_mat d n)).map Polynomial.C +
    (Polynomial.X : Polynomial ℂ) ^ 2 • (A2_mat d m * A2_mat d n).map Polynomial.C
  let Q_poly (m n : Fin d) (i j : Fin d) : Polynomial ℂ :=
    Polynomial.C ((2 : ℂ) * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n) i j) +
    Polynomial.X * rest_poly m n i j
  have hA_poly_mul_offdiag : ∀ (m n i j : Fin d), i ≠ j →
      (A_poly d m * A_poly d n) i j = Polynomial.X * Q_poly m n i j := by
    intro m n i j hij
    have hexpand : A_poly d m * A_poly d n =
        (A0_mat d m * A0_mat d n).map Polynomial.C +
        (Polynomial.X : Polynomial ℂ) •
          (((2 : ℂ) • (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)).map Polynomial.C +
          (Polynomial.X : Polynomial ℂ) • rest_poly m n) := by
      apply Matrix.ext
      intro a b
      simp only [A_poly, rest_poly, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, map_sum, map_add, map_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    have h0 := congr_fun (congr_fun hexpand i) j
    rw [h0]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      A0_mul_A0_offdiag m n i j hij, map_zero, zero_add, Q_poly, map_mul, map_ofNat]
    try ring
  let N_poly : Matrix (Fin d × Fin d) (Fin d × Fin d) (Polynomial ℂ) := fun p q =>
    if q.1 = q.2 then (A_poly d p.1 * A_poly d p.2) q.1 q.2
    else if p.1 = p.2 then 0
    else Q_poly p.1 p.2 q.1 q.2
  have hN_det0 : (N_poly.det).eval 0 ≠ 0 := by
    have hev : (N_poly.det).eval 0 = (N_poly.map (Polynomial.eval 0)).det :=
      RingHom.map_det (Polynomial.evalRingHom 0) N_poly
    rw [hev]
    let e : {p : Fin d × Fin d // p.1 = p.2} ⊕ {p : Fin d × Fin d // p.1 ≠ p.2} ≃ Fin d × Fin d :=
      Equiv.sumCompl (fun p : Fin d × Fin d => p.1 = p.2)
    have hdet_eq : (N_poly.map (Polynomial.eval 0)).det =
        ((N_poly.map (Polynomial.eval 0)).submatrix e e).det :=
      (Matrix.det_reindex_self e.symm (N_poly.map (Polynomial.eval 0))).symm
    rw [hdet_eq]
    let M0 := (N_poly.map (Polynomial.eval 0)).submatrix e e
    have hzero12 : Matrix.toBlocks₁₂ M0 = 0 := by
      ext ⟨p, hp⟩ ⟨q, hq⟩
      change Polynomial.eval 0 (N_poly p q) = 0
      simp [N_poly, hp, hq]
    have hM0_blocks : M0 = Matrix.fromBlocks (Matrix.toBlocks₁₁ M0) 0 (Matrix.toBlocks₂₁ M0) (Matrix.toBlocks₂₂ M0) := by
      rw [← hzero12]
      exact (Matrix.fromBlocks_toBlocks M0).symm
    change M0.det ≠ 0
    rw [hM0_blocks, Matrix.det_fromBlocks_zero₁₂]
    apply mul_ne_zero
    · let eDiag : Fin d ≃ {p : Fin d × Fin d // p.1 = p.2} :=
        { toFun := fun m => ⟨(m, m), rfl⟩
          invFun := fun p => p.1.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨a, b⟩, h⟩ => by dsimp at h; subst h; rfl }
      have hsub : (Matrix.toBlocks₁₁ M0).submatrix eDiag eDiag =
          Matrix.of (fun m i : Fin d => (A0_mat d m * A0_mat d m) i i) := by
        ext m i
        change Polynomial.eval 0 (N_poly (m, m) (i, i)) = (A0_mat d m * A0_mat d m) i i
        simp only [N_poly, ↓reduceIte]
        have hm0 : (A_poly d m).map (Polynomial.eval 0) = A0_mat d m := by
          ext a b
          simp [A_poly]
        have hev_mul : ((A_poly d m * A_poly d m) i i).eval 0 =
            ((A_poly d m).map (Polynomial.eval 0) * (A_poly d m).map (Polynomial.eval 0)) i i := by
          simp only [Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul]
        rw [hev_mul, hm0]
      rw [← Matrix.det_reindex_self eDiag.symm (Matrix.toBlocks₁₁ M0)]
      change ((Matrix.toBlocks₁₁ M0).submatrix eDiag eDiag).det ≠ 0
      rw [hsub]
      exact det_diagBlock_ne_zero hd
    · intro hdet0
      obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      let Y : Matrix (Fin d) (Fin d) ℂ := fun j i =>
        if h : i = j then 0 else v ⟨(i, j), h⟩
      have hYdiag : ∀ i, Y i i = 0 := fun i => by simp [Y]
      have hYtr : ∀ m n : Fin d, m ≠ n →
          Matrix.trace (Y * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) = 0 := by
        intro m n hmn
        have hrow : ∑ q : {p : Fin d × Fin d // p.1 ≠ p.2},
            (Q_poly m n q.1.1 q.1.2).eval 0 * v q = 0 := by
          have h0 := congr_fun hv_mul ⟨(m, n), hmn⟩
          change ∑ q : {p : Fin d × Fin d // p.1 ≠ p.2},
            Polynomial.eval 0 (N_poly (m, n) q.1) * v q = 0 at h0
          simpa [N_poly, hmn, fun q : {p : Fin d × Fin d // p.1 ≠ p.2} => q.2] using h0
        have hrow2 : (2 : ℂ) * Matrix.trace (Y * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) = 0 := by
          rw [← hrow]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hsum_all : ∑ j : Fin d, ∑ i : Fin d,
              (2 : ℂ) * (Y j i * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n) i j) =
              ∑ q : {p : Fin d × Fin d // p.1 ≠ p.2},
                (Q_poly m n q.1.1 q.1.2).eval 0 * v q := by
            rw [← Fintype.sum_prod_type']
            let P := fun p : Fin d × Fin d => p.1 ≠ p.2
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
            have hzero_diag : ∑ x ∈ Finset.univ.filter (fun p : Fin d × Fin d => ¬P p),
                (2 : ℂ) * (Y x.1 x.2 * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n) x.2 x.1) = 0 := by
              apply Finset.sum_eq_zero
              intro x hx
              have heq : x.1 = x.2 := not_not.mp (Finset.mem_filter.mp hx).2
              rw [heq, hYdiag, zero_mul, mul_zero]
            rw [hzero_diag, add_zero]
            rw [← Finset.sum_coe_sort (Finset.univ.filter P)]
            let eP : {x : Fin d × Fin d // x ∈ Finset.univ.filter P} ≃ {p : Fin d × Fin d // p.1 ≠ p.2} :=
              { toFun := fun x => ⟨(x.1.2, x.1.1), Ne.symm (Finset.mem_filter.mp x.2).2⟩
                invFun := fun p => ⟨(p.1.2, p.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm p.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Equiv.sum_comp eP.symm]
            apply Finset.sum_congr rfl
            intro q _
            dsimp [eP, Y, Q_poly]
            simp only [q.2, ↓reduceDIte, Polynomial.eval_add, Polynomial.eval_C,
              Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero]
            ring
          rw [Finset.sum_comm]
          exact hsum_all
        exact (mul_eq_zero.mp hrow2).resolve_left (by norm_num)
      have hY0 : Y = 0 := hR Y hYdiag hYtr
      apply hv_ne
      ext ⟨⟨i, j⟩, hij⟩
      have := congr_fun (congr_fun hY0 j) i
      simp only [Y, hij, ↓reduceDIte, Matrix.zero_apply] at this
      exact this
  have hN_det_ne : N_poly.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hN_det0
    exact hN_det0 rfl
  obtain ⟨k, hk1, hk_ne⟩ := exists_nat_pos_eval_ne_zero N_poly.det hN_det_ne
  let ε : ℝ := (k : ℝ)
  have hε_ne : (ε : ℂ) ≠ 0 := by
    dsimp [ε]
    exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨x_of ε, hx_unit ε, ?_⟩
  dsimp only
  let sC : ℂ := ((1 + ((d - 2 : ℕ) : ℝ) * ε ^ 2 : ℝ) : ℂ)
  let M_eps : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    fun p q => ((A_poly d p.1 * A_poly d p.2).map (Polynomial.eval (ε : ℂ))) q.1 q.2
  have hM_col : ∀ p q : Fin d × Fin d,
      M_eps p q = (N_poly.map (Polynomial.eval (ε : ℂ))) p q *
        (if q.1 = q.2 then 1 else (ε : ℂ)) := by
    intro p q
    change Polynomial.eval (ε : ℂ) ((A_poly d p.1 * A_poly d p.2) q.1 q.2) =
      Polynomial.eval (ε : ℂ) (N_poly p q) * (if q.1 = q.2 then 1 else (ε : ℂ))
    by_cases hq : q.1 = q.2
    · simp [N_poly, hq]
    · by_cases hp : p.1 = p.2
      · simp only [N_poly, hq, hp, ↓reduceIte, Polynomial.eval_zero, zero_mul]
        rw [hA_sq_poly_offdiag p.2 q.1 q.2 hq, Polynomial.eval_zero]
      · simp only [N_poly, hq, hp, ↓reduceIte]
        rw [hA_poly_mul_offdiag p.1 p.2 q.1 q.2 hq, Polynomial.eval_mul, Polynomial.eval_X, mul_comm]
  have hM_det : M_eps.det ≠ 0 := by
    have hmul : M_eps = N_poly.map (Polynomial.eval (ε : ℂ)) *
        Matrix.diagonal (fun q : Fin d × Fin d => if q.1 = q.2 then (1 : ℂ) else (ε : ℂ)) := by
      ext p q
      rw [Matrix.mul_diagonal, hM_col]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
    apply mul_ne_zero
    · have hevε : (N_poly.map (Polynomial.eval (ε : ℂ))).det = (N_poly.det).eval (ε : ℂ) :=
        (RingHom.map_det (Polynomial.evalRingHom (ε : ℂ)) N_poly).symm
      rw [hevε]
      simpa [ε] using hk_ne
    · apply Finset.prod_ne_zero_iff.mpr
      intro q _
      split_ifs
      · exact one_ne_zero
      · exact hε_ne
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcM : Matrix.vecMul c M_eps = 0 := by
    ext q
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have h1 : ∀ p : Fin d × Fin d, M_eps p q = sC ^ 2 * (A_of ε p.1 * A_of ε p.2) q.1 q.2 := by
      intro p
      simp only [M_eps, Matrix.map_apply]
      have hev_mul : ((A_poly d p.1 * A_poly d p.2) q.1 q.2).eval (ε : ℂ) =
          ((A_poly d p.1).map (Polynomial.eval (ε : ℂ)) * (A_poly d p.2).map (Polynomial.eval (ε : ℂ))) q.1 q.2 := by
        simp only [Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul]
      rw [hev_mul, hA_eval ε p.1, hA_eval ε p.2, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, pow_two]
      dsimp only [sC]
      ring
    simp_rw [h1]
    have hpull : ∑ p : Fin d × Fin d, c p * (sC ^ 2 * (A_of ε p.1 * A_of ε p.2) q.1 q.2) =
        sC ^ 2 * (∑ p : Fin d × Fin d, c p • (A_of ε p.1 * A_of ε p.2)) q.1 q.2 := by
      rw [Matrix.sum_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hpull]
    have hceq : ∑ p : Fin d × Fin d, c p • (A_of ε p.1 * A_of ε p.2) = 0 := by
      exact hc
    rw [hceq, Matrix.zero_apply, mul_zero]
  have hunit : IsUnit M_eps.det := isUnit_iff_ne_zero.mpr hM_det
  have hc0 : c = 0 := by
    have hmul : Matrix.vecMul (Matrix.vecMul c M_eps) M_eps⁻¹ = 0 := by
      rw [hcM, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M_eps hunit, Matrix.vecMul_one] at hmul
    exact hmul
  intro p
  exact congr_fun hc0 p

private lemma fin_val_one {d : ℕ} [NeZero d] (hd : 5 ≤ d) : (1 : Fin d).val = 1 := by
  change 1 % d = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_two {d : ℕ} [NeZero d] (hd : 5 ≤ d) : (2 : Fin d).val = 2 := by
  change 2 % d = 2
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_two_eq {d : ℕ} [NeZero d] (hd : 5 ≤ d) : (2 : Fin d) = 1 + 1 := by
  ext
  rw [Fin.val_add, fin_val_one hd, fin_val_two hd, Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_neg_one {d : ℕ} [NeZero d] (hd : 5 ≤ d) : (-1 : Fin d).val = d - 1 := by
  have h10 : (1 : Fin d) ≠ 0 := by
    intro h; have := congr_arg Fin.val h; rw [fin_val_one hd] at this; exact Nat.one_ne_zero (by simpa using this)
  rw [Fin.val_neg, if_neg h10, fin_val_one hd]

private lemma fin_val_neg_two {d : ℕ} [NeZero d] (hd : 5 ≤ d) : (-2 : Fin d).val = d - 2 := by
  have h20 : (2 : Fin d) ≠ 0 := by
    intro h; have := congr_arg Fin.val h; rw [fin_val_two hd] at this; exact (show (2 : ℕ) ≠ 0 by omega) (by simpa using this)
  rw [Fin.val_neg, if_neg h20, fin_val_two hd]

private lemma fin_ne_add_one {d : ℕ} [NeZero d] (hd : 5 ≤ d) (m : Fin d) : m ≠ m + 1 := by
  intro h
  have h01 : (0 : Fin d) = 1 := by
    have := congr_arg (· - m) h
    simpa using this
  have hv := congr_arg Fin.val h01
  change 0 = 1 % d at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma A0_mat_diag_val {d : ℕ} [NeZero d] (hd : 5 ≤ d) (m i : Fin d) :
    A0_mat d m i i =
      -1 + (if i = m then (-(1 : ℂ) / ((d - 1 : ℕ) : ℂ) + 1) else 0) +
        (if i = m + 1 then 2 else 0) := by
  simp only [A0_mat, B0_mat, ↓reduceIte, shiftIdx_eq_sub]
  have h0 : (i - m).val = 0 ↔ i = m := by
    constructor
    · intro h; exact sub_eq_zero.mp (Fin.ext h)
    · intro h; subst h; simp
  have h1 : (i - m).val = 1 ↔ i = m + 1 := by
    constructor
    · intro h
      have h1' : i - m = 1 := Fin.ext (by
        rw [h]
        have : (1 : Fin d).val = 1 % d := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)])
      exact eq_add_of_sub_eq' h1'
    · intro h
      subst h
      rw [add_sub_cancel_left]
      have : (1 : Fin d).val = 1 % d := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have h01 : ¬(i = m ∧ i = m + 1) := by
    rintro ⟨rfl, h⟩
    exact fin_ne_add_one hd i h
  by_cases him : i = m
  · have him1 : i ≠ m + 1 := fun h => h01 ⟨him, h⟩
    rw [if_pos (h0.mpr him), if_pos him, if_neg him1]
    ring
  · by_cases him1 : i = m + 1
    · rw [if_neg (mt h0.mp him), if_pos (h1.mpr him1), if_neg him, if_pos him1]
      ring
    · rw [if_neg (mt h0.mp him), if_neg (mt h1.mp him1), if_neg him, if_neg him1]
      ring

private lemma A1h_mat_iff {d : ℕ} [NeZero d] (hd : 5 ≤ d) (m i j : Fin d) :
    A1h_mat d m i j =
      if (i = m + 1 ∧ j ≠ m ∧ j ≠ m + 1) ∨ (j = m + 1 ∧ i ≠ m ∧ i ≠ m + 1) then 1 else 0 := by
  simp only [A1h_mat, B1h_mat, shiftIdx_eq_sub]
  have h0 : ∀ a : Fin d, (a - m).val = 0 ↔ a = m := fun a => by
    constructor
    · intro h; exact sub_eq_zero.mp (Fin.ext h)
    · intro h; subst h; simp
  have h1 : ∀ a : Fin d, (a - m).val = 1 ↔ a = m + 1 := fun a => by
    constructor
    · intro h
      have h1' : a - m = 1 := Fin.ext (by
        rw [h]
        have : (1 : Fin d).val = 1 % d := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)])
      exact eq_add_of_sub_eq' h1'
    · intro h
      subst h
      rw [add_sub_cancel_left]
      have : (1 : Fin d).val = 1 % d := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have h2 : ∀ a : Fin d, 2 ≤ (a - m).val ↔ a ≠ m ∧ a ≠ m + 1 := fun a => by
    constructor
    · intro h
      exact ⟨mt (h0 a).mpr (by omega), mt (h1 a).mpr (by omega)⟩
    · rintro ⟨ha0, ha1⟩
      have hv0 : (a - m).val ≠ 0 := mt (h0 a).mp ha0
      have hv1 : (a - m).val ≠ 1 := mt (h1 a).mp ha1
      omega
  have heqv : ((i - m).val = 1 ∧ 2 ≤ (j - m).val ∨ (j - m).val = 1 ∧ 2 ≤ (i - m).val) ↔
      (i = m + 1 ∧ j ≠ m ∧ j ≠ m + 1) ∨ (j = m + 1 ∧ i ≠ m ∧ i ≠ m + 1) := by
    simp only [h1, h2]
  rw [if_congr heqv rfl rfl]

private lemma A0_mat_symm {d : ℕ} (m : Fin d) : (A0_mat d m).transpose = A0_mat d m := by
  ext i j
  simp only [Matrix.transpose_apply, A0_mat, B0_mat]
  by_cases h : shiftIdx d m j = shiftIdx d m i
  · rw [h]
  · have h' : shiftIdx d m i ≠ shiftIdx d m j := fun heq => h heq.symm
    simp [h, h']

private lemma A1h_mat_symm {d : ℕ} (m : Fin d) : (A1h_mat d m).transpose = A1h_mat d m := by
  ext i j
  simp only [Matrix.transpose_apply, A1h_mat, B1h_mat]
  rw [if_congr or_comm rfl rfl]

private lemma trace_Y_transpose {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℂ) (m n : Fin d) :
    Matrix.trace (Y.transpose * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) =
    Matrix.trace (Y * (A0_mat d n * A1h_mat d m + A1h_mat d n * A0_mat d m)) := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.trace_mul_comm]
  simp only [A0_mat_symm, A1h_mat_symm, add_comm]

private lemma trace_formula_one {d : ℕ} [NeZero d] (hd : 5 ≤ d)
    (Y : Matrix (Fin d) (Fin d) ℂ) (hdiag : ∀ i, Y i i = 0) (m n : Fin d) :
    let β : ℂ := -(1 : ℂ) / ((d - 1 : ℕ) : ℂ) + 1
    let r : Fin d → ℂ := fun a => ∑ j : Fin d, Y a j
    let c : Fin d → ℂ := fun a => ∑ i : Fin d, Y i a
    Matrix.trace (Y * (A0_mat d m * A1h_mat d n)) =
      A0_mat d m (n + 1) (n + 1) * (c (n + 1) - Y n (n + 1))
      - (r (n + 1) - Y (n + 1) n)
      + (if m ≠ n ∧ m ≠ n + 1 then β * Y (n + 1) m else 0)
      + (if m + 1 ≠ n ∧ m + 1 ≠ n + 1 then 2 * Y (n + 1) (m + 1) else 0) := by
  intro β r c
  have htr : Matrix.trace (Y * (A0_mat d m * A1h_mat d n)) =
      ∑ j : Fin d, ∑ i : Fin d, Y j i * A0_mat d m i i * A1h_mat d n i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · ring
    · intro k _ hki
      rw [A0_mat_diag m k i hki, zero_mul, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [htr]
  have hn01 : n ≠ n + 1 := fin_ne_add_one hd n
  have hsplit : ∀ j i : Fin d,
      Y j i * A0_mat d m i i * A1h_mat d n i j =
      (if i = n + 1 ∧ j ≠ n ∧ j ≠ n + 1 then Y j i * A0_mat d m i i else 0) +
      (if j = n + 1 ∧ i ≠ n ∧ i ≠ n + 1 then Y j i * A0_mat d m i i else 0) := by
    intro j i
    rw [A1h_mat_iff hd n i j]
    by_cases h1 : i = n + 1 ∧ j ≠ n ∧ j ≠ n + 1
    · have h2 : ¬(j = n + 1 ∧ i ≠ n ∧ i ≠ n + 1) := by rintro ⟨_, _, hi⟩; exact hi h1.1
      simp [h1, h2]
    · by_cases h2 : j = n + 1 ∧ i ≠ n ∧ i ≠ n + 1
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hS1 : ∑ j : Fin d, ∑ i : Fin d,
      (if i = n + 1 ∧ j ≠ n ∧ j ≠ n + 1 then Y j i * A0_mat d m i i else 0) =
      A0_mat d m (n + 1) (n + 1) * (c (n + 1) - Y n (n + 1)) := by
    have hinner : ∀ j : Fin d,
        ∑ i : Fin d, (if i = n + 1 ∧ j ≠ n ∧ j ≠ n + 1 then Y j i * A0_mat d m i i else 0) =
        if j ≠ n ∧ j ≠ n + 1 then Y j (n + 1) * A0_mat d m (n + 1) (n + 1) else 0 := by
      intro j
      rw [Finset.sum_eq_single (n + 1)]
      · by_cases h : j ≠ n ∧ j ≠ n + 1 <;> simp [h]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hc_split : c (n + 1) = Y n (n + 1) + Y (n + 1) (n + 1) +
        ∑ j : Fin d, (if j ≠ n ∧ j ≠ n + 1 then Y j (n + 1) else 0) := by
      dsimp [c]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
      have hmem : n + 1 ∈ (Finset.univ : Finset (Fin d)).erase n :=
        Finset.mem_erase.mpr ⟨hn01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      rw [← add_assoc]
      congr 1
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp [and_comm]
    rw [hdiag (n + 1), add_zero] at hc_split
    have hsub : c (n + 1) - Y n (n + 1) =
        ∑ j : Fin d, (if j ≠ n ∧ j ≠ n + 1 then Y j (n + 1) else 0) := by
      linear_combination hc_split
    rw [hsub, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hS2 : ∑ j : Fin d, ∑ i : Fin d,
      (if j = n + 1 ∧ i ≠ n ∧ i ≠ n + 1 then Y j i * A0_mat d m i i else 0) =
      -(r (n + 1) - Y (n + 1) n)
      + (if m ≠ n ∧ m ≠ n + 1 then β * Y (n + 1) m else 0)
      + (if m + 1 ≠ n ∧ m + 1 ≠ n + 1 then 2 * Y (n + 1) (m + 1) else 0) := by
    rw [Finset.sum_eq_single (n + 1)]
    · have hterm : ∀ i : Fin d,
          (if n + 1 = n + 1 ∧ i ≠ n ∧ i ≠ n + 1 then Y (n + 1) i * A0_mat d m i i else 0) =
          -(if i ≠ n ∧ i ≠ n + 1 then Y (n + 1) i else 0)
          + (if i = m ∧ i ≠ n ∧ i ≠ n + 1 then β * Y (n + 1) i else 0)
          + (if i = m + 1 ∧ i ≠ n ∧ i ≠ n + 1 then 2 * Y (n + 1) i else 0) := by
        intro i
        rw [A0_mat_diag_val hd m i]
        by_cases h1 : i ≠ n ∧ i ≠ n + 1
        · by_cases h2 : i = m <;> by_cases h3 : i = m + 1
          · exfalso; exact fin_ne_add_one hd m (h2.symm.trans h3)
          · rw [if_pos ⟨rfl, h1⟩, if_pos h2, if_neg h3, if_pos h1, if_pos ⟨h2, h1⟩,
              if_neg (fun h => h3 h.1)]; dsimp [β]; ring
          · rw [if_pos ⟨rfl, h1⟩, if_neg h2, if_pos h3, if_pos h1,
              if_neg (fun h => h2 h.1), if_pos ⟨h3, h1⟩]; ring
          · rw [if_pos ⟨rfl, h1⟩, if_neg h2, if_neg h3, if_pos h1,
              if_neg (fun h => h2 h.1), if_neg (fun h => h3 h.1)]; ring
        · rw [if_neg (fun h => h1 h.2), if_neg h1, if_neg (fun h => h1 h.2),
            if_neg (fun h => h1 h.2)]; ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      have hr_split : r (n + 1) - Y (n + 1) n =
          ∑ i : Fin d, (if i ≠ n ∧ i ≠ n + 1 then Y (n + 1) i else 0) := by
        have htot : r (n + 1) = Y (n + 1) n + Y (n + 1) (n + 1) +
            ∑ i : Fin d, (if i ≠ n ∧ i ≠ n + 1 then Y (n + 1) i else 0) := by
          dsimp [r]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
          have hmem : n + 1 ∈ (Finset.univ : Finset (Fin d)).erase n :=
            Finset.mem_erase.mpr ⟨hn01.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          rw [← add_assoc]
          congr 1
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext x
          simp [and_comm]
        rw [hdiag (n + 1), add_zero] at htot
        linear_combination htot
      have hm_sum : ∑ i : Fin d, (if i = m ∧ i ≠ n ∧ i ≠ n + 1 then β * Y (n + 1) i else 0) =
          if m ≠ n ∧ m ≠ n + 1 then β * Y (n + 1) m else 0 := by
        rw [Finset.sum_eq_single m]
        · by_cases h : m ≠ n ∧ m ≠ n + 1 <;> simp [h]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hm1_sum : ∑ i : Fin d, (if i = m + 1 ∧ i ≠ n ∧ i ≠ n + 1 then 2 * Y (n + 1) i else 0) =
          if m + 1 ≠ n ∧ m + 1 ≠ n + 1 then 2 * Y (n + 1) (m + 1) else 0 := by
        rw [Finset.sum_eq_single (m + 1)]
        · by_cases h : m + 1 ≠ n ∧ m + 1 ≠ n + 1 <;> simp [h]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hr_split, hm_sum, hm1_sum]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro i _
      simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hS1, hS2]
  ring

private lemma trace_formula_both {d : ℕ} [NeZero d] (hd : 5 ≤ d)
    (Y : Matrix (Fin d) (Fin d) ℂ) (hdiag : ∀ i, Y i i = 0) (m n : Fin d) :
    let β : ℂ := -(1 : ℂ) / ((d - 1 : ℕ) : ℂ) + 1
    let r : Fin d → ℂ := fun a => ∑ j : Fin d, Y a j
    let c : Fin d → ℂ := fun a => ∑ i : Fin d, Y i a
    Matrix.trace (Y * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) =
      A0_mat d m (n + 1) (n + 1) * (c (n + 1) - Y n (n + 1))
      - (r (n + 1) - Y (n + 1) n)
      + (if m ≠ n ∧ m ≠ n + 1 then β * Y (n + 1) m else 0)
      + (if m + 1 ≠ n ∧ m + 1 ≠ n + 1 then 2 * Y (n + 1) (m + 1) else 0)
      + A0_mat d n (m + 1) (m + 1) * (r (m + 1) - Y (m + 1) m)
      - (c (m + 1) - Y m (m + 1))
      + (if n ≠ m ∧ n ≠ m + 1 then β * Y n (m + 1) else 0)
      + (if n + 1 ≠ m ∧ n + 1 ≠ m + 1 then 2 * Y (n + 1) (m + 1) else 0) := by
  intro β r c
  rw [Matrix.mul_add, Matrix.trace_add]
  have h1 := trace_formula_one hd Y hdiag m n
  have h2_tr : Matrix.trace (Y * (A1h_mat d m * A0_mat d n)) =
      Matrix.trace (Y.transpose * (A0_mat d n * A1h_mat d m)) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      A0_mat_symm, A1h_mat_symm, Matrix.trace_mul_comm]
  have h2 := trace_formula_one hd Y.transpose (fun i => hdiag i) n m
  rw [h1, h2_tr, h2]
  simp only [Matrix.transpose_apply]
  ring

private lemma skew_eq_zero {d : ℕ} [NeZero d] (hd : 5 ≤ d)
    (K : Matrix (Fin d) (Fin d) ℂ) (hdiag : ∀ i, K i i = 0)
    (hskew : ∀ i j, K i j = -K j i)
    (htr : ∀ m n : Fin d, m ≠ n →
      Matrix.trace (K * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) = 0) :
    K = 0 := by
  let β_r : ℝ := ((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)
  have hβ_pos : 0 < β_r := by
    dsimp [β_r]
    exact div_pos (by exact_mod_cast (show 0 < d - 2 by omega))
      (by exact_mod_cast (show 0 < d - 1 by omega))
  have hβ_lt1 : β_r < 1 := by
    dsimp [β_r]
    rw [div_lt_one (by exact_mod_cast (show 0 < d - 1 by omega))]
    exact_mod_cast (show d - 2 < d - 1 by omega)
  have hβ_eq : (-(1 : ℂ) / ((d - 1 : ℕ) : ℂ) + 1) = (β_r : ℂ) := by
    dsimp [β_r]
    have hd1 : ((d - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
    have hsub : ((d - 2 : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) - 1 := by
      have : (d - 2) + 1 = d - 1 := by omega
      have hcast : (((d - 2) + 1 : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) := by rw [this]
      push_cast at hcast
      linear_combination hcast
    push_cast
    rw [hsub]
    field_simp [hd1]
    ring
  have hcol : ∀ a : Fin d, ∑ i : Fin d, K i a = -(∑ j : Fin d, K a j) := by
    intro a
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact hskew i a
  -- Non-adjacent equation: 4 * K (b + k) b = -β * (K (b + k) (b - 1) + K (b + k - 1) b)
  have hnonadj : ∀ (b k : Fin d), 2 ≤ k.val → k.val ≤ d - 2 →
      (4 : ℂ) * K (b + k) b = -(β_r : ℂ) * (K (b + k) (b - 1) + K (b + k - 1) b) := by
    intro b k hk2 hkd2
    let m : Fin d := b - 1
    let n : Fin d := b + k - 1
    have hmn : m ≠ n := by
      intro h
      have hk0 : k = 0 := by
        have := congr_arg (· + 1 - b) h
        simpa [m, n] using this.symm
      have := congr_arg Fin.val hk0
      change k.val = 0 at this
      omega
    have hmn1 : m ≠ n + 1 := by
      intro h
      have hk1 : k + 1 = 0 := by
        have := congr_arg (· + 1 - b) h
        simpa [m, n, add_assoc] using this.symm
      have hv := congr_arg Fin.val hk1
      have : (k + 1).val = (k.val + 1) % d := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < d)]
      rw [this, Nat.mod_eq_of_lt (by omega)] at hv
      change k.val + 1 = 0 at hv
      omega
    have hnm1 : n ≠ m + 1 := by
      intro h
      have hk1 : k = 1 := by
        have := congr_arg (· + 1 - b) h
        simpa [m, n] using this
      have hv := congr_arg Fin.val hk1
      change k.val = 1 % d at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hm1n1 : m + 1 ≠ n + 1 := fun h => hmn (add_right_cancel h)
    have hm1n : m + 1 ≠ n := hnm1.symm
    have hn1m : n + 1 ≠ m := hmn1.symm
    have h0 := htr m n hmn
    rw [trace_formula_both hd K hdiag m n] at h0
    have hA1 : A0_mat d m (n + 1) (n + 1) = -1 := by
      rw [A0_mat_diag_val hd m (n + 1)]
      simp [hn1m, hm1n1.symm]
    have hA2 : A0_mat d n (m + 1) (m + 1) = -1 := by
      rw [A0_mat_diag_val hd n (m + 1)]
      simp [hm1n, hm1n1]
    rw [hA1, hA2, hβ_eq, if_pos ⟨hmn, hmn1⟩, if_pos ⟨hm1n, hm1n1⟩, if_pos ⟨hmn.symm, hnm1⟩,
      if_pos ⟨hn1m, hm1n1.symm⟩] at h0
    have hm1_eq : m + 1 = b := by dsimp [m]; abel
    have hn1_eq : n + 1 = b + k := by dsimp [n]; abel
    dsimp only at h0
    rw [hm1_eq, hn1_eq, hcol (b + k), hcol b, hskew n (b + k), hskew m b] at h0
    have hK_eq : K (b + k) m = K (b + k) (b - 1) := rfl
    have hK_eq2 : K n b = K (b + k - 1) b := rfl
    rw [hK_eq, hK_eq2] at h0
    linear_combination h0
  -- Adjacent equation: (2 - β) * K (m + 2) (m + 1) = -β * K (m + 2) m - β * ∑_{2 ≤ k ≤ d - 2} K (m + 1) (m + 1 - k)
  have hadj : ∀ m : Fin d,
      (2 - (β_r : ℂ)) * K (m + 2) (m + 1) =
      -(β_r : ℂ) * K (m + 2) m -
      (β_r : ℂ) * ∑ k ∈ Finset.univ.filter (fun k : Fin d => 2 ≤ k.val ∧ k.val ≤ d - 2),
        K (m + 1) (m + 1 - k) := by
    intro m
    let n : Fin d := m + 1
    have hmn : m ≠ n := fin_ne_add_one hd m
    have hmn1 : m ≠ n + 1 := by
      intro h
      have h02 : (0 : Fin d) = 2 := by
        have := congr_arg (· - m) h
        rw [sub_self] at this
        have h' : n + 1 - m = 2 := by dsimp [n]; rw [fin_two_eq hd]; abel
        rw [h'] at this
        exact this
      have hv := congr_arg Fin.val h02
      change 0 = 2 % d at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hm1n1 : m + 1 ≠ n + 1 := fin_ne_add_one hd (m + 1)
    have h0 := htr m n hmn
    rw [trace_formula_both hd K hdiag m n] at h0
    have hA1 : A0_mat d m (n + 1) (n + 1) = -1 := by
      rw [A0_mat_diag_val hd m (n + 1)]
      simp [hmn1.symm, hm1n1.symm]
    have hA2 : A0_mat d n (m + 1) (m + 1) = -(1 : ℂ) / ((d - 1 : ℕ) : ℂ) := by
      rw [A0_mat_diag_val hd n (m + 1), if_pos (rfl : m + 1 = n), if_neg hm1n1]
      ring
    have hn_eq : n + 1 = m + 2 := by dsimp [n]; rw [add_assoc, ← fin_two_eq hd]
    have h1_not : ¬(m + 1 ≠ n ∧ m + 1 ≠ n + 1) := by intro h; exact h.1 rfl
    have h2_not : ¬(n ≠ m ∧ n ≠ m + 1) := by intro h; exact h.2 rfl
    dsimp only at h0
    rw [hA1, hA2, hβ_eq, if_pos ⟨hmn, hmn1⟩, if_neg h1_not, if_neg h2_not,
      if_pos ⟨hmn1.symm, hm1n1.symm⟩, hn_eq, hcol (m + 2), hcol (m + 1),
      hskew n (m + 2), hskew m (m + 1)] at h0
    -- Rewrite ∑ j, K (m + 1) j using change of variables j = m + 1 - k
    have hr_rew : (∑ j : Fin d, K (m + 1) j) + K m (m + 1) =
        -K (m + 2) (m + 1) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => 2 ≤ k.val ∧ k.val ≤ d - 2),
          K (m + 1) (m + 1 - k) := by
      let e : Fin d ≃ Fin d :=
        { toFun := fun k => m + 1 - k
          invFun := fun j => m + 1 - j
          left_inv := fun k => sub_sub_cancel (m + 1) k
          right_inv := fun j => sub_sub_cancel (m + 1) j }
      rw [← Equiv.sum_comp e (fun j => K (m + 1) j)]
      let P := fun k : Fin d => 2 ≤ k.val ∧ k.val ≤ d - 2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      have hnot : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬P k), K (m + 1) (e k) =
          K (m + 1) (m + 1) + K (m + 1) m + K (m + 1) (m + 2) := by
        have hset : Finset.univ.filter (fun k : Fin d => ¬P k) = {0, 1, -1} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, P]
          have hklt := k.isLt
          have h1v : (1 : Fin d).val = 1 := by
            change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
          have hm1v : (-1 : Fin d).val = d - 1 := fin_val_neg_one hd
          constructor
          · intro h
            by_cases h0 : k.val = 0
            · left; exact Fin.ext h0
            · by_cases h1 : k.val = 1
              · right; left; exact Fin.ext (by rw [h1, h1v])
              · right; right; exact Fin.ext (by rw [hm1v]; omega)
          · rintro (rfl | rfl | rfl)
            · simp
            · rw [h1v]; omega
            · rw [hm1v]; omega
        rw [hset]
        have h01 : (0 : Fin d) ≠ 1 := by
          intro h; have hv := congr_arg Fin.val h; change 0 = 1 % d at hv
          rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        have h0m1 : (0 : Fin d) ≠ -1 := by
          intro h; apply h01; exact (neg_eq_zero.mp h.symm).symm
        have h1m1 : (1 : Fin d) ≠ -1 := by
          intro h
          have h2 : (2 : Fin d) = 0 := by
            rw [fin_two_eq hd]
            calc (1 : Fin d) + 1 = -1 + 1 := by rw [← h]
              _ = 0 := neg_add_cancel 1
          have hv := congr_arg Fin.val h2; change 2 % d = 0 at hv
          rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        rw [Finset.sum_insert (by simp [h01, h0m1]), Finset.sum_insert (by simp [h1m1]),
          Finset.sum_singleton]
        dsimp [e]
        have he1 : m + 1 - 0 = m + 1 := by abel
        have he2 : m + 1 - 1 = m := by abel
        have he3 : m + 1 - (-1) = m + 2 := by rw [sub_neg_eq_add, add_assoc, ← fin_two_eq hd]
        rw [he1, he2, he3]
        ring
      rw [hnot, hdiag (m + 1), zero_add, hskew (m + 1) m, hskew (m + 1) (m + 2)]
      simp only [P, e, Equiv.coe_fn_mk]
      ring
    have ht_eq : -(1 : ℂ) / ((d - 1 : ℕ) : ℂ) = (β_r : ℂ) - 1 := by
      linear_combination hβ_eq
    rw [ht_eq] at h0
    have hKmn : K m (m + 1) = -K (m + 1) m := hskew m (m + 1)
    have hmn_sub : K (m + 2) n = K (m + 2) (m + 1) := rfl
    rw [hmn_sub] at h0
    have h0' : (β_r : ℂ) * K (m + 2) m + (β_r : ℂ) * ((∑ j, K (m + 1) j) + K m (m + 1)) +
        2 * K (m + 2) (m + 1) = 0 := by
      rw [hKmn]
      linear_combination h0
    rw [hr_rew] at h0'
    linear_combination h0'
  -- Now the 5-line l1-norm proof!
  let N : Fin d → ℝ := fun k => ∑ b : Fin d, ‖K (b + k) b‖
  have hN_nonneg : ∀ k, 0 ≤ N k := fun k => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hN_sym : ∀ k : Fin d, N (-k) = N k := by
    intro k
    dsimp [N]
    let e : Fin d ≃ Fin d := Equiv.addRight k
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [e]
    have h1 : b + k + -k = b := by abel
    rw [h1, hskew b (b + k), norm_neg]
  have hN_rec : ∀ k : Fin d, 2 ≤ k.val → k.val ≤ d - 2 →
      4 * N k ≤ β_r * (N (k + 1) + N (k - 1)) := by
    intro k hk2 hkd2
    have hstep : ∀ b : Fin d, 4 * ‖K (b + k) b‖ ≤ β_r * (‖K (b + k) (b - 1)‖ + ‖K (b + k - 1) b‖) := by
      intro b
      have h := congr_arg norm (hnonadj b k hk2 hkd2)
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hβ_pos.le] at h
      calc 4 * ‖K (b + k) b‖ = β_r * ‖K (b + k) (b - 1) + K (b + k - 1) b‖ := h
        _ ≤ β_r * (‖K (b + k) (b - 1)‖ + ‖K (b + k - 1) b‖) := by
            gcongr; exact norm_add_le _ _
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hstep b)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hs1 : ∑ b : Fin d, ‖K (b + k) (b - 1)‖ = N (k + 1) := by
      let e : Fin d ≃ Fin d := Equiv.addRight (1 : Fin d)
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro b _
      dsimp [e]
      have h1 : b + 1 + k = b + (k + 1) := by abel
      have h2 : b + 1 - 1 = b := by abel
      rw [h1, h2]
    have hs2 : ∑ b : Fin d, ‖K (b + k - 1) b‖ = N (k - 1) := by
      apply Finset.sum_congr rfl
      intro b _
      have h1 : b + k - 1 = b + (k - 1) := by abel
      rw [h1]
    rw [hs1, hs2] at hsum
    exact hsum
  let mid : Finset (Fin d) := Finset.univ.filter (fun k : Fin d => 2 ≤ k.val ∧ k.val ≤ d - 2)
  let S_sum : ℝ := ∑ k ∈ mid, N k
  have hS_bound : (4 - 2 * β_r) * S_sum + 2 * β_r * N 2 ≤ 2 * β_r * N 1 := by
    have htot := Finset.sum_le_sum (s := mid) (fun k hk =>
      hN_rec k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at htot
    -- Shift sums ∑_{k ∈ mid} N (k + 1) and ∑_{k ∈ mid} N (k - 1)
    have h2_in : (2 : Fin d) ∈ mid := by
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2v : (2 : Fin d).val = 2 := by change 2 % d = 2; exact Nat.mod_eq_of_lt (by omega)
      rw [h2v]; omega
    have hm2_in : (-2 : Fin d) ∈ mid := by
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2v : (2 : Fin d).val = 2 := by change 2 % d = 2; exact Nat.mod_eq_of_lt (by omega)
      have hm2v : (-2 : Fin d).val = d - 2 := fin_val_neg_two hd
      rw [hm2v]; omega
    have hshift_plus : ∑ k ∈ mid, N (k + 1) = S_sum - N 2 + N (-1) := by
      have himg : mid.image (fun k : Fin d => k + 1) = insert (-1) (mid.erase 2) := by
        ext x
        simp only [Finset.mem_image, mid, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase]
        have h1v : (1 : Fin d).val = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
        have h2v : (2 : Fin d).val = 2 := by change 2 % d = 2; exact Nat.mod_eq_of_lt (by omega)
        have hm1v : (-1 : Fin d).val = d - 1 := fin_val_neg_one hd
        constructor
        · rintro ⟨k, ⟨hk2, hkd2⟩, rfl⟩
          have hkv : (k + 1).val = k.val + 1 := by
            rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
          by_cases htop : k.val = d - 2
          · left; exact Fin.ext (by rw [hkv, hm1v]; omega)
          · right
            refine ⟨fun h => by have := congr_arg Fin.val h; rw [hkv, h2v] at this; omega,
              by rw [hkv]; omega, by rw [hkv]; omega⟩
        · rintro (rfl | ⟨hne2, hx2, hxd2⟩)
          · refine ⟨-2, ?_, by rw [fin_two_eq hd]; abel⟩
            have hm2v : (-2 : Fin d).val = d - 2 := fin_val_neg_two hd
            rw [hm2v]; omega
          · refine ⟨x - 1, ?_, by abel⟩
            have hx3 : 3 ≤ x.val := by
              have : x.val ≠ 2 := fun h => hne2 (Fin.ext (by rw [h, h2v]))
              omega
            have hxv : (x - 1).val = x.val - 1 := by
              have hxlt := x.isLt
              rw [Fin.val_sub, h1v]
              have : d - 1 + x.val = d + (x.val - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have hx3 : 3 ≤ x.val := by
              have : x.val ≠ 2 := fun h => hne2 (Fin.ext (by rw [h, h2v]))
              omega
            rw [hxv]; omega
      rw [← Finset.sum_image (f := N) (g := fun k : Fin d => k + 1)
        (fun a _ b _ h => add_right_cancel h), himg]
      have hnotmem : (-1 : Fin d) ∉ mid.erase 2 := by
        simp only [Finset.mem_erase, mid, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1v : (1 : Fin d).val = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
        have hm1v : (-1 : Fin d).val = d - 1 := fin_val_neg_one hd
        rw [hm1v]; omega
      rw [Finset.sum_insert hnotmem, Finset.sum_erase_eq_sub h2_in]
      ring
    have hshift_minus : ∑ k ∈ mid, N (k - 1) = S_sum - N (-2) + N 1 := by
      have himg : mid.image (fun k : Fin d => k - 1) = insert 1 (mid.erase (-2)) := by
        ext x
        simp only [Finset.mem_image, mid, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase]
        have h1v : (1 : Fin d).val = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
        have h2v : (2 : Fin d).val = 2 := by change 2 % d = 2; exact Nat.mod_eq_of_lt (by omega)
        have hm2v : (-2 : Fin d).val = d - 2 := fin_val_neg_two hd
        constructor
        · rintro ⟨k, ⟨hk2, hkd2⟩, rfl⟩
          have hkv : (k - 1).val = k.val - 1 := by
            have hklt := k.isLt
            rw [Fin.val_sub, h1v]
            have : d - 1 + k.val = d + (k.val - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          by_cases hbot : k.val = 2
          · left; exact Fin.ext (by rw [hkv, h1v]; omega)
          · right
            refine ⟨fun h => by have := congr_arg Fin.val h; rw [hkv, hm2v] at this; omega,
              by rw [hkv]; omega, by rw [hkv]; omega⟩
        · rintro (rfl | ⟨hne, hx2, hxd2⟩)
          · refine ⟨2, ?_, by rw [fin_two_eq hd]; abel⟩
            rw [h2v]; omega
          · refine ⟨x + 1, ?_, by abel⟩
            have hxv : (x + 1).val = x.val + 1 := by
              rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
            have hxlt2 : x.val ≤ d - 3 := by
              have : x.val ≠ d - 2 := fun h => hne (Fin.ext (by rw [h, hm2v]))
              omega
            rw [hxv]; omega
      rw [← Finset.sum_image (f := N) (g := fun k : Fin d => k - 1)
        (fun a _ b _ h => sub_left_injective h), himg]
      have hnotmem : (1 : Fin d) ∉ mid.erase (-2) := by
        simp only [Finset.mem_erase, mid, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1v : (1 : Fin d).val = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h1v]; omega
      rw [Finset.sum_insert hnotmem, Finset.sum_erase_eq_sub hm2_in]
      ring
    rw [hshift_plus, hshift_minus, hN_sym 1, hN_sym 2] at htot
    linarith
  -- Adjacent l1 bound: (2 - β) * N 1 ≤ β * (N 2 + S_sum)
  have hN1_bound : (2 - β_r) * N 1 ≤ β_r * (N 2 + S_sum) := by
    have hstep : ∀ m : Fin d,
        (2 - β_r) * ‖K (m + 2) (m + 1)‖ ≤
        β_r * ‖K (m + 2) m‖ + β_r * ∑ k ∈ mid, ‖K (m + 1) (m + 1 - k)‖ := by
      intro m
      have h := congr_arg norm (hadj m)
      have h2b : (2 : ℂ) - (β_r : ℂ) = ((2 - β_r : ℝ) : ℂ) := by push_cast; ring
      rw [h2b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
      have hrhs : ‖-(β_r : ℂ) * K (m + 2) m - (β_r : ℂ) * ∑ k ∈ mid, K (m + 1) (m + 1 - k)‖ ≤
          β_r * ‖K (m + 2) m‖ + β_r * ∑ k ∈ mid, ‖K (m + 1) (m + 1 - k)‖ := by
        calc ‖-(β_r : ℂ) * K (m + 2) m - (β_r : ℂ) * ∑ k ∈ mid, K (m + 1) (m + 1 - k)‖
            ≤ ‖-(β_r : ℂ) * K (m + 2) m‖ + ‖(β_r : ℂ) * ∑ k ∈ mid, K (m + 1) (m + 1 - k)‖ :=
              norm_sub_le _ _
          _ = β_r * ‖K (m + 2) m‖ + β_r * ‖∑ k ∈ mid, K (m + 1) (m + 1 - k)‖ := by
              simp [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le]
          _ ≤ β_r * ‖K (m + 2) m‖ + β_r * ∑ k ∈ mid, ‖K (m + 1) (m + 1 - k)‖ := by
              gcongr; exact norm_sum_le _ _
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hstep m)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hs1 : ∑ m : Fin d, ‖K (m + 2) (m + 1)‖ = N 1 := by
      let e : Fin d ≃ Fin d := Equiv.addRight (-1 : Fin d)
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro b _
      dsimp [e]
      have h1 : b + -1 + 2 = b + 1 := by rw [fin_two_eq hd]; abel
      have h2 : b + -1 + 1 = b := by abel
      rw [h1, h2]
    have hs2 : ∑ m : Fin d, ‖K (m + 2) m‖ = N 2 := rfl
    have hs3 : ∑ m : Fin d, ∑ k ∈ mid, ‖K (m + 1) (m + 1 - k)‖ = S_sum := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      let e : Fin d ≃ Fin d := Equiv.addRight (k - 1)
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro b _
      dsimp [e]
      have h1 : b + (k - 1) + 1 = b + k := by abel
      rw [h1, add_sub_cancel_right]
    rw [hs1, hs2, hs3] at hsum
    linarith
  have hS_nonneg : 0 ≤ S_sum := Finset.sum_nonneg (fun k _ => hN_nonneg k)
  have hN1_zero : N 1 = 0 := by nlinarith [hN_nonneg 1, hN_nonneg 2]
  have hS_zero : S_sum = 0 := by nlinarith [hN_nonneg 1, hN_nonneg 2]
  -- Deduce K = 0
  ext a b
  simp only [Matrix.zero_apply]
  by_cases hab : a = b
  · subst hab; exact hdiag a
  · let k : Fin d := a - b
    have hk0 : k ≠ 0 := sub_ne_zero.mpr hab
    have hNk : N k = 0 := by
      have hklt := k.isLt
      have hkpos : 1 ≤ k.val := by
        have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        omega
      by_cases hk1 : k.val = 1
      · have : k = 1 := Fin.ext (by rw [hk1]; change 1 = 1 % d; rw [Nat.mod_eq_of_lt (by omega)])
        rw [this, hN1_zero]
      · by_cases hkd1 : k.val = d - 1
        · have : k = -1 := Fin.ext (by rw [hkd1, fin_val_neg_one hd])
          rw [this, hN_sym 1, hN1_zero]
        · have hkmid : k ∈ mid := by
            simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hN_nonneg x)).mp hS_zero k hkmid
    have hnorm0 : ‖K (b + k) b‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => norm_nonneg _)).mp hNk b (Finset.mem_univ b)
    have hbk : b + k = a := by dsimp [k]; abel
    rw [hbk] at hnorm0
    exact norm_eq_zero.mp hnorm0

private lemma ge8_core_ineq (d : ℝ) (hd : 8 ≤ d) :
    let β_r : ℝ := (d - 2) / (d - 1)
    let c_a : ℝ := d * (3 * d - 4) / (2 * (d - 1) ^ 2)
    let c_am1 : ℝ := -((d - 2) ^ 2) / (2 * (d - 1) ^ 2)
    (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) * (2 + c_a - c_am1) <
      (2 * d - 10 - β_r + c_a - (β_r - c_am1)) * (2 - β_r ^ 2 / (4 - β_r)) := by
  intro β_r c_a c_am1
  have hd1_pos : 0 < d - 1 := by linarith
  have hd1_ne : d - 1 ≠ 0 := hd1_pos.ne'
  have h3d2_pos : 0 < 3 * d - 2 := by linarith
  have h3d2_ne : 3 * d - 2 ≠ 0 := h3d2_pos.ne'
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hA : (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) * ((d - 1) * (3 * d - 2) * d) =
      2 * (d - 2) * (d - 1) * (3 * d - 2) + (d - 2) ^ 2 * d := by
    dsimp only [β_r]
    have h4b : 4 - (d - 2) / (d - 1) = (3 * d - 2) / (d - 1) := by field_simp [hd1_ne]; ring
    have h2b : 2 - (d - 2) / (d - 1) = d / (d - 1) := by field_simp [hd1_ne]; ring
    rw [h4b, h2b, div_div_div_cancel_right₀ hd1_ne, div_div_div_cancel_right₀ hd1_ne, add_mul]
    have t1 : 2 * ((d - 2) / d) * ((d - 1) * (3 * d - 2) * d) = 2 * (d - 2) * (d - 1) * (3 * d - 2) := by
      calc _ = 2 * ((d - 2) / d * d) * (d - 1) * (3 * d - 2) := by ring
        _ = 2 * (d - 2) * (d - 1) * (3 * d - 2) := by rw [div_mul_cancel₀ _ hd_ne]
    have t2 : (d - 2) / (d - 1) * ((d - 2) / (3 * d - 2)) * ((d - 1) * (3 * d - 2) * d) = (d - 2) ^ 2 * d := by
      calc _ = ((d - 2) / (d - 1) * (d - 1)) * ((d - 2) / (3 * d - 2) * (3 * d - 2)) * d := by ring
        _ = (d - 2) * (d - 2) * d := by rw [div_mul_cancel₀ _ hd1_ne, div_mul_cancel₀ _ h3d2_ne]
        _ = (d - 2) ^ 2 * d := by ring
    rw [t1, t2]
  have hB : (2 + c_a - c_am1) * (2 * (d - 1) ^ 2) =
      4 * (d - 1) ^ 2 + d * (3 * d - 4) + (d - 2) ^ 2 := by
    dsimp only [c_a, c_am1]; field_simp [hd1_ne]; ring
  have hC : (2 * d - 10 - β_r + c_a - (β_r - c_am1)) * (2 * (d - 1) ^ 2) =
      2 * (2 * d - 10) * (d - 1) ^ 2 - 4 * (d - 2) * (d - 1) + d * (3 * d - 4) - (d - 2) ^ 2 := by
    dsimp only [β_r, c_a, c_am1]; field_simp [hd1_ne]; ring
  have hD : (2 - β_r ^ 2 / (4 - β_r)) * ((d - 1) * (3 * d - 2) * d) =
      (2 * (d - 1) * (3 * d - 2) - (d - 2) ^ 2) * d := by
    dsimp only [β_r]
    have h4b : 4 - (d - 2) / (d - 1) = (3 * d - 2) / (d - 1) := by field_simp [hd1_ne]; ring
    rw [h4b, sub_mul]
    have t1 : ((d - 2) / (d - 1)) ^ 2 / ((3 * d - 2) / (d - 1)) * ((d - 1) * (3 * d - 2) * d) = (d - 2) ^ 2 * d := by
      calc _ = ((d - 2) / (d - 1)) ^ 2 * ((d - 1) / (3 * d - 2)) * ((d - 1) * (3 * d - 2) * d) := by
              rw [div_div_eq_mul_div, mul_div_assoc]
        _ = ((d - 2) / (d - 1) * (d - 1)) ^ 2 * ((3 * d - 2) / (3 * d - 2)) * d := by ring
        _ = (d - 2) ^ 2 * d := by rw [div_mul_cancel₀ _ hd1_ne, div_self h3d2_ne, mul_one]
    rw [t1]; ring
  have hden_pos : 0 < ((d - 1) * (3 * d - 2) * d) * (2 * (d - 1) ^ 2) := by positivity
  suffices hmul :
      ((2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) * (2 + c_a - c_am1)) *
        (((d - 1) * (3 * d - 2) * d) * (2 * (d - 1) ^ 2)) <
      ((2 * d - 10 - β_r + c_a - (β_r - c_am1)) * (2 - β_r ^ 2 / (4 - β_r))) *
        (((d - 1) * (3 * d - 2) * d) * (2 * (d - 1) ^ 2)) from
    lt_of_mul_lt_mul_right hmul hden_pos.le
  have hLHS :
      ((2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) * (2 + c_a - c_am1)) *
        (((d - 1) * (3 * d - 2) * d) * (2 * (d - 1) ^ 2)) =
      (2 * (d - 2) * (d - 1) * (3 * d - 2) + (d - 2) ^ 2 * d) *
        (4 * (d - 1) ^ 2 + d * (3 * d - 4) + (d - 2) ^ 2) := by
    calc _ = ((2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) * ((d - 1) * (3 * d - 2) * d)) *
            ((2 + c_a - c_am1) * (2 * (d - 1) ^ 2)) := by ring
      _ = _ := by rw [hA, hB]
  have hRHS :
      ((2 * d - 10 - β_r + c_a - (β_r - c_am1)) * (2 - β_r ^ 2 / (4 - β_r))) *
        (((d - 1) * (3 * d - 2) * d) * (2 * (d - 1) ^ 2)) =
      (2 * (2 * d - 10) * (d - 1) ^ 2 - 4 * (d - 2) * (d - 1) + d * (3 * d - 4) - (d - 2) ^ 2) *
        ((2 * (d - 1) * (3 * d - 2) - (d - 2) ^ 2) * d) := by
    calc _ = ((2 * d - 10 - β_r + c_a - (β_r - c_am1)) * (2 * (d - 1) ^ 2)) *
            ((2 - β_r ^ 2 / (4 - β_r)) * ((d - 1) * (3 * d - 2) * d)) := by ring
      _ = _ := by rw [hC, hD]
  rw [hLHS, hRHS, ← sub_pos]
  have hpoly :
      (2 * (2 * d - 10) * (d - 1) ^ 2 - 4 * (d - 2) * (d - 1) + d * (3 * d - 4) - (d - 2) ^ 2) *
          ((2 * (d - 1) * (3 * d - 2) - (d - 2) ^ 2) * d) -
        (2 * (d - 2) * (d - 1) * (3 * d - 2) + (d - 2) ^ 2 * d) *
          (4 * (d - 1) ^ 2 + d * (3 * d - 4) + (d - 2) ^ 2) =
      2 * (10 * (d - 8) ^ 6 + 365 * (d - 8) ^ 5 + 5390 * (d - 8) ^ 4 + 40684 * (d - 8) ^ 3 +
        161512 * (d - 8) ^ 2 + 302288 * (d - 8) + 173216) := by ring
  rw [hpoly]
  have h8 : 0 ≤ d - 8 := by linarith
  positivity

private lemma ge7_d7_ineq (x y : ℝ) (hx1 : x ≤ 1) (hxy : x ^ 2 + y ^ 2 = 1) :
    ((119 / 72 : ℝ) + 119 / 72 * x) ^ 2 + (-(169 / 72 : ℝ) * y) ^ 2 <
      (347 / 72 - 85 / 72 * x) ^ 2 := by
  have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
  have hdiff :
      (347 / 72 - 85 / 72 * x) ^ 2 -
        (((119 / 72 : ℝ) + 119 / 72 * x) ^ 2 + (-(169 / 72 : ℝ) * y) ^ 2) =
      (21625 * (1 - x) ^ 2 + 44062 * (1 - x) + 12000) / 5184 := by
    have h1 : (-(169 / 72 : ℝ) * y) ^ 2 = (169 / 72) ^ 2 * y ^ 2 := by ring
    rw [h1, hy2]; ring
  have h1mx : 0 ≤ 1 - x := by linarith
  have hpos : 0 < (21625 * (1 - x) ^ 2 + 44062 * (1 - x) + 12000) / 5184 := by positivity
  linarith


private lemma ge8_branch_contra (d : ℕ) (hd8 : 8 ≤ d) (z : ℂ) (isZeroMode : Bool)
    (hz_norm : ‖z‖ = 1) (hz_inv_re : (z⁻¹).re = z.re) (hz_re_hi : z.re ≤ 1)
    (hmain_le :
      let β_r : ℝ := ((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)
      let c_a : ℝ := (d : ℝ) * (3 * (d : ℝ) - 4) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)
      let c_am1 : ℝ := -(((d - 2 : ℕ) : ℝ) ^ 2) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)
      let e1_u : ℂ := ((2 * (d : ℂ) - 10 - (β_r : ℂ)) - (2 + (β_r : ℂ)) * z) +
        (if isZeroMode then 2 * (d : ℂ) else 0)
      let e2_u : ℂ := 2 * z⁻¹ + (c_a : ℂ) + (c_am1 : ℂ) * z
      (e1_u + e2_u).re ≤
        (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) *
        (‖e2_u‖ / (2 - β_r ^ 2 / (4 - β_r)))) :
    False := by
  let β_r : ℝ := ((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)
  let c_a : ℝ := (d : ℝ) * (3 * (d : ℝ) - 4) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)
  let c_am1 : ℝ := -(((d - 2 : ℕ) : ℝ) ^ 2) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)
  let e1_u : ℂ := ((2 * (d : ℂ) - 10 - (β_r : ℂ)) - (2 + (β_r : ℂ)) * z) +
    (if isZeroMode then 2 * (d : ℂ) else 0)
  let e2_u : ℂ := 2 * z⁻¹ + (c_a : ℂ) + (c_am1 : ℂ) * z
  have hmain_le' : (e1_u + e2_u).re ≤
      (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) *
      (‖e2_u‖ / (2 - β_r ^ 2 / (4 - β_r))) := hmain_le
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd8
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hβ_pos : 0 < β_r := div_pos (by exact_mod_cast (show 0 < d - 2 by omega)) hd1_pos
  have hβ_lt1 : β_r < 1 := by
    dsimp [β_r]; rw [div_lt_one hd1_pos]; exact_mod_cast (show d - 2 < d - 1 by omega)
  have h4b_pos : 0 < 4 - β_r := by linarith
  have h2b_pos : 0 < 2 - β_r := by linarith
  have h2m_pos : 0 < 2 - β_r ^ 2 / (4 - β_r) := by
    have : β_r ^ 2 / (4 - β_r) < 1 := by rw [div_lt_one h4b_pos]; nlinarith
    linarith
  have hcoef_pos : 0 ≤ 2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r)) := by positivity
  have hd1_r : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have : (d - 1) + 1 = d := by omega
    have hcast : (((d - 1) + 1 : ℕ) : ℝ) = (d : ℝ) := by rw [this]
    push_cast at hcast; linarith
  have hd2_r : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    have : (d - 2) + 2 = d := by omega
    have hcast : (((d - 2) + 2 : ℕ) : ℝ) = (d : ℝ) := by rw [this]
    push_cast at hcast; linarith
  have hca_pos : 0 < c_a := by
    dsimp [c_a]; have : (0 : ℝ) < (d : ℝ) := by linarith
    have : (0 : ℝ) < 3 * (d : ℝ) - 4 := by linarith
    positivity
  have hcam1_neg : c_am1 < 0 := by
    dsimp [c_am1]
    have hnum : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 2 by omega)
      positivity
    have hden : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  have hsum_re : (e1_u + e2_u).re =
      (2 * (d : ℝ) - 10 - β_r + c_a) + (-β_r + c_am1) * z.re +
      (if isZeroMode then 2 * (d : ℝ) else 0) := by
    dsimp only [e1_u, e2_u]
    cases isZeroMode <;> simp [hz_inv_re] <;> ring
  have hif_nonneg : 0 ≤ (if isZeroMode then 2 * (d : ℝ) else 0) := by
    cases isZeroMode <;> simp
  have hre_lb : 2 * (d : ℝ) - 10 - β_r + c_a - (β_r - c_am1) ≤ (e1_u + e2_u).re := by
    rw [hsum_re]
    have hneg_coef : -β_r + c_am1 < 0 := by linarith
    have hmul : (-β_r + c_am1) * 1 ≤ (-β_r + c_am1) * z.re :=
      mul_le_mul_of_nonpos_left hz_re_hi hneg_coef.le
    linarith
  have he2_ub : ‖e2_u‖ ≤ 2 + c_a - c_am1 := by
    have h1 : ‖(2 : ℂ) * z⁻¹‖ = 2 := by rw [norm_mul, norm_inv, Complex.norm_ofNat, hz_norm, inv_one, mul_one]
    have h2 : ‖(c_a : ℂ)‖ = c_a := by rw [Complex.norm_real, Real.norm_of_nonneg hca_pos.le]
    have h3 : ‖(c_am1 : ℂ) * z‖ = -c_am1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonpos hcam1_neg.le, hz_norm, mul_one]
    have htri1 : ‖(2 : ℂ) * z⁻¹ + (c_a : ℂ) + (c_am1 : ℂ) * z‖ ≤
        ‖(2 : ℂ) * z⁻¹ + (c_a : ℂ)‖ + ‖(c_am1 : ℂ) * z‖ := norm_add_le _ _
    have htri2 : ‖(2 : ℂ) * z⁻¹ + (c_a : ℂ)‖ ≤ ‖(2 : ℂ) * z⁻¹‖ + ‖(c_a : ℂ)‖ := norm_add_le _ _
    change ‖(2 : ℂ) * z⁻¹ + (c_a : ℂ) + (c_am1 : ℂ) * z‖ ≤ 2 + c_a - c_am1
    linarith
  have h1_lt : (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) *
      ((2 + c_a - c_am1) / (2 - β_r ^ 2 / (4 - β_r))) <
      2 * (d : ℝ) - 10 - β_r + c_a - (β_r - c_am1) := by
    rw [← mul_div_assoc, div_lt_iff₀ h2m_pos]
    dsimp only [β_r, c_a, c_am1]
    rw [hd1_r, hd2_r]
    exact ge8_core_ineq (d : ℝ) hd8r
  have h2_le : (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) *
      (‖e2_u‖ / (2 - β_r ^ 2 / (4 - β_r))) ≤
      (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) *
      ((2 + c_a - c_am1) / (2 - β_r ^ 2 / (4 - β_r))) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he2_ub h2m_pos.le) hcoef_pos
  linarith

private lemma ge7_u_hat_zero (d : ℕ) (hd : 7 ≤ d) (z u_hat T1 T2 S_mid : ℂ)
    (isZeroMode : Bool)
    (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 0)
    (hT2_le : ‖T2‖ ≤ (((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) / (4 - ((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ))) * ‖T1‖)
    (hmid_le : ‖S_mid‖ ≤ (((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) / (2 - ((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ))) * ‖T1‖)
    (hEQ1 : (((2 * (d : ℂ) - 10 - (((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) : ℂ)) -
        (2 + (((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) : ℂ)) * z) +
        (if isZeroMode then 2 * (d : ℂ) else 0)) * u_hat = 2 * (T1 + S_mid))
    (hEQ2 : (2 * z⁻¹ + (((d : ℝ) * (3 * (d : ℝ) - 4) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)) : ℂ) +
        ((-(((d - 2 : ℕ) : ℝ) ^ 2) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)) : ℂ) * z) * u_hat +
        (2 * T1 + ((((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) : ℂ) * z * T2) = 0) :
    u_hat = 0 := by
  let β_r : ℝ := ((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)
  let c_a : ℝ := (d : ℝ) * (3 * (d : ℝ) - 4) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)
  let c_am1 : ℝ := -(((d - 2 : ℕ) : ℝ) ^ 2) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)
  let e1_u : ℂ := ((2 * (d : ℂ) - 10 - (β_r : ℂ)) - (2 + (β_r : ℂ)) * z) +
    (if isZeroMode then 2 * (d : ℂ) else 0)
  let e2_u : ℂ := 2 * z⁻¹ + (c_a : ℂ) + (c_am1 : ℂ) * z
  have hEQ1' : e1_u * u_hat = 2 * (T1 + S_mid) := by
    simpa only [e1_u, β_r, Complex.ofReal_div] using hEQ1
  have hEQ2' : e2_u * u_hat + (2 * T1 + (β_r : ℂ) * z * T2) = 0 := by
    simpa only [e2_u, β_r, c_a, c_am1, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat] using hEQ2
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hβ_pos : 0 < β_r := div_pos (by exact_mod_cast (show 0 < d - 2 by omega)) hd1_pos
  have hβ_lt1 : β_r < 1 := by
    dsimp [β_r]; rw [div_lt_one hd1_pos]; exact_mod_cast (show d - 2 < d - 1 by omega)
  have h4b_pos : 0 < 4 - β_r := by linarith
  have h2b_pos : 0 < 2 - β_r := by linarith
  have hd1_r : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have : (d - 1) + 1 = d := by omega
    have hcast : (((d - 1) + 1 : ℕ) : ℝ) = (d : ℝ) := by rw [this]
    push_cast at hcast; linarith
  have hd2_r : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    have : (d - 2) + 2 = d := by omega
    have hcast : (((d - 2) + 2 : ℕ) : ℝ) = (d : ℝ) := by rw [this]
    push_cast at hcast; linarith
  by_contra hu_ne
  have hu_pos : 0 < ‖u_hat‖ := norm_pos_iff.mpr hu_ne
  have hre_comb : (e1_u + e2_u).re * ‖u_hat‖ ≤ ‖(e1_u + e2_u) * u_hat‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (norm_nonneg _)
  have hcomb_eq : (e1_u + e2_u) * u_hat = 2 * S_mid - (β_r : ℂ) * z * T2 := by
    linear_combination hEQ1' + hEQ2'
  have hcomb_bound : ‖(e1_u + e2_u) * u_hat‖ ≤
      (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) * ‖T1‖ := by
    rw [hcomb_eq]
    calc ‖2 * S_mid - (β_r : ℂ) * z * T2‖
        ≤ ‖2 * S_mid‖ + ‖(β_r : ℂ) * z * T2‖ := norm_sub_le _ _
      _ = 2 * ‖S_mid‖ + β_r * ‖T2‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg hβ_pos.le, hz_norm, mul_one]
      _ ≤ 2 * ((β_r / (2 - β_r)) * ‖T1‖) + β_r * ((β_r / (4 - β_r)) * ‖T1‖) := by gcongr
      _ = (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) * ‖T1‖ := by ring
  have hT1_bound : (2 - β_r ^ 2 / (4 - β_r)) * ‖T1‖ ≤ ‖e2_u‖ * ‖u_hat‖ := by
    have heq : 2 * T1 = -(e2_u * u_hat) - (β_r : ℂ) * z * T2 := by linear_combination hEQ2'
    have h1 : 2 * ‖T1‖ ≤ ‖e2_u‖ * ‖u_hat‖ + β_r * ‖T2‖ := by
      have := congr_arg norm heq
      rw [norm_mul, Complex.norm_ofNat] at this
      calc 2 * ‖T1‖ = ‖-(e2_u * u_hat) - (β_r : ℂ) * z * T2‖ := this
        _ ≤ ‖-(e2_u * u_hat)‖ + ‖(β_r : ℂ) * z * T2‖ := norm_sub_le _ _
        _ = ‖e2_u‖ * ‖u_hat‖ + β_r * ‖T2‖ := by
            rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hβ_pos.le, hz_norm, mul_one]
    have h2 : β_r * ‖T2‖ ≤ (β_r ^ 2 / (4 - β_r)) * ‖T1‖ := by
      calc β_r * ‖T2‖ ≤ β_r * ((β_r / (4 - β_r)) * ‖T1‖) := mul_le_mul_of_nonneg_left hT2_le hβ_pos.le
        _ = (β_r ^ 2 / (4 - β_r)) * ‖T1‖ := by ring
    linarith
  have h2m_pos : 0 < 2 - β_r ^ 2 / (4 - β_r) := by
    have : β_r ^ 2 / (4 - β_r) < 1 := by rw [div_lt_one h4b_pos]; nlinarith
    linarith
  have hT1_le : ‖T1‖ ≤ (‖e2_u‖ / (2 - β_r ^ 2 / (4 - β_r))) * ‖u_hat‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2m_pos]; linarith
  have hcoef_pos : 0 ≤ 2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r)) := by positivity
  have hmain_le : (e1_u + e2_u).re ≤
      (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) *
      (‖e2_u‖ / (2 - β_r ^ 2 / (4 - β_r))) := by
    have h := calc (e1_u + e2_u).re * ‖u_hat‖
        ≤ ‖(e1_u + e2_u) * u_hat‖ := hre_comb
      _ ≤ (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) * ‖T1‖ := hcomb_bound
      _ ≤ (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) *
          ((‖e2_u‖ / (2 - β_r ^ 2 / (4 - β_r))) * ‖u_hat‖) :=
          mul_le_mul_of_nonneg_left hT1_le hcoef_pos
      _ = ((2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) *
          (‖e2_u‖ / (2 - β_r ^ 2 / (4 - β_r)))) * ‖u_hat‖ := by ring
    exact le_of_mul_le_mul_right h hu_pos
  have hz_inv_re : (z⁻¹).re = z.re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hz_norm, one_pow, div_one]
  have hz_inv_im : (z⁻¹).im = -z.im := by
    rw [Complex.inv_im, Complex.normSq_eq_norm_sq, hz_norm, one_pow, div_one]
  have hz_re_le : |z.re| ≤ 1 := by rw [← hz_norm]; exact Complex.abs_re_le_norm z
  have hz_re_lo : -1 ≤ z.re := (abs_le.mp hz_re_le).1
  have hz_re_hi : z.re ≤ 1 := (abs_le.mp hz_re_le).2
  have hsum_re : (e1_u + e2_u).re =
      (2 * (d : ℝ) - 10 - β_r + c_a) + (-β_r + c_am1) * z.re +
      (if isZeroMode then 2 * (d : ℝ) else 0) := by
    dsimp only [e1_u, e2_u]
    cases isZeroMode <;> simp [hz_inv_re] <;> ring
  have hif_nonneg : 0 ≤ (if isZeroMode then 2 * (d : ℝ) else 0) := by
    cases isZeroMode <;> simp
  by_cases hd7 : d = 7
  · subst hd7
    have hβ7 : β_r = 5 / 6 := by norm_num [β_r]
    have hca7 : c_a = 119 / 72 := by norm_num [c_a]
    have hcam7 : c_am1 = -25 / 72 := by norm_num [c_am1]
    have hK7 : (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) / (2 - β_r ^ 2 / (4 - β_r)) < 1 := by
      rw [hβ7]; norm_num
    have hre_ge : 347 / 72 - 85 / 72 * z.re ≤ (e1_u + e2_u).re := by
      rw [hsum_re, hβ7, hca7, hcam7]
      have hif7 : 0 ≤ (if isZeroMode then (2 : ℝ) * ((7 : ℕ) : ℝ) else 0) := hif_nonneg
      norm_num at hif7 ⊢
      linarith
    have hre_pos : 0 < 347 / 72 - 85 / 72 * z.re := by linarith
    have hxy : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_apply z
      rw [Complex.normSq_eq_norm_sq, hz_norm, one_pow] at this
      nlinarith
    have he2_sq : ‖e2_u‖ ^ 2 = ((119 / 72 : ℝ) + 119 / 72 * z.re) ^ 2 + (-(169 / 72 : ℝ) * z.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre2 : e2_u.re = 119 / 72 + 119 / 72 * z.re := by
        dsimp only [e2_u]; rw [hca7, hcam7]; simp [hz_inv_re]; ring
      have him2 : e2_u.im = -(169 / 72) * z.im := by
        dsimp only [e2_u]; rw [hca7, hcam7]; simp [hz_inv_im]; ring
      rw [hre2, him2]; ring
    have he2_lt : ‖e2_u‖ ^ 2 < (347 / 72 - 85 / 72 * z.re) ^ 2 := by
      rw [he2_sq]; exact ge7_d7_ineq z.re z.im hz_re_hi hxy
    have he2_lt' : ‖e2_u‖ < 347 / 72 - 85 / 72 * z.re := by
      nlinarith [norm_nonneg e2_u]
    have hmul_lt : (2 * (β_r / (2 - β_r)) + β_r * (β_r / (4 - β_r))) *
        (‖e2_u‖ / (2 - β_r ^ 2 / (4 - β_r))) ≤ ‖e2_u‖ := by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right (norm_nonneg _) hK7.le
    linarith
  · exact ge8_branch_contra d (by omega) z isZeroMode hz_norm hz_inv_re hz_re_hi hmain_le

private def pairs5 : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private def M5S_int : Matrix (Fin 10) (Fin 10) ℤ := fun p q =>
  let m := (pairs5 p).1
  let n := (pairs5 p).2
  let i := (pairs5 q).1
  let j := (pairs5 q).2
  let B0 : Matrix (Fin 5) (Fin 5) ℤ := fun a b =>
    if a = b then (if a.val = 0 then -1 else if a.val = 1 then 4 else -4) else 0
  let B1h : Matrix (Fin 5) (Fin 5) ℤ := fun a b =>
    if (a.val = 1 ∧ 2 ≤ b.val) ∨ (b.val = 1 ∧ 2 ≤ a.val) then 1 else 0
  let A0 (r : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ := fun a b => B0 (shiftIdx 5 r a) (shiftIdx 5 r b)
  let A1h (r : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ := fun a b => B1h (shiftIdx 5 r a) (shiftIdx 5 r b)
  let W := A0 m * A1h n + A1h m * A0 n
  W j i + W i j

private lemma M5S_zmod_eq : M5S_int.map (Int.cast : ℤ → ZMod 7) = M5S_zmod := by
  ext i j; fin_cases i <;> decide +revert

private lemma M5S_det_ne : (M5S_int.map (Int.cast : ℤ → ℂ)).det ≠ 0 :=
  det_intCast_ne_zero_of_zmod_inv (by norm_num) M5S_int inv5S_zmod (by rw [M5S_zmod_eq, M5S_zmod_mul])

private def pairs6 : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

private def M6S_int : Matrix (Fin 15) (Fin 15) ℤ := fun p q =>
  let m := (pairs6 p).1
  let n := (pairs6 p).2
  let i := (pairs6 q).1
  let j := (pairs6 q).2
  let B0 : Matrix (Fin 6) (Fin 6) ℤ := fun a b =>
    if a = b then (if a.val = 0 then -1 else if a.val = 1 then 5 else -5) else 0
  let B1h : Matrix (Fin 6) (Fin 6) ℤ := fun a b =>
    if (a.val = 1 ∧ 2 ≤ b.val) ∨ (b.val = 1 ∧ 2 ≤ a.val) then 1 else 0
  let A0 (r : Fin 6) : Matrix (Fin 6) (Fin 6) ℤ := fun a b => B0 (shiftIdx 6 r a) (shiftIdx 6 r b)
  let A1h (r : Fin 6) : Matrix (Fin 6) (Fin 6) ℤ := fun a b => B1h (shiftIdx 6 r a) (shiftIdx 6 r b)
  let W := A0 m * A1h n + A1h m * A0 n
  W j i + W i j

private lemma M6S_zmod_eq : M6S_int.map (Int.cast : ℤ → ZMod 7) = M6S_zmod := by
  ext i j; fin_cases i <;> decide +revert

private lemma M6S_det_ne : (M6S_int.map (Int.cast : ℤ → ℂ)).det ≠ 0 :=
  det_intCast_ne_zero_of_zmod_inv (by norm_num) M6S_int inv6S_zmod (by rw [M6S_zmod_eq, M6S_zmod_mul])

private def W5_int (p : Fin 10) (i j : Fin 5) : ℤ :=
  let B0 (a b : Fin 5) : ℤ :=
    if a = b then (if a.val = 0 then -1 else if a.val = 1 then 4 else -4) else 0
  let B1h (a b : Fin 5) : ℤ :=
    if (a.val = 1 ∧ 2 ≤ b.val) ∨ (b.val = 1 ∧ 2 ≤ a.val) then 1 else 0
  let A0 (r a b : Fin 5) : ℤ := B0 (shiftIdx 5 r a) (shiftIdx 5 r b)
  let A1h (r a b : Fin 5) : ℤ := B1h (shiftIdx 5 r a) (shiftIdx 5 r b)
  (∑ k : Fin 5, A0 (pairs5 p).1 i k * A1h (pairs5 p).2 k j) +
    (∑ k : Fin 5, A1h (pairs5 p).1 i k * A0 (pairs5 p).2 k j)

private lemma W5_int_eq_M5S : ∀ p q : Fin 10,
    W5_int p (pairs5 q).2 (pairs5 q).1 + W5_int p (pairs5 q).1 (pairs5 q).2 = M5S_int p q :=
  fun _ _ => rfl

private lemma sym_eq_zero_d5 (S : Matrix (Fin 5) (Fin 5) ℂ)
    (hdiag : ∀ i, S i i = 0)
    (hsym : ∀ i j, S i j = S j i)
    (htr : ∀ m n : Fin 5, m ≠ n →
      (S * (A0_mat 5 m * A1h_mat 5 n + A1h_mat 5 m * A0_mat 5 n)).trace = 0) :
    S = 0 := by
  let v : Fin 10 → ℂ := fun q => S (pairs5 q).1 (pairs5 q).2
  have hv_eq : (M5S_int.map (Int.cast : ℤ → ℂ)).mulVec v = 0 := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    have hmn : (pairs5 p).1 ≠ (pairs5 p).2 := by fin_cases p <;> decide
    have h0 := htr (pairs5 p).1 (pairs5 p).2 hmn
    have h4 : (4 : ℂ) * (S * (A0_mat 5 (pairs5 p).1 * A1h_mat 5 (pairs5 p).2 +
        A1h_mat 5 (pairs5 p).1 * A0_mat 5 (pairs5 p).2)).trace = 0 := by rw [h0, mul_zero]
    rw [← h4]
    have hB0 : ∀ a b : Fin 5, (4 : ℂ) * B0_mat 5 a b =
        ((if a = b then (if a.val = 0 then (-1 : ℤ) else if a.val = 1 then 4 else -4) else 0 : ℤ) : ℂ) := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [B0_mat] <;> norm_num
    have hB1 : ∀ a b : Fin 5, B1h_mat 5 a b =
        ((if (a.val = 1 ∧ 2 ≤ b.val) ∨ (b.val = 1 ∧ 2 ≤ a.val) then (1 : ℤ) else 0 : ℤ) : ℂ) := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [B1h_mat]
    have hW : ∀ i j : Fin 5, (4 : ℂ) * (A0_mat 5 (pairs5 p).1 * A1h_mat 5 (pairs5 p).2 +
        A1h_mat 5 (pairs5 p).1 * A0_mat 5 (pairs5 p).2) i j = (W5_int p i j : ℂ) := by
      intro i j
      dsimp only [W5_int]
      simp only [Matrix.add_apply, Matrix.mul_apply, A0_mat, A1h_mat, Int.cast_add, Int.cast_sum, Int.cast_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
      · rw [← mul_assoc, hB0, hB1]
      · rw [mul_comm (4 : ℂ), mul_assoc, mul_comm _ (4 : ℂ), hB0, hB1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    have hsum_eq : ∑ i : Fin 5, ∑ j : Fin 5,
        (4 : ℂ) * (S i j * (A0_mat 5 (pairs5 p).1 * A1h_mat 5 (pairs5 p).2 +
          A1h_mat 5 (pairs5 p).1 * A0_mat 5 (pairs5 p).2) j i) =
        ∑ q : Fin 10, (M5S_int p q : ℂ) * v q := by
      have hterm : ∀ i j : Fin 5,
          (4 : ℂ) * (S i j * (A0_mat 5 (pairs5 p).1 * A1h_mat 5 (pairs5 p).2 +
            A1h_mat 5 (pairs5 p).1 * A0_mat 5 (pairs5 p).2) j i) =
          S i j * (W5_int p j i : ℂ) := fun i j => by rw [← hW j i]; ring
      simp_rw [hterm]
      have hM : ∀ q : Fin 10, (M5S_int p q : ℂ) =
          (W5_int p (pairs5 q).2 (pairs5 q).1 : ℂ) + (W5_int p (pairs5 q).1 (pairs5 q).2 : ℂ) := by
        intro q; exact_mod_cast (W5_int_eq_M5S p q).symm
      simp_rw [hM]
      let s : Fin 5 → Fin 5 → ℂ := fun i j => S i j
      let w : Fin 5 → Fin 5 → ℂ := fun i j => (W5_int p i j : ℂ)
      change ∑ i : Fin 5, ∑ j : Fin 5, s i j * w j i =
        ∑ q : Fin 10, (w (pairs5 q).2 (pairs5 q).1 + w (pairs5 q).1 (pairs5 q).2) * s (pairs5 q).1 (pairs5 q).2
      have hd' : ∀ i : Fin 5, s i i = 0 := hdiag
      have hs' : ∀ i j : Fin 5, s i j = s j i := hsym
      simp only [Fin.sum_univ_five]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, pairs5,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
        hd', zero_mul, add_zero, zero_add]
      rw [hs' 1 0, hs' 2 0, hs' 3 0, hs' 4 0, hs' 2 1, hs' 3 1, hs' 4 1,
        hs' 3 2, hs' 4 2, hs' 4 3]
      ring
    exact hsum_eq.symm
  have hunit : IsUnit (M5S_int.map (Int.cast : ℤ → ℂ)).det := isUnit_iff_ne_zero.mpr M5S_det_ne
  have hv0 : v = 0 := by
    have h1 := congr_arg (M5S_int.map (Int.cast : ℤ → ℂ))⁻¹.mulVec hv_eq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  ext i j
  simp only [Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact hdiag 0
  · exact congr_fun hv0 0
  · exact congr_fun hv0 1
  · exact congr_fun hv0 2
  · exact congr_fun hv0 3
  · rw [hsym]; exact congr_fun hv0 0
  · exact hdiag 1
  · exact congr_fun hv0 4
  · exact congr_fun hv0 5
  · exact congr_fun hv0 6
  · rw [hsym]; exact congr_fun hv0 1
  · rw [hsym]; exact congr_fun hv0 4
  · exact hdiag 2
  · exact congr_fun hv0 7
  · exact congr_fun hv0 8
  · rw [hsym]; exact congr_fun hv0 2
  · rw [hsym]; exact congr_fun hv0 5
  · rw [hsym]; exact congr_fun hv0 7
  · exact hdiag 3
  · exact congr_fun hv0 9
  · rw [hsym]; exact congr_fun hv0 3
  · rw [hsym]; exact congr_fun hv0 6
  · rw [hsym]; exact congr_fun hv0 8
  · rw [hsym]; exact congr_fun hv0 9
  · exact hdiag 4

private def W6_int (p : Fin 15) (i j : Fin 6) : ℤ :=
  let B0 (a b : Fin 6) : ℤ :=
    if a = b then (if a.val = 0 then -1 else if a.val = 1 then 5 else -5) else 0
  let B1h (a b : Fin 6) : ℤ :=
    if (a.val = 1 ∧ 2 ≤ b.val) ∨ (b.val = 1 ∧ 2 ≤ a.val) then 1 else 0
  let A0 (r a b : Fin 6) : ℤ := B0 (shiftIdx 6 r a) (shiftIdx 6 r b)
  let A1h (r a b : Fin 6) : ℤ := B1h (shiftIdx 6 r a) (shiftIdx 6 r b)
  (∑ k : Fin 6, A0 (pairs6 p).1 i k * A1h (pairs6 p).2 k j) +
    (∑ k : Fin 6, A1h (pairs6 p).1 i k * A0 (pairs6 p).2 k j)

private lemma W6_int_eq_M6S : ∀ p q : Fin 15,
    W6_int p (pairs6 q).2 (pairs6 q).1 + W6_int p (pairs6 q).1 (pairs6 q).2 = M6S_int p q :=
  fun _ _ => rfl

private lemma sym_eq_zero_d6 (S : Matrix (Fin 6) (Fin 6) ℂ)
    (hdiag : ∀ i, S i i = 0)
    (hsym : ∀ i j, S i j = S j i)
    (htr : ∀ m n : Fin 6, m ≠ n →
      (S * (A0_mat 6 m * A1h_mat 6 n + A1h_mat 6 m * A0_mat 6 n)).trace = 0) :
    S = 0 := by
  let v : Fin 15 → ℂ := fun q => S (pairs6 q).1 (pairs6 q).2
  have hv_eq : (M6S_int.map (Int.cast : ℤ → ℂ)).mulVec v = 0 := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    have hmn : (pairs6 p).1 ≠ (pairs6 p).2 := by fin_cases p <;> decide
    have h0 := htr (pairs6 p).1 (pairs6 p).2 hmn
    have h5 : (5 : ℂ) * (S * (A0_mat 6 (pairs6 p).1 * A1h_mat 6 (pairs6 p).2 +
        A1h_mat 6 (pairs6 p).1 * A0_mat 6 (pairs6 p).2)).trace = 0 := by rw [h0, mul_zero]
    rw [← h5]
    have hB0 : ∀ a b : Fin 6, (5 : ℂ) * B0_mat 6 a b =
        ((if a = b then (if a.val = 0 then (-1 : ℤ) else if a.val = 1 then 5 else -5) else 0 : ℤ) : ℂ) := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [B0_mat] <;> norm_num
    have hB1 : ∀ a b : Fin 6, B1h_mat 6 a b =
        ((if (a.val = 1 ∧ 2 ≤ b.val) ∨ (b.val = 1 ∧ 2 ≤ a.val) then (1 : ℤ) else 0 : ℤ) : ℂ) := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [B1h_mat]
    have hW : ∀ i j : Fin 6, (5 : ℂ) * (A0_mat 6 (pairs6 p).1 * A1h_mat 6 (pairs6 p).2 +
        A1h_mat 6 (pairs6 p).1 * A0_mat 6 (pairs6 p).2) i j = (W6_int p i j : ℂ) := by
      intro i j
      dsimp only [W6_int]
      simp only [Matrix.add_apply, Matrix.mul_apply, A0_mat, A1h_mat, Int.cast_add, Int.cast_sum, Int.cast_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
      · rw [← mul_assoc, hB0, hB1]
      · rw [mul_comm (5 : ℂ), mul_assoc, mul_comm _ (5 : ℂ), hB0, hB1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    have hsum_eq : ∑ i : Fin 6, ∑ j : Fin 6,
        (5 : ℂ) * (S i j * (A0_mat 6 (pairs6 p).1 * A1h_mat 6 (pairs6 p).2 +
          A1h_mat 6 (pairs6 p).1 * A0_mat 6 (pairs6 p).2) j i) =
        ∑ q : Fin 15, (M6S_int p q : ℂ) * v q := by
      have hterm : ∀ i j : Fin 6,
          (5 : ℂ) * (S i j * (A0_mat 6 (pairs6 p).1 * A1h_mat 6 (pairs6 p).2 +
            A1h_mat 6 (pairs6 p).1 * A0_mat 6 (pairs6 p).2) j i) =
          S i j * (W6_int p j i : ℂ) := fun i j => by rw [← hW j i]; ring
      simp_rw [hterm]
      have hM : ∀ q : Fin 15, (M6S_int p q : ℂ) =
          (W6_int p (pairs6 q).2 (pairs6 q).1 : ℂ) + (W6_int p (pairs6 q).1 (pairs6 q).2 : ℂ) := by
        intro q; exact_mod_cast (W6_int_eq_M6S p q).symm
      simp_rw [hM]
      let s : Fin 6 → Fin 6 → ℂ := fun i j => S i j
      let w : Fin 6 → Fin 6 → ℂ := fun i j => (W6_int p i j : ℂ)
      change ∑ i : Fin 6, ∑ j : Fin 6, s i j * w j i =
        ∑ q : Fin 15, (w (pairs6 q).2 (pairs6 q).1 + w (pairs6 q).1 (pairs6 q).2) * s (pairs6 q).1 (pairs6 q).2
      have hd' : ∀ i : Fin 6, s i i = 0 := hdiag
      have hs' : ∀ i j : Fin 6, s i j = s j i := hsym
      simp only [Fin.sum_univ_six]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, pairs6,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
        hd', zero_mul, add_zero, zero_add]
      rw [hs' 1 0, hs' 2 0, hs' 3 0, hs' 4 0, hs' 5 0,
        hs' 2 1, hs' 3 1, hs' 4 1, hs' 5 1,
        hs' 3 2, hs' 4 2, hs' 5 2,
        hs' 4 3, hs' 5 3, hs' 5 4]
      ring
    exact hsum_eq.symm
  have hunit : IsUnit (M6S_int.map (Int.cast : ℤ → ℂ)).det := isUnit_iff_ne_zero.mpr M6S_det_ne
  have hv0 : v = 0 := by
    have h1 := congr_arg (M6S_int.map (Int.cast : ℤ → ℂ))⁻¹.mulVec hv_eq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  ext i j
  simp only [Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact hdiag 0
  · exact congr_fun hv0 0
  · exact congr_fun hv0 1
  · exact congr_fun hv0 2
  · exact congr_fun hv0 3
  · exact congr_fun hv0 4
  · rw [hsym]; exact congr_fun hv0 0
  · exact hdiag 1
  · exact congr_fun hv0 5
  · exact congr_fun hv0 6
  · exact congr_fun hv0 7
  · exact congr_fun hv0 8
  · rw [hsym]; exact congr_fun hv0 1
  · rw [hsym]; exact congr_fun hv0 5
  · exact hdiag 2
  · exact congr_fun hv0 9
  · exact congr_fun hv0 10
  · exact congr_fun hv0 11
  · rw [hsym]; exact congr_fun hv0 2
  · rw [hsym]; exact congr_fun hv0 6
  · rw [hsym]; exact congr_fun hv0 9
  · exact hdiag 3
  · exact congr_fun hv0 12
  · exact congr_fun hv0 13
  · rw [hsym]; exact congr_fun hv0 3
  · rw [hsym]; exact congr_fun hv0 7
  · rw [hsym]; exact congr_fun hv0 10
  · rw [hsym]; exact congr_fun hv0 12
  · exact hdiag 4
  · exact congr_fun hv0 14
  · rw [hsym]; exact congr_fun hv0 4
  · rw [hsym]; exact congr_fun hv0 8
  · rw [hsym]; exact congr_fun hv0 11
  · rw [hsym]; exact congr_fun hv0 13
  · rw [hsym]; exact congr_fun hv0 14
  · exact hdiag 5

private lemma dft_zero_implies_zero {d : ℕ} [NeZero d] (hd : 1 ≤ d) (g : Fin d → ℂ)
    (h : ∀ f : Fin d, ∑ b : Fin d, (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ (f.val * b.val) * g b = 0) :
    ∀ a : Fin d, g a = 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hωd : ω ^ d = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hdC]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_ne1 : ∀ k : ℕ, 0 < k → k < d → ω ^ k ≠ 1 := by
    intro k hk0 hkd heq
    dsimp [ω] at heq
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
    obtain ⟨n, hn⟩ := heq
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hmul : ((k : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hn
    have hkd_eq : (k : ℂ) / (d : ℂ) = (n : ℂ) := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) hmul
    have hkn : (k : ℂ) = (n : ℂ) * (d : ℂ) := by
      field_simp [hdC] at hkd_eq
      linear_combination hkd_eq
    have hre := congr_arg Complex.re hkn
    simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.natCast_im, mul_zero, sub_zero] at hre
    have hkn_int : (k : ℤ) = n * (d : ℤ) := by
      have : ((k : ℤ) : ℝ) = ((n * (d : ℤ) : ℤ) : ℝ) := by push_cast; exact hre
      exact_mod_cast this
    have : 0 < n := by nlinarith
    nlinarith
  intro a
  have hsum0 : ∑ f : Fin d, ω ^ (f.val * (d - a.val)) *
      (∑ b : Fin d, ω ^ (f.val * b.val) * g b) = 0 :=
    Finset.sum_eq_zero (fun f _ => by rw [h f, mul_zero])
  simp_rw [Finset.mul_sum] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hinner : ∀ b : Fin d,
      ∑ f : Fin d, ω ^ (f.val * (d - a.val)) * (ω ^ (f.val * b.val) * g b) =
      if b = a then (d : ℂ) * g a else 0 := by
    intro b
    have hfac : ∀ f : Fin d,
        ω ^ (f.val * (d - a.val)) * (ω ^ (f.val * b.val) * g b) =
        (ω ^ (d - a.val + b.val)) ^ f.val * g b := by
      intro f
      rw [← mul_assoc, ← pow_add, ← pow_mul, mul_comm (d - a.val + b.val), mul_add]
    simp_rw [hfac, ← Finset.sum_mul]
    by_cases hba : b = a
    · subst hba
      have h1 : ω ^ (d - b.val + b.val) = 1 := by
        have halt : d - b.val + b.val = d := Nat.sub_add_cancel b.isLt.le
        rw [halt, hωd]
      simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ↓reduceIte]
    · simp only [hba, ↓reduceIte]
      have hne1 : ω ^ (d - a.val + b.val) ≠ 1 := by
        have hmod : ω ^ (d - a.val + b.val) = ω ^ ((d - a.val + b.val) % d) := by
          conv_lhs => rw [← Nat.div_add_mod (d - a.val + b.val) d, pow_add, pow_mul, hωd, one_pow, one_mul]
        rw [hmod]
        apply hω_ne1 _ _ (Nat.mod_lt _ (by omega))
        have halt : (d - a.val + b.val) % d ≠ 0 := by
          intro h0
          have ha := a.isLt
          have hb := b.isLt
          apply hba
          apply Fin.ext
          by_cases hle : a.val ≤ b.val
          · have : d - a.val + b.val = d + (b.val - a.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0
            omega
        omega
      have hgeom : ∑ f : Fin d, (ω ^ (d - a.val + b.val)) ^ f.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun n => (ω ^ (d - a.val + b.val)) ^ n) d,
          geom_sum_eq hne1, ← pow_mul, mul_comm, pow_mul, hωd, one_pow, sub_self, zero_div]
      rw [hgeom, zero_mul]
  simp_rw [hinner] at hsum0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
  exact (mul_eq_zero.mp hsum0).resolve_left hdC

private lemma sym_eq_zero_ge7 {d : ℕ} [NeZero d] (hd : 7 ≤ d)
    (S : Matrix (Fin d) (Fin d) ℂ) (hdiag : ∀ i, S i i = 0)
    (hsym : ∀ i j, S i j = S j i)
    (htr : ∀ m n : Fin d, m ≠ n →
      Matrix.trace (S * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) = 0) :
    S = 0 := by
  have hd5 : 5 ≤ d := by omega
  let β_r : ℝ := ((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hβ_pos : 0 < β_r := div_pos (by exact_mod_cast (show 0 < d - 2 by omega)) hd1_pos
  have hβ_lt1 : β_r < 1 := by
    dsimp [β_r]
    rw [div_lt_one hd1_pos]
    exact_mod_cast (show d - 2 < d - 1 by omega)
  have hβ_eq : (-(1 : ℂ) / ((d - 1 : ℕ) : ℂ) + 1) = (β_r : ℂ) := by
    dsimp [β_r]
    have hd1 : ((d - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
    have hsub : ((d - 2 : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) - 1 := by
      have : (d - 2) + 1 = d - 1 := by omega
      have hcast : (((d - 2) + 1 : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) := by rw [this]
      push_cast at hcast
      linear_combination hcast
    push_cast
    rw [hsub]
    field_simp [hd1]
    ring
  have hcol : ∀ a : Fin d, ∑ i : Fin d, S i a = ∑ j : Fin d, S a j := fun a =>
    Finset.sum_congr rfl (fun i _ => hsym i a)
  let rowS : Fin d → ℂ := fun a => ∑ j : Fin d, S a j
  let q : Fin d → ℂ := fun a => -2 * (rowS a - S (a - 1) a)
  -- Non-adjacent equation: 4 * S (b + k) b + β * (S (b + k) (b - 1) + S (b + k - 1) b) + q (b + k) + q b = 0
  have hnonadj : ∀ (b k : Fin d), 2 ≤ k.val → k.val ≤ d - 2 →
      (4 : ℂ) * S (b + k) b + (β_r : ℂ) * (S (b + k) (b - 1) + S (b + k - 1) b) +
        q (b + k) + q b = 0 := by
    intro b k hk2 hkd2
    let m : Fin d := b - 1
    let n : Fin d := b + k - 1
    have hmn : m ≠ n := by
      intro h
      have hk0 : k = 0 := by
        have := congr_arg (· + 1 - b) h
        simpa [m, n] using this.symm
      have := congr_arg Fin.val hk0; change k.val = 0 at this; omega
    have hmn1 : m ≠ n + 1 := by
      intro h
      have hk1 : k + 1 = 0 := by
        have := congr_arg (· + 1 - b) h
        simpa [m, n, add_assoc] using this.symm
      have hv := congr_arg Fin.val hk1
      have : (k + 1).val = (k.val + 1) % d := by
        simp [Fin.val_add, fin_val_one hd5]
      rw [this, Nat.mod_eq_of_lt (by omega)] at hv
      change k.val + 1 = 0 at hv; omega
    have hnm1 : n ≠ m + 1 := by
      intro h
      have hk1 : k = 1 := by
        have := congr_arg (· + 1 - b) h
        simpa [m, n] using this
      have hv := congr_arg Fin.val hk1
      rw [fin_val_one hd5] at hv; omega
    have hm1n1 : m + 1 ≠ n + 1 := fun h => hmn (add_right_cancel h)
    have h0 := htr m n hmn
    rw [trace_formula_both hd5 S hdiag m n] at h0
    have hA1 : A0_mat d m (n + 1) (n + 1) = -1 := by
      rw [A0_mat_diag_val hd5 m (n + 1)]; simp [hmn1.symm, hm1n1.symm]
    have hA2 : A0_mat d n (m + 1) (m + 1) = -1 := by
      rw [A0_mat_diag_val hd5 n (m + 1)]; simp [hnm1.symm, hm1n1]
    dsimp only at h0
    rw [hA1, hA2, hβ_eq, if_pos ⟨hmn, hmn1⟩, if_pos ⟨hnm1.symm, hm1n1⟩, if_pos ⟨hmn.symm, hnm1⟩,
      if_pos ⟨hmn1.symm, hm1n1.symm⟩] at h0
    have hm1_eq : m + 1 = b := by dsimp [m]; abel
    have hn1_eq : n + 1 = b + k := by dsimp [n]; abel
    rw [hm1_eq, hn1_eq, hcol (b + k), hcol b, hsym (b + k) n, hsym b m] at h0
    dsimp only [q, rowS]
    have h1 : n = b + k - 1 := rfl
    have h2 : m = b - 1 := rfl
    rw [h1, h2] at h0
    linear_combination h0
  -- Adjacent equation: q (a + 1) + ((2 - β) / 2) * q a + β * S (a + 1) (a - 1) + 2 * S (a + 1) a = 0
  have hadj : ∀ a : Fin d,
      q (a + 1) + ((2 - (β_r : ℂ)) / 2) * q a + (β_r : ℂ) * S (a + 1) (a - 1) +
        2 * S (a + 1) a = 0 := by
    intro a
    let m : Fin d := a - 1
    let n : Fin d := a
    have hmn : m ≠ n := by
      have h1 := fin_ne_add_one hd5 m
      have hm1 : m + 1 = a := by dsimp [m]; abel
      rw [hm1] at h1
      exact h1
    have hmn1 : m ≠ n + 1 := by
      intro h
      have h02 : (0 : Fin d) = 2 := by
        have := congr_arg (· - m) h
        rw [sub_self] at this
        have h' : n + 1 - m = 2 := by dsimp [m, n]; rw [fin_two_eq hd5]; abel
        rw [h'] at this
        exact this
      have hv := congr_arg Fin.val h02
      rw [fin_val_two hd5] at hv; exact (show (0 : ℕ) ≠ 2 by omega) hv
    have hm1n1 : m + 1 ≠ n + 1 := by
      have hm1 : m + 1 = a := by dsimp [m]; abel
      rw [hm1]; exact fin_ne_add_one hd5 a
    have h0 := htr m n hmn
    rw [trace_formula_both hd5 S hdiag m n] at h0
    have hA1 : A0_mat d m (n + 1) (n + 1) = -1 := by
      rw [A0_mat_diag_val hd5 m (n + 1)]; simp [hmn1.symm, hm1n1.symm]
    have hA2 : A0_mat d n (m + 1) (m + 1) = (β_r : ℂ) - 1 := by
      have hm1 : m + 1 = n := by dsimp [m, n]; abel
      rw [A0_mat_diag_val hd5 n (m + 1), if_pos hm1, if_neg hm1n1]
      linear_combination hβ_eq
    have hm1 : m + 1 = a := by dsimp [m]; abel
    have h1_not : ¬(m + 1 ≠ n ∧ m + 1 ≠ n + 1) := by intro h; exact h.1 hm1
    have h2_not : ¬(n ≠ m ∧ n ≠ m + 1) := by intro h; exact h.2 hm1.symm
    dsimp only at h0
    rw [hA1, hA2, hβ_eq, if_pos ⟨hmn, hmn1⟩, if_neg h1_not, if_neg h2_not,
      if_pos ⟨hmn1.symm, hm1n1.symm⟩, hm1, hcol (a + 1), hcol a, hsym (a + 1) a, hsym a m] at h0
    dsimp only [q, rowS, m, n] at h0 ⊢
    rw [add_sub_cancel_right, hsym (a + 1) a]
    linear_combination h0
  -- Now prove S_hat f k = 0 for all f, k : Fin d!
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hωd : ω ^ d = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hdC]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]
    have hre : (2 * Real.pi * Complex.I / (d : ℂ)).re = 0 := by
      have : (2 * Real.pi * Complex.I / (d : ℂ)) = ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hShat_zero : ∀ (f k : Fin d), ∑ b : Fin d, ω ^ (f.val * b.val) * S (b + k) b = 0 := by
    intro f
    let z : ℂ := ω ^ f.val
    have hzd : z ^ d = 1 := by dsimp [z]; rw [← pow_mul, mul_comm, pow_mul, hωd, one_pow]
    have hz_norm : ‖z‖ = 1 := by dsimp [z]; rw [norm_pow, hω_norm, one_pow]
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    let chi : Fin d → ℂ := fun a => z ^ a.val
    have hchi_eq : ∀ a : Fin d, chi a = ω ^ (f.val * a.val) := fun a => by
      dsimp [chi, z]; rw [← pow_mul]
    have hchi_add : ∀ a b : Fin d, chi (a + b) = chi a * chi b := by
      intro a b
      dsimp [chi]
      rw [Fin.val_add, ← pow_add]
      conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) d, pow_add, pow_mul, hzd, one_pow, one_mul]
    have hchi_zero : chi 0 = 1 := by dsimp [chi]; simp
    have hchi_one : chi 1 = z := by dsimp [chi]; rw [Nat.mod_eq_of_lt (by omega : 1 < d), pow_one]
    have hchi_neg : ∀ a : Fin d, chi (-a) = (chi a)⁻¹ := by
      intro a
      apply eq_inv_of_mul_eq_one_left
      rw [← hchi_add, neg_add_cancel, hchi_zero]
    have hchi_sub : ∀ a b : Fin d, chi (a - b) = chi a * (chi b)⁻¹ := by
      intro a b
      rw [sub_eq_add_neg, hchi_add, hchi_neg]
    have hchi_norm : ∀ a : Fin d, ‖chi a‖ = 1 := fun a => by
      dsimp [chi]; rw [norm_pow, hz_norm, one_pow]
    let S_hat : Fin d → ℂ := fun k => ∑ b : Fin d, chi b * S (b + k) b
    let q_hat : ℂ := ∑ a : Fin d, chi a * q a
    have hdenom_ne : ((4 + (β_r : ℂ)) + (β_r : ℂ) * z) ≠ 0 := by
      intro h0
      have h1 : (4 + (β_r : ℂ)) = -(β_r : ℂ) * z := by linear_combination h0
      have hn := congr_arg norm h1
      have h4b : (4 : ℂ) + (β_r : ℂ) = ((4 + β_r : ℝ) : ℂ) := by push_cast; ring
      rw [h4b, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hβ_pos.le, hz_norm, mul_one] at hn
      linarith
    let u_hat : ℂ := q_hat / ((4 + (β_r : ℂ)) + (β_r : ℂ) * z)
    have hu_eq : ((4 + (β_r : ℂ)) + (β_r : ℂ) * z) * u_hat = q_hat :=
      mul_div_cancel₀ q_hat hdenom_ne
    let T_hat : Fin d → ℂ := fun k => S_hat k + (1 + (chi k)⁻¹) * u_hat
    have hT_m1 : T_hat (-1) = z * T_hat 1 := by
      have hSm1 : S_hat (-1) = z * S_hat 1 := by
        dsimp [S_hat]
        let e : Fin d ≃ Fin d := Equiv.addRight (1 : Fin d)
        rw [← Equiv.sum_comp e, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        dsimp [e]
        have h1 : b + 1 + -1 = b := by abel
        rw [h1, hchi_add, hchi_one, hsym b (b + 1)]
        ring
      dsimp [T_hat]
      rw [hSm1, hchi_neg 1, inv_inv, hchi_one]
      have : z * (1 + z⁻¹) = z + 1 := by field_simp [hz_ne]
      linear_combination (congr_arg (· * u_hat) this).symm
    -- Recurrence on mid: 4 * T_hat k + β * (z * T_hat (k + 1) + T_hat (k - 1)) = 0
    let mid : Finset (Fin d) := Finset.univ.filter (fun k : Fin d => 2 ≤ k.val ∧ k.val ≤ d - 2)
    have hT_rec : ∀ k ∈ mid,
        (4 : ℂ) * T_hat k + (β_r : ℂ) * (z * T_hat (k + 1) + T_hat (k - 1)) = 0 := by
      intro k hk
      have hk2 := (Finset.mem_filter.mp hk).2.1
      have hkd2 := (Finset.mem_filter.mp hk).2.2
      have hsum0 : ∑ b : Fin d, chi b *
          ((4 : ℂ) * S (b + k) b + (β_r : ℂ) * (S (b + k) (b - 1) + S (b + k - 1) b) +
            q (b + k) + q b) = 0 :=
        Finset.sum_eq_zero (fun b _ => by rw [hnonadj b k hk2 hkd2, mul_zero])
      have hs1 : ∑ b : Fin d, chi b * S (b + k) (b - 1) = z * S_hat (k + 1) := by
        dsimp [S_hat]
        let e : Fin d ≃ Fin d := Equiv.addRight (1 : Fin d)
        rw [← Equiv.sum_comp e, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        dsimp [e]
        have h1 : b + 1 + k = b + (k + 1) := by abel
        have h2 : b + 1 - 1 = b := by abel
        rw [h1, h2, hchi_add, hchi_one]
        ring
      have hs2 : ∑ b : Fin d, chi b * S (b + k - 1) b = S_hat (k - 1) := by
        dsimp [S_hat]
        apply Finset.sum_congr rfl
        intro b _
        have h1 : b + k - 1 = b + (k - 1) := by abel
        rw [h1]
      have hq1 : ∑ b : Fin d, chi b * q (b + k) = (chi k)⁻¹ * q_hat := by
        dsimp [q_hat]
        let e : Fin d ≃ Fin d := Equiv.addRight (-k)
        rw [← Equiv.sum_comp e, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        dsimp [e]
        have h1 : a + -k + k = a := by abel
        rw [h1, hchi_add, hchi_neg]
        ring
      have hS_eq : (4 : ℂ) * S_hat k + (β_r : ℂ) * (z * S_hat (k + 1) + S_hat (k - 1)) +
          (1 + (chi k)⁻¹) * q_hat = 0 := by
        rw [add_mul, one_mul, ← hs1, ← hs2, ← hq1]
        dsimp [S_hat, q_hat]
        rw [← hsum0]
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        have h4 : ∑ x : Fin d, 4 * (chi x * S (x + k) x) = ∑ x : Fin d, chi x * (4 * S (x + k) x) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        have hb1 : ∑ x : Fin d, (β_r : ℂ) * (chi x * S (x + k) (x - 1)) =
            ∑ x : Fin d, chi x * ((β_r : ℂ) * S (x + k) (x - 1)) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        have hb2 : ∑ x : Fin d, (β_r : ℂ) * (chi x * S (x + k - 1) x) =
            ∑ x : Fin d, chi x * ((β_r : ℂ) * S (x + k - 1) x) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h4, hb1, hb2]
        ring
      dsimp [T_hat]
      rw [hchi_add k 1, hchi_sub k 1, hchi_one, mul_inv, mul_inv, inv_inv]
      have hz_cancel : z * ((chi k)⁻¹ * z⁻¹) = (chi k)⁻¹ := by field_simp [hz_ne]
      have hT_alg : (4 : ℂ) * (S_hat k + (1 + (chi k)⁻¹) * u_hat) +
          (β_r : ℂ) * (z * (S_hat (k + 1) + (1 + (chi k)⁻¹ * z⁻¹) * u_hat) +
            (S_hat (k - 1) + (1 + (chi k)⁻¹ * z) * u_hat)) =
          (4 : ℂ) * S_hat k + (β_r : ℂ) * (z * S_hat (k + 1) + S_hat (k - 1)) +
          (1 + (chi k)⁻¹) * (((4 + (β_r : ℂ)) + (β_r : ℂ) * z) * u_hat) := by
        linear_combination (β_r : ℂ) * u_hat * hz_cancel
      rw [hT_alg, hu_eq]
      exact hS_eq
    -- Bound 1: ‖T_hat 2‖ ≤ (β_r / (4 - β_r)) * ‖T_hat 1‖
    have hT_norm_rec : ∀ k ∈ mid,
        4 * ‖T_hat k‖ ≤ β_r * (‖T_hat (k + 1)‖ + ‖T_hat (k - 1)‖) := by
      intro k hk
      have h := hT_rec k hk
      have h1 : (4 : ℂ) * T_hat k = -(β_r : ℂ) * (z * T_hat (k + 1) + T_hat (k - 1)) := by
        linear_combination h
      have hn := congr_arg norm h1
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hβ_pos.le] at hn
      calc 4 * ‖T_hat k‖ = β_r * ‖z * T_hat (k + 1) + T_hat (k - 1)‖ := hn
        _ ≤ β_r * (‖z * T_hat (k + 1)‖ + ‖T_hat (k - 1)‖) := by gcongr; exact norm_add_le _ _
        _ = β_r * (‖T_hat (k + 1)‖ + ‖T_hat (k - 1)‖) := by rw [norm_mul, hz_norm, one_mul]
    have h2_in : (2 : Fin d) ∈ mid := by
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, fin_val_two hd5]; omega
    have hm2_in : (-2 : Fin d) ∈ mid := by
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, fin_val_neg_two hd5]; omega
    have hT_max : ∀ k ∈ mid, ‖T_hat k‖ ≤ (β_r / (4 - β_r)) * ‖T_hat 1‖ := by
      have hne_mid : mid.Nonempty := ⟨2, h2_in⟩
      obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image mid (fun k => ‖T_hat k‖) hne_mid
      have hM_le : 4 * ‖T_hat k0‖ ≤ β_r * (max ‖T_hat k0‖ ‖T_hat 1‖ + max ‖T_hat k0‖ ‖T_hat 1‖) := by
        have hk0_rec := hT_norm_rec k0 hk0_mem
        have hk0_bounds := (Finset.mem_filter.mp hk0_mem).2
        have hp_le : ‖T_hat (k0 + 1)‖ ≤ max ‖T_hat k0‖ ‖T_hat 1‖ := by
          by_cases htop : k0.val = d - 2
          · have : k0 + 1 = -1 := Fin.ext (by
              rw [Fin.val_add, fin_val_one hd5, fin_val_neg_one hd5, Nat.mod_eq_of_lt (by omega)]; omega)
            rw [this, hT_m1, norm_mul, hz_norm, one_mul]
            exact le_max_right _ _
          · have hmem : k0 + 1 ∈ mid := by
              simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Fin.val_add, fin_val_one hd5, Nat.mod_eq_of_lt (by omega)]; omega
            exact le_trans (hk0_max _ hmem) (le_max_left _ _)
        have hm_le : ‖T_hat (k0 - 1)‖ ≤ max ‖T_hat k0‖ ‖T_hat 1‖ := by
          by_cases hbot : k0.val = 2
          · have : k0 - 1 = 1 := Fin.ext (by
              rw [Fin.val_sub, fin_val_one hd5]
              have : d - 1 + k0.val = d + (k0.val - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega)
            rw [this]; exact le_max_right _ _
          · have hmem : k0 - 1 ∈ mid := by
              simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Fin.val_sub, fin_val_one hd5]
              have hk0lt := k0.isLt
              have : d - 1 + k0.val = d + (k0.val - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
            exact le_trans (hk0_max _ hmem) (le_max_left _ _)
        have : ‖T_hat (k0 + 1)‖ + ‖T_hat (k0 - 1)‖ ≤ max ‖T_hat k0‖ ‖T_hat 1‖ + max ‖T_hat k0‖ ‖T_hat 1‖ :=
          add_le_add hp_le hm_le
        calc 4 * ‖T_hat k0‖ ≤ β_r * (‖T_hat (k0 + 1)‖ + ‖T_hat (k0 - 1)‖) := hk0_rec
          _ ≤ β_r * (max ‖T_hat k0‖ ‖T_hat 1‖ + max ‖T_hat k0‖ ‖T_hat 1‖) := by gcongr
      -- Wait: if ‖T_hat k0‖ ≤ ‖T_hat 1‖, tighten at k0: at least ONE of k0+1 or k0-1 is in mid (since d >= 7)!
      have hM_tight : (4 - β_r) * ‖T_hat k0‖ ≤ β_r * ‖T_hat 1‖ := by
        by_cases hle : ‖T_hat 1‖ ≤ ‖T_hat k0‖
        · rw [max_eq_left hle] at hM_le
          have : ‖T_hat k0‖ = 0 := by nlinarith [norm_nonneg (T_hat k0)]
          rw [this, mul_zero]; positivity
        · push Not at hle
          -- Since d >= 7, k0 cannot be BOTH 2 and d-2, so at least one of k0+1, k0-1 is in mid!
          have hk0_bounds := (Finset.mem_filter.mp hk0_mem).2
          have hk0_rec := hT_norm_rec k0 hk0_mem
          by_cases hbot : k0.val = 2
          · have hp_mem : k0 + 1 ∈ mid := by
              simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Fin.val_add, fin_val_one hd5, Nat.mod_eq_of_lt (by omega)]; omega
            have hm_eq : k0 - 1 = 1 := Fin.ext (by
              rw [Fin.val_sub, fin_val_one hd5]
              have : d - 1 + k0.val = d + (k0.val - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega)
            have hp_le := hk0_max _ hp_mem
            rw [hm_eq] at hk0_rec
            nlinarith
          · have hm_mem : k0 - 1 ∈ mid := by
              simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Fin.val_sub, fin_val_one hd5]
              have hk0lt := k0.isLt
              have : d - 1 + k0.val = d + (k0.val - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
            have hm_le := hk0_max _ hm_mem
            have hp_le : ‖T_hat (k0 + 1)‖ ≤ ‖T_hat 1‖ := by
              by_cases htop : k0.val = d - 2
              · have : k0 + 1 = -1 := Fin.ext (by
                  rw [Fin.val_add, fin_val_one hd5, fin_val_neg_one hd5, Nat.mod_eq_of_lt (by omega)]; omega)
                rw [this, hT_m1, norm_mul, hz_norm, one_mul]
              · have hp_mem : k0 + 1 ∈ mid := by
                  simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [Fin.val_add, fin_val_one hd5, Nat.mod_eq_of_lt (by omega)]; omega
                exact le_trans (hk0_max _ hp_mem) hle.le
            nlinarith
      intro k hk
      have hkle := hk0_max k hk
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    -- Bound 2: ∑_{k ∈ mid} ‖T_hat k‖ ≤ (β_r / (2 - β_r)) * ‖T_hat 1‖
    have hT_sum_le : ∑ k ∈ mid, ‖T_hat k‖ ≤ (β_r / (2 - β_r)) * ‖T_hat 1‖ := by
      have htot := Finset.sum_le_sum (s := mid) (fun k hk => hT_norm_rec k hk)
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at htot
      have hshift_plus : ∑ k ∈ mid, ‖T_hat (k + 1)‖ = (∑ k ∈ mid, ‖T_hat k‖) - ‖T_hat 2‖ + ‖T_hat 1‖ := by
        have himg : mid.image (fun k : Fin d => k + 1) = insert (-1) (mid.erase 2) := by
          ext x
          simp only [Finset.mem_image, mid, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨k, ⟨hk2, hkd2⟩, rfl⟩
            have hkv : (k + 1).val = k.val + 1 := by
              rw [Fin.val_add, fin_val_one hd5, Nat.mod_eq_of_lt (by omega)]
            by_cases htop : k.val = d - 2
            · left; exact Fin.ext (by rw [hkv, fin_val_neg_one hd5]; omega)
            · right; refine ⟨fun h => by have := congr_arg Fin.val h; rw [hkv, fin_val_two hd5] at this; omega,
                by rw [hkv]; omega, by rw [hkv]; omega⟩
          · rintro (rfl | ⟨hne2, hx2, hxd2⟩)
            · refine ⟨-2, by rw [fin_val_neg_two hd5]; omega, by rw [fin_two_eq hd5]; abel⟩
            · refine ⟨x - 1, ?_, by abel⟩
              have hx3 : 3 ≤ x.val := by
                have : x.val ≠ 2 := fun h => hne2 (Fin.ext (by rw [h, fin_val_two hd5]))
                omega
              have hxlt := x.isLt
              rw [Fin.val_sub, fin_val_one hd5]
              have : d - 1 + x.val = d + (x.val - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        rw [← Finset.sum_image (f := fun k => ‖T_hat k‖) (g := fun k : Fin d => k + 1)
          (fun a _ b _ h => add_right_cancel h), himg]
        have hnotmem : (-1 : Fin d) ∉ mid.erase 2 := by
          simp only [Finset.mem_erase, mid, Finset.mem_filter, Finset.mem_univ, true_and,
            fin_val_neg_one hd5]; omega
        rw [Finset.sum_insert hnotmem, Finset.sum_erase_eq_sub h2_in, hT_m1, norm_mul, hz_norm, one_mul]
        ring
      have hshift_minus : ∑ k ∈ mid, ‖T_hat (k - 1)‖ = (∑ k ∈ mid, ‖T_hat k‖) - ‖T_hat (-2)‖ + ‖T_hat 1‖ := by
        have himg : mid.image (fun k : Fin d => k - 1) = insert 1 (mid.erase (-2)) := by
          ext x
          simp only [Finset.mem_image, mid, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨k, ⟨hk2, hkd2⟩, rfl⟩
            have hklt := k.isLt
            have hkv : (k - 1).val = k.val - 1 := by
              rw [Fin.val_sub, fin_val_one hd5]
              have : d - 1 + k.val = d + (k.val - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            by_cases hbot : k.val = 2
            · left; exact Fin.ext (by rw [hkv, fin_val_one hd5]; omega)
            · right; refine ⟨fun h => by have := congr_arg Fin.val h; rw [hkv, fin_val_neg_two hd5] at this; omega,
                by rw [hkv]; omega, by rw [hkv]; omega⟩
          · rintro (rfl | ⟨hne, hx2, hxd2⟩)
            · refine ⟨2, by rw [fin_val_two hd5]; omega, by rw [fin_two_eq hd5]; abel⟩
            · refine ⟨x + 1, ?_, by abel⟩
              have hxlt2 : x.val ≤ d - 3 := by
                have : x.val ≠ d - 2 := fun h => hne (Fin.ext (by rw [h, fin_val_neg_two hd5]))
                omega
              rw [Fin.val_add, fin_val_one hd5, Nat.mod_eq_of_lt (by omega)]; omega
        rw [← Finset.sum_image (f := fun k => ‖T_hat k‖) (g := fun k : Fin d => k - 1)
          (fun a _ b _ h => sub_left_injective h), himg]
        have hnotmem : (1 : Fin d) ∉ mid.erase (-2) := by
          simp only [Finset.mem_erase, mid, Finset.mem_filter, Finset.mem_univ, true_and,
            fin_val_one hd5]; omega
        rw [Finset.sum_insert hnotmem, Finset.sum_erase_eq_sub hm2_in]
        ring
      rw [hshift_plus, hshift_minus] at htot
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith [norm_nonneg (T_hat 2), norm_nonneg (T_hat (-2))]
    -- EQ1 and EQ2 in Fourier space!
    have hchi_sum : ∑ k : Fin d, chi k = if f = 0 then (d : ℂ) else 0 := by
      by_cases hf0 : f = 0
      · subst hf0
        have : ∀ k : Fin d, chi k = 1 := fun k => by dsimp [chi, z]; simp
        simp [this]
      · simp only [hf0, ↓reduceIte]
        have hz_ne1 : z ≠ 1 := by
          dsimp [z]
          have hflt := f.isLt
          have hfpos : 0 < f.val := by
            have : f.val ≠ 0 := fun h => hf0 (Fin.ext h)
            omega
          intro heq
          dsimp [ω] at heq
          rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
          obtain ⟨n, hn⟩ := heq
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hmul : ((f.val : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I) =
              (n : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hn
          have hfd : (f.val : ℂ) / (d : ℂ) = (n : ℂ) :=
            mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hmul
          have hfn : (f.val : ℂ) = (n : ℂ) * (d : ℂ) := by field_simp [hdC] at hfd; linear_combination hfd
          have hre := congr_arg Complex.re hfn
          simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
            Complex.natCast_im, mul_zero, sub_zero] at hre
          have hf_int : (f.val : ℤ) = n * (d : ℤ) := by
            have : ((f.val : ℤ) : ℝ) = ((n * (d : ℤ) : ℤ) : ℝ) := by push_cast; exact hre
            exact_mod_cast this
          have : 0 < n := by nlinarith
          nlinarith
        have hgeom : ∑ k : Fin d, z ^ k.val = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun n => z ^ n) d, geom_sum_eq hz_ne1, hzd, sub_self, zero_div]
        exact hgeom
    let e1_u : ℂ := ((2 * (d : ℂ) - 10 - (β_r : ℂ)) - (2 + (β_r : ℂ)) * z) +
      (if f = 0 then 2 * (d : ℂ) else 0)
    have hEQ1 : e1_u * u_hat = 2 * (T_hat 1 + ∑ k ∈ mid, chi k * T_hat k) := by
      -- From q a = -2 * (S a (a + 1) + ∑_{k ∈ mid} S a (a - k))
      have hq_def : ∀ a : Fin d, q a = -2 * (S (a + 1) a + ∑ k ∈ mid, S a (a - k)) := by
        intro a
        dsimp only [q, rowS]
        let e : Fin d ≃ Fin d :=
          { toFun := fun k => a - k
            invFun := fun j => a - j
            left_inv := fun k => sub_sub_cancel a k
            right_inv := fun j => sub_sub_cancel a j }
        rw [← Equiv.sum_comp e (fun j => S a j)]
        let P := fun k : Fin d => 2 ≤ k.val ∧ k.val ≤ d - 2
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
        have hnot : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬P k), S a (e k) =
            S a a + S a (a - 1) + S a (a + 1) := by
          have hset : Finset.univ.filter (fun k : Fin d => ¬P k) = {0, 1, -1} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, P]
            have hklt := k.isLt
            constructor
            · intro h
              by_cases h0 : k.val = 0
              · left; exact Fin.ext h0
              · by_cases h1 : k.val = 1
                · right; left; exact Fin.ext (by rw [h1, fin_val_one hd5])
                · right; right; exact Fin.ext (by rw [fin_val_neg_one hd5]; omega)
            · rintro (rfl | rfl | rfl)
              · simp
              · rw [fin_val_one hd5]; omega
              · rw [fin_val_neg_one hd5]; omega
          rw [hset]
          have h01 : (0 : Fin d) ≠ 1 := by
            intro h; have hv := congr_arg Fin.val h; rw [fin_val_one hd5] at hv; exact Nat.zero_ne_one hv
          have h0m1 : (0 : Fin d) ≠ -1 := by
            intro h; apply h01; exact (neg_eq_zero.mp h.symm).symm
          have h1m1 : (1 : Fin d) ≠ -1 := by
            intro h
            have h2 : (2 : Fin d) = 0 := by
              rw [fin_two_eq hd5]; calc (1 : Fin d) + 1 = -1 + 1 := by rw [← h]
                _ = 0 := neg_add_cancel 1
            have hv := congr_arg Fin.val h2; rw [fin_val_two hd5] at hv; exact (show (2 : ℕ) ≠ 0 by omega) hv
          rw [Finset.sum_insert (by simp [h01, h0m1]), Finset.sum_insert (by simp [h1m1]),
            Finset.sum_singleton]
          dsimp [e]
          rw [sub_zero, sub_neg_eq_add]
          ring
        rw [hnot, hdiag a, zero_add, hsym a (a - 1), hsym a (a + 1)]
        simp only [P, e, mid, Equiv.coe_fn_mk]
        ring
      have hq_hat_eq : q_hat = -2 * (S_hat 1 + ∑ k ∈ mid, chi k * S_hat k) := by
        dsimp [q_hat]
        have h1 : ∑ a : Fin d, chi a * q a =
            -2 * (∑ a : Fin d, chi a * S (a + 1) a + ∑ a : Fin d, chi a * ∑ k ∈ mid, S a (a - k)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [hq_def a]
          ring
        rw [h1]
        congr 1
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        dsimp [S_hat]
        rw [Finset.mul_sum]
        let e : Fin d ≃ Fin d := Equiv.addRight k
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl
        intro b _
        dsimp [e]
        rw [add_sub_cancel_right, hchi_add]
        ring
      -- Express S_hat in terms of T_hat and u_hat!
      have hS_from_T : ∀ k : Fin d, S_hat k = T_hat k - (1 + (chi k)⁻¹) * u_hat := fun k => by
        dsimp [T_hat]; ring
      have hmid_card : mid.card = d - 3 := by
        have hcompl : (Finset.univ.filter (fun k : Fin d => ¬(2 ≤ k.val ∧ k.val ≤ d - 2))).card = 3 := by
          have hset : Finset.univ.filter (fun k : Fin d => ¬(2 ≤ k.val ∧ k.val ≤ d - 2)) = {0, 1, -1} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            have hklt := k.isLt
            constructor
            · intro h
              by_cases h0 : k.val = 0
              · left; exact Fin.ext h0
              · by_cases h1 : k.val = 1
                · right; left; exact Fin.ext (by rw [h1, fin_val_one hd5])
                · right; right; exact Fin.ext (by rw [fin_val_neg_one hd5]; omega)
            · rintro (rfl | rfl | rfl)
              · simp
              · rw [fin_val_one hd5]; omega
              · rw [fin_val_neg_one hd5]; omega
          rw [hset]
          have h01 : (0 : Fin d) ≠ 1 := by
            intro h; have hv := congr_arg Fin.val h; rw [fin_val_one hd5] at hv; exact Nat.zero_ne_one hv
          have h0m1 : (0 : Fin d) ≠ -1 := by
            intro h; apply h01; exact (neg_eq_zero.mp h.symm).symm
          have h1m1 : (1 : Fin d) ≠ -1 := by
            intro h
            have h2 : (2 : Fin d) = 0 := by
              rw [fin_two_eq hd5]; calc (1 : Fin d) + 1 = -1 + 1 := by rw [← h]
                _ = 0 := neg_add_cancel 1
            have hv := congr_arg Fin.val h2; rw [fin_val_two hd5] at hv; exact (show (2 : ℕ) ≠ 0 by omega) hv
          rw [Finset.card_insert_of_notMem (by simp [h01, h0m1]),
            Finset.card_insert_of_notMem (by simp [h1m1]), Finset.card_singleton]
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
          (p := fun k : Fin d => 2 ≤ k.val ∧ k.val ≤ d - 2)
        rw [Finset.card_univ, Fintype.card_fin, hcompl] at htot
        dsimp [mid]; omega
      have hsum_chi_mid : ∑ k ∈ mid, chi k = (if f = 0 then (d : ℂ) else 0) - 1 - z - z⁻¹ := by
        have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
          (fun k : Fin d => 2 ≤ k.val ∧ k.val ≤ d - 2) (f := chi)
        have hset : Finset.univ.filter (fun k : Fin d => ¬(2 ≤ k.val ∧ k.val ≤ d - 2)) = {0, 1, -1} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          have hklt := k.isLt
          constructor
          · intro h
            by_cases h0 : k.val = 0
            · left; exact Fin.ext h0
            · by_cases h1 : k.val = 1
              · right; left; exact Fin.ext (by rw [h1, fin_val_one hd5])
              · right; right; exact Fin.ext (by rw [fin_val_neg_one hd5]; omega)
          · rintro (rfl | rfl | rfl)
            · simp
            · rw [fin_val_one hd5]; omega
            · rw [fin_val_neg_one hd5]; omega
        rw [hset, hchi_sum] at htot
        have h01 : (0 : Fin d) ≠ 1 := by
          intro h; have hv := congr_arg Fin.val h; rw [fin_val_one hd5] at hv; exact Nat.zero_ne_one hv
        have h0m1 : (0 : Fin d) ≠ -1 := by
          intro h; apply h01; exact (neg_eq_zero.mp h.symm).symm
        have h1m1 : (1 : Fin d) ≠ -1 := by
          intro h
          have h2 : (2 : Fin d) = 0 := by
            rw [fin_two_eq hd5]; calc (1 : Fin d) + 1 = -1 + 1 := by rw [← h]
              _ = 0 := neg_add_cancel 1
          have hv := congr_arg Fin.val h2; rw [fin_val_two hd5] at hv; exact (show (2 : ℕ) ≠ 0 by omega) hv
        rw [Finset.sum_insert (by simp [h01, h0m1]), Finset.sum_insert (by simp [h1m1]),
          Finset.sum_singleton, hchi_zero, hchi_one, hchi_neg 1, hchi_one] at htot
        linear_combination htot
      have hmid_sub : ∑ k ∈ mid, chi k * S_hat k =
          (∑ k ∈ mid, chi k * T_hat k) -
          (((d - 3 : ℕ) : ℂ) + ((if f = 0 then (d : ℂ) else 0) - 1 - z - z⁻¹)) * u_hat := by
        have hterm : ∀ k ∈ mid, chi k * S_hat k = chi k * T_hat k - (chi k + 1) * u_hat := by
          intro k _
          rw [hS_from_T k]
          have hne : chi k ≠ 0 := by
            intro h0; have := hchi_norm k; rw [h0, norm_zero] at this; norm_num at this
          have hmul : chi k * (chi k)⁻¹ = 1 := mul_inv_cancel₀ hne
          linear_combination -u_hat * hmul
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Finset.sum_add_distrib, hsum_chi_mid, Finset.sum_const, hmid_card, nsmul_eq_mul, mul_one]
        ring
      rw [hS_from_T 1, hchi_one, hmid_sub] at hq_hat_eq
      rw [← hu_eq] at hq_hat_eq
      have hd3_cast : ((d - 3 : ℕ) : ℂ) = (d : ℂ) - 3 := by
        have : (d - 3) + 3 = d := by omega
        have hcast : (((d - 3) + 3 : ℕ) : ℂ) = (d : ℂ) := by rw [this]
        push_cast at hcast
        linear_combination hcast
      rw [hd3_cast] at hq_hat_eq
      dsimp only [e1_u]
      by_cases hf0 : f = 0 <;> simp only [hf0, ↓reduceIte] at hq_hat_eq ⊢ <;> linear_combination -hq_hat_eq
    -- EQ2: (2 * z⁻¹ + c_a + c_am1 * z) * u_hat + (2 * T_hat 1 + β * z * T_hat 2) = 0
    let c_a : ℝ := (d : ℝ) * (3 * (d : ℝ) - 4) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)
    let c_am1 : ℝ := -(((d - 2 : ℕ) : ℝ) ^ 2) / (2 * ((d - 1 : ℕ) : ℝ) ^ 2)
    let e2_u : ℂ := 2 * z⁻¹ + (c_a : ℂ) + (c_am1 : ℂ) * z
    have hEQ2 : e2_u * u_hat + (2 * T_hat 1 + (β_r : ℂ) * z * T_hat 2) = 0 := by
      have hsum0 : ∑ a : Fin d, chi a *
          (q (a + 1) + ((2 - (β_r : ℂ)) / 2) * q a + (β_r : ℂ) * S (a + 1) (a - 1) +
            2 * S (a + 1) a) = 0 :=
        Finset.sum_eq_zero (fun a _ => by rw [hadj a, mul_zero])
      have hq_shift : ∑ a : Fin d, chi a * q (a + 1) = z⁻¹ * q_hat := by
        dsimp [q_hat]
        let e : Fin d ≃ Fin d := Equiv.addRight (-1 : Fin d)
        rw [← Equiv.sum_comp e, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        dsimp [e]
        have h1 : a + -1 + 1 = a := by abel
        rw [h1, hchi_add, hchi_neg 1, hchi_one]
        ring
      have hS2_shift : ∑ a : Fin d, chi a * S (a + 1) (a - 1) = z * S_hat 2 := by
        dsimp [S_hat]
        let e : Fin d ≃ Fin d := Equiv.addRight (1 : Fin d)
        rw [← Equiv.sum_comp e, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        dsimp [e]
        have h1 : b + 1 + 1 = b + 2 := by rw [fin_two_eq hd5]; abel
        have h2 : b + 1 - 1 = b := by abel
        rw [h1, h2, hchi_add, hchi_one]
        ring
      have hS1_eq : ∑ a : Fin d, chi a * S (a + 1) a = S_hat 1 := rfl
      have hcomb : z⁻¹ * q_hat + ((2 - (β_r : ℂ)) / 2) * q_hat +
          (β_r : ℂ) * (z * S_hat 2) + 2 * S_hat 1 = 0 := by
        rw [← hq_shift, ← hS2_shift, ← hS1_eq]
        dsimp [q_hat]
        rw [← hsum0]
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        have h1 : ∑ x : Fin d, (2 - (β_r : ℂ)) / 2 * (chi x * q x) =
            ∑ x : Fin d, chi x * ((2 - (β_r : ℂ)) / 2 * q x) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        have h2 : ∑ x : Fin d, (β_r : ℂ) * (chi x * S (x + 1) (x - 1)) =
            ∑ x : Fin d, chi x * ((β_r : ℂ) * S (x + 1) (x - 1)) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        have h3 : ∑ x : Fin d, 2 * (chi x * S (x + 1) x) =
            ∑ x : Fin d, chi x * (2 * S (x + 1) x) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1, h2, h3]
      have hS1_T : S_hat 1 = T_hat 1 - (1 + z⁻¹) * u_hat := by
        dsimp [T_hat]; rw [hchi_one]; ring
      have hS2_T : S_hat 2 = T_hat 2 - (1 + (z ^ 2)⁻¹) * u_hat := by
        dsimp [T_hat]
        have hchi2 : chi 2 = z ^ 2 := by dsimp [chi]; rw [Nat.mod_eq_of_lt (by omega : 2 < d)]
        rw [hchi2]; ring
      rw [← hu_eq, hS1_T, hS2_T] at hcomb
      have hc_a_eq : (β_r : ℂ) + ((2 - (β_r : ℂ)) / 2) * (4 + (β_r : ℂ)) - 2 = (c_a : ℂ) := by
        have hd1C : ((d - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
        have hd1_eq : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
          have : (d - 1) + 1 = d := by omega
          have hcast : (((d - 1) + 1 : ℕ) : ℂ) = (d : ℂ) := by rw [this]
          push_cast at hcast; linear_combination hcast
        have hd2_eq : ((d - 2 : ℕ) : ℂ) = (d : ℂ) - 2 := by
          have : (d - 2) + 2 = d := by omega
          have hcast : (((d - 2) + 2 : ℕ) : ℂ) = (d : ℂ) := by rw [this]
          push_cast at hcast; linear_combination hcast
        dsimp only [c_a, β_r]
        push_cast
        field_simp [hd1C]
        rw [hd1_eq, hd2_eq]
        ring
      have hc_am1_eq : ((2 - (β_r : ℂ)) / 2) * (β_r : ℂ) - (β_r : ℂ) = (c_am1 : ℂ) := by
        have hd1C : ((d - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
        dsimp only [c_am1, β_r]
        push_cast
        field_simp [hd1C]
        ring
      have hz_alg : z * (z ^ 2)⁻¹ = z⁻¹ := by field_simp [hz_ne]
      have hz_alg2 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz_ne
      dsimp only [e2_u]
      rw [← hc_a_eq, ← hc_am1_eq]
      linear_combination hcomb + (β_r : ℂ) * u_hat * hz_alg - (β_r : ℂ) * u_hat * hz_alg2
    have hT2_le : ‖T_hat 2‖ ≤ (β_r / (4 - β_r)) * ‖T_hat 1‖ :=
      hT_max 2 (by simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, fin_val_two hd5]; omega)
    have hu_zero : u_hat = 0 := by
      have hmid_norm : ‖∑ k ∈ mid, chi k * T_hat k‖ ≤ (β_r / (2 - β_r)) * ‖T_hat 1‖ := by
        calc ‖∑ k ∈ mid, chi k * T_hat k‖
            ≤ ∑ k ∈ mid, ‖chi k * T_hat k‖ := norm_sum_le _ _
          _ = ∑ k ∈ mid, ‖T_hat k‖ := Finset.sum_congr rfl (fun k _ => by rw [norm_mul, hchi_norm, one_mul])
          _ ≤ (β_r / (2 - β_r)) * ‖T_hat 1‖ := hT_sum_le
      exact ge7_u_hat_zero d hd z u_hat (T_hat 1) (T_hat 2) (∑ k ∈ mid, chi k * T_hat k)
        (decide (f = 0)) hz_norm hz_ne hT2_le hmid_norm
        (by simpa [e1_u, β_r, Complex.ofReal_div] using hEQ1)
        (by simpa [e2_u, β_r, c_a, c_am1, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat] using hEQ2)
    have hT1_zero : T_hat 1 = 0 := by
      rw [hu_zero, mul_zero, zero_add] at hEQ2
      have h2eq : 2 * T_hat 1 = -((β_r : ℂ) * z * T_hat 2) := by linear_combination hEQ2
      have hn : 2 * ‖T_hat 1‖ = β_r * ‖T_hat 2‖ := by
        have := congr_arg norm h2eq
        rw [norm_mul, Complex.norm_ofNat, norm_neg, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hβ_pos.le, hz_norm, mul_one] at this
        exact this
      have hle : β_r * ‖T_hat 2‖ ≤ (β_r ^ 2 / (4 - β_r)) * ‖T_hat 1‖ := by
        calc β_r * ‖T_hat 2‖ ≤ β_r * ((β_r / (4 - β_r)) * ‖T_hat 1‖) := mul_le_mul_of_nonneg_left hT2_le hβ_pos.le
          _ = (β_r ^ 2 / (4 - β_r)) * ‖T_hat 1‖ := by ring
      have hlt : β_r ^ 2 / (4 - β_r) < 2 := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      have h0 : ‖T_hat 1‖ = 0 := by nlinarith [norm_nonneg (T_hat 1)]
      exact norm_eq_zero.mp h0
    have hT_mid_zero : ∀ k ∈ mid, T_hat k = 0 := by
      intro k hk
      have hle : ‖T_hat k‖ ≤ 0 := by
        have h1 := hT_max k hk
        rw [hT1_zero, norm_zero, mul_zero] at h1
        exact h1
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    intro k
    rw [← show S_hat k = ∑ b : Fin d, ω ^ (f.val * b.val) * S (b + k) b from by
      dsimp [S_hat]; apply Finset.sum_congr rfl; intro b _; rw [hchi_eq]]
    have hS_eq_T : S_hat k = T_hat k := by dsimp [T_hat]; rw [hu_zero, mul_zero, add_zero]
    rw [hS_eq_T]
    by_cases hk0 : k = 0
    · subst hk0
      rw [← hS_eq_T]
      dsimp [S_hat]
      exact Finset.sum_eq_zero (fun b _ => by rw [add_zero, hdiag b, mul_zero])
    · have hklt := k.isLt
      have hkpos : 1 ≤ k.val := by
        have : k.val ≠ 0 := fun h => hk0 (Fin.ext h); omega
      by_cases hk1 : k.val = 1
      · have : k = 1 := Fin.ext (by rw [hk1, fin_val_one hd5])
        rw [this, hT1_zero]
      · by_cases hkd1 : k.val = d - 1
        · have : k = -1 := Fin.ext (by rw [hkd1, fin_val_neg_one hd5])
          rw [this, hT_m1, hT1_zero, mul_zero]
        · exact hT_mid_zero k (by simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
  -- Apply DFT inversion for each k!
  ext a b
  simp only [Matrix.zero_apply]
  have h0 := dft_zero_implies_zero (by omega) (fun x : Fin d => S (x + (a - b)) x)
    (fun f => hShat_zero f (a - b)) b
  have hba : b + (a - b) = a := by abel
  rw [hba] at h0
  exact h0

private lemma hR_ge5 {d : ℕ} (hd : 5 ≤ d)
    (Y : Matrix (Fin d) (Fin d) ℂ) (hdiag : ∀ i, Y i i = 0)
    (htr : ∀ m n : Fin d, m ≠ n →
      Matrix.trace (Y * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) = 0) :
    Y = 0 := by
  have : NeZero d := ⟨by omega⟩
  let S : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ)⁻¹ • (Y + Y.transpose)
  let K : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ)⁻¹ • (Y - Y.transpose)
  have htrT : ∀ m n : Fin d, m ≠ n →
      Matrix.trace (Y.transpose * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) = 0 := by
    intro m n hmn
    rw [trace_Y_transpose]
    exact htr n m hmn.symm
  have hK_zero : K = 0 := by
    apply skew_eq_zero hd K
    · intro i; simp [K, hdiag i]
    · intro i j; simp [K]; ring
    · intro m n hmn
      dsimp only [K]
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub,
        htr m n hmn, htrT m n hmn, sub_self, smul_zero]
  have hS_diag : ∀ i, S i i = 0 := fun i => by simp [S, hdiag i]
  have hS_sym : ∀ i j, S i j = S j i := fun i j => by simp [S]; ring
  have hS_tr : ∀ m n : Fin d, m ≠ n →
      Matrix.trace (S * (A0_mat d m * A1h_mat d n + A1h_mat d m * A0_mat d n)) = 0 := by
    intro m n hmn
    dsimp only [S]
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.trace_add,
      htr m n hmn, htrT m n hmn, add_zero, smul_zero]
  have hS_zero : S = 0 := by
    by_cases hd5 : d = 5
    · subst hd5; exact sym_eq_zero_d5 S hS_diag hS_sym hS_tr
    · by_cases hd6 : d = 6
      · subst hd6; exact sym_eq_zero_d6 S hS_diag hS_sym hS_tr
      · exact sym_eq_zero_ge7 (by omega) S hS_diag hS_sym hS_tr
  ext i j
  have h1 : Y i j = S i j + K i j := by simp [S, K]; ring
  rw [h1, hS_zero, hK_zero]
  simp

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  by_cases h3 : d = 3
  · subst h3; exact case_d3
  · by_cases h4 : d = 4
    · subst h4; exact case_d4
    · exact perturbation_lemma (by omega) (hR_ge5 (by omega))
