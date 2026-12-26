import AritmetickaGeneze.Root
set_option Elab.async false
-- SOURCE ag/TASA/W10Rank.lean

section



namespace TASA

section W10Rank
-- R: reusable rank certificate; witnesses may use this independently.
theorem rank_of_split_factor {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin r) ℚ)
    (C L : Matrix (Fin r) (Fin n) ℚ)
    (R : Matrix (Fin n) (Fin r) ℚ)
    (hA : A = B*C) (hL : L*B=1) (hR : C*R=1) :
    Module.finrank ℚ (LinearMap.range A.mulVecLin) = r := by
  have hl : L.mulVecLin.comp B.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hL, Matrix.mulVecLin_one]
  have hr : C.mulVecLin.comp R.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hR, Matrix.mulVecLin_one]
  have hleft (x : Fin r → ℚ) : L.mulVecLin (B.mulVecLin x) = x :=
    congrArg (fun f : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) => f x) hl
  have hright (x : Fin r → ℚ) : C.mulVecLin (R.mulVecLin x) = x :=
    congrArg (fun f : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) => f x) hr
  have hi : Function.Injective B.mulVecLin := by
    intro x y h
    calc
      x = L.mulVecLin (B.mulVecLin x) := (hleft x).symm
      _ = L.mulVecLin (B.mulVecLin y) := congrArg L.mulVecLin h
      _ = y := hleft y
  have he : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin := by
    rw [hA, Matrix.mulVecLin_mul]
    ext y
    change (∃ x, B.mulVecLin (C.mulVecLin x) = y) ↔ (∃ z, B.mulVecLin z = y)
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨C.mulVecLin x,hx⟩
    · rintro ⟨z,hz⟩
      exact ⟨R.mulVecLin z, by rw [hright, hz]⟩
  rw [he, LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]

abbrev Mat16Q := Matrix (Fin 16) (Fin 16) ℚ

-- Row-major coordinates of the commutator with the (3,1) Jordan generator.
def W10_flat (a : Mat4Q) : Fin 16 → ℚ :=
  fun i => a ⟨i.val/4, by omega⟩ ⟨i.val%4, by omega⟩

def W10_Jad : Mat16Q := !![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
  -1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0;
  0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxHeartbeats 0 in
theorem W10_Jad_action (a : Mat4Q) :
    Matrix.mulVec W10_Jad (W10_flat a) = W10_flat (W10_ad W4_Jordan a) := by
  funext i
  have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := by decide
  fin_cases i <;> norm_num [W10_Jad, W10_flat, W10_ad, W4_Jordan,
    Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;> (try rw [h2]) <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_rank1 :
    Module.finrank ℚ (LinearMap.range (W10_Jad^1).mulVecLin) = 10 := by
  rw [pow_one]
  let B : Matrix (Fin 16) (Fin 10) ℚ := !![0,0,1,0,0,0,0,0,0,0;
  -1,0,0,1,0,0,0,0,0,0;
  0,-1,0,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,1,0,0,0,0;
  0,0,-1,0,0,0,1,0,0,0;
  0,0,0,-1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,-1,0,0,0,0;
  0,0,0,0,0,0,-1,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-1,0;
  0,0,0,0,0,0,0,0,0,-1;
  0,0,0,0,0,0,0,0,0,0]
  let C : Matrix (Fin 10) (Fin 16) ℚ := !![1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0;
  0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
  let L : Matrix (Fin 10) (Fin 16) ℚ := !![0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0;
  0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0;
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
  1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0]
  let R : Matrix (Fin 16) (Fin 10) ℚ := !![1,0,0,0,0,0,0,0,0,0;
  0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,1,0,0,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,1,0,0,0;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,1,0,0;
  0,0,0,0,0,0,0,0,1,0;
  0,0,0,0,0,0,0,0,0,1;
  0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0]
  apply rank_of_split_factor W10_Jad B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W10_Jad, B, C, L, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

private def W10_JadP2 : Mat16Q := !![0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,-2,0,0,0,0,1,0,0,0,0,0,0;
  1,0,0,0,0,-2,0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,-2,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_power2 : W10_Jad^2 = W10_JadP2 := by
  rw [pow_succ, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W10_Jad, W10_JadP2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_rank2 :
    Module.finrank ℚ (LinearMap.range (W10_Jad^2).mulVecLin) = 6 := by
  rw [W10_Jad_power2]
  let B : Matrix (Fin 16) (Fin 6) ℚ := !![0,0,1,0,0,0;
  0,-2,0,1,0,0;
  1,0,0,0,0,0;
  0,0,0,0,1,0;
  0,0,0,0,0,0;
  0,0,-2,0,0,0;
  0,1,0,-2,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,1,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,1;
  0,0,0,0,0,0]
  let C : Matrix (Fin 6) (Fin 16) ℚ := !![1,0,0,0,0,-2,0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
  let L : Matrix (Fin 6) (Fin 16) ℚ := !![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,(-2/3),0,0,0,0,(-1/3),0,0,0,0,0,0,0,0,0;
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,(-1/3),0,0,0,0,(-2/3),0,0,0,0,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
  let R : Matrix (Fin 16) (Fin 6) ℚ := !![1,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,1,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,1,0,0,0;
  0,0,0,1,0,0;
  0,0,0,0,0,0;
  0,0,0,0,1,0;
  0,0,0,0,0,1;
  0,0,0,0,0,0;
  0,0,0,0,0,0;
  0,0,0,0,0,0]
  apply rank_of_split_factor W10_JadP2 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W10_JadP2, B, C, L, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

private def W10_JadP3 : Mat16Q := !![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-3,0,0,0,0,0,0,0;
  0,0,0,0,3,0,0,0,0,-3,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_power3 : W10_Jad^3 = W10_JadP3 := by
  rw [pow_succ, W10_Jad_power2]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W10_Jad, W10_JadP2, W10_JadP3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_rank3 :
    Module.finrank ℚ (LinearMap.range (W10_Jad^3).mulVecLin) = 2 := by
  rw [W10_Jad_power3]
  let B : Matrix (Fin 16) (Fin 2) ℚ := !![0,0;
  0,-3;
  3,0;
  0,0;
  0,0;
  0,0;
  0,3;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0]
  let C : Matrix (Fin 2) (Fin 16) ℚ := !![0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
  let L : Matrix (Fin 2) (Fin 16) ℚ := !![0,0,(1/3),0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,(-1/3),0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let R : Matrix (Fin 16) (Fin 2) ℚ := !![0,0;
  0,0;
  0,0;
  0,0;
  1,0;
  0,0;
  0,0;
  0,0;
  0,1;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0]
  apply rank_of_split_factor W10_JadP3 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W10_JadP3, B, C, L, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

private def W10_JadP4 : Mat16Q := !![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_power4 : W10_Jad^4 = W10_JadP4 := by
  rw [pow_succ, W10_Jad_power3]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W10_Jad, W10_JadP2, W10_JadP3, W10_JadP4, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W10_Jad_rank4 :
    Module.finrank ℚ (LinearMap.range (W10_Jad^4).mulVecLin) = 1 := by
  rw [W10_Jad_power4]
  let B : Matrix (Fin 16) (Fin 1) ℚ := !![0;
  0;
  6;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  0]
  let C : Matrix (Fin 1) (Fin 16) ℚ := !![0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
  let L : Matrix (Fin 1) (Fin 16) ℚ := !![0,0,(1/6),0,0,0,0,0,0,0,0,0,0,0,0,0]
  let R : Matrix (Fin 16) (Fin 1) ℚ := !![0;
  0;
  0;
  0;
  0;
  0;
  0;
  0;
  1;
  0;
  0;
  0;
  0;
  0;
  0;
  0]
  apply rank_of_split_factor W10_JadP4 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W10_JadP4, B, C, L, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem W10_Jad_filtration :
    Module.finrank ℚ (LinearMap.range (W10_Jad^1).mulVecLin) = 10 ∧
    Module.finrank ℚ (LinearMap.range (W10_Jad^2).mulVecLin) = 6 ∧
    Module.finrank ℚ (LinearMap.range (W10_Jad^3).mulVecLin) = 2 ∧
    Module.finrank ℚ (LinearMap.range (W10_Jad^4).mulVecLin) = 1 ∧
    W10_Jad^5 = 0 := by
  refine ⟨W10_Jad_rank1,W10_Jad_rank2,W10_Jad_rank3,W10_Jad_rank4,?_⟩
  rw [pow_succ, W10_Jad_power4]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W10_Jad, W10_JadP2, W10_JadP3, W10_JadP4, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

-- M: conjugation transports the Jordan inner derivation to the Pell generator.
theorem Meta_W4_W10_conjugacy (a : Mat4Q) :
    W4_basisInv * W10_ad W4_NQ a * W4_basis =
    W10_ad W4_Jordan (W4_basisInv * a * W4_basis) := by
  have h := W4_basis_inverse.1
  have hj := W4_jordan_conjugacy
  unfold W10_ad
  calc
    W4_basisInv * (W4_NQ*a-a*W4_NQ) * W4_basis =
      (W4_basisInv*W4_NQ*W4_basis)*(W4_basisInv*a*W4_basis) -
      (W4_basisInv*a*W4_basis)*(W4_basisInv*W4_NQ*W4_basis) := by
        simp only [sub_mul, mul_sub]
        congr 1 <;>
          simp only [mul_assoc, ← mul_assoc W4_basis W4_basisInv, h, one_mul]
    _ = _ := by rw [hj]

end W10Rank


end TASA


end


-- SOURCE ag/TASA/W11.lean

section



namespace TASA

section W11
abbrev W11_Mat3 := Matrix (Fin 3) (Fin 3) ℤ
abbrev W11_Mat12 := Matrix (Fin 12) (Fin 12) ℤ

-- Native discrete phase addresses; matrices are derived representations.
def W11_shift (j : ZMod 3) : ZMod 3 := j+1
def W11_reflect (j : ZMod 3) : ZMod 3 := -j

theorem W11_address_certificate :
    (∀ j, W11_reflect (W11_reflect j)=j) ∧
    (∀ j, W11_reflect (W11_shift (W11_reflect j))=j-1) ∧
    W11_reflect 1 ≠ 1 := by decide

def W11_T : W11_Mat3 :=
  fun i j => if (j.val : ZMod 3)=W11_shift (i.val : ZMod 3) then 1 else 0
def W11_R : W11_Mat3 :=
  fun i j => if (j.val : ZMod 3)=W11_reflect (i.val : ZMod 3) then 1 else 0

theorem W11_T_entries : W11_T = !![0,1,0;0,0,1;1,0,0] := by decide
private theorem W11_R_entries : W11_R = !![1,0,0;0,0,1;0,1,0] := by decide

def W11_diff {G : Type*} [AddGroup G] (f : ZMod 3 → G) (j : ZMod 3) : G :=
  f (j+1)-f (j-1)

theorem W11_discrete_polarity {G : Type*} [AddCommGroup G]
    (f : ZMod 3 → G) (j : ZMod 3) :
    W11_diff (f ∘ W11_reflect) (W11_reflect j) = -W11_diff f j := by
  have h1 : W11_reflect (W11_reflect j+1)=j-1 := by
    unfold W11_reflect
    ring
  have h2 : W11_reflect (W11_reflect j-1)=j+1 := by
    unfold W11_reflect
    ring
  simp only [W11_diff, Function.comp_apply, h1, h2]
  abel

def W11_D : W11_Mat3 := W11_T-W11_T.transpose

-- C: independent three-phase certificate.
theorem W11_phase_certificate :
    W11_R*W11_R=1 ∧ W11_T*W11_T.transpose=1 ∧
    W11_T.transpose*W11_T=1 ∧
    W11_R*W11_T*W11_R=W11_T.transpose ∧
    W11_R*W11_D*W11_R= -W11_D ∧ W11_D ≠ 0 := by
  unfold W11_D
  rw [W11_R_entries, W11_T_entries]
  decide

-- R: conjugation by an involution changes odd powers, not even ones.
theorem involution_power_transport {R : Type*} [Ring R]
    (s a : R) (hs : s*s=1) (ha : s*a*s= -a) (k : ℕ) :
    s*a^k*s=(-a)^k := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    calc
      s*a^(k+1)*s = (s*a^k*s)*(s*a*s) := by
        rw [pow_succ]
        simp only [mul_assoc, ← mul_assoc s s, hs, one_mul]
      _ = (-a)^(k+1) := by rw [ih, ha, pow_succ]

-- Independent concrete tensor witness. The same generator is checked locally.
def W11_N : Matrix (Fin 4) (Fin 4) ℤ := !![32,-24,-40,0;
  20,-16,-24,0;
  12,-8,-16,0;
  0,0,0,0]
def W11_A : W11_Mat12 :=
  fun i j => W11_N ⟨i.val/3, by omega⟩ ⟨j.val/3, by omega⟩ *
    W11_D ⟨i.val%3, by omega⟩ ⟨j.val%3, by omega⟩
def W11_J : W11_Mat12 := !![1,0,0,0,0,0,0,0,0,0,0,0;
  0,0,1,0,0,0,0,0,0,0,0,0;
  0,1,0,0,0,0,0,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,1,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,0,0,0,0,1,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,0,0,0;
  0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,1,0,0;
  0,0,0,0,0,0,0,0,0,0,0,1;
  0,0,0,0,0,0,0,0,0,0,1,0]
private def W11_A_explicit : W11_Mat12 := !![0,32,-32,0,-24,24,0,-40,40,0,0,0;
  -32,0,32,24,0,-24,40,0,-40,0,0,0;
  32,-32,0,-24,24,0,-40,40,0,0,0,0;
  0,20,-20,0,-16,16,0,-24,24,0,0,0;
  -20,0,20,16,0,-16,24,0,-24,0,0,0;
  20,-20,0,-16,16,0,-24,24,0,0,0,0;
  0,12,-12,0,-8,8,0,-16,16,0,0,0;
  -12,0,12,8,0,-8,16,0,-16,0,0,0;
  12,-12,0,-8,8,0,-16,16,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0]
private def W11_A_square : W11_Mat12 := !![-128,64,64,128,-64,-64,128,-64,-64,0,0,0;
  64,-128,64,-64,128,-64,-64,128,-64,0,0,0;
  64,64,-128,-64,-64,128,-64,-64,128,0,0,0;
  -64,32,32,64,-32,-32,64,-32,-32,0,0,0;
  32,-64,32,-32,64,-32,-32,64,-32,0,0,0;
  32,32,-64,-32,-32,64,-32,-32,64,0,0,0;
  -64,32,32,64,-32,-32,64,-32,-32,0,0,0;
  32,-64,32,-32,64,-32,-32,64,-32,0,0,0;
  32,32,-64,-32,-32,64,-32,-32,64,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem W11_tensor_certificate :
    W11_J*W11_J=1 ∧ W11_J*W11_A*W11_J= -W11_A ∧
    W11_A*W11_A ≠ 0 ∧ W11_A*W11_A*W11_A=0 := by
  have he : W11_A=W11_A_explicit := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W11_A,W11_A_explicit,W11_N,W11_D,W11_T_entries,Matrix.transpose_apply]
  have h2 : W11_A_explicit*W11_A_explicit=W11_A_square := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W11_A_explicit,W11_A_square,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  rw [he]
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W11_J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]
  · have hh : W11_J*W11_A_explicit*W11_J= -W11_A_explicit := by
      decide
    exact hh
  · rw [h2]
    decide
  · rw [h2]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W11_A_square,W11_A_explicit,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]

theorem W11_tensor_even :
    W11_J*W11_A^2*W11_J=W11_A^2 := by
  have h := involution_power_transport W11_J W11_A
    W11_tensor_certificate.1 W11_tensor_certificate.2.1 2
  simpa only [neg_sq] using h

-- M: optional bridge; W11 checks its generator without invoking W4.
theorem Meta_W4_W11_generator : W11_N=W4_N := by decide

end W11

end TASA


end


-- SOURCE ag/TASA/W11Rank.lean

section



namespace TASA

-- The imported split-factor lemma is general; no W10 witness conclusion is used.
abbrev W11_Mat12Q := Matrix (Fin 12) (Fin 12) ℚ
def W11_AQ : W11_Mat12Q := W11_A.map (fun x : ℤ => (x : ℚ))
private def W11_Q1 : W11_Mat12Q := !![0,32,-32,0,-24,24,0,-40,40,0,0,0;
  -32,0,32,24,0,-24,40,0,-40,0,0,0;
  32,-32,0,-24,24,0,-40,40,0,0,0,0;
  0,20,-20,0,-16,16,0,-24,24,0,0,0;
  -20,0,20,16,0,-16,24,0,-24,0,0,0;
  20,-20,0,-16,16,0,-24,24,0,0,0,0;
  0,12,-12,0,-8,8,0,-16,16,0,0,0;
  -12,0,12,8,0,-8,16,0,-16,0,0,0;
  12,-12,0,-8,8,0,-16,16,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0]
private def W11_Q2 : W11_Mat12Q := !![-128,64,64,128,-64,-64,128,-64,-64,0,0,0;
  64,-128,64,-64,128,-64,-64,128,-64,0,0,0;
  64,64,-128,-64,-64,128,-64,-64,128,0,0,0;
  -64,32,32,64,-32,-32,64,-32,-32,0,0,0;
  32,-64,32,-32,64,-32,-32,64,-32,0,0,0;
  32,32,-64,-32,-32,64,-32,-32,64,0,0,0;
  -64,32,32,64,-32,-32,64,-32,-32,0,0,0;
  32,-64,32,-32,64,-32,-32,64,-32,0,0,0;
  32,32,-64,-32,-32,64,-32,-32,64,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxHeartbeats 0 in
theorem W11_rational_transport : W11_AQ = W11_Q1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W11_AQ,W11_A,W11_Q1,W11_N,W11_D,W11_T_entries,Matrix.transpose_apply,Matrix.map_apply]

set_option maxHeartbeats 0 in
private theorem W11_Q_square : W11_Q1*W11_Q1=W11_Q2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W11_Q1,W11_Q2,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem W11_rank1 :
    Module.finrank ℚ (LinearMap.range (W11_AQ^1).mulVecLin) = 4 := by
  rw [W11_rational_transport, pow_one]
  let B : Matrix (Fin 12) (Fin 4) ℚ := !![0,32,0,-24;
  -32,0,24,0;
  32,-32,-24,24;
  0,20,0,-16;
  -20,0,16,0;
  20,-20,-16,16;
  0,12,0,-8;
  -12,0,8,0;
  12,-12,-8,8;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0]
  let C : Matrix (Fin 4) (Fin 12) ℚ := !![1,0,-1,0,0,0,-2,0,2,0,0,0;
  0,1,-1,0,0,0,0,-2,2,0,0,0;
  0,0,0,1,0,-1,-1,0,1,0,0,0;
  0,0,0,0,1,-1,0,-1,1,0,0,0]
  let L : Matrix (Fin 4) (Fin 12) ℚ := !![0,(-1/2),0,0,(3/4),0,0,0,0,0,0,0;
  (1/2),0,0,(-3/4),0,0,0,0,0,0,0,0;
  0,(-5/8),0,0,1,0,0,0,0,0,0,0;
  (5/8),0,0,-1,0,0,0,0,0,0,0,0]
  let R : Matrix (Fin 12) (Fin 4) ℚ := !![1,0,0,0;
  0,1,0,0;
  0,0,0,0;
  0,0,1,0;
  0,0,0,1;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0;
  0,0,0,0]
  apply rank_of_split_factor W11_Q1 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W11_Q1,B,C,L,R,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem W11_rank2 :
    Module.finrank ℚ (LinearMap.range (W11_AQ^2).mulVecLin) = 2 := by
  rw [W11_rational_transport, pow_two, W11_Q_square]
  let B : Matrix (Fin 12) (Fin 2) ℚ := !![-128,64;
  64,-128;
  64,64;
  -64,32;
  32,-64;
  32,32;
  -64,32;
  32,-64;
  32,32;
  0,0;
  0,0;
  0,0]
  let C : Matrix (Fin 2) (Fin 12) ℚ := !![1,0,-1,-1,0,1,-1,0,1,0,0,0;
  0,1,-1,0,-1,1,0,-1,1,0,0,0]
  let L : Matrix (Fin 2) (Fin 12) ℚ := !![(-1/96),(-1/192),0,0,0,0,0,0,0,0,0,0;
  (-1/192),(-1/96),0,0,0,0,0,0,0,0,0,0]
  let R : Matrix (Fin 12) (Fin 2) ℚ := !![1,0;
  0,1;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0;
  0,0]
  apply rank_of_split_factor W11_Q2 B C L R <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [W11_Q2,B,C,L,R,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]

set_option maxHeartbeats 0 in
theorem W11_rank_filtration :
    Module.finrank ℚ (LinearMap.range (W11_AQ^1).mulVecLin) = 4 ∧
    Module.finrank ℚ (LinearMap.range (W11_AQ^2).mulVecLin) = 2 ∧
    W11_AQ^3 = 0 := by
  refine ⟨W11_rank1,W11_rank2,?_⟩
  rw [W11_rational_transport,pow_succ,pow_two,W11_Q_square]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W11_Q1,W11_Q2,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]

end TASA


end


-- SOURCE ag/TASA/W12.lean

section



namespace TASA

-- W12 is independent of every preceding witness.
abbrev W12_Mat2 (F : Type*) := Matrix (Fin 2) (Fin 2) F
def W12_A {F : Type*} [Ring F] : W12_Mat2 F := !![1,0;0,-1]
def W12_B {F : Type*} [Ring F] : W12_Mat2 F := !![0,1;1,0]

theorem W12_integer_certificate :
    (W12_A : W12_Mat2 ℤ)^2=1 ∧ (W12_B : W12_Mat2 ℤ)^2=1 ∧
    W12_A*W12_B= -(W12_B*W12_A : W12_Mat2 ℤ) ∧
    W12_A*W12_B-W12_B*W12_A=(!![0,2;-2,0] : W12_Mat2 ℤ) ∧
    ((W12_A : W12_Mat2 ℤ)+W12_B)^2=2 := by decide

theorem W12_spectral_polynomials {F : Type*} [CommRing F] (t : F) :
    Matrix.det (t • (1 : W12_Mat2 F)-W12_A)=t^2-1 ∧
    Matrix.det (t • (1 : W12_Mat2 F)-W12_B)=t^2-1 ∧
    Matrix.det (t • (1 : W12_Mat2 F)-(W12_A+W12_B))=t^2-2 := by
  constructor
  · rw [Matrix.det_fin_two]
    simp [W12_A,Matrix.one_apply]
    ring
  constructor
  · rw [Matrix.det_fin_two]
    simp [W12_B,Matrix.one_apply]
    ring
  · rw [Matrix.det_fin_two]
    simp [W12_A,W12_B,Matrix.one_apply]
    ring

private theorem W12_sign {F : Type*} [CommRing F] [IsDomain F]
    (a : F) (ha : a^2=1) : a=1 ∨ a= -1 := by
  have h : (a-1)*(a+1)=0 := by
    calc
      (a-1)*(a+1)=a^2-1 := by ring
      _ = 0 := by rw [ha,sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    calc
      a = (a+1)-1 := by ring
      _ = -1 := by rw [h]; ring

theorem W12_exact_residual {F : Type*} [CommRing F] [IsDomain F]
    (a b : F) (ha : a^2=1) (hb : b^2=1) :
    (a+b)^2-2=2 ∨ (a+b)^2-2= -2 := by
  rcases W12_sign a ha with h | h <;> rcases W12_sign b hb with g | g <;>
    rw [h,g] <;> norm_num

theorem W12_no_additive_spectral {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    (a b c : F) (ha : a^2=1) (hb : b^2=1) (hc : c^2=2) : c ≠ a+b := by
  intro h
  rw [h] at hc
  rcases W12_exact_residual a b ha hb with e | e <;> rw [hc,sub_self] at e <;> norm_num at e

-- Linear expectation, independent of the spectral section.
def W12_average {F : Type*} [CommRing F] (rho X : W12_Mat2 F) : F :=
  Matrix.trace (rho*X)

theorem W12_average_add {F : Type*} [CommRing F] (rho X Y : W12_Mat2 F) :
    W12_average rho (X+Y)=W12_average rho X+W12_average rho Y := by
  simp [W12_average,mul_add,Matrix.trace_add]

theorem W12_no_spectral_section {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    (v : W12_Mat2 F → F)
    (h : ∀ X, Matrix.det (v X • (1 : W12_Mat2 F)-X)=0) :
    v (W12_A+W12_B) ≠ v W12_A+v W12_B := by
  have ha := h W12_A
  have hb := h W12_B
  have hc := h (W12_A+W12_B)
  rw [(W12_spectral_polynomials (v W12_A)).1] at ha
  rw [(W12_spectral_polynomials (v W12_B)).2.1] at hb
  rw [(W12_spectral_polynomials (v (W12_A+W12_B))).2.2] at hc
  exact W12_no_additive_spectral _ _ _ (sub_eq_zero.mp ha) (sub_eq_zero.mp hb) (sub_eq_zero.mp hc)

end TASA


end


-- SOURCE ag/TASA/W13.lean

section



namespace TASA

section W13
-- Independent forward differences; no earlier witness certificate is imported.
def W13_dx {A : Type*} [Add A] [OfNat A 1] {G : Type*} [AddGroup G]
    (f : A → A → G) (m n : A) : G := f (m+1) n-f m n
def W13_dy {A : Type*} [Add A] [OfNat A 1] {G : Type*} [AddGroup G]
    (f : A → A → G) (m n : A) : G := f m (n+1)-f m n

theorem W13_forward_product {A : Type*} [Add A] [OfNat A 1]
    {R : Type*} [CommRing R] (f g : A → A → R) (m n : A) :
    W13_dx (fun x y => f x y*g x y) m n =
      f m n*W13_dx g m n + g m n*W13_dx f m n +
      W13_dx f m n*W13_dx g m n := by
  unfold W13_dx
  ring

theorem W13_mixed_difference {A : Type*} [Add A] [OfNat A 1]
    {G : Type*} [AddCommGroup G] (f : A → A → G) (m n : A) :
    W13_dx (W13_dy f) m n=W13_dy (W13_dx f) m n := by
  simp only [W13_dx, W13_dy]
  abel

def W13_psi (m n : ZMod 4) : ℤ := if m=0 ∧ n=0 then 1 else 0
def W13_u1 := W13_dy W13_psi
def W13_u2 (m n : ZMod 4) : ℤ := -W13_dx W13_psi m n
def W13_div (m n : ZMod 4) : ℤ := W13_dx W13_u1 m n+W13_dy W13_u2 m n

def W13_C (f : ZMod 4 → ZMod 4 → ℤ) (m n : ZMod 4) : ℤ :=
  W13_dx (fun x y => f x y*W13_u1 x y) m n+
  W13_dy (fun x y => f x y*W13_u2 x y) m n
def W13_adv (f : ZMod 4 → ZMod 4 → ℤ) (m n : ZMod 4) : ℤ :=
  W13_u1 m n*W13_dx f m n+W13_u2 m n*W13_dy f m n

theorem W13a_certificate :
    (∀ m n, W13_div m n=0) ∧
    W13_C W13_u1 3 3-W13_adv W13_u1 3 3=1 ∧
    W13_C W13_u2 3 3-W13_adv W13_u2 3 3=1 ∧
    W13_C (fun _ _ => 0) 3 3-W13_adv (fun _ _ => 0) 3 3=0 := by decide

theorem W13a_flux_identity (f : ZMod 4 → ZMod 4 → ℤ) (m n : ZMod 4) :
    W13_C f m n-W13_adv f m n =
    f m n*W13_div m n+
      W13_dx f m n*W13_dx W13_u1 m n+
      W13_dy f m n*W13_dy W13_u2 m n := by
  unfold W13_C W13_adv W13_div W13_dx W13_dy
  ring

def W13_w1 (m _n : ℤ) : ℤ := m^2
def W13_w2 (m n : ℤ) : ℤ := -(2*m+1)*n
def W13_tau11 (m n : ℤ) := W13_w1 m n*W13_w1 m n
def W13_tau12 (m n : ℤ) := W13_w1 m n*W13_w2 m n
def W13_tau22 (m n : ℤ) := W13_w2 m n*W13_w2 m n
def W13_g1 (m n : ℤ) := W13_dx W13_tau11 m n+W13_dy W13_tau12 m n
def W13_g2 (m n : ℤ) := W13_dx W13_tau12 m n+W13_dy W13_tau22 m n
def W13_curl (m n : ℤ) := W13_dx W13_g2 m n-W13_dy W13_g1 m n

theorem W13b_div_free (m n : ℤ) :
    W13_dx W13_w1 m n+W13_dy W13_w2 m n=0 := by
  unfold W13_dx W13_dy W13_w1 W13_w2
  ring

theorem W13b_moments (a b : ℚ) :
    (a+(-a))/2=0 ∧ (a*b+(-a)*(-b))/2=a*b := by
  constructor <;> ring

theorem W13b_force (m n : ℤ) :
    W13_g1 m n=2*m^3+5*m^2+4*m+1 ∧
    W13_g2 m n=(2*m^2-1)*n+4*m^2+4*m+1 := by
  constructor <;> simp only [W13_g1,W13_g2,W13_dx,W13_dy,W13_tau11,W13_tau12,W13_tau22,W13_w1,W13_w2] <;> ring

theorem W13b_curl (m n : ℤ) :
    W13_curl m n=(4*m+2)*n+8*m+8 := by
  unfold W13_curl W13_dx W13_dy
  rw [(W13b_force (m+1) n).2,(W13b_force m n).2,
      (W13b_force m (n+1)).1,(W13b_force m n).1]
  ring

theorem W13b_certificate : W13_curl 0 0=8 := by
  rw [W13b_curl]
  norm_num

theorem W13b_no_pressure :
    ¬ ∃ q : ℤ → ℤ → ℤ,
      (∀ m n, W13_dx q m n=W13_g1 m n) ∧
      (∀ m n, W13_dy q m n=W13_g2 m n) := by
  rintro ⟨q,hx,hy⟩
  have hz : W13_curl 0 0=0 := by
    unfold W13_curl W13_dx W13_dy
    -- The four local derivative equalities replace the force values.
    have h1 := hy 1 0
    have h2 := hy 0 0
    have h3 := hx 0 1
    have h4 := hx 0 0
    simp only [W13_dx, W13_dy] at h1 h2 h3 h4
    norm_num at h1 h2 h3 h4 ⊢
    linarith
  rw [W13b_certificate] at hz
  norm_num at hz

theorem W13c_energy {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (m0 m u2 E : F) (hm0 : 0 < m0) (hm : m0 ≤ m)
    (hu : 0 ≤ u2) (hE : m*u2 ≤ 2*E) : u2 ≤ 2*E/m0 := by
  apply (le_div_iff₀ hm0).2
  calc
    u2*m0 = m0*u2 := mul_comm _ _
    _ ≤ m*u2 := mul_le_mul_of_nonneg_right hm hu
    _ ≤ 2*E := hE

theorem W13c_predecessor (S : ℤ) :
    S-1 < S ∧ ∀ s : ℤ, s<S → s≤S-1 := by
  constructor <;> omega


-- Compact support: the integer potential vanishes outside the 3 by 3 box.
def W13_phi (m n : ℤ) : ℤ :=
  if 0 ≤ m ∧ m ≤ 2 ∧ 0 ≤ n ∧ n ≤ 2 then m^2*n else 0
def W13_compact1 := W13_dy W13_phi
def W13_compact2 (m n : ℤ) : ℤ := -W13_dx W13_phi m n
def W13_compactVelocity (m n : ℤ) : ℤ × ℤ :=
  (W13_compact1 m n,W13_compact2 m n)

theorem W13_compact_div_free (m n : ℤ) :
    W13_dx W13_compact1 m n+W13_dy W13_compact2 m n=0 := by
  unfold W13_compact1 W13_compact2 W13_dx W13_dy
  ring

theorem W13_compact_outside (m n : ℤ)
    (h : m < 0 ∨ 2 < m ∨ n < 0 ∨ 2 < n) :
    W13_compactVelocity m n=(0,0) := by
  have hz : W13_phi m n=0 := by
    unfold W13_phi
    split
    · exfalso; omega
    · rfl
  have hx : W13_phi (m+1) n=0 := by
    unfold W13_phi
    split
    · have hm : m = -1 := by omega
      -- A boundary crossing at m=-1 enters m=0, where the potential is zero.
      rw [hm]
      norm_num
    · rfl
  have hy : W13_phi m (n+1)=0 := by
    unfold W13_phi
    split
    · have hn : n = -1 := by omega
      rw [hn]
      norm_num
    · rfl
  simp [W13_compactVelocity,W13_compact1,W13_compact2,W13_dx,W13_dy,hz,hx,hy]

def W13_compactNodes : List (ℤ × ℤ) :=
  [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

theorem W13_compact_values :
    W13_compactNodes.map (fun p => W13_compactVelocity p.1 p.2) =
    [(0,-1),(0,-2),(1,0),(1,-3),(-2,-6),(4,0),(4,4),(-8,8)] := by decide

def W13_packetEnergy (v : ℤ × ℤ) : ℤ := v.1^2+v.2^2

theorem W13_compact_energy :
    (W13_compactNodes.map (fun p => W13_packetEnergy (W13_compactVelocity p.1 p.2))).sum = 232 := by decide

def W13_compactTau11 (m n : ℤ) := (W13_compact1 m n)^2
def W13_compactTau12 (m n : ℤ) := W13_compact1 m n*W13_compact2 m n
def W13_compactTau22 (m n : ℤ) := (W13_compact2 m n)^2
def W13_compactG1 (m n : ℤ) :=
  W13_dx W13_compactTau11 m n+W13_dy W13_compactTau12 m n
def W13_compactG2 (m n : ℤ) :=
  W13_dx W13_compactTau12 m n+W13_dy W13_compactTau22 m n

theorem W13_compact_curl :
    W13_dx W13_compactG2 0 0-W13_dy W13_compactG1 0 0=8 := by decide

-- The two unit-mass packets have zero momentum and total kinetic energy |v|².
theorem W13_packet_pair (x y : ℚ) :
    x+(-x)=0 ∧ y+(-y)=0 ∧
    (x^2+y^2)/2+((-x)^2+(-y)^2)/2=x^2+y^2 := by
  constructor
  · ring
  constructor <;> ring

-- A pressure over any characteristic-zero field cannot absorb the integer force.
theorem W13b_no_pressure_field {F : Type*} [Field F] [CharZero F] :
    ¬ ∃ q : ℤ → ℤ → F,
      (∀ m n, W13_dx q m n=(W13_g1 m n : F)) ∧
      (∀ m n, W13_dy q m n=(W13_g2 m n : F)) := by
  rintro ⟨q,hx,hy⟩
  have he := W13_mixed_difference q (0 : ℤ) 0
  change W13_dy q (0+1) 0-W13_dy q 0 0 =
    W13_dx q 0 (0+1)-W13_dx q 0 0 at he
  rw [hy,hy,hx,hx] at he
  have h8 : ((W13_curl 0 0 : ℤ) : F)=0 := by
    unfold W13_curl W13_dx W13_dy
    push_cast
    exact sub_eq_zero.mpr he
  rw [W13b_certificate] at h8
  norm_num at h8

end W13
end TASA


end


-- SOURCE ag/TASA/W14.lean

section



namespace TASA

-- W14 uses its own integer generator, independent of other witnesses.
def W14_v : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 => let v := W14_v n; (v.1+2*v.2,v.1+v.2)

def W14_x (n : ℕ) := (W14_v n).1
def W14_y (n : ℕ) := (W14_v n).2

theorem W14_step (n : ℕ) :
    W14_x (n+1)=W14_x n+2*W14_y n ∧
    W14_y (n+1)=W14_x n+W14_y n := by
  constructor <;> rfl

theorem W14_positive (n : ℕ) : 0<W14_x n ∧ 0<W14_y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(W14_step n).1,(W14_step n).2]
    omega

theorem W14_growth (n : ℕ) : (n : ℤ)+1 ≤ W14_y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(W14_step n).2]
    have h := (W14_positive n).1
    push_cast
    omega

theorem W14_norm (n : ℕ) :
    W14_x n ^ 2-2*W14_y n ^ 2=(-1 : ℤ)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(W14_step n).1,(W14_step n).2]
    calc
      (W14_x n+2*W14_y n)^2-2*(W14_x n+W14_y n)^2 = -(W14_x n^2-2*W14_y n^2) := by ring
      _ = (-1 : ℤ)^(n+1+1) := by rw [ih,pow_succ]; ring

theorem W14_det (n : ℕ) :
    W14_x n*W14_y (n+1)-W14_y n*W14_x (n+1)=(-1 : ℤ)^(n+1) := by
  rw [(W14_step n).1,(W14_step n).2,← W14_norm n]
  ring

theorem W14_recurrence (n : ℕ) :
    W14_x (n+2)=2*W14_x (n+1)+W14_x n ∧
    W14_y (n+2)=2*W14_y (n+1)+W14_y n := by
  constructor
  · rw [(W14_step (n+1)).1,(W14_step n).1,(W14_step n).2]
    ring
  · rw [(W14_step (n+1)).2,(W14_step n).1,(W14_step n).2]
    ring

def W14_r (n : ℕ) : ℚ := (W14_x n : ℚ)/(W14_y n : ℚ)
def W14_lo (n : ℕ) := min (W14_r n) (W14_r (n+1))
def W14_hi (n : ℕ) := max (W14_r n) (W14_r (n+1))

theorem W14_width (n : ℕ) :
    |W14_r n-W14_r (n+1)|=1/((W14_y n : ℚ)*(W14_y (n+1) : ℚ)) := by
  have hy : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have hz : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have hd : (W14_x n : ℚ)*W14_y (n+1)-(W14_y n : ℚ)*W14_x (n+1)=(-1 : ℚ)^(n+1) := by
    exact_mod_cast W14_det n
  have he : W14_r n-W14_r (n+1)=(-1 : ℚ)^(n+1)/((W14_y n : ℚ)*(W14_y (n+1) : ℚ)) := by
    unfold W14_r
    field_simp [ne_of_gt hy,ne_of_gt hz]
    linarith
  rw [he,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (mul_pos hy hz)]

theorem W14_strict_width (n : ℕ) : W14_lo n<W14_hi n := by
  have h := W14_width n
  have hy : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have hz : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have hn : W14_r n ≠ W14_r (n+1) := by
    intro he
    rw [he,sub_self,abs_zero] at h
    exact (ne_of_gt (one_div_pos.mpr (mul_pos hy hz))) h.symm
  unfold W14_lo W14_hi
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rw [min_eq_left hlt.le,max_eq_right hlt.le]
    exact hlt
  · rw [min_eq_right hgt.le,max_eq_left hgt.le]
    exact hgt

theorem W14_weighted_mediant (n : ℕ) :
    W14_r (n+2)=((W14_y n : ℚ)*W14_r n+2*(W14_y (n+1) : ℚ)*W14_r (n+1))/
      ((W14_y n : ℚ)+2*(W14_y (n+1) : ℚ)) := by
  have h1 : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have h2 : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have h3 : (0 : ℚ)<(W14_y n : ℚ)+2*(W14_y (n+1) : ℚ) := by linarith
  unfold W14_r
  rw [(W14_recurrence n).1,(W14_recurrence n).2]
  push_cast
  field_simp [ne_of_gt h1,ne_of_gt h2,ne_of_gt h3]
  ring

theorem W14_mediant_between (n : ℕ) :
    W14_lo n<W14_r (n+2) ∧ W14_r (n+2)<W14_hi n := by
  have h1 : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have h2 : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have h3 : (0 : ℚ)<(W14_y n : ℚ)+2*(W14_y (n+1) : ℚ) := by linarith
  have h := W14_strict_width n
  unfold W14_lo W14_hi at *
  rw [W14_weighted_mediant]
  rcases le_total (W14_r n) (W14_r (n+1)) with hr | hr
  · rw [min_eq_left hr,max_eq_right hr] at h ⊢
    constructor
    · apply (lt_div_iff₀ h3).2
      nlinarith [mul_pos h2 (sub_pos.mpr h)]
    · apply (div_lt_iff₀ h3).2
      nlinarith [mul_pos h1 (sub_pos.mpr h)]
  · rw [min_eq_right hr,max_eq_left hr] at h ⊢
    constructor
    · apply (lt_div_iff₀ h3).2
      nlinarith [mul_pos h1 (sub_pos.mpr h)]
    · apply (div_lt_iff₀ h3).2
      nlinarith [mul_pos h2 (sub_pos.mpr h)]

theorem W14_nested (n : ℕ) :
    W14_lo n ≤ W14_lo (n+1) ∧ W14_hi (n+1) ≤ W14_hi n := by
  have h := W14_mediant_between n
  unfold W14_lo W14_hi at *
  exact ⟨le_min (min_le_right _ _) h.1.le,
    max_le (le_max_right _ _) h.2.le⟩

-- A common rational point would force the integer cross product to vanish.
theorem W14_no_common_rational (a b : ℤ) (hb : 0<b) :
    ¬ ∀ n : ℕ, W14_lo n ≤ (a : ℚ)/b ∧ (a : ℚ)/b ≤ W14_hi n := by
  intro h
  let n := b.toNat
  have hn : (n : ℤ)=b := Int.toNat_of_nonneg hb.le
  have hg := W14_growth (n+1)
  have hy : (0 : ℚ)<W14_y n := by exact_mod_cast (W14_positive n).2
  have hz : (0 : ℚ)<W14_y (n+1) := by exact_mod_cast (W14_positive (n+1)).2
  have hbq : (0 : ℚ)<b := by exact_mod_cast hb
  have hbig : (b : ℚ)<W14_y (n+1) := by
    exact_mod_cast (show b<W14_y (n+1) by push_cast at hg; omega)
  have hw := W14_width n
  have hi := h n
  have hd : |(a : ℚ)/b-W14_r n|≤|W14_r n-W14_r (n+1)| := by
    unfold W14_lo W14_hi at hi
    rcases le_total (W14_r n) (W14_r (n+1)) with hr | hr
    · rw [min_eq_left hr,max_eq_right hr] at hi
      rw [abs_of_nonneg (sub_nonneg.mpr hi.1),abs_of_nonpos (sub_nonpos.mpr hr)]
      linarith [hi.2]
    · rw [min_eq_right hr,max_eq_left hr] at hi
      rw [abs_of_nonpos (sub_nonpos.mpr hi.2),abs_of_nonneg (sub_nonneg.mpr hr)]
      linarith [hi.1]
  rw [hw] at hd
  have he : (a : ℚ)/b-W14_r n=((a : ℚ)*W14_y n-(b : ℚ)*W14_x n)/((b : ℚ)*W14_y n) := by
    unfold W14_r
    field_simp [ne_of_gt hbq,ne_of_gt hy]
  rw [he,abs_div,abs_of_pos (mul_pos hbq hy)] at hd
  have hlt : |(a : ℚ)*W14_y n-(b : ℚ)*W14_x n|<1 := by
    have hh := (div_le_iff₀ (mul_pos hbq hy)).1 hd
    have hsmall : (1/((W14_y n : ℚ)*(W14_y (n+1) : ℚ)))*((b : ℚ)*W14_y n)<1 := by
      have heq : (1/((W14_y n : ℚ)*(W14_y (n+1) : ℚ)))*((b : ℚ)*W14_y n)=(b : ℚ)/W14_y (n+1) := by
        field_simp [ne_of_gt hy,ne_of_gt hz]
        ring
      rw [heq]
      exact (div_lt_one hz).2 hbig
    exact lt_of_le_of_lt hh hsmall
  have hint : |a*W14_y n-b*W14_x n|<1 := by exact_mod_cast hlt
  have hzero : a*W14_y n-b*W14_x n=0 := by
    have hbnd := abs_lt.mp hint
    omega
  have hsame : (a : ℚ)/b=W14_r n := by
    unfold W14_r
    apply (div_eq_div_iff (ne_of_gt hbq) (ne_of_gt hy)).2
    have hh := sub_eq_zero.mp hzero
    rw [mul_comm b (W14_x n)] at hh
    exact_mod_cast hh
  have hnext := h (n+1)
  rw [hsame] at hnext
  have hm := W14_mediant_between n
  unfold W14_lo W14_hi at *
  rcases le_total (W14_r n) (W14_r (n+1)) with hr | hr
  · rw [min_eq_left hr,max_eq_right hr] at hm
    have hn' := hnext.1
    rw [min_eq_right hm.2.le] at hn'
    linarith [hm.1]
  · rw [min_eq_right hr,max_eq_left hr] at hm
    have hn' := hnext.2
    rw [max_eq_right hm.1.le] at hn'
    linarith [hm.2]

-- Independent quadratic projection certificate on the pair algebra.
def W14_mul (u v : ℚ × ℚ) : ℚ × ℚ :=
  (u.1*v.1+2*u.2*v.2,u.1*v.2+u.2*v.1)
def W14_p (u : ℚ × ℚ) := u.1
def W14_J : ℚ × ℚ := (0,1)

theorem W14_quadratic_return :
    W14_p (W14_mul W14_J W14_J)-(W14_p W14_J)^2=2 := by
  norm_num [W14_p,W14_mul,W14_J]

theorem W14_general_defect (u v : ℚ × ℚ) :
    W14_p (W14_mul u v)-W14_p u*W14_p v=2*u.2*v.2 := by
  unfold W14_mul W14_p
  ring

end TASA


end


-- SOURCE ag/TASA/W15.lean

section



namespace TASA
open Polynomial
open scoped BigOperators

-- Independent prime-power coefficient algebra.
noncomputable def W15_geom (c : ℤ) (J : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (J+1), (C c*X)^j

theorem W15_geometric_residual (c : ℤ) (J : ℕ) :
    (1-C c*X)*W15_geom c J=1-(C c*X)^(J+1) := by
  induction J with
  | zero => simp [W15_geom]
  | succ J ih =>
    have hg : W15_geom c (J+1) = W15_geom c J+(C c*X)^(J+1) := by
      unfold W15_geom
      rw [Finset.sum_range_succ]
    rw [hg,mul_add,ih,pow_succ (C c*X) (J+1)]
    ring

theorem W15_weighted_residual (p : ℚ) (hp : p ≠ 0) (k J : ℕ) :
    (p^k*(1/p^k))^(J+1)=1 := by
  rw [mul_one_div_cancel (pow_ne_zero k hp),one_pow]

-- Infinite formal inverse in the coefficient register, with a two-term convolution.
def W15_inverseCoeff (c : ℤ) (j : ℕ) := c^j
def W15_twoTermConv (c : ℤ) (g : ℕ → ℤ) (j : ℕ) :=
  match j with
  | 0 => g 0
  | n+1 => g (n+1)-c*g n

theorem W15_native_inverse (c : ℤ) (j : ℕ) :
    W15_twoTermConv c (W15_inverseCoeff c) j = if j=0 then 1 else 0 := by
  cases j with
  | zero => simp [W15_twoTermConv,W15_inverseCoeff]
  | succ n => simp [W15_twoTermConv,W15_inverseCoeff,pow_succ,mul_comm]

theorem W15_no_total_readout {F : Type*} [Field F]
    (a b : F) (ha : a=0) (hab : a*b=1) : False := by
  rw [ha,zero_mul] at hab
  exact zero_ne_one hab

-- D2 is the quotient at addresses 1,2. The omitted address is 4.
def W15_mul2 (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1*b.1,a.1*b.2+a.2*b.1)
def W15_F2 (a : ℤ × ℤ) : ℚ := (a.1 : ℚ)+(a.2 : ℚ)/4

theorem W15_truncated_assoc (a b c : ℤ × ℤ) :
    W15_mul2 (W15_mul2 a b) c=W15_mul2 a (W15_mul2 b c) := by
  apply Prod.ext <;> simp only [W15_mul2] <;> ring

theorem W15_truncated_defect :
    W15_F2 (1,1)*W15_F2 (1,-1)-W15_F2 (W15_mul2 (1,1) (1,-1))= -1/16 := by
  norm_num [W15_F2,W15_mul2]

theorem W15_escape :
    W15_mul2 (0,1) (0,1)=(0,0) ∧ (X : ℤ[X])*X ≠ 0 := by
  constructor
  · decide
  · exact mul_ne_zero X_ne_zero X_ne_zero

-- Point evaluation and Euler derivation on the prime-power polynomial algebra.
def W15_eval (f : ℚ[X]) : ℚ := f.eval (1/4)
noncomputable def W15_D (f : ℚ[X]) : ℚ[X] := X*f.derivative
noncomputable def W15_a : ℚ[X] := 1
noncomputable def W15_b : ℚ[X] := 1+X-C 4*X^2

theorem W15_derivation (f g : ℚ[X]) :
    W15_D (f*g)=W15_D f*g+f*W15_D g := by
  unfold W15_D
  rw [derivative_mul]
  ring

theorem W15_point_certificate :
    W15_eval W15_a=1 ∧ W15_eval W15_b=1 ∧
    W15_eval (W15_D W15_a)=0 ∧ W15_eval (W15_D W15_b)= -1/4 := by
  norm_num [W15_eval,W15_a,W15_b,W15_D,derivative_add,derivative_sub,derivative_mul,derivative_pow]

theorem W15_no_point_descent :
    ¬ ∃ d : ℚ → ℚ, ∀ f, W15_eval (W15_D f)=d (W15_eval f) := by
  rintro ⟨d,h⟩
  have ha := h W15_a
  have hb := h W15_b
  rcases W15_point_certificate with ⟨h1,h2,h3,h4⟩
  rw [h1,h3] at ha
  rw [h2,h4,← ha] at hb
  norm_num at hb

-- The two-term local Möbius inverse extracts positive prime powers.
theorem W15_prime_power_local (j : ℕ) :
    W15_twoTermConv 1 (fun n => (n : ℤ)) j=if j=0 then 0 else 1 := by
  cases j with
  | zero => norm_num [W15_twoTermConv]
  | succ n => simp [W15_twoTermConv]

-- Independent Pell polynomial relation versus scalar evaluation at one.
def W15_T : Matrix (Fin 2) (Fin 2) ℤ := !![1,2;1,1]
noncomputable def W15_q : ℤ[X] := X^2-C 2*X-1

theorem W15_factor_certificate :
    W15_T^2-2*W15_T-1=0 ∧ W15_q.eval 1= -2 := by
  constructor
  · decide
  · norm_num [W15_q]

theorem W15_no_factor_descent :
    ¬ ∃ h : Matrix (Fin 2) (Fin 2) ℤ → ℤ,
      h 0=0 ∧ h (W15_T^2-2*W15_T-1)=W15_q.eval 1 := by
  rintro ⟨h,h0,hq⟩
  rw [W15_factor_certificate.1,h0,W15_factor_certificate.2] at hq
  norm_num at hq

end TASA


end


-- SOURCE ag/TASA/W16.lean

section



namespace TASA

-- W16: independent finite increment and midpoint certificates.
def W16_Q (v : ℚ × ℚ) : ℚ := v.1^2-2*v.2^2
def W16_L (v h : ℚ × ℚ) : ℚ := 2*v.1*h.1-4*v.2*h.2
def W16_T (v : ℚ × ℚ) : ℚ × ℚ := (v.1+2*v.2,v.1+v.2)
def W16_P (v : ℚ × ℚ) : ℚ × ℚ := (3*v.1+4*v.2,2*v.1+3*v.2)
def W16_add (v h : ℚ × ℚ) : ℚ × ℚ := (v.1+h.1,v.2+h.2)
def W16_sub (v w : ℚ × ℚ) : ℚ × ℚ := (v.1-w.1,v.2-w.2)
def W16_mid (v w : ℚ × ℚ) : ℚ × ℚ := ((v.1+w.1)/2,(v.2+w.2)/2)

theorem W16_full_increment (v h : ℚ × ℚ) :
    W16_Q (W16_add v h)-W16_Q v=W16_L v h+W16_Q h := by
  unfold W16_Q W16_L W16_add
  ring

theorem W16_T_certificate (v : ℚ × ℚ) :
    W16_L v (W16_sub (W16_T v) v)=0 ∧
    W16_Q (W16_sub (W16_T v) v)= -2*W16_Q v ∧
    W16_Q (W16_T v)-W16_Q v= -2*W16_Q v := by
  simp only [W16_L,W16_Q,W16_sub,W16_T]
  constructor
  · ring
  constructor <;> ring

theorem W16_P_certificate (v : ℚ × ℚ) :
    W16_L v (W16_sub (W16_P v) v)=4*W16_Q v ∧
    W16_Q (W16_sub (W16_P v) v)= -4*W16_Q v ∧
    W16_Q (W16_P v)-W16_Q v=0 := by
  simp only [W16_L,W16_Q,W16_sub,W16_P]
  constructor
  · ring
  constructor <;> ring

theorem W16_midpoint_exact (v w : ℚ × ℚ) :
    W16_Q w-W16_Q v=W16_L (W16_mid v w) (W16_sub w v) := by
  unfold W16_Q W16_L W16_mid W16_sub
  ring

theorem W16_cubic_residual (x h : ℚ) :
    (x+h)^3-x^3-3*(x+h/2)^2*h=h^3/4 := by ring

theorem W16_no_common_midpoint :
    ¬ ∃ m : ℚ, (2:ℚ)^2=2*m*2 ∧ (2:ℚ)^3=3*m^2*2 := by
  rintro ⟨m,hq,hc⟩
  have hm : m=1 := by linarith
  norm_num [hm] at hc

theorem W16_no_multiplicative_intertwiner
    (V : ℚ → ℚ → ℚ) -- local scalar representatives of g and g²
    (hstep : ∀ x, V 1 (x+1)-V 1 x=1)
    (hsquare : ∀ x, V 2 x=(V 1 x)^2)
    (hderiv : ∀ x, V 2 (x+1)-V 2 x=2*V 1 x) : False := by
  have ha := hstep 0
  have hb := hderiv 0
  rw [hsquare,hsquare] at hb
  have he : V 1 (0+1)=V 1 0+1 := by linarith
  rw [he] at hb
  nlinarith

theorem W16_square_residual (g : ℚ) :
    (g+1)^2-g^2-2*g=1 := by ring

-- First jets of t² and zero coincide, but full evaluation at one separates them.
open Polynomial in
theorem W16_jet_collision :
    ((X^2 : ℚ[X]).eval 0= (0 : ℚ[X]).eval 0) ∧
    ((X^2 : ℚ[X]).derivative.eval 0=(0 : ℚ[X]).derivative.eval 0) ∧
    ((X^2 : ℚ[X]).eval 1 ≠ (0 : ℚ[X]).eval 1) := by
  norm_num [derivative_pow]

theorem W16_jet_norm (x y t : ℚ) :
    W16_Q (x+2*t*y,y+t*x)=W16_Q (x,y)-2*t^2*W16_Q (x,y) := by
  unfold W16_Q
  ring

theorem W16_midpoint_norm (v : ℚ × ℚ) :
    W16_Q (W16_mid v (W16_T v))=W16_Q v/2 := by
  unfold W16_Q W16_mid W16_T
  ring

theorem W16_midpoint_not_integer (x y : ℤ)
    (h : x^2-2*y^2=1 ∨ x^2-2*y^2= -1) :
    ¬ ∃ z : ℤ, 2*z=2*y+x := by
  rintro ⟨z,hz⟩
  have hx : x=2*(z-y) := by omega
  rcases h with h | h <;> rw [hx] at h
  · have he : 2*(2*(z-y)^2-y^2)=1 := by nlinarith
    omega
  · have he : 2*(2*(z-y)^2-y^2)= -1 := by nlinarith
    omega

def W16_ratio (v : ℚ × ℚ) := v.1/v.2
theorem W16_mediant_certificate :
    W16_Q (W16_mid (1,1) (3,2))= -1/2 ∧
    W16_ratio (W16_add (1,1) (3,2))=4/3 ∧
    (W16_ratio (1,1)+W16_ratio (3,2))/2=5/4 := by
  norm_num [W16_Q,W16_mid,W16_ratio,W16_add]

theorem W16_ratio_collision :
    W16_ratio (3,2)=W16_ratio (6,4) ∧
    W16_ratio (W16_add (1,1) (3,2)) ≠
    W16_ratio (W16_add (1,1) (6,4)) := by
  norm_num [W16_ratio,W16_add]

theorem W16_shift_product {A R : Type*} [CommRing R]
    (s : A → A) (f g : A → R) (a : A) :
    f (s a)*g (s a)-f a*g a =
    f a*(g (s a)-g a)+g a*(f (s a)-f a)+
      (f (s a)-f a)*(g (s a)-g a) := by ring

theorem W16_telescope (f : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j+1)-f j))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

end TASA


end


-- SOURCE ag/TASA/MetaReturn.lean

section



namespace TASA

section MetaReturn
variable {S D C : Type*} [Ring S]
  [AddCommGroup D] [Module S D] [AddCommGroup C] [Module S C]

-- Exact criterion for descent through a split linear readout.
theorem Meta_return_criterion (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A B : C →ₗ[S] C) (x : D) :
    compressed i p (A ∘ B) x = compressed i p A (compressed i p B x) ↔
      p (A (B (i x)-i (p (B (i x)))))=0 := by
  change p (A (B (i x))) = p (A (i (p (B (i x))))) ↔ _
  rw [← linear_defect i p A B x,sub_eq_zero]

theorem Meta_return_hidden (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A B : C →ₗ[S] C) (x : D) :
    p (B (i x)-i (p (B (i x))))=0 ∧
    compressed i p (A ∘ B) x - compressed i p A (compressed i p B x) =
      p (A (B (i x)-i (p (B (i x))))) := by
  exact ⟨residual_in_kernel i p h _,linear_defect i p A B x⟩

-- Kernel invariance is necessary and sufficient for faithful descent of A.
theorem Meta_kernel_descent (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : C →ₗ[S] C) :
    (∀ y : C, p (A y)=p (A (i (p y)))) ↔
    (∀ z : C, p z=0 → p (A z)=0) := by
  constructor
  · intro he z hz
    rw [he z,hz,map_zero,map_zero,map_zero]
  · intro hk y
    have hz := hk (y-i (p y)) (residual_in_kernel i p h y)
    simp only [map_sub] at hz
    exact sub_eq_zero.mp hz

-- Nonlinear readout: a pair in one fibre with different outputs obstructs every descent.
theorem Meta_fibre_obstruction {X Y Z : Type*} (p : X → Y) (F : X → Z)
    (a b : X) (hp : p a=p b) (hf : F a≠F b) :
    ¬ ∃ g : Y → Z, ∀ x, F x=g (p x) := by
  rintro ⟨g,hg⟩
  apply hf
  rw [hg a,hg b,hp]

end MetaReturn

-- W14's bilinear pair residual is the off-diagonal K19 return.
theorem Meta_W14_K19_return (a b : ℤ) :
    W14_p (W14_mul ((a : ℚ),(b : ℚ)) ((a : ℚ),(b : ℚ))) -
      (W14_p ((a : ℚ),(b : ℚ)))^2 =
      (((a*a+(2*b)*b)-a*a : ℤ) : ℚ) := by
  have hk := (K19 a (2*b) b a).1
  rw [hk,pow_two,W14_general_defect]
  push_cast
  ring

-- The two-channel average and W14 pair projection have the same quadratic return
-- after accounting for the factor two in the Pell pair multiplication.
theorem Meta_W13_W14_moment (a b : ℚ) :
    W14_p (W14_mul (0,a) (0,b))-W14_p (0,a)*W14_p (0,b) =
    2*((a*b+(-a)*(-b))/2) := by
  rw [W14_general_defect,(W13b_moments a b).2]
  ring

-- The opposite sign is exactly the characteristic polynomial evaluated at its
-- diagonal entry, not an identification of the two domains.
theorem Meta_W14_W15_factor :
    (W14_p (W14_mul W14_J W14_J)-(W14_p W14_J)^2) =
      -((W15_q.eval 1 : ℤ) : ℚ) := by
  rw [W14_quadratic_return,W15_factor_certificate.2]
  norm_num

-- Concrete W15 fibre obstruction using its independently proved point certificate.
theorem Meta_W15_fibre :
    ¬ ∃ d : ℚ → ℚ, ∀ f, W15_eval (W15_D f)=d (W15_eval f) := by
  rcases W15_point_certificate with ⟨ha,hb,hda,hdb⟩
  apply Meta_fibre_obstruction W15_eval (fun f => W15_eval (W15_D f)) W15_a W15_b
  · exact ha.trans hb.symm
  · rw [hda,hdb]
    norm_num

-- W16: an exact first-jet fibre obstruction, proved from its own certificate.
open Polynomial in
theorem Meta_W16_jet_fibre :
    ¬ ∃ g : ℚ × ℚ → ℚ, ∀ f : ℚ[X],
      f.eval 1=g (f.eval 0,f.derivative.eval 0) := by
  rcases W16_jet_collision with ⟨h0,h1,h2⟩
  exact Meta_fibre_obstruction
    (fun f : ℚ[X] => (f.eval 0,f.derivative.eval 0))
    (fun f : ℚ[X] => f.eval 1) (X^2) 0 (Prod.ext h0 h1) h2

end TASA


end


-- SOURCE ag/TASA/MetaHistory.lean

section



namespace TASA

section MetaHistory
variable {S D C : Type*} [Ring S]
  [AddCommGroup D] [Module S D] [AddCommGroup C] [Module S C]

def MH_read (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : C →ₗ[S] C) : D →ₗ[S] D := p.comp (A.comp i)

def MH_full (A : ℕ → C →ₗ[S] C) : ℕ → C →ₗ[S] C
  | 0 => LinearMap.id
  | n+1 => (A n).comp (MH_full A n)

def MH_reduced (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) : ℕ → D →ₗ[S] D
  | 0 => LinearMap.id
  | n+1 => (MH_read i p (A n)).comp (MH_reduced i p A n)

def MH_error (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) : D :=
  p (MH_full A n (i x))-MH_reduced i p A n x

def MH_hidden (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) : C :=
  MH_full A n (i x)-i (p (MH_full A n (i x)))

theorem Meta_history_initial (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : ℕ → C →ₗ[S] C) (x : D) :
    MH_error i p A 0 x=0 := by
  simp [MH_error,MH_full,MH_reduced,h]

theorem Meta_history_hidden_kernel (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) :
    p (MH_hidden i p A n x)=0 :=
  residual_in_kernel i p h _

theorem Meta_history_step (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) :
    MH_error i p A (n+1) x =
      MH_read i p (A n) (MH_error i p A n x) +
        p (A n (MH_hidden i p A n x)) := by
  simp only [MH_error,MH_full,MH_reduced,MH_read,MH_hidden,
    LinearMap.comp_apply,map_sub]
  abel

-- The hidden state has its own update; this gives an exact coupled recurrence.
theorem Meta_history_hidden_step (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (A : ℕ → C →ₗ[S] C) (n : ℕ) (x : D) :
    MH_hidden i p A (n+1) x =
      (A n (i (p (MH_full A n (i x))))-
        i (p (A n (i (p (MH_full A n (i x))))))) +
      (A n (MH_hidden i p A n x)-i (p (A n (MH_hidden i p A n x)))) := by
  simp only [MH_hidden,MH_full,LinearMap.comp_apply,map_sub]
  abel

-- Every kernel-preserving update descends faithfully, for every history length.
theorem Meta_history_exact (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : ℕ → C →ₗ[S] C)
    (hk : ∀ n z, p z=0 → p (A n z)=0) (n : ℕ) (x : D) :
    MH_error i p A n x=0 := by
  induction n with
  | zero => exact Meta_history_initial i p h A x
  | succ n ih =>
    rw [Meta_history_step,ih,map_zero,
      hk n _ (Meta_history_hidden_kernel i p h A n x),add_zero]

-- With a split readout, exactness for every two-step history ending in A
-- is equivalent to kernel invariance if arbitrary intermediate states are reachable.
theorem Meta_history_return_iff (i : D →ₗ[S] C) (p : C →ₗ[S] D)
    (h : ∀ x, p (i x)=x) (A : C →ₗ[S] C) :
    (∀ y : C, p (A (y-i (p y)))=0) ↔
      (∀ z : C, p z=0 → p (A z)=0) := by
  constructor
  · intro he z hz
    simpa [hz] using he z
  · intro hk y
    exact hk _ (residual_in_kernel i p h y)

end MetaHistory

-- K19's existing independent Pell drift is the concrete two-channel recurrence.
theorem Meta_history_Pell_drift (n : ℕ) :
    drift (n+1)=3*drift n+4*(pellPair n).2 :=
  K19_drift_step n


end TASA


end


-- SOURCE ag/TASA/MetaPellHistory.lean

section



namespace TASA

-- The calendar construction uses exactly the existing K19 orbit.
def MPH_x (n : ℕ) : ℤ := (pellPair n).1
def MPH_y (n : ℕ) : ℤ := (pellPair n).2
def MPH_P : Matrix (Fin 2) (Fin 2) ℤ := !![3,4;2,3]
def MPH_matrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![MPH_x n,2*MPH_y n;MPH_y n,MPH_x n]
attribute [-instance] Int.instNormedCommRing in
def MPH_H (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := MPH_P^n-1
def MPH_N (n : ℕ) : ℕ := Int.gcd (MPH_x n-1) (MPH_y n)

theorem MPH_step (n : ℕ) :
    MPH_x (n+1)=3*MPH_x n+4*MPH_y n ∧
    MPH_y (n+1)=2*MPH_x n+3*MPH_y n := by
  change (T (T (pellPair n))).1 = _ ∧ (T (T (pellPair n))).2 = _
  rcases h : pellPair n with ⟨x,y⟩
  simp only [T,MPH_x,MPH_y,h]
  constructor <;> ring

theorem MPH_norm (n : ℕ) : MPH_x n^2-2*MPH_y n^2=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(MPH_step n).1,(MPH_step n).2]
    calc
      (3*MPH_x n+4*MPH_y n)^2-2*(2*MPH_x n+3*MPH_y n)^2 =
        MPH_x n^2-2*MPH_y n^2 := by ring
      _ = 1 := ih

theorem MPH_power (n : ℕ) : MPH_P^n=MPH_matrix n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [MPH_matrix,MPH_P,Matrix.mul_apply,Fin.sum_univ_succ,
        (MPH_step n).1,(MPH_step n).2] <;> ring

attribute [-instance] Int.instNormedCommRing in
theorem MPH_return_entries (n : ℕ) :
    MPH_H n=!![MPH_x n-1,2*MPH_y n;MPH_y n,MPH_x n-1] := by
  rw [MPH_H,MPH_power]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [MPH_matrix,Matrix.sub_apply,Matrix.one_apply]

-- Maximal common divisor of the complete return operator (not of drift alone).
theorem MPH_divisibility (n : ℕ) (m : ℕ) :
    (∀ i j : Fin 2, (m : ℤ) ∣ MPH_H n i j) ↔ m ∣ MPH_N n := by
  rw [MPH_return_entries]
  constructor
  · intro h
    have h1 : (m : ℤ) ∣ MPH_x n-1 := h 0 0
    have h2 : (m : ℤ) ∣ MPH_y n := h 1 0
    unfold MPH_N
    exact_mod_cast (Int.dvd_coe_gcd h1 h2)
  · intro h i j
    unfold MPH_N at h
    have hg : (m : ℤ) ∣ ((Int.gcd (MPH_x n-1) (MPH_y n) : ℕ) : ℤ) := by exact_mod_cast h
    have h1 : (m : ℤ) ∣ MPH_x n-1 := dvd_trans hg Int.gcd_dvd_left
    have h2 : (m : ℤ) ∣ MPH_y n := dvd_trans hg Int.gcd_dvd_right
    fin_cases i <;> fin_cases j
    · exact h1
    · exact dvd_mul_of_dvd_right h2 2
    · exact h2
    · exact h1

theorem MPH_drift_module (n : ℕ) :
    MPH_N n=Int.gcd (drift n+3^n-1) (MPH_y n) := by
  unfold MPH_N drift MPH_x
  congr 1
  ring

theorem MPH_history_product (n m : ℕ) :
    MPH_H (n+m)=MPH_H n+MPH_H m+MPH_H n*MPH_H m := by
  unfold MPH_H
  rw [pow_add]
  noncomm_ring

theorem MPH_positive (n : ℕ) : 0<MPH_x n ∧ 0≤MPH_y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [(MPH_step n).1,(MPH_step n).2]
    omega

theorem MPH_y_growth (n : ℕ) : MPH_y n<MPH_y (n+1) := by
  rw [(MPH_step n).2]
  have h := MPH_positive n
  omega

attribute [-instance] Int.instNormedCommRing in
theorem MPH_pair_add (n m : ℕ) :
    MPH_x (n+m)=MPH_x n*MPH_x m+2*MPH_y n*MPH_y m ∧
    MPH_y (n+m)=MPH_y n*MPH_x m+MPH_x n*MPH_y m := by
  have h : MPH_matrix (n+m)=MPH_matrix n*MPH_matrix m := by
    rw [← MPH_power, pow_add, MPH_power, MPH_power]
  have hx := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) h
  have hy := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 1 0) h
  norm_num [MPH_matrix,Matrix.mul_apply,Fin.sum_univ_succ] at hx hy
  constructor <;> nlinarith

attribute [-instance] Int.instNormedCommRing in
theorem MPH_even_entries (m : ℕ) :
    MPH_x (2*m)-1=4*MPH_y m^2 ∧
    MPH_y (2*m)=2*MPH_x m*MPH_y m := by
  rw [two_mul]
  rcases MPH_pair_add m m with ⟨hx,hy⟩
  rw [hx,hy]
  have h := MPH_norm m
  constructor <;> nlinarith

attribute [-instance] Int.instNormedCommRing in
theorem MPH_odd_entries (m : ℕ) :
    MPH_x (2*m+1)-1=2*(MPH_x m+2*MPH_y m)^2 ∧
    MPH_y (2*m+1)=2*(MPH_x m+2*MPH_y m)*(MPH_x m+MPH_y m) := by
  rw [(MPH_step (2*m)).1,(MPH_step (2*m)).2]
  rcases MPH_even_entries m with ⟨hx,hy⟩
  have h := MPH_norm m
  constructor <;> nlinarith

-- Exact integral norm of the return state: a further bridge to W16.
theorem MPH_return_norm (n : ℕ) :
    Q (MPH_x n-1,MPH_y n)= -2*(MPH_x n-1) := by
  unfold Q
  have h := MPH_norm n
  dsimp
  nlinarith


-- Bezout certificates are obtained directly from the unit norm.
attribute [-instance] Int.instNormedCommRing in
theorem MPH_coprime_even (m : ℕ) : Int.gcd (2*MPH_y m) (MPH_x m)=1 := by
  have h := MPH_norm m
  have hg : (Int.gcd (2*MPH_y m) (MPH_x m) : ℤ) ∣ (1 : ℤ) := by
    have ha : (Int.gcd (2*MPH_y m) (MPH_x m) : ℤ) ∣ 2*MPH_y m := Int.gcd_dvd_left
    have hb : (Int.gcd (2*MPH_y m) (MPH_x m) : ℤ) ∣ MPH_x m := Int.gcd_dvd_right
    have he : MPH_x m*MPH_x m-(2*MPH_y m)*MPH_y m=1 := by nlinarith
    rw [← he]
    exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)
  have hn : Int.gcd (2*MPH_y m) (MPH_x m) ∣ 1 := by exact_mod_cast hg
  exact Nat.dvd_one.mp hn

attribute [-instance] Int.instNormedCommRing in
theorem MPH_coprime_odd (m : ℕ) :
    Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m)=1 := by
  have h := MPH_norm m
  have ha : (Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m) : ℤ) ∣
      MPH_x m+2*MPH_y m := Int.gcd_dvd_left
  have hb : (Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m) : ℤ) ∣
      MPH_x m+MPH_y m := Int.gcd_dvd_right
  have he : 2*(MPH_x m+MPH_y m)*(MPH_x m+MPH_y m)-
      (MPH_x m+2*MPH_y m)*(MPH_x m+2*MPH_y m)=1 := by nlinarith
  have hg : (Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m) : ℤ) ∣ (1 : ℤ) := by
    rw [← he]
    exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  have hn : Int.gcd (MPH_x m+2*MPH_y m) (MPH_x m+MPH_y m) ∣ 1 := by exact_mod_cast hg
  exact Nat.dvd_one.mp hn

theorem MPH_N_even (m : ℕ) : (MPH_N (2*m) : ℤ)=2*MPH_y m := by
  unfold MPH_N
  rw [(MPH_even_entries m).1,(MPH_even_entries m).2]
  have h1 : 4*MPH_y m^2=(2*MPH_y m)*(2*MPH_y m) := by ring
  have h2 : 2*MPH_x m*MPH_y m=(2*MPH_y m)*MPH_x m := by ring
  rw [h1,h2,Int.gcd_mul_left,MPH_coprime_even,Nat.mul_one]
  rw [Int.natAbs_of_nonneg (by have h := (MPH_positive m).2; omega)]

theorem MPH_N_odd (m : ℕ) : (MPH_N (2*m+1) : ℤ)=2*(MPH_x m+2*MPH_y m) := by
  unfold MPH_N
  rw [(MPH_odd_entries m).1,(MPH_odd_entries m).2]
  have h1 : 2*(MPH_x m+2*MPH_y m)^2 =
      (2*(MPH_x m+2*MPH_y m))*(MPH_x m+2*MPH_y m) := by ring
  rw [h1,Int.gcd_mul_left,MPH_coprime_odd,Nat.mul_one]
  rw [Int.natAbs_of_nonneg (by have h := MPH_positive m; omega)]

theorem MPH_norm_even (m : ℕ) :
    Q (MPH_x (2*m)-1,MPH_y (2*m))= -2*(MPH_N (2*m) : ℤ)^2 := by
  rw [MPH_return_norm,(MPH_even_entries m).1,MPH_N_even]
  ring

theorem MPH_norm_odd (m : ℕ) :
    Q (MPH_x (2*m+1)-1,MPH_y (2*m+1))= -(MPH_N (2*m+1) : ℤ)^2 := by
  rw [MPH_return_norm,(MPH_odd_entries m).1,MPH_N_odd]
  ring

theorem MPH_y_mono : StrictMono MPH_y := strictMono_nat_of_lt_succ MPH_y_growth

theorem MPH_no_short_divisor (n r : ℕ) (hr : 0<r) (hn : r<n) (hd : r ∣ n) :
    ¬ MPH_N n ∣ MPH_N r := by
  intro h
  have hdiv := (MPH_divisibility r (MPH_N n)).mpr h
  have hy : (MPH_N n : ℤ) ∣ MPH_y r := by
    have he := hdiv 1 0
    rw [MPH_return_entries] at he
    exact he
  have hypos : 0<MPH_y r := by
    have he := MPH_y_mono hr
    change 0<MPH_y r at he
    exact he
  obtain ⟨k,hk⟩ := hd
  have hk2 : 2≤k := by
    by_contra hh
    have hcases : k=0 ∨ k=1 := by omega
    rcases hcases with h0 | h1
    · simp [h0] at hk; omega
    · simp [h1] at hk; omega
  have hhalf : r≤n/2 := by
    have hh : r*2≤r*k := Nat.mul_le_mul_left r hk2
    omega
  have hbound : MPH_y r≤MPH_y (n/2) := MPH_y_mono.monotone hhalf
  have hlt : MPH_y r<(MPH_N n : ℤ) := by
    have hncase : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
    rcases hncase with he | ho
    · conv_rhs => rw [he,MPH_N_even]
      omega
    · conv_rhs => rw [ho,MPH_N_odd]
      have hp := MPH_positive (n/2)
      omega
  have hle := Int.le_of_dvd hypos hy
  omega


def MPH_modP (m : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  !![3,4;2,3]

theorem MPH_mod_power (m n : ℕ) :
    MPH_modP m ^ n =
      !![(MPH_x n : ZMod m),2*(MPH_y n : ZMod m);
         (MPH_y n : ZMod m),(MPH_x n : ZMod m)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [MPH_x,MPH_y,pellPair,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,ih,(MPH_step n).1,(MPH_step n).2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [MPH_modP,Matrix.mul_apply,Fin.sum_univ_succ,Int.cast_add,Int.cast_mul] <;> ring

theorem MPH_mod_return_iff (m n : ℕ) :
    MPH_modP m ^ n=1 ↔ m ∣ MPH_N n := by
  rw [MPH_mod_power]
  constructor
  · intro h
    have hx := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) => A 0 0) h
    have hy := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) => A 1 0) h
    simp [Matrix.one_apply] at hx hy
    have h1 : (m : ℤ) ∣ MPH_x n-1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hx,sub_self]
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (MPH_y n) m).mp hy
    unfold MPH_N
    exact_mod_cast (Int.dvd_coe_gcd h1 h2)
  · intro h
    have hd := (MPH_divisibility n m).mpr h
    have hx := hd 0 0
    have hy := hd 1 0
    rw [MPH_return_entries] at hx hy
    change (m : ℤ) ∣ MPH_x n-1 at hx
    change (m : ℤ) ∣ MPH_y n at hy
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (MPH_x n-1) m).mpr hx
    push_cast at h1
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (MPH_y n) m).mpr hy
    have hx1 : (MPH_x n : ZMod m)=1 := sub_eq_zero.mp h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,hx1,h2]

theorem MPH_exact_order (n : ℕ) (hn : 0<n) :
    orderOf (MPH_modP (MPH_N n))=n := by
  have hp := (MPH_mod_return_iff (MPH_N n) n).mpr (dvd_refl _)
  have hd := orderOf_dvd_of_pow_eq_one hp
  have hr : 0<orderOf (MPH_modP (MPH_N n)) := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hd
    exact (Nat.ne_of_gt hn) (Nat.zero_dvd.mp hd)
  have hle := Nat.le_of_dvd hn hd
  by_contra he
  have hlt : orderOf (MPH_modP (MPH_N n))<n := lt_of_le_of_ne hle he
  exact MPH_no_short_divisor n _ hr hlt hd
    ((MPH_mod_return_iff _ _).mp (pow_orderOf_eq_one _))


end TASA


end


-- SOURCE ag/TASA/MetaPellW11.lean

section



namespace TASA

section MetaPellW11

def Meta_Pell_H (v : ℤ × ℤ) : ℤ × ℤ := (v.1,-v.2)

theorem Meta_Pell_reflection (x y : ℤ) :
    Meta_Pell_H (Meta_Pell_H (x,y)) = (x,y) ∧
    Q (Meta_Pell_H (x,y)) = Q (x,y) ∧
    Meta_Pell_H (3*x+4*(-y),2*x+3*(-y)) =
      (3*x-4*y,-2*x+3*y) := by
  refine ⟨?_,?_,?_⟩
  · simp [Meta_Pell_H]
  · unfold Meta_Pell_H Q
    dsimp
    ring
  · apply Prod.ext <;> simp [Meta_Pell_H] <;> ring

theorem Meta_K20_W11_phase (k : ZMod 6) :
    K20_reduce (-k) = W11_reflect (K20_reduce k) ∧
    K20_reduce (k+1) = W11_shift (K20_reduce k) ∧
    pOrbit 5 (-k).val = ((pOrbit 5 k.val).1,-(pOrbit 5 k.val).2) ∧
    areaMod 5 (pOrbit 5 (-k).val) = -areaMod 5 (pOrbit 5 k.val) := by
  revert k
  decide

theorem Meta_W0_W11_operator (f : ZMod 3 → ℤ) (j : ZMod 3) :
    centralCycle 3 f j = W11_diff f j := by rfl

end MetaPellW11

end TASA


end


-- SOURCE ag/TASA/Genesis.lean

section



namespace TASA

-- I.1: absence and presence are empty and singleton unit words.
abbrev GWord := List Unit
def Gzero : GWord := []
def Gone : GWord := [()]
def Gword (n : ℕ) : GWord := List.replicate n ()
def Gupdate (U V : GWord) : GWord × GWord :=
  (V ++ (V ++ U), V ++ U)

theorem G_unit_lengths : Gzero.length=0 ∧ Gone.length=1 := by decide

theorem G_count (n : ℕ) : (Gword n).length=n := by simp [Gword]

theorem G_add (a b : GWord) : (a++b).length=a.length+b.length :=
  List.length_append

theorem G_parity (n : ℕ) :
    (∃ k : ℕ, n=2*k) ∨ (∃ k : ℕ, n=2*k+1) := by
  have h : n%2=0 ∨ n%2=1 := by omega
  rcases h with h | h
  · exact Or.inl ⟨n/2, by omega⟩
  · exact Or.inr ⟨n/2, by omega⟩

theorem G_word_step (U V : GWord) :
    ((Gupdate U V).1.length : ℤ)= (U.length : ℤ)+2*(V.length : ℤ) ∧
    ((Gupdate U V).2.length : ℤ)= (U.length : ℤ)+(V.length : ℤ) := by
  simp only [Gupdate,List.length_append,Nat.cast_add]
  constructor <;> ring

theorem G_word_to_T (U V : GWord) :
    (((Gupdate U V).1.length : ℤ),((Gupdate U V).2.length : ℤ)) =
      T ((U.length : ℤ),(V.length : ℤ)) := by
  exact Prod.ext (G_word_step U V).1 (G_word_step U V).2

-- I.1 / 27.13: classify all integral coefficients, not a finite search.
def G_A (c : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1+c*v.2,v.1+v.2)

theorem G_first_activation (c : ℤ) : G_A c (1,0)=(1,1) := by
  simp [G_A]

theorem G_reversible_classification (c : ℤ) :
    Function.Bijective (G_A c) ↔ c=0 ∨ c=2 := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.2 (1,0)
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    change v.1+c*v.2=1 at h1
    change v.1+v.2=0 at h2
    have hp : (c-1)*v.2=1 := by nlinarith
    have hd : c-1 ∣ (1 : ℤ) := ⟨v.2,hp.symm⟩
    have hu : c-1=1 ∨ c-1= -1 := by
      have hs : (c-1).natAbs ∣ (1 : ℕ) := by
        obtain ⟨k,hk⟩ := hd
        have h := congrArg Int.natAbs hk
        rw [Int.natAbs_mul] at h
        exact ⟨k.natAbs,h⟩
      have ha := Nat.dvd_one.mp hs
      omega
    omega
  · rintro (rfl | rfl)
    · constructor
      · intro a b h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        change a.1+0*a.2=b.1+0*b.2 at h1
        change a.1+a.2=b.1+b.2 at h2
        apply Prod.ext <;> linarith
      · intro a
        refine ⟨(a.1,a.2-a.1),?_⟩
        apply Prod.ext <;> simp [G_A]
    · constructor
      · intro a b h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        change a.1+2*a.2=b.1+2*b.2 at h1
        change a.1+a.2=b.1+b.2 at h2
        apply Prod.ext <;> linarith
      · intro a
        refine ⟨(2*a.2-a.1,a.1-a.2),?_⟩
        apply Prod.ext <;> simp [G_A] <;> ring

theorem G_renewal_unique (c : ℤ)
    (h : ∀ u v : ℤ, (G_A c (u,v)).1=v+(G_A c (u,v)).2) :
    c=2 := by
  have he := h 0 1
  norm_num [G_A] at he
  omega

theorem G_generator_unique (c : ℤ)
    (hb : Function.Bijective (G_A c))
    (hn : ∃ v : ℤ × ℤ, (G_A c v).1 ≠ v.1) :
    c=2 := by
  rcases (G_reversible_classification c).mp hb with h | h
  · subst c
    obtain ⟨v,hv⟩ := hn
    simp [G_A] at hv
  · exact h

-- I.2: orientation and norm are computed from the generated operator.
theorem G_det_form (x y : ℤ) :
    x*(T (x,y)).2-y*(T (x,y)).1=Q (x,y) := by
  simp only [T,Q]
  ring

theorem G_matrix_det :
    Matrix.det (!![1,2;1,1] : Matrix (Fin 2) (Fin 2) ℤ)= -1 := by
  norm_num [Matrix.det_fin_two]

theorem G_tick_matrix :
    (!![1,2;1,1] : Matrix (Fin 2) (Fin 2) ℤ)^2=MPH_P := by decide

-- I.3: time index is recoverable on the deterministic forward orbit.
theorem G_orbit_positive (n : ℕ) :
    0<(orbit n).1 ∧ 0≤(orbit n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [orbit,T]
    omega

theorem G_orbit_growth (n : ℕ) : (orbit n).2<(orbit (n+1)).2 := by
  have h := (G_orbit_positive n).1
  simp only [orbit,T]
  omega

theorem G_time_injective : Function.Injective orbit := by
  have hm : StrictMono (fun n => (orbit n).2) :=
    strictMono_nat_of_lt_succ G_orbit_growth
  intro a b h
  exact hm.injective (congrArg Prod.snd h)

theorem G_time_unique (n : ℕ) : ∃! k : ℕ, orbit k=orbit n := by
  exact ⟨n,rfl,fun k h => G_time_injective h⟩

theorem G_full_tick (n : ℕ) : orbit (2*n)=pellPair n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2*(n+1)=2*n+1+1 := by omega
    rw [h,orbit,orbit,ih,pellPair]

-- The root orbit reaches the already verified universal closing theorem.
theorem G_calendar_from_root (n : ℕ) (hn : 0<n) :
    orderOf (MPH_modP (Int.gcd ((orbit (2*n)).1-1) (orbit (2*n)).2))=n := by
  rw [G_full_tick]
  exact MPH_exact_order n hn

end TASA


end


-- SOURCE ag/TASA/GenesisClosure.lean

section



namespace TASA

-- I.5. Positive indices are encoded by 2*m+1 and 2*m+2.
def GC_odd (m : ℕ) : ℤ × ℤ :=
  (MPH_x m+2*MPH_y m,MPH_x m+MPH_y m)
def GC_even (m : ℕ) : ℤ × ℤ :=
  (2*MPH_y m,MPH_x m)
def GC_det (a b : ℤ × ℤ) : ℤ := a.1*b.2-a.2*b.1
def GC_bilin (a b : ℤ × ℤ) : ℤ := a.1*b.1-2*a.2*b.2

theorem GC_odd_normalization (m : ℕ) :
    (MPH_x (2*m+1)-1,MPH_y (2*m+1)) =
      ((MPH_N (2*m+1) : ℤ)*(GC_odd m).1,
       (MPH_N (2*m+1) : ℤ)*(GC_odd m).2) := by
  rw [(MPH_odd_entries m).1,(MPH_odd_entries m).2,MPH_N_odd]
  apply Prod.ext
  · simp only [GC_odd]
    ring
  · rfl

theorem GC_even_normalization (m : ℕ) :
    (MPH_x (2*m)-1,MPH_y (2*m)) =
      ((MPH_N (2*m) : ℤ)*(GC_even m).1,
       (MPH_N (2*m) : ℤ)*(GC_even m).2) := by
  rw [(MPH_even_entries m).1,(MPH_even_entries m).2,MPH_N_even]
  apply Prod.ext <;> simp only [GC_even] <;> ring

theorem GC_odd_root (m : ℕ) : GC_odd m=orbit (2*m+1) := by
  rw [orbit,G_full_tick]
  apply Prod.ext <;> simp [GC_odd,MPH_x,MPH_y,T]

theorem GC_even_root (m : ℕ) : GC_even m=J (orbit (2*m)) := by
  rw [G_full_tick]
  rfl

theorem GC_odd_norm (m : ℕ) : Q (GC_odd m)= -1 := by
  have h := MPH_norm m
  unfold GC_odd Q
  dsimp
  nlinarith

theorem GC_even_norm (m : ℕ) : Q (GC_even m)= -2 := by
  have h := MPH_norm m
  unfold GC_even Q
  dsimp
  nlinarith

theorem GC_adjacent_odd (m : ℕ) :
    GC_det (GC_odd m) (GC_even (m+1))= -1 ∧
    GC_bilin (GC_odd m) (GC_even (m+1))= -2 := by
  have h := MPH_norm m
  simp only [GC_det,GC_bilin,GC_odd,GC_even,(MPH_step m).1,(MPH_step m).2]
  constructor <;> nlinarith

theorem GC_adjacent_even (m : ℕ) :
    GC_det (GC_even m) (GC_odd m)= -1 ∧
    GC_bilin (GC_even m) (GC_odd m)= -2 := by
  have h := MPH_norm m
  simp only [GC_det,GC_bilin,GC_odd,GC_even]
  constructor <;> nlinarith

-- I.6. A unimodular basis and its integral inverse, with typed determinant.
def GC_basis (a b : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a.1,b.1;a.2,b.2]
def GC_inv (a b : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-b.2,b.1;a.2,-a.1]

theorem GC_basis_det (a b : ℤ × ℤ) :
    (GC_basis a b).det=GC_det a b := by
  simp [GC_basis,GC_det,Matrix.det_fin_two,mul_comm]

theorem GC_inverse (a b : ℤ × ℤ) (h : GC_det a b= -1) :
    GC_basis a b*GC_inv a b=1 ∧ GC_inv a b*GC_basis a b=1 := by
  unfold GC_det at h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [GC_basis,GC_inv,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    nlinarith

theorem GC_reconstruct (a b z : ℤ × ℤ) (h : GC_det a b= -1) :
    z=(-GC_det z b*a.1-GC_det a z*b.1,
       -GC_det z b*a.2-GC_det a z*b.2) := by
  unfold GC_det at h
  apply Prod.ext
  · simp only [GC_det]
    calc
      z.1 = -(a.1*b.2-a.2*b.1)*z.1 := by rw [h]; ring
      _ = _ := by ring
  · simp only [GC_det]
    calc
      z.2 = -(a.1*b.2-a.2*b.1)*z.2 := by rw [h]; ring
      _ = _ := by ring

def GC_transition (a b c d : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  GC_basis a b*GC_inv c d

theorem GC_groupoid (a b c d e f : ℤ × ℤ) (h : GC_det c d= -1) :
    GC_transition a b c d * GC_transition c d e f =
      GC_transition a b e f := by
  unfold GC_transition
  rw [mul_assoc,← mul_assoc (GC_inv c d), (GC_inverse c d h).2,one_mul]

theorem GC_identity (a b : ℤ × ℤ) (h : GC_det a b= -1) :
    GC_transition a b a b=1 := (GC_inverse a b h).1

theorem GC_transition_inverse (a b c d : ℤ × ℤ)
    (ha : GC_det a b= -1) (hc : GC_det c d= -1) :
    GC_transition a b c d * GC_transition c d a b=1 ∧
    GC_transition c d a b * GC_transition a b c d=1 := by
  constructor
  · rw [GC_groupoid a b c d a b hc,GC_identity a b ha]
  · rw [GC_groupoid c d a b c d ha,GC_identity c d hc]

theorem GC_transition_det (a b c d : ℤ × ℤ)
    (ha : GC_det a b= -1) (hc : GC_det c d= -1) :
    (GC_transition a b c d).det=1 := by
  have hi : (GC_inv c d).det= -1 := by
    have h := congrArg Matrix.det (GC_inverse c d hc).1
    rw [Matrix.det_mul,GC_basis_det,hc,Matrix.det_one] at h
    linarith
  rw [GC_transition,Matrix.det_mul,GC_basis_det,ha,hi]
  norm_num

end TASA


end


-- SOURCE ag/TASA/ClosureAudit.lean

section



namespace TASA

-- Section I.4: strong divisibility of the universal closing modules.
theorem GC_N_dvd (a b : ℕ) (h : a ∣ b) : MPH_N a ∣ MPH_N b := by
  obtain ⟨k,rfl⟩ := h
  apply (MPH_mod_return_iff _ _).mp
  rw [pow_mul,(MPH_mod_return_iff _ _).mpr (dvd_refl _),one_pow]

theorem GC_N_gcd (a b : ℕ) :
    Nat.gcd (MPH_N a) (MPH_N b)=MPH_N (Nat.gcd a b) := by
  apply Nat.dvd_antisymm
  · apply (MPH_mod_return_iff _ _).mp
    apply pow_gcd_eq_one
    · exact (MPH_mod_return_iff _ _).mpr (Nat.gcd_dvd_left _ _)
    · exact (MPH_mod_return_iff _ _).mpr (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (GC_N_dvd _ _ (Nat.gcd_dvd_left _ _))
      (GC_N_dvd _ _ (Nat.gcd_dvd_right _ _))

-- Section 27.37: the two normalized branches have a fixed recurrence.
theorem GC_odd_two_step (m : ℕ) :
    GC_odd (m+1) = (2*(GC_even (m+1)).1-(GC_odd m).1,
      2*(GC_even (m+1)).2-(GC_odd m).2) := by
  apply Prod.ext <;>
    simp only [GC_odd,GC_even,(MPH_step m).1,(MPH_step m).2] <;> ring

theorem GC_even_two_step (m : ℕ) :
    GC_even (m+1) = (4*(GC_odd m).1-(GC_even m).1,
      4*(GC_odd m).2-(GC_even m).2) := by
  apply Prod.ext <;>
    simp only [GC_odd,GC_even,(MPH_step m).1,(MPH_step m).2] <;> ring

def GC_eta : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;0,-2]
def GC_gram (a b : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (GC_basis a b).transpose*GC_eta*GC_basis a b

theorem GC_gram_entries (a b : ℤ × ℤ) :
    GC_gram a b=!![Q a,GC_bilin a b;GC_bilin a b,Q b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [GC_gram,GC_eta,GC_basis,GC_bilin,Q,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_succ] <;> ring

theorem GC_gram_odd (m : ℕ) :
    GC_gram (GC_odd m) (GC_even (m+1))=!![-1,-2;-2,-2] := by
  rw [GC_gram_entries,GC_odd_norm,GC_even_norm,(GC_adjacent_odd m).2]

theorem GC_gram_even (m : ℕ) :
    GC_gram (GC_even m) (GC_odd m)=!![-2,-2;-2,-1] := by
  rw [GC_gram_entries,GC_even_norm,GC_odd_norm,(GC_adjacent_even m).2]

theorem GC_gram_transport (a b c d : ℤ × ℤ) (hc : GC_det c d= -1) :
    (GC_transition a b c d).transpose*GC_eta*GC_transition a b c d=GC_eta
      ↔ GC_gram a b=GC_gram c d := by
  have hi := GC_inverse c d hc
  have hL : GC_transition a b c d*GC_basis c d=GC_basis a b := by
    rw [GC_transition,mul_assoc,hi.2,mul_one]
  have hconj :
      (GC_basis c d).transpose*
        ((GC_transition a b c d).transpose*GC_eta*GC_transition a b c d)*
          GC_basis c d=GC_gram a b := by
    unfold GC_gram
    rw [← hL,Matrix.transpose_mul]
    noncomm_ring
  constructor
  · intro h
    rw [h] at hconj
    exact hconj.symm
  · intro h
    rw [h] at hconj
    have hh := congrArg (fun M => (GC_inv c d).transpose*M*GC_inv c d) hconj
    have cancel (M : Matrix (Fin 2) (Fin 2) ℤ) :
        (GC_inv c d).transpose*((GC_basis c d).transpose*M*GC_basis c d)*
          GC_inv c d=M := by
      calc
        _ = (GC_basis c d*GC_inv c d).transpose*M*
            (GC_basis c d*GC_inv c d) := by rw [Matrix.transpose_mul]; noncomm_ring
        _ = M := by simp [hi.1]
    unfold GC_gram at hh
    dsimp only at hh
    rw [cancel,cancel] at hh
    exact hh

-- K25: a polynomial identity obstructs an injective intertwiner.
section K25
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

theorem K25_power_intertwines (A : V →ₗ[F] V) (B : W →ₗ[F] W)
    (L : V →ₗ[F] W) (h : ∀ v, L (A v)=B (L v)) (n : ℕ) (v : V) :
    L ((A^[n]) v)=(B^[n]) (L v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h,ih]

theorem K25_no_injective_power_intertwiner
    (A : V →ₗ[F] V) (B : W →ₗ[F] W) (L : V →ₗ[F] W)
    (h : ∀ v, L (A v)=B (L v)) (n : ℕ)
    (hb : ∀ w, (B^[n]) w=0) (ha : ∃ v, (A^[n]) v≠0) :
    ¬ Function.Injective L := by
  intro hi
  obtain ⟨v,hv⟩ := ha
  apply hv
  apply hi
  rw [K25_power_intertwines A B L h n v,hb,map_zero]

end K25

-- K29: a unit cannot be sent to zero by a unital product-preserving map.
theorem K29_unit_nonzero {R S : Type*} [Monoid R] [MonoidWithZero S]
    [Nontrivial S] (f : R →* S) (u v : R) (h : u*v=1) :
    f u≠0 := by
  intro hz
  have he : f u*f v=1 := by rw [← map_mul,h,map_one]
  rw [hz,zero_mul] at he
  exact zero_ne_one he

end TASA


end


