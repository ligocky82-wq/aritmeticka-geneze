import AritmetickaGeneze.GenesisII
set_option Elab.async false
-- SOURCE ag/UDG_Lean/UDG/Chapter01/Core.lean

section



/-!
# UDG Book II — Chapter 1: integer core

This file formalizes only the mathematical layer.  Physical interpretations are
not silently promoted to theorems.  The carrier is `ℤ × ℤ`; no real numbers,
square roots, trigonometric functions, or fitted constants occur here.
-/

namespace UDG.Chapter01

abbrev State := ℤ × ℤ

def unitState : State := (1, 0)

def rootStep (v : State) : State :=
  (v.1 + 2 * v.2, v.1 + v.2)

def rootStepInv (v : State) : State :=
  (-v.1 + 2 * v.2, v.1 - v.2)

def Q (v : State) : ℤ := v.1 ^ 2 - 2 * v.2 ^ 2

def pellStep (v : State) : State := rootStep (rootStep v)

def rootOrbit : ℕ → State
  | 0 => unitState
  | n + 1 => rootStep (rootOrbit n)

def pellOrbit : ℕ → State
  | 0 => unitState
  | n + 1 => pellStep (pellOrbit n)

@[simp] theorem rootOrbit_zero : rootOrbit 0 = unitState := rfl
@[simp] theorem rootOrbit_succ (n : ℕ) : rootOrbit (n + 1) = rootStep (rootOrbit n) := rfl

/-! ## The transition is forced inside the normalized matrix family -/

theorem minimal_transition_unique
    (a b c d : ℤ)
    (ha : a = 1) (hc : c = 1) (hd : d = 1)
    (hdet : a * d - b * c = -1) : b = 2 := by
  subst a
  subst c
  subst d
  omega

/-! ## Exact reversibility over integers -/

@[simp] theorem rootStepInv_rootStep (v : State) :
    rootStepInv (rootStep v) = v := by
  rcases v with ⟨x, y⟩
  simp [rootStep, rootStepInv]
  constructor <;> ring

@[simp] theorem rootStep_rootStepInv (v : State) :
    rootStep (rootStepInv v) = v := by
  rcases v with ⟨x, y⟩
  simp [rootStep, rootStepInv]
  constructor <;> ring

theorem rootStep_injective : Function.Injective rootStep :=
  Function.LeftInverse.injective rootStepInv_rootStep

theorem rootStep_surjective : Function.Surjective rootStep :=
  Function.RightInverse.surjective rootStep_rootStepInv

theorem rootStep_bijective : Function.Bijective rootStep :=
  ⟨rootStep_injective, rootStep_surjective⟩

/-! ## Quadratic residue and sign inversion -/

def symmetricForm (a b : ℤ) (v : State) : ℤ :=
  a * v.1 ^ 2 + b * v.2 ^ 2

theorem rootStepQ (x y : ℤ) :
    Q (rootStep (x, y)) = -Q (x, y) := by
  simp [Q, rootStep]
  ring

theorem normalized_flipped_form_unique
    (a b : ℤ)
    (ha : a = 1)
    (hflip : ∀ x y : ℤ,
      symmetricForm a b (rootStep (x, y)) = -symmetricForm a b (x, y)) :
    b = -2 := by
  have h := hflip 0 1
  simp [symmetricForm, rootStep, ha] at h
  omega

theorem eta_is_normalized_flipped :
    ∀ x y : ℤ,
      symmetricForm 1 (-2) (rootStep (x, y)) =
        -symmetricForm 1 (-2) (x, y) := by
  intro x y
  simp [symmetricForm, rootStep]
  ring

theorem Q_rootStep (v : State) : Q (rootStep v) = -Q v := by
  rcases v with ⟨x, y⟩
  exact rootStepQ x y

theorem pellStep_formula (v : State) :
    pellStep v = (3 * v.1 + 4 * v.2, 2 * v.1 + 3 * v.2) := by
  rcases v with ⟨x, y⟩
  simp [pellStep, rootStep]
  constructor <;> ring

theorem Q_pellStep (v : State) : Q (pellStep v) = Q v := by
  simp only [pellStep, Q_rootStep]
  ring

theorem Q_rootOrbit (n : ℕ) : Q (rootOrbit n) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => norm_num [rootOrbit, unitState, Q]
  | succ n ih =>
      rw [rootOrbit_succ, Q_rootStep, ih]
      simp [pow_succ]

/-! ## Explicit initial orbit and the seed -/

theorem rootOrbit_0 : rootOrbit 0 = (1, 0) := by decide
theorem rootOrbit_1 : rootOrbit 1 = (1, 1) := by decide
theorem rootOrbit_2 : rootOrbit 2 = (3, 2) := by decide
theorem rootOrbit_3 : rootOrbit 3 = (7, 5) := by decide
theorem rootOrbit_4 : rootOrbit 4 = (17, 12) := by decide
theorem rootOrbit_5 : rootOrbit 5 = (41, 29) := by decide
theorem rootOrbit_6 : rootOrbit 6 = (99, 70) := by decide
theorem rootOrbit_8 : rootOrbit 8 = (577, 408) := by decide

theorem seed_is_second_iterate : rootStep (rootStep unitState) = (3, 2) := by
  decide

theorem seed_residue : Q (3, 2) = 1 := by norm_num [Q]

theorem seed_minimal_positive_y
    (x y : ℤ) (hQ : Q (x, y) = 1) (hx : 1 < x) (hy : 0 < y) :
    2 ≤ y := by
  by_contra h
  have hy1 : y = 1 := by omega
  subst y
  simp [Q] at hQ
  have hx2 : 2 ≤ x := by omega
  nlinarith [sq_nonneg (x - 2)]

theorem seed_unique_at_minimal_y
    (x : ℤ) (hQ : Q (x, 2) = 1) (hx : 1 < x) : x = 3 := by
  simp [Q] at hQ
  have hx2 : 2 ≤ x := by omega
  nlinarith [sq_nonneg (x - 3)]

/-! ## Parity invariants -/

theorem rootOrbit_first_mod_two (n : ℕ) :
    (rootOrbit n).1 % 2 = 1 := by
  induction n with
  | zero => norm_num [rootOrbit, unitState]
  | succ n ih =>
      rw [rootOrbit_succ]
      simp only [rootStep]
      omega

theorem rootOrbit_second_mod_two (n : ℕ) :
    (rootOrbit n).2 % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => norm_num [rootOrbit, unitState]
  | succ n ih =>
      rw [rootOrbit_succ]
      simp only [rootStep]
      have hx := rootOrbit_first_mod_two n
      omega

/-! ## The zero law by integer descent -/

theorem no_nonzero_zero_residue :
    ¬ ∃ x y : ℤ, Q (x, y) = 0 ∧ (x ≠ 0 ∨ y ≠ 0) := by
  classical
  intro hExists
  let C : ℕ → Prop := fun n =>
    ∃ x y : ℤ, Q (x, y) = 0 ∧ (x ≠ 0 ∨ y ≠ 0) ∧
      x.natAbs + y.natAbs = n
  have hC : ∃ n, C n := by
    rcases hExists with ⟨x, y, hQ, hne⟩
    exact ⟨x.natAbs + y.natAbs, x, y, hQ, hne, rfl⟩
  obtain ⟨x, y, hQ, hne, hsize⟩ := Nat.find_spec hC
  have hEq : x ^ 2 = 2 * y ^ 2 := by
    simpa [Q] using sub_eq_zero.mp hQ
  have hxPow : (2 : ℤ) ∣ x ^ 2 := ⟨y ^ 2, hEq⟩
  have hxEven : (2 : ℤ) ∣ x :=
    Int.Prime.dvd_pow' Nat.prime_two hxPow
  rcases hxEven with ⟨x', hx'⟩
  have hyEq : y ^ 2 = 2 * x' ^ 2 := by
    rw [hx'] at hEq
    nlinarith
  have hyPow : (2 : ℤ) ∣ y ^ 2 := ⟨x' ^ 2, hyEq⟩
  have hyEven : (2 : ℤ) ∣ y :=
    Int.Prime.dvd_pow' Nat.prime_two hyPow
  rcases hyEven with ⟨y', hy'⟩
  have hQ' : Q (x', y') = 0 := by
    rw [hx', hy'] at hQ
    simp only [Q] at hQ ⊢
    nlinarith
  have hne' : x' ≠ 0 ∨ y' ≠ 0 := by
    by_cases hx0 : x' = 0
    · right
      intro hy0
      apply hne.elim
      · intro hxne
        apply hxne
        calc x = 2 * x' := hx'
             _ = 0 := by simp [hx0]
      · intro hyne
        apply hyne
        calc y = 2 * y' := hy'
             _ = 0 := by simp [hy0]
    · exact Or.inl hx0
  have hAbsX : x.natAbs = 2 * x'.natAbs := by
    rw [hx', Int.natAbs_mul]
    norm_num
  have hAbsY : y.natAbs = 2 * y'.natAbs := by
    rw [hy', Int.natAbs_mul]
    norm_num
  have hPositive : 0 < x'.natAbs + y'.natAbs := by
    rcases hne' with hxne | hyne
    · exact Nat.add_pos_left (Int.natAbs_pos.mpr hxne) _
    · exact Nat.add_pos_right _ (Int.natAbs_pos.mpr hyne)
  have hSmaller : x'.natAbs + y'.natAbs < Nat.find hC := by
    rw [← hsize, hAbsX, hAbsY]
    omega
  have hCandidate : C (x'.natAbs + y'.natAbs) :=
    ⟨x', y', hQ', hne', rfl⟩
  exact (Nat.not_lt_of_ge (Nat.find_min' hC hCandidate)) hSmaller

theorem zero_residue_iff_zero (x y : ℤ) :
    Q (x, y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hQ
    by_contra hxy
    have hne : x ≠ 0 ∨ y ≠ 0 := not_and_or.mp hxy
    exact no_nonzero_zero_residue ⟨x, y, hQ, hne⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [Q]

/-! ## Second-order recurrence -/

theorem rootStep_twice (v : State) :
    rootStep (rootStep v) =
      (2 * (rootStep v).1 + v.1, 2 * (rootStep v).2 + v.2) := by
  rcases v with ⟨x, y⟩
  simp [rootStep]
  constructor <;> ring

theorem rootOrbit_recurrence (n : ℕ) :
    rootOrbit (n + 2) =
      (2 * (rootOrbit (n + 1)).1 + (rootOrbit n).1,
       2 * (rootOrbit (n + 1)).2 + (rootOrbit n).2) := by
  rw [show n + 2 = (n + 1) + 1 by omega, rootOrbit_succ]
  rw [rootOrbit_succ]
  exact rootStep_twice (rootOrbit n)

end UDG.Chapter01


end


-- SOURCE ag/UDG_Lean/UDG/Chapter03/PairAlgebra.lean

section



/-!
# UDG Book II — Chapter 3: closed Pell pair algebra

The file proves the algebraic claims independently of any historical or physical
interpretation.  `pairMul` is the integer realization of multiplication in the
basis `(1, ε)` with the formal rule `ε² = 2`; no square root is introduced.
-/

namespace UDG.Chapter03

open UDG.Chapter01

def pairMul (a b : State) : State :=
  (a.1 * b.1 + 2 * a.2 * b.2,
   a.1 * b.2 + a.2 * b.1)

infixl:70 " ⋆ " => pairMul

def pairConj (a : State) : State := (a.1, -a.2)

@[simp] theorem pairMul_fst (a b : State) :
    (a ⋆ b).1 = a.1 * b.1 + 2 * a.2 * b.2 := rfl

@[simp] theorem pairMul_snd (a b : State) :
    (a ⋆ b).2 = a.1 * b.2 + a.2 * b.1 := rfl

theorem pairMul_comm (a b : State) : a ⋆ b = b ⋆ a := by
  apply Prod.ext <;> simp [pairMul] <;> ring

theorem pairMul_assoc (a b c : State) : (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) := by
  apply Prod.ext <;> simp [pairMul] <;> ring

@[simp] theorem unit_pairMul (a : State) : unitState ⋆ a = a := by
  apply Prod.ext <;> simp [pairMul, unitState]

@[simp] theorem pairMul_unit (a : State) : a ⋆ unitState = a := by
  rw [pairMul_comm]
  exact unit_pairMul a

theorem Q_pairMul (a b : State) : Q (a ⋆ b) = Q a * Q b := by
  simp [Q, pairMul]
  ring

@[simp] theorem Q_pairConj (a : State) : Q (pairConj a) = Q a := by
  simp [Q, pairConj]

theorem pairMul_conj (a : State) :
    a ⋆ pairConj a = (Q a, 0) := by
  apply Prod.ext <;> simp [pairMul, pairConj, Q] <;> ring

def G1 := {a : State // Q a = 1}

def g1Unit : G1 := ⟨unitState, by norm_num [unitState, Q]⟩

def g1Mul (a b : G1) : G1 :=
  ⟨a.1 ⋆ b.1, by rw [Q_pairMul, a.2, b.2]; norm_num⟩

def g1Inv (a : G1) : G1 :=
  ⟨pairConj a.1, by simpa using a.2⟩

theorem g1Mul_assoc (a b c : G1) :
    g1Mul (g1Mul a b) c = g1Mul a (g1Mul b c) := by
  apply Subtype.ext
  exact pairMul_assoc a.1 b.1 c.1

theorem g1Mul_comm (a b : G1) : g1Mul a b = g1Mul b a := by
  apply Subtype.ext
  exact pairMul_comm a.1 b.1

theorem g1Unit_mul (a : G1) : g1Mul g1Unit a = a := by
  apply Subtype.ext
  exact unit_pairMul a.1

theorem g1Mul_inv (a : G1) : g1Mul a (g1Inv a) = g1Unit := by
  apply Subtype.ext
  change a.1 ⋆ pairConj a.1 = unitState
  rw [pairMul_conj, a.2]
  rfl

def seed : State := (3, 2)

theorem seed_in_G1 : Q seed = 1 := by norm_num [seed, Q]

theorem pellStep_is_seed_mul (v : State) : pellStep v = seed ⋆ v := by
  rw [pellStep_formula]
  apply Prod.ext
  · simp [seed, pairMul]
  · simp [seed, pairMul]
    ring

def pairPow (a : State) : ℕ → State
  | 0 => unitState
  | n + 1 => pairPow a n ⋆ a

@[simp] theorem pairPow_zero (a : State) : pairPow a 0 = unitState := rfl
@[simp] theorem pairPow_succ (a : State) (n : ℕ) :
    pairPow a (n + 1) = pairPow a n ⋆ a := rfl

theorem Q_pairPow (a : State) (n : ℕ) : Q (pairPow a n) = Q a ^ n := by
  induction n with
  | zero => norm_num [pairPow, unitState, Q]
  | succ n ih =>
      rw [pairPow_succ, Q_pairMul, ih, pow_succ]

theorem Q_seed_pow (n : ℕ) : Q (pairPow seed n) = 1 := by
  rw [Q_pairPow, seed_in_G1]
  simp

theorem seed_pow_1 : pairPow seed 1 = (3, 2) := by decide
theorem seed_pow_2 : pairPow seed 2 = (17, 12) := by decide
theorem seed_pow_3 : pairPow seed 3 = (99, 70) := by decide
theorem seed_pow_4 : pairPow seed 4 = (577, 408) := by decide
theorem seed_pow_5 : pairPow seed 5 = (3363, 2378) := by decide
theorem seed_pow_6 : pairPow seed 6 = (19601, 13860) := by decide

theorem pellOrbit_eq_seed_pow (n : ℕ) : pellOrbit n = pairPow seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pellOrbit, ih, pellStep_is_seed_mul, pairMul_comm]
      rfl

end UDG.Chapter03


end


-- SOURCE ag/UDG_Lean/UDG/Chapter04/ModularTower.lean

section



/-!
# UDG Book II — Chapter 4: modular tower 20–30–60

This layer proves the divisibility skeleton and the two residue registers.  It
does not identify them with physical scales; that later reading remains tagged
as a construction or hypothesis in the monograph.
-/

namespace UDG.Chapter04

open UDG.Chapter01

def PairModEq (M : ℤ) (a b : State) : Prop :=
  Int.ModEq M a.1 b.1 ∧ Int.ModEq M a.2 b.2

theorem projection_fiber (M x y k l : ℤ) :
    PairModEq M (x + M * k, y + M * l) (x, y) := by
  constructor <;> simp [PairModEq, Int.ModEq]

theorem tower_60_to_20 (a b : State) (h : PairModEq 60 a b) :
    PairModEq 20 a b := by
  rcases h with ⟨hx, hy⟩
  exact ⟨hx.of_dvd (by norm_num), hy.of_dvd (by norm_num)⟩

theorem tower_60_to_30 (a b : State) (h : PairModEq 60 a b) :
    PairModEq 30 a b := by
  rcases h with ⟨hx, hy⟩
  exact ⟨hx.of_dvd (by norm_num), hy.of_dvd (by norm_num)⟩

theorem gcd_20_30 : Nat.gcd 20 30 = 10 := by norm_num
theorem lcm_20_30 : Nat.lcm 20 30 = 60 := by norm_num

theorem residue_register_20 (v : State) (h : Q v = 1 ∨ Q v = -1) :
    Q v % 20 = 1 ∨ Q v % 20 = 19 := by
  rcases h with h | h
  · left; omega
  · right; omega

theorem residue_register_30 (v : State) (h : Q v = 1 ∨ Q v = -1) :
    Q v % 30 = 1 ∨ Q v % 30 = 29 := by
  rcases h with h | h
  · left; omega
  · right; omega

theorem rootOrbit_residue_pm_one (n : ℕ) :
    Q (rootOrbit n) = 1 ∨ Q (rootOrbit n) = -1 := by
  rw [Q_rootOrbit]
  rcases Nat.even_or_odd n with hn | hn
  · left
    exact Even.neg_one_pow hn
  · right
    exact Odd.neg_one_pow hn

theorem rootOrbit_register_20 (n : ℕ) :
    Q (rootOrbit n) % 20 = 1 ∨ Q (rootOrbit n) % 20 = 19 :=
  residue_register_20 _ (rootOrbit_residue_pm_one n)

theorem rootOrbit_register_30 (n : ℕ) :
    Q (rootOrbit n) % 30 = 1 ∨ Q (rootOrbit n) % 30 = 29 :=
  residue_register_30 _ (rootOrbit_residue_pm_one n)

theorem register20_closed_mul (a b : ℤ)
    (ha : a % 20 = 1 ∨ a % 20 = 19)
    (hb : b % 20 = 1 ∨ b % 20 = 19) :
    (a * b) % 20 = 1 ∨ (a * b) % 20 = 19 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · left
    calc (a * b) % 20 = (a % 20 * (b % 20)) % 20 := Int.mul_emod a b 20
         _ = 1 := by rw [ha, hb]; norm_num
  · right
    calc (a * b) % 20 = (a % 20 * (b % 20)) % 20 := Int.mul_emod a b 20
         _ = 19 := by rw [ha, hb]; norm_num
  · right
    calc (a * b) % 20 = (a % 20 * (b % 20)) % 20 := Int.mul_emod a b 20
         _ = 19 := by rw [ha, hb]; norm_num
  · left
    calc (a * b) % 20 = (a % 20 * (b % 20)) % 20 := Int.mul_emod a b 20
         _ = 1 := by rw [ha, hb]; norm_num

theorem register30_closed_mul (a b : ℤ)
    (ha : a % 30 = 1 ∨ a % 30 = 29)
    (hb : b % 30 = 1 ∨ b % 30 = 29) :
    (a * b) % 30 = 1 ∨ (a * b) % 30 = 29 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · left
    calc (a * b) % 30 = (a % 30 * (b % 30)) % 30 := Int.mul_emod a b 30
         _ = 1 := by rw [ha, hb]; norm_num
  · right
    calc (a * b) % 30 = (a % 30 * (b % 30)) % 30 := Int.mul_emod a b 30
         _ = 29 := by rw [ha, hb]; norm_num
  · right
    calc (a * b) % 30 = (a % 30 * (b % 30)) % 30 := Int.mul_emod a b 30
         _ = 29 := by rw [ha, hb]; norm_num
  · left
    calc (a * b) % 30 = (a % 30 * (b % 30)) % 30 := Int.mul_emod a b 30
         _ = 1 := by rw [ha, hb]; norm_num

end UDG.Chapter04


end


-- SOURCE ag/UDG_Lean/UDG/Chapter05/Plaquette.lean

section



/-!
# UDG Book II — Chapter 5: embedding in ℤ⁴ and Pell plaquettes

This file checks the finite matrix layer of Chapter 5.  The matrices `J4`,
`Bx`, `By`, and `Bz` are construction data.  Every determinant, inverse,
isometry, commutator, and nilpotence statement below is derived from them.
No limit, real coordinate, trigonometric function, or matrix logarithm occurs.
-/

namespace UDG.Chapter05

open Matrix

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℤ
abbrev Vec4 := Fin 4 → ℤ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℤ
abbrev Vec3 := Fin 3 → ℤ

def J4 : Mat4 := !![
  1,  0,  0,  0;
  0, -2,  0,  0;
  0,  0, -2,  0;
  0,  0,  0, -2]

def Bx : Mat4 := !![
  3, 4, 0, 0;
  2, 3, 0, 0;
  0, 0, 1, 0;
  0, 0, 0, 1]

def By : Mat4 := !![
  3, 0, 4, 0;
  0, 1, 0, 0;
  2, 0, 3, 0;
  0, 0, 0, 1]

def Bz : Mat4 := !![
  3, 0, 0, 4;
  0, 1, 0, 0;
  0, 0, 1, 0;
  2, 0, 0, 3]

def BxInv : Mat4 := !![
   3, -4, 0, 0;
  -2,  3, 0, 0;
   0,  0, 1, 0;
   0,  0, 0, 1]

def ByInv : Mat4 := !![
   3, 0, -4, 0;
   0, 1,  0, 0;
  -2, 0,  3, 0;
   0, 0,  0, 1]

def BzInv : Mat4 := !![
   3, 0, 0, -4;
   0, 1, 0,  0;
   0, 0, 1,  0;
  -2, 0, 0,  3]

/-! ## Unimodularity, integer inverses, and preservation of `J4` -/

theorem det_Bx : Matrix.det Bx = 1 := by decide
theorem det_By : Matrix.det By = 1 := by decide
theorem det_Bz : Matrix.det Bz = 1 := by decide

theorem Bx_inv_right : Bx * BxInv = 1 := by decide
theorem Bx_inv_left  : BxInv * Bx = 1 := by decide
theorem By_inv_right : By * ByInv = 1 := by decide
theorem By_inv_left  : ByInv * By = 1 := by decide
theorem Bz_inv_right : Bz * BzInv = 1 := by decide
theorem Bz_inv_left  : BzInv * Bz = 1 := by decide

theorem Bx_preserves_J4 : Bx.transpose * J4 * Bx = J4 := by decide
theorem By_preserves_J4 : By.transpose * J4 * By = J4 := by decide
theorem Bz_preserves_J4 : Bz.transpose * J4 * Bz = J4 := by decide

/-! ## Noncommutativity and the oriented `xy` plaquette -/

def BxByDifference : Mat4 := Bx * By - By * Bx

theorem BxByDifference_explicit : BxByDifference = !![
   0, -8,  8, 0;
   4,  0,  8, 0;
  -4, -8,  0, 0;
   0,  0,  0, 0] := by decide

theorem Bx_By_noncommute : Bx * By ≠ By * Bx := by decide

def Cxy : Mat4 := Bx * By * BxInv * ByInv

theorem Cxy_explicit : Cxy = !![
  33, -24, -40, 0;
  20, -15, -24, 0;
  12,  -8, -15, 0;
   0,   0,   0, 1] := by decide

theorem Cxy_nontrivial : Cxy ≠ 1 := by decide
theorem det_Cxy : Matrix.det Cxy = 1 := by decide
theorem Cxy_preserves_J4 : Cxy.transpose * J4 * Cxy = J4 := by decide

def Cyx : Mat4 := By * Bx * ByInv * BxInv

theorem opposite_orientation_right : Cxy * Cyx = 1 := by decide
theorem opposite_orientation_left : Cyx * Cxy = 1 := by decide

/-! ## Nilpotent change register -/

def Nxy : Mat4 := Cxy - 1

theorem Nxy_explicit : Nxy = !![
  32, -24, -40, 0;
  20, -16, -24, 0;
  12,  -8, -16, 0;
   0,   0,   0, 0] := by decide

theorem Nxy_sq_explicit : Nxy ^ 2 = !![
  64, -64, -64, 0;
  32, -32, -32, 0;
  32, -32, -32, 0;
   0,   0,   0, 0] := by decide

theorem Nxy_cube_zero : Nxy ^ 3 = 0 := by decide
theorem Nxy_nonzero : Nxy ≠ 0 := by decide
theorem Nxy_sq_nonzero : Nxy ^ 2 ≠ 0 := by decide

def nCol0 : Vec4 := ![32, 20, 12, 0]
def nCol1 : Vec4 := ![-24, -16, -8, 0]
def terminalDirection : Vec4 := ![2, 1, 1, 0]

theorem Nxy_action (a b c d : ℤ) :
    Nxy.mulVec ![a,b,c,d] =
      (a - 2*c) • nCol0 + (b - c) • nCol1 := by
  rw [Nxy_explicit]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, nCol0, nCol1] <;> ring

theorem Nxy_generators_independent (p q : ℤ)
    (h : p • nCol0 + q • nCol1 = 0) : p = 0 ∧ q = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  norm_num [nCol0, nCol1] at h0 h1
  constructor <;> omega

theorem Nxy_sq_action (a b c d : ℤ) :
    (Nxy ^ 2).mulVec ![a,b,c,d] =
      (32 * (a-b-c)) • terminalDirection := by
  rw [Nxy_sq_explicit]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, terminalDirection] <;> ring

theorem terminalDirection_nonzero : terminalDirection ≠ 0 := by decide

theorem terminalDirection_killed : Nxy.mulVec terminalDirection = 0 := by
  decide

/-! The preceding four theorems are a rank certificate over `ℤ`:
`im Nxy` has exactly two independent generators, while `im Nxy²` consists of
multiples of one nonzero vector and `Nxy³=0`.  Thus no field extension is
needed to certify the filtration `2 → 1 → 0`. -/

/-! ## The other two canonical spatial planes -/

def Cyz : Mat4 := By * Bz * ByInv * BzInv
def Czx : Mat4 := Bz * Bx * BzInv * BxInv
def Nyz : Mat4 := Cyz - 1
def Nzx : Mat4 := Czx - 1

theorem det_Cyz : Matrix.det Cyz = 1 := by decide
theorem det_Czx : Matrix.det Czx = 1 := by decide
theorem Cyz_preserves_J4 : Cyz.transpose * J4 * Cyz = J4 := by decide
theorem Czx_preserves_J4 : Czx.transpose * J4 * Czx = J4 := by decide
theorem Nyz_cube_zero : Nyz ^ 3 = 0 := by decide
theorem Nzx_cube_zero : Nzx ^ 3 = 0 := by decide
theorem Nyz_nonzero : Nyz ≠ 0 := by decide
theorem Nzx_nonzero : Nzx ≠ 0 := by decide
theorem Nyz_sq_nonzero : Nyz ^ 2 ≠ 0 := by decide
theorem Nzx_sq_nonzero : Nzx ^ 2 ≠ 0 := by decide

/-! ## Geometric three-channel -/

def Sgeom : Mat3 := !![
  0, 0, 1;
  1, 0, 0;
  0, 1, 0]

def SgeomInv : Mat3 := !![
  0, 1, 0;
  0, 0, 1;
  1, 0, 0]

def Dgeom : Mat3 := Sgeom - SgeomInv

theorem Sgeom_cube : Sgeom ^ 3 = 1 := by decide
theorem Sgeom_inverse_right : Sgeom * SgeomInv = 1 := by decide
theorem Sgeom_inverse_left : SgeomInv * Sgeom = 1 := by decide

theorem Dgeom_explicit : Dgeom = !![
   0, -1,  1;
   1,  0, -1;
  -1,  1,  0] := by decide

theorem Dgeom_action (a b c : ℤ) :
    Dgeom.mulVec ![a,b,c] = ![-b+c, a-c, -a+b] := by
  rw [Dgeom_explicit]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem Dgeom_kernel_forward (a b c : ℤ)
    (h : Dgeom.mulVec ![a,b,c] = 0) : a = b ∧ b = c := by
  rw [Dgeom_action] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  constructor <;> omega

theorem Dgeom_kernel_backward (a b c : ℤ)
    (h : a = b ∧ b = c) : Dgeom.mulVec ![a,b,c] = 0 := by
  rcases h with ⟨rfl, rfl⟩
  rw [Dgeom_action]
  ext i
  fin_cases i <;> simp

theorem Dgeom_kernel_iff (a b c : ℤ) :
    Dgeom.mulVec ![a,b,c] = 0 ↔ a = b ∧ b = c :=
  ⟨Dgeom_kernel_forward a b c, Dgeom_kernel_backward a b c⟩

end UDG.Chapter05


end


-- SOURCE ag/UDG_Lean/UDG/Chapter06/Phase.lean

section



/-!
# UDG Book II — Chapter 6: from modulus 30 to three discrete phases

The oriented and squared channels are construction choices.  Once frozen, the
period, complete image, exclusion of `(19,19)`, and factorization through the
three-cycle are finite theorems checked by the kernel.
-/

namespace UDG.Chapter06

open Matrix

abbrev Z30 := ZMod 30
abbrev Mat2Z30 := Matrix (Fin 2) (Fin 2) Z30

def P30 : Mat2Z30 := !![3,4; 2,3]

theorem P30_pow_12 : P30 ^ 12 = 1 := by decide

theorem P30_pow_1_ne  : P30 ^ 1  ≠ 1 := by decide
theorem P30_pow_2_ne  : P30 ^ 2  ≠ 1 := by decide
theorem P30_pow_3_ne  : P30 ^ 3  ≠ 1 := by decide
theorem P30_pow_4_ne  : P30 ^ 4  ≠ 1 := by decide
theorem P30_pow_5_ne  : P30 ^ 5  ≠ 1 := by decide
theorem P30_pow_6_ne  : P30 ^ 6  ≠ 1 := by decide
theorem P30_pow_7_ne  : P30 ^ 7  ≠ 1 := by decide
theorem P30_pow_8_ne  : P30 ^ 8  ≠ 1 := by decide
theorem P30_pow_9_ne  : P30 ^ 9  ≠ 1 := by decide
theorem P30_pow_10_ne : P30 ^ 10 ≠ 1 := by decide
theorem P30_pow_11_ne : P30 ^ 11 ≠ 1 := by decide

theorem P30_no_earlier_return (n : ℕ) (h1 : 1 ≤ n) (h12 : n < 12) :
    P30 ^ n ≠ 1 := by
  interval_cases n <;> decide

theorem P30_exact_period_12 :
    P30 ^ 12 = 1 ∧ ∀ n : ℕ, 1 ≤ n → n < 12 → P30 ^ n ≠ 1 :=
  ⟨P30_pow_12, P30_no_earlier_return⟩

theorem P30_half_cycle : P30 ^ 6 = !![11,0;0,11] := by decide
theorem P30_half_cycle_involution : (P30 ^ 6) ^ 2 = 1 := by decide

def state30 (n : ℕ) : Z30 × Z30 := ((P30 ^ n) 0 0, (P30 ^ n) 1 0)

def channelMinus (n : ℕ) : Z30 := (state30 n).1 - 2 * (state30 n).2
def channelPlus  (n : ℕ) : Z30 := (state30 n).1 + 2 * (state30 n).2

def zonePair (n : ℕ) : Z30 × Z30 :=
  ((channelMinus n)^2, (channelPlus n)^2)

def phasePair (r : ℕ) : Z30 × Z30 :=
  if r % 3 = 0 then (1,1)
  else if r % 3 = 1 then (1,19)
  else (19,1)

theorem full_zone_table : (List.range 12).map zonePair =
    [(1,1),(1,19),(19,1),(1,1),(1,19),(19,1),
     (1,1),(1,19),(19,1),(1,1),(1,19),(19,1)] := by
  decide

theorem P30_add_12 (n : ℕ) : P30 ^ (n + 12) = P30 ^ n := by
  rw [pow_add, P30_pow_12]
  simp

theorem zonePair_add_12 (n : ℕ) : zonePair (n + 12) = zonePair n := by
  simp only [zonePair, channelMinus, channelPlus, state30, P30_add_12]

theorem zonePair_eq_phasePair (n : ℕ) : zonePair n = phasePair (n % 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 12
      · interval_cases n <;> decide
      · have h12 : 12 ≤ n := by omega
        let m := n - 12
        have hm : m < n := by omega
        have hmn : m + 12 = n := by omega
        rw [← hmn, zonePair_add_12, ih m hm]
        simp [phasePair, Nat.add_mod]

theorem exactly_three_zone_pairs (n : ℕ) :
    zonePair n = (1,1) ∨ zonePair n = (1,19) ∨ zonePair n = (19,1) := by
  rw [zonePair_eq_phasePair]
  unfold phasePair
  split_ifs <;> simp

theorem forbidden_zone_pair (n : ℕ) : zonePair n ≠ (19,19) := by
  rcases exactly_three_zone_pairs n with h | h | h <;> rw [h] <;> decide

/-! ## The exact 12-to-3 factor map -/

abbrev Mat12 := Matrix (Fin 12) (Fin 12) ℤ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℤ
abbrev Mat3x12 := Matrix (Fin 3) (Fin 12) ℤ
abbrev Mat12x3 := Matrix (Fin 12) (Fin 3) ℤ
abbrev Vec12 := Fin 12 → ℤ

def T12 : Mat12 := fun i j => if i.val = (j.val + 1) % 12 then 1 else 0
def T12Inv : Mat12 := fun i j => if j.val = (i.val + 1) % 12 then 1 else 0

def T3 : Mat3 := !![0,0,1; 1,0,0; 0,1,0]
def T3Inv : Mat3 := !![0,1,0; 0,0,1; 1,0,0]

def F : Mat3x12 := fun i j => if j.val % 3 = i.val then 1 else 0

def D12 : Mat12 := T12 - T12Inv
def Dphase : Mat3 := T3 - T3Inv

theorem T12_inverse_right : T12 * T12Inv = 1 := by decide
theorem T12_inverse_left : T12Inv * T12 = 1 := by decide
theorem T3_cube : T3 ^ 3 = 1 := by decide

theorem factor_intertwines_shift : F * T12 = T3 * F := by decide
theorem factor_intertwines_inverse : F * T12Inv = T3Inv * F := by decide
theorem factor_intertwines_difference : F * D12 = Dphase * F := by decide

theorem factor_gram : F * F.transpose = 4 • (1 : Mat3) := by decide

def uniform12 : Vec12 := fun _ => 1
def alternating12 : Vec12 := fun i => if Even i.val then 1 else -1

theorem factor_uniform : F.mulVec uniform12 = ![4,4,4] := by decide
theorem factor_kills_alternating : F.mulVec alternating12 = 0 := by decide

theorem Dphase_matches_geometry : Dphase = UDG.Chapter05.Dgeom := by decide
theorem T3_matches_geometry : T3 = UDG.Chapter05.Sgeom := by decide

theorem Dphase_action (a b c : ℤ) :
    Dphase.mulVec ![a,b,c] = ![-b+c, a-c, -a+b] := by
  change UDG.Chapter05.Dgeom.mulVec ![a,b,c] = _
  exact UDG.Chapter05.Dgeom_action a b c

theorem Dphase_kernel_iff (a b c : ℤ) :
    Dphase.mulVec ![a,b,c] = 0 ↔ a = b ∧ b = c := by
  change UDG.Chapter05.Dgeom.mulVec ![a,b,c] = 0 ↔ _
  exact UDG.Chapter05.Dgeom_kernel_iff a b c

end UDG.Chapter06


end


-- SOURCE ag/UDG_Lean/UDG/Chapter07/Clock.lean

section



/-!
# UDG Book II — Chapter 7: discrete clock registers

This file verifies the finite arithmetic behind the words *tick*, *period* and
*history*.  It does not identify one algebraic tick with a physical second.
That identification would require an empirical terminal map and is therefore
outside the theorem layer proved here.
-/

namespace UDG.Chapter07

open Matrix
open UDG.Chapter01

abbrev Z10 := ZMod 10
abbrev Mat2Z10 := Matrix (Fin 2) (Fin 2) Z10

def T10 : Mat2Z10 := !![1,2; 1,1]
def P10 : Mat2Z10 := !![3,4; 2,3]

theorem P10_eq_T10_sq : P10 = T10 ^ 2 := by decide

/-! ## Exact periods of the root and Pell clocks -/

theorem T10_pow_12 : T10 ^ 12 = 1 := by decide
theorem T10_half_cycle : T10 ^ 6 = -1 := by decide

theorem T10_no_earlier_return (n : ℕ) (h1 : 1 ≤ n) (h12 : n < 12) :
    T10 ^ n ≠ 1 := by
  interval_cases n <;> decide

theorem T10_exact_period_12 :
    T10 ^ 12 = 1 ∧ ∀ n : ℕ, 1 ≤ n → n < 12 → T10 ^ n ≠ 1 :=
  ⟨T10_pow_12, T10_no_earlier_return⟩

theorem P10_pow_6 : P10 ^ 6 = 1 := by decide

theorem P10_no_earlier_return (n : ℕ) (h1 : 1 ≤ n) (h6 : n < 6) :
    P10 ^ n ≠ 1 := by
  interval_cases n <;> decide

theorem P10_exact_period_6 :
    P10 ^ 6 = 1 ∧ ∀ n : ℕ, 1 ≤ n → n < 6 → P10 ^ n ≠ 1 :=
  ⟨P10_pow_6, P10_no_earlier_return⟩

/-! ## The common quotient of the mod-20 and mod-30 residue registers -/

theorem common_residue_channel (n : ℕ) :
    (Q (rootOrbit n) % 20) % 10 = Q (rootOrbit n) % 10 ∧
    (Q (rootOrbit n) % 30) % 10 = Q (rootOrbit n) % 10 := by
  rcases UDG.Chapter04.rootOrbit_residue_pm_one n with h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num

theorem root_tick_register (n : ℕ) :
    Q (rootOrbit n) % 10 = 1 ∨ Q (rootOrbit n) % 10 = 9 := by
  rcases UDG.Chapter04.rootOrbit_residue_pm_one n with h | h
  · left
    omega
  · right
    omega

/-! ## The three-valued hand read from the complete six-state Pell clock -/

def state10 (n : ℕ) : Z10 × Z10 := ((P10 ^ n) 0 0, (P10 ^ n) 1 0)

def clockHand (n : ℕ) : Z10 × Z10 :=
  (((state10 n).1 - 2 * (state10 n).2) ^ 2,
   ((state10 n).1 + 2 * (state10 n).2) ^ 2)

def phaseHand (r : ℕ) : Z10 × Z10 :=
  if r % 3 = 0 then (1,1)
  else if r % 3 = 1 then (1,9)
  else (9,1)

theorem complete_P10_clock_table : (List.range 6).map state10 =
    [(1,0),(3,2),(7,2),(9,0),(7,8),(3,8)] := by
  decide

theorem complete_hand_table : (List.range 6).map clockHand =
    [(1,1),(1,9),(9,1),(1,1),(1,9),(9,1)] := by
  decide

theorem P10_add_6 (n : ℕ) : P10 ^ (n + 6) = P10 ^ n := by
  rw [pow_add, P10_pow_6]
  simp

theorem clockHand_add_6 (n : ℕ) : clockHand (n + 6) = clockHand n := by
  simp only [clockHand, state10, P10_add_6]

theorem clockHand_eq_phaseHand (n : ℕ) :
    clockHand n = phaseHand (n % 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> decide
      · have h6 : 6 ≤ n := by omega
        let m := n - 6
        have hm : m < n := by omega
        have hmn : m + 6 = n := by omega
        rw [← hmn, clockHand_add_6, ih m hm]
        simp [phaseHand, Nat.add_mod]

theorem exactly_three_clock_hands (n : ℕ) :
    clockHand n = (1,1) ∨ clockHand n = (1,9) ∨ clockHand n = (9,1) := by
  rw [clockHand_eq_phaseHand]
  unfold phaseHand
  split_ifs <;> simp

theorem clock_hand_exact_period_three :
    (∀ n : ℕ, clockHand (n + 3) = clockHand n) ∧
    clockHand 1 ≠ clockHand 0 ∧ clockHand 2 ≠ clockHand 0 := by
  constructor
  · intro n
    rw [clockHand_eq_phaseHand, clockHand_eq_phaseHand]
    simp [phaseHand, Nat.add_mod]
  · decide

/-! The pair `(n mod 2, n mod 3)` uniquely determines a six-state position. -/

theorem clock_gear_injective_below_six (m n : ℕ)
    (hm : m < 6) (hn : n < 6)
    (h2 : m % 2 = n % 2) (h3 : m % 3 = n % 3) : m = n := by
  interval_cases m <;> interval_cases n <;> norm_num at h2 h3 ⊢

/-! ## Append-only history: a theorem about a data structure, not thermodynamics -/

def TickHistory (n : ℕ) : List Unit := List.replicate n ()

@[simp] theorem tickHistory_length (n : ℕ) : (TickHistory n).length = n := by
  simp [TickHistory]

theorem history_strictly_grows (n : ℕ) :
    (TickHistory n).length < (TickHistory (n + 1)).length := by
  simp

theorem history_no_positive_return (n r : ℕ) (hr : 0 < r) :
    TickHistory (n + r) ≠ TickHistory n := by
  intro h
  have hl := congrArg List.length h
  simp at hl
  omega

/-! ## Normalized one-channel quadratic action -/

def quadraticFamily (c r : ℤ) : ℤ := c * r ^ 2
def eventAction (r : ℤ) : ℤ := r ^ 2

theorem normalized_quadratic_unique (c : ℤ)
    (h : quadraticFamily c 1 = 1) :
    ∀ r : ℤ, quadraticFamily c r = eventAction r := by
  have hc : c = 1 := by simpa [quadraticFamily] using h
  intro r
  simp [quadraticFamily, eventAction, hc]

theorem eventAction_orientation_invariant (r : ℤ) :
    eventAction (-r) = eventAction r := by
  simp [eventAction]

theorem opposite_pair_action (r : ℤ) :
    eventAction r + eventAction (-r) = 2 * r ^ 2 := by
  simp [eventAction]
  ring

end UDG.Chapter07


end


-- SOURCE ag/UDG_Lean/UDG/Chapter08/Chirality.lean

section



/-!
# UDG Book II — Chapter 8: polarity and the oriented three-cycle

The verified content is entirely integral.  `D3` distinguishes the two
orientations of the derived three-cycle; no particle charge or measured spin
is introduced by these theorems.
-/

namespace UDG.Chapter08

open Matrix
open scoped Kronecker
open UDG.Chapter05 UDG.Chapter06

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℤ
abbrev Vec3 := Fin 3 → ℤ

def D3 : Mat3 := Dphase

def L3 : Mat3 := !![
   2, -1, -1;
  -1,  2, -1;
  -1, -1,  2]

def R3 : Mat3 := !![
  1,0,0;
  0,0,1;
  0,1,0]

theorem D3_explicit : D3 = !![
   0, -1,  1;
   1,  0, -1;
  -1,  1,  0] := by decide

theorem D3_skew_transpose : D3.transpose = -D3 := by decide
theorem D3_sq_laplacian : D3 ^ 2 = -L3 := by decide
theorem D3_cube_relation : D3 ^ 3 = (-3 : ℤ) • D3 := by decide

theorem D3_action (a b c : ℤ) :
    D3.mulVec ![a,b,c] = ![-b+c, a-c, -a+b] := by
  change Dphase.mulVec ![a,b,c] = _
  exact Dphase_action a b c

theorem D3_kernel_iff (a b c : ℤ) :
    D3.mulVec ![a,b,c] = 0 ↔ a = b ∧ b = c := by
  change Dphase.mulVec ![a,b,c] = 0 ↔ _
  exact Dphase_kernel_iff a b c

theorem D3_image_sum_zero (a b c : ℤ) :
    let w := D3.mulVec ![a,b,c]
    w 0 + w 1 + w 2 = 0 := by
  rw [D3_action]
  simp
  ring

theorem D3_sq_on_sum_zero (a b c : ℤ) (h : a + b + c = 0) :
    (D3 ^ 2).mulVec ![a,b,c] = (-3 : ℤ) • ![a,b,c] := by
  rw [D3_sq_laplacian]
  ext i
  fin_cases i <;>
    simp [L3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h ⊢ <;>
    omega

/-! ## Cyclic relabelling preserves orientation; reflection reverses it. -/

theorem D3_commutes_T3 : T3 * D3 = D3 * T3 := by decide
theorem D3_commutes_T3Inv : T3Inv * D3 = D3 * T3Inv := by decide

theorem R3_involution : R3 ^ 2 = 1 := by decide
theorem R3_inverse_right : R3 * R3 = 1 := by decide
theorem reflection_reverses_D3 : R3 * D3 * R3 = -D3 := by decide
theorem reflection_preserves_D3_sq : R3 * (D3 ^ 2) * R3 = D3 ^ 2 := by decide

theorem inherited_from_twelve_cycle : F * D12 = D3 * F := by
  change F * D12 = Dphase * F
  exact factor_intertwines_difference

/-! ## Reversing the `xy` plaquette preserves its nilpotent filtration -/

def NxyReverse : UDG.Chapter05.Mat4 := Cyx - 1

theorem NxyReverse_formula : NxyReverse = -Nxy + Nxy ^ 2 := by decide
theorem NxyReverse_sq : NxyReverse ^ 2 = Nxy ^ 2 := by decide
theorem NxyReverse_cube_zero : NxyReverse ^ 3 = 0 := by decide
theorem NxyReverse_nonzero : NxyReverse ≠ 0 := by decide
theorem NxyReverse_sq_nonzero : NxyReverse ^ 2 ≠ 0 := by decide

/-! The terminal integer direction is null for the preserved form `J4`. -/

theorem terminalDirection_isotropic :
    dotProduct terminalDirection (J4.mulVec terminalDirection) = 0 := by
  decide

/-! ## Tensor product of geometric and phase changes

The following identities certify nilpotence of the combined 12-channel
operator.  Rank equalities in the prose are represented in this audit by the
already proved constructive image certificates for `Nxy` and the exact kernel
certificate for `D3`; no spectral calculation is used.
-/

abbrev Mat12Pair := Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℤ

def Axy : Mat12Pair := Nxy ⊗ₖ D3

theorem Axy_sq : Axy ^ 2 = (Nxy ^ 2) ⊗ₖ (D3 ^ 2) := by
  decide

theorem Axy_cube_zero : Axy ^ 3 = 0 := by
  decide

theorem Axy_nonzero : Axy ≠ 0 := by decide
theorem Axy_sq_nonzero : Axy ^ 2 ≠ 0 := by decide

end UDG.Chapter08


end


-- SOURCE ag/UDG_Lean/UDG/Chapter09/ThreePlaquettes.lean

section



/-!
# UDG Book II — Chapter 9: the cyclic action on three plaquettes

This file checks the integral automorphism that cycles the three spatial
directions, its conjugation action on Pell transports and plaquettes, the
orientation law for edge residues, and the distinction between a returned
holonomy and an empty event history.
-/

namespace UDG.Chapter09

open Matrix
open UDG.Chapter05 UDG.Chapter06 UDG.Chapter07

def S : Mat4 := !![
  1,0,0,0;
  0,0,0,1;
  0,1,0,0;
  0,0,1,0]

theorem S_cube : S ^ 3 = 1 := by decide
theorem S_inverse : S * S ^ 2 = 1 ∧ S ^ 2 * S = 1 := by decide
theorem det_S : Matrix.det S = 1 := by decide
theorem S_preserves_J4 : S.transpose * J4 * S = J4 := by decide

/-! ## Exact conjugation of directional transports and plaquettes -/

theorem S_cycles_Bx : S * Bx * S ^ 2 = By := by decide
theorem S_cycles_By : S * By * S ^ 2 = Bz := by decide
theorem S_cycles_Bz : S * Bz * S ^ 2 = Bx := by decide

theorem S_cycles_Cxy : S * Cxy * S ^ 2 = Cyz := by decide
theorem S_cycles_Cyz : S * Cyz * S ^ 2 = Czx := by decide
theorem S_cycles_Czx : S * Czx * S ^ 2 = Cxy := by decide

theorem S_cycles_Nxy : S * Nxy * S ^ 2 = Nyz := by decide
theorem S_cycles_Nyz : S * Nyz * S ^ 2 = Nzx := by decide
theorem S_cycles_Nzx : S * Nzx * S ^ 2 = Nxy := by decide

/-! ## A faithful three-state integral representation -/

def phaseGeom (i : Fin 3) : Mat4 := S ^ i.val

theorem phaseGeom_zero : phaseGeom 0 = 1 := by decide
theorem phaseGeom_one : phaseGeom 1 = S := by decide
theorem phaseGeom_two : phaseGeom 2 = S ^ 2 := by decide

theorem phaseGeom_add (i j : Fin 3) :
    phaseGeom (i + j) = phaseGeom i * phaseGeom j := by
  fin_cases i <;> fin_cases j <;> decide

theorem phaseGeom_injective : Function.Injective phaseGeom := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-! The oriented plane module uses exactly the already derived phase shift. -/

def planeShift : UDG.Chapter05.Mat3 := UDG.Chapter05.Sgeom
def planeDifference : UDG.Chapter05.Mat3 := UDG.Chapter05.Dgeom

theorem plane_phase_shift_identical : planeShift = T3 := by decide
theorem plane_phase_difference_identical : planeDifference = Dphase := by decide

/-! ## Phase-induced order is a permutation before restriction -/

inductive Plane where
  | xy | yz | zx
  deriving DecidableEq, Repr

def phaseOrder (phase : Fin 3) : List Plane :=
  if phase.val = 0 then [.xy, .yz, .zx]
  else if phase.val = 1 then [.yz, .zx, .xy]
  else [.zx, .xy, .yz]

def restrictedOrder (phase : Fin 3) (active : Plane → Bool) : List Plane :=
  (phaseOrder phase).filter active

theorem phaseOrder_nodup (phase : Fin 3) : (phaseOrder phase).Nodup := by
  fin_cases phase <;> decide

theorem phaseOrder_complete (phase : Fin 3) (p : Plane) :
    p ∈ phaseOrder phase := by
  fin_cases phase <;> cases p <;> decide

theorem restrictedOrder_nodup (phase : Fin 3) (active : Plane → Bool) :
    (restrictedOrder phase active).Nodup := by
  exact List.Nodup.filter active (phaseOrder_nodup phase)

theorem mem_restrictedOrder_iff (phase : Fin 3) (active : Plane → Bool)
    (p : Plane) :
    p ∈ restrictedOrder phase active ↔ active p = true := by
  simp [restrictedOrder, phaseOrder_complete]

/-! ## Oriented edge residue -/

def edgeResidue (a b c d : ℤ) : ℤ := a + b - c - d

theorem reverse_orientation_residue (a b c d : ℤ) :
    edgeResidue c d a b = -edgeResidue a b c d := by
  simp [edgeResidue]
  ring

theorem internal_edge_cancels (m : ℤ) : m + (-m) = 0 := by ring

/-! ## The order of active plaquettes can change the geometry -/

def CxyCyzDifference : Mat4 := Cxy * Cyz - Cyz * Cxy

theorem CxyCyzDifference_explicit : CxyCyzDifference = !![
  -512,576,768,-320;
   160,  0,-96,-224;
  -384,352,512, -96;
  -288,224,352,   0] := by decide

theorem Cxy_Cyz_noncommute : Cxy * Cyz ≠ Cyz * Cxy := by decide

/-! ## Returned geometry is not an empty append-only history -/

inductive Event where
  | forwardXY | reverseXY
  deriving DecidableEq, Repr

def cancellingHistory : List Event := [.forwardXY, .reverseXY]

theorem cancelling_geometry : Cxy * Cyx = 1 := opposite_orientation_right

theorem cancelling_history_nonempty : cancellingHistory ≠ [] := by decide
theorem cancelling_history_length : cancellingHistory.length = 2 := by decide

theorem opposite_events_leave_positive_action (r : ℤ) (hr : r ≠ 0) :
    0 < eventAction r + eventAction (-r) := by
  rw [opposite_pair_action]
  nlinarith [sq_pos_of_ne_zero hr]

theorem returned_geometry_not_empty_process :
    Cxy * Cyx = 1 ∧ cancellingHistory ≠ [] :=
  ⟨cancelling_geometry, cancelling_history_nonempty⟩

end UDG.Chapter09


end


-- SOURCE ag/UDG_Lean/UDG/Chapter10/DoubleCover.lean

section



/-!
# UDG Book II — Chapter 10: the finite double cover

The file verifies the finite return structure used in the book.  It proves a
double cover of a three-state phase register by a six-state clock register.  It
does not identify this cyclic substructure with the full groups `SU(2)` or
`Spin(3)`, and therefore does not by itself prove the physics of spin `1/2`.
-/

namespace UDG.Chapter10

open Matrix
open UDG.Chapter05 UDG.Chapter06 UDG.Chapter07 UDG.Chapter09

theorem P10_third_power : P10 ^ 3 = -1 := by decide

theorem P10_sixth_power : P10 ^ 6 = 1 := P10_pow_6

theorem P10_three_is_not_return : P10 ^ 3 ≠ 1 := by decide

/-! The canonical quotient `ℤ/6ℤ → ℤ/3ℤ`. -/

abbrev Clock6 := ZMod 6
abbrev Phase3 := ZMod 3

def q63 : Clock6 →+* Phase3 :=
  ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)

theorem q63_surjective : Function.Surjective q63 := by
  intro y
  fin_cases y <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

theorem q63_fiber_card_two (y : Phase3) :
    ((Finset.univ : Finset Clock6).filter (fun x => q63 x = y)).card = 2 := by
  fin_cases y <;> decide

theorem q63_table : (List.ofFn fun i : Fin 6 => q63 (i.val : Clock6)) =
    [(0 : Phase3), 1, 2, 0, 1, 2] := by decide

/-! Geometry returns after three steps while the full clock changes sign. -/

def jointGeometry (n : ℕ) : Mat4 := S ^ n
def jointClock (n : ℕ) : Mat2Z10 := P10 ^ n

theorem joint_after_three (n : ℕ) :
    jointGeometry (n + 3) = jointGeometry n ∧
    jointClock (n + 3) = -jointClock n := by
  constructor
  · simp [jointGeometry, pow_add, S_cube]
  · rw [jointClock, jointClock, pow_add, P10_third_power]
    simp

theorem joint_after_six (n : ℕ) :
    jointGeometry (n + 6) = jointGeometry n ∧
    jointClock (n + 6) = jointClock n := by
  constructor
  · rw [jointGeometry, jointGeometry, pow_add]
    have hS6 : S ^ 6 = (1 : Mat4) := by
      rw [show 6 = 3 + 3 by norm_num, pow_add, S_cube]
      simp
    rw [hS6]
    simp
  · simp [jointClock, pow_add, P10_sixth_power]

theorem phase_returns_before_clock :
    q63 (3 : Clock6) = q63 0 ∧ (3 : Clock6) ≠ 0 := by decide

/-! The information statement is kept at the exact finite-cardinality level. -/

theorem one_hidden_binary_choice (y : Phase3) :
    ((Finset.univ : Finset Clock6).filter (fun x => q63 x = y)).card = 2 :=
  q63_fiber_card_two y

theorem independent_hidden_choices (m : ℕ) :
    Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp [Fintype.card_fun]

end UDG.Chapter10


end


-- SOURCE ag/UDG_Lean/UDG/Chapter11/OccupiedComplex.lean

section



/-!
# UDG Book II — Chapter 11: finite occupied registers

This file formalizes the combinatorial core of the occupied three-plaquette
complex.  The word "mass" is not used as a theorem: all declarations below are
finite counts, integer residues, actions, and exact matrix certificates.
-/

namespace UDG.Chapter11

open Matrix
open UDG.Chapter05 UDG.Chapter08 UDG.Chapter09

/-! ## Event count, granular count, and quadratic action -/

def GranularCount (xs : List ℕ) : ℕ := xs.sum
def QuadraticAction (xs : List ℕ) : ℕ := (xs.map fun n => n ^ 2).sum

theorem positive_le_square (n : ℕ) (hn : 0 < n) : n ≤ n ^ 2 := by
  nlinarith

theorem length_le_granular (xs : List ℕ)
    (hpos : ∀ n ∈ xs, 0 < n) : xs.length ≤ GranularCount xs := by
  induction xs with
  | nil => simp [GranularCount]
  | cons a xs ih =>
      have ha : 0 < a := hpos a (by simp)
      have hxs : ∀ n ∈ xs, 0 < n := by
        intro n hn
        exact hpos n (by simp [hn])
      have hi := ih hxs
      have ha1 : 1 ≤ a := Nat.succ_le_iff.mpr ha
      simpa [GranularCount, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Nat.add_le_add hi ha1

theorem granular_le_action (xs : List ℕ)
    (hpos : ∀ n ∈ xs, 0 < n) :
    GranularCount xs ≤ QuadraticAction xs := by
  induction xs with
  | nil => simp [GranularCount, QuadraticAction]
  | cons a xs ih =>
      have ha : 0 < a := hpos a (by simp)
      have hxs : ∀ n ∈ xs, 0 < n := by
        intro n hn
        exact hpos n (by simp [hn])
      have hi := ih hxs
      have hasq := positive_le_square a ha
      simpa [GranularCount, QuadraticAction, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using Nat.add_le_add hasq hi

theorem three_scales (xs : List ℕ)
    (hpos : ∀ n ∈ xs, 0 < n) :
    xs.length ≤ GranularCount xs ∧
    GranularCount xs ≤ QuadraticAction xs :=
  ⟨length_le_granular xs hpos, granular_le_action xs hpos⟩

/-! ## Six nonnegative occupation counts -/

structure Occupancy where
  xyPos : ℕ
  xyNeg : ℕ
  yzPos : ℕ
  yzNeg : ℕ
  zxPos : ℕ
  zxNeg : ℕ
  deriving DecidableEq, Repr

def total (a b : ℕ) : ℕ := a + b
def openPart (a b : ℕ) : ℕ := Nat.dist a b
def closedPairs (a b : ℕ) : ℕ := min a b
def signedResidue (a b : ℕ) : ℤ := (a : ℤ) - (b : ℤ)

theorem recover_positive (a b : ℕ) :
    ((total a b : ℤ) + signedResidue a b) = 2 * a := by
  simp [total, signedResidue]
  omega

theorem recover_negative (a b : ℕ) :
    ((total a b : ℤ) - signedResidue a b) = 2 * b := by
  simp [total, signedResidue]
  omega

theorem canonical_pair_decomposition (a b : ℕ) :
    total a b = 2 * closedPairs a b + openPart a b := by
  by_cases h : a ≤ b
  · simp only [total, closedPairs, openPart, Nat.min_eq_left h,
      Nat.dist_eq_sub_of_le h]
    omega
  · have hba : b ≤ a := by omega
    simp only [total, closedPairs, openPart, Nat.min_eq_right hba,
      Nat.dist_eq_sub_of_le_right hba]
    omega

def occupancySize (n : Occupancy) : ℕ :=
  n.xyPos + n.xyNeg + n.yzPos + n.yzNeg + n.zxPos + n.zxNeg

def occupancyClosed (n : Occupancy) : ℕ :=
  closedPairs n.xyPos n.xyNeg +
  closedPairs n.yzPos n.yzNeg +
  closedPairs n.zxPos n.zxNeg

def occupancyOpen (n : Occupancy) : ℕ :=
  openPart n.xyPos n.xyNeg +
  openPart n.yzPos n.yzNeg +
  openPart n.zxPos n.zxNeg

theorem occupancy_decomposition (n : Occupancy) :
    occupancySize n = 2 * occupancyClosed n + occupancyOpen n := by
  have hxy := canonical_pair_decomposition n.xyPos n.xyNeg
  have hyz := canonical_pair_decomposition n.yzPos n.yzNeg
  have hzx := canonical_pair_decomposition n.zxPos n.zxNeg
  simp [occupancySize, occupancyClosed, occupancyOpen, total] at *
  omega

theorem empty_iff_all_zero (n : Occupancy) :
    occupancySize n = 0 ↔ n = ⟨0,0,0,0,0,0⟩ := by
  constructor
  · intro h
    cases n
    simp [occupancySize] at h ⊢
    omega
  · rintro rfl
    decide

theorem neutral_need_not_be_empty :
    signedResidue 1 1 = 0 ∧ total 1 1 = 2 := by decide

/-! ## Canonical matrix activity, without a physical-energy interpretation -/

def frobeniusSq (A : Mat4) : ℤ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 2

theorem Nxy_frobeniusSq : frobeniusSq Nxy = 4896 := by decide
theorem NxyReverse_frobeniusSq : frobeniusSq NxyReverse = 4896 := by decide
theorem Nyz_frobeniusSq : frobeniusSq Nyz = 4896 := by decide
theorem Nzx_frobeniusSq : frobeniusSq Nzx = 4896 := by decide

theorem opposite_pair_geometry_returns : Cxy * Cyx = 1 :=
  opposite_orientation_right

theorem opposite_pair_memory_nonzero :
    Nxy ≠ 0 ∧ NxyReverse ≠ 0 :=
  ⟨Nxy_nonzero, NxyReverse_nonzero⟩

theorem opposite_pair_activity :
    frobeniusSq Nxy + frobeniusSq NxyReverse = 9792 := by
  rw [Nxy_frobeniusSq, NxyReverse_frobeniusSq]
  norm_num

/-! The pair `(residue, size)` does not determine a three-type register. -/

def coarseType (P E N : ℕ) : ℤ × ℕ :=
  ((P : ℤ) - (E : ℤ), P + E + 2 * N)

theorem third_identifier_is_needed :
    coarseType 1 1 0 = coarseType 0 0 1 ∧
    (1,1,0) ≠ (0,0,1) := by decide

end UDG.Chapter11


end


-- SOURCE ag/UDG_Lean/UDG/Chapter12/Loschmidt.lean

section



/-!
# UDG Book II — Chapter 12: reversibility, history, and projection

The counterexample formalized here is deliberately narrow and exact.  It
refutes the universal claim that a bijective discrete microscopic step cannot
coexist with an append-only process order and a non-injective finite
observation.  It is not a derivation of every thermodynamic law.
-/

namespace UDG.Chapter12

open Matrix
open scoped Kronecker
open UDG.Chapter01 UDG.Chapter04 UDG.Chapter05 UDG.Chapter06
open UDG.Chapter07 UDG.Chapter09 UDG.Chapter10

abbrev Mat2Z := Matrix (Fin 2) (Fin 2) ℤ

def Tz : Mat2Z := !![1,2; 1,1]
def TzInv : Mat2Z := !![-1,2; 1,-1]
def Pz : Mat2Z := !![3,4; 2,3]
def PzInv : Mat2Z := !![3,-4; -2,3]
def Theta : Mat2Z := !![1,0; 0,-1]

theorem Tz_two_sided_inverse : Tz * TzInv = 1 ∧ TzInv * Tz = 1 := by decide
theorem Pz_two_sided_inverse : Pz * PzInv = 1 ∧ PzInv * Pz = 1 := by decide
theorem root_half_step_reversal : Theta * Tz * Theta = -TzInv := by decide
theorem pell_step_reversal : Theta * Pz * Theta = PzInv := by decide

theorem trace_root_step : Matrix.trace Tz = 2 := by decide
theorem trace_root_inverse : Matrix.trace TzInv = -2 := by decide

theorem no_integer_conjugacy_to_root_inverse
    (A Ainv : Mat2Z) (hinv : Ainv * A = 1) :
    A * Tz * Ainv ≠ TzInv := by
  intro h
  have htrace := congrArg Matrix.trace h
  rw [Matrix.trace_mul_cycle, hinv, one_mul, trace_root_step,
      trace_root_inverse] at htrace
  norm_num at htrace

/-! ## Append-only process histories -/

theorem append_nonempty_strict {α : Type*} (history event : List α)
    (hevent : event ≠ []) :
    history.length < (history ++ event).length := by
  rw [List.length_append]
  have : 0 < event.length := List.length_pos_iff.mpr hevent
  omega

theorem append_nonempty_no_return {α : Type*} (history event : List α)
    (hevent : event ≠ []) : history ++ event ≠ history := by
  intro h
  have hl := congrArg List.length h
  have hs := append_nonempty_strict history event hevent
  omega

/-! ## A closed geometric pair retains a finite phase memory -/

abbrev Mat12 := Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℤ

def UxyForward : Mat12 := Cxy ⊗ₖ T3
def UxyReverse : Mat12 := Cyx ⊗ₖ T3

theorem closed_pair_phase_memory :
    UxyForward * UxyReverse = (1 : Mat4) ⊗ₖ (T3 ^ 2) := by decide

theorem closed_pair_not_full_return : UxyForward * UxyReverse ≠ 1 := by decide

theorem three_closed_pairs_return :
    (UxyForward * UxyReverse) ^ 3 = 1 := by decide

/-! ## Finite quotient: reversible clock and a two-to-one observation -/

theorem reversible_clock_with_noninjective_observation :
    Function.Bijective (fun x : Clock6 => x + 1) ∧
    (¬ Function.Injective q63) ∧
    Function.Surjective q63 := by
  constructor
  · constructor
    · intro a b h
      exact add_right_cancel h
    · intro y
      exact ⟨y - 1, by simp⟩
  · constructor
    · intro hq
      have h03 : q63 (0 : Clock6) = q63 3 := by decide
      have := hq h03
      exact (by decide : (0 : Clock6) ≠ 3) this
    · exact q63_surjective

inductive ProcessEvent where
  | tick
  deriving DecidableEq, Repr

def history (n : ℕ) : List ProcessEvent := List.replicate n .tick

theorem history_strict (n : ℕ) :
    (history n).length < (history (n + 1)).length := by
  simp [history]

theorem finite_loschmidt_counterexample :
    Function.Bijective (fun x : Clock6 => x + 1) ∧
    (∀ n : ℕ, (history n).length < (history (n + 1)).length) ∧
    (¬ Function.Injective q63) ∧ Function.Surjective q63 := by
  rcases reversible_clock_with_noninjective_observation with ⟨hb, hni, hs⟩
  exact ⟨hb, history_strict, hni, hs⟩

/-! ## Concrete modular witness in the 20–30–60 tower -/

abbrev Mat2Z60 := Matrix (Fin 2) (Fin 2) (ZMod 60)
def T60 : Mat2Z60 := !![1,2; 1,1]

theorem T60_period_24 : T60 ^ 24 = 1 := by
  set_option maxRecDepth 10000 in decide

theorem rootOrbit_24_exact :
    rootOrbit 24 = (768398401, 543339720) := by
  set_option maxRecDepth 10000 in decide

theorem rootOrbit_24_returns_mod60 :
    PairModEq 60 (rootOrbit 24) unitState := by
  rw [rootOrbit_24_exact]
  constructor <;> norm_num [unitState, Int.ModEq]

theorem rootOrbit_24_not_micro_return : rootOrbit 24 ≠ unitState := by
  rw [rootOrbit_24_exact]
  norm_num [unitState]

/-! The exact 100-fold finite-window multiplicity is represented without
logarithms or real-valued measures. -/

abbrev FiberIndex60 := Fin 10 × Fin 10

def fiberWitness60 (k : FiberIndex60) : ℕ × ℕ :=
  (1 + 60 * k.1.val, 60 * k.2.val)

theorem fiberIndex60_card : Fintype.card FiberIndex60 = 100 := by decide

theorem fiberWitness60_in_window (k : FiberIndex60) :
    (fiberWitness60 k).1 < 600 ∧ (fiberWitness60 k).2 < 600 := by
  simp [fiberWitness60]
  constructor <;> omega

theorem fiberWitness60_same_projection (k : FiberIndex60) :
    (fiberWitness60 k).1 % 60 = 1 ∧
    (fiberWitness60 k).2 % 60 = 0 := by
  simp [fiberWitness60]

theorem fiberWitness60_injective : Function.Injective fiberWitness60 := by
  intro a b h
  apply Prod.ext
  · apply Fin.ext
    have h1 := congrArg Prod.fst h
    simp [fiberWitness60] at h1
    omega
  · apply Fin.ext
    have h2 := congrArg Prod.snd h
    simp [fiberWitness60] at h2
    omega

end UDG.Chapter12


end


-- SOURCE ag/UDG_Lean/UDG/Chapter14/AtomMap.lean

section



/-!
# UDG Book II — Chapter 14: integer atom map

`Z`, `A`, and `q` are the declared domain of the map, not outputs derived from
the UDG seed.  Theorems below verify the integer identities, the holonomic
address polynomial, monotonicity, and lossless recovery of the declared input.
-/

namespace UDG.Chapter14

open Matrix
open UDG.Chapter05

structure AtomState where
  Z : ℤ
  A : ℤ
  q : ℤ
  Zpos : 0 < Z
  massBound : Z ≤ A
  electronBound : q ≤ Z

def protonCount (s : AtomState) : ℤ := s.Z
def electronCount (s : AtomState) : ℤ := s.Z - s.q
def neutronCount (s : AtomState) : ℤ := s.A - s.Z
def residue (s : AtomState) : ℤ := protonCount s - electronCount s
def occupation (s : AtomState) : ℤ :=
  protonCount s + electronCount s + 2 * neutronCount s

theorem atom_residue (s : AtomState) : residue s = s.q := by
  simp [residue, protonCount, electronCount]

theorem atom_occupation (s : AtomState) : occupation s = 2 * s.A - s.q := by
  simp [occupation, protonCount, electronCount, neutronCount]
  ring

def h (Z : ℤ) : ℤ := (16 * Z ^ 2 - 2) ^ 2

theorem h_polynomial (Z : ℤ) :
    h Z = 256 * Z ^ 4 - 64 * Z ^ 2 + 4 := by
  simp [h]
  ring

theorem h_successor_difference (Z : ℤ) :
    h (Z + 1) - h Z = 64 * (16 * Z ^ 3 + 24 * Z ^ 2 + 14 * Z + 3) := by
  simp [h]
  ring

theorem h_strict_of_pos {Z W : ℤ} (hZ : 0 < Z) (hZW : Z < W) : h Z < h W := by
  have hW : 0 < W := lt_trans hZ hZW
  have hs : Z ^ 2 < W ^ 2 := by nlinarith
  have hcZ : 0 < 16 * Z ^ 2 - 2 := by nlinarith [sq_nonneg Z]
  have hcW : 0 < 16 * W ^ 2 - 2 := by nlinarith [sq_nonneg W]
  simp only [h]
  nlinarith [sq_nonneg (16 * Z ^ 2 - 2), sq_nonneg (16 * W ^ 2 - 2)]

theorem h_injective_on_positive {Z W : ℤ} (hZ : 0 < Z) (hW : 0 < W)
    (eqh : h Z = h W) : Z = W := by
  rcases lt_trichotomy Z W with hlt | heq | hgt
  · exact False.elim ((ne_of_lt (h_strict_of_pos hZ hlt)) eqh)
  · exact heq
  · exact False.elim ((ne_of_gt (h_strict_of_pos hW hgt)) eqh)

/- Exact contraction data of the two canonical plaquettes. -/
theorem trace_Nyz_Nzx : Matrix.trace (Nyz * Nzx) = 192 := by decide
theorem trace_Nyz_Nzx_sq : Matrix.trace (Nyz * (Nzx ^ 2)) = 512 := by decide
theorem trace_Nyz_sq_Nzx : Matrix.trace ((Nyz ^ 2) * Nzx) = 512 := by decide
theorem trace_Nyz_sq_Nzx_sq : Matrix.trace ((Nyz ^ 2) * (Nzx ^ 2)) = 1024 := by decide
theorem trace_Nyz : Matrix.trace Nyz = 0 := by decide
theorem trace_Nzx : Matrix.trace Nzx = 0 := by decide
theorem trace_Nyz_sq : Matrix.trace (Nyz ^ 2) = 0 := by decide
theorem trace_Nzx_sq : Matrix.trace (Nzx ^ 2) = 0 := by decide

theorem unipotent_pow_three_nilpotent (N : Mat4) (hN : N ^ 3 = 0) (n : ℕ) :
    (1 + N) ^ n = 1 + (n : ℤ) • N + (n.choose 2 : ℤ) • (N ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      have hc : ((Nat.choose (n + 1) 2 : ℕ) : ℤ) =
          (n : ℤ) + (Nat.choose n 2 : ℤ) := by
        rw [show n + 1 = n.succ by omega, Nat.choose_succ_succ]
        simp
      rw [hc]
      have hN' : N * (N * N) = 0 := by
        rw [← mul_assoc]
        simpa [pow_succ] using hN
      simp [hN']
      noncomm_ring [hN']

theorem Cyz_pow_finite (Z : ℕ) :
    Cyz ^ Z = 1 + (Z : ℤ) • Nyz + (Z.choose 2 : ℤ) • (Nyz ^ 2) := by
  rw [show Cyz = 1 + Nyz by simp [Nyz]]
  exact unipotent_pow_three_nilpotent Nyz Nyz_cube_zero Z

theorem Czx_pow_finite (Z : ℕ) :
    Czx ^ Z = 1 + (Z : ℤ) • Nzx + (Z.choose 2 : ℤ) • (Nzx ^ 2) := by
  rw [show Czx = 1 + Nzx by simp [Nzx]]
  exact unipotent_pow_three_nilpotent Nzx Nzx_cube_zero Z

theorem trace_finite_product (z c : ℤ) :
    Matrix.trace
      ((1 + z • Nyz + c • (Nyz ^ 2)) *
       (1 + z • Nzx + c • (Nzx ^ 2))) =
      4 + 192 * z ^ 2 + 1024 * z * c + 1024 * c ^ 2 := by
  have tYY : Matrix.trace (Nyz * Nyz) = 0 := by
    simpa [pow_two] using trace_Nyz_sq
  have tZZ : Matrix.trace (Nzx * Nzx) = 0 := by
    simpa [pow_two] using trace_Nzx_sq
  have tYYZ : Matrix.trace (Nyz * Nyz * Nzx) = 512 := by
    simpa [pow_two] using trace_Nyz_sq_Nzx
  have tYZZ : Matrix.trace (Nyz * (Nzx * Nzx)) = 512 := by
    simpa [pow_two] using trace_Nyz_Nzx_sq
  have tYYZZ : Matrix.trace (Nyz * Nyz * (Nzx * Nzx)) = 1024 := by
    simpa [pow_two] using trace_Nyz_sq_Nzx_sq
  simp only [pow_two, mul_add, add_mul, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul]
  simp [trace_Nyz, trace_Nzx,
    trace_Nyz_sq, trace_Nzx_sq, trace_Nyz_Nzx, trace_Nyz_Nzx_sq,
    trace_Nyz_sq_Nzx, trace_Nyz_sq_Nzx_sq, Matrix.trace_one,
    tYY, tZZ, tYYZ, tYZZ, tYYZZ]
  ring

theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.choose_succ_succ]
      simp
      by_cases hn : n = 0
      · subst n
        norm_num
      · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hsub := Nat.sub_add_cancel hnpos
        nlinarith

theorem holonomic_trace (Z : ℕ) :
    Matrix.trace (Cyz ^ Z * Czx ^ Z) = h Z := by
  rw [Cyz_pow_finite, Czx_pow_finite, trace_finite_product]
  have hc : 2 * (Z.choose 2 : ℤ) = (Z : ℤ) * ((Z : ℤ) - 1) := by
    by_cases hZ0 : Z = 0
    · subst Z
      norm_num
    have hZpos : 1 ≤ Z := Nat.one_le_iff_ne_zero.mpr hZ0
    have hcnat : 2 * Z.choose 2 = Z * (Z - 1) := two_mul_choose_two Z
    have hcast : ((Z - 1 : ℕ) : ℤ) = (Z : ℤ) - 1 := by
      omega
    calc
      2 * (Z.choose 2 : ℤ) = ((2 * Z.choose 2 : ℕ) : ℤ) := by norm_cast
      _ = ((Z * (Z - 1) : ℕ) : ℤ) := by rw [hcnat]
      _ = (Z : ℤ) * ((Z - 1 : ℕ) : ℤ) := by norm_cast
      _ = (Z : ℤ) * ((Z : ℤ) - 1) := by rw [hcast]
  simp [h]
  nlinarith [sq_nonneg (Z.choose 2 : ℤ)]

/- The finite trace contraction used in the manuscript simplifies exactly to h. -/
theorem contracted_trace_formula (Z : ℤ) :
    4 + 192 * Z ^ 2 + 512 * Z ^ 2 * (Z - 1) +
      256 * Z ^ 2 * (Z - 1) ^ 2 = h Z := by
  simp [h]
  ring

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ

def AZ (Z : ℤ) : Mat2 := !![4 * Z, -1; 1, 0]

theorem trace_AZ (Z : ℤ) : Matrix.trace (AZ Z) = 4 * Z := by
  simp [AZ, Matrix.trace, Fin.sum_univ_two]

theorem det_AZ (Z : ℤ) : Matrix.det (AZ Z) = 1 := by
  simp [AZ, Matrix.det_fin_two]

theorem trace_AZ_sq (Z : ℤ) :
    Matrix.trace ((AZ Z) ^ 2) = (Matrix.trace (AZ Z)) ^ 2 - 2 := by
  rw [pow_two]
  simp [AZ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  ring

theorem h_from_integer_trace (Z : ℤ) :
    h Z = (Matrix.trace ((AZ Z) ^ 2)) ^ 2 := by
  rw [trace_AZ_sq, trace_AZ]
  simp only [h]
  ring

structure AtomCertificate where
  address : ℤ
  rho : ℤ
  nu : ℤ
  deriving DecidableEq, Repr

def certificate (s : AtomState) : AtomCertificate :=
  ⟨h s.Z, s.q, 2 * s.A - s.q⟩

theorem certificate_injective : Function.Injective certificate := by
  intro s t hcert
  have haddr : h s.Z = h t.Z := congrArg AtomCertificate.address hcert
  have hZ : s.Z = t.Z := h_injective_on_positive s.Zpos t.Zpos haddr
  have hq : s.q = t.q := congrArg AtomCertificate.rho hcert
  have hnu : 2 * s.A - s.q = 2 * t.A - t.q :=
    congrArg AtomCertificate.nu hcert
  have hA : s.A = t.A := by nlinarith
  cases s
  cases t
  simp_all

theorem recover_q (s : AtomState) : (certificate s).rho = s.q := rfl

theorem recover_A_twice (s : AtomState) :
    (certificate s).nu + (certificate s).rho = 2 * s.A := by
  simp [certificate]

theorem recover_counts (s : AtomState) :
    protonCount s = s.Z ∧ electronCount s = s.Z - s.q ∧
      neutronCount s = s.A - s.Z := by
  simp [protonCount, electronCount, neutronCount]

theorem address_H : h 1 = 196 := by decide
theorem address_He : h 2 = 3844 := by decide
theorem address_Si : h 14 = 9821956 := by decide
theorem address_U : h 92 = 18339118084 := by decide
theorem address_Og : h 118 = 49631819524 := by decide

end UDG.Chapter14


end


-- SOURCE ag/UDG_Lean/UDG/Chapter15/OccupancyRegistry.lean

section



/-!
# UDG Book II — Chapter 15: Pell occupancy registry

The arithmetic capacities are deductions.  Their naming as the empirical
`s,p,d,f` blocks and the chosen seven-period order are deliberately not encoded
as consequences of the Pell equation.
-/

namespace UDG.Chapter15

def oddCarrier (l : ℕ) : ℕ := 2 * l + 1
def capacity (l : ℕ) : ℕ := 2 * oddCarrier l

theorem seed_carriers :
    (oddCarrier 0, oddCarrier 1, oddCarrier 2, oddCarrier 3) = (1, 3, 5, 7) := by
  decide

theorem carrier_step (l : ℕ) : oddCarrier (l + 1) - oddCarrier l = 2 := by
  simp [oddCarrier]
  omega

theorem capacity_quadruple :
    (capacity 0, capacity 1, capacity 2, capacity 3) = (2, 6, 10, 14) := by
  decide

def cumulativeCapacity (n : ℕ) : ℕ :=
  ∑ l ∈ Finset.range n, capacity l

theorem square_capacity_law (n : ℕ) : cumulativeCapacity n = 2 * n ^ 2 := by
  induction n with
  | zero => simp [cumulativeCapacity]
  | succ n ih =>
      rw [show cumulativeCapacity (n + 1) = cumulativeCapacity n + capacity n by
        simp [cumulativeCapacity, Finset.sum_range_succ]]
      rw [ih]
      simp [capacity, oddCarrier]
      ring

theorem cumulative_quadruple :
    (cumulativeCapacity 1, cumulativeCapacity 2,
      cumulativeCapacity 3, cumulativeCapacity 4) = (2, 8, 18, 32) := by
  decide

/- Empirically frozen block order, recorded as data rather than a theorem. -/
def empiricalBlockCapacities : List ℕ :=
  [2, 2, 6, 2, 6, 2, 10, 6, 2, 10, 6, 2, 14, 10, 6, 2, 14, 10, 6]

def empiricalBlocks : List (ℕ × ℕ) :=
  [(1,2), (3,4), (5,10), (11,12), (13,18), (19,20),
   (21,30), (31,36), (37,38), (39,48), (49,54), (55,56),
   (57,70), (71,80), (81,86), (87,88), (89,102), (103,112), (113,118)]

theorem empirical_capacities_sum : empiricalBlockCapacities.sum = 118 := by decide

def membershipCount (Z : ℕ) : ℕ :=
  (empiricalBlocks.filter fun b => b.1 ≤ Z && Z ≤ b.2).length

/- Exhaustive finite certificate: every declared element 1..118 is in exactly
one block of the frozen empirical order. -/
theorem blocks_cover_118_uniquely (Z : Fin 118) :
    membershipCount (Z.val + 1) = 1 := by
  fin_cases Z <;> decide

def openPart (r p : ℕ) : ℕ := if p ≤ r then p else 2 * r - p
def closedPairs (r p : ℕ) : ℕ := if p ≤ r then 0 else p - r

theorem openPart_zero_iff {r p : ℕ} (hp : p ≤ 2 * r) :
    openPart r p = 0 ↔ p = 0 ∨ p = 2 * r := by
  simp only [openPart]
  by_cases h : p ≤ r
  · simp [h]
    omega
  · simp [h]
    omega

theorem openPart_midpoint (r : ℕ) : openPart r r = r := by
  simp [openPart]

theorem tower_capacity_identities :
    2 + 18 = 20 ∧ 32 - 2 = 30 ∧ 2 + 8 + 18 + 32 = 60 := by decide

theorem tower_capacity_residues :
    ((2 % 20, 2 % 30, 2 % 10),
     (8 % 20, 8 % 30, 8 % 10),
     (18 % 20, 18 % 30, 18 % 10),
     (32 % 20, 32 % 30, 32 % 10)) =
    ((2,2,2),(8,8,8),(18,18,8),(12,2,2)) := by decide

def phaseStart : Fin 6 → ℕ := ![0, 3, 4, 1, 2, 5]

def channelCount (Z : ℕ) (i : Fin 6) : ℕ :=
  (Z + 5 - phaseStart i) / 6

def globalRegister (Z : ℕ) : Fin 6 → ℕ := fun i => channelCount Z i

theorem channelCount_add_six (Z : ℕ) (i : Fin 6) :
    channelCount (Z + 6) i = channelCount Z i + 1 := by
  fin_cases i <;> simp [channelCount, phaseStart] <;> omega

theorem globalRegister_add_six (Z : ℕ) :
    globalRegister (Z + 6) = globalRegister Z + 1 := by
  funext i
  simp [globalRegister, channelCount_add_six]

def totalChannels (Z : ℕ) : ℕ :=
  channelCount Z 0 + channelCount Z 1 + channelCount Z 2 +
  channelCount Z 3 + channelCount Z 4 + channelCount Z 5

set_option maxHeartbeats 1000000 in
theorem globalRegister_complete (Z : ℕ) : totalChannels Z = Z := by
  simp [totalChannels, channelCount, phaseStart]
  omega

theorem register_118 : globalRegister 118 = ![20,20,19,20,20,19] := by
  decide

structure OccupancyCertificate where
  Z : Fin 118
  openCount : ℕ
  closedCount : ℕ
  deriving DecidableEq, Repr

theorem registry_injective
    (opened closed : Fin 118 → ℕ) :
    Function.Injective (fun Z => OccupancyCertificate.mk Z (opened Z) (closed Z)) := by
  intro Z W h
  exact congrArg OccupancyCertificate.Z h

end UDG.Chapter15


end

