import AritmetickaGeneze.Book
set_option Elab.async false
/- Marek Ligocký, Kniha II v3.2; geometric normalization audit.
   Source §§5.3–5.7, 6.6, 7.5–7.6, 9.11–9.12, 18.3, 19.7–19.9.
   This reproduces the five-term readout; does not assert uniqueness of
   their combination or an experimentally exact physical law. -/


namespace UDG.GeometricClosure
set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- The root word (1,0) and its single and double tick.
abbrev orbit := TASA.GenezeII.Phase.state
theorem common_step (v : ℤ × ℤ) : UDG.Chapter01.rootStep v = TASA.GenesisRoot.step v := rfl
theorem common_orbit (n : ℕ) : UDG.Chapter01.rootOrbit n = orbit n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [UDG.Chapter01.rootOrbit_succ, ih]; rfl
theorem phase_orbit (n : ℕ) : TASA.GenezeII.Phase.state n = TASA.orbit n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [TASA.GenezeII.Phase.state, ih]; rfl
def doubleTick (n : Nat) := orbit (2*n)
theorem pell_states : doubleTick 1 = (3,2) ∧ doubleTick 2 = (17,12) ∧
    doubleTick 4 = (577,408) := by decide

def k : Int := (doubleTick 1).2
def d : Int := (doubleTick 1).1
def x : Int := (doubleTick 4).1
def y : Int := (doubleTick 4).2

-- Directional embeddings, generated from the same (3,2) Pell block.
-- Matrices are integer-valued functions over 4 coordinates.
abbrev Mat := Nat → Nat → Int
def id4 : Mat := fun i j => if i = j then 1 else 0
def sum4 (f : Nat → Int) : Int := f 0 + f 1 + f 2 + f 3
def mul (A B : Mat) : Mat := fun i j => sum4 (fun v => A i v * B v j)
def transport (axis : Nat) (s : Int) : Mat := fun i j =>
  if i = 0 ∧ j = 0 then d
  else if i = axis ∧ j = axis then d
  else if i = 0 ∧ j = axis then s * k*k
  else if i = axis ∧ j = 0 then s*k
  else id4 i j

def comm (a b : Nat) : Mat := mul (mul (mul (transport a 1) (transport b 1))
  (transport a (-1))) (transport b (-1))
def change (a b : Nat) : Mat := fun i j => comm a b i j - id4 i j
def inner (A B : Mat) : Int := sum4 (fun i => sum4 (fun j => A i j * B i j))
def norm (A : Mat) := inner A A
def omega : Int := norm (change 1 2)
theorem all_six_norms : omega = 4896 ∧
    norm (change 2 1) = omega ∧ norm (change 2 3) = omega ∧
    norm (change 3 2) = omega ∧ norm (change 3 1) = omega ∧
    norm (change 1 3) = omega := by decide

theorem gram_pell_bridge : omega = (doubleTick 2).2 * y ∧
    omega = k^2*d*y := by decide

def g : Int := omega / (k^2*d)
theorem returned_pell_scale : g = y ∧ g = 408 ∧ x^2 - 2*g^2 = 1 := by decide

-- §7.5: first return modulo 10, established on the root orbit.
def modState (n : Nat) := ((orbit n).1 % 10, (orbit n).2 % 10)
def period : Nat := (((List.range 13).drop 1).find? (fun n => modState n == (1,0))).getD 0
theorem root_clock : period = 12 := by decide

def phaseRead (n : Nat) : Int × Int :=
  let p := (doubleTick n).1
  let q := (doubleTick n).2
  ((p-2*q)^2%10, (p+2*q)^2%10)
def phaseCount : Nat := ((List.range (period/2)).map phaseRead).eraseDups.length
theorem phase_clock : (List.range (period/2)).map phaseRead =
    [(1,1),(1,9),(9,1),(1,1),(1,9),(9,1)] ∧ phaseCount=3 := by decide

-- §6.6: finite factor F from the complete root clock to its three phases.
def F (i j : Nat) : Int := if j % phaseCount = i then 1 else 0
def sumN (n : Nat) (f : Nat → Int) : Int := (List.range n).foldl (fun s i => s+f i) 0
def fGram (i j : Nat) : Int := sumN period (fun n => F i n * F j n)
def liftCount : Int := fGram 0 0
theorem clock_normalization : liftCount = 2*k ∧ liftCount=4 ∧
    ((List.range phaseCount).map (fun i => (List.range phaseCount).map (fGram i))) =
    [[4,0,0],[0,4,0],[0,0,4]] := by decide

-- When lifts distribute their contents equally, their coefficient is forced.
theorem equal_four (a b c e total : Int) (h1 : a=b) (h2 : a=c) (h3 : a=e)
    (h4 : a+b+c+e=total) : 4*a=total := by
  calc
    4*a = (1+1+1+1 : Int)*a := rfl
    _ = a+a+a+a := by simp only [Int.add_mul, Int.one_mul]
    _ = total := by rw [← h1, ← h2, ← h3] at h4; exact h4

-- The cubic address set is the ordered product of three phase positions.
def cubeSites := (List.range phaseCount).flatMap (fun i =>
  (List.range phaseCount).flatMap (fun j => (List.range phaseCount).map (fun l => (i,j,l))))
def cubeCount : Int := Int.ofNat cubeSites.length
theorem cube_normalization : cubeCount = d^3 ∧ cubeCount=27 := by decide

-- §9.12: a complete plaquette event U = C ⊗ S with S the rooted phase shift.
def shift (a : Nat) (i j : Nat) : Int := if i = (j+a)%phaseCount then 1 else 0
def ten (A : Mat) (B : Nat → Nat → Int) (i j : Nat) : Int :=
  A (i/phaseCount) (j/phaseCount) * B (i%phaseCount) (j%phaseCount)
def fInner (n : Nat) (A B : Mat) := sumN n (fun i => sumN n (fun j => A i j * B i j))
def fullN (a b t : Nat) : Mat := fun i j => ten (comm a b) (shift t) i j - id4 i j
def geoN (a b t : Nat) : Mat := ten (change a b) (shift t)
def phN (t : Nat) : Mat := ten id4 (fun i j => shift t i j - id4 i j)
def fullEnergy (a b t : Nat) := fInner 12 (fullN a b t) (fullN a b t)
def geoEnergy (a b t : Nat) := fInner 12 (geoN a b t) (geoN a b t)
def phEnergy (t : Nat) := fInner 12 (phN t) (phN t)

theorem phase_residual_energy : phEnergy 1 = 24 ∧ phEnergy 2=24 ∧ phEnergy 0=0 ∧
    phEnergy 1 = k*(doubleTick 2).2 := by decide

theorem full_event_orthogonality : fInner 12 (geoN 1 2 1) (phN 1) = 0 ∧
    geoEnergy 1 2 1 = 14688 ∧ fullEnergy 1 2 1 = 14712 ∧
    fullEnergy 1 2 1 = geoEnergy 1 2 1 + phEnergy 1 := by decide

-- All six geometric orientations, with both nontrivial phase reads.
-- t=2 is a second diagnostic phase read; a legal unit event has t=1.
def orientedPlanes : List (Nat × Nat) := [(1,2),(2,1),(2,3),(3,2),(3,1),(1,3)]
theorem all_full_event_reads : orientedPlanes.map (fun p =>
    (fullEnergy p.1 p.2 1, fullEnergy p.1 p.2 2)) =
    List.replicate 6 (14712,14712) := by decide

def recoveredOmega : Int := (fullEnergy 1 2 1 - phEnergy 1) / Int.ofNat phaseCount
def recoveredG : Int := recoveredOmega/(liftCount*Int.ofNat phaseCount)
theorem full_event_recovers_pell : recoveredOmega = omega ∧ recoveredG=g ∧ recoveredG=408 := by decide

-- Single-tick predecessor carries determinant and signed norm jump.
def prevX : Int := (orbit 7).1
def prevY : Int := (orbit 7).2
def signedDet : Int := prevX*recoveredG - x*prevY
def qnorm (a b : Int) := a^2-2*b^2
def normJump : Int := qnorm prevX prevY - qnorm x recoveredG
theorem predecessor_certificate : prevX=239 ∧ prevY=169 ∧ x=recoveredG+prevY ∧
    signedDet=(-1) ∧ normJump=2*signedDet ∧ normJump=(-2) := by decide

-- §19.9: express the existing five-term rule using the operator counts,
-- predecessor and determinant rather than literal coefficients and signs.
-- H = cubeCount + recoveredG/x + prevY/(liftCount*x)
--     + signedDet/x + normJump/(cubeCount*recoveredG).
def den : Int := liftCount*x*cubeCount*recoveredG
def num : Int := cubeCount*den + recoveredG*liftCount*cubeCount*recoveredG +
  prevY*cubeCount*recoveredG + signedDet*liftCount*cubeCount*recoveredG +
  normJump*liftCount*x
theorem signed_five_term_return : den>0 ∧ num>0 ∧ num*794529 = den*22070756 := by decide

-- Alternative asymmetric lift of the same fibre would preserve F alone, but
-- violate the uniform lift. The rule that combines the five readouts is
-- retained from Def. 19.12, not claimed to be forced by F or U.
-- Direct exact fine-structure candidate built from the recovered H.
def coarse : Int := recoveredG / Int.ofNat phaseCount + 1
def alphaInvNumerator := coarse*num+den
theorem fine_structure_exact : coarse=137 ∧
    alphaInvNumerator*22070756 = num*3024488101 := by decide


theorem book_comm : ∀ i j : Fin 4, comm 1 2 i.val j.val = UDG.Chapter05.Cxy i j := by decide
def plane (i : Fin 6) := (orientedPlanes[i.val]?).getD (0,0)
def wall (i : Fin 6) := change (plane i).1 (plane i).2
theorem gram_all : ∀ i j : Fin 6, inner (wall i) (wall j) = TASA.gram6 i j := by decide
end UDG.GeometricClosure

namespace UDG.MassRatio
open UDG.GeometricClosure
-- Def. 19.21, the volume and terminal weights. This is a geometric readout.
def Wp : Int := d*omega
def We : Int := k^3
theorem coarse_weights : Wp=14688 ∧ We=8 ∧ Wp=1836*We := by decide

-- Def. 19.12: five signed terms of the geometric return denominator H.
--  H = d^3 + g/x + (x-g)/(2*k*x) - 1/x - k/(d^3*g).
def hD := UDG.GeometricClosure.den
def hN := UDG.GeometricClosure.num
theorem five_terms : hD = (2*k)*x*d^3*g ∧ hN = d^3*hD + g*(2*k)*d^3*g + (x-g)*d^3*g - (2*k)*d^3*g - k*(2*k)*x := by decide
theorem return_denominator : hD > 0 ∧ hN > 0 ∧
    hN*794529 = hD*22070756 := by decide

def epsD : Int := 2*g^2
theorem pell_residual : epsD=332928 ∧ x^2=epsD+1 := by decide

-- Postulate 19.24: (Wp/We)*(1+H/(2*g^2)). No measurement in this definition.
def modelMp : Int := Wp*(hD*epsD+hN)
def modelMe : Int := We*hD*epsD
theorem positive_model_weights : modelMp>0 ∧ modelMe>0 := by decide

theorem proton_electron_ratio : modelMp*36018648 = modelMe*66135755417 := by decide
theorem electron_proton_ratio : modelMe*66135755417 = modelMp*36018648 := by
  exact proton_electron_ratio.symm

-- A Bézout identity certifies coprimality without relying on classical axioms.
theorem reduced_fraction_bezout : (36018648 : Int)*(-5896374473) +
    66135755417*3211265 = 1 := by decide

-- §19.19: a different predefined projection of the SAME registers differs.
-- Wp/We / (1 - H/(2*g^2)) (positive reciprocal branch).
def reciprocalMp : Int := Wp*hD*epsD
def reciprocalMe : Int := We*(hD*epsD-hN)
theorem projection_choice_matters : reciprocalMe > 0 ∧
    modelMp*reciprocalMe < reciprocalMp*modelMe := by decide

end UDG.MassRatio

namespace UDG.GeometricClosure
open TASA.GenesisRoot
def blocks : ℕ → GWord × GWord
  | 0 => (Gone, Gzero)
  | n+1 => Gupdate (blocks n).1 (blocks n).2

theorem blocks_orbit (n : ℕ) :
    (((blocks n).1.length : ℤ), ((blocks n).2.length : ℤ)) = orbit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((Gupdate (blocks n).1 (blocks n).2).1.length : ℤ),
            ((Gupdate (blocks n).1 (blocks n).2).2.length : ℤ)) = step (orbit n)
    exact (word_to_step _ _).trans (congrArg step ih)

theorem joint_readout :
    fullEnergy 1 2 1 = 14688 + 24 ∧ recoveredG = 408 ∧
    den > 0 ∧ num > 0 ∧ num*794529 = den*22070756 ∧
    alphaInvNumerator*22070756 = num*3024488101 ∧
    UDG.MassRatio.modelMp > 0 ∧
    UDG.MassRatio.modelMe*66135755417 = UDG.MassRatio.modelMp*36018648 :=
  ⟨full_event_orthogonality.2.2.1, full_event_recovers_pell.2.2,
   signed_five_term_return.1, signed_five_term_return.2.1, signed_five_term_return.2.2,
   fine_structure_exact.2, UDG.MassRatio.positive_model_weights.1, UDG.MassRatio.electron_proton_ratio⟩
end UDG.GeometricClosure
#print axioms UDG.GeometricClosure.joint_readout
#print axioms UDG.GeometricClosure.blocks_orbit
#print axioms UDG.GeometricClosure.gram_all
#print axioms TASA.GenezeII.Unified.unified_generation


namespace UDG.ResidualTransfer
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open UDG.GeometricClosure UDG.MassRatio

def H : ℚ := (num : ℚ) / den
def inverseAlpha : ℚ := (alphaInvNumerator : ℚ) / num
def mu : ℚ := (modelMp : ℚ) / modelMe
def scale : ℚ := ((orbit 2).1 : ℚ)^2 / (((orbit 2).2 : ℚ)^2 * ((orbit 8).2 : ℚ))
def transfer (t : ℚ) : ℚ := scale / t

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem scale_exact : scale = 9 / (4 * 408) ∧ scale = 3 / 544 := by
  have hp : (orbit 2).1 = 3 := by decide
  have hq : (orbit 2).2 = 2 := by decide
  have hg : (orbit 8).2 = 408 := by decide
  unfold scale
  rw [hp, hq, hg]
  norm_num
attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem scale_pos : 0 < scale := by rw [scale_exact.2]; norm_num

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem H_pos : 0 < H := by
  have hn : (0 : ℤ) < num := joint_readout.2.2.2.1
  have hd : (0 : ℤ) < den := joint_readout.2.2.1
  exact div_pos (Int.cast_pos.mpr hn) (Int.cast_pos.mpr hd)

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem model_residuals :
    inverseAlpha - 137 = 1 / H ∧ mu - 1836 = H * scale := by
  have halphaInvNumerator : alphaInvNumerator = 96783619232 := by decide
  have hnum : num = 706264192 := by decide
  have hden : den = 25424928 := by decide
  have hmodelMp : modelMp = 124339452872306688 := by decide
  have hmodelMe : modelMe = 67717363433472 := by decide
  unfold inverseAlpha mu H
  rw [scale_exact.2, halphaInvNumerator, hnum, hden, hmodelMp, hmodelMe]
  norm_num

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem eliminate (h : ℚ) (hh : h ≠ 0) : (1 / h) * (h * scale) = scale := by
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem product_invariant :
    (inverseAlpha - 137) * (mu - 1836) = scale := by
  rw [model_residuals.1, model_residuals.2]
  exact eliminate H H_pos.ne'

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem product_exact :
    (inverseAlpha - 137) * (mu - 1836) = 3 / 544 :=
  product_invariant.trans scale_exact.2

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem transfer_pos {t : ℚ} (ht : 0 < t) : 0 < transfer t :=
  div_pos scale_pos ht

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem transfer_iff {t u : ℚ} (ht : t ≠ 0) :
    transfer t = u ↔ t * u = scale := by
  rw [transfer, div_eq_iff ht, mul_comm u t, eq_comm]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem transfer_unique {t : ℚ} (ht : t ≠ 0) : ∃! u : ℚ, t * u = scale := by
  refine ⟨transfer t, (transfer_iff ht).mp rfl, ?_⟩
  exact fun _ hu => ((transfer_iff ht).mpr hu).symm

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem involution {t : ℚ} (ht : t ≠ 0) : transfer (transfer t) = t := by
  have h : transfer t ≠ 0 := div_ne_zero scale_pos.ne' ht
  exact (transfer_iff h).mpr ((mul_comm _ _).trans ((transfer_iff ht).mp rfl))

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem positive_pair : 0 < inverseAlpha - 137 ∧ 0 < mu - 1836 := by
  rw [model_residuals.1, model_residuals.2]
  exact ⟨one_div_pos.mpr H_pos, mul_pos H_pos scale_pos⟩

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem both_directions :
    transfer (inverseAlpha - 137) = mu - 1836 ∧
    transfer (mu - 1836) = inverseAlpha - 137 := by
  have h := (transfer_iff positive_pair.1.ne').mpr product_invariant
  exact ⟨h, (congrArg transfer h.symm).trans (involution positive_pair.1.ne')⟩
end UDG.ResidualTransfer
#print axioms UDG.ResidualTransfer.both_directions
#print axioms UDG.ResidualTransfer.transfer_unique
