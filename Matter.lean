import AritmetickaGeneze.GenesisII

/-!
# Matter address and phase bridge
New arithmetic lemmas use the already integrated frozen Geneze II.
Source concordance: docs/matter/BRIDGES.tsv.
The pair (Z,N) is an integer address, not an asserted physical state.
-/
namespace UDG.Matter
attribute [-instance] Int.instNormedCommRing

abbrev Address := ℤ × ℤ

theorem seed_p : TASA.GenezeII.Phase.p 2 = 3 := by decide
theorem seed_q : TASA.GenezeII.Phase.q 2 = 2 := by decide

def A (v : Address) : ℤ := v.1 + v.2
def D (v : Address) : ℤ := v.2 - v.1
def R (v : Address) : ℤ :=
  TASA.GenezeII.Phase.p 2 * v.1 - TASA.GenezeII.Phase.q 2 * v.2

def decode (r d : ℤ) : Address :=
  (r + TASA.GenezeII.Phase.q 2 * d, r + TASA.GenezeII.Phase.p 2 * d)

theorem inverse_address (v : Address) : decode (R v) (D v) = v := by
  refine Prod.ext ?_ ?_
  all_goals simp only [decode, R, D, seed_p, seed_q]
  all_goals omega

theorem inverse_coordinates (r d : ℤ) :
    R (decode r d) = r ∧ D (decode r d) = d := by
  simp only [decode, R, D, seed_p, seed_q]
  omega

theorem A_from_RD (v : Address) : A v = 2 * R v + 5 * D v := by
  simp only [A, R, D, seed_p, seed_q]
  omega

theorem R_from_AZ (v : Address) : R v = 5 * v.1 - 2 * A v := by
  simp only [A, R, seed_p, seed_q]
  omega

theorem D_from_AZ (v : Address) : D v = A v - 2 * v.1 := by
  simp only [A, D]
  omega

-- One unit of beta-minus address transport; no energy claim.
def beta (v : Address) : Address := (v.1 + 1, v.2 - 1)

theorem beta_transport (v : Address) :
    A (beta v) = A v ∧ R (beta v) = R v + 5 ∧ D (beta v) = D v - 2 := by
  simp only [A, R, D, beta, seed_p, seed_q]
  omega

theorem beta_phase (v : Address) :
    D (beta v) % 4 = (D v + 2) % 4 ∧ D (beta v) % 2 = D v % 2 := by
  have h := (beta_transport v).2.2
  omega

theorem A_polarity (v : Address) : D v % 2 = A v % 2 := by
  have h := D_from_AZ v
  omega

-- Inter-isobar step: three planes times the two double-tick coordinates.
def advance (v : Address) (t : ℤ) : Address :=
  (v.1 + TASA.GenezeII.Phase.p 2 * TASA.GenezeII.Phase.q 2 * t,
   v.2 + TASA.GenezeII.Phase.p 2 * TASA.GenezeII.Phase.p 2 * t)

theorem inter_isobar_transport (v : Address) (t : ℤ) :
    A (advance v t) = A v + 15 * t ∧
    R (advance v t) = R v ∧ D (advance v t) = D v + 3 * t := by
  simp only [advance, A, R, D, seed_p, seed_q]
  omega

-- In the nonnegative canonical sector the change of coordinates
-- preserves the common divisor. No catalogue is an input.
theorem canonical_gcd (r j : ℕ) :
    Nat.gcd (r + 2*j) (r + 3*j) = Nat.gcd r j := by
  let z := r + 2*j
  let n := r + 3*j
  change Nat.gcd z n = Nat.gcd r j
  have hd : n - z = j := by dsimp [n, z]; omega
  have hr : z - 2*j = r := by dsimp [z]; omega
  apply Nat.dvd_antisymm
  · have hz := Nat.gcd_dvd_left z n
    have hn := Nat.gcd_dvd_right z n
    have hj : Nat.gcd z n ∣ j := by
      simpa only [hd] using Nat.dvd_sub hn hz
    have h2j : Nat.gcd z n ∣ 2*j := by
      simpa only [two_mul] using dvd_add hj hj
    have hR : Nat.gcd z n ∣ r := by
      simpa only [hr] using Nat.dvd_sub hz h2j
    exact Nat.dvd_gcd hR hj
  · have hR := Nat.gcd_dvd_left r j
    have hj := Nat.gcd_dvd_right r j
    have h2j : Nat.gcd r j ∣ 2*j := by
      simpa only [two_mul] using dvd_add hj hj
    have h3j : Nat.gcd r j ∣ 3*j := by
      have h := dvd_add h2j hj
      have he : 2*j+j = 3*j := by omega
      simpa only [he] using h
    exact Nat.dvd_gcd (dvd_add hR h2j) (dvd_add hR h3j)

-- Direct use of the original Geneze II theorem (same namespace).
theorem canonical_fresh (r j : ℕ) (hr : 0 < r) (hj : j < 4*r) :
    TASA.GenezeII.Spectrum.fresh r j ↔
      Nat.Coprime (r + 2*j) (r + 3*j) := by
  rw [TASA.GenezeII.Spectrum.fresh_iff_coprime r j hr hj]
  change Nat.gcd r j = 1 ↔ Nat.gcd (r+2*j) (r+3*j) = 1
  rw [canonical_gcd]

theorem canonical_birth (r j : ℕ) (hr : 0 < r) (hj : j < 4*r) :
    TASA.AppendixY.BridgeX.rootBit r j = 1 ↔
      Nat.Coprime (r + 2*j) (r + 3*j) := by
  exact (TASA.GenezeII.Unified.native_address_birth r j hr hj).trans
    (canonical_fresh r j hr hj)

-- A complete address is (R,D), or (R,j,lift) for R>0.
-- The four-channel read is not redefined.
theorem repeated_four_read (p n : ℤ) :
    TASA.GenezeII.Phase.readFour (p,n,p,n) =
      (2*(p+n), 2*(p-n), 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [TASA.GenezeII.Phase.readFour]
  all_goals omega

theorem quadrature_zero_iff (a b c d : ℤ) :
    ((TASA.GenezeII.Phase.readFour (a,b,c,d)).2.2.1 = 0 ∧
      (TASA.GenezeII.Phase.readFour (a,b,c,d)).2.2.2 = 0) ↔
      a = c ∧ b = d := by
  simp [TASA.GenezeII.Phase.readFour]

theorem beta_four_read (p n : ℤ) :
    TASA.GenezeII.Phase.readFour (p+1,n-1,p+1,n-1) =
      (2*(p+n), 2*(p-n)+4, 0, 0) := by
  rw [repeated_four_read]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals omega

-- Scalar A return is separate from the complete Pell matrix orbit.
theorem return20 (a t : ℕ) : (a+15*t)%20 = a%20 ↔ t%4=0 := by omega
theorem return30 (a t : ℕ) : (a+15*t)%30 = a%30 ↔ t%2=0 := by omega
theorem return60 (a t : ℕ) : (a+15*t)%60 = a%60 ↔ t%4=0 := by omega

theorem joint_scalar_return (a t : ℕ) :
    (a+15*t)%60 = a%60 ↔
      (a+15*t)%20 = a%20 ∧ (a+15*t)%30 = a%30 :=
  TASA.GenezeII.Unified.natural_crt60 (a+15*t) a

end UDG.Matter
