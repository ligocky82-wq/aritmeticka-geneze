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
  simp only [TASA.GenezeII.Phase.readFour]
  omega

theorem beta_four_read (p n : ℤ) :
    TASA.GenezeII.Phase.readFour (p+1,n-1,p+1,n-1) =
      (2*(p+n), 2*(p-n)+4, 0, 0) := by
  rw [repeated_four_read]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals (try dsimp)
  all_goals omega

-- Scalar A return is separate from the complete Pell matrix orbit.
theorem return20 (a t : ℕ) : (a+15*t)%20 = a%20 ↔ t%4=0 := by omega
theorem return30 (a t : ℕ) : (a+15*t)%30 = a%30 ↔ t%2=0 := by omega
theorem return60 (a t : ℕ) : (a+15*t)%60 = a%60 ↔ t%4=0 := by omega

theorem joint_scalar_return (a t : ℕ) :
    (a+15*t)%60 = a%60 ↔
      (a+15*t)%20 = a%20 ∧ (a+15*t)%30 = a%30 :=
  TASA.GenezeII.Unified.natural_crt60 (a+15*t) a

/-! M00.2: complete signed address and modular return.
No extra root generator: the coordinates and transfer above are reused.
-/

-- Keep the sign in R. Its absolute value is used only for the sector size.
def modulus (r : ℤ) : ℕ := 4 * r.natAbs

def residue (v : Address) : ℤ := D v % (modulus (R v) : ℤ)
def lift (v : Address) : ℤ := D v / (modulus (R v) : ℤ)

theorem modulus_positive (r : ℤ) (hr : r ≠ 0) : 0 < (modulus r : ℤ) := by
  have h := Int.natAbs_pos.mpr hr
  unfold modulus
  omega

theorem lift_reconstruct (v : Address) :
    residue v + (modulus (R v) : ℤ) * lift v = D v :=
  Int.emod_add_ediv (D v) (modulus (R v) : ℤ)

theorem residue_range (v : Address) (hr : R v ≠ 0) :
    0 ≤ residue v ∧ residue v < (modulus (R v) : ℤ) :=
  ⟨Int.emod_nonneg _ (ne_of_gt (modulus_positive (R v) hr)),
   Int.emod_lt_of_pos _ (modulus_positive (R v) hr)⟩

theorem lifted_inverse (v : Address) :
    decode (R v) (residue v + (modulus (R v) : ℤ)*lift v) = v := by
  rw [lift_reconstruct, inverse_address]

-- All canonical triples (signed R,j,h) encode exactly one integer pair.
theorem lifted_reads (r j h : ℤ) (hr : r ≠ 0)
    (hj0 : 0 ≤ j) (hj : j < (modulus r : ℤ)) :
    let v := decode r (j + (modulus r : ℤ)*h)
    R v = r ∧ residue v = j ∧ lift v = h := by
  dsimp only
  have ⟨hR,hD⟩ := inverse_coordinates r (j + (modulus r : ℤ)*h)
  have he := (Int.ediv_emod_unique (a := j + (modulus r : ℤ)*h)
    (b := (modulus r : ℤ)) (r := j) (q := h) (modulus_positive r hr)).mpr
      ⟨rfl,hj0,hj⟩
  refine ⟨hR,?_,?_⟩
  · unfold residue
    rw [hR,hD]
    exact he.2
  · unfold lift
    rw [hR,hD]
    exact he.1

theorem phase_of_lift (v : Address) : residue v % 4 = D v % 4 := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.dvd_iff_emod_eq_zero.mp
  refine ⟨-((R v).natAbs : ℤ)*lift v,?_⟩
  have he := lift_reconstruct v
  have hm : (modulus (R v) : ℤ) = 4*((R v).natAbs : ℤ) := by simp [modulus]
  rw [hm] at he
  calc
    residue v - D v = -(4*((R v).natAbs : ℤ)*lift v) := by omega
    _ = 4*(-((R v).natAbs : ℤ)*lift v) := by ring

-- Divisor preservation is independent of the signs and the choice of lift.
theorem common_divisors_RD (v : Address) (g : ℤ) :
    (g ∣ v.1 ∧ g ∣ v.2) ↔ (g ∣ R v ∧ g ∣ D v) := by
  constructor
  · rintro ⟨hz,hn⟩
    simp only [R,D,seed_p,seed_q]
    exact ⟨Int.dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hn _),
      Int.dvd_sub hn hz⟩
  · rintro ⟨hr,hd⟩
    have h := inverse_address v
    have hz : R v + 2*D v = v.1 := by
      simpa only [decode,seed_q] using congrArg Prod.fst h
    have hn : R v + 3*D v = v.2 := by
      simpa only [decode,seed_p] using congrArg Prod.snd h
    exact ⟨hz ▸ dvd_add hr (dvd_mul_of_dvd_right hd (2 : ℤ)),
      hn ▸ dvd_add hr (dvd_mul_of_dvd_right hd (3 : ℤ))⟩

theorem common_divisors_lift (v : Address) (g : ℤ) :
    (g ∣ R v ∧ g ∣ D v) ↔ (g ∣ R v ∧ g ∣ residue v) := by
  have he := lift_reconstruct v
  have hmod (hr : g ∣ R v) : g ∣ (modulus (R v) : ℤ)*lift v := by
    have ha : g ∣ ((R v).natAbs : ℤ) := Int.dvd_natAbs.mpr hr
    have hb : g ∣ (modulus (R v) : ℤ) := by
      simpa [modulus] using dvd_mul_of_dvd_right ha (4 : ℤ)
    exact dvd_mul_of_dvd_left hb _
  constructor
  · rintro ⟨hr,hd⟩
    have h := Int.dvd_sub hd (hmod hr)
    have h' : D v - (modulus (R v) : ℤ)*lift v = residue v := by omega
    exact ⟨hr, h' ▸ h⟩
  · rintro ⟨hr,hj⟩
    exact ⟨hr, he ▸ dvd_add hj (hmod hr)⟩

private theorem gcd_eq_of_common_divisors (a b c d : ℤ)
    (h : ∀ g : ℤ, (g ∣ a ∧ g ∣ b) ↔ (g ∣ c ∧ g ∣ d)) :
    Nat.gcd a.natAbs b.natAbs = Nat.gcd c.natAbs d.natAbs := by
  apply Nat.dvd_antisymm
  · let g := Nat.gcd a.natAbs b.natAbs
    have hh := (h (g : ℤ)).mp
      ⟨(Int.ofNat_dvd_left (n := g) (z := a)).mpr (Nat.gcd_dvd_left _ _),
       (Int.ofNat_dvd_left (n := g) (z := b)).mpr (Nat.gcd_dvd_right _ _)⟩
    exact Nat.dvd_gcd ((Int.ofNat_dvd_left (n := g) (z := c)).mp hh.1)
      ((Int.ofNat_dvd_left (n := g) (z := d)).mp hh.2)
  · let g := Nat.gcd c.natAbs d.natAbs
    have hh := (h (g : ℤ)).mpr
      ⟨(Int.ofNat_dvd_left (n := g) (z := c)).mpr (Nat.gcd_dvd_left _ _),
       (Int.ofNat_dvd_left (n := g) (z := d)).mpr (Nat.gcd_dvd_right _ _)⟩
    exact Nat.dvd_gcd ((Int.ofNat_dvd_left (n := g) (z := a)).mp hh.1)
      ((Int.ofNat_dvd_left (n := g) (z := b)).mp hh.2)

theorem signed_gcd (v : Address) :
    Nat.gcd v.1.natAbs v.2.natAbs = Nat.gcd (R v).natAbs (D v).natAbs :=
  gcd_eq_of_common_divisors v.1 v.2 (R v) (D v) (common_divisors_RD v)

-- The canonical nonnegative sector is a specialization of the signed law.
theorem canonical_gcd (r j : ℕ) :
    Nat.gcd (r + 2*j) (r + 3*j) = Nat.gcd r j := by
  let v : Address := (((r+2*j : ℕ) : ℤ), ((r+3*j : ℕ) : ℤ))
  have h := signed_gcd v
  have hR : R v = (r : ℤ) := by
    simp only [v,R,seed_p,seed_q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  have hD : D v = (j : ℤ) := by
    simp only [v,D,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  rw [hR,hD] at h
  simpa [v] using h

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

theorem lifted_gcd (v : Address) :
    Nat.gcd v.1.natAbs v.2.natAbs =
      Nat.gcd (R v).natAbs (residue v).natAbs := by
  rw [signed_gcd]
  exact gcd_eq_of_common_divisors (R v) (D v) (R v) (residue v)
    (common_divisors_lift v)

-- Direct native birth equivalence for every lifted address with R != 0.
theorem full_birth (v : Address) (hr : R v ≠ 0) :
    TASA.AppendixY.BridgeX.rootBit (R v).natAbs (residue v).toNat = 1 ↔
      Nat.Coprime v.1.natAbs v.2.natAbs := by
  have hr' := Int.natAbs_pos.mpr hr
  have hh := residue_range v hr
  have hj : (residue v).toNat < 4*(R v).natAbs := by
    have hlt := hh.2
    unfold modulus at hlt
    omega
  have hcast : ((residue v).toNat : ℤ) = residue v := Int.toNat_of_nonneg hh.1
  have ha : (residue v).natAbs = (residue v).toNat := by
    change (residue v).natAbs = (Int.ofNat (residue v).toNat).natAbs
    rw [hcast]
  rw [TASA.GenezeII.Unified.native_address_birth _ _ hr' hj,
    TASA.GenezeII.Spectrum.fresh_iff_coprime _ _ hr' hj]
  change Nat.gcd (R v).natAbs (residue v).toNat = 1 ↔
    Nat.gcd v.1.natAbs v.2.natAbs = 1
  rw [lifted_gcd v, ha]

-- The minimal positive return is not an empirically fitted period.
def period (r : ℕ) : ℕ := 4*r / Nat.gcd 3 r

theorem gcd_three_cases (r : ℕ) :
    Nat.gcd 3 r = if r%3=0 then 3 else 1 := by
  rw [Nat.gcd_rec 3 r]
  have h : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
  rcases h with h | h | h <;> rw [h] <;> decide

theorem period_form (r : ℕ) :
    period r = 4*(r / Nat.gcd 3 r) := by
  by_cases h : r%3=0
  · simp only [period,gcd_three_cases,if_pos h]
    omega
  · simp [period,gcd_three_cases,h]

private theorem factor_three_residue (r t k : ℕ) (hr : r%3≠0)
    (h : 3*t=(4*r)*k) : k%3=0 := by
  have hm : ((4*r)*k)%3=0 := by rw [← h]; omega
  rw [Nat.mul_mod (4*r) k 3,Nat.mul_mod 4 r 3] at hm
  have hr' : r%3=1 ∨ r%3=2 := by omega
  have hk' : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases hr' with hR | hR <;> rcases hk' with hK | hK | hK <;>
    simp [hR,hK] at hm ⊢

theorem all_return_times (r t : ℕ) :
    4*r ∣ 3*t ↔ period r ∣ t := by
  rw [period_form,gcd_three_cases]
  by_cases hr : r%3=0
  · rw [if_pos hr]
    have hr3 : r=3*(r/3) := by omega
    have e (k : ℕ) : (4*r)*k=3*(4*(r/3)*k) := by
      calc
        (4*r)*k = (4*(3*(r/3)))*k := by rw [← hr3]
        _ = 3*(4*(r/3)*k) := by ring
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k,?_⟩
      have hh := hk.trans (e k)
      omega
    · rintro ⟨k,hk⟩
      refine ⟨k,?_⟩
      calc
        3*t = 3*(4*(r/3)*k) := by rw [hk]
        _ = (4*r)*k := (e k).symm
  · simp only [if_neg hr,Nat.div_one]
    constructor
    · rintro ⟨k,hk⟩
      have h0 := factor_three_residue r t k hr hk
      have h3 : k=3*(k/3) := by omega
      have e : (4*r)*k=3*(4*r*(k/3)) := by
        calc
          (4*r)*k = (4*r)*(3*(k/3)) := by rw [← h3]
          _ = 3*(4*r*(k/3)) := by ring
      refine ⟨k/3,?_⟩
      have hh := hk.trans e
      omega
    · rintro ⟨k,hk⟩
      refine ⟨3*k,?_⟩
      calc
        3*t = 3*(4*r*k) := by rw [hk]
        _ = (4*r)*(3*k) := by ring

theorem period_positive (r : ℕ) (hr : 0<r) : 0<period r := by
  rw [period_form,gcd_three_cases]
  by_cases h : r%3=0
  · rw [if_pos h]; omega
  · rw [if_neg h,Nat.div_one]; omega

-- This theorem concerns the actual signed address, not an independent clock.
theorem signed_return_iff (v : Address) (t : ℕ) :
    residue (advance v (t : ℤ)) = residue v ↔ period (R v).natAbs ∣ t := by
  have h := inter_isobar_transport v (t : ℤ)
  unfold residue
  rw [h.2.1,h.2.2,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have he : D v + 3*(t : ℤ) - D v = 3*(t : ℤ) := by omega
  rw [he, ← Int.dvd_iff_emod_eq_zero]
  have hc : 3*(t : ℤ) = ((3*t : ℕ) : ℤ) := by simp
  rw [hc,Int.ofNat_dvd]
  exact all_return_times (R v).natAbs t

theorem first_signed_return (v : Address) (hr : R v ≠ 0) :
    0 < period (R v).natAbs ∧
    residue (advance v (period (R v).natAbs : ℤ)) = residue v ∧
    ∀ t : ℕ, 0<t → residue (advance v (t : ℤ)) = residue v →
      period (R v).natAbs ≤ t := by
  refine ⟨period_positive _ (Int.natAbs_pos.mpr hr),?_,?_⟩
  · exact (signed_return_iff v _).mpr (Nat.dvd_refl _)
  · intro t ht he
    exact Nat.le_of_dvd ht ((signed_return_iff v t).mp he)

theorem zero_R_uncompressed (v : Address) (hr : R v = 0) :
    residue v = D v ∧ lift v = 0 := by
  simp [residue,lift,modulus,hr]

theorem zero_R_return (v : Address) (hr : R v = 0) (t : ℕ) :
    residue (advance v (t : ℤ)) = residue v ↔ t = 0 := by
  rw [signed_return_iff,hr]
  have h : period (0 : ℤ).natAbs = 0 := by decide
  rw [h]
  exact Nat.zero_dvd

theorem return_growth_A (r : ℕ) :
    15*period r = 60*(r / Nat.gcd 3 r) := by
  rw [period_form]
  omega

theorem first_return_A_growth (v : Address) :
    A (advance v (period (R v).natAbs : ℤ)) = A v +
      ((60*((R v).natAbs / Nat.gcd 3 (R v).natAbs) : ℕ) : ℤ) := by
  rw [(inter_isobar_transport v _).1]
  have he : 15*(period (R v).natAbs : ℤ) = ((60*((R v).natAbs / Nat.gcd 3 (R v).natAbs) : ℕ) : ℤ) := by
    exact_mod_cast (return_growth_A (R v).natAbs)
  rw [he]

theorem return_growth_D (r : ℕ) :
    3*period r = (4*r)*(3 / Nat.gcd 3 r) := by
  rw [period_form,gcd_three_cases]
  by_cases hr : r%3=0
  · rw [if_pos hr]
    omega
  · rw [if_neg hr,Nat.div_one]
    ring

theorem return_lift (v : Address) (hr : R v ≠ 0) :
    lift (advance v (period (R v).natAbs : ℤ)) =
      lift v + ((3 / Nat.gcd 3 (R v).natAbs : ℕ) : ℤ) := by
  let r := (R v).natAbs
  have h := inter_isobar_transport v (period r : ℤ)
  have hd : 3*(period r : ℤ) =
      (modulus (R v) : ℤ)*((3 / Nat.gcd 3 r : ℕ) : ℤ) := by
    have hN : 3*period r = modulus (R v)*(3 / Nat.gcd 3 r) := return_growth_D r
    exact_mod_cast hN
  unfold lift
  change D (advance v (period r : ℤ)) / (modulus (R (advance v (period r : ℤ))) : ℤ) =
    D v / (modulus (R v) : ℤ) + ((3 / Nat.gcd 3 r : ℕ) : ℤ)
  rw [h.2.1,h.2.2,hd,Int.add_mul_ediv_left _ _ (ne_of_gt (modulus_positive _ hr))]

-- Exact moduli in the Ishango construction, read from the existing root.
theorem ishango_moduli_from_root :
    2*TASA.GenezeII.Phase.q 2*(TASA.GenezeII.Phase.p 2+TASA.GenezeII.Phase.q 2)=20 ∧
    2*TASA.GenezeII.Phase.p 2*(TASA.GenezeII.Phase.p 2+TASA.GenezeII.Phase.q 2)=30 ∧
    Nat.lcm (2*TASA.GenezeII.Phase.q 2*(TASA.GenezeII.Phase.p 2+TASA.GenezeII.Phase.q 2)).toNat
      (2*TASA.GenezeII.Phase.p 2*(TASA.GenezeII.Phase.p 2+TASA.GenezeII.Phase.q 2)).toNat=60 :=
  by decide

theorem full_scalar_return (a r : ℕ) :
    (a+15*period r)%20=a%20 ∧
    (a+15*period r)%30=a%30 ∧
    (a+15*period r)%60=a%60 := by
  have h4 : period r%4=0 := by rw [period_form]; omega
  have h2 : period r%2=0 := by omega
  exact ⟨(return20 a (period r)).mpr h4,
    (return30 a (period r)).mpr h2,
    (return60 a (period r)).mpr h4⟩

theorem full_signed_scalar_return (v : Address) :
    A (advance v (period (R v).natAbs : ℤ)) % 20 = A v % 20 ∧
    A (advance v (period (R v).natAbs : ℤ)) % 30 = A v % 30 ∧
    A (advance v (period (R v).natAbs : ℤ)) % 60 = A v % 60 := by
  rw [(inter_isobar_transport v _).1,period_form]
  omega

-- Ishango P=T² has matrix orders 6,12,12 mod 20,30,60 in the
-- pinned Ishango source. This arithmetic coincidence refers to the same
-- tick-count read, not an identification of the matrix and address operators.
theorem period_mod12_iff (r : ℕ) : period r%12=0 ↔ r%9=0 := by
  rw [period_form,gcd_three_cases]
  by_cases h : r%3=0
  · rw [if_pos h]; omega
  · rw [if_neg h,Nat.div_one]; omega

theorem joint_ishango_tick_return (r : ℕ) :
    (period r%6=0 ∧ period r%12=0) ↔ r%9=0 := by
  have h := period_mod12_iff r
  omega

-- Algebraic equivalence of the historical control-strip formula.
-- The selection of the one-cycle radius remains a construction decision.
theorem control_strip_equiv (z a : ℤ) :
    (-3 ≤ z-(2*a)/5 ∧ z-(2*a)/5 ≤ 3) ↔
    (-19 ≤ 5*z-2*a ∧ 5*z-2*a ≤ 15) := by omega

end UDG.Matter
