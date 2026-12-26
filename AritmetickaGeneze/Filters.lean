import AritmetickaGeneze.Words
set_option Elab.async false
-- SOURCE ag/TASA/AppendixY.lean

section



open scoped BigOperators

namespace TASA.AppendixY

theorem Y_N_one : MPH_N 1 = 2 := by decide

theorem Y_order_injective (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : MPH_N a = MPH_N b) : a = b := by
  calc
    a = orderOf (MPH_modP (MPH_N a)) := (MPH_exact_order a ha).symm
    _ = orderOf (MPH_modP (MPH_N b)) := by rw [h]
    _ = b := MPH_exact_order b hb

theorem Y_coprime (a b : ℕ) (ha : 0 < a) :
    Nat.gcd (MPH_N a) (MPH_N b) = 2 ↔ Nat.gcd a b = 1 := by
  rw [GC_N_gcd, ← Y_N_one]
  constructor
  · intro h
    have hg : 0 < Nat.gcd a b := by
      by_contra hn
      have hz : Nat.gcd a b = 0 := by omega
      have hd := Nat.gcd_dvd_left a b
      rw [hz] at hd
      simp at hd
      omega
    exact Y_order_injective _ _ hg (by decide) h
  · intro h
    rw [h]

def Y_bit (a m : ℕ) : ℤ :=
  if Nat.gcd (MPH_N a) (MPH_N m) = 2 then 1 else 0

theorem Y_bit_native (a m : ℕ) (ha : 0 < a) :
    Y_bit a m = if Nat.gcd a m = 1 then 1 else 0 := by
  unfold Y_bit
  simp only [Y_coprime a m ha]

def Y_res (m c x s : ℤ) : ℤ := m*s-c*x

theorem Y_res_step (m c p x q t s u : ℤ) (hx : x = p*q+t) :
    Y_res (m*p) ((p-1)*c) x (s-u) =
      p*Y_res m c x s-p*Y_res m c q u+c*t := by
  unfold Y_res
  rw [hx]
  ring

theorem Y_res_period (m c x s : ℤ) :
    Y_res m c (x+m) (s+c) = Y_res m c x s := by
  unfold Y_res
  ring

theorem Y_res_decode (m c x s b : ℤ) :
    Y_res m c (x+1) (s+b)-Y_res m c x s+c = m*b := by
  unfold Y_res
  ring

attribute [-instance] Int.instNormedCommRing in
theorem Y_cap_upper (m c r s : ℤ) (hc : 0 ≤ c) (hcm : c ≤ m)
    (hsc : s ≤ c) (hsr : s ≤ r) :
    Y_res m c r s ≤ c*(m-c) := by
  unfold Y_res
  nlinarith [mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hsc),
    mul_nonneg hc (sub_nonneg.mpr hsr)]

attribute [-instance] Int.instNormedCommRing in
theorem Y_cap_bound (m c r s : ℤ) (hc : 0 ≤ c) (hcm : c ≤ m)
    (hs : 0 ≤ s) (hsc : s ≤ c) (hsr : s ≤ r)
    (hcomp : r-s ≤ m-c) : |Y_res m c r s| ≤ c*(m-c) := by
  have hu := Y_cap_upper m c r s hc hcm hsc hsr
  have hl := Y_cap_upper m (m-c) r (r-s) (by linarith)
    (by linarith) hcomp (by linarith)
  unfold Y_res at *
  apply abs_le.mpr
  constructor
  · nlinarith
  · exact hu

theorem Y_signed_branch_bound (A B : Finset ℕ) (f : ℕ → ℚ)
    (hA : ∀ a ∈ A, 0 ≤ f a ∧ f a ≤ 1)
    (hB : ∀ b ∈ B, 0 ≤ f b ∧ f b ≤ 1)
    (hcard : A.card = B.card) :
    |(∑ a ∈ A, f a) - (∑ b ∈ B, f b)| ≤ (A.card : ℚ) := by
  have ha0 : 0 ≤ ∑ a ∈ A, f a := Finset.sum_nonneg fun a ha => (hA a ha).1
  have hb0 : 0 ≤ ∑ b ∈ B, f b := Finset.sum_nonneg fun b hb => (hB b hb).1
  have ha1 : (∑ a ∈ A, f a) ≤ (A.card : ℚ) := by
    calc
      _ ≤ ∑ a ∈ A, (1 : ℚ) := Finset.sum_le_sum fun a ha => (hA a ha).2
      _ = _ := by simp
  have hb1 : (∑ b ∈ B, f b) ≤ (A.card : ℚ) := by
    calc
      _ ≤ ∑ b ∈ B, (1 : ℚ) := Finset.sum_le_sum fun b hb => (hB b hb).2
      _ = _ := by simp [hcard]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Y_weight_clear (D n x k l w : ℚ) (hn : n ≠ 0) (hx : x ≠ 0)
    (hDn : D = n*k) (hDx : D = x*l) :
    D*(w*(1/n-1/x)) = w*(k-l) := by
  have hn' : D/n = k := (div_eq_iff hn).2 (by linarith only [hDn])
  have hx' : D/x = l := (div_eq_iff hx).2 (by linarith only [hDx])
  calc
    _ = w*(D/n-D/x) := by ring
    _ = _ := by rw [hn',hx']

theorem Y_no_zeroinfo (a m p : ℕ)
    (ha : 0 < a) (h1 : Nat.gcd a m = 1) (h2 : Nat.gcd a (m*p) ≠ 1) :
    Y_bit a m = 1 ∧ Y_bit a (m*p) = 0 := by
  simp [Y_bit_native a m ha, Y_bit_native a (m*p) ha,h1,h2]

theorem Y_concrete_split : Y_bit 7 30 = 1 ∧ Y_bit 7 210 = 0 := by
  simp [Y_bit_native 7 30 (by decide),Y_bit_native 7 210 (by decide)]

-- Composition: the cleared coefficient ledger is a finite product readout.
def Y_local (p t : ℕ) : Finset ℕ :=
  ((Finset.range p).erase 0).erase (t % p)

theorem Y_local_card (p t : ℕ) (hp : 0 < p) :
    (Y_local p t).card = if t % p = 0 then p-1 else p-2 := by
  have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp
  have ht : t % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt t hp)
  by_cases h : t % p = 0
  · simp [Y_local,h,Finset.card_erase_of_mem h0]
  · have hmem : t % p ∈ (Finset.range p).erase 0 := Finset.mem_erase.mpr ⟨h,ht⟩
    rw [Y_local,Finset.card_erase_of_mem hmem,Finset.card_erase_of_mem h0,
      Finset.card_range,if_neg h]
    omega

theorem Y_product_card (A B : Finset ℕ) :
    (A ×ˢ B).card = A.card * B.card := Finset.card_product A B

theorem Y_centered_energy (A : Finset ℕ) (f : ℕ → ℤ) (M L : ℤ)
    (hM : (A.card : ℤ) = M) (hS : (∑ a ∈ A, f a) = L) :
    (∑ a ∈ A, (M*f a-L)^2) =
      M^2*(∑ a ∈ A, (f a)^2)-M*L^2 := by
  calc
    _ = ∑ a ∈ A, (M^2*(f a)^2-(2*M*L)*f a+L^2) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hM, hS]
      ring


end TASA.AppendixY


end


-- SOURCE ag/TASA/AppendixYMain.lean

section



open scoped BigOperators

namespace TASA.AppendixY

-- Classification from the frozen Pell closing modules alone.
theorem Y_factorial_test (a h : ℕ) (ha : 1 < a) :
    Nat.gcd (MPH_N a) (MPH_N h.factorial) = 2 ↔ h < a.minFac := by
  rw [Y_coprime a h.factorial (by omega)]
  change Nat.Coprime a h.factorial ↔ _
  exact Nat.coprime_factorial_iff (by omega)

theorem Y_prime_test (a : ℕ) (ha : 1 < a) :
    Nat.gcd (MPH_N a) (MPH_N (a-1).factorial) = 2 ↔ Nat.Prime a := by
  rw [Y_factorial_test a (a-1) ha]
  constructor
  · intro h
    by_contra hn
    have hl := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ a)).mp hn
    omega
  · intro hp
    rw [hp.minFac_eq]
    omega

-- The finite horizon can use a common closing module.
theorem Y_horizon_test (a h : ℕ) (ha : 1 < a)
    (hh : a < (h+1)^2) :
    Nat.gcd (MPH_N a) (MPH_N h.factorial) = 2 ↔
      Nat.Prime a ∧ h < a := by
  rw [Y_factorial_test a h ha]
  constructor
  · intro ht
    have hp : Nat.Prime a := by
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < a) hn
      have hm : (h+1)^2 ≤ a.minFac^2 := by
        simpa [pow_two] using Nat.mul_le_mul (by omega : h+1 ≤ a.minFac)
          (by omega : h+1 ≤ a.minFac)
      omega
    exact ⟨hp, by simpa [hp.minFac_eq] using ht⟩
  · rintro ⟨hp, ht⟩
    simpa [hp.minFac_eq] using ht

def Y_primeBit (a : ℕ) : ℤ :=
  if 1 < a then Y_bit a (a-1).factorial else 0

theorem Y_primeBit_correct (a : ℕ) :
    Y_primeBit a = if Nat.Prime a then 1 else 0 := by
  by_cases ha : 1 < a
  · simp only [Y_primeBit, if_pos ha, Y_bit, Y_prime_test a ha]
  · have hn : ¬ Nat.Prime a := fun hp => ha hp.one_lt
    simp [Y_primeBit, ha, hn]

def Y_horizonBit (h a : ℕ) : ℤ :=
  if a ≤ h then Y_primeBit a else if 1 < a then Y_bit a h.factorial else 0

theorem Y_horizonBit_correct (a h : ℕ) (hh : a < (h+1)^2) :
    Y_horizonBit h a = if Nat.Prime a then 1 else 0 := by
  by_cases hl : a ≤ h
  · simp [Y_horizonBit, hl, Y_primeBit_correct]
  · by_cases ha : 1 < a
    · simp [Y_horizonBit, hl, ha, Y_bit, Y_horizon_test a h ha hh,
        show h < a by omega]
    · have hn : ¬ Nat.Prime a := fun hp => ha hp.one_lt
      simp [Y_horizonBit, hl, ha, hn]

-- Finite prefix counts are not assumed as hypotheses.
def Y_count (m x : ℕ) : ℤ :=
  ∑ a ∈ Finset.range x, Y_bit (a+1) m

theorem Y_bit_bounds (a m : ℕ) : 0 ≤ Y_bit a m ∧ Y_bit a m ≤ 1 := by
  unfold Y_bit
  split <;> omega

theorem Y_count_bounds (m x : ℕ) : 0 ≤ Y_count m x ∧ Y_count m x ≤ (x : ℤ) := by
  constructor
  · exact Finset.sum_nonneg fun a _ => (Y_bit_bounds (a+1) m).1
  · calc
      Y_count m x ≤ ∑ a ∈ Finset.range x, (1 : ℤ) :=
        Finset.sum_le_sum fun a _ => (Y_bit_bounds (a+1) m).2
      _ = (x : ℤ) := by simp

theorem Y_count_mono (m x y : ℕ) (h : x ≤ y) :
    Y_count m x ≤ Y_count m y := by
  unfold Y_count
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono h
  · intro a _ _
    exact (Y_bit_bounds (a+1) m).1

theorem Y_count_diff_bound (m r : ℕ) (hr : r ≤ m) :
    Y_count m m - Y_count m r ≤ (m : ℤ) - r := by
  have he : r+(m-r)=m := by omega
  have hsum : Y_count m m = Y_count m r +
      (∑ a ∈ Finset.range (m-r), Y_bit (r+a+1) m) := by
    calc
      Y_count m m = Y_count m (r+(m-r)) := congrArg (Y_count m) he.symm
      _ = _ := by unfold Y_count; rw [Finset.sum_range_add]
  rw [hsum]
  have hb : (∑ a ∈ Finset.range (m-r), Y_bit (r+a+1) m) ≤ ((m-r : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ a ∈ Finset.range (m-r), (1 : ℤ) :=
        Finset.sum_le_sum fun a _ => (Y_bit_bounds (r+a+1) m).2
      _ = _ := by simp
  omega

attribute [-instance] Int.instNormedCommRing in
theorem Y_prefix_bound (m r : ℕ) (hr : r ≤ m) :
    |Y_res (m : ℤ) (Y_count m m) (r : ℤ) (Y_count m r)| ≤
      Y_count m m * ((m : ℤ)-Y_count m m) := by
  apply Y_cap_bound
  · exact (Y_count_bounds m m).1
  · exact (Y_count_bounds m m).2
  · exact (Y_count_bounds m r).1
  · exact Y_count_mono m r m hr
  · exact (Y_count_bounds m r).2
  · have hd := Y_count_diff_bound m r hr
    linarith

theorem Y_bit_shift (a m : ℕ) (ha : 0 < a) :
    Y_bit (a+m) m = Y_bit a m := by
  rw [Y_bit_native (a+m) m (by omega), Y_bit_native a m ha]
  simp only [Nat.gcd_add_self_left]

theorem Y_count_period (m x : ℕ) :
    Y_count m (m+x) = Y_count m m + Y_count m x := by
  unfold Y_count
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [show m+a+1 = a+1+m by omega, Y_bit_shift (a+1) m (by omega)]

theorem Y_res_period_native (m x : ℕ) :
    Y_res (m : ℤ) (Y_count m m) ((m+x : ℕ) : ℤ) (Y_count m (m+x)) =
      Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x) := by
  rw [Y_count_period, Nat.cast_add]
  unfold Y_res
  ring

theorem Y_global_bound (m x : ℕ) (hm : 0 < m) :
    |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
      Y_count m m * ((m : ℤ)-Y_count m m) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x ≤ m
    · exact Y_prefix_bound m x hx
    · have he : m+(x-m) = x := by omega
      have hp := Y_res_period_native m (x-m)
      rw [he] at hp
      rw [hp]
      exact ih (x-m) (by omega)

def Y_horizonCount (h X : ℕ) : ℤ :=
  ∑ a ∈ Finset.range X, Y_horizonBit h (a+1)

def Y_primeCount (X : ℕ) : ℤ :=
  ∑ a ∈ Finset.range X, if Nat.Prime (a+1) then 1 else 0

theorem Y_count_primes (h X : ℕ) (hh : X < (h+1)^2) :
    Y_horizonCount h X = Y_primeCount X := by
  unfold Y_horizonCount Y_primeCount
  apply Finset.sum_congr rfl
  intro a ha
  have ht := Finset.mem_range.mp ha
  exact Y_horizonBit_correct (a+1) h (by omega)

-- Unconditional reconstruction and global bounds; no analytic hypothesis.
theorem Y_main (h X : ℕ) (hh : X < (h+1)^2) :
    (∀ a : ℕ, a ≤ X → Y_horizonBit h a = if Nat.Prime a then 1 else 0) ∧
    (Y_horizonCount h X = Y_primeCount X) ∧
    (∀ m x : ℕ, 0 < m →
      |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
        Y_count m m * ((m : ℤ)-Y_count m m)) := by
  refine ⟨?_, Y_count_primes h X hh, Y_global_bound⟩
  intro a ha
  exact Y_horizonBit_correct a h (lt_of_le_of_lt ha hh)

theorem Y_main_all (X : ℕ) :
    (∀ a : ℕ, a ≤ X → Y_horizonBit (Nat.sqrt X) a = if Nat.Prime a then 1 else 0) ∧
    (Y_horizonCount (Nat.sqrt X) X = Y_primeCount X) ∧
    (∀ m x : ℕ, 0 < m →
      |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
        Y_count m m * ((m : ℤ)-Y_count m m)) :=
  Y_main (Nat.sqrt X) X (Nat.lt_succ_sqrt' X)


end TASA.AppendixY


end


-- SOURCE ag/TASA/AppendixYConfrontation.lean

section



open scoped BigOperators

namespace TASA.AppendixY

-- A precise specification of the constructive output, not of RH.
def Y_spec (X : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ a : ℕ, a ≤ X → f a = if Nat.Prime a then 1 else 0

def Y_native (X : ℕ) : ℕ → ℤ := Y_horizonBit (Nat.sqrt X)

theorem Y_native_exact (X : ℕ) : Y_spec X (Y_native X) :=
  (Y_main_all X).1

-- The supplied observation can be arbitrary, including a constant.
theorem Y_observation_elimination {A : Type*} (obs : ℕ → A) (X : ℕ) :
    Y_spec X (fun a => (fun (n : ℕ) (_ : A) => Y_native X n) a (obs a)) :=
  Y_native_exact X

theorem Y_existence_native : ∃ f : ℕ → ℕ → ℤ, ∀ X, Y_spec X (f X) :=
  ⟨Y_native, Y_native_exact⟩

theorem Y_necessity_contradiction
    (H : ¬ ∃ f : ℕ → ℕ → ℤ, ∀ X, Y_spec X (f X)) : False :=
  H Y_existence_native

-- X.15: one finite periodic observation cannot classify primality.
theorem Y_periodic_obstruction {A : Type*} (obs : ℕ → A) (L : ℕ)
    (hL : 0 < L) (hp : ∀ a, obs (a+L) = obs a) :
    ¬ ∃ d : A → ℤ, ∀ a, d (obs a) = Y_primeBit a := by
  rintro ⟨d,hd⟩
  have he : obs (2+L+L) = obs 2 := by rw [hp, hp]
  have hn : ¬ Nat.Prime (2+L+L) := by
    intro h
    have hv : 2 ∣ 2+L+L := ⟨1+L, by omega⟩
    rcases (Nat.dvd_prime h).mp hv with h1 | h2
    · omega
    · omega
  have h2 := hd 2
  have hb := hd (2+L+L)
  rw [he] at hb
  simp [Y_primeBit_correct, show Nat.Prime 2 by decide] at h2
  simp [Y_primeBit_correct, hn] at hb
  omega

-- X.10.3: multiplication by a nonzero factor preserves the zero set.
theorem Y_zero_fibre {A F : Type*} [Field F] (f g : A → F)
    (hn : ∀ x, g x ≠ 0) :
    ∀ x, g x * f x = 0 ↔ f x = 0 := by
  intro x
  simp [mul_eq_zero, hn x]

-- X.8.4: a concrete count collision for intervals of the same length.
theorem Y_density_collision :
    Y_count 30 6 = 1 ∧ Y_count 30 12 - Y_count 30 6 = 2 := by
  simp only [Y_count, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Y_bit_native 1 30 (by decide),
    Y_bit_native 2 30 (by decide),
    Y_bit_native 3 30 (by decide),
    Y_bit_native 4 30 (by decide),
    Y_bit_native 5 30 (by decide),
    Y_bit_native 6 30 (by decide),
    Y_bit_native 7 30 (by decide),
    Y_bit_native 8 30 (by decide),
    Y_bit_native 9 30 (by decide),
    Y_bit_native 10 30 (by decide),
    Y_bit_native 11 30 (by decide),
    Y_bit_native 12 30 (by decide)]
  decide

-- X.2: scalar determinant does not identify a state or its successor.
theorem Y_scalar_collision :
    ((3 : ℤ)^2-2*2^2 = (17 : ℤ)^2-2*12^2) ∧
    (3+2*2 : ℤ) ≠ 17+2*12 := by decide

-- X.16: finite point values need not distinguish weighted words.
def Y_polynomial (z : ℚ) : ℚ := z-5*z^2+6*z^3

theorem Y_point_collision :
    Y_polynomial (1/2) = 0 ∧ Y_polynomial (1/3) = 0 ∧
    Y_polynomial 1 ≠ 0 := by norm_num [Y_polynomial]

-- The certified output and its phase bound are independent of any observation.
theorem Y_constructive_audit (X : ℕ) :
    Y_spec X (Y_native X) ∧
    Y_horizonCount (Nat.sqrt X) X = Y_primeCount X ∧
    (∀ m x : ℕ, 0 < m →
      |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
        Y_count m m * ((m : ℤ)-Y_count m m)) :=
  Y_main_all X


end TASA.AppendixY


end


-- SOURCE ag/TASA/AppendixYBridgeX.lean

section



open scoped BigOperators

namespace TASA.AppendixY.BridgeX

-- Explicit link from the unit-word root to the closing module (X.2, X.4).
def rootN (n : ℕ) : ℕ :=
  Int.gcd ((orbit (2*n)).1-1) (orbit (2*n)).2

theorem rootN_eq (n : ℕ) : rootN n = MPH_N n := by
  simp only [rootN, G_full_tick, MPH_N, MPH_x, MPH_y]

theorem X_orientation (n : ℕ) :
    Q (orbit n) = (-1 : ℤ)^n ∧ Q (T (orbit n)) = -Q (orbit n) :=
  ⟨orbit_invariant n, pell_invariant (orbit n)⟩

theorem X_full_order (n : ℕ) (hn : 0 < n) :
    orderOf (MPH_modP (rootN n)) = n := by
  rw [rootN_eq]
  exact MPH_exact_order n hn

-- X.3: both directions of divisibility and equality.
theorem X3_dvd (a b : ℕ) (ha : 0 < a) :
    rootN a ∣ rootN b ↔ a ∣ b := by
  simp only [rootN_eq]
  constructor
  · intro h
    have hr := (MPH_mod_return_iff (MPH_N a) b).mpr h
    have ho := orderOf_dvd_of_pow_eq_one hr
    rwa [MPH_exact_order a ha] at ho
  · exact GC_N_dvd a b

theorem X3_gcd (a b : ℕ) :
    Nat.gcd (rootN a) (rootN b) = rootN (Nat.gcd a b) := by
  simp only [rootN_eq, GC_N_gcd]

theorem X3_equal (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    rootN a = rootN b ↔ a = b := by
  simp only [rootN_eq]
  exact ⟨Y_order_injective a b ha hb, fun h => congrArg MPH_N h⟩

theorem X3_coprime (a b : ℕ) (ha : 0 < a) :
    Nat.gcd (rootN a) (rootN b) = 2 ↔ Nat.gcd a b = 1 := by
  simpa only [rootN_eq] using Y_coprime a b ha

-- X.4: compatibility of the exponent update.
theorem X4_shift (n k : ℕ) :
    MPH_modP (rootN n) ^ (k+1) =
      MPH_modP (rootN n) * MPH_modP (rootN n)^k := by
  rw [pow_succ']

-- X.7: determinant of the scale change (equation 23).
theorem X7_scale_det (m c p : ℤ) :
    m*((p-1)*c)-c*(p*m) = -m*c := by ring

-- X.9: the next generator is specified without a primality oracle.
def admissible (m a : ℕ) : Prop :=
  1 < a ∧ Nat.gcd (rootN a) (rootN m) = 2

instance (m a : ℕ) : Decidable (admissible m a) := by
  unfold admissible
  infer_instance

theorem X9_exists (m : ℕ) (hm : 0 < m) : ∃ a, admissible m a := by
  refine ⟨1+m, by omega, ?_⟩
  apply (X3_coprime (1+m) m (by omega)).2
  simp [Nat.gcd_add_self_left]

noncomputable def nextGenerator (m : ℕ) (hm : 0 < m) : ℕ :=
  Nat.find (X9_exists m hm)

theorem X9_next_spec (m : ℕ) (hm : 0 < m) :
    admissible m (nextGenerator m hm) :=
  Nat.find_spec (X9_exists m hm)

theorem X9_next_min (m : ℕ) (hm : 0 < m) (a : ℕ)
    (ha : admissible m a) : nextGenerator m hm ≤ a :=
  Nat.find_min' (X9_exists m hm) ha

theorem X9_next_prime (m : ℕ) (hm : 0 < m) :
    Nat.Prime (nextGenerator m hm) := by
  let a := nextGenerator m hm
  have ha : admissible m a := X9_next_spec m hm
  have hpos : 1 < a := ha.1
  have hc := (X3_coprime a m (by omega)).1 ha.2
  by_contra hn
  have hlt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ a)).mp hn
  have hp := Nat.minFac_prime (by omega : a ≠ 1)
  have hd : Nat.gcd a.minFac m ∣ Nat.gcd a m :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.minFac_dvd a))
      (Nat.gcd_dvd_right _ _)
  rw [hc] at hd
  have hg := Nat.dvd_one.mp hd
  have hvalid : admissible m a.minFac :=
    ⟨hp.one_lt, (X3_coprime a.minFac m hp.pos).2 hg⟩
  have hmin := X9_next_min m hm a.minFac hvalid
  change a ≤ a.minFac at hmin
  omega

theorem X9_next_least_missing_prime (m : ℕ) (hm : 0 < m) :
    Nat.Prime (nextGenerator m hm) ∧
    ¬ nextGenerator m hm ∣ m ∧
    ∀ q : ℕ, Nat.Prime q → ¬ q ∣ m → nextGenerator m hm ≤ q := by
  have ha := X9_next_spec m hm
  have hp := X9_next_prime m hm
  refine ⟨hp, ?_, ?_⟩
  · intro hd
    have hg := (X3_coprime _ _ hp.pos).1 ha.2
    have hv : nextGenerator m hm ∣ Nat.gcd (nextGenerator m hm) m :=
      Nat.dvd_gcd (dvd_refl _) hd
    rw [hg] at hv
    have he := Nat.dvd_one.mp hv
    have hh := hp.one_lt
    omega
  · intro q hq hnd
    have hd := Nat.gcd_dvd_left q m
    rcases (Nat.dvd_prime hq).mp hd with he | he
    · exact X9_next_min m hm q ⟨hq.one_lt, (X3_coprime q m hq.pos).2 he⟩
    · exfalso
      apply hnd
      rw [← he]
      exact Nat.gcd_dvd_right q m

-- X.10 and X.11: exact bounds, periodicity and residue transport.
theorem X10_period (m x : ℕ) :
    Y_count m (m+x) = Y_count m m + Y_count m x :=
  Y_count_period m x

theorem X10_bound (m x : ℕ) (hm : 0 < m) :
    |Y_res (m : ℤ) (Y_count m m) (x : ℤ) (Y_count m x)| ≤
      Y_count m m * ((m : ℤ)-Y_count m m) :=
  Y_global_bound m x hm

theorem X11_transport (m c p x q t s u : ℤ) (hx : x = p*q+t) :
    Y_res (m*p) ((p-1)*c) x (s-u) =
      p*Y_res m c x s-p*Y_res m c q u+c*t :=
  Y_res_step m c p x q t s u hx

-- X.12: the universal output is defined using the root, not a prime test.
def rootBit (a m : ℕ) : ℤ :=
  if Nat.gcd (rootN a) (rootN m) = 2 then 1 else 0

def rootPrimeBit (a : ℕ) : ℤ :=
  if 1 < a then rootBit a (a-1).factorial else 0

def rootHorizonBit (h a : ℕ) : ℤ :=
  if a ≤ h then rootPrimeBit a else if 1 < a then rootBit a h.factorial else 0

theorem rootBit_eq (a m : ℕ) : rootBit a m = Y_bit a m := by
  simp [rootBit, Y_bit, rootN_eq]

theorem rootHorizon_eq (h a : ℕ) : rootHorizonBit h a = Y_horizonBit h a := by
  simp [rootHorizonBit, rootPrimeBit, Y_horizonBit, Y_primeBit, rootBit_eq]

theorem X12_root_exact (X a : ℕ) (ha : a ≤ X) :
    rootHorizonBit (Nat.sqrt X) a = if Nat.Prime a then 1 else 0 := by
  rw [rootHorizon_eq]
  exact (Y_main_all X).1 a ha

theorem X12_root_count (X : ℕ) :
    (∑ a ∈ Finset.range X, rootHorizonBit (Nat.sqrt X) (a+1)) =
      Y_primeCount X := by
  simp only [rootHorizon_eq]
  exact (Y_main_all X).2.1


end TASA.AppendixY.BridgeX


end


-- SOURCE ag/TASA/AppendixYCarrier.lean

section



namespace TASA.AppendixY.Carrier

-- X.2: the orientation scalar is an exact observable, not a state code.
theorem orbit_det (n : ℕ) :
    (orbit n).1*(orbit (n+1)).2 -
      (orbit n).2*(orbit (n+1)).1 = (-1 : ℤ)^n := by
  calc
    _ = Q (orbit n) := by
      simpa only [orbit] using G_det_form (orbit n).1 (orbit n).2
    _ = _ := orbit_invariant n

theorem scalar_orbit_collision :
    Q (orbit 2) = Q (orbit 4) ∧ orbit 2 ≠ orbit 4 := by decide

theorem no_scalar_time_decoder :
    ¬ ∃ d : ℤ → ℕ, ∀ n : ℕ, d (Q (orbit n)) = n := by
  rintro ⟨d,hd⟩
  have h2 := hd 2
  have h4 := hd 4
  rw [scalar_orbit_collision.1] at h2
  omega

theorem no_scalar_state_decoder :
    ¬ ∃ d : ℤ → ℤ × ℤ, ∀ n : ℕ, d (Q (orbit n)) = orbit n := by
  rintro ⟨d,hd⟩
  have h := hd 2
  rw [scalar_orbit_collision.1, hd 4] at h
  exact scalar_orbit_collision.2 h.symm

-- The lost state matters for the actual update, not just for identity.
theorem no_scalar_next_coordinate :
    ¬ ∃ d : ℤ → ℤ, ∀ v : ℤ × ℤ, d (Q v) = (T v).1 := by
  rintro ⟨d,hd⟩
  have h1 := hd (3,2)
  have h2 := hd (17,12)
  norm_num [Q,T] at h1 h2
  omega

-- A linear scalar projection of a two-component state has a nontrivial fibre.
-- In particular, changing the coefficient field to Q or R does not fix it.
theorem linear_scalar_not_injective {F : Type*} [Field F] (a b : F) :
    ¬ Function.Injective (fun v : F × F => a*v.1+b*v.2) := by
  intro hi
  by_cases ha : a = 0
  · have he : ((1,0) : F × F) = (0,0) :=
      hi (by simp [ha])
    have hf := congrArg Prod.fst he
    exact one_ne_zero hf
  · have he : (b,-a) = ((0,0) : F × F) :=
      hi (by dsimp; ring)
    have hf := congrArg Prod.snd he
    exact ha (by simpa using hf)

-- X.2.1: adjacent rational addresses have a unit cross determinant.
-- Denominators grow without bound in the original integer carrier.
theorem denominator_growth (n : ℕ) : (n : ℤ) ≤ (orbit n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := G_orbit_growth n
    omega

theorem rational_gap (n : ℕ) (hn : 0 < n) :
    ((orbit n).1 : ℚ)/((orbit n).2 : ℚ) -
      ((orbit (n+1)).1 : ℚ)/((orbit (n+1)).2 : ℚ) =
      ((-1 : ℚ)^n) / (((orbit n).2 : ℚ)*((orbit (n+1)).2 : ℚ)) := by
  have hy : 0 < (orbit n).2 := by
    have hg := denominator_growth n
    omega
  have hz : 0 < (orbit (n+1)).2 := lt_trans hy (G_orbit_growth n)
  have hyq : (0:ℚ) < ((orbit n).2 : ℚ) := by exact_mod_cast hy
  have hzq : (0:ℚ) < ((orbit (n+1)).2 : ℚ) := by exact_mod_cast hz
  have hd : ((orbit n).1 : ℚ)*((orbit (n+1)).2 : ℚ) -
      ((orbit n).2 : ℚ)*((orbit (n+1)).1 : ℚ) = (-1 : ℚ)^n := by
    exact_mod_cast orbit_det n
  field_simp [ne_of_gt hyq, ne_of_gt hzq]
  linarith only [hd]

-- An additional spatial coordinate is a faithful optional embedding.
def embed3 (v : ℤ × ℤ) : ℤ × ℤ × ℤ := (v.1,v.2,0)
def project2 (v : ℤ × ℤ × ℤ) : ℤ × ℤ := (v.1,v.2.1)
def step3 (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.1+2*v.2.1,v.1+v.2.1,v.2.2)

theorem embedding_retract (v : ℤ × ℤ) : project2 (embed3 v) = v := by
  cases v
  rfl

theorem embedding_injective : Function.Injective embed3 := by
  intro a b h
  simpa only [embedding_retract] using congrArg project2 h

theorem embedding_intertwines (v : ℤ × ℤ) :
    step3 (embed3 v) = embed3 (T v) := by rfl

-- The entire requested finite prime word is computed on the root carrier.
theorem native_carrier_output (X : ℕ) :
    ∀ a : ℕ, a ≤ X →
      BridgeX.rootHorizonBit (Nat.sqrt X) a =
        if Nat.Prime a then 1 else 0 :=
  fun a ha => BridgeX.X12_root_exact X a ha


end TASA.AppendixY.Carrier


end


-- SOURCE ag/TASA/AppendixYZoom.lean

section



open scoped BigOperators

namespace TASA.AppendixY.Zoom

-- X.7.4: pointwise split, derived from the native Pell closure test.
theorem coprime_product (a m p : ℕ) :
    Nat.Coprime a (m*p) ↔ Nat.Coprime a m ∧ Nat.Coprime a p := by
  constructor
  · intro h
    constructor
    · exact h.coprime_dvd_right (dvd_mul_right m p)
    · exact h.coprime_dvd_right (dvd_mul_left p m)
  · rintro ⟨hm,hp⟩
    by_contra hn
    obtain ⟨q,hq,ha,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    rcases (hq.dvd_mul.mp hd) with hd | hd
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,ha,hd⟩) hm
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,ha,hd⟩) hp

theorem bit_split (a m p : ℕ) (ha : 0 < a) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    Y_bit a (m*p) = Y_bit a m -
      (if p ∣ a then Y_bit (a/p) m else 0) := by
  by_cases hd : p ∣ a
  · have he := Nat.div_mul_cancel hd
    have hq : 0 < a/p := Nat.pos_of_ne_zero (fun hz => by
      have hh : a = 0 := by
        calc
          a = a/p*p := he.symm
          _ = 0 := by rw [hz,zero_mul]
      exact (Nat.ne_of_gt ha) hh)
    have hnot : ¬ Nat.Coprime a p := by
      intro h
      exact (hp.dvd_iff_not_coprime.mp hd) h.symm
    have hnot' : ¬ Nat.Coprime a (m*p) :=
      fun h => hnot ((coprime_product a m p).mp h).2
    have hh : Nat.Coprime a m ↔ Nat.Coprime (a/p) m := by
      constructor
      · intro h
        exact h.coprime_dvd_left ⟨p,he.symm⟩
      · intro h
        have h' := (coprime_product m (a/p) p).mpr ⟨h.symm,hc.symm⟩
        rw [he] at h'
        exact h'.symm
    rw [Y_bit_native a (m*p) ha, Y_bit_native a m ha,
      Y_bit_native (a/p) m hq, if_pos hd]
    change (if Nat.Coprime a (m*p) then (1:ℤ) else 0) =
      (if Nat.Coprime a m then 1 else 0) -
      (if Nat.Coprime (a/p) m then 1 else 0)
    by_cases h : Nat.Coprime a m
    · simp only [if_neg hnot', if_pos h, if_pos (hh.mp h), sub_self]
    · have hq' : ¬ Nat.Coprime (a/p) m := fun h' => h (hh.mpr h')
      simp only [if_neg hnot', if_neg h, if_neg hq', sub_zero]
  · have hcp : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hd).symm
    rw [Y_bit_native a (m*p) ha, Y_bit_native a m ha, if_neg hd]
    change (if Nat.Coprime a (m*p) then (1:ℤ) else 0) =
      (if Nat.Coprime a m then 1 else 0)-0
    by_cases h : Nat.Coprime a m
    · have h' := (coprime_product a m p).mpr ⟨h,hcp⟩
      simp only [if_pos h', if_pos h, sub_zero]
    · have h' : ¬ Nat.Coprime a (m*p) :=
        fun h' => h ((coprime_product a m p).mp h').1
      simp only [if_neg h', if_neg h, sub_zero]

theorem count_succ (m x : ℕ) :
    Y_count m (x+1) = Y_count m x + Y_bit (x+1) m := by
  unfold Y_count
  rw [Finset.sum_range_succ]

-- X.11 equation 37: actual prefix recurrence, not an assumed count update.
theorem count_split (m p X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    Y_count (m*p) X = Y_count m X - Y_count m (X/p) := by
  induction X with
  | zero => simp [Y_count]
  | succ x ih =>
    rw [count_succ, ih, bit_split (x+1) m p (by omega) hp hc,
      count_succ m x]
    by_cases hd : p ∣ x+1
    · simp only [if_pos hd, Nat.succ_div_of_dvd hd, count_succ]
      ring
    · rw [if_neg hd, Nat.succ_div_of_not_dvd hd]
      ring

-- The eliminated prefix is exactly the previous state at the smaller horizon.
theorem internal_reference (m p X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    Y_count m X - Y_count (m*p) X = Y_count m (X/p) := by
  rw [count_split m p X hp hc]
  ring

theorem internal_reference_bound (m p X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    0 ≤ Y_count m X - Y_count (m*p) X ∧
      Y_count m X - Y_count (m*p) X ≤ (X/p : ℕ) := by
  rw [internal_reference m p X hp hc]
  exact Y_count_bounds m (X/p)

-- Telescope actual successive states with no external reference.
theorem history_balance (m : ℕ → ℕ) (X J : ℕ) :
    Y_count (m 0) X = Y_count (m J) X +
      ∑ j ∈ Finset.range J, (Y_count (m j) X - Y_count (m (j+1)) X) := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih]

theorem history_split (m p : ℕ → ℕ) (X J : ℕ)
    (hstep : ∀ j, m (j+1) = m j * p j)
    (hp : ∀ j, Nat.Prime (p j))
    (hc : ∀ j, Nat.Coprime (p j) (m j)) :
    Y_count (m 0) X = Y_count (m J) X +
      ∑ j ∈ Finset.range J, Y_count (m j) (X/p j) := by
  rw [history_balance m X J]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hstep j, internal_reference (m j) (p j) X (hp j) (hc j)]


end TASA.AppendixY.Zoom


end


-- SOURCE ag/TASA/AppendixYSpectrum.lean

section


namespace TASA.AppendixY.Spectrum
-- The two layers are labelled by their actual Pell bits.
def layerBit (b : Bool) : ℤ := Y_bit 7 (if b then 210 else 30)
theorem layer_bits : layerBit false = 1 ∧ layerBit true = 0 := by
  exact Y_concrete_split

-- Exact arithmetic side of X.10.3.  This is the actual coefficient split.
theorem layer_coefficient_split (a : ℕ) (ha : 0 < a) :
    Y_bit a 210 = Y_bit a 30 -
      (if 7 ∣ a then Y_bit (a/7) 30 else 0) := by
  exact Zoom.bit_split a 30 7 ha (by decide) (by decide)
end TASA.AppendixY.Spectrum


end


-- SOURCE ag/TASA/AppendixYReference.lean

section



open scoped BigOperators

namespace TASA.AppendixY.Reference

-- Actual full periods, not independent capacity parameters.
def capacity (m : ℕ) : ℤ := Y_count m m

def residue (m X : ℕ) : ℤ :=
  Y_res (m : ℤ) (capacity m) (X : ℤ) (Y_count m X)

attribute [-instance] Int.instNormedCommRing in
theorem count_blocks (m k : ℕ) :
    Y_count m (m*k) = (k : ℤ)*capacity m := by
  induction k with
  | zero => simp [Y_count]
  | succ k ih =>
    rw [show m*(k+1)=m+m*k by ring, Y_count_period, ih]
    simp only [Nat.cast_succ, capacity]
    ring

-- X.10 (32), derived from X.11 (37) and the periodic count.
theorem capacity_zoom (m p : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    capacity (m*p) = ((p : ℤ)-1)*capacity m := by
  unfold capacity
  rw [Zoom.count_split m p (m*p) hp hc, Nat.mul_div_cancel m hp.pos,
    count_blocks]
  unfold capacity
  ring

-- X.11 (39) over the actual count and capacity definitions.
attribute [-instance] Int.instNormedCommRing in
theorem residue_zoom (m p X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    residue (m*p) X =
      (p : ℤ)*(residue m X-residue m (X/p)) +
      capacity m * ((X%p : ℕ) : ℤ) := by
  have hx : (X : ℤ) = (p : ℤ)*((X/p : ℕ) : ℤ) + ((X%p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod X p).symm
  unfold residue
  rw [capacity_zoom m p hp hc, Zoom.count_split m p X hp hc, Nat.cast_mul]
  have h := Y_res_step (m : ℤ) (capacity m) (p : ℤ) (X : ℤ)
    ((X/p : ℕ) : ℤ) ((X%p : ℕ) : ℤ) (Y_count m X)
    (Y_count m (X/p)) hx
  linarith only [h, show (p : ℤ) * (Y_res (m : ℤ) (capacity m) (X : ℤ) (Y_count m X) -
    Y_res (m : ℤ) (capacity m) ((X/p : ℕ) : ℤ) (Y_count m (X/p))) =
    (p : ℤ)*Y_res (m : ℤ) (capacity m) (X : ℤ) (Y_count m X) -
    (p : ℤ)*Y_res (m : ℤ) (capacity m) ((X/p : ℕ) : ℤ) (Y_count m (X/p)) by ring]

-- An exact interval relation with no real division.
theorem interval_balance (m A B : ℕ) :
    (m : ℤ)*(Y_count m B-Y_count m A) =
      capacity m*((B : ℤ)-(A : ℤ)) + residue m B-residue m A := by
  unfold residue Y_res
  ring

theorem residue_recover_bit (m X : ℕ) :
    residue m (X+1)-residue m X+capacity m =
      (m : ℤ)*Y_bit (X+1) m := by
  unfold residue
  rw [Zoom.count_succ m X, Nat.cast_add, Nat.cast_one]
  exact Y_res_decode (m : ℤ) (capacity m) (X : ℤ)
    (Y_count m X) (Y_bit (X+1) m)

theorem residue_bound (m X : ℕ) (hm : 0 < m) :
    |residue m X| ≤ capacity m*((m : ℤ)-capacity m) :=
  Y_global_bound m X hm

-- Prefix differences are bounded by the number of newly exposed addresses.
theorem prefix_difference (m a b : ℕ) (hab : a ≤ b) :
    Y_count m b-Y_count m a ≤ (b : ℤ)-(a : ℤ) := by
  have he : a+(b-a)=b := by omega
  have hs : Y_count m b = Y_count m a +
      ∑ i ∈ Finset.range (b-a), Y_bit (a+i+1) m := by
    calc
      Y_count m b = Y_count m (a+(b-a)) := congrArg (Y_count m) he.symm
      _ = _ := by unfold Y_count; rw [Finset.sum_range_add]
  have hb : (∑ i ∈ Finset.range (b-a), Y_bit (a+i+1) m) ≤ ((b-a : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (b-a), (1 : ℤ) :=
        Finset.sum_le_sum fun i _ => (Y_bit_bounds (a+i+1) m).2
      _ = _ := by simp
  rw [Nat.cast_sub hab] at hb
  linarith only [hs,hb]

theorem next_coprime (m : ℕ) (hm : 0 < m) :
    Nat.Coprime (BridgeX.nextGenerator m hm) m := by
  have h := BridgeX.X9_next_spec m hm
  exact (BridgeX.X3_coprime _ _ (by have := h.1; omega)).mp h.2

theorem earlier_excluded (m : ℕ) (hm : 0 < m) (a : ℕ)
    (ha : 1 < a) (hlt : a < BridgeX.nextGenerator m hm) :
    ¬ Nat.Coprime a m := by
  intro hc
  have hv : BridgeX.admissible m a :=
    ⟨ha,(BridgeX.X3_coprime a m (by omega)).mpr hc⟩
  have hb := BridgeX.X9_next_min m hm a hv
  omega

theorem bit_one (m : ℕ) : Y_bit 1 m = 1 := by
  simp [Y_bit_native 1 m (by decide)]

theorem bit_of_coprime (a m : ℕ) (ha : 0 < a) (h : Nat.Coprime a m) :
    Y_bit a m = 1 := by
  rw [Y_bit_native a m ha]
  exact if_pos h

theorem bit_of_not_coprime (a m : ℕ) (ha : 0 < a) (h : ¬ Nat.Coprime a m) :
    Y_bit a m = 0 := by
  rw [Y_bit_native a m ha]
  exact if_neg h

theorem before_generator_count (m : ℕ) (hm : 0 < m) (x : ℕ)
    (hx : 0 < x) (hlt : x < BridgeX.nextGenerator m hm) :
    Y_count m x = 1 := by
  induction x with
  | zero => omega
  | succ n ih =>
    rw [Zoom.count_succ]
    by_cases hz : n = 0
    · subst n
      simp [Y_count, bit_one]
    · have hprev := ih (by omega) (by omega)
      have hbit := bit_of_not_coprime (n+1) m (by omega)
        (earlier_excluded m hm (n+1) (by omega) hlt)
      rw [hprev,hbit]
      ring

theorem at_generator_count (m : ℕ) (hm : 0 < m) :
    Y_count m (BridgeX.nextGenerator m hm) = 2 := by
  let p := BridgeX.nextGenerator m hm
  have hp : 1 < p := (BridgeX.X9_next_spec m hm).1
  have hprev := before_generator_count m hm (p-1) (by omega) (by omega)
  have he : p-1+1=p := by omega
  have hs := Zoom.count_succ m (p-1)
  rw [he,hprev,bit_of_coprime p m (by omega) (next_coprime m hm)] at hs
  exact hs

-- Once the new prime is retained in the found-prime ledger, the correction
-- is bounded by the previous layer's prefix beyond that prime.
theorem next_corrected_bound (m : ℕ) (hm : 0 < m) (X : ℕ)
    (hX : BridgeX.nextGenerator m hm * BridgeX.nextGenerator m hm ≤ X) :
    let p := BridgeX.nextGenerator m hm
    0 ≤ Y_count m X - Y_count (m*p) X - 1 ∧
      Y_count m X - Y_count (m*p) X - 1 ≤ ((X/p : ℕ) : ℤ)-(p : ℤ)+1 := by
  let p := BridgeX.nextGenerator m hm
  change 0 ≤ Y_count m X - Y_count (m*p) X - 1 ∧
    Y_count m X - Y_count (m*p) X - 1 ≤ ((X/p : ℕ) : ℤ)-(p : ℤ)+1
  have hp := BridgeX.X9_next_prime m hm
  have hc := next_coprime m hm
  have hq : p ≤ X/p := (Nat.le_div_iff_mul_le hp.pos).mpr hX
  have hcount : Y_count m p = 2 := at_generator_count m hm
  have hlo := Y_count_mono m p (X/p) hq
  have hhi := prefix_difference m p (X/p) hq
  rw [Zoom.internal_reference m p X hp hc]
  constructor <;> linarith only [hcount,hlo,hhi]

-- X.8.5: exact cancellation when crossing the square of the next generator.
theorem square_boundary (m : ℕ) (hm : 0 < m) :
    let p := BridgeX.nextGenerator m hm
    Y_count (m*p) (p*p)+1 = Y_count m (p*p-1) := by
  let p := BridgeX.nextGenerator m hm
  change Y_count (m*p) (p*p)+1 = Y_count m (p*p-1)
  have hp : Nat.Prime p := BridgeX.X9_next_prime m hm
  have hc : Nat.Coprime p m := next_coprime m hm
  have hpp : 0 < p*p := Nat.mul_pos hp.pos hp.pos
  have hc2 : Nat.Coprime (p*p) m :=
    ((Zoom.coprime_product m p p).mpr ⟨hc.symm,hc.symm⟩).symm
  have hb := bit_of_coprime (p*p) m hpp hc2
  have he : p*p-1+1=p*p := by omega
  have hs := Zoom.count_succ m (p*p-1)
  rw [he,hb] at hs
  have hcount : Y_count m p = 2 := at_generator_count m hm
  rw [Zoom.count_split m p (p*p) hp hc, Nat.mul_div_cancel p hp.pos]
  linarith only [hs,hcount]


end TASA.AppendixY.Reference


end


-- SOURCE ag/TASA/AppendixYOperations.lean

section


open scoped BigOperators

namespace TASA.AppendixY.Operations

noncomputable section

-- X.13: an actual formal series and its inverse coefficient readout.
def wordSeries (b : ℕ → ℤ) : PowerSeries ℤ := PowerSeries.mk b

def readWord (F : PowerSeries ℤ) (n : ℕ) : ℤ := PowerSeries.coeff ℤ n F

theorem read_word (b : ℕ → ℤ) : readWord (wordSeries b) = b := by
  funext n
  exact PowerSeries.coeff_mk n b

theorem word_injective : Function.Injective wordSeries := by
  intro b c h
  have he := congrArg readWord h
  simpa only [read_word] using he

def prefixSeries (m : ℕ) (b : ℕ → ℤ) : PowerSeries ℤ :=
  wordSeries (fun n => if n ≤ m then b n else 0)

-- Equation (46), in the actual ring of formal power series over Z.
theorem finite_period_numerator (m : ℕ) (_hm : 0 < m) (b : ℕ → ℤ)
    (h0 : b 0 = 0) (hper : ∀ a : ℕ, 0 < a → b (a+m) = b a) :
    (1-(PowerSeries.X : PowerSeries ℤ)^m)*wordSeries b = prefixSeries m b := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [prefixSeries, wordSeries, PowerSeries.coeff_mk]
  by_cases hn : n ≤ m
  · by_cases hmn : m ≤ n
    · have he : n=m := by omega
      subst n
      simp [h0]
    · simp [hn,hmn]
  · have hmn : m ≤ n := by omega
    have ha : 0 < n-m := by omega
    have he : n-m+m=n := by omega
    have hb := hper (n-m) ha
    rw [he] at hb
    simp [hn,hmn,hb]

def nativeWord (m n : ℕ) : ℤ := if n=0 then 0 else Y_bit n m

def nativeSeries (m : ℕ) : PowerSeries ℤ := wordSeries (nativeWord m)

theorem native_period_numerator (m : ℕ) (hm : 0 < m) :
    (1-(PowerSeries.X : PowerSeries ℤ)^m)*nativeSeries m =
      prefixSeries m (nativeWord m) := by
  apply finite_period_numerator m hm (nativeWord m)
  · simp [nativeWord]
  · intro a ha
    have hna : a ≠ 0 := by omega
    have hnam : a+m ≠ 0 := by omega
    simp only [nativeWord, if_neg hna, if_neg hnam]
    exact Y_bit_shift a m ha

-- X.14: substitution at z^p in coefficient coordinates.
def dilate (p : ℕ) (F : PowerSeries ℤ) : PowerSeries ℤ :=
  wordSeries (fun n => if p ∣ n then readWord F (n/p) else 0)

theorem formal_zoom (m p : ℕ) (hp : Nat.Prime p) (hc : Nat.Coprime p m) :
    nativeSeries (m*p) = nativeSeries m - dilate p (nativeSeries m) := by
  apply PowerSeries.ext
  intro n
  rw [map_sub]
  simp only [nativeSeries, dilate, readWord, wordSeries, PowerSeries.coeff_mk]
  by_cases hn : n=0
  · subst n
    simp [nativeWord]
  · have ha : 0 < n := Nat.pos_of_ne_zero hn
    simp only [nativeWord, if_neg hn]
    by_cases hd : p ∣ n
    · have hdiv : n/p ≠ 0 := by
        intro hz
        have he := Nat.div_mul_cancel hd
        rw [hz,zero_mul] at he
        exact hn he.symm
      simpa only [if_pos hd, if_neg hdiv] using Zoom.bit_split n m p ha hp hc
    · simpa only [if_neg hd] using Zoom.bit_split n m p ha hp hc

-- X.9.4: both orders of the prime split give the same entire series.
theorem formal_zoom_commutes (m p q : ℕ) :
    nativeSeries ((m*p)*q) = nativeSeries ((m*q)*p) := by
  rw [show (m*p)*q=(m*q)*p by ac_rfl]

-- X.9.5: cumulative counts are inverted by one coefficient difference.
theorem count_series_difference (m : ℕ) :
    (1-(PowerSeries.X : PowerSeries ℤ))*wordSeries (Y_count m) =
      nativeSeries m := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, ← pow_one (PowerSeries.X : PowerSeries ℤ),
    PowerSeries.coeff_X_pow_mul']
  simp only [wordSeries, nativeSeries, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [Y_count,nativeWord]
  | succ k =>
    have h : ¬ k+1=0 := by omega
    have hs := Zoom.count_succ m k
    simp only [nativeWord, if_neg h, show 1 ≤ k+1 by omega, if_true,
      show k+1-1=k by omega]
    linarith only [hs]

-- General weighted readout: the horizon can be any exact integer root.
theorem weighted_horizon_readout (r : ℕ → ℕ) (K : ℕ) :
    (∑ k ∈ Finset.range K,
      (Y_horizonCount (Nat.sqrt (r k)) (r k) : ℚ)/(k+1)) =
    ∑ k ∈ Finset.range K, (Y_primeCount (r k) : ℚ)/(k+1) := by
  apply Finset.sum_congr rfl
  intro k _
  rw [(Y_main_all (r k)).2.1]

-- A list of distinct prime generators, stated as local admissibility.
def validLayers : List ℕ → Prop
  | [] => True
  | p :: ps => Nat.Prime p ∧ Nat.Coprime p ps.prod ∧ validLayers ps

end
end TASA.AppendixY.Operations


end


-- SOURCE ag/TASA/AppendixYFinal.lean

section



open scoped BigOperators

namespace TASA.AppendixY.Final

noncomputable section

-- The chain starts at the unit register and uses the least native admissible
-- address. No sequence of primes or analytic observations is supplied.
def state : ℕ → {m : ℕ // 0 < m}
  | 0 => ⟨1, by decide⟩
  | j+1 =>
    let m := state j
    let p := BridgeX.nextGenerator m.val m.property
    ⟨m.val*p, Nat.mul_pos m.property (BridgeX.X9_next_prime m.val m.property).pos⟩

def modulus (j : ℕ) : ℕ := (state j).val
def generator (j : ℕ) : ℕ :=
  BridgeX.nextGenerator (state j).val (state j).property

theorem modulus_zero : modulus 0 = 1 := rfl

theorem modulus_pos (j : ℕ) : 0 < modulus j := (state j).property

theorem modulus_step (j : ℕ) : modulus (j+1) = modulus j * generator j := rfl

theorem generator_prime (j : ℕ) : Nat.Prime (generator j) :=
  BridgeX.X9_next_prime (state j).val (state j).property

theorem generator_coprime (j : ℕ) : Nat.Coprime (generator j) (modulus j) :=
  Reference.next_coprime (state j).val (state j).property

theorem generator_least (j q : ℕ) (hq : Nat.Prime q) (hnd : ¬ q ∣ modulus j) :
    generator j ≤ q :=
  (BridgeX.X9_next_least_missing_prime (state j).val (state j).property).2.2 q hq hnd

theorem generator_missing (j : ℕ) : ¬ generator j ∣ modulus j :=
  (BridgeX.X9_next_least_missing_prime (state j).val (state j).property).2.1

theorem generator_growth (j : ℕ) : generator j < generator (j+1) := by
  have hn := generator_missing (j+1)
  have hnd : ¬ generator (j+1) ∣ modulus j := by
    intro hd
    apply hn
    rw [modulus_step]
    exact dvd_trans hd (dvd_mul_right _ _)
  have hle := generator_least j (generator (j+1)) (generator_prime (j+1)) hnd
  have hne : generator j ≠ generator (j+1) := by
    intro he
    apply hn
    rw [modulus_step, ← he]
    exact dvd_mul_left _ _
  omega

theorem generator_strict : StrictMono generator :=
  strictMono_nat_of_lt_succ generator_growth

theorem generator_lower (j : ℕ) : j+2 ≤ generator j := by
  induction j with
  | zero => have h := (generator_prime 0).one_lt; omega
  | succ j ih => have h := generator_growth j; omega

-- X.9 completeness: every prime is contained after finitely many native steps.
theorem prime_eventually_included (q : ℕ) (hq : Nat.Prime q) :
    q ∣ modulus q := by
  by_contra hn
  have hl := generator_least q q hq hn
  have hg := generator_lower q
  omega

theorem prime_divisor_origin (q j : ℕ) (hq : Nat.Prime q)
    (hd : q ∣ modulus j) : ∃ k < j, generator k = q := by
  induction j with
  | zero =>
    rw [modulus_zero] at hd
    have he := Nat.dvd_one.mp hd
    have hh := hq.one_lt
    omega
  | succ j ih =>
    rw [modulus_step] at hd
    rcases (hq.dvd_mul.mp hd) with hd | hd
    · obtain ⟨k,hk,he⟩ := ih hd
      exact ⟨k,by omega,he⟩
    · rcases (Nat.dvd_prime (generator_prime j)).mp hd with he | he
      · have hh := hq.one_lt
        omega
      · exact ⟨j,by omega,he.symm⟩

theorem generator_complete (q : ℕ) :
    Nat.Prime q ↔ ∃ j, generator j = q := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := prime_divisor_origin q q h (prime_eventually_included q h)
    exact ⟨j,hj⟩
  · rintro ⟨j,rfl⟩
    exact generator_prime j

theorem generator_unique (q : ℕ) (hq : Nat.Prime q) :
    ∃! j, generator j = q := by
  obtain ⟨j,hj⟩ := (generator_complete q).mp hq
  exact ⟨j,hj,fun k hk => generator_strict.injective (hk.trans hj.symm)⟩

theorem unit_count (X : ℕ) : Y_count 1 X = (X : ℤ) := by
  induction X with
  | zero => simp [Y_count]
  | succ x ih =>
    rw [Zoom.count_succ, ih, Y_bit_native (x+1) 1 (by omega)]
    simp

theorem native_history (X J : ℕ) :
    (X : ℤ) = Y_count (modulus J) X +
      ∑ j ∈ Finset.range J, Y_count (modulus j) (X/generator j) := by
  have h := Zoom.history_split modulus generator X J modulus_step generator_prime generator_coprime
  simpa only [modulus_zero, unit_count] using h

theorem native_residue_transport (j X : ℕ) :
    Reference.residue (modulus (j+1)) X =
      (generator j : ℤ) *
        (Reference.residue (modulus j) X -
         Reference.residue (modulus j) (X/generator j)) +
      Reference.capacity (modulus j) * ((X%generator j : ℕ) : ℤ) := by
  rw [modulus_step]
  exact Reference.residue_zoom (modulus j) (generator j) X
    (generator_prime j) (generator_coprime j)

-- The retained prime offsets the one-unit loss at its square.
theorem native_square_boundary (j : ℕ) :
    Y_count (modulus (j+1)) (generator j * generator j)+1 =
      Y_count (modulus j) (generator j * generator j-1) := by
  rw [modulus_step]
  exact Reference.square_boundary (state j).val (state j).property

-- Exact native output for every finite horizon. The input is only X.
def nativeCount (X : ℕ) : ℤ :=
  ∑ a ∈ Finset.range X, BridgeX.rootHorizonBit (Nat.sqrt X) (a+1)

theorem native_count_exact (X : ℕ) : nativeCount X = Y_primeCount X :=
  BridgeX.X12_root_count X

theorem native_output_exact (X : ℕ) :
    Y_spec X (BridgeX.rootHorizonBit (Nat.sqrt X)) :=
  fun a ha => BridgeX.X12_root_exact X a ha

-- Select the first layer whose next generator exceeds the horizon cutoff.
theorem cutoff_exists (h : ℕ) : ∃ j, h < generator j :=
  ⟨h,by have hg := generator_lower h; omega⟩

def horizonLayer (h : ℕ) : ℕ := Nat.find (cutoff_exists h)

theorem cutoff_next (h : ℕ) : h < generator (horizonLayer h) :=
  Nat.find_spec (cutoff_exists h)

theorem cutoff_previous (h k : ℕ) (hk : k < horizonLayer h) :
    generator k ≤ h := by
  by_contra hn
  have he : h < generator k := by omega
  have hmin : horizonLayer h ≤ k := Nat.find_min' (cutoff_exists h) he
  omega

-- The generated layer contains exactly the prime support of the cutoff.
theorem cutoff_prime_support (h q : ℕ) (hq : Nat.Prime q) :
    q ∣ modulus (horizonLayer h) ↔ q ≤ h := by
  constructor
  · intro hd
    obtain ⟨k,hk,he⟩ := prime_divisor_origin q (horizonLayer h) hq hd
    rw [← he]
    exact cutoff_previous h k hk
  · intro hl
    by_contra hn
    have hg := generator_least (horizonLayer h) q hq hn
    have hc := cutoff_next h
    omega

theorem cutoff_coprime (h a : ℕ) :
    Nat.Coprime a (modulus (horizonLayer h)) ↔ Nat.Coprime a h.factorial := by
  constructor
  · intro hc
    by_contra hn
    obtain ⟨q,hq,ha,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hm := (cutoff_prime_support h q hq).mpr (hq.dvd_factorial.mp hd)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,ha,hm⟩) hc
  · intro hc
    by_contra hn
    obtain ⟨q,hq,ha,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hm := hq.dvd_factorial.mpr ((cutoff_prime_support h q hq).mp hd)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,ha,hm⟩) hc

theorem cutoff_bit (h a : ℕ) (ha : 0 < a) :
    Y_bit a (modulus (horizonLayer h)) = Y_bit a h.factorial := by
  rw [Y_bit_native a _ ha, Y_bit_native a _ ha]
  change (if Nat.Coprime a (modulus (horizonLayer h)) then (1:ℤ) else 0) =
    (if Nat.Coprime a h.factorial then 1 else 0)
  by_cases hc : Nat.Coprime a (modulus (horizonLayer h))
  · simp only [if_pos hc, if_pos ((cutoff_coprime h a).mp hc)]
  · have hn : ¬ Nat.Coprime a h.factorial := fun h' => hc ((cutoff_coprime h a).mpr h')
    simp only [if_neg hc, if_neg hn]

-- Literal X.12 count from the generated layer, not merely a parallel algorithm.
theorem native_layer_count (h X : ℕ) (hh : 0 < h) (hle : h ≤ X)
    (hhor : X < (h+1)^2) :
    Y_primeCount X = Y_primeCount h - 1 + Y_count (modulus (horizonLayer h)) X := by
  let m := modulus (horizonLayer h)
  have he : h+(X-h)=X := by omega
  have hs : Y_horizonCount h X =
      Y_primeCount h + ∑ a ∈ Finset.range (X-h), Y_bit (h+a+1) m := by
    calc
      Y_horizonCount h X = Y_horizonCount h (h+(X-h)) := congrArg (Y_horizonCount h) he.symm
      _ = _ := by
        unfold Y_horizonCount Y_primeCount
        rw [Finset.sum_range_add]
        congr 1
        · apply Finset.sum_congr rfl
          intro a ha
          have ht := Finset.mem_range.mp ha
          simp [Y_horizonBit, show a+1 ≤ h by omega, Y_primeBit_correct]
        · apply Finset.sum_congr rfl
          intro a _
          have ht : h < h+a+1 := by omega
          simp only [Y_horizonBit, if_neg (not_le.mpr ht), if_pos (show 1 < h+a+1 by omega)]
          exact (cutoff_bit h (h+a+1) (by omega)).symm
  have hsplit : Y_count m X = Y_count m h +
      ∑ a ∈ Finset.range (X-h), Y_bit (h+a+1) m := by
    calc
      Y_count m X = Y_count m (h+(X-h)) := congrArg (Y_count m) he.symm
      _ = _ := by unfold Y_count; rw [Finset.sum_range_add]
  have hone : Y_count m h = 1 :=
    Reference.before_generator_count m (modulus_pos (horizonLayer h)) h hh (cutoff_next h)
  rw [Y_count_primes h X hhor] at hs
  change Y_primeCount X = Y_primeCount h - 1 + Y_count m X
  linarith only [hs,hsplit,hone]

end
end TASA.AppendixY.Final


end


-- SOURCE ag/TASA/AppendixZ.lean

section



open scoped BigOperators

namespace TASA.AppendixZ
open TASA.AppendixY

noncomputable section

-- Z.1: transport on the certified native chain.
theorem capacity_step (j : ℕ) :
    Reference.capacity (Final.modulus (j+1)) =
      ((Final.generator j : ℤ)-1)*Reference.capacity (Final.modulus j) := by
  rw [Final.modulus_step]
  exact Reference.capacity_zoom _ _ (Final.generator_prime j) (Final.generator_coprime j)

theorem earlier_prime_present (j a : ℕ) (ha : Nat.Prime a)
    (hlt : a < Final.generator j) : a ∣ Final.modulus j := by
  by_contra hn
  have hh := Final.generator_least j a ha hn
  omega

theorem later_prime_coprime (j a : ℕ) (ha : Nat.Prime a)
    (hle : Final.generator j ≤ a) : Nat.Coprime a (Final.modulus j) := by
  apply ha.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨k,hk,he⟩ := Final.prime_divisor_origin a j ha hd
  have hh := Final.generator_strict hk
  omega

-- The corrected prediction retains already-generated primes and removes 0,1.
def prediction (j a : ℕ) : ℤ :=
  if a < Final.generator j then Y_primeBit a else Y_bit a (Final.modulus j)

theorem prediction_nonneg (j a : ℕ) : 0 ≤ prediction j a := by
  unfold prediction
  split
  · rw [Y_primeBit_correct]
    split <;> omega
  · exact (Y_bit_bounds a (Final.modulus j)).1

theorem prediction_prime (j a : ℕ) (ha : Nat.Prime a) : prediction j a = 1 := by
  unfold prediction
  split
  · simp [Y_primeBit_correct, ha]
  · exact Reference.bit_of_coprime a _ ha.pos
      (later_prime_coprime j a ha (by omega))

-- Z.8: exact finite horizon for the actual generated layer.
theorem horizon_bit_exact (j a : ℕ) (ha : Final.generator j ≤ a)
    (hh : a < Final.generator j * Final.generator j) :
    Y_bit a (Final.modulus j) = if Nat.Prime a then 1 else 0 := by
  have hg := (Final.generator_prime j).one_lt
  by_cases hp : Nat.Prime a
  · rw [if_pos hp]
    exact Reference.bit_of_coprime a _ hp.pos (later_prime_coprime j a hp ha)
  · rw [if_neg hp]
    apply Reference.bit_of_not_coprime a _ (by omega)
    intro hc
    have hprime := Nat.minFac_prime (by omega : a ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < a) hp
    have hlt : a.minFac < Final.generator j := by
      by_contra hn
      have hle : Final.generator j ≤ a.minFac := by omega
      have hm : Final.generator j * Final.generator j ≤ a.minFac * a.minFac :=
        Nat.mul_le_mul hle hle
      simp only [pow_two] at hs
      omega
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨a.minFac,hprime,Nat.minFac_dvd a,earlier_prime_present j a.minFac hprime hlt⟩) hc

theorem horizon_exact (j a : ℕ)
    (hh : a < Final.generator j * Final.generator j) :
    prediction j a = if Nat.Prime a then 1 else 0 := by
  unfold prediction
  split
  · exact Y_primeBit_correct a
  · exact horizon_bit_exact j a (by omega) hh

-- The first failure is not an estimate: the next generator's square survives.
theorem first_failure (j : ℕ) :
    prediction j (Final.generator j * Final.generator j) = 1 ∧
      ¬ Nat.Prime (Final.generator j * Final.generator j) := by
  let q := Final.generator j
  have hp : Nat.Prime q := Final.generator_prime j
  have hc : Nat.Coprime q (Final.modulus j) := Final.generator_coprime j
  have hq : q < q*q := by
    have h := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    simpa using h
  have hc2 : Nat.Coprime (q*q) (Final.modulus j) :=
    ((Zoom.coprime_product (Final.modulus j) q q).mpr ⟨hc.symm,hc.symm⟩).symm
  change prediction j (q*q) = 1 ∧ ¬ Nat.Prime (q*q)
  constructor
  · unfold prediction
    have hnot : ¬ q*q < Final.generator j := by
      change ¬ q*q < q
      omega
    rw [if_neg hnot]
    exact Reference.bit_of_coprime _ _ (Nat.mul_pos hp.pos hp.pos) hc2
  · intro hn
    rcases (Nat.dvd_prime hn).mp (dvd_mul_left q q) with h | h <;>
      have hh := hp.one_lt <;> omega

def CompleteThrough (j X : ℕ) : Prop :=
  ∀ a ≤ X, prediction j a = if Nat.Prime a then 1 else 0

-- Z.9: necessary and sufficient depth, not merely a sufficient estimate.
theorem complete_iff (j X : ℕ) :
    CompleteThrough j X ↔ X < Final.generator j * Final.generator j := by
  constructor
  · intro h
    by_contra hn
    have hbad := first_failure j
    have he := h (Final.generator j * Final.generator j) (by omega)
    rw [hbad.1, if_neg hbad.2] at he
    omega
  · intro h a ha
    exact horizon_exact j a (lt_of_le_of_lt ha h)

theorem minimal_horizon_layer (h X : ℕ) (hlo : h*h ≤ X)
    (hhi : X < (h+1)*(h+1)) :
    CompleteThrough (Final.horizonLayer h) X ∧
      ∀ j < Final.horizonLayer h, ¬ CompleteThrough j X := by
  constructor
  · apply (complete_iff _ _).mpr
    have hn := Final.cutoff_next h
    have hh : h+1 ≤ Final.generator (Final.horizonLayer h) := by omega
    exact lt_of_lt_of_le hhi (Nat.mul_le_mul hh hh)
  · intro j hj hc
    have hp := Final.cutoff_previous h j hj
    have hh := (complete_iff j X).mp hc
    exact (not_lt_of_ge (le_trans (Nat.mul_le_mul hp hp) hlo)) hh

-- Z.7: no false negatives and monotonic corrected prediction.
theorem raw_monotone (j a : ℕ) (ha : 0 < a) :
    Y_bit a (Final.modulus (j+1)) ≤ Y_bit a (Final.modulus j) := by
  rw [Final.modulus_step, Zoom.bit_split a _ _ ha
    (Final.generator_prime j) (Final.generator_coprime j)]
  split
  · have hh := (Y_bit_bounds (a/Final.generator j) (Final.modulus j)).1
    omega
  · omega

theorem prediction_monotone (j a : ℕ) : prediction (j+1) a ≤ prediction j a := by
  by_cases h : a < Final.generator (j+1)
  · have he : prediction (j+1) a = Y_primeBit a := by
      unfold prediction
      rw [if_pos h]
    rw [he, Y_primeBit_correct]
    by_cases hp : Nat.Prime a
    · rw [if_pos hp, prediction_prime j a hp]
    · rw [if_neg hp]
      exact prediction_nonneg j a
  · have hh := Final.generator_growth j
    have hn : ¬ a < Final.generator j := by omega
    have hg := (Final.generator_prime j).one_lt
    unfold prediction
    rw [if_neg h, if_neg hn]
    exact raw_monotone j a (by omega)

def windowCount (j A L : ℕ) : ℤ :=
  ∑ i ∈ Finset.range L, prediction j (A+i)

def primeWindow (A L : ℕ) : ℤ :=
  ∑ i ∈ Finset.range L, if Nat.Prime (A+i) then 1 else 0

theorem window_monotone (j A L : ℕ) :
    windowCount (j+1) A L ≤ windowCount j A L := by
  unfold windowCount
  exact Finset.sum_le_sum fun i _ => prediction_monotone j (A+i)

theorem window_exact (j A L : ℕ)
    (h : A+L ≤ Final.generator j * Final.generator j) :
    windowCount j A L = primeWindow A L := by
  unfold windowCount primeWindow
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  exact horizon_exact j (A+i) (by omega)

-- Z.10/11: local count and residual transport in integer form.
theorem interval_zoom (m p A B : ℕ) (hp : Nat.Prime p) (hc : Nat.Coprime p m) :
    Y_count (m*p) B - Y_count (m*p) A =
      Y_count m B - Y_count m A - (Y_count m (B/p)-Y_count m (A/p)) := by
  rw [Zoom.count_split m p B hp hc, Zoom.count_split m p A hp hc]
  ring

theorem interval_residue (m A B : ℕ) :
    (m : ℤ)*(Y_count m B-Y_count m A) =
      Reference.capacity m*((B : ℤ)-(A : ℤ)) +
        Reference.residue m B-Reference.residue m A :=
  Reference.interval_balance m A B

-- Z.2/3/12: exact CRT lift of an arbitrary allowed finite phase set.
-- The old set can encode any collection of earlier prime restrictions.
def liftSet {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) : Finset (ZMod (m*k)) :=
  (s.product t).map (ZMod.chineseRemainder h).symm.toEquiv.toEmbedding

theorem lift_card {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) :
    (liftSet h s t).card = s.card*t.card := by
  simp [liftSet]

theorem lift_mem {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) (x : ZMod (m*k)) :
    x ∈ liftSet h s t ↔
      (ZMod.chineseRemainder h x).1 ∈ s ∧ (ZMod.chineseRemainder h x).2 ∈ t := by
  unfold liftSet
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
    change (ZMod.chineseRemainder h).symm y = x at he
    have he' : (ZMod.chineseRemainder h) x = y := by
      rw [← he]
      exact (ZMod.chineseRemainder h).apply_symm_apply y
    rw [he']
    exact Finset.mem_product.mp hy
  · intro hx
    apply Finset.mem_map.mpr
    refine ⟨ZMod.chineseRemainder h x,Finset.mem_product.mpr hx,?_⟩
    exact (ZMod.chineseRemainder h).symm_apply_apply x

def allowed {p : ℕ} [NeZero p] (H : Finset (ZMod p)) : Finset (ZMod p) :=
  Finset.univ \ H

theorem allowed_card {p : ℕ} [NeZero p] (H : Finset (ZMod p)) :
    (allowed H).card = p-H.card := by
  rw [allowed, Finset.card_sdiff (Finset.subset_univ H)]
  simp

theorem geometry_zoom {m p : ℕ} [NeZero p] (h : Nat.Coprime m p)
    (s : Finset (ZMod m)) (forbidden : Finset (ZMod p)) :
    (liftSet h s (allowed forbidden)).card = s.card*(p-forbidden.card) := by
  rw [lift_card, allowed_card]

-- Fiber of a fixed old phase; no averaging approximation.
theorem fiber_card {m k : ℕ} (h : Nat.Coprime m k)
    (x : ZMod m) (t : Finset (ZMod k)) :
    (liftSet h ({x} : Finset (ZMod m)) t).card = t.card := by
  rw [lift_card]
  simp

-- Z.4: shared scaling cancels in cross-multiplied normalization.
theorem shared_scale (a b c d k : ℤ) (ha : c=k*a) (hb : d=k*b) :
    c*b = d*a := by
  rw [ha,hb]
  ring

-- Z.5/6: finite-difference law for the exact multi-zoom factor.
def zoomFactor : List ℤ → ℤ → ℤ
  | [], _ => 1
  | p::ps, r => (p-r)*zoomFactor ps r

def deltaN : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f => f
  | n+1, f => fun x => deltaN n f (x+1)-deltaN n f x

theorem delta_succ (n : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    deltaN (n+1) f x = deltaN n f (x+1)-deltaN n f x := rfl

theorem delta_linear (n : ℕ) (p : ℤ) (f : ℤ → ℤ) (x : ℤ) :
    deltaN (n+1) (fun r => (p-r)*f r) x =
      (p-x)*deltaN (n+1) f x - ((n : ℤ)+1)*deltaN n f (x+1) := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.zero_eq, Nat.zero_add, deltaN, Nat.cast_zero]
    ring
  | succ n ih =>
    rw [delta_succ (n+1), ih, ih]
    rw [delta_succ (n+1) f x, delta_succ n f (x+1)]
    push_cast
    ring

theorem top_difference (ps : List ℤ) (x : ℤ) :
    deltaN ps.length (zoomFactor ps) x =
      (-1 : ℤ)^ps.length * (ps.length.factorial : ℤ) := by
  induction ps generalizing x with
  | nil => simp [zoomFactor, deltaN]
  | cons p ps ih =>
    have hz : deltaN (ps.length+1) (zoomFactor ps) x = 0 := by
      rw [delta_succ, ih, ih]
      ring
    change deltaN (ps.length+1) (fun r => (p-r)*zoomFactor ps r) x =
      (-1 : ℤ)^(ps.length+1) * ((ps.length+1).factorial : ℤ)
    rw [delta_linear, hz, ih]
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
    ring

theorem next_difference_zero (ps : List ℤ) (x : ℤ) :
    deltaN (ps.length+1) (zoomFactor ps) x = 0 := by
  rw [delta_succ, top_difference, top_difference]
  ring

-- Explicit offset phases: the forbidden phases are the negatives of the
-- translated coordinates, not an arbitrary fitted collection.
def forbiddenOffsets {p : ℕ} (H : Finset ℤ) : Finset (ZMod p) :=
  H.image (fun h : ℤ => -(h : ZMod p))

theorem offset_allowed_iff {p : ℕ} [NeZero p] (H : Finset ℤ) (x : ZMod p) :
    x ∈ allowed (forbiddenOffsets H) ↔
      ∀ h ∈ H, x + (h : ZMod p) ≠ 0 := by
  simp only [allowed, forbiddenOffsets, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_image]
  constructor
  · intro hn h hh he
    apply hn
    refine ⟨h,hh,?_⟩
    calc
      -(h : ZMod p) = (x+(h : ZMod p))-(h : ZMod p) := by rw [he, zero_sub]
      _ = x := by abel
  · intro hall he
    obtain ⟨h,hh,hx⟩ := he
    apply hall h hh
    rw [← hx]
    simp

theorem offset_geometry {m p : ℕ} [NeZero p] (h : Nat.Coprime m p)
    (s : Finset (ZMod m)) (H : Finset ℤ) :
    (liftSet h s (allowed (forbiddenOffsets H))).card =
      s.card*(p-(forbiddenOffsets (p:=p) H).card) :=
  geometry_zoom h s (forbiddenOffsets H)

-- The actual fiber is empty over a forbidden parent phase and has exactly
-- the cardinality of the new allowed set over every allowed parent phase.
def phaseFiber {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) (x : ZMod m) :
    Finset (ZMod (m*k)) :=
  if x ∈ s then liftSet h ({x} : Finset (ZMod m)) t else ∅

theorem phase_fiber_mem {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) (x : ZMod m)
    (y : ZMod (m*k)) :
    y ∈ phaseFiber h s t x ↔
      y ∈ liftSet h s t ∧ (ZMod.chineseRemainder h y).1 = x := by
  by_cases hx : x ∈ s
  · rw [phaseFiber, if_pos hx, lift_mem, lift_mem]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨he,ht⟩
      refine ⟨⟨?_,ht⟩,he⟩
      rw [he]
      exact hx
    · rintro ⟨⟨_,ht⟩,he⟩
      exact ⟨he,ht⟩
  · rw [phaseFiber, if_neg hx, lift_mem]
    constructor
    · intro hy
      simp at hy
    · rintro ⟨⟨hs,_⟩,he⟩
      exfalso
      apply hx
      rwa [he] at hs

theorem phase_fiber_card {m k : ℕ} (h : Nat.Coprime m k)
    (s : Finset (ZMod m)) (t : Finset (ZMod k)) (x : ZMod m) :
    (phaseFiber h s t x).card = if x ∈ s then t.card else 0 := by
  by_cases hx : x ∈ s <;> simp [phaseFiber,hx,fiber_card]

-- Integer form of the exact density ratio D_{j+1}/D_j=(p-1)/p.
theorem density_cross (j : ℕ) :
    (Final.generator j : ℤ)*(Final.modulus j : ℤ)*
      Reference.capacity (Final.modulus (j+1)) =
    ((Final.generator j : ℤ)-1)*(Final.modulus (j+1) : ℤ)*
      Reference.capacity (Final.modulus j) := by
  rw [capacity_step, Final.modulus_step, Nat.cast_mul]
  ring

-- Iteration of a common single-step geometric order.
theorem multi_zoom_chain (a : ℕ → ℤ) (p : ℕ → ℤ) (r : ℤ)
    (hs : ∀ i, a (i+1) = (p i-r)*a i) (j k : ℕ) :
    a (j+k) = a j * ∏ i ∈ Finset.range k, (p (j+i)-r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, hs, ih, Finset.prod_range_succ]
    ring

-- Z.13: exact inverse transport. Fuel is a finite division depth.
def divisionTail (p : ℕ) : ℕ → ℕ → ℕ
  | 0, X => X
  | k+1, X => divisionTail p k (X/p)

def inversePrefix (m p : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | k+1, X => Y_count (m*p) X + inversePrefix m p k (X/p)

theorem inverse_prefix_residual (m p k X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    Y_count m X = inversePrefix m p k X +
      Y_count m (divisionTail p k X) := by
  induction k generalizing X with
  | zero => simp [inversePrefix,divisionTail]
  | succ k ih =>
    rw [inversePrefix,divisionTail, add_assoc, ← ih (X/p)]
    have h := Zoom.count_split m p X hp hc
    omega

theorem division_tail_zero (p k X : ℕ) (hp : 1 < p) (hX : X ≤ k) :
    divisionTail p k X = 0 := by
  induction k generalizing X with
  | zero =>
    have h : X = 0 := by omega
    simp [divisionTail,h]
  | succ k ih =>
    rw [divisionTail]
    apply ih
    by_cases hz : X = 0
    · simp [hz]
    · have hlt : X/p < X := Nat.div_lt_self (by omega) hp
      omega

theorem inverse_prefix_exact (m p k X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) (hzero : divisionTail p k X = 0) :
    Y_count m X = inversePrefix m p k X := by
  rw [inverse_prefix_residual m p k X hp hc, hzero]
  simp [Y_count]

theorem inverse_prefix_finite (m p X : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    Y_count m X = inversePrefix m p X X :=
  inverse_prefix_exact m p X X hp hc (division_tail_zero p X X hp.one_lt (le_refl X))

theorem inverse_interval (m p k A B : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m)
    (ha : divisionTail p k A = 0) (hb : divisionTail p k B = 0) :
    Y_count m B - Y_count m A =
      inversePrefix m p k B - inversePrefix m p k A := by
  rw [inverse_prefix_exact m p k B hp hc hb,
      inverse_prefix_exact m p k A hp hc ha]

-- The inverse changes the address: remove powers of the new generator.
theorem inverse_bit_power (m p a k : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) (ha : 0 < a) (hn : ¬ p ∣ a) :
    Y_bit (a*p^k) m = Y_bit a (m*p) := by
  have hbase := Zoom.bit_split a m p ha hp hc
  rw [if_neg hn, sub_zero] at hbase
  rw [hbase]
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < a*p^k := Nat.mul_pos ha (pow_pos hp.pos _)
    have hpos' : 0 < a*p^k*p := Nat.mul_pos hpos hp.pos
    have hcp : Nat.Coprime (a*p^k*p) m ↔ Nat.Coprime (a*p^k) m := by
      constructor
      · intro h
        exact h.coprime_dvd_left (dvd_mul_right _ _)
      · intro h
        exact ((Zoom.coprime_product m (a*p^k) p).mpr ⟨h.symm,hc.symm⟩).symm
    calc
      Y_bit (a*p^(k+1)) m = Y_bit (a*p^k) m := by
        rw [pow_succ, ← mul_assoc, Y_bit_native _ _ hpos',
          Y_bit_native _ _ hpos]
        change (if Nat.Coprime (a*p^k*p) m then (1:ℤ) else 0) =
          (if Nat.Coprime (a*p^k) m then 1 else 0)
        by_cases h : Nat.Coprime (a*p^k) m
        · exact (if_pos (hcp.mpr h)).trans (if_pos h).symm
        · exact (if_neg (fun h' => h (hcp.mp h'))).trans (if_neg h).symm
      _ = _ := ih

-- Z.14: projection to the old phase does not determine future capacity.
theorem geometry_fibre_obstruction {m p : ℕ} [NeZero p]
    (h : Nat.Coprime m p) (s : Finset (ZMod m)) (hs : 0 < s.card)
    (H K : Finset (ZMod p)) (hne : H.card ≠ K.card) :
    (liftSet h s (allowed H)).card ≠ (liftSet h s (allowed K)).card := by
  have hH : H.card ≤ p := by
    simpa using Finset.card_le_univ H
  have hK : K.card ≤ p := by
    simpa using Finset.card_le_univ K
  rw [geometry_zoom,geometry_zoom]
  intro he
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh : p-K.card < p-H.card := by omega
    have hh' := Nat.mul_lt_mul_of_pos_left hh hs
    omega
  · have hh : p-H.card < p-K.card := by omega
    have hh' := Nat.mul_lt_mul_of_pos_left hh hs
    omega

-- General family of three integer offsets with identical old phase image.
def offsetPatternA (m p : ℕ) : Finset ℤ :=
  {0, (m : ℤ), 2*(m : ℤ)*(p : ℤ)}

def offsetPatternB (m p : ℕ) : Finset ℤ :=
  {0, (m : ℤ)*(p : ℤ), 2*(m : ℤ)*(p : ℤ)}

theorem pattern_old_phase (m p : ℕ) :
    forbiddenOffsets (p:=m) (offsetPatternA m p) =
      forbiddenOffsets (p:=m) (offsetPatternB m p) := by
  ext x
  simp [forbiddenOffsets,offsetPatternA,offsetPatternB]

theorem pattern_new_A (m p : ℕ) :
    forbiddenOffsets (p:=p) (offsetPatternA m p) =
      {0, -(m : ZMod p)} := by
  ext x
  simp [forbiddenOffsets,offsetPatternA,or_comm]

theorem pattern_new_B (m p : ℕ) :
    forbiddenOffsets (p:=p) (offsetPatternB m p) = {0} := by
  ext x
  simp [forbiddenOffsets,offsetPatternB]

theorem pattern_new_cards (m p : ℕ) (hm : (m : ZMod p) ≠ 0) :
    (forbiddenOffsets (p:=p) (offsetPatternA m p)).card = 2 ∧
    (forbiddenOffsets (p:=p) (offsetPatternB m p)).card = 1 := by
  rw [pattern_new_A,pattern_new_B]
  have hn : (0 : ZMod p) ≠ -(m : ZMod p) := by
    intro he
    apply hm
    exact neg_eq_zero.mp he.symm
  simp [hn]

theorem offset_fibre_obstruction {m p : ℕ} [NeZero p]
    (h : Nat.Coprime m p) (hm : (m : ZMod p) ≠ 0)
    (s : Finset (ZMod m)) (hs : 0 < s.card) :
    forbiddenOffsets (p:=m) (offsetPatternA m p) =
      forbiddenOffsets (p:=m) (offsetPatternB m p) ∧
    (liftSet h s (allowed (forbiddenOffsets (offsetPatternA m p)))).card ≠
      (liftSet h s (allowed (forbiddenOffsets (offsetPatternB m p)))).card := by
  refine ⟨pattern_old_phase m p, ?_⟩
  apply geometry_fibre_obstruction h s hs
  rw [(pattern_new_cards m p hm).1,(pattern_new_cards m p hm).2]
  decide

-- Same cardinality, same endpoints and old phase, different new capacity.
theorem pattern_shape (m p : ℕ) (hm : 0 < m) (hp : 1 < p) :
    (offsetPatternA m p).card = 3 ∧
    (offsetPatternB m p).card = 3 ∧
    0 ∈ offsetPatternA m p ∧ 0 ∈ offsetPatternB m p ∧
    2*(m : ℤ)*(p : ℤ) ∈ offsetPatternA m p ∧
    2*(m : ℤ)*(p : ℤ) ∈ offsetPatternB m p ∧
    (∀ x ∈ offsetPatternA m p, 0 ≤ x ∧ x ≤ 2*(m : ℤ)*(p : ℤ)) ∧
    (∀ x ∈ offsetPatternB m p, 0 ≤ x ∧ x ≤ 2*(m : ℤ)*(p : ℤ)) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hp' : (1 : ℤ) < p := by exact_mod_cast hp
  have hmp : (m : ℤ) < (m : ℤ)*(p : ℤ) := by
    nlinarith [mul_pos hm' (sub_pos.mpr hp')]
  have hmp' : (0 : ℤ) < (m : ℤ)*(p : ℤ) :=
    lt_trans hm' hmp
  have htop : (m : ℤ)*(p : ℤ) < 2*(m : ℤ)*(p : ℤ) := by
    nlinarith
  have ha : (0 : ℤ) ≠ m := ne_of_lt hm'
  have hb : (0 : ℤ) ≠ (m : ℤ)*p := ne_of_lt hmp'
  have hc : (0 : ℤ) ≠ 2*(m : ℤ)*p := ne_of_lt (lt_trans hmp' htop)
  have hd : (m : ℤ) ≠ 2*(m : ℤ)*p := ne_of_lt (lt_trans hmp htop)
  have he : (m : ℤ)*p ≠ 2*(m : ℤ)*p := ne_of_lt htop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [offsetPatternA,ha,hc,hd]
  · simp [offsetPatternB,hb,hc,he]
  · simp [offsetPatternA]
  · simp [offsetPatternB]
  · simp [offsetPatternA]
  · simp [offsetPatternB]
  · intro x hx
    simp only [offsetPatternA,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> nlinarith
  · intro x hx
    simp only [offsetPatternB,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> nlinarith

theorem pattern_capacity_difference {m p : ℕ} [NeZero p]
    (h : Nat.Coprime m p) (hp : 2 ≤ p) (hm : (m : ZMod p) ≠ 0)
    (s : Finset (ZMod m)) :
    (liftSet h s (allowed (forbiddenOffsets (offsetPatternB m p)))).card =
      (liftSet h s (allowed (forbiddenOffsets (offsetPatternA m p)))).card +
      s.card := by
  rw [offset_geometry,offset_geometry,
    (pattern_new_cards m p hm).1,(pattern_new_cards m p hm).2]
  have he : p-1 = p-2+1 := by omega
  rw [he,Nat.mul_add,Nat.mul_one]

-- Z.15: necessary and sufficient data for the next capacity and full mask.
theorem next_capacity_iff {m p : ℕ} [NeZero p] (h : Nat.Coprime m p)
    (s : Finset (ZMod m)) (hs : 0 < s.card) (H K : Finset (ZMod p)) :
    (liftSet h s (allowed H)).card = (liftSet h s (allowed K)).card ↔
      H.card = K.card := by
  constructor
  · intro he
    by_contra hn
    exact geometry_fibre_obstruction h s hs H K hn he
  · intro he
    rw [geometry_zoom,geometry_zoom,he]

theorem next_mask_iff {m p : ℕ} [NeZero p] (h : Nat.Coprime m p)
    (s : Finset (ZMod m)) (hs : 0 < s.card) (H K : Finset (ZMod p)) :
    liftSet h s (allowed H) = liftSet h s (allowed K) ↔ H = K := by
  constructor
  · intro he
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hs
    have ha : allowed H = allowed K := by
      ext y
      let z := (ZMod.chineseRemainder h).symm (x,y)
      have hz : (ZMod.chineseRemainder h) z = (x,y) :=
        (ZMod.chineseRemainder h).apply_symm_apply (x,y)
      have hH := lift_mem h s (allowed H) z
      have hK := lift_mem h s (allowed K) z
      rw [hz] at hH hK
      constructor
      · intro hy
        have hmem := hH.mpr ⟨hx,hy⟩
        rw [he] at hmem
        exact (hK.mp hmem).2
      · intro hy
        have hmem := hK.mpr ⟨hx,hy⟩
        rw [← he] at hmem
        exact (hH.mp hmem).2
    ext y
    have hy : y ∈ allowed H ↔ y ∈ allowed K := by rw [ha]
    simp only [allowed,Finset.mem_sdiff,Finset.mem_univ,true_and] at hy
    tauto
  · intro he
    rw [he]

theorem empty_parent_loses_all {m p : ℕ} [NeZero p]
    (h : Nat.Coprime m p) (H : Finset (ZMod p)) :
    (liftSet h (∅ : Finset (ZMod m)) (allowed H)).card = 0 := by
  rw [geometry_zoom]
  simp



end
end TASA.AppendixZ


end


-- SOURCE ag/TASA/GenezeDual.lean

section



/-!
Marek Ligocký — Na počátku je slovo, v2.
New proof obligations G.1–G.7, isolated from the frozen v1.3.1 release.
The analytic comparison is downstream of the native integer operations.
-/
open scoped BigOperators
namespace TASA.Geneze
open TASA.AppendixY
noncomputable section

-- G.1: exact rational genealogy for arbitrary finite sets of distinct primes.
def address (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def cap (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p-1)
def primeSet (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p
def density (S : Finset ℕ) : ℚ := (cap S : ℚ)/(address S : ℚ)

theorem prime_dvd_product (p : ℕ) (hp : Nat.Prime p) (S : Finset ℕ)
    (f : ℕ → ℕ) : p ∣ (∏ a ∈ S, f a) ↔ ∃ a ∈ S, p ∣ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | ⟨b,hb,hd⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,hd⟩
    · rintro ⟨b,(h | h),hd⟩
      · subst b
        exact Or.inl hd
      · exact Or.inr ⟨b,h,hd⟩

theorem address_pos (S : Finset ℕ) (hS : primeSet S) : 0 < address S := by
  unfold address
  exact Finset.prod_pos (fun p hp => (hS p hp).pos)

theorem cap_pos (S : Finset ℕ) (hS : primeSet S) : 0 < cap S := by
  unfold cap
  exact Finset.prod_pos (fun p hp => by have h := (hS p hp).one_lt; omega)

theorem largest_not_dvd_cap (S : Finset ℕ) (hS : primeSet S) (p : ℕ)
    (hp : Nat.Prime p) (hbound : ∀ a ∈ S, a ≤ p) : ¬ p ∣ cap S := by
  intro hd
  obtain ⟨a,ha,hda⟩ := (prime_dvd_product p hp S (fun a => a-1)).mp hd
  have ha1 := (hS a ha).one_lt
  have hle := Nat.le_of_dvd (show 0 < a-1 by omega) hda
  have hab := hbound a ha
  omega

theorem largest_present (S T : Finset ℕ) (hS : primeSet S) (hT : primeSet T)
    (p : ℕ) (hpS : p ∈ S) (hboundS : ∀ a ∈ S, a ≤ p)
    (hboundT : ∀ a ∈ T, a ≤ p)
    (he : cap S * address T = cap T * address S) : p ∈ T := by
  have hp := hS p hpS
  have hdS : p ∣ address S :=
    (prime_dvd_product p hp S id).mpr ⟨p,hpS,dvd_refl p⟩
  have hd : p ∣ cap T * address S := dvd_mul_of_dvd_right hdS _
  rw [← he] at hd
  have hdT := (hp.dvd_mul.mp hd).resolve_left (largest_not_dvd_cap S hS p hp hboundS)
  obtain ⟨a,ha,hda⟩ := (prime_dvd_product p hp T id).mp hdT
  have hle := Nat.le_of_dvd (hT a ha).pos hda
  have hge := hboundT a ha
  have heq : a = p := by omega
  simpa only [heq] using ha

theorem cap_erase (S : Finset ℕ) (p : ℕ) (h : p ∈ S) :
    cap S = (p-1)*cap (S.erase p) := by
  calc
    cap S = cap (insert p (S.erase p)) := congrArg cap (Finset.insert_erase h).symm
    _ = _ := by simp [cap, Finset.not_mem_erase]

theorem address_erase (S : Finset ℕ) (p : ℕ) (h : p ∈ S) :
    address S = p*address (S.erase p) := by
  calc
    address S = address (insert p (S.erase p)) := congrArg address (Finset.insert_erase h).symm
    _ = _ := by simp [address, Finset.not_mem_erase]

theorem cross_injective_bounded (n : ℕ) (S T : Finset ℕ)
    (hS : primeSet S) (hT : primeSet T)
    (hs : ∀ a ∈ S, a < n) (ht : ∀ a ∈ T, a < n)
    (he : cap S * address T = cap T * address S) : S = T := by
  classical
  induction n generalizing S T with
  | zero =>
    ext a
    constructor
    · intro ha
      exact False.elim (Nat.not_lt_zero a (hs a ha))
    · intro ha
      exact False.elim (Nat.not_lt_zero a (ht a ha))
  | succ n ih =>
    have hs' : ∀ a ∈ S, a ≤ n := fun a ha => Nat.le_of_lt_succ (hs a ha)
    have ht' : ∀ a ∈ T, a ≤ n := fun a ha => Nat.le_of_lt_succ (ht a ha)
    have hmem : n ∈ S ↔ n ∈ T :=
      ⟨fun h => largest_present S T hS hT n h hs' ht' he,
       fun h => largest_present T S hT hS n h ht' hs' he.symm⟩
    by_cases hn : n ∈ S
    · have hnt := hmem.mp hn
      have hp := hS n hn
      have hf : 0 < (n-1)*n := Nat.mul_pos (by have h := hp.one_lt; omega) hp.pos
      have hc : ((n-1)*n)*(cap (S.erase n)*address (T.erase n)) =
          ((n-1)*n)*(cap (T.erase n)*address (S.erase n)) := by
        calc
          _ = cap S * address T := by rw [cap_erase S n hn, address_erase T n hnt]; ring
          _ = cap T * address S := he
          _ = _ := by rw [cap_erase T n hnt, address_erase S n hn]; ring
      have hEq : S.erase n = T.erase n := by
        apply ih
        · intro a ha
          exact hS a (Finset.mem_erase.mp ha).2
        · intro a ha
          exact hT a (Finset.mem_erase.mp ha).2
        · intro a ha
          have hh := Finset.mem_erase.mp ha
          have hle := hs' a hh.2
          omega
        · intro a ha
          have hh := Finset.mem_erase.mp ha
          have hle := ht' a hh.2
          omega
        · exact Nat.eq_of_mul_eq_mul_left hf hc
      calc
        S = insert n (S.erase n) := (Finset.insert_erase hn).symm
        _ = insert n (T.erase n) := congrArg (insert n) hEq
        _ = T := Finset.insert_erase hnt
    · have hnt : n ∉ T := fun h => hn (hmem.mpr h)
      apply ih S T hS hT
      · intro a ha
        have hle := hs' a ha
        have hne : a ≠ n := fun h => hn (h ▸ ha)
        omega
      · intro a ha
        have hle := ht' a ha
        have hne : a ≠ n := fun h => hnt (h ▸ ha)
        omega
      · exact he

theorem density_injective (S T : Finset ℕ) (hS : primeSet S) (hT : primeSet T) :
    density S = density T ↔ S = T := by
  constructor
  · intro h
    have hs : (address S : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (address_pos S hS))
    have ht : (address T : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (address_pos T hT))
    have he := (div_eq_div_iff hs ht).mp h
    have hn : cap S * address T = cap T * address S := by exact_mod_cast he
    apply cross_injective_bounded ((S ∪ T).sup id + 1) S T hS hT
    · intro a ha
      have hh : a ∈ S ∪ T := Finset.mem_union.mpr (Or.inl ha)
      have hle : a ≤ (S ∪ T).sup id := Finset.le_sup (f := id) hh
      omega
    · intro a ha
      have hh : a ∈ S ∪ T := Finset.mem_union.mpr (Or.inr ha)
      have hle : a ≤ (S ∪ T).sup id := Finset.le_sup (f := id) hh
      omega
    · exact hn
  · rintro rfl
    rfl

theorem generator_from_branches (C r : ℚ) (hC : C ≠ 0) :
    1+((r-1)*C)/C=r := by
  field_simp [hC]

def chainSet : ℕ → Finset ℕ
  | 0 => ∅
  | j+1 => insert (Final.generator j) (chainSet j)

theorem chainSet_prime (j : ℕ) : primeSet (chainSet j) := by
  induction j with
  | zero => simp [primeSet,chainSet]
  | succ j ih =>
    intro p hp
    rcases Finset.mem_insert.mp hp with he | hm
    · rw [he]; exact Final.generator_prime j
    · exact ih p hm

theorem chainSet_address (j : ℕ) : address (chainSet j) = Final.modulus j := by
  induction j with
  | zero => simp [chainSet,address,Final.modulus_zero]
  | succ j ih =>
    have hnot : Final.generator j ∉ chainSet j := by
      intro h
      apply Final.generator_missing j
      rw [← ih]
      exact (prime_dvd_product _ (Final.generator_prime j) _ id).mpr
        ⟨_,h,dvd_refl _⟩
    change address (insert (Final.generator j) (chainSet j)) = _
    rw [Final.modulus_step]
    unfold address at ih ⊢
    rw [Finset.prod_insert hnot, ih, mul_comm]

theorem chainSet_cap (j : ℕ) : (cap (chainSet j) : ℤ) =
    Reference.capacity (Final.modulus j) := by
  induction j with
  | zero => simp [chainSet,cap,Final.modulus_zero,Reference.capacity,Final.unit_count]
  | succ j ih =>
    have hnot : Final.generator j ∉ chainSet j := by
      intro h
      apply Final.generator_missing j
      rw [← chainSet_address j]
      exact (prime_dvd_product _ (Final.generator_prime j) _ id).mpr ⟨_,h,dvd_refl _⟩
    change (cap (insert (Final.generator j) (chainSet j)) : ℤ) = _
    have hc : cap (insert (Final.generator j) (chainSet j)) =
        (Final.generator j-1)*cap (chainSet j) := by simp [cap,Finset.prod_insert hnot]
    rw [hc,Nat.cast_mul,Nat.cast_sub (Nat.one_le_of_lt (Final.generator_prime j).one_lt),
      Nat.cast_one,ih,TASA.AppendixZ.capacity_step]

-- G.2: normalization of the real native arithmetic functions.
def nativeAF (m : ℕ) : ArithmeticFunction ℤ :=
  ⟨Operations.nativeWord m, by simp [Operations.nativeWord]⟩

def impulse (r : ℕ) (hr : 0 < r) : ArithmeticFunction ℤ :=
  ⟨fun n => if n=r then 1 else 0, by simp [Nat.ne_of_lt hr]⟩

-- Restriction to the native coprime support preserves Dirichlet multiplication.
-- Mathlib v4.19 has the Möbius inverse of zeta but not the newer general unit criterion.
def restrictAF (m : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if Nat.Coprime n m then f n else 0, by simp⟩

theorem restrictAF_mul (m : ℕ) (f g : ArithmeticFunction ℤ) :
    restrictAF m (f*g) = restrictAF m f * restrictAF m g := by
  ext n
  change (if Nat.Coprime n m then (f*g) n else 0) =
    (restrictAF m f * restrictAF m g) n
  simp only [ArithmeticFunction.mul_apply]
  by_cases hc : Nat.Coprime n m
  · rw [if_pos hc]
    apply Finset.sum_congr rfl
    intro a ha
    have hprod := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have hh : Nat.Coprime m (a.1*a.2) := by rw [hprod]; exact hc.symm
    have hab := (Zoom.coprime_product m a.1 a.2).mp hh
    change f a.1*g a.2 =
      (if Nat.Coprime a.1 m then f a.1 else 0) *
        (if Nat.Coprime a.2 m then g a.2 else 0)
    rw [if_pos hab.1.symm,if_pos hab.2.symm]
  · rw [if_neg hc]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    have hprod := (Nat.mem_divisorsAntidiagonal.mp ha).1
    change (if Nat.Coprime a.1 m then f a.1 else 0) *
      (if Nat.Coprime a.2 m then g a.2 else 0) = 0
    by_cases h1 : Nat.Coprime a.1 m
    · have h2 : ¬ Nat.Coprime a.2 m := by
        intro h2
        apply hc
        rw [← hprod]
        exact ((Zoom.coprime_product m a.1 a.2).mpr ⟨h1.symm,h2.symm⟩).symm
      simp [h2]
    · simp [h1]

theorem restrictAF_one (m : ℕ) : restrictAF m 1 = 1 := by
  ext n
  change (if Nat.Coprime n m then (1:ArithmeticFunction ℤ) n else 0) =
    (1:ArithmeticFunction ℤ) n
  by_cases h : n=1
  · subst n
    simp
  · simp [ArithmeticFunction.one_apply,h]

theorem nativeAF_restrict (m : ℕ) :
    nativeAF m = restrictAF m (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
  ext n
  change Operations.nativeWord m n =
    if Nat.Coprime n m then (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) n else 0
  by_cases hn : n=0
  · subst n
    simp [Operations.nativeWord]
  · by_cases hc : Nat.Coprime n m
    · rw [if_pos hc,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn]
      simp [Operations.nativeWord,hn,Reference.bit_of_coprime n m (Nat.pos_of_ne_zero hn) hc]
    · rw [if_neg hc]
      simp [Operations.nativeWord,hn,Reference.bit_of_not_coprime n m (Nat.pos_of_ne_zero hn) hc]

theorem nativeAF_moebius_inverse (m : ℕ) :
    nativeAF m * restrictAF m ArithmeticFunction.moebius = 1 := by
  rw [nativeAF_restrict,← restrictAF_mul,ArithmeticFunction.coe_zeta_mul_moebius,
    restrictAF_one]

theorem nativeAF_isUnit (m : ℕ) : IsUnit (nativeAF m) := by
  refine ⟨⟨nativeAF m,restrictAF m ArithmeticFunction.moebius,
    nativeAF_moebius_inverse m,?_⟩,rfl⟩
  rw [mul_comm]
  exact nativeAF_moebius_inverse m

theorem nativeAF_inverse_exists (m : ℕ) :
    ∃ u : ArithmeticFunction ℤ, nativeAF m*u=1 := by
  obtain ⟨u,hu⟩ := nativeAF_isUnit m
  refine ⟨↑(u⁻¹),?_⟩
  rw [← hu]
  simp

theorem impulse_mul_read (r n : ℕ) (hr : 0 < r) (hn : n ≠ 0)
    (f : ArithmeticFunction ℤ) :
    (impulse r hr*f) n = if r ∣ n then f (n/r) else 0 := by
  rw [ArithmeticFunction.mul_apply]
  change (∑ a ∈ n.divisorsAntidiagonal, (if a.1=r then (1:ℤ) else 0)*f a.2) = _
  by_cases hd : r ∣ n
  · rw [if_pos hd]
    have hprod : r*(n/r)=n := by rw [Nat.mul_comm,Nat.div_mul_cancel hd]
    have hmem : (r,n/r) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨hprod,hn⟩
    rw [Finset.sum_eq_single (r,n/r)]
    · simp
    · intro a ha hne
      rcases a with ⟨u,v⟩
      by_cases hu : u=r
      · subst u
        have hv : v=n/r :=
          Nat.eq_of_mul_eq_mul_left hr ((Nat.mem_divisorsAntidiagonal.mp ha).1.trans hprod.symm)
        exact (hne (by rw [hv])).elim
      · simp [hu]
    · exact fun h => (h hmem).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a.1 ≠ r := by
      intro he
      apply hd
      exact ⟨a.2,by simpa only [he] using (Nat.mem_divisorsAntidiagonal.mp ha).1.symm⟩
    simp [hne]

theorem nativeAF_split (m r : ℕ) (hp : Nat.Prime r) (hc : Nat.Coprime r m) :
    nativeAF (m*r) = nativeAF m-impulse r hp.pos*nativeAF m := by
  ext n
  by_cases hn : n=0
  · subst n
    simp
  · change Operations.nativeWord (m*r) n = Operations.nativeWord m n -
      (impulse r hp.pos*nativeAF m) n
    rw [impulse_mul_read r n hp.pos hn]
    have hb := Zoom.bit_split n m r (Nat.pos_of_ne_zero hn) hp hc
    by_cases hd : r ∣ n
    · have hq : n/r ≠ 0 := by
        intro hz
        have hh := Nat.div_mul_cancel hd
        rw [hz,zero_mul] at hh
        exact hn hh.symm
      simpa [Operations.nativeWord,nativeAF,hn,hd,hq] using hb
    · simpa [Operations.nativeWord,nativeAF,hn,hd] using hb

theorem normalized_native_branches (m r : ℕ) (hp : Nat.Prime r)
    (hc : Nat.Coprime r m) :
    ∃ u : ArithmeticFunction ℤ,
      nativeAF m*u=1 ∧
      nativeAF (m*r)*u=1-impulse r hp.pos ∧
      (impulse r hp.pos*nativeAF m)*u=impulse r hp.pos ∧
      (nativeAF (m*r)+impulse r hp.pos*nativeAF m)*u=1 ∧
      (nativeAF (m*r)-impulse r hp.pos*nativeAF m)*u=1-2*impulse r hp.pos := by
  obtain ⟨u,hu⟩ := nativeAF_inverse_exists m
  have hb : (impulse r hp.pos*nativeAF m)*u=impulse r hp.pos := by rw [mul_assoc,hu,mul_one]
  have ha : nativeAF (m*r)*u=1-impulse r hp.pos := by
    rw [nativeAF_split m r hp hc,sub_mul,hu,hb]
  refine ⟨u,hu,ha,hb,?_,?_⟩
  · rw [add_mul,ha,hb]; ring
  · rw [sub_mul,ha,hb]; ring

theorem difference_inverse (j : ℕ) :
    TASA.W15_twoTermConv 2 (TASA.W15_inverseCoeff 2) j = if j=0 then 1 else 0 :=
  TASA.W15_native_inverse 2 j

theorem difference_residual (J : ℕ) :
    (1-Polynomial.C (2:ℤ)*Polynomial.X)*TASA.W15_geom 2 J =
      1-(Polynomial.C (2:ℤ)*Polynomial.X)^(J+1) :=
  TASA.W15_geometric_residual 2 J

theorem difference_tail_leaves (r N k : ℕ) (hr : 1 < r) (hk : N ≤ k) :
    N < r^(k+1) := by
  have h : ∀ j : ℕ, j+1 ≤ r^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hmul := Nat.mul_le_mul ih (show 2 ≤ r by omega)
      omega
  have hh := h (k+1)
  omega

theorem branch_choices_card (k : ℕ) : Fintype.card (Fin k → Bool)=2^k := by simp

def removedResidue (m r X : ℕ) : ℤ :=
  ((m*r : ℕ):ℤ)*Y_count m (X/r)-Reference.capacity m*(X:ℤ)

theorem removed_residue_law (m r X : ℕ) :
    removedResidue m r X =
      (r:ℤ)*Reference.residue m (X/r)-Reference.capacity m*((X%r:ℕ):ℤ) := by
  have hx : (X:ℤ)=(r:ℤ)*((X/r:ℕ):ℤ)+((X%r:ℕ):ℤ) := by
    exact_mod_cast (Nat.div_add_mod X r).symm
  unfold removedResidue Reference.residue Y_res
  simp only [Nat.cast_mul]
  linear_combination -Reference.capacity m * hx

theorem paired_residue (m r X : ℕ) (hp : Nat.Prime r) (hc : Nat.Coprime r m) :
    Reference.residue (m*r) X =
      (r:ℤ)*(Reference.residue m X-Reference.residue m (X/r))+
        Reference.capacity m*((X%r:ℕ):ℤ) ∧
    removedResidue m r X =
      (r:ℤ)*Reference.residue m (X/r)-Reference.capacity m*((X%r:ℕ):ℤ) ∧
    Reference.residue (m*r) X+removedResidue m r X=(r:ℤ)*Reference.residue m X := by
  refine ⟨Reference.residue_zoom m r X hp hc,removed_residue_law m r X,?_⟩
  rw [Reference.residue_zoom m r X hp hc,removed_residue_law]
  ring

-- G.5: actual generated layers, eventual unit coefficients and spectral tail.
def chainList : ℕ → List ℕ
  | 0 => []
  | j+1 => Final.generator j :: chainList j

theorem chainList_prod (j : ℕ) : (chainList j).prod=Final.modulus j := by
  induction j with
  | zero => simp [chainList,Final.modulus_zero]
  | succ j ih => simp [chainList,ih,Final.modulus_step,mul_comm]

theorem chainList_valid (j : ℕ) : Operations.validLayers (chainList j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    change Nat.Prime (Final.generator j) ∧
      Nat.Coprime (Final.generator j) (chainList j).prod ∧
      Operations.validLayers (chainList j)
    rw [chainList_prod]
    exact ⟨Final.generator_prime j,Final.generator_coprime j,ih⟩

theorem coefficients_eventually_unit (n : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, Operations.nativeWord (Final.modulus j) n =
      if n=1 then 1 else 0 := by
  refine ⟨n,?_⟩
  intro j hj
  by_cases hn0 : n=0
  · subst n; simp [Operations.nativeWord]
  by_cases hn1 : n=1
  · subst n; simp [Operations.nativeWord,Reference.bit_one]
  have hnp : 1 < n := by omega
  have hp := Nat.minFac_prime hn1
  have hd := Nat.minFac_dvd n
  have hle := Nat.le_of_dvd (show 0 < n by omega) hd
  have hg := Final.generator_lower j
  have hlt : n.minFac < Final.generator j := by omega
  have hnc : ¬ Nat.Coprime n (Final.modulus j) :=
    Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨n.minFac,hp,hd,TASA.AppendixZ.earlier_prime_present j n.minFac hp hlt⟩
  simp [Operations.nativeWord,hn0,hn1,
    Reference.bit_of_not_coprime n _ (by omega) hnc]

def pairRead (m n : ℕ) : Prop :=
  ∃ a b : ℕ, 1<a ∧ 1<b ∧ a*b=n ∧ Nat.Coprime a m ∧ Nat.Coprime b m

theorem pair_read_prime (m n : ℕ) (hn : 1<n) (hc : Nat.Coprime n m) :
    ¬ pairRead m n ↔ Nat.Prime n := by
  constructor
  · intro h
    by_contra hp
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    obtain ⟨b,hb⟩ := Nat.minFac_dvd n
    have ha := hmin.one_lt
    have hb1 : 1<b := by
      by_contra h
      have hh : b=0 ∨ b=1 := by omega
      rcases hh with hh | hh
      · rw [hh,mul_zero] at hb; omega
      · rw [hh,mul_one] at hb
        exact hp (hb.symm ▸ hmin)
    have hprod : Nat.Coprime m (n.minFac*b) := by rw [← hb]; exact hc.symm
    have hh := (Zoom.coprime_product m n.minFac b).mp hprod
    exact h ⟨n.minFac,b,ha,hb1,hb.symm,hh.1.symm,hh.2.symm⟩
  · intro hp h
    obtain ⟨a,b,ha,hb,he,_,_⟩ := h
    have hd : a ∣ n := ⟨b,he.symm⟩
    rcases (Nat.dvd_prime hp).mp hd with hh | hh
    · omega
    · subst n
      have hlt := Nat.mul_lt_mul_of_pos_left hb (show 0<a by omega)
      simp only [mul_one] at hlt
      omega

theorem native_pair_read (m n : ℕ) : pairRead m n ↔
    ∃ a b : ℕ, 1<a ∧ 1<b ∧ a*b=n ∧ Y_bit a m=1 ∧ Y_bit b m=1 := by
  constructor
  · rintro ⟨a,b,ha,hb,he,hac,hbc⟩
    exact ⟨a,b,ha,hb,he,Reference.bit_of_coprime a m (by omega) hac,
      Reference.bit_of_coprime b m (by omega) hbc⟩
  · rintro ⟨a,b,ha,hb,he,hab,hbb⟩
    refine ⟨a,b,ha,hb,he,?_,?_⟩
    · by_contra h
      rw [Reference.bit_of_not_coprime a m (by omega) h] at hab
      omega
    · by_contra h
      rw [Reference.bit_of_not_coprime b m (by omega) h] at hbb
      omega

def correctedPair (j n : ℕ) : ℤ := by
  classical
  exact if n < Final.generator j then TASA.AppendixZ.prediction j n
  else if Nat.Coprime n (Final.modulus j) ∧ ¬ pairRead (Final.modulus j) n then 1 else 0

theorem corrected_pair_exact (j n : ℕ) :
    correctedPair j n = if Nat.Prime n then 1 else 0 := by
  classical
  unfold correctedPair
  split
  · unfold TASA.AppendixZ.prediction
    rename_i h
    rw [if_pos h,Y_primeBit_correct]
  · rename_i h
    have hq := (Final.generator_prime j).one_lt
    have hn : 1<n := by omega
    by_cases hp : Nat.Prime n
    · have hc := TASA.AppendixZ.later_prime_coprime j n hp (by omega)
      simp [hp,hc,(pair_read_prime _ _ hn hc).mpr hp]
    · rw [if_neg hp,if_neg]
      intro hh
      exact hp ((pair_read_prime _ _ hn hh.1).mp hh.2)

theorem rough_lower (j n : ℕ) (hn : 1<n)
    (hc : Nat.Coprime n (Final.modulus j)) : Final.generator j ≤ n := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hd := Nat.minFac_dvd n
  have hle := Nat.le_of_dvd (show 0<n by omega) hd
  by_contra h
  have hl : n.minFac < Final.generator j := by omega
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨n.minFac,hp,hd,TASA.AppendixZ.earlier_prime_present j n.minFac hp hl⟩) hc

theorem rough_composite_lower (j n : ℕ) (hn : 1<n)
    (hc : Nat.Coprime n (Final.modulus j)) (hp : ¬ Nat.Prime n) :
    Final.generator j * Final.generator j ≤ n := by
  have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
  have hle : Final.generator j ≤ n.minFac := by
    by_contra h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨n.minFac,hmin,Nat.minFac_dvd n,
      TASA.AppendixZ.earlier_prime_present j n.minFac hmin (by omega)⟩) hc
  have hs := Nat.minFac_sq_le_self (by omega : 0<n) hp
  simp only [pow_two] at hs
  exact (Nat.mul_le_mul hle hle).trans hs

theorem cubic_pair_factors_prime (j a b : ℕ) (ha : 1<a) (hb : 1<b)
    (hac : Nat.Coprime a (Final.modulus j)) (hbc : Nat.Coprime b (Final.modulus j))
    (hh : a*b < Final.generator j ^ 3) : Nat.Prime a ∧ Nat.Prime b := by
  constructor
  · by_contra h
    have hle := Nat.mul_le_mul (rough_composite_lower j a ha hac h) (rough_lower j b hb hbc)
    rw [show Final.generator j*Final.generator j*Final.generator j =
      Final.generator j^3 by ring] at hle
    omega
  · by_contra h
    have hle := Nat.mul_le_mul (rough_lower j a ha hac) (rough_composite_lower j b hb hbc h)
    rw [show Final.generator j*(Final.generator j*Final.generator j) =
      Final.generator j^3 by ring] at hle
    omega

theorem depth_lower (q : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, q ≤ a) :
    q^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    have ha := h a (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    calc
      _ = q*q^xs.length := by ring
      _ ≤ a*xs.prod := Nat.mul_le_mul ha hs

-- G.7: a joint certificate, not an identification of geometric and zeta zeros.
theorem pell_signature (v : ℚ × ℚ) (hv : TASA.W16_Q v=1) :
    TASA.W16_Q v=1 ∧
    TASA.W16_L v (TASA.W16_sub (TASA.W16_P v) v)+
      TASA.W16_Q (TASA.W16_sub (TASA.W16_P v) v)=0 ∧
    TASA.W16_Q (TASA.W16_P v)=1 := by
  have h := TASA.W16_P_certificate v
  refine ⟨hv,?_,?_⟩
  · rw [h.1,h.2.1]; ring
  · linarith only [hv,h.2.2]

theorem phase_signature (m r X : ℕ) (hp : Nat.Prime r) (hc : Nat.Coprime r m) :
    Reference.capacity m*((X%r:ℕ):ℤ) + (-(Reference.capacity m*((X%r:ℕ):ℤ)))=0 ∧
    Reference.residue (m*r) X+removedResidue m r X=(r:ℤ)*Reference.residue m X := by
  exact ⟨by ring,(paired_residue m r X hp hc).2.2⟩


end
end TASA.Geneze


end


