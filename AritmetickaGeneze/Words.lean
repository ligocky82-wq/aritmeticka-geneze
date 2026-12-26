import AritmetickaGeneze.History
set_option Elab.async false
-- SOURCE ag/extensions/TASAAppendixX/TemporalDuality.lean

section



namespace TASAAppendixX
open TASA

-- X.1: coordinate form for every integral 2 by 2 matrix.
def act (a b c d : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (a*v.1+b*v.2,c*v.1+d*v.2)

def area (v w : ℤ × ℤ) : ℤ := v.1*w.2-v.2*w.1

def form (a b c d : ℤ) (v : ℤ × ℤ) : ℤ :=
  area v (act a b c d v)

theorem X1_area_transport (a b c d : ℤ) (v : ℤ × ℤ) :
    form a b c d (act a b c d v) = (a*d-b*c)*form a b c d v := by
  unfold form area act
  dsimp
  ring

theorem X1_orientation (a b c d : ℤ) (hdet : a*d-b*c = -1)
    (v : ℤ × ℤ) :
    form a b c d (act a b c d v) = -form a b c d v := by
  rw [X1_area_transport, hdet, neg_one_mul]

theorem X1_trace_zero_has_null (a b c d : ℤ)
    (hdet : a*d-b*c = -1) (htr : a+d = 0) :
    ∃ v : ℤ × ℤ, v ≠ (0,0) ∧ form a b c d v = 0 := by
  by_cases ha : a+1 = 0
  · have hd : d+1 ≠ 0 := by omega
    refine ⟨(b,d+1), ?_, ?_⟩
    · intro he
      exact hd (congrArg Prod.snd he)
    · unfold form area act
      dsimp
      linear_combination -b*hdet - b*htr
  · refine ⟨(a+1,c), ?_, ?_⟩
    · intro he
      exact ha (congrArg Prod.fst he)
    · unfold form area act
      dsimp
      linear_combination c*hdet + c*htr

-- X.1: rational roots of the monic characteristic polynomial are integral.
private theorem trace_zero_of_rational_root (t : ℤ) (r : ℚ)
    (hr : r^2 - (t : ℚ)*r - 1 = 0) : t = 0 := by
  let f : Polynomial ℤ :=
    Polynomial.X^2 - (Polynomial.C t * Polynomial.X + Polynomial.C 1)
  have hm : f.Monic := by
    exact Polynomial.monic_X_pow_sub (Polynomial.degree_linear_lt)
  have he : Polynomial.aeval r f = 0 := by
    simp [f]
    linarith only [hr]
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic hm he
  rw [hz] at hr
  change (z : ℚ)^2 - (t : ℚ)*(z : ℚ) - 1 = 0 at hr
  have hi : z^2-t*z-1=0 := by exact_mod_cast hr
  have hp : z*(z-t)=1 := by nlinarith only [hi]
  rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp) with h | h <;> omega

private theorem trace_zero_of_ratio (t u x : ℤ) (hx : x ≠ 0)
    (h : u^2-t*u*x-x^2=0) : t = 0 := by
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  have hq : (u : ℚ)^2-(t : ℚ)*(u : ℚ)*(x : ℚ)-(x : ℚ)^2=0 := by
    exact_mod_cast h
  apply trace_zero_of_rational_root t ((u : ℚ)/(x : ℚ))
  field_simp [hxq]
  linear_combination (x : ℚ) * hq

theorem X1_null_implies_trace_zero (a b c d : ℤ) (hdet : a*d-b*c = -1)
    (v : ℤ × ℤ) (hv : v ≠ (0,0)) (hq : form a b c d v = 0) :
    a+d=0 := by
  rcases v with ⟨x,y⟩
  change x*(c*x+d*y)-y*(a*x+b*y)=0 at hq
  by_cases hx : x=0
  · have hy : y≠0 := by
      intro hy
      exact hv (by simp [hx,hy])
    apply trace_zero_of_ratio (a+d) (c*x+d*y) y hy
    linear_combination c*hq - y^2*hdet
  · apply trace_zero_of_ratio (a+d) (a*x+b*y) x hx
    linear_combination -b*hq - x^2*hdet

theorem X1_classification (a b c d : ℤ) (hdet : a*d-b*c = -1) :
    (∀ v : ℤ × ℤ, form a b c d v = 0 → v=(0,0)) ↔ a+d≠0 := by
  constructor
  · intro h ht
    obtain ⟨v,hv,hq⟩ := X1_trace_zero_has_null a b c d hdet ht
    exact hv (h v hq)
  · intro ht v hq
    by_contra hv
    exact ht (X1_null_implies_trace_zero a b c d hdet v hv hq)

-- X.3: reflect divisibility using the exact order already proved in TASA.
theorem X3_dvd_iff (a b : ℕ) (ha : 0 < a) :
    MPH_N a ∣ MPH_N b ↔ a ∣ b := by
  constructor
  · intro h
    have hr := orderOf_dvd_of_pow_eq_one ((MPH_mod_return_iff _ _).mpr h)
    rwa [MPH_exact_order a ha] at hr
  · exact GC_N_dvd a b

theorem X3_eq_iff (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    MPH_N a = MPH_N b ↔ a = b := by
  constructor
  · intro h
    apply Nat.dvd_antisymm
    · apply (X3_dvd_iff a b ha).mp
      rw [h]
    · apply (X3_dvd_iff b a hb).mp
      rw [h]
  · rintro rfl
    rfl

theorem N_one : MPH_N 1 = 2 := by decide

theorem X3_gcd_iff (a b : ℕ) (ha : 0 < a) (_hb : 0 < b) :
    Nat.gcd (MPH_N a) (MPH_N b) = 2 ↔ Nat.gcd a b = 1 := by
  rw [GC_N_gcd, ← N_one]
  have hg : 0 < Nat.gcd a b := by
    apply Nat.pos_of_ne_zero
    intro hz
    have h := Nat.gcd_dvd_left a b
    rw [hz] at h
    exact (Nat.ne_of_gt ha) (Nat.zero_dvd.mp h)
  exact X3_eq_iff _ _ hg (by decide)

-- X.2: lift the period of the orientation-reversing half-tick.
def halfTick (m : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  !![1,2;1,1]

theorem halfTick_sq (m : ℕ) : halfTick m ^ 2 = MPH_modP m := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [halfTick, MPH_modP, Matrix.mul_apply, Fin.sum_univ_succ]

theorem N_even (n : ℕ) : 2 ∣ MPH_N n := by
  rw [← N_one]
  exact GC_N_dvd 1 n (one_dvd n)

theorem halfTick_order_two : orderOf (halfTick 2) = 2 := by
  have hs : halfTick 2 ^ 2 = 1 := by decide
  have hd := orderOf_dvd_of_pow_eq_one hs
  have hp : 0 < orderOf (halfTick 2) := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hd
    exact (by decide : (2 : ℕ) ≠ 0) (Nat.zero_dvd.mp hd)
  have hle : orderOf (halfTick 2) ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hne : halfTick 2 ≠ 1 := by decide
  have hne1 : orderOf (halfTick 2) ≠ 1 := by
    intro h
    have hh := pow_orderOf_eq_one (halfTick 2)
    rw [h, pow_one] at hh
    exact hne hh
  omega

theorem halfTick_reduce (m : ℕ) (hm : 2 ∣ m) :
    ((ZMod.castHom hm (ZMod 2)).mapMatrix :
      Matrix (Fin 2) (Fin 2) (ZMod m) →+* Matrix (Fin 2) (Fin 2) (ZMod 2))
      (halfTick m) = halfTick 2 := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (ZMod.castHom hm (ZMod 2)) 1 = 1
    exact map_one _
  · change (ZMod.castHom hm (ZMod 2)) 2 = 2
    exact map_natCast _ 2
  · change (ZMod.castHom hm (ZMod 2)) 1 = 1
    exact map_one _
  · change (ZMod.castHom hm (ZMod 2)) 1 = 1
    exact map_one _

theorem X2_return_iff (n k : ℕ) (hn : 0 < n) :
    halfTick (MPH_N n) ^ k = 1 ↔ 2*n ∣ k := by
  constructor
  · intro h
    let f : Matrix (Fin 2) (Fin 2) (ZMod (MPH_N n)) →+*
        Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      (ZMod.castHom (N_even n) (ZMod 2)).mapMatrix
    have hred := congrArg f h
    rw [map_pow, map_one] at hred
    change ((ZMod.castHom (N_even n) (ZMod 2)).mapMatrix
      (halfTick (MPH_N n))) ^ k = 1 at hred
    rw [halfTick_reduce] at hred
    have hd := orderOf_dvd_of_pow_eq_one hred
    rw [halfTick_order_two] at hd
    obtain ⟨j,rfl⟩ := hd
    rw [pow_mul, halfTick_sq] at h
    have hj := orderOf_dvd_of_pow_eq_one h
    rw [MPH_exact_order n hn] at hj
    obtain ⟨l,rfl⟩ := hj
    exact ⟨l, by ring⟩
  · intro h
    obtain ⟨j,rfl⟩ := h
    rw [pow_mul, pow_mul, halfTick_sq]
    have hret := (MPH_mod_return_iff (MPH_N n) n).mpr (dvd_refl _)
    rw [hret, one_pow]

theorem X2_order (n : ℕ) (hn : 0 < n) :
    orderOf (halfTick (MPH_N n)) = 2*n ∧
    orderOf (MPH_modP (MPH_N n)) = n := by
  refine ⟨?_, MPH_exact_order n hn⟩
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((X2_return_iff n (2*n) hn).mpr (dvd_refl _))
  · exact (X2_return_iff n _ hn).mp (pow_orderOf_eq_one _)


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/GenerativeIso.lean

section



namespace TASAAppendixX
open TASA

-- The finite cyclic orbit is represented as the submonoid of powers.
-- Its multiplication is the original matrix multiplication.
def powerAt {A : Type*} [Monoid A] (x : A) (k : ℕ) :
    Submonoid.powers x := ⟨x^k, ⟨k,rfl⟩⟩

theorem powerAt_mul {A : Type*} [Monoid A] (x : A) (i j : ℕ) :
    powerAt x (i+j) = powerAt x i * powerAt x j := by
  apply Subtype.ext
  exact pow_add x i j

theorem powerAt_surjective {A : Type*} [Monoid A] (x : A) :
    Function.Surjective (powerAt x) := by
  rintro ⟨y,⟨k,hk⟩⟩
  exact ⟨k, Subtype.ext hk⟩

-- X.4, uniform in both the half-tick and the full-tick.
def cyclicHom {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x = n) : Multiplicative (ZMod n) →* Submonoid.powers x where
  toFun k := powerAt x (Multiplicative.toAdd k).val
  map_one' := by
    apply Subtype.ext
    change x ^ (0 : ZMod n).val = 1
    simp
  map_mul' k l := by
    apply Subtype.ext
    change x ^ ((Multiplicative.toAdd k + Multiplicative.toAdd l).val) =
      x ^ (Multiplicative.toAdd k).val * x ^ (Multiplicative.toAdd l).val
    rw [ZMod.val_add, ← pow_add]
    simpa only [h] using pow_mod_orderOf x
      ((Multiplicative.toAdd k).val + (Multiplicative.toAdd l).val)

theorem cyclicHom_nat {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) (k : ℕ) :
    cyclicHom x n h (Multiplicative.ofAdd (k : ZMod n)) = powerAt x k := by
  apply Subtype.ext
  change x ^ (k : ZMod n).val = x ^ k
  rw [ZMod.val_natCast]
  simpa only [h] using pow_mod_orderOf x k

theorem cyclicHom_bijective {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) : Function.Bijective (cyclicHom x n h) := by
  constructor
  · intro k l he
    have hh := congrArg Subtype.val he
    change x ^ (Multiplicative.toAdd k).val = x ^ (Multiplicative.toAdd l).val at hh
    have hk : (Multiplicative.toAdd k).val ∈ Set.Iio (orderOf x) := by
      rw [h]
      exact ZMod.val_lt _
    have hl : (Multiplicative.toAdd l).val ∈ Set.Iio (orderOf x) := by
      rw [h]
      exact ZMod.val_lt _
    have hi : Set.InjOn (fun i : ℕ => x^i) (Set.Iio (orderOf x)) :=
      pow_injOn_Iio_orderOf
    change Multiplicative.toAdd k = Multiplicative.toAdd l
    exact ZMod.val_injective n (hi hk hl hh)
  · intro y
    obtain ⟨k,rfl⟩ := powerAt_surjective x y
    exact ⟨Multiplicative.ofAdd (k : ZMod n),cyclicHom_nat x n h k⟩

noncomputable def cyclicIso {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) : Multiplicative (ZMod n) ≃* Submonoid.powers x :=
  MulEquiv.ofBijective (cyclicHom x n h) (cyclicHom_bijective x n h)

theorem cyclicIso_nat {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) (k : ℕ) :
    cyclicIso x n h (Multiplicative.ofAdd (k : ZMod n)) = powerAt x k :=
  cyclicHom_nat x n h k

theorem powerAt_eq_iff {A : Type*} [Monoid A] (x : A) (n : ℕ) [NeZero n]
    (h : orderOf x=n) (i j : ℕ) :
    powerAt x i = powerAt x j ↔ i ≡ j [MOD n] := by
  rw [← cyclicIso_nat x n h i, ← cyclicIso_nat x n h j]
  constructor
  · intro he
    have hh := (cyclicIso x n h).injective he
    exact (ZMod.natCast_eq_natCast_iff i j n).mp hh
  · intro he
    have hh := (ZMod.natCast_eq_natCast_iff i j n).mpr he
    exact congrArg (fun z : ZMod n => cyclicIso x n h (Multiplicative.ofAdd z)) hh

abbrev G (n : ℕ) := Submonoid.powers (MPH_modP (MPH_N n))
abbrev H (n : ℕ) := Submonoid.powers (halfTick (MPH_N n))

noncomputable def Psi (n : ℕ) [NeZero n] : Multiplicative (ZMod n) ≃* G n :=
  cyclicIso _ n (MPH_exact_order n (NeZero.pos n))

noncomputable def Theta (n : ℕ) [NeZero n] [NeZero (2*n)] :
    Multiplicative (ZMod (2*n)) ≃* H n :=
  cyclicIso _ (2*n) (X2_order n (NeZero.pos n)).1

theorem X4_tick (n : ℕ) [NeZero n] (k : ZMod n) :
    Psi n (Multiplicative.ofAdd (k+1)) =
      Psi n (Multiplicative.ofAdd 1) * Psi n (Multiplicative.ofAdd k) := by
  rw [add_comm k 1]
  exact map_mul (Psi n) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd k)

theorem X4_even_embedding (n k : ℕ) :
    halfTick (MPH_N n)^(2*k) = MPH_modP (MPH_N n)^k := by
  rw [pow_mul,halfTick_sq]

-- X.5: actual reduction of the matrix coefficients, not only a relabeling.
def matrixReduction (m n : ℕ) (h : m ∣ n) :
    Matrix (Fin 2) (Fin 2) (ZMod n) →+* Matrix (Fin 2) (Fin 2) (ZMod m) :=
  (ZMod.castHom h (ZMod m)).mapMatrix

theorem matrixReduction_P (m n : ℕ) (h : m ∣ n) :
    matrixReduction m n h (MPH_modP n) = MPH_modP m := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (ZMod.castHom h (ZMod m)) 3 = 3
    exact map_natCast _ 3
  · change (ZMod.castHom h (ZMod m)) 4 = 4
    exact map_natCast _ 4
  · change (ZMod.castHom h (ZMod m)) 2 = 2
    exact map_natCast _ 2
  · change (ZMod.castHom h (ZMod m)) 3 = 3
    exact map_natCast _ 3

def reducePowers {A B : Type*} [Monoid A] [Monoid B] (f : A →* B)
    (x : A) (y : B) (h : f x = y) : Submonoid.powers x →* Submonoid.powers y where
  toFun u := ⟨f u.val, by
    obtain ⟨k,hk⟩ := u.property
    refine ⟨k, ?_⟩
    change y^k = f u.val
    change x^k = u.val at hk
    calc
      y^k = (f x)^k := by rw [h]
      _ = f (x^k) := (map_pow f x k).symm
      _ = f u.val := congrArg f hk⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' u v := Subtype.ext (map_mul f u.val v.val)

theorem reducePowers_nat {A B : Type*} [Monoid A] [Monoid B] (f : A →* B)
    (x : A) (y : B) (h : f x=y) (k : ℕ) :
    reducePowers f x y h (powerAt x k) = powerAt y k := by
  apply Subtype.ext
  change f (x^k) = y^k
  rw [map_pow,h]

def rho (n d : ℕ) (h : d ∣ n) : G n →* G d :=
  reducePowers (matrixReduction (MPH_N d) (MPH_N n) (GC_N_dvd d n h)).toMonoidHom
    _ _ (matrixReduction_P _ _ _)

theorem rho_nat (n d : ℕ) (h : d ∣ n) (k : ℕ) :
    rho n d h (powerAt (MPH_modP (MPH_N n)) k) =
      powerAt (MPH_modP (MPH_N d)) k :=
  reducePowers_nat _ _ _ _ k

theorem X5_surjective (n d : ℕ) (h : d ∣ n) :
    Function.Surjective (rho n d h) := by
  intro u
  obtain ⟨k,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N d)) u
  exact ⟨powerAt (MPH_modP (MPH_N n)) k,rho_nat n d h k⟩

theorem X5_comp (n d c : ℕ) (hd : d ∣ n) (hc : c ∣ d) (u : G n) :
    rho d c hc (rho n d hd u) = rho n c (dvd_trans hc hd) u := by
  obtain ⟨k,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N n)) u
  rw [rho_nat,rho_nat,rho_nat]

theorem X5_identity (n : ℕ) (u : G n) :
    rho n n (dvd_refl n) u = u := by
  obtain ⟨k,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N n)) u
  exact rho_nat n n (dvd_refl n) k

theorem X5_naturality (n d : ℕ) [NeZero n] [NeZero d] (h : d ∣ n) (k : ℕ) :
    rho n d h (Psi n (Multiplicative.ofAdd (k : ZMod n))) =
      Psi d (Multiplicative.ofAdd (k : ZMod d)) := by
  change rho n d h (cyclicIso _ n _ (Multiplicative.ofAdd (k : ZMod n))) =
    cyclicIso _ d _ (Multiplicative.ofAdd (k : ZMod d))
  rw [cyclicIso_nat,cyclicIso_nat,rho_nat]

-- X.5: an exact finite address for every member of a fiber.
noncomputable def X5_fiberAddress (n d : ℕ) (hd : d ∣ n)
    (hpos : 0 < d) (r : Fin d) :
    Fin (n/d) ≃ {k : Fin n // k.val % d = r.val} where
  toFun j := ⟨⟨r.val+d*j.val, by
    calc
      r.val+d*j.val < d+d*j.val := Nat.add_lt_add_right r.isLt _
      _ = d*(j.val+1) := by ring
      _ ≤ d*(n/d) := Nat.mul_le_mul_left d j.isLt
      _ = n := Nat.mul_div_cancel' hd⟩, by
        change (r.val+d*j.val)%d=r.val
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]⟩
  invFun k := ⟨k.val.val/d, by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    rw [Nat.div_mul_cancel hd]
    exact k.val.isLt⟩
  left_inv j := by
    apply Fin.ext
    change (r.val+d*j.val)/d=j.val
    rw [Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt r.isLt,zero_add]
  right_inv k := by
    apply Subtype.ext
    apply Fin.ext
    change r.val+d*(k.val.val/d)=k.val.val
    calc
      r.val+d*(k.val.val/d) = k.val.val % d + d*(k.val.val/d) :=
        congrArg (fun t : ℕ => t+d*(k.val.val/d)) k.property.symm
      _ = k.val.val := Nat.mod_add_div _ _

-- The geometric K20 quotient is a reduction of the same closing orbit.
theorem X5_phase_bridge (k : ZMod 6) :
    matrixReduction 5 (MPH_N 6) (by decide)
      (MPH_modP (MPH_N 6)^k.val) = K20_matrixPower k := by
  rw [map_pow,matrixReduction_P]
  rfl

theorem X5_phase_readout (k : ZMod 6) :
    areaMod 5 (pOrbit 5 k.val) =
      (if K20_reduce k=0 then 0 else if K20_reduce k=1 then 2 else 3) :=
  K20_areaFactors k

-- X.6: compatible addresses have exactly one simultaneous address modulo lcm.
theorem X6_address_CRT (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (r : Fin a) (s : Fin b) (h : r.val ≡ s.val [MOD Nat.gcd a b]) :
    ∃! k : Fin (Nat.lcm a b), k.val % a = r.val ∧ k.val % b = s.val := by
  let k := Nat.chineseRemainder' h
  have hk := k.property
  have hka : k.val % a = r.val := by
    have hh : k.val % a = r.val % a := hk.1
    exact hh.trans (Nat.mod_eq_of_lt r.isLt)
  have hkb : k.val % b = s.val := by
    have hh : k.val % b = s.val % b := hk.2
    exact hh.trans (Nat.mod_eq_of_lt s.isLt)
  refine ⟨⟨k.val,Nat.chineseRemainder'_lt_lcm h ha.ne' hb.ne'⟩,?_,?_⟩
  · constructor
    · change k.val%a=r.val
      exact hka
    · change k.val%b=s.val
      exact hkb
  · intro j hj
    apply Fin.ext
    have hja : j.val ≡ k.val [MOD a] := by
      change j.val % a = k.val % a
      exact hj.1.trans hka.symm
    have hjb : j.val ≡ k.val [MOD b] := by
      change j.val % b = k.val % b
      exact hj.2.trans hkb.symm
    have hl := Nat.mod_lcm hja hjb
    change j.val % Nat.lcm a b = k.val % Nat.lcm a b at hl
    rwa [Nat.mod_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt (Nat.chineseRemainder'_lt_lcm h ha.ne' hb.ne')] at hl

-- Equality of actual matrix powers is exactly congruence of their addresses.
theorem G_address_eq (n : ℕ) [NeZero n] (i j : ℕ) :
    powerAt (MPH_modP (MPH_N n)) i = powerAt (MPH_modP (MPH_N n)) j ↔
      i ≡ j [MOD n] :=
  powerAt_eq_iff _ n (MPH_exact_order n (NeZero.pos n)) i j

-- The full-tick fiber-product reconstruction, with existence and uniqueness
-- stated directly on the two matrix reductions.
theorem X6_reconstruct (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (Nat.gcd a b)] [NeZero (Nat.lcm a b)]
    (u : G a) (v : G b)
    (h : rho a (Nat.gcd a b) (Nat.gcd_dvd_left a b) u =
      rho b (Nat.gcd a b) (Nat.gcd_dvd_right a b) v) :
    ∃! w : G (Nat.lcm a b),
      rho (Nat.lcm a b) a (Nat.dvd_lcm_left a b) w = u ∧
      rho (Nat.lcm a b) b (Nat.dvd_lcm_right a b) w = v := by
  obtain ⟨i,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N a)) u
  obtain ⟨j,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N b)) v
  rw [rho_nat,rho_nat] at h
  have hc := (G_address_eq (Nat.gcd a b) i j).mp h
  let k := Nat.chineseRemainder' hc
  refine ⟨powerAt (MPH_modP (MPH_N (Nat.lcm a b))) k.val,?_,?_⟩
  · constructor
    · exact (rho_nat (Nat.lcm a b) a (Nat.dvd_lcm_left a b) k.val).trans
        ((G_address_eq a _ _).mpr k.property.1)
    · exact (rho_nat (Nat.lcm a b) b (Nat.dvd_lcm_right a b) k.val).trans
        ((G_address_eq b _ _).mpr k.property.2)
  · intro w hw
    obtain ⟨l,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N (Nat.lcm a b))) w
    rw [rho_nat,rho_nat] at hw
    apply (G_address_eq (Nat.lcm a b) _ _).mpr
    exact Nat.mod_lcm
      (((G_address_eq a _ _).mp hw.1).trans k.property.1.symm)
      (((G_address_eq b _ _).mp hw.2).trans k.property.2.symm)


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/GenerativeComposition.lean

section



namespace TASAAppendixX
open TASA

-- The compatible pairs form a submonoid with componentwise multiplication.
def compatiblePairs {A B C : Type*} [Monoid A] [Monoid B] [Monoid C]
    (f : A →* C) (g : B →* C) : Submonoid (A × B) where
  carrier := {u | f u.1=g u.2}
  one_mem' := by change f 1=g 1; rw [map_one,map_one]
  mul_mem' := by
    intro u v hu hv
    change f u.1=g u.2 at hu
    change f v.1=g v.2 at hv
    change f (u.1*v.1)=g (u.2*v.2)
    rw [map_mul,map_mul,hu,hv]

def pairReduction {A B C D : Type*} [Monoid A] [Monoid B] [Monoid C] [Monoid D]
    (f : A →* C) (g : B →* C) (l : D →* A) (r : D →* B)
    (h : ∀ w, f (l w)=g (r w)) : D →* compatiblePairs f g where
  toFun w := ⟨(l w,r w),h w⟩
  map_one' := by
    apply Subtype.ext
    exact Prod.ext (map_one l) (map_one r)
  map_mul' u v := by
    apply Subtype.ext
    exact Prod.ext (map_mul l u v) (map_mul r u v)

theorem pairReduction_bijective {A B C D : Type*} [Monoid A] [Monoid B]
    [Monoid C] [Monoid D] (f : A →* C) (g : B →* C) (l : D →* A)
    (r : D →* B) (h : ∀ w, f (l w)=g (r w))
    (hr : ∀ u v, f u=g v → ∃! w : D, l w=u ∧ r w=v) :
    Function.Bijective (pairReduction f g l r h) := by
  constructor
  · intro x y he
    have hh := congrArg Subtype.val he
    change (l x,r x)=(l y,r y) at hh
    obtain ⟨w,_,hw⟩ := hr (l x) (r x) (h x)
    exact (hw x ⟨rfl,rfl⟩).trans
      (hw y ⟨(congrArg Prod.fst hh).symm,(congrArg Prod.snd hh).symm⟩).symm
  · rintro ⟨⟨u,v⟩,huv⟩
    obtain ⟨w,hw,_⟩ := hr u v huv
    exact ⟨w,Subtype.ext (Prod.ext hw.1 hw.2)⟩

noncomputable def pairIso {A B C D : Type*} [Monoid A] [Monoid B]
    [Monoid C] [Monoid D] (f : A →* C) (g : B →* C) (l : D →* A)
    (r : D →* B) (h : ∀ w, f (l w)=g (r w))
    (hr : ∀ u v, f u=g v → ∃! w : D, l w=u ∧ r w=v) :
    D ≃* compatiblePairs f g :=
  MulEquiv.ofBijective (pairReduction f g l r h)
    (pairReduction_bijective f g l r h hr)

-- The full-tick isomorphism is literally induced by the two matrix reductions.
noncomputable def X6_fullIso (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (Nat.gcd a b)] [NeZero (Nat.lcm a b)] :
    G (Nat.lcm a b) ≃* compatiblePairs
      (rho a (Nat.gcd a b) (Nat.gcd_dvd_left a b))
      (rho b (Nat.gcd a b) (Nat.gcd_dvd_right a b)) :=
  pairIso _ _ (rho (Nat.lcm a b) a (Nat.dvd_lcm_left a b))
    (rho (Nat.lcm a b) b (Nat.dvd_lcm_right a b))
    (fun w => (X5_comp _ _ _ _ _ w).trans (X5_comp _ _ _ _ _ w).symm)
    (X6_reconstruct a b)

theorem matrixReduction_T (m n : ℕ) (h : m∣n) :
    matrixReduction m n h (halfTick n)=halfTick m := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (ZMod.castHom h (ZMod m)) 1=1
    exact map_one _
  · change (ZMod.castHom h (ZMod m)) 2=2
    exact map_natCast _ 2
  · change (ZMod.castHom h (ZMod m)) 1=1
    exact map_one _
  · change (ZMod.castHom h (ZMod m)) 1=1
    exact map_one _

def rhoHalf (n d : ℕ) (h : d∣n) : H n →* H d :=
  reducePowers (matrixReduction (MPH_N d) (MPH_N n) (GC_N_dvd d n h)).toMonoidHom
    _ _ (matrixReduction_T _ _ _)

theorem rhoHalf_nat (n d : ℕ) (h : d∣n) (k : ℕ) :
    rhoHalf n d h (powerAt (halfTick (MPH_N n)) k)=
      powerAt (halfTick (MPH_N d)) k :=
  reducePowers_nat _ _ _ _ k

theorem X5_half_surjective (n d : ℕ) (h : d∣n) : Function.Surjective (rhoHalf n d h) := by
  intro u
  obtain ⟨k,rfl⟩ := powerAt_surjective (halfTick (MPH_N d)) u
  exact ⟨powerAt (halfTick (MPH_N n)) k,rhoHalf_nat n d h k⟩

theorem X5_half_comp (n d c : ℕ) (hd : d∣n) (hc : c∣d) (u : H n) :
    rhoHalf d c hc (rhoHalf n d hd u)=rhoHalf n c (dvd_trans hc hd) u := by
  obtain ⟨k,rfl⟩ := powerAt_surjective (halfTick (MPH_N n)) u
  rw [rhoHalf_nat,rhoHalf_nat,rhoHalf_nat]

theorem X5_half_naturality (n d : ℕ) [NeZero n] [NeZero d]
    [NeZero (2*n)] [NeZero (2*d)] (h : d∣n) (k : ℕ) :
    rhoHalf n d h (Theta n (Multiplicative.ofAdd (k : ZMod (2*n)))) =
      Theta d (Multiplicative.ofAdd (k : ZMod (2*d))) := by
  change rhoHalf n d h (cyclicIso _ (2*n) _ (Multiplicative.ofAdd (k : ZMod (2*n)))) =
    cyclicIso _ (2*d) _ (Multiplicative.ofAdd (k : ZMod (2*d)))
  rw [cyclicIso_nat,cyclicIso_nat,rhoHalf_nat]

theorem H_address_eq (n : ℕ) [NeZero n] [NeZero (2*n)] (i j : ℕ) :
    powerAt (halfTick (MPH_N n)) i=powerAt (halfTick (MPH_N n)) j ↔
      i ≡ j [MOD (2*n)] :=
  powerAt_eq_iff _ (2*n) (X2_order n (NeZero.pos n)).1 i j

theorem X6_half_reconstruct (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (Nat.gcd a b)] [NeZero (Nat.lcm a b)]
    [NeZero (2*a)] [NeZero (2*b)] [NeZero (2*Nat.gcd a b)]
    [NeZero (2*Nat.lcm a b)] (u : H a) (v : H b)
    (h : rhoHalf a (Nat.gcd a b) (Nat.gcd_dvd_left a b) u =
      rhoHalf b (Nat.gcd a b) (Nat.gcd_dvd_right a b) v) :
    ∃! w : H (Nat.lcm a b),
      rhoHalf (Nat.lcm a b) a (Nat.dvd_lcm_left a b) w=u ∧
      rhoHalf (Nat.lcm a b) b (Nat.dvd_lcm_right a b) w=v := by
  obtain ⟨i,rfl⟩ := powerAt_surjective (halfTick (MPH_N a)) u
  obtain ⟨j,rfl⟩ := powerAt_surjective (halfTick (MPH_N b)) v
  rw [rhoHalf_nat,rhoHalf_nat] at h
  have hc := (H_address_eq (Nat.gcd a b) i j).mp h
  have hc' : i ≡ j [MOD Nat.gcd (2*a) (2*b)] := by
    rw [Nat.gcd_mul_left]
    exact hc
  let k := Nat.chineseRemainder' hc'
  refine ⟨powerAt (halfTick (MPH_N (Nat.lcm a b))) k.val,?_,?_⟩
  · constructor
    · exact (rhoHalf_nat (Nat.lcm a b) a (Nat.dvd_lcm_left a b) k.val).trans
        ((H_address_eq a _ _).mpr k.property.1)
    · exact (rhoHalf_nat (Nat.lcm a b) b (Nat.dvd_lcm_right a b) k.val).trans
        ((H_address_eq b _ _).mpr k.property.2)
  · intro w hw
    obtain ⟨l,rfl⟩ := powerAt_surjective (halfTick (MPH_N (Nat.lcm a b))) w
    rw [rhoHalf_nat,rhoHalf_nat] at hw
    apply (H_address_eq (Nat.lcm a b) _ _).mpr
    have hh := Nat.mod_lcm
      (((H_address_eq a _ _).mp hw.1).trans k.property.1.symm)
      (((H_address_eq b _ _).mp hw.2).trans k.property.2.symm)
    rwa [Nat.lcm_mul_left] at hh

noncomputable def X6_halfIso (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (Nat.gcd a b)] [NeZero (Nat.lcm a b)]
    [NeZero (2*a)] [NeZero (2*b)] [NeZero (2*Nat.gcd a b)]
    [NeZero (2*Nat.lcm a b)] :
    H (Nat.lcm a b) ≃* compatiblePairs
      (rhoHalf a (Nat.gcd a b) (Nat.gcd_dvd_left a b))
      (rhoHalf b (Nat.gcd a b) (Nat.gcd_dvd_right a b)) :=
  pairIso _ _ (rhoHalf (Nat.lcm a b) a (Nat.dvd_lcm_left a b))
    (rhoHalf (Nat.lcm a b) b (Nat.dvd_lcm_right a b))
    (fun w => (X5_half_comp _ _ _ _ _ w).trans (X5_half_comp _ _ _ _ _ w).symm)
    (X6_half_reconstruct a b)

-- The common half-tick retains the parity even for coprime indices.
theorem X6_half_coprime_phase (a b : ℕ) (hc : Nat.Coprime a b) (i j : ℕ) :
    (i ≡ j [MOD Nat.gcd (2*a) (2*b)]) ↔ i ≡ j [MOD 2] := by
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]

-- Exact finite addresses of a cyclic matrix orbit.
noncomputable def powerFinEquiv {A : Type*} [Monoid A] (x : A) (n : ℕ)
    [NeZero n] (h : orderOf x=n) : Fin n ≃ Submonoid.powers x :=
  Equiv.ofBijective (fun k : Fin n => powerAt x k.val) (by
    constructor
    · intro i j he
      apply Fin.ext
      have hh := (powerAt_eq_iff x n h i.val j.val).mp he
      change i.val%n=j.val%n at hh
      simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hh
    · intro u
      obtain ⟨k,rfl⟩ := powerAt_surjective x u
      exact ⟨⟨k%n,Nat.mod_lt k (NeZero.pos n)⟩,
        (powerAt_eq_iff x n h (k%n) k).mpr (Nat.mod_modEq k n)⟩)

theorem powerFinEquiv_apply {A : Type*} [Monoid A] (x : A) (n : ℕ)
    [NeZero n] (h : orderOf x=n) (k : Fin n) :
    powerFinEquiv x n h k=powerAt x k.val := rfl

-- Transport an address fiber to the actual fiber of a multiplicative reduction.
noncomputable def orbitFiberEquiv {A B : Type*} [Monoid A] [Monoid B]
    (x : A) (y : B) (n d : ℕ) [NeZero n] [NeZero d]
    (hx : orderOf x=n) (hy : orderOf y=d) (hd : d∣n)
    (f : Submonoid.powers x →* Submonoid.powers y)
    (hf : ∀ k : ℕ, f (powerAt x k)=powerAt y k)
    (r : Fin d) : Fin (n/d) ≃ {u : Submonoid.powers x // f u=powerAt y r.val} :=
  (X5_fiberAddress n d hd (NeZero.pos d) r).trans
    (Equiv.ofBijective
      (fun k : {k : Fin n // k.val % d=r.val} =>
        (⟨powerAt x k.val.val,by
          rw [hf]
          apply (powerAt_eq_iff y d hy _ _).mpr
          change k.val.val%d=r.val%d
          rw [Nat.mod_eq_of_lt r.isLt]
          exact k.property⟩ :
          {u : Submonoid.powers x // f u=powerAt y r.val}))
      (by
        constructor
        · intro i j he
          apply Subtype.ext
          apply Fin.ext
          have hh := congrArg Subtype.val he
          have hm := (powerAt_eq_iff x n hx i.val.val j.val.val).mp hh
          change i.val.val%n=j.val.val%n at hm
          simpa only [Nat.mod_eq_of_lt i.val.isLt,Nat.mod_eq_of_lt j.val.isLt] using hm
        · intro u
          let e := powerFinEquiv x n hx
          let k := e.symm u.val
          have hk : powerAt x k.val=u.val := e.apply_symm_apply u.val
          have hred : powerAt y k.val=powerAt y r.val := by
            rw [← hf,hk]
            exact u.property
          have hm := (powerAt_eq_iff y d hy _ _).mp hred
          change k.val%d=r.val%d at hm
          rw [Nat.mod_eq_of_lt r.isLt] at hm
          exact ⟨⟨k,hm⟩,Subtype.ext hk⟩))

theorem orbitFiber_card {A B : Type*} [Monoid A] [Monoid B]
    (x : A) (y : B) (n d : ℕ) [NeZero n] [NeZero d]
    (hx : orderOf x=n) (hy : orderOf y=d) (hd : d∣n)
    (f : Submonoid.powers x →* Submonoid.powers y)
    (hf : ∀ k : ℕ, f (powerAt x k)=powerAt y k) (v : Submonoid.powers y) :
    Nat.card {u : Submonoid.powers x // f u=v}=n/d := by
  let e := powerFinEquiv y d hy
  let r := e.symm v
  have hr : powerAt y r.val=v := e.apply_symm_apply v
  rw [← hr]
  exact (Nat.card_congr (orbitFiberEquiv x y n d hx hy hd f hf r).symm).trans
    (by rw [Nat.card_eq_fintype_card,Fintype.card_fin])

theorem X5_full_card (n d : ℕ) [NeZero n] [NeZero d] (h : d∣n) (v : G d) :
    Nat.card {u : G n // rho n d h u=v}=n/d :=
  orbitFiber_card _ _ n d (MPH_exact_order n (NeZero.pos n))
    (MPH_exact_order d (NeZero.pos d)) h (rho n d h) (rho_nat n d h) v

theorem X5_half_card (n d : ℕ) [NeZero n] [NeZero d]
    [NeZero (2*n)] [NeZero (2*d)] (h : d∣n) (v : H d) :
    Nat.card {u : H n // rhoHalf n d h u=v}=n/d := by
  have he := orbitFiber_card (halfTick (MPH_N n)) (halfTick (MPH_N d)) (2*n) (2*d)
    (X2_order n (NeZero.pos n)).1 (X2_order d (NeZero.pos d)).1
    (Nat.mul_dvd_mul_left 2 h) (rhoHalf n d h) (rhoHalf_nat n d h) v
  rw [Nat.mul_div_mul_left _ _ (by decide : 0<2)] at he
  exact he

theorem X5_orbit_card (n : ℕ) [NeZero n] [NeZero (2*n)] :
    Nat.card (G n)=n ∧ Nat.card (H n)=2*n := by
  exact ⟨(Nat.card_congr (powerFinEquiv _ n
      (MPH_exact_order n (NeZero.pos n))).symm).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_fin]),
    (Nat.card_congr (powerFinEquiv _ (2*n)
      (X2_order n (NeZero.pos n)).1).symm).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_fin])⟩

theorem X7_zoom_fiber_card (M p : ℕ) [NeZero M] [NeZero (M*p)] (_hp : p.Prime)
    (v : G M) : Nat.card {u : G (M*p) // rho (M*p) M (dvd_mul_right M p) u=v}=p := by
  rw [X5_full_card,Nat.mul_div_cancel_left p (NeZero.pos M)]


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/PrimeZoom.lean

section



namespace TASAAppendixX
open TASA

-- The zero address is included: the modulus-one raster has one retained node.
theorem pell_survives_iff (M a : ℕ) (hM : 0 < M) :
    Nat.gcd (MPH_N a) (MPH_N M) = 2 ↔ Nat.Coprime M a := by
  by_cases ha : a = 0
  · subst a
    rw [show MPH_N 0 = 0 by decide, Nat.gcd_zero_left, ← N_one,
      X3_eq_iff M 1 hM (by decide)]
    simp [Nat.Coprime]
  · rw [X3_gcd_iff a M (Nat.pos_of_ne_zero ha) hM]
    change Nat.gcd a M = 1 ↔ Nat.gcd M a = 1
    rw [Nat.gcd_comm a M]

def occupancy (M a : ℕ) : ℕ := if Nat.Coprime M a then 1 else 0

def pellOccupancy (M a : ℕ) : ℕ :=
  if Nat.gcd (MPH_N a) (MPH_N M) = 2 then 1 else 0

theorem X7_occupancy_bridge (M a : ℕ) (hM : 0 < M) :
    pellOccupancy M a = occupancy M a := by
  simp only [pellOccupancy, occupancy, pell_survives_iff M a hM]

def retained (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun a => Nat.gcd (MPH_N a) (MPH_N M) = 2)

theorem X7_retained_count (M : ℕ) (hM : 0 < M) :
    (retained M).card = M.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [retained, Finset.mem_filter, pell_survives_iff M a hM]

theorem X7_count_zoom (M p : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    (retained (M*p)).card = (p-1)*(retained M).card := by
  rw [X7_retained_count _ (Nat.mul_pos hM hp.pos), X7_retained_count M hM,
    Nat.totient_mul hc, Nat.totient_prime hp, mul_comm]

def removedBranch (M p a : ℕ) : ℕ :=
  if p ∣ a then occupancy M (a/p) else 0

-- Pointwise conservation: a retained node is either retained again or removed.
theorem X7_split_conservation (M p a : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    occupancy (M*p) a + removedBranch M p a = occupancy M a := by
  by_cases hd : p ∣ a
  · obtain ⟨k,rfl⟩ := hd
    have hno : ¬ Nat.Coprime p (p*k) :=
      fun h => (hp.coprime_iff_not_dvd.mp h) (dvd_mul_right p k)
    have hiff : Nat.Coprime M (p*k) ↔ Nat.Coprime M k := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨And.right, fun h => ⟨hc,h⟩⟩
    simp [occupancy, removedBranch, Nat.coprime_mul_iff_left, hno,
      hiff, Nat.mul_div_cancel_left k hp.pos]
  · have hpa : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hd
    have he : Nat.Coprime (M*p) a ↔ Nat.Coprime M a := by
      exact Nat.coprime_mul_iff_left.trans ⟨And.left,fun h => ⟨h,hpa⟩⟩
    unfold occupancy removedBranch
    rw [if_neg hd,add_zero]
    by_cases hm : Nat.Coprime M a
    · rw [if_pos hm,if_pos (he.mpr hm)]
    · rw [if_neg hm,if_neg (fun h => hm (he.mp h))]

theorem X7_split (M p a : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    occupancy (M*p) a = occupancy M a - removedBranch M p a := by
  have h := X7_split_conservation M p a hp hc
  omega

theorem X7_pell_split (M p a : ℕ) (hM : 0<M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    pellOccupancy (M*p) a =
      pellOccupancy M a - (if p ∣ a then pellOccupancy M (a/p) else 0) := by
  simp only [X7_occupancy_bridge _ _ (Nat.mul_pos hM hp.pos),
    X7_occupancy_bridge M _ hM]
  exact X7_split M p a hp hc

-- Exact one removed lift in each retained address fiber.
theorem X7_unique_removed_lift (M p : ℕ) (hM : 0<M) (hp : p.Prime)
    (hc : Nat.Coprime M p) (r : Fin M) :
    ∃! k : Fin (M*p), k.val % M = r.val ∧ p ∣ k.val := by
  let k := Nat.chineseRemainder hc r.val 0
  have hk := k.property
  have hka : k.val % M = r.val := by
    have hh : k.val % M = r.val % M := hk.1
    exact hh.trans (Nat.mod_eq_of_lt r.isLt)
  have hkp : p ∣ k.val := Nat.modEq_zero_iff_dvd.mp hk.2
  have hkl := Nat.chineseRemainder_lt_mul hc r.val 0 hM.ne' hp.ne_zero
  refine ⟨⟨k.val,hkl⟩,⟨hka,hkp⟩,?_⟩
  intro j hj
  apply Fin.ext
  have hja : j.val ≡ k.val [MOD M] := by
    change j.val%M=k.val%M
    exact hj.1.trans hka.symm
  have hjb : j.val ≡ k.val [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr hj.2).trans hk.2.symm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hja,hjb⟩
  change j.val%(M*p)=k.val%(M*p) at h
  rwa [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt hkl] at h

-- X.8: a prime period has no proper nontrivial return divisor.
theorem X8_prime_return (n : ℕ) (hn : 2≤n) :
    n.Prime ↔ ∀ d : ℕ, 2≤d → MPH_N d ∣ MPH_N n → d=n := by
  constructor
  · intro hp d hd h
    exact (Nat.dvd_prime_two_le hp hd).mp
      ((X3_dvd_iff d n (by omega)).mp h)
  · intro h
    apply Nat.prime_def_lt'.mpr
    refine ⟨hn, ?_⟩
    intro d hd hlt hdvd
    exact (ne_of_lt hlt) (h d hd (GC_N_dvd d n hdvd))

-- X.9: choose the least new Pell-admissible address, without a prime list.
theorem nextAddress_exists (M : ℕ) (hM : 0<M) :
    ∃ a : ℕ, 2≤a ∧ Nat.gcd (MPH_N a) (MPH_N M)=2 := by
  refine ⟨M+1,by omega, (pell_survives_iff M (M+1) hM).mpr ?_⟩
  have h : Nat.Coprime M (M*1+1) :=
    (Nat.coprime_mul_left_add_right M 1 1).mpr (by simp)
  rw [mul_one] at h
  exact h

noncomputable def nextAddress (M : ℕ) (hM : 0<M) : ℕ :=
  Nat.find (nextAddress_exists M hM)

theorem X9_next_spec (M : ℕ) (hM : 0<M) :
    2≤nextAddress M hM ∧
      Nat.gcd (MPH_N (nextAddress M hM)) (MPH_N M)=2 :=
  Nat.find_spec (nextAddress_exists M hM)

theorem X9_next_minimal (M : ℕ) (hM : 0<M) (a : ℕ)
    (ha : 2≤a) (hc : Nat.Coprime M a) : nextAddress M hM ≤ a :=
  Nat.find_min' (nextAddress_exists M hM)
    ⟨ha,(pell_survives_iff M a hM).mpr hc⟩

theorem X9_next_coprime (M : ℕ) (hM : 0<M) :
    Nat.Coprime M (nextAddress M hM) :=
  (pell_survives_iff M _ hM).mp (X9_next_spec M hM).2

theorem X9_next_prime (M : ℕ) (hM : 0<M) : (nextAddress M hM).Prime := by
  apply Nat.prime_def_lt'.mpr
  refine ⟨(X9_next_spec M hM).1,?_⟩
  intro d hd hlt hdvd
  have hc : Nat.Coprime M d := (X9_next_coprime M hM).of_dvd_right hdvd
  exact (not_le_of_gt hlt) (X9_next_minimal M hM d hd hc)

theorem X9_no_skip (M : ℕ) (hM : 0<M) (q : ℕ) (hq : q.Prime)
    (hlt : q<nextAddress M hM) : q ∣ M := by
  by_contra hn
  have hc := (hq.coprime_iff_not_dvd.mpr hn).symm
  exact (not_le_of_gt hlt) (X9_next_minimal M hM q hq.two_le hc)

theorem X9_next_new (M : ℕ) (hM : 0<M) : ¬ nextAddress M hM ∣ M :=
  (X9_next_prime M hM).coprime_iff_not_dvd.mp (X9_next_coprime M hM).symm

-- Recursion from the single modulus M=1; each step preserves positivity.
noncomputable def nextLevel (s : {M : ℕ // 0<M}) : {M : ℕ // 0<M} :=
  ⟨s.val * nextAddress s.val s.property,
    Nat.mul_pos s.property (X9_next_prime s.val s.property).pos⟩

noncomputable def zoomLevel : ℕ → {M : ℕ // 0<M}
  | 0 => ⟨1,by decide⟩
  | k+1 => nextLevel (zoomLevel k)

noncomputable def zoomPrime (k : ℕ) : ℕ :=
  nextAddress (zoomLevel k).val (zoomLevel k).property

theorem X9_zoom_prime (k : ℕ) : (zoomPrime k).Prime :=
  X9_next_prime _ _

theorem X9_zoom_mul (k : ℕ) :
    (zoomLevel (k+1)).val = (zoomLevel k).val * zoomPrime k := rfl

theorem X9_zoom_increasing (k : ℕ) : zoomPrime k < zoomPrime (k+1) := by
  by_contra hn
  have hle : zoomPrime (k+1) ≤ zoomPrime k := Nat.le_of_not_gt hn
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hd : zoomPrime (k+1) ∣ (zoomLevel k).val :=
      X9_no_skip _ _ _ (X9_zoom_prime (k+1)) hlt
    have hd' : zoomPrime (k+1) ∣ (zoomLevel (k+1)).val := by
      rw [X9_zoom_mul]
      exact dvd_mul_of_dvd_left hd _
    exact X9_next_new _ _ hd'
  · have hd : zoomPrime (k+1) ∣ (zoomLevel (k+1)).val := by
      rw [X9_zoom_mul,heq]
      exact dvd_mul_left _ _
    exact X9_next_new _ _ hd

-- Completeness and history of the generated sequence.
theorem X9_zoom_strict : StrictMono zoomPrime :=
  strictMono_nat_of_lt_succ X9_zoom_increasing

theorem X9_zoom_lower (k : ℕ) : k+2 ≤ zoomPrime k := by
  induction k with
  | zero => exact (X9_zoom_prime 0).two_le
  | succ k ih =>
    have h := X9_zoom_increasing k
    omega

theorem X9_level_prime_factors (q : ℕ) (hq : q.Prime) (k : ℕ) :
    q ∣ (zoomLevel k).val ↔ ∃ j < k, zoomPrime j = q := by
  induction k with
  | zero =>
    change q ∣ 1 ↔ ∃ j < 0, zoomPrime j = q
    simp [hq.not_dvd_one]
  | succ k ih =>
    rw [X9_zoom_mul,hq.dvd_mul,ih,Nat.prime_dvd_prime_iff_eq hq (X9_zoom_prime k)]
    constructor
    · rintro (⟨j,hj,he⟩ | he)
      · exact ⟨j,by omega,he⟩
      · exact ⟨k,by omega,he.symm⟩
    · rintro ⟨j,hj,he⟩
      by_cases hjk : j<k
      · exact Or.inl ⟨j,hjk,he⟩
      · have hj' : j=k := by omega
        exact Or.inr (hj' ▸ he).symm

theorem X9_all_primes (q : ℕ) (hq : q.Prime) :
    ∃ k : ℕ, zoomPrime k = q := by
  have h : q<zoomPrime q := by
    have hh := X9_zoom_lower q
    omega
  have hd : q ∣ (zoomLevel q).val :=
    X9_no_skip _ _ q hq h
  obtain ⟨j,_,hj⟩ := (X9_level_prime_factors q hq q).mp hd
  exact ⟨j,hj⟩

theorem X9_first_removed_branch (a : ℕ) (ha : 2≤a) :
    ∃ k : ℕ, zoomPrime k = a.minFac ∧
      removedBranch (zoomLevel k).val (zoomPrime k) a = 1 ∧
      ∀ j < k, removedBranch (zoomLevel j).val (zoomPrime j) a = 0 := by
  have hp := Nat.minFac_prime (by omega : a≠1)
  obtain ⟨k,hk⟩ := X9_all_primes a.minFac hp
  have hc : Nat.Coprime (zoomLevel k).val a := by
    by_contra hn
    obtain ⟨q,hq,hqM,hqa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨j,hj,hjq⟩ := (X9_level_prime_factors q hq k).mp hqM
    have hlt := X9_zoom_strict hj
    rw [hjq,hk] at hlt
    exact (not_le_of_gt hlt) (Nat.minFac_le_of_dvd hq.two_le hqa)
  have hd : zoomPrime k ∣ a := by rw [hk]; exact Nat.minFac_dvd a
  have hdiv : a / zoomPrime k ∣ a := Nat.div_dvd_of_dvd hd
  have hco := hc.of_dvd_right hdiv
  refine ⟨k,hk,?_,?_⟩
  · simp only [removedBranch,if_pos hd,occupancy,if_pos hco]
  · intro j hj
    have hlt := X9_zoom_strict hj
    rw [hk] at hlt
    have hn : ¬ zoomPrime j ∣ a := by
      intro hd'
      exact (not_le_of_gt hlt) (Nat.minFac_le_of_dvd (X9_zoom_prime j).two_le hd')
    simp only [removedBranch,if_neg hn]

-- X.15: no fixed finite address period can decide primality.
theorem X15_collision (L : ℕ) (hL : 0<L) :
    ∃ p c : ℕ, p.Prime ∧ ¬c.Prime ∧ p ≡ c [MOD L] := by
  refine ⟨2,2*(L+1),Nat.prime_two,?_,?_⟩
  · intro hp
    have h : 2 ∣ 2*(L+1) := dvd_mul_right _ _
    have he := (Nat.dvd_prime_two_le hp (by decide : 2≤(2:ℕ))).mp h
    omega
  · apply (Nat.modEq_iff_dvd' (by omega : 2≤2*(L+1))).mpr
    exact ⟨2,by omega⟩

theorem X15_no_fixed_period (L : ℕ) (hL : 0<L) (f : Fin L → Prop)
    (h : ∀ a : ℕ, a.Prime ↔ f ⟨a%L,Nat.mod_lt a hL⟩) : False := by
  obtain ⟨p,c,hp,hc,he⟩ := X15_collision L hL
  have hf : (⟨p%L,Nat.mod_lt p hL⟩ : Fin L) = ⟨c%L,Nat.mod_lt c hL⟩ :=
    Fin.ext he
  apply hc
  apply (h c).mpr
  rw [← hf]
  exact (h p).mp hp

-- Same two addresses in all matrix registers having a common period L.
theorem X15_matrix_collision (m L : ℕ) (h : MPH_modP m ^ L = 1) :
    MPH_modP m ^ 2 = MPH_modP m ^ (2*(L+1)) := by
  rw [show 2*(L+1)=2+L*2 by omega,pow_add,pow_mul,h,one_pow,mul_one]


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/PhaseResidual.lean

section



namespace TASAAppendixX
open scoped BigOperators

-- Prefix of the binary raster, counting positive addresses only.
def countNodes (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | X+1 => countNodes M X + occupancy M (X+1)

theorem occupancy_period (M a : ℕ) :
    occupancy M (M+a) = occupancy M a := by
  simp only [occupancy, Nat.Coprime, Nat.gcd_self_add_right]

theorem countNodes_sum (M X : ℕ) :
    countNodes M X + occupancy M 0 =
      ∑ a ∈ Finset.range (X+1), occupancy M a := by
  induction X with
  | zero => simp [countNodes]
  | succ X ih =>
    rw [countNodes,Finset.sum_range_succ,← ih]
    omega

theorem countNodes_cycle (M : ℕ) : countNodes M M = M.totient := by
  have h := countNodes_sum M M
  rw [Finset.sum_range_succ,show occupancy M M = occupancy M 0 by
    simpa only [add_zero] using occupancy_period M 0] at h
  have hs : (∑ a ∈ Finset.range M, occupancy M a) = M.totient := by
    rw [Nat.totient_eq_card_coprime]
    unfold occupancy
    rw [← Finset.sum_filter]
    simp
  rw [hs] at h
  omega

theorem countNodes_add_period (M X : ℕ) :
    countNodes M (M+X)=M.totient+countNodes M X := by
  induction X with
  | zero => simp [countNodes,countNodes_cycle]
  | succ X ih =>
    change countNodes M (M+X) + occupancy M (M+(X+1)) =
      M.totient+(countNodes M X+occupancy M (X+1))
    rw [occupancy_period,ih]
    omega

theorem countNodes_blocks (M k r : ℕ) :
    countNodes M (M*k+r)=k*M.totient+countNodes M r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M*(k+1)+r=M+(M*k+r) by ring,countNodes_add_period,ih]
    ring

-- X.10: exact periodic decomposition in the quotient and the remainder.
theorem X10_count (M X : ℕ) :
    countNodes M X = (X/M)*M.totient + countNodes M (X%M) := by
  calc
    countNodes M X = countNodes M (M*(X/M)+X%M) :=
      congrArg (countNodes M) (Nat.div_add_mod X M).symm
    _ = _ := countNodes_blocks M (X/M) (X%M)

def residual (M X : ℕ) : ℤ :=
  (M : ℤ)*(countNodes M X : ℤ)-(M.totient : ℤ)*(X : ℤ)

def density (M : ℕ) : ℚ := (M.totient : ℚ)/(M : ℚ)
def phaseError (M X : ℕ) : ℚ := (residual M X : ℚ)/(M : ℚ)

theorem X10_residual_period (M X : ℕ) : residual M (M+X)=residual M X := by
  unfold residual
  rw [countNodes_add_period]
  push_cast
  ring

theorem X10_residual_mod (M X : ℕ) : residual M X=residual M (X%M) := by
  unfold residual
  rw [X10_count M X]
  have h : (X : ℤ)=(M : ℤ)*((X/M : ℕ) : ℤ)+((X%M : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod X M).symm
  push_cast only [Nat.cast_add, Nat.cast_mul]
  linear_combination -(M.totient : ℤ)*h

theorem X10_density_balance (M X : ℕ) (hM : 0<M) :
    (countNodes M X : ℚ)=density M*(X : ℚ)+phaseError M X := by
  have hm : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
  unfold density phaseError residual
  push_cast
  field_simp [hm]

theorem X10_residual_step (M X : ℕ) :
    residual M (X+1)-residual M X+(M.totient : ℤ) =
      (M : ℤ)*(occupancy M (X+1) : ℤ) := by
  unfold residual
  rw [countNodes]
  push_cast
  ring

theorem X10_residual_inverse (M X : ℕ) (hM : 0<M) :
    (residual M (X+1)-residual M X+(M.totient : ℤ))/(M : ℤ) =
      (occupancy M (X+1) : ℤ) := by
  rw [X10_residual_step]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hM.ne')

theorem X10_density_zoom (M p : ℕ) (hM : 0<M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    density (M*p)=density M*(1-1/(p : ℚ)) := by
  have hm : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
  have hpn : (p : ℚ)≠0 := by exact_mod_cast hp.ne_zero
  unfold density
  rw [Nat.totient_mul hc,Nat.totient_prime hp]
  push_cast [hp.one_lt.le]
  field_simp

-- X.11: exact sum of the removed branch.
theorem X11_count_conservation (M p X : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    countNodes (M*p) X + countNodes M (X/p) = countNodes M X := by
  induction X with
  | zero => simp [countNodes]
  | succ X ih =>
    have hsplit := X7_split_conservation M p (X+1) hp hc
    by_cases hd : p ∣ X+1
    · rw [Nat.succ_div_of_dvd hd]
      simp only [countNodes] at ⊢
      simp only [removedBranch,if_pos hd,Nat.succ_div_of_dvd hd] at hsplit
      omega
    · rw [Nat.succ_div_of_not_dvd hd]
      simp only [countNodes] at ⊢
      simp only [removedBranch,if_neg hd,add_zero] at hsplit
      omega

theorem X11_count_zoom (M p X : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    countNodes (M*p) X = countNodes M X-countNodes M (X/p) := by
  have h := X11_count_conservation M p X hp hc
  omega

theorem X11_residual_zoom (M p X : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    residual (M*p) X = (p : ℤ)*(residual M X-residual M (X/p))+
      (M.totient : ℤ)*((X%p : ℕ) : ℤ) := by
  have hs : (countNodes (M*p) X : ℤ)+(countNodes M (X/p) : ℤ)=
      (countNodes M X : ℤ) := by exact_mod_cast X11_count_conservation M p X hp hc
  have hq : (p : ℤ)*((X/p : ℕ) : ℤ)+((X%p : ℕ) : ℤ)=(X : ℤ) := by
    exact_mod_cast Nat.div_add_mod X p
  have ht : ((p-1 : ℕ) : ℤ)=(p : ℤ)-1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  unfold residual
  rw [Nat.totient_mul hc,Nat.totient_prime hp]
  push_cast only [Nat.cast_mul]
  rw [ht]
  linear_combination (M : ℤ)*(p : ℤ)*hs-(M.totient : ℤ)*hq

-- X.12: the prime count at a finite horizon.
def primeCount : ℕ → ℕ
  | 0 => 0
  | X+1 => primeCount X + if (X+1).Prime then 1 else 0

def Horizon (M h : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p ∣ M ↔ p≤h)

theorem X12_survivor (M h a : ℕ) (horizon : Horizon M h)
    (ha : 0<a) (hbound : a<(h+1)^2) :
    Nat.Coprime M a ↔ a=1 ∨ (a.Prime ∧ h<a) := by
  by_cases h1 : a=1
  · subst a
    simp
  · by_cases hp : a.Prime
    · have h : Nat.Coprime M a ↔ ¬a∣M := by
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd
      rw [h,horizon a hp]
      simp [h1,hp,not_le]
    · have hm := Nat.minFac_prime h1
      have hmin : a.minFac≤h := by
        by_contra hh
        have hle : h+1≤a.minFac := by omega
        have hs := Nat.pow_le_pow_left hle 2
        have hs' := Nat.minFac_sq_le_self ha hp
        omega
      have hd : a.minFac ∣ M := (horizon _ hm).mpr hmin
      have hn : ¬Nat.Coprime M a :=
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,hm,hd,Nat.minFac_dvd a⟩
      simp [hn,h1,hp]

theorem X12_count_small (M h X : ℕ) (horizon : Horizon M h)
    (hX : 1≤X) (hXh : X≤h) : countNodes M X=1 := by
  induction X with
  | zero => omega
  | succ X ih =>
    by_cases hz : X=0
    · subst X
      simp [countNodes,occupancy]
    · have hc : ¬Nat.Coprime M (X+1) := by
        have hp := Nat.minFac_prime (by omega : X+1≠1)
        have hle := Nat.minFac_le (by omega : 0<X+1)
        exact Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨_,hp,(horizon _ hp).mpr (hle.trans hXh),Nat.minFac_dvd _⟩
      rw [countNodes,ih (by omega) (by omega)]
      simp [occupancy,hc]

theorem X12_exact_count (M h X : ℕ) (horizon : Horizon M h)
    (hh : 1≤h) (hX : h≤X) (hbound : X<(h+1)^2) :
    countNodes M X+primeCount h=primeCount X+1 := by
  revert hbound
  induction X, hX using Nat.le_induction with
  | base =>
    intro _
    rw [X12_count_small M h h horizon hh (le_refl h)]
    omega
  | succ X hX ih =>
    intro hb
    have hprev : X<(h+1)^2 := by omega
    have hp := ih hprev
    have he := X12_survivor M h (X+1) horizon (by omega) hb
    have he' : Nat.Coprime M (X+1) ↔ (X+1).Prime := by
      simpa only [show X+1≠1 by omega,false_or,show h<X+1 by omega,and_true] using he
    rw [countNodes,primeCount]
    simp only [occupancy,he']
    omega

theorem X12_residual_count (M h X : ℕ) (hM : 0<M)
    (horizon : Horizon M h) (hh : 1≤h) (hX : h≤X) (hbound : X<(h+1)^2) :
    (primeCount X : ℚ)=(primeCount h : ℚ)-1+density M*(X : ℚ)+phaseError M X := by
  have h : (countNodes M X : ℚ)+(primeCount h : ℚ)=(primeCount X : ℚ)+1 := by
    exact_mod_cast X12_exact_count M h X horizon hh hX hbound
  have hb := X10_density_balance M X hM
  linarith

-- Build the primorial directly by successive prime factors.
def horizonProduct : ℕ → ℕ
  | 0 => 1
  | h+1 => horizonProduct h * if (h+1).Prime then h+1 else 1

theorem horizonProduct_pos (h : ℕ) : 0<horizonProduct h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [horizonProduct]
    apply Nat.mul_pos ih
    split_ifs <;> omega

theorem X12_horizonProduct (h : ℕ) : Horizon (horizonProduct h) h := by
  intro p hp
  induction h with
  | zero =>
    simp [horizonProduct,hp.not_dvd_one,show ¬p≤0 by have := hp.pos; omega]
  | succ h ih =>
    rw [horizonProduct,hp.dvd_mul,ih]
    by_cases hprime : (h+1).Prime
    · rw [if_pos hprime,Nat.prime_dvd_prime_iff_eq hp hprime]
      omega
    · rw [if_neg hprime]
      simp only [hp.not_dvd_one,or_false]
      constructor
      · omega
      · intro hh
        by_contra hn
        have he : p=h+1 := by omega
        exact hprime (he ▸ hp)

theorem X12_primeCount_mathlib (X : ℕ) : primeCount X=Nat.primeCounting X := by
  induction X with
  | zero => simp [primeCount]
  | succ X ih =>
    rw [primeCount,ih]
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ Nat.Prime (X+1)]

theorem X12_primorial_count (h X : ℕ) (hh : 1≤h) (hX : h≤X)
    (hb : X<(h+1)^2) :
    (Nat.primeCounting X : ℚ)=(Nat.primeCounting h : ℚ)-1+
      density (horizonProduct h)*(X : ℚ)+phaseError (horizonProduct h) X := by
  rw [← X12_primeCount_mathlib X,← X12_primeCount_mathlib h]
  exact X12_residual_count (horizonProduct h) h X (horizonProduct_pos h)
    (X12_horizonProduct h) hh hX hb

-- The removed branches retain the complete finite history of the zoom.
noncomputable def branchCount (j X : ℕ) : ℕ :=
  countNodes (zoomLevel j).val (X / zoomPrime j)

theorem X11_history_count (J X : ℕ) :
    countNodes (zoomLevel J).val X +
      ∑ j ∈ Finset.range J, branchCount j X = X := by
  induction J with
  | zero =>
    simp only [zoomLevel,Finset.range_zero,Finset.sum_empty,add_zero]
    induction X with
    | zero => rfl
    | succ X ih =>
      rw [countNodes,ih]
      simp [occupancy]
  | succ J ih =>
    have hp := X9_zoom_prime J
    have hc : Nat.Coprime (zoomLevel J).val (zoomPrime J) :=
      X9_next_coprime _ _
    have hs := X11_count_conservation (zoomLevel J).val (zoomPrime J) X hp hc
    rw [X9_zoom_mul,Finset.sum_range_succ]
    unfold branchCount at *
    omega


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/PrimitiveOrbit.lean

section



namespace TASAAppendixX
open TASA

theorem finiteOrbit (n : ℕ) [NeZero n] : IsOfFinOrder (MPH_modP (MPH_N n)) := by
  rw [← orderOf_pos_iff,MPH_exact_order n (NeZero.pos n)]
  exact NeZero.pos n

theorem X7_order_address (n : ℕ) [NeZero n] (a : ℕ) :
    orderOf (powerAt (MPH_modP (MPH_N n)) a)=n/Nat.gcd n a := by
  rw [← orderOf_submonoid]
  change orderOf (MPH_modP (MPH_N n)^a)=n/Nat.gcd n a
  rw [(finiteOrbit n).orderOf_pow,MPH_exact_order n (NeZero.pos n)]

theorem X7_primitive_iff (n : ℕ) [NeZero n] (a : ℕ) :
    orderOf (powerAt (MPH_modP (MPH_N n)) a)=n ↔ Nat.Coprime n a := by
  rw [X7_order_address]
  change n/Nat.gcd n a=n ↔ Nat.gcd n a=1
  constructor
  · intro h
    have hh := Nat.div_mul_cancel (Nat.gcd_dvd_left n a)
    rw [h] at hh
    have hn := NeZero.pos n
    nlinarith
  · intro h
    rw [h,Nat.div_one]

theorem X7_pell_primitive (n : ℕ) [NeZero n] (a : ℕ) :
    Nat.gcd (MPH_N a) (MPH_N n)=2 ↔
      orderOf (powerAt (MPH_modP (MPH_N n)) a)=n :=
  (pell_survives_iff n a (NeZero.pos n)).trans (X7_primitive_iff n a).symm

-- The same unique removed address is characterized by loss of maximal order.
theorem X7_unique_nonprimitive_address (M p : ℕ) [NeZero M] [NeZero (M*p)]
    (hp : p.Prime) (hc : Nat.Coprime M p) (r : Fin M)
    (hr : Nat.Coprime M r.val) :
    ∃! k : Fin (M*p), k.val%M=r.val ∧
      orderOf (powerAt (MPH_modP (MPH_N (M*p))) k.val)≠M*p := by
  have he : ∀ k : Fin (M*p), k.val%M=r.val →
      (orderOf (powerAt (MPH_modP (MPH_N (M*p))) k.val)≠M*p ↔ p∣k.val) := by
    intro k hk
    have hg : Nat.gcd M k.val=Nat.gcd M r.val := by
      calc
        Nat.gcd M k.val=Nat.gcd (k.val%M) M := by rw [← Nat.gcd_rec M k.val]
        _=Nat.gcd M r.val := by rw [hk,Nat.gcd_comm]
    have hco : Nat.Coprime M k.val := hg.trans hr
    rw [ne_eq,X7_primitive_iff,Nat.coprime_mul_iff_left]
    rw [hp.coprime_iff_not_dvd]
    tauto
  obtain ⟨k,hk,huniq⟩ := X7_unique_removed_lift M p (NeZero.pos M) hp hc r
  exact ⟨k,⟨hk.1,(he k hk.1).mpr hk.2⟩,
    fun j hj => huniq j ⟨hj.1,(he j hj.1).mp hj.2⟩⟩

-- Cardinality of the primitive orbit subset, with a genuine finite equivalence.
noncomputable def primitiveAddressEquiv (n : ℕ) [NeZero n] :
    {a : Fin n // Nat.Coprime n a.val} ≃ {u : G n // orderOf u=n} :=
  Equiv.ofBijective
    (fun a => (⟨powerAt (MPH_modP (MPH_N n)) a.val.val,
      (X7_primitive_iff n a.val.val).mpr a.property⟩ : {u : G n // orderOf u=n}))
    (by
      constructor
      · intro a b he
        apply Subtype.ext
        apply Fin.ext
        have hh := (G_address_eq n a.val.val b.val.val).mp (congrArg Subtype.val he)
        change a.val.val%n=b.val.val%n at hh
        simpa only [Nat.mod_eq_of_lt a.val.isLt,Nat.mod_eq_of_lt b.val.isLt] using hh
      · intro u
        let e := powerFinEquiv (MPH_modP (MPH_N n)) n (MPH_exact_order n (NeZero.pos n))
        let a := e.symm u.val
        have ha : powerAt (MPH_modP (MPH_N n)) a.val=u.val := e.apply_symm_apply u.val
        have hc : Nat.Coprime n a.val := (X7_primitive_iff n a.val).mp (by rw [ha]; exact u.property)
        exact ⟨⟨a,hc⟩,Subtype.ext ha⟩)

-- The actual matrix orbit carries a group structure from its finite order.
noncomputable abbrev orbitGroup (n : ℕ) [NeZero n] : Group (G n) :=
  Submonoid.groupPowers (x := MPH_modP (MPH_N n)) (NeZero.pos n) (by
    exact (orderOf_dvd_iff_pow_eq_one).mp (by rw [MPH_exact_order n (NeZero.pos n)]))

-- Work generically with one coherent group instance before specializing to matrices.
theorem prime_subgroups_of_generator {A : Type*} [Group A] (n : ℕ)
    (hn : 2 ≤ n) (g : A) (hcard : Nat.card A = n) (hg : orderOf g = n) :
    n.Prime ↔ ∀ S : Subgroup A, S = ⊥ ∨ S = ⊤ := by
  constructor
  · intro hp S
    letI : Fact (Nat.card A).Prime := ⟨by rwa [hcard]⟩
    exact S.eq_bot_or_eq_top_of_prime_card
  · intro hall
    apply (X8_prime_return n hn).mpr
    intro d hd hdiv
    have hdvd := (X3_dvd_iff d n (by omega)).mp hdiv
    let u := g ^ (n / d)
    have hu : orderOf u = d := by
      have hh := orderOf_pow_orderOf_div (x := g) (n := d)
        (by rw [hg]; omega) (by rwa [hg])
      simpa only [hg,u] using hh
    rcases hall (Subgroup.zpowers u) with hb | ht
    · have h1 : u = 1 := Subgroup.zpowers_eq_bot.mp hb
      rw [h1,orderOf_one] at hu
      omega
    · have htop : orderOf u = Nat.card A :=
        orderOf_eq_card_of_forall_mem_zpowers (fun v => by rw [ht]; exact Subgroup.mem_top v)
      rw [hu,hcard] at htop
      exact htop

section SubgroupCriterion
variable (n : ℕ) [NeZero n]
noncomputable local instance : Group (G n) := orbitGroup n

set_option maxHeartbeats 800000 in
theorem X8_prime_subgroups (hn : 2 ≤ n) :
    n.Prime ↔ ∀ S : Subgroup (G n), S = ⊥ ∨ S = ⊤ := by
  have hcard : Nat.card (G n) = n :=
    (Nat.card_congr (powerFinEquiv _ n
      (MPH_exact_order n (NeZero.pos n))).symm).trans
      (by rw [Nat.card_eq_fintype_card,Fintype.card_fin])
  let g : G n := powerAt (MPH_modP (MPH_N n)) 1
  have hg : orderOf g = n := by
    rw [← orderOf_submonoid]
    change orderOf (MPH_modP (MPH_N n)^1) = n
    rw [pow_one,MPH_exact_order n (NeZero.pos n)]
  exact prime_subgroups_of_generator n hn g hcard hg

end SubgroupCriterion


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/AlgebraicClosure.lean

section



namespace TASAAppendixX
open TASA

-- The full tick is embedded by equality of the original matrices.
def X4_evenHom (n : ℕ) : G n →* H n where
  toFun u := ⟨u.val, by
    obtain ⟨k,hk⟩ := u.property
    exact ⟨2*k,(X4_even_embedding n k).trans hk⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem X4_evenHom_injective (n : ℕ) : Function.Injective (X4_evenHom n) := by
  intro u v h
  have hv := congrArg (fun w : H n => w.val) h
  exact Subtype.ext hv

theorem X4_evenHom_power (n k : ℕ) :
    X4_evenHom n (powerAt (MPH_modP (MPH_N n)) k) =
      powerAt (halfTick (MPH_N n)) (2*k) := by
  apply Subtype.ext
  exact (X4_even_embedding n k).symm

-- For coprime full-tick indices the compatibility constraint disappears.
def coprimeReduction (a b : ℕ) : G (a*b) →* G a × G b where
  toFun u := (rho (a*b) a (dvd_mul_right a b) u,
    rho (a*b) b (dvd_mul_left b a) u)
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' u v := Prod.ext (map_mul _ u v) (map_mul _ u v)

theorem coprimeReduction_bijective (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (a*b)] (hc : Nat.Coprime a b) :
    Function.Bijective (coprimeReduction a b) := by
  constructor
  · intro u v he
    obtain ⟨i,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N (a*b))) u
    obtain ⟨j,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N (a*b))) v
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    change rho (a*b) a (dvd_mul_right a b) (powerAt _ i) =
      rho (a*b) a (dvd_mul_right a b) (powerAt _ j) at ha
    change rho (a*b) b (dvd_mul_left b a) (powerAt _ i) =
      rho (a*b) b (dvd_mul_left b a) (powerAt _ j) at hb
    rw [rho_nat,rho_nat] at ha hb
    exact (G_address_eq (a*b) i j).mpr
      ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨(G_address_eq a i j).mp ha,(G_address_eq b i j).mp hb⟩)
  · rintro ⟨u,v⟩
    obtain ⟨i,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N a)) u
    obtain ⟨j,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N b)) v
    let k := Nat.chineseRemainder hc i j
    refine ⟨powerAt (MPH_modP (MPH_N (a*b))) k.val,?_⟩
    apply Prod.ext
    · change rho (a*b) a (dvd_mul_right a b) (powerAt _ k.val)=powerAt _ i
      rw [rho_nat]
      exact (G_address_eq a _ _).mpr k.property.1
    · change rho (a*b) b (dvd_mul_left b a) (powerAt _ k.val)=powerAt _ j
      rw [rho_nat]
      exact (G_address_eq b _ _).mpr k.property.2

noncomputable def X6_coprimeIso (a b : ℕ) [NeZero a] [NeZero b]
    [NeZero (a*b)] (hc : Nat.Coprime a b) :
    G (a*b) ≃* G a × G b :=
  MulEquiv.ofBijective (coprimeReduction a b) (coprimeReduction_bijective a b hc)

-- The removed lift has order M, not merely an order smaller than M*p.
theorem X7_removed_order (M p a : ℕ) [NeZero M] [NeZero (M*p)]
    (hp : p.Prime) (ha : Nat.Coprime M a) (hd : p∣a) :
    orderOf (powerAt (MPH_modP (MPH_N (M*p))) a)=M := by
  obtain ⟨k,rfl⟩ := hd
  have hk : Nat.Coprime M k := (Nat.coprime_mul_iff_right.mp ha).2
  rw [X7_order_address]
  have hg : Nat.gcd (M*p) (p*k)=p := by
    rw [Nat.mul_comm M p,Nat.gcd_mul_left,hk.gcd_eq_one,mul_one]
  rw [hg,Nat.mul_comm M p,Nat.mul_div_cancel_left M hp.pos]

theorem X7_unique_order_M (M p : ℕ) [NeZero M] [NeZero (M*p)]
    (hp : p.Prime) (hc : Nat.Coprime M p) (r : Fin M)
    (hr : Nat.Coprime M r.val) :
    ∃! k : Fin (M*p), k.val%M=r.val ∧
      orderOf (powerAt (MPH_modP (MPH_N (M*p))) k.val)=M := by
  obtain ⟨k,hk,huniq⟩ := X7_unique_nonprimitive_address M p hp hc r hr
  have hM : M < M*p := by
    have hh := Nat.mul_lt_mul_of_pos_left hp.one_lt (NeZero.pos M)
    simpa using hh
  have he : ∀ l : Fin (M*p), l.val%M=r.val → Nat.Coprime M l.val := by
    intro l hl
    have hg : Nat.gcd M l.val=Nat.gcd M r.val := by
      calc
        Nat.gcd M l.val=Nat.gcd (l.val%M) M := by rw [← Nat.gcd_rec M l.val]
        _=Nat.gcd M r.val := by rw [hl,Nat.gcd_comm]
    exact hg.trans hr
  have hd : p∣k.val := by
    by_contra h
    apply hk.2
    exact (X7_primitive_iff (M*p) k.val).mpr
      (Nat.coprime_mul_iff_left.mpr ⟨he k hk.1,hp.coprime_iff_not_dvd.mpr h⟩)
  refine ⟨k,⟨hk.1,X7_removed_order M p k.val hp (he k hk.1) hd⟩,?_⟩
  intro l hl
  exact huniq l ⟨hl.1,by rw [hl.2]; exact ne_of_lt hM⟩

-- Vacancy and determinant are integer consequences of the retained count.
def vacant (M : ℕ) : ℤ := (M : ℤ)-((retained M).card : ℤ)

theorem X7_vacant_nonnegative (M : ℕ) : 0 ≤ vacant M := by
  have h : (retained M).card ≤ M := by
    have hh := Finset.card_le_card (Finset.filter_subset
      (fun a => Nat.gcd (MPH_N a) (MPH_N M)=2) (Finset.range M))
    simpa [retained] using hh
  unfold vacant
  omega

theorem X7_vacant_zoom (M p : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    vacant (M*p)=(p : ℤ)*vacant M+((retained M).card : ℤ) := by
  have h := X7_count_zoom M p hM hp hc
  have hh : ((retained (M*p)).card : ℤ) =
      ((p : ℤ)-1)*((retained M).card : ℤ) := by
    rw [h,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  unfold vacant
  push_cast
  rw [hh]
  ring

theorem X7_determinant_zoom (M p : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    area ((M : ℤ),((retained M).card : ℤ))
      (((M*p : ℕ) : ℤ),((retained (M*p)).card : ℤ)) =
        -(M : ℤ)*((retained M).card : ℤ) := by
  have h := X7_count_zoom M p hM hp hc
  have hh : ((retained (M*p)).card : ℤ) =
      ((p : ℤ)-1)*((retained M).card : ℤ) := by
    rw [h,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  unfold area
  dsimp
  push_cast
  rw [hh]
  ring

-- Equivalent prime criterion on the actual finite matrix powers.
theorem X8_prime_maximal_order (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    n.Prime ↔ ∀ u : G n, u≠1 → orderOf u=n := by
  constructor
  · intro hp u hu
    obtain ⟨k,rfl⟩ := powerAt_surjective (MPH_modP (MPH_N n)) u
    have hd := orderOf_pow_dvd (x := MPH_modP (MPH_N n)) k
    have hd' : orderOf (powerAt (MPH_modP (MPH_N n)) k) ∣ n := by
      rw [← orderOf_submonoid]
      change orderOf (MPH_modP (MPH_N n)^k) ∣ n
      simpa only [MPH_exact_order n (NeZero.pos n)] using hd
    rcases (Nat.dvd_prime hp).mp hd' with he | he
    · exact False.elim (hu (orderOf_eq_one_iff.mp he))
    · exact he
  · intro h
    apply (X8_prime_return n hn).mpr
    intro d hd hdiv
    have hdvd := (X3_dvd_iff d n (by omega)).mp hdiv
    let g : G n := powerAt (MPH_modP (MPH_N n)) (n/d)
    have hg : orderOf g=d := by
      rw [← orderOf_submonoid]
      change orderOf (MPH_modP (MPH_N n)^(n/d))=d
      have hh := orderOf_pow_orderOf_div
        (x := MPH_modP (MPH_N n)) (n := d)
        (by rw [MPH_exact_order n (NeZero.pos n)]; exact NeZero.ne n)
        (by rwa [MPH_exact_order n (NeZero.pos n)])
      simpa only [MPH_exact_order n (NeZero.pos n)] using hh
    have hg1 : g≠1 := by
      intro he
      rw [he,orderOf_one] at hg
      omega
    exact hg.symm.trans (h g hg1)


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/ResidualClosure.lean

section



namespace TASAAppendixX
open scoped BigOperators

theorem occupancy_le_one (M a : ℕ) : occupancy M a ≤ 1 := by
  unfold occupancy
  split_ifs <;> omega

-- Prefix counting is monotone and one-Lipschitz in the integer address.
theorem countNodes_interval_bounds (M A B : ℕ) (h : A ≤ B) :
    countNodes M A ≤ countNodes M B ∧
      countNodes M B ≤ countNodes M A+(B-A) := by
  induction B,h using Nat.le_induction with
  | base => simp
  | succ B h ih =>
    rw [countNodes]
    have hb := occupancy_le_one M (B+1)
    omega

theorem countNodes_le_address (M X : ℕ) : countNodes M X ≤ X := by
  have h := (countNodes_interval_bounds M 0 X (Nat.zero_le X)).2
  simpa [countNodes] using h

-- The full-period budget bounds both occupied and vacant prefix addresses.
theorem X10_residual_bound_prefix (M r : ℕ) (hr : r ≤ M) :
    |residual M r| ≤ (M.totient : ℤ)*((M : ℤ)-(M.totient : ℤ)) := by
  have h := countNodes_interval_bounds M r M hr
  rw [countNodes_cycle] at h
  have h1 := countNodes_le_address M r
  have h2 := countNodes_le_address M M
  rw [countNodes_cycle] at h2
  have hS : (countNodes M r : ℤ) ≤ (M.totient : ℤ) := by exact_mod_cast h.1
  have hA : (countNodes M r : ℤ) ≤ (r : ℤ) := by exact_mod_cast h1
  have hC : (M.totient : ℤ) ≤ (M : ℤ) := by exact_mod_cast h2
  have hV : (r : ℤ)-(countNodes M r : ℤ) ≤ (M : ℤ)-(M.totient : ℤ) := by
    have hh : (M.totient : ℤ) ≤ (countNodes M r : ℤ)+((M-r : ℕ) : ℤ) := by
      exact_mod_cast h.2
    rw [Nat.cast_sub hr] at hh
    omega
  have hV0 : 0 ≤ (r : ℤ)-(countNodes M r : ℤ) := by omega
  have hVmax : 0 ≤ (M : ℤ)-(M.totient : ℤ) := by omega
  have hs0 : 0 ≤ (countNodes M r : ℤ) := by positivity
  have hc0 : 0 ≤ (M.totient : ℤ) := by positivity
  have hu := mul_le_mul_of_nonneg_right hS hVmax
  have hl := mul_le_mul_of_nonneg_left hV hc0
  have ha := mul_nonneg hc0 hV0
  have hb := mul_nonneg hs0 hVmax
  rw [abs_le]
  unfold residual
  constructor <;> nlinarith only [hu,hl,ha,hb]

theorem X10_residual_bound (M X : ℕ) (hM : 0 < M) :
    |residual M X| ≤ (M.totient : ℤ)*((M : ℤ)-(M.totient : ℤ)) := by
  rw [X10_residual_mod]
  exact X10_residual_bound_prefix M (X%M) (Nat.mod_lt X hM).le

theorem occupancy_reflect (M a : ℕ) (ha : a ≤ M) :
    occupancy M (M-a)=occupancy M a := by
  simp only [occupancy,Nat.Coprime,Nat.gcd_self_sub_right ha]

theorem countNodes_before_period (M : ℕ) (hM : 1 < M) :
    countNodes M (M-1)=M.totient := by
  have h := countNodes_cycle M
  have he : M-1+1=M := by omega
  have hh : countNodes M M=countNodes M (M-1)+occupancy M M := by
    calc
      countNodes M M = countNodes M (M-1+1) := congrArg (countNodes M) he.symm
      _ = _ := by rw [countNodes,he]
  have hz : occupancy M M=0 := by
    simp [occupancy,Nat.Coprime,show M≠1 by omega]
  rw [hh,hz,add_zero] at h
  exact h

theorem X10_count_reflect (M r : ℕ) (hM : 1 < M) (hr : r < M) :
    countNodes M r+countNodes M (M-1-r)=M.totient := by
  induction r with
  | zero => simpa [countNodes] using countNodes_before_period M hM
  | succ r ih =>
    have h := ih (by omega)
    have he : M-1-r=(M-1-(r+1))+1 := by omega
    rw [he,countNodes] at h
    have ho : occupancy M ((M-1-(r+1))+1)=occupancy M (r+1) := by
      rw [show (M-1-(r+1))+1=M-(r+1) by omega]
      exact occupancy_reflect M (r+1) (by omega)
    rw [ho] at h
    rw [countNodes]
    omega

theorem X10_residual_reflect (M r : ℕ) (hM : 1 < M) (hr : r < M) :
    residual M r+residual M (M-1-r)=(M.totient : ℤ) := by
  have hc : (countNodes M r : ℤ)+(countNodes M (M-1-r) : ℤ)=(M.totient : ℤ) := by
    exact_mod_cast X10_count_reflect M r hM hr
  have he : ((M-1-r : ℕ) : ℤ)=(M : ℤ)-1-(r : ℤ) := by
    rw [Nat.cast_sub (by omega : r≤M-1),Nat.cast_sub (by omega : 1≤M),Nat.cast_one]
  unfold residual
  rw [he]
  linear_combination (M : ℤ)*hc

-- Local interval balance and the rational phase correction.
theorem X10_local_interval (M A B : ℕ) (hM : 0 < M) :
    (countNodes M B : ℚ)-(countNodes M A : ℚ) =
      density M*((B : ℚ)-(A : ℚ))+phaseError M B-phaseError M A := by
  have hA := X10_density_balance M A hM
  have hB := X10_density_balance M B hM
  linear_combination hB-hA

theorem X11_phase_zoom (M p X : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    phaseError (M*p) X=phaseError M X-phaseError M (X/p)+
      density M*((X%p : ℕ) : ℚ)/(p : ℚ) := by
  have hh : (residual (M*p) X : ℚ) =
      (p : ℚ)*((residual M X : ℚ)-(residual M (X/p) : ℚ))+
      (M.totient : ℚ)*((X%p : ℕ) : ℚ) := by
    have h := congrArg (fun t : ℤ => (t : ℚ)) (X11_residual_zoom M p X hp hc)
    push_cast at h
    exact h
  have hm : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
  have hpn : (p : ℚ)≠0 := by exact_mod_cast hp.ne_zero
  unfold phaseError density
  rw [hh,Nat.cast_mul]
  field_simp [hm,hpn]; ring

-- The complete pointwise branch partition complements the prefix-count history.
theorem X9_history_partition (J a : ℕ) :
    occupancy (zoomLevel J).val a+
      ∑ j ∈ Finset.range J, removedBranch (zoomLevel j).val (zoomPrime j) a=1 := by
  induction J with
  | zero => simp [zoomLevel,occupancy]
  | succ J ih =>
    have hs := X7_split_conservation (zoomLevel J).val (zoomPrime J) a
      (X9_zoom_prime J) (X9_next_coprime _ _)
    rw [X9_zoom_mul,Finset.sum_range_succ]
    omega


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/AnalyticTransfer.lean

section


namespace TASAAppendixX
open scoped BigOperators

-- A positive-address word has a zero constant coefficient.
def positiveWord (M n : ℕ) : ℤ :=
  if n=0 then 0 else (occupancy M n : ℤ)

def encodeWord (w : ℕ → ℤ) : PowerSeries ℤ := PowerSeries.mk w
noncomputable def decodeWord (F : PowerSeries ℤ) (n : ℕ) : ℤ := PowerSeries.coeff ℤ n F

theorem X13_inverse (w : ℕ → ℤ) : decodeWord (encodeWord w)=w := by
  funext n
  exact PowerSeries.coeff_mk n w

theorem X13_encode_injective : Function.Injective encodeWord := by
  intro u v h
  have he := congrArg decodeWord h
  rw [X13_inverse,X13_inverse] at he
  exact he

theorem X13_encode_surjective : Function.Surjective encodeWord := by
  intro F
  refine ⟨decodeWord F,?_⟩
  apply PowerSeries.ext
  intro n
  simp [encodeWord,decodeWord]

def rasterSeries (M : ℕ) : PowerSeries ℤ := encodeWord (positiveWord M)

theorem X13_raster_read (M n : ℕ) (hn : 0<n) :
    decodeWord (rasterSeries M) n = (occupancy M n : ℤ) := by
  rw [rasterSeries,X13_inverse]
  exact if_neg hn.ne'

theorem positiveWord_period (M n : ℕ) (hn : 0<n) :
    positiveWord M (M+n)=positiveWord M n := by
  have h : M+n≠0 := by omega
  simp only [positiveWord,if_neg h,if_neg hn.ne',occupancy_period]

-- The rational numerator is an actual finite polynomial.
noncomputable def numerator (M : ℕ) : Polynomial ℤ :=
  PowerSeries.trunc (M+1) (rasterSeries M)

theorem X13_numerator (M : ℕ) (_hM : 0<M) :
    rasterSeries M * (1-(PowerSeries.X : PowerSeries ℤ)^M) =
      (numerator M : PowerSeries ℤ) := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',
    Polynomial.coeff_coe,numerator,PowerSeries.coeff_trunc]
  simp only [rasterSeries,encodeWord,PowerSeries.coeff_mk]
  by_cases hn : n<M
  · simp [Nat.not_le_of_gt hn,show n<M+1 by omega]
  · have hle : M≤n := by omega
    by_cases he : n=M
    · subst n
      simp [positiveWord]
    · have hgt : M<n := by omega
      have hp := positiveWord_period M (n-M) (by omega)
      rw [show M+(n-M)=n by omega] at hp
      simp only [if_pos hle,if_neg (show ¬n<M+1 by omega),hp,sub_self]

-- Dilation is substitution X -> X^p, defined directly on coefficients.
noncomputable def dilate (p : ℕ) (F : PowerSeries ℤ) : PowerSeries ℤ :=
  encodeWord (fun n => if p∣n then decodeWord F (n/p) else 0)

theorem dilate_coeff (p : ℕ) (F : PowerSeries ℤ) (n : ℕ) :
    decodeWord (dilate p F) n = if p∣n then decodeWord F (n/p) else 0 := by
  rw [dilate,X13_inverse]

theorem X14_formal_split (M p : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    rasterSeries (M*p) = rasterSeries M-dilate p (rasterSeries M) := by
  apply PowerSeries.ext
  intro n
  change decodeWord (rasterSeries (M*p)) n =
    decodeWord (rasterSeries M-dilate p (rasterSeries M)) n
  have hsub : decodeWord (rasterSeries M-dilate p (rasterSeries M)) n =
      decodeWord (rasterSeries M) n-decodeWord (dilate p (rasterSeries M)) n :=
    map_sub (PowerSeries.coeff ℤ n) _ _
  rw [hsub,dilate_coeff]
  simp only [rasterSeries,X13_inverse]
  by_cases hn : n=0
  · subst n
    simp [positiveWord]
  · have hnpos : 0<n := Nat.pos_of_ne_zero hn
    simp only [positiveWord,if_neg hn]
    by_cases hd : p∣n
    · have hdiv : 0<n/p := Nat.div_pos (Nat.le_of_dvd hnpos hd) hp.pos
      simp only [if_pos hd,if_neg hdiv.ne']
      have h := X7_split_conservation M p n hp hc
      simp only [removedBranch,if_pos hd] at h
      have hi : (occupancy (M*p) n : ℤ)+(occupancy M (n/p) : ℤ) =
          (occupancy M n : ℤ) := by exact_mod_cast h
      omega
    · simp only [if_neg hd,sub_zero]
      have h := X7_split_conservation M p n hp hc
      simp only [removedBranch,if_neg hd,add_zero] at h
      exact_mod_cast h

-- A known dilation factor is reversible on the zero-constant subspace.
theorem X14_zoom_injective (p : ℕ) (hp : 1<p)
    (F G : PowerSeries ℤ) (hF : decodeWord F 0=0) (hG : decodeWord G 0=0)
    (he : F-dilate p F=G-dilate p G) : F=G := by
  have h : ∀ n : ℕ, decodeWord F n=decodeWord G n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n=0
      · subst n
        exact hF.trans hG.symm
      · have hh := congrArg (fun S => decodeWord S n) he
        change PowerSeries.coeff ℤ n (F-dilate p F) =
          PowerSeries.coeff ℤ n (G-dilate p G) at hh
        rw [map_sub,map_sub] at hh
        change decodeWord F n-decodeWord (dilate p F) n =
          decodeWord G n-decodeWord (dilate p G) n at hh
        rw [dilate_coeff,dilate_coeff] at hh
        by_cases hd : p∣n
        · have hlt : n/p<n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp
          rw [if_pos hd,if_pos hd,ih _ hlt] at hh
          omega
        · rw [if_neg hd,if_neg hd] at hh
          omega
  exact PowerSeries.ext h

noncomputable def recoverCoeff (p : ℕ) (D : PowerSeries ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | fuel+1, n =>
    if n=0 then 0 else
      decodeWord D n + if p∣n then recoverCoeff p D fuel (n/p) else 0

theorem X14_recoverCoeff (p : ℕ) (hp : 1<p) (F : PowerSeries ℤ)
    (hF : decodeWord F 0=0) (fuel n : ℕ) (hn : n≤fuel) :
    recoverCoeff p (F-dilate p F) fuel n = decodeWord F n := by
  induction fuel generalizing n with
  | zero =>
    have he : n=0 := by omega
    subst n
    exact hF.symm
  | succ fuel ih =>
    by_cases hz : n=0
    · subst n
      simp [recoverCoeff,hF]
    · have hsub : decodeWord (F-dilate p F) n =
          decodeWord F n-decodeWord (dilate p F) n :=
        map_sub (PowerSeries.coeff ℤ n) _ _
      rw [recoverCoeff,if_neg hz,hsub,dilate_coeff]
      by_cases hd : p∣n
      · have hlt : n/p<n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) hp
        simp only [if_pos hd,ih (n/p) (by omega)]
        ring
      · simp only [if_neg hd,sub_zero,add_zero]

noncomputable def recoverSeries (p : ℕ) (D : PowerSeries ℤ) : PowerSeries ℤ :=
  encodeWord (fun n => recoverCoeff p D n n)

theorem X14_explicit_inverse (p : ℕ) (hp : 1<p) (F : PowerSeries ℤ)
    (hF : decodeWord F 0=0) : recoverSeries p (F-dilate p F)=F := by
  apply PowerSeries.ext
  intro n
  change decodeWord (recoverSeries p (F-dilate p F)) n = decodeWord F n
  rw [recoverSeries,X13_inverse]
  exact X14_recoverCoeff p hp F hF n n (le_refl n)

theorem X14_raster_inverse (M p : ℕ) (hp : p.Prime) (hc : Nat.Coprime M p) :
    recoverSeries p (rasterSeries (M*p))=rasterSeries M := by
  rw [X14_formal_split M p hp hc]
  apply X14_explicit_inverse p hp.one_lt
  rw [rasterSeries,X13_inverse]
  simp [positiveWord]

noncomputable def sampleFactors : List (ℤ × ℤ) → Polynomial ℤ
  | [] => 1
  | (c,d)::xs => (Polynomial.C d*Polynomial.X-Polynomial.C c)*sampleFactors xs

noncomputable def collisionPolynomial (xs : List (ℤ × ℤ)) : Polynomial ℤ :=
  Polynomial.X*sampleFactors xs

theorem sampleFactors_nonzero (xs : List (ℤ × ℤ))
    (h : ∀ v ∈ xs, v.2≠0) : sampleFactors xs≠0 := by
  induction xs with
  | nil => simp [sampleFactors]
  | cons v xs ih =>
    rcases v with ⟨c,d⟩
    have hd : d≠0 := h (c,d) (by simp)
    have ht : ∀ v ∈ xs, v.2≠0 := fun v hv => h v (List.mem_cons_of_mem _ hv)
    have hf : (Polynomial.C d*Polynomial.X-Polynomial.C c : Polynomial ℤ)≠0 := by
      intro hz
      have he := congrArg (fun P : Polynomial ℤ => P.coeff 1) hz
      apply hd
      simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_one,
        mul_one,Polynomial.coeff_C,one_ne_zero,if_false,sub_zero,Polynomial.coeff_zero] at he
      exact he
    exact mul_ne_zero hf (ih ht)

theorem X16_polynomial_nonzero (xs : List (ℤ × ℤ))
    (h : ∀ v ∈ xs, v.2≠0) : collisionPolynomial xs≠0 :=
  mul_ne_zero Polynomial.X_ne_zero (sampleFactors_nonzero xs h)

theorem X16_zero_constant (xs : List (ℤ × ℤ)) :
    (collisionPolynomial xs).coeff 0=0 := by
  simp [collisionPolynomial,Polynomial.coeff_mul]

theorem sampleFactors_eval_zero (xs : List (ℤ × ℤ)) (c d : ℤ)
    (hd : d≠0) (hm : (c,d) ∈ xs) :
    (sampleFactors xs).eval₂ (Int.castRingHom ℚ) ((c : ℚ)/(d : ℚ))=0 := by
  induction xs with
  | nil => simp at hm
  | cons v xs ih =>
    rcases v with ⟨a,b⟩
    rw [sampleFactors,Polynomial.eval₂_mul]
    rcases List.mem_cons.mp hm with he | ht
    · cases he
      have hdq : (d : ℚ)≠0 := by exact_mod_cast hd
      apply mul_eq_zero_of_left
      simp only [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      change (d : ℚ)*((c : ℚ)/(d : ℚ))-(c : ℚ)=0
      field_simp [hdq]
    · rw [ih ht,mul_zero]

theorem X16_sample_collision (xs : List (ℤ × ℤ)) (c d : ℤ)
    (hd : d≠0) (hm : (c,d)∈xs) :
    (collisionPolynomial xs).eval₂ (Int.castRingHom ℚ) ((c : ℚ)/(d : ℚ))=0 := by
  rw [collisionPolynomial,Polynomial.eval₂_mul,sampleFactors_eval_zero xs c d hd hm,mul_zero]

end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/PeriodicTransfer.lean

section


namespace TASAAppendixX
open scoped BigOperators

-- A positive periodic word is specified by one block, indexed from 1 to m.
def weightedWord (m : ℕ) (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n=0 then 0 else w ((n-1)%m+1)

theorem weightedWord_period (m : ℕ) (w : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    weightedWord m w (m+n)=weightedWord m w n := by
  unfold weightedWord
  rw [if_neg (by omega : m+n≠0),if_neg hn.ne']
  have he : m+n-1=(n-1)+m := by omega
  rw [he,Nat.add_mod_right]

theorem weightedWord_first (m : ℕ) (w : ℕ → ℤ) (n : ℕ)
    (hn : 0 < n) (hm : n ≤ m) : weightedWord m w n=w n := by
  unfold weightedWord
  rw [if_neg hn.ne',Nat.mod_eq_of_lt (by omega : n-1 < m),show n-1+1=n by omega]

theorem positiveWord_blocks (M : ℕ) (_hM : 0 < M) (r k : ℕ) (hr : 0 < r) :
    positiveWord M (M*k+r)=positiveWord M r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M*(k+1)+r=M+(M*k+r) by ring,positiveWord_period M _ (by omega),ih]

theorem X13_raster_weighted (M : ℕ) (hM : 0 < M) (n : ℕ) :
    weightedWord M (positiveWord M) n=positiveWord M n := by
  by_cases hn : n=0
  · subst n
    simp [weightedWord,positiveWord]
  · unfold weightedWord
    rw [if_neg hn]
    have he : n=M*((n-1)/M)+((n-1)%M+1) := by
      have hh := Nat.div_add_mod (n-1) M
      omega
    conv_rhs => rw [he]
    exact (positiveWord_blocks M hM _ _ (by omega)).symm

theorem polynomial_word_nonzero (B : Polynomial ℤ) (m : ℕ)
    (hdeg : B.natDegree ≤ m) (hzero : B.coeff 0=0) (hB : B≠0) :
    weightedWord m B.coeff ≠ (fun _ => 0) := by
  intro he
  apply hB
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  by_cases hn : n=0
  · rwa [hn]
  · by_cases hnm : n ≤ m
    · have h := congrFun he n
      rw [weightedWord_first m B.coeff n (Nat.pos_of_ne_zero hn) hnm] at h
      exact h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

-- Every periodic block has its exact polynomial numerator in the formal ring.
noncomputable def weightedNumerator (m : ℕ) (w : ℕ → ℤ) : Polynomial ℤ :=
  PowerSeries.trunc (m+1) (encodeWord (weightedWord m w))

theorem X13_weighted_formal (m : ℕ) (_hm : 0 < m) (w : ℕ → ℤ) :
    encodeWord (weightedWord m w) * (1-(PowerSeries.X : PowerSeries ℤ)^m) =
      (weightedNumerator m w : PowerSeries ℤ) := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',
    Polynomial.coeff_coe,weightedNumerator,PowerSeries.coeff_trunc]
  simp only [encodeWord,PowerSeries.coeff_mk]
  by_cases hn : n < m
  · simp [Nat.not_le_of_gt hn,show n < m+1 by omega]
  · have hle : m ≤ n := by omega
    by_cases he : n=m
    · subst n
      simp [weightedWord]
    · have hgt : m < n := by omega
      have hp := weightedWord_period m w (n-m) (by omega)
      rw [show m+(n-m)=n by omega] at hp
      simp only [if_pos hle,if_neg (show ¬n < m+1 by omega),hp,sub_self]

theorem X13_polynomial_block_inverse (B : Polynomial ℤ) (m : ℕ)
    (hdeg : B.natDegree ≤ m) (hzero : B.coeff 0=0) :
    weightedNumerator m B.coeff = B := by
  apply Polynomial.ext
  intro n
  rw [weightedNumerator,PowerSeries.coeff_trunc]
  simp only [encodeWord,PowerSeries.coeff_mk]
  by_cases hn : n=0
  · subst n
    simp [weightedWord,hzero]
  · by_cases hnm : n ≤ m
    · rw [if_pos (by omega : n < m+1),weightedWord_first m B.coeff n (Nat.pos_of_ne_zero hn) hnm]
    · rw [if_neg (by omega : ¬n < m+1)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < n)).symm

-- Exact degree bound ensures the collision exists for EVERY prescribed period.
theorem sampleFactors_degree (xs : List (ℤ × ℤ)) :
    (sampleFactors xs).natDegree ≤ xs.length := by
  induction xs with
  | nil => simp [sampleFactors]
  | cons v xs ih =>
    rcases v with ⟨c,d⟩
    rw [sampleFactors]
    have h1 : (Polynomial.C d*Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
      calc
        _ ≤ (Polynomial.C d : Polynomial ℤ).natDegree +
            (Polynomial.X : Polynomial ℤ).natDegree := Polynomial.natDegree_mul_le
        _ = 1 := by simp
    have h2 : (Polynomial.C d*Polynomial.X-Polynomial.C c : Polynomial ℤ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le h1 (by simp))
    have hh := Polynomial.natDegree_mul_le_of_le h2 ih
    simpa [Nat.add_comm] using hh

theorem collisionPolynomial_degree (xs : List (ℤ × ℤ)) :
    (collisionPolynomial xs).natDegree ≤ xs.length+1 := by
  unfold collisionPolynomial
  have hh := Polynomial.natDegree_mul_le_of_le
    (p := (Polynomial.X : Polynomial ℤ)) (by simp : (Polynomial.X : Polynomial ℤ).natDegree ≤ 1)
    (sampleFactors_degree xs)
  simpa [Nat.add_comm] using hh

end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/AnalyticHistory.lean

section


namespace TASAAppendixX
open scoped BigOperators

-- A removed branch is a dilation of the previous raster.
noncomputable def historySeries (j : ℕ) : PowerSeries ℤ :=
  dilate (zoomPrime j) (rasterSeries (zoomLevel j).val)

theorem X14_formal_history (J : ℕ) :
    rasterSeries 1 = rasterSeries (zoomLevel J).val +
      ∑ j ∈ Finset.range J, historySeries j := by
  induction J with
  | zero => simp [zoomLevel]
  | succ J ih =>
    rw [X9_zoom_mul,Finset.sum_range_succ]
    have hs := X14_formal_split (zoomLevel J).val (zoomPrime J)
      (X9_zoom_prime J) (X9_next_coprime _ _)
    rw [hs]
    unfold historySeries at *
    calc
      rasterSeries 1 = rasterSeries (zoomLevel J).val +
          ∑ j ∈ Finset.range J, dilate (zoomPrime j) (rasterSeries (zoomLevel j).val) := ih
      _ = _ := by abel

-- The first nonzero coefficient identifies the prime removed at that step.
theorem X14_branch_first_zero (j n : ℕ) (hn : n < zoomPrime j) :
    decodeWord (historySeries j) n=0 := by
  rw [historySeries,dilate_coeff]
  by_cases hz : n=0
  · subst n
    rw [if_pos (dvd_zero _),Nat.zero_div,rasterSeries,X13_inverse]
    simp [positiveWord]
  · have hd : ¬zoomPrime j ∣ n := by
      intro hd
      exact (not_le_of_gt hn) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)
    rw [if_neg hd]

theorem X14_branch_first_one (j : ℕ) :
    decodeWord (historySeries j) (zoomPrime j)=1 := by
  rw [historySeries,dilate_coeff,if_pos (dvd_refl _),
    Nat.div_self (X9_zoom_prime j).pos,rasterSeries,X13_inverse]
  simp [positiveWord,occupancy]

-- A fixed positive address is ultimately excluded except for the root 1.
theorem X14_word_stabilizes (n J : ℕ) (hn : n ≤ J) :
    positiveWord (zoomLevel J).val n = if n=1 then 1 else 0 := by
  by_cases h0 : n=0
  · subst n
    simp [positiveWord]
  · by_cases h1 : n=1
    · subst n
      simp [positiveWord,occupancy]
    · have hp := Nat.minFac_prime h1
      have hle := Nat.minFac_le (Nat.pos_of_ne_zero h0)
      have hlt : n.minFac < zoomPrime J := by
        have hh := X9_zoom_lower J
        omega
      have hd : n.minFac ∣ (zoomLevel J).val :=
        X9_no_skip _ _ _ hp hlt
      have hc : ¬ Nat.Coprime (zoomLevel J).val n :=
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,hp,hd,Nat.minFac_dvd n⟩
      simp [positiveWord,occupancy,h0,h1,hc]

theorem X14_coeff_stabilizes (n J : ℕ) (hn : n ≤ J) :
    decodeWord (rasterSeries (zoomLevel J).val) n =
      decodeWord (PowerSeries.X : PowerSeries ℤ) n := by
  rw [rasterSeries,X13_inverse,X14_word_stabilizes n J hn]
  change (if n=1 then (1:ℤ) else 0)=PowerSeries.coeff ℤ n PowerSeries.X
  rw [PowerSeries.coeff_X]

-- The count and residual generating functions are exact formal identities.
def countSeries (M : ℕ) : PowerSeries ℤ :=
  encodeWord (fun n => (countNodes M n : ℤ))

def addressSeries : PowerSeries ℤ := encodeWord (fun n => (n : ℤ))

def residualSeries (M : ℕ) : PowerSeries ℤ := encodeWord (residual M)

theorem X14_count_generating (M : ℕ) :
    countSeries M*(1-(PowerSeries.X : PowerSeries ℤ))=rasterSeries M := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub,mul_one,map_sub]
  have hx := PowerSeries.coeff_mul_X_pow' (R := ℤ) (countSeries M) 1 n
  rw [pow_one] at hx
  rw [hx]
  simp only [countSeries,rasterSeries,encodeWord,PowerSeries.coeff_mk]
  cases n with
  | zero => simp [countNodes,positiveWord]
  | succ n =>
    simp [countNodes,positiveWord]
    
theorem X14_address_generating :
    addressSeries*(1-(PowerSeries.X : PowerSeries ℤ))^2=PowerSeries.X := by
  have h : addressSeries*(1-(PowerSeries.X : PowerSeries ℤ))=rasterSeries 1 := by
    apply PowerSeries.ext
    intro n
    rw [mul_sub,mul_one,map_sub]
    have hx := PowerSeries.coeff_mul_X_pow' (R := ℤ) addressSeries 1 n
    rw [pow_one] at hx
    rw [hx]
    simp only [addressSeries,rasterSeries,encodeWord,PowerSeries.coeff_mk]
    cases n with
    | zero => simp [positiveWord]
    | succ n => simp [positiveWord,occupancy]
  rw [pow_two,← mul_assoc,h]
  have hn := X13_numerator 1 (by decide)
  rw [pow_one] at hn
  rw [hn]
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe,numerator,PowerSeries.coeff_trunc]
  simp only [rasterSeries,encodeWord,PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_X]
  by_cases hn : n=1
  · subst n
    norm_num [positiveWord,occupancy]
  · by_cases h0 : n=0
    · subst n
      simp [positiveWord]
    · simp [hn,show ¬n<1+1 by omega]

theorem X14_residual_generating (M : ℕ) :
    residualSeries M =
      PowerSeries.C ℤ (M : ℤ)*countSeries M -
      PowerSeries.C ℤ (M.totient : ℤ)*addressSeries := by
  apply PowerSeries.ext
  intro n
  rw [map_sub,mul_comm (PowerSeries.C ℤ (M : ℤ)),
    mul_comm (PowerSeries.C ℤ (M.totient : ℤ)),PowerSeries.coeff_mul_C,PowerSeries.coeff_mul_C]
  simp only [residualSeries,countSeries,addressSeries,encodeWord,PowerSeries.coeff_mk]
  unfold residual
  ring


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/AnalyticLimit.lean

section


namespace TASAAppendixX
open scoped BigOperators

-- Dilation commutes with the shift by a full period.
theorem dilate_sub (p : ℕ) (F G : PowerSeries ℤ) :
    dilate p (F-G)=dilate p F-dilate p G := by
  apply PowerSeries.ext
  intro n
  change decodeWord (dilate p (F-G)) n=PowerSeries.coeff ℤ n (dilate p F-dilate p G)
  rw [map_sub]
  change decodeWord (dilate p (F-G)) n=decodeWord (dilate p F) n-decodeWord (dilate p G) n
  rw [dilate_coeff,dilate_coeff,dilate_coeff]
  split_ifs with h
  · exact map_sub (PowerSeries.coeff ℤ (n/p)) F G
  · simp

theorem dilate_shift (p M : ℕ) (hp : 0 < p) (F : PowerSeries ℤ) :
    dilate p (F*PowerSeries.X^M)=dilate p F*PowerSeries.X^(M*p) := by
  apply PowerSeries.ext
  intro n
  change decodeWord (dilate p (F*PowerSeries.X^M)) n=PowerSeries.coeff ℤ n _
  rw [dilate_coeff,PowerSeries.coeff_mul_X_pow']
  change (if p∣n then decodeWord (F*PowerSeries.X^M) (n/p) else 0)=
    if M*p≤n then decodeWord (dilate p F) (n-M*p) else 0
  by_cases hd : p∣n
  · obtain ⟨k,rfl⟩ := hd
    have hh : M*p≤p*k ↔ M≤k := by
      rw [Nat.mul_comm M p]
      exact ⟨fun h => Nat.le_of_mul_le_mul_left h hp,fun h => Nat.mul_le_mul_left p h⟩
    rw [if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left k hp]
    change PowerSeries.coeff ℤ k (F*PowerSeries.X^M)=_
    rw [PowerSeries.coeff_mul_X_pow']
    by_cases hk : M≤k
    · rw [if_pos hk,if_pos (hh.mpr hk)]
      have he : p*k-M*p=p*(k-M) := by rw [Nat.mul_comm M p,Nat.mul_sub]
      rw [he,dilate_coeff,if_pos (dvd_mul_right p (k-M)),Nat.mul_div_cancel_left _ hp]
      rfl
    · rw [if_neg hk,if_neg (fun h => hk (hh.mp h))]
  · rw [if_neg hd]
    by_cases h : M*p≤n
    · have hnot : ¬p∣n-M*p := fun hdiv => hd ((Nat.dvd_sub_iff_left h (dvd_mul_left p M)).mp hdiv)
      rw [if_pos h,dilate_coeff,if_neg hnot]
    · rw [if_neg h]

theorem dilate_polynomial (p : ℕ) (hp : 0 < p) (B : Polynomial ℤ) :
    dilate p (B : PowerSeries ℤ)=((Polynomial.expand ℤ p B : Polynomial ℤ) : PowerSeries ℤ) := by
  apply PowerSeries.ext
  intro n
  change decodeWord (dilate p (B : PowerSeries ℤ)) n=_
  rw [dilate_coeff,Polynomial.coeff_coe,Polynomial.coeff_expand hp]
  simp only [decodeWord,Polynomial.coeff_coe]

noncomputable def zoomPolynomial (M p : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range p, Polynomial.X^(M*k)

theorem zoomPolynomial_factor (M p : ℕ) :
    (zoomPolynomial M p : PowerSeries ℤ)*(1-PowerSeries.X^M)=
      1-PowerSeries.X^(M*p) := by
  unfold zoomPolynomial
  change Polynomial.coeToPowerSeries.ringHom
      (∑ k ∈ Finset.range p, (Polynomial.X : Polynomial ℤ)^(M*k)) * _=_
  rw [map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_pow,Polynomial.coe_X,pow_mul]
  exact geom_sum_mul_neg ((PowerSeries.X : PowerSeries ℤ)^M) p

-- The finite numerator evolves by multiplication and polynomial expansion only.
theorem X14_polynomial_zoom (M p : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hc : Nat.Coprime M p) :
    numerator (M*p)=numerator M*zoomPolynomial M p-Polynomial.expand ℤ p (numerator M) := by
  have ha := X13_numerator M hM
  have hb := X13_numerator (M*p) (Nat.mul_pos hM hp.pos)
  have hd := congrArg (dilate p) ha
  rw [mul_sub,mul_one,dilate_sub,dilate_shift p M hp.pos,dilate_polynomial p hp.pos] at hd
  have hd' : dilate p (rasterSeries M)*(1-PowerSeries.X^(M*p))=
      ((Polynomial.expand ℤ p (numerator M) : Polynomial ℤ) : PowerSeries ℤ) := by
    rwa [mul_sub,mul_one]
  have hg := zoomPolynomial_factor M p
  apply Polynomial.coe_injective (R := ℤ)
  change (numerator (M*p) : PowerSeries ℤ) =
    ((numerator M*zoomPolynomial M p-Polynomial.expand ℤ p (numerator M) : Polynomial ℤ) : PowerSeries ℤ)
  rw [Polynomial.coe_sub,Polynomial.coe_mul,← hb,← ha,← hd',
    X14_formal_split M p hp hc]
  calc
    (rasterSeries M-dilate p (rasterSeries M))*(1-PowerSeries.X^(M*p)) =
      rasterSeries M*(1-PowerSeries.X^(M*p))-
        dilate p (rasterSeries M)*(1-PowerSeries.X^(M*p)) := by ring
    _ = _ := by rw [← hg]; ring

-- Uniform geometric majorant on each closed disk of radius r<1.
theorem positiveWord_binary (M n : ℕ) :
    positiveWord M n=0 ∨ positiveWord M n=1 := by
  unfold positiveWord occupancy
  split_ifs <;> simp

end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/DirichletTransfer.lean

section


namespace TASAAppendixX
open scoped BigOperators

-- A Dirichlet realization of the same binary word, with address zero removed.
-- The prime support, rather than prime multiplicity, controls occupancy.
def primeSupportProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

theorem primeSupportProduct_pos_support (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < primeSupportProduct S ∧ (primeSupportProduct S).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp [primeSupportProduct]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self _ _)
    have hsub : ∀ q ∈ S, Nat.Prime q :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpos,hsupp⟩ := ih hsub
    have he : primeSupportProduct (insert p S) = p*primeSupportProduct S := by
      simp [primeSupportProduct,Finset.prod_insert hpS]
    rw [he]
    refine ⟨Nat.mul_pos hp.pos hpos,?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero hpos.ne',hp.primeFactors,hsupp]
    ext q
    simp

theorem coprime_of_equal_support (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (h : M.primeFactors=N.primeFactors) (a : ℕ) :
    Nat.Coprime M a ↔ Nat.Coprime N a := by
  constructor
  · intro hm
    by_contra hn
    obtain ⟨p,hp,hpn,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hmem : p ∈ N.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hN.ne').mpr ⟨hp,hpn⟩
    rw [← h] at hmem
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,Nat.dvd_of_mem_primeFactors hmem,hpa⟩) hm
  · intro hn
    by_contra hm
    obtain ⟨p,hp,hpm,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hm
    have hmem : p ∈ M.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hM.ne').mpr ⟨hp,hpm⟩
    rw [h] at hmem
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,Nat.dvd_of_mem_primeFactors hmem,hpa⟩) hn

end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/ArithmeticClosure.lean

section



namespace TASAAppendixX
open TASA
open scoped BigOperators

-- A search uses the two entries of the Pell return, not the full return modulus.
theorem X9_search_entries (a M : ℕ) :
    Nat.gcd (MPH_N a) (MPH_N M) =
      Nat.gcd (Nat.gcd (MPH_N a) (MPH_x M-1).natAbs) (MPH_y M).natAbs := by
  change Nat.gcd (MPH_N a) (Nat.gcd (MPH_x M-1).natAbs (MPH_y M).natAbs)=_
  exact (Nat.gcd_assoc _ _ _).symm

theorem gcd_reduce_right (m x : ℕ) : Nat.gcd m (x%m)=Nat.gcd m x := by
  rw [Nat.gcd_comm m (x%m),← Nat.gcd_rec m x]

theorem gcd_three_reduce (m x y : ℕ) :
    Nat.gcd (Nat.gcd m (x%m)) (y%m)=Nat.gcd (Nat.gcd m x) y := by
  rw [gcd_reduce_right m x]
  have he (t : ℕ) : Nat.gcd (Nat.gcd m x) t=Nat.gcd (Nat.gcd m t) x := by
    rw [Nat.gcd_assoc,Nat.gcd_comm x t,← Nat.gcd_assoc]
  rw [he (y%m),gcd_reduce_right m y,← he y]

theorem X9_modular_search (a M : ℕ) :
    Nat.gcd (MPH_N a) (MPH_N M) =
      Nat.gcd (Nat.gcd (MPH_N a) ((MPH_x M-1).natAbs % MPH_N a))
        ((MPH_y M).natAbs % MPH_N a) := by
  rw [gcd_three_reduce,X9_search_entries]

theorem X9_modular_admission (a M : ℕ) (hM : 0 < M) :
    Nat.gcd (Nat.gcd (MPH_N a) ((MPH_x M-1).natAbs % MPH_N a))
        ((MPH_y M).natAbs % MPH_N a)=2 ↔ Nat.Coprime M a := by
  rw [← X9_modular_search]
  exact pell_survives_iff M a hM

-- The least common multiple of 1,...,h has exactly the required prime support.
def lcmHorizon : ℕ → ℕ
  | 0 => 1
  | h+1 => Nat.lcm (lcmHorizon h) (h+1)

theorem lcmHorizon_pos (h : ℕ) : 0 < lcmHorizon h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [lcmHorizon]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero ih.ne' (by omega))

theorem prime_dvd_lcm_iff (p a b : ℕ) (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hl : Nat.lcm a b ∣ a*b :=
      Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
    exact hp.dvd_mul.mp (h.trans hl)
  · rintro (ha|hb)
    · exact ha.trans (Nat.dvd_lcm_left a b)
    · exact hb.trans (Nat.dvd_lcm_right a b)

theorem X12_lcm_horizon (h : ℕ) : Horizon (lcmHorizon h) h := by
  intro p hp
  induction h with
  | zero =>
    simp [lcmHorizon,hp.not_dvd_one,show ¬p≤0 by have := hp.pos; omega]
  | succ h ih =>
    rw [lcmHorizon,prime_dvd_lcm_iff p _ _ hp,ih]
    constructor
    · rintro (hle|hd)
      · omega
      · exact Nat.le_of_dvd (by omega) hd
    · intro hle
      by_cases hh : p≤h
      · exact Or.inl hh
      · have he : p=h+1 := by omega
        exact Or.inr (by rw [← he])

theorem X12_lcm_count (h X : ℕ) (hh : 1≤h) (hX : h≤X)
    (hb : X<(h+1)^2) :
    (Nat.primeCounting X : ℚ)=(Nat.primeCounting h : ℚ)-1+
      density (lcmHorizon h)*(X : ℚ)+phaseError (lcmHorizon h) X := by
  rw [← X12_primeCount_mathlib X,← X12_primeCount_mathlib h]
  exact X12_residual_count (lcmHorizon h) h X (lcmHorizon_pos h)
    (X12_lcm_horizon h) hh hX hb

-- At step J all and only primes strictly below the next prime are present.
theorem X12_zoom_horizon (J : ℕ) :
    Horizon (zoomLevel J).val (zoomPrime J-1) := by
  intro q hq
  constructor
  · intro hd
    obtain ⟨i,hi,he⟩ := (X9_level_prime_factors q hq J).mp hd
    have ht := X9_zoom_strict hi
    rw [he] at ht
    omega
  · intro h
    have hp := (X9_zoom_prime J).two_le
    have hlt : q < zoomPrime J := by omega
    exact X9_no_skip (zoomLevel J).val (zoomLevel J).property q hq hlt

-- Keep previously identified primes as a separate finite register.
noncomputable def knownPrimeCount (J v : ℕ) : ℤ :=
  ∑ i ∈ Finset.range J, if zoomPrime i≤v then 1 else 0

noncomputable def aggregateCount (J v : ℕ) : ℤ :=
  (countNodes (zoomLevel J).val v : ℤ)-1+knownPrimeCount J v

theorem knownPrimeCount_full (J v : ℕ) (hv : zoomPrime J-1≤v) :
    knownPrimeCount J v=(J : ℤ) := by
  unfold knownPrimeCount
  calc
    (∑ i ∈ Finset.range J, if zoomPrime i≤v then (1:ℤ) else 0) =
        ∑ _i ∈ Finset.range J, (1:ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := X9_zoom_strict (Finset.mem_range.mp hi)
      rw [if_pos (by omega)]
    _ = _ := by simp

theorem X12_aggregate_step (J v : ℕ) :
    aggregateCount (J+1) v=aggregateCount J v-
      (countNodes (zoomLevel J).val (v/zoomPrime J) : ℤ)+
        (if zoomPrime J≤v then 1 else 0) := by
  have hc : (countNodes ((zoomLevel J).val*zoomPrime J) v : ℤ)+
      (countNodes (zoomLevel J).val (v/zoomPrime J) : ℤ)=
      (countNodes (zoomLevel J).val v : ℤ) := by
    exact_mod_cast X11_count_conservation (zoomLevel J).val (zoomPrime J) v
      (X9_zoom_prime J) (X9_next_coprime _ _)
  unfold aggregateCount knownPrimeCount
  rw [X9_zoom_mul,Finset.sum_range_succ]
  linarith

theorem X12_aggregate_below_square (J v : ℕ) (hv : v<zoomPrime J^2) :
    aggregateCount (J+1) v=aggregateCount J v := by
  have hp := X9_zoom_prime J
  have hq : v/zoomPrime J<zoomPrime J :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hv)
  rw [X12_aggregate_step]
  by_cases h : zoomPrime J≤v
  · have hpos : 1≤v/zoomPrime J :=
      (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using h)
    have hc := X12_count_small (zoomLevel J).val (zoomPrime J-1)
      (v/zoomPrime J) (X12_zoom_horizon J) hpos (by omega)
    rw [hc,if_pos h]
    push_cast
    ring
  · have hz : v/zoomPrime J=0 := Nat.div_eq_of_lt (by omega)
    rw [hz,if_neg h]
    simp [countNodes]

theorem X12_aggregate_above_square (J v : ℕ) (hv : zoomPrime J^2≤v) :
    aggregateCount (J+1) v=aggregateCount J v-
      aggregateCount J (v/zoomPrime J)+aggregateCount J (zoomPrime J-1) := by
  have hp := X9_zoom_prime J
  have hq : zoomPrime J≤v/zoomPrime J :=
    (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [pow_two] using hv)
  have hle : v/zoomPrime J≤v := Nat.div_le_self _ _
  have hc := X12_count_small (zoomLevel J).val (zoomPrime J-1)
    (zoomPrime J-1) (X12_zoom_horizon J) (by have := hp.two_le; omega) le_rfl
  rw [X12_aggregate_step,if_pos (hq.trans hle)]
  unfold aggregateCount
  have hvfull := knownPrimeCount_full J v (by omega)
  have hqfull := knownPrimeCount_full J (v/zoomPrime J) (by omega)
  have hpfull := knownPrimeCount_full J (zoomPrime J-1) le_rfl
  rw [hc,hvfull,hqfull,hpfull]
  push_cast
  ring


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/WordClosure.lean

section



namespace TASAAppendixX
open scoped BigOperators

def radicalModulus (M : ℕ) : ℕ := primeSupportProduct M.primeFactors

theorem radical_support (M : ℕ) :
    0 < radicalModulus M ∧ (radicalModulus M).primeFactors=M.primeFactors :=
  primeSupportProduct_pos_support _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)

theorem radical_word (M : ℕ) (hM : 0 < M) :
    positiveWord M=positiveWord (radicalModulus M) := by
  obtain ⟨hr,hs⟩ := radical_support M
  funext n
  unfold positiveWord occupancy
  simp only [coprime_of_equal_support M (radicalModulus M) hM hr hs.symm n]

-- Each member of a finite prime support must divide a period.
theorem support_product_dvd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (d : ℕ) (hd : ∀ p ∈ S, p ∣ d) : primeSupportProduct S ∣ d := by
  induction S using Finset.induction_on with
  | empty => simp [primeSupportProduct]
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self _ _)
    have hsub : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpos,hsupp⟩ := primeSupportProduct_pos_support S hsub
    have hnd : ¬ p ∣ primeSupportProduct S := by
      intro h
      have hh := (Nat.mem_primeFactors_of_ne_zero hpos.ne').mpr ⟨hp,h⟩
      rw [hsupp] at hh
      exact hpS hh
    have hc := hp.coprime_iff_not_dvd.mpr hnd
    have hd' := ih hsub (fun q hq => hd q (Finset.mem_insert_of_mem hq))
    simpa [primeSupportProduct,Finset.prod_insert hpS] using
      hc.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self _ _)) hd'

def WordPeriod (M d : ℕ) : Prop :=
  ∀ n : ℕ, 0<n → positiveWord M (d+n)=positiveWord M n

-- CRT supplies an admitted address n with p dividing d+n whenever p does not divide d.
theorem period_prime_dvd (M d p : ℕ) (hM : 0<M) (hp : p.Prime)
    (hpM : p ∣ M) (hper : WordPeriod M d) : p ∣ d := by
  by_contra hnd
  let S := M.primeFactors.erase p
  let R := primeSupportProduct S
  have hS : ∀ q ∈ S, q.Prime := by
    intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  obtain ⟨hR,hs⟩ := primeSupportProduct_pos_support S hS
  have hnR : ¬ p ∣ R := by
    intro hd
    have hm : p ∈ R.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hR.ne').mpr ⟨hp,hd⟩
    change p ∈ (primeSupportProduct S).primeFactors at hm
    rw [hs] at hm
    exact Finset.not_mem_erase p _ hm
  have hc : Nat.Coprime p R := hp.coprime_iff_not_dvd.mpr hnR
  let r := p-d%p
  have hrpos : 0<r := by
    have := Nat.mod_lt d hp.pos
    dsimp [r]
    omega
  have hrlt : r<p := by
    have hm : d%p≠0 := by
      intro he
      exact hnd (Nat.dvd_of_mod_eq_zero he)
    dsimp [r]
    omega
  have hrd : p ∣ d+r := by
    have he : d+r=p*(d/p+1) := by
      have hh := Nat.mod_add_div d p
      have hm := Nat.mod_lt d hp.pos
      dsimp [r]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [he]
    exact dvd_mul_right _ _
  let c := Nat.chineseRemainder hc r 1
  let n := c.val+p*R
  have hn : 0<n := by
    dsimp [n]
    have hpos : 0 < p*R := Nat.mul_pos hp.pos hR
    omega
  have hnp : n ≡ r [MOD p] := by
    have hzero : p*R ≡ 0 [MOD p] := (dvd_mul_right p R).modEq_zero_nat
    simpa [n] using c.property.1.add hzero
  have hnR' : n ≡ 1 [MOD R] := by
    have hzero : p*R ≡ 0 [MOD R] := (dvd_mul_left R p).modEq_zero_nat
    simpa [n] using c.property.2.add hzero
  have hadmit : Nat.Coprime M n := by
    apply Classical.byContradiction
    intro hbad
    obtain ⟨q,hq,hqm,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    by_cases hqp : q=p
    · subst q
      have hdr := (hnp.dvd_iff (dvd_refl p)).mp hqn
      exact (not_le_of_gt hrlt) (Nat.le_of_dvd hrpos hdr)
    · have hmem : q ∈ S := Finset.mem_erase.mpr
        ⟨hqp,(Nat.mem_primeFactors_of_ne_zero hM.ne').mpr ⟨hq,hqm⟩⟩
      have hqR : q ∣ R := by
        apply Nat.dvd_of_mem_primeFactors
        change q ∈ (primeSupportProduct S).primeFactors
        rw [hs]
        exact hmem
      exact hq.not_dvd_one ((hnR'.dvd_iff hqR).mp hqn)
  have hpd : p ∣ d+n :=
    ((hnp.add_left d).dvd_iff (dvd_refl p)).mpr hrd
  have hnot : ¬Nat.Coprime M (d+n) :=
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpM,hpd⟩
  have he := hper n hn
  have hleft : positiveWord M (d+n) = 0 := by
    unfold positiveWord occupancy
    rw [if_neg (by omega : d+n ≠ 0),if_neg hnot]
    rfl
  have hright : positiveWord M n = 1 := by
    unfold positiveWord occupancy
    rw [if_neg hn.ne',if_pos hadmit]
    rfl
  rw [hleft,hright] at he
  exact zero_ne_one he

theorem X13_period_iff (M d : ℕ) (hM : 0<M) :
    WordPeriod M d ↔ radicalModulus M ∣ d := by
  constructor
  · intro h
    apply support_product_dvd _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    intro p hp
    exact period_prime_dvd M d p hM (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) h
  · rintro ⟨k,rfl⟩
    intro n hn
    rw [radical_word M hM]
    exact positiveWord_blocks _ (radical_support M).1 _ _ hn

theorem X13_minimum_period (M : ℕ) (hM : 0<M) :
    0<radicalModulus M ∧ WordPeriod M (radicalModulus M) ∧
      ∀ d : ℕ, 0<d → WordPeriod M d → radicalModulus M≤d := by
  refine ⟨(radical_support M).1,(X13_period_iff M _ hM).mpr (dvd_refl _),?_⟩
  intro d hd hper
  exact Nat.le_of_dvd hd ((X13_period_iff M d hM).mp hper)

-- The left shift is a coefficient operator, including the zero-constant correction.
def shiftWord (w : ℕ → ℤ) (n : ℕ) : ℤ := if n=0 then 0 else w (n+1)

noncomputable def shiftSeries (F : PowerSeries ℤ) : PowerSeries ℤ :=
  encodeWord (shiftWord (decodeWord F))

theorem X13_shift_read (F : PowerSeries ℤ) (n : ℕ) (hn : 0<n) :
    decodeWord (shiftSeries F) n=decodeWord F (n+1) := by
  rw [shiftSeries,X13_inverse,shiftWord,if_neg hn.ne']

theorem X13_shift_identity (F : PowerSeries ℤ) (hF : decodeWord F 0=0) :
    (PowerSeries.X : PowerSeries ℤ)*shiftSeries F =
      F-PowerSeries.C ℤ (decodeWord F 1)*PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [mul_comm (PowerSeries.X : PowerSeries ℤ),← pow_one (PowerSeries.X : PowerSeries ℤ),PowerSeries.coeff_mul_X_pow']
  rw [map_sub]
  rw [PowerSeries.coeff_mul_X_pow']
  change (if 1≤n then decodeWord (shiftSeries F) (n-1) else 0)=
    decodeWord F n-(if 1≤n then PowerSeries.coeff ℤ (n-1) (PowerSeries.C ℤ (decodeWord F 1)) else 0)
  rw [shiftSeries,X13_inverse]
  by_cases hn : n=0
  · subst n
    simp [hF]
  · by_cases h1 : n=1
    · subst n
      simp [shiftWord]
    · have hgt : 1<n := by omega
      have hc : PowerSeries.coeff ℤ (n-1) (PowerSeries.C ℤ (decodeWord F 1)) = 0 := by
        rw [PowerSeries.coeff_C,if_neg (by omega)]
      rw [if_pos (show 1≤n by omega),if_pos (show 1≤n by omega),hc,sub_zero,
        shiftWord,if_neg (by omega),show n-1+1=n by omega]

-- The finite numerator and positive periodic word determine each other.
theorem X13_block_degree (m : ℕ) (w : ℕ → ℤ) :
    Polynomial.natDegree (weightedNumerator m w) ≤ m := by
  unfold weightedNumerator
  exact Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)

theorem X13_block_zero (m : ℕ) (w : ℕ → ℤ) :
    (weightedNumerator m w).coeff 0=0 := by
  simp [weightedNumerator,PowerSeries.coeff_trunc,encodeWord,weightedWord]

theorem X13_block_roundtrip (m : ℕ) (hm : 0 < m) (w : ℕ → ℤ) :
    weightedWord m (Polynomial.coeff (weightedNumerator m w)) = weightedWord m w := by
  funext n
  by_cases hn : n=0
  · simp [hn,weightedWord]
  · have hr : 0<(n-1)%m+1 := by omega
    have hle : (n - 1) % m + 1 ≤ m := Nat.succ_le_of_lt (Nat.mod_lt _ hm)
    change (if n=0 then 0 else (weightedNumerator m w).coeff ((n-1)%m+1)) =
      (if n=0 then 0 else w ((n-1)%m+1))
    have hlt : (n - 1) % m + 1 < m + 1 := Nat.lt_succ_of_le hle
    rw [if_neg hn,if_neg hn,weightedNumerator,PowerSeries.coeff_trunc,if_pos hlt]
    simp only [encodeWord,PowerSeries.coeff_mk]
    exact weightedWord_first m w _ hr hle

-- The prime prefix is an exact polynomial, not a numerical approximation.
def primePrefixWord (h n : ℕ) : ℤ := if n.Prime ∧ n≤h then 1 else 0

def primeWord (n : ℕ) : ℤ := if n.Prime then 1 else 0

theorem X14_prime_prefix_coeff (M h X n : ℕ) (_hh : 1≤h) (_hX : h≤X)
    (hb : X<(h+1)^2) (horizon : Horizon M h) (hn : n≤X) :
    primeWord n=positiveWord M n-(if n=1 then 1 else 0)+primePrefixWord h n := by
  by_cases hz : n=0
  · subst n
    simp [primeWord,positiveWord,primePrefixWord]
  · have hs := X12_survivor M h n horizon (Nat.pos_of_ne_zero hz) (lt_of_le_of_lt hn hb)
    unfold primeWord positiveWord primePrefixWord occupancy
    simp only [if_neg hz,hs]
    by_cases h1 : n=1
    · subst n
      simp [Nat.not_prime_one]
    · by_cases hp : n.Prime
      · by_cases hle : n≤h
        · simp [h1,hp,hle,show ¬h<n by omega]
        · simp [h1,hp,hle,show h<n by omega]
      · simp [h1,hp]

noncomputable def primePrefixPolynomial (X : ℕ) : Polynomial ℤ :=
  PowerSeries.trunc (X+1) (encodeWord primeWord)

theorem X14_prime_prefix (M h X : ℕ) (hh : 1≤h) (hX : h≤X)
    (hb : X<(h+1)^2) (horizon : Horizon M h) :
    primePrefixPolynomial X =
      PowerSeries.trunc (X+1) (rasterSeries M)-Polynomial.X+
      PowerSeries.trunc (X+1) (encodeWord (primePrefixWord h)) := by
  apply Polynomial.ext
  intro n
  simp only [primePrefixPolynomial,Polynomial.coeff_add,Polynomial.coeff_sub,
    PowerSeries.coeff_trunc,rasterSeries,encodeWord,PowerSeries.coeff_mk,Polynomial.coeff_X]
  by_cases hn : n<X+1
  · simp only [if_pos hn]
    rw [X14_prime_prefix_coeff M h X n hh hX hb horizon (by omega)]
    by_cases h : n=1 <;> simp [h,eq_comm]
  · have hne : n≠1 := by omega
    simp [hn,hne,Ne.symm hne]


end TASAAppendixX


end


-- SOURCE ag/extensions/TASAAppendixX/Unified.lean

section


namespace TASAAppendixX
open TASA
open scoped BigOperators

-- Named propositions keep the integrated certificate inspectable by layer.
def GenesisLaw : Prop :=
  (∀ U V : GWord, (((Gupdate U V).1.length : ℤ),((Gupdate U V).2.length : ℤ)) =
    T ((U.length : ℤ),(V.length : ℤ))) ∧
  (∃! c : ℤ, Function.Bijective (G_A c) ∧
    ∃ v : ℤ × ℤ, (G_A c v).1 ≠ v.1) ∧
  (∀ x y : ℤ, x*(T (x,y)).2-y*(T (x,y)).1=Q (x,y)) ∧
  (∀ n : ℕ, Q (orbit n)=(-1 : ℤ)^n) ∧
  Function.Injective orbit ∧
  (∀ n : ℕ, orbit (2*n)=pellPair n) ∧
  (∀ a b c d : ℤ, a*d-b*c = -1 →
    ((∀ v : ℤ × ℤ, form a b c d v = 0 → v=(0,0)) ↔ a+d≠0)) ∧
  (∀ n : ℕ, MPH_x n^2-2*MPH_y n^2=1) ∧
  (∀ n k : ℕ, 0 < n → (halfTick (MPH_N n)^k=1 ↔ 2*n ∣ k)) ∧
  (∀ a b : ℕ, 0 < a → (MPH_N a ∣ MPH_N b ↔ a ∣ b)) ∧
  (∀ a b : ℕ, Nat.gcd (MPH_N a) (MPH_N b)=MPH_N (Nat.gcd a b))

theorem unified_generator : ∃! c : ℤ, Function.Bijective (G_A c) ∧
    ∃ v : ℤ × ℤ, (G_A c v).1 ≠ v.1 := by
  refine ⟨2, ⟨(G_reversible_classification 2).mpr (Or.inr rfl), ?_⟩, ?_⟩
  · exact ⟨(0,1), by decide⟩
  · intro c hc
    exact G_generator_unique c hc.1 hc.2

theorem unified_genesis : GenesisLaw :=
  ⟨G_word_to_T, unified_generator, G_det_form, orbit_invariant,
    G_time_injective, G_full_tick, X1_classification, MPH_norm,
    X2_return_iff, X3_dvd_iff, GC_N_gcd⟩

def PhaseLaw : Prop :=
  (∀ n : ℕ, ∀ [NeZero n] [NeZero (2*n)],
    Nonempty (Multiplicative (ZMod n) ≃* G n) ∧
    Nonempty (Multiplicative (ZMod (2*n)) ≃* H n)) ∧
  Nonempty ((ZMod 6 ⧸ K20_phaseHom.ker) ≃+ ZMod 3) ∧
  (∀ n : ℕ, 0 < n →
    orderOf (halfTick (MPH_N n))=2*n ∧ orderOf (MPH_modP (MPH_N n))=n) ∧
  (∀ n k : ℕ, halfTick (MPH_N n)^(2*k)=MPH_modP (MPH_N n)^k) ∧
  (∀ n d : ℕ, ∀ h : d∣n, Function.Surjective (rho n d h)) ∧
  (∀ n d c : ℕ, ∀ hd : d∣n, ∀ hc : c∣d, ∀ u : G n,
    rho d c hc (rho n d hd u)=rho n c (dvd_trans hc hd) u) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → ∀ r : Fin a, ∀ s : Fin b,
    r.val ≡ s.val [MOD Nat.gcd a b] →
    ∃! k : Fin (Nat.lcm a b), k.val % a=r.val ∧ k.val % b=s.val) ∧
  (∀ k : ZMod 6, matrixReduction 5 (MPH_N 6) (by decide)
    (MPH_modP (MPH_N 6)^k.val)=K20_matrixPower k) ∧
  (∀ k : ZMod 6, areaMod 5 (pOrbit 5 k.val)=
    (if K20_reduce k=0 then 0 else if K20_reduce k=1 then 2 else 3))

theorem unified_phase : PhaseLaw :=
  ⟨fun n _ _ => ⟨⟨Psi n⟩,⟨Theta n⟩⟩, ⟨K20_quotientIso⟩,
    X2_order, X4_even_embedding, X5_surjective, X5_comp,
    X6_address_CRT, X5_phase_bridge, X5_phase_readout⟩

def ArithmeticLaw : Prop :=
  (∀ M a : ℕ, 0 < M → (Nat.gcd (MPH_N a) (MPH_N M)=2 ↔ Nat.Coprime M a)) ∧
  (∀ n : ℕ, 2 ≤ n → (n.Prime ↔ ∀ d : ℕ, 2 ≤ d → MPH_N d ∣ MPH_N n → d=n)) ∧
  (∀ M : ℕ, ∀ hM : 0 < M, (nextAddress M hM).Prime) ∧
  StrictMono zoomPrime ∧
  (∀ q : ℕ, q.Prime → ∃ k : ℕ, zoomPrime k=q) ∧
  (∀ J a : ℕ, occupancy (zoomLevel J).val a+
    ∑ j ∈ Finset.range J, removedBranch (zoomLevel j).val (zoomPrime j) a=1) ∧
  (∀ a : ℕ, 2 ≤ a → ∃ k : ℕ, zoomPrime k=a.minFac ∧
    removedBranch (zoomLevel k).val (zoomPrime k) a=1 ∧
    ∀ j < k, removedBranch (zoomLevel j).val (zoomPrime j) a=0)

theorem unified_arithmetic : ArithmeticLaw :=
  ⟨pell_survives_iff, X8_prime_return, X9_next_prime, X9_zoom_strict,
    X9_all_primes, X9_history_partition, X9_first_removed_branch⟩

def ResidualLaw : Prop :=
  (∀ M X : ℕ, countNodes M X=(X/M)*M.totient+countNodes M (X%M)) ∧
  (∀ M X : ℕ, residual M X=residual M (X%M)) ∧
  (∀ M X : ℕ, 0 < M →
    (residual M (X+1)-residual M X+(M.totient : ℤ))/(M : ℤ)=
      (occupancy M (X+1) : ℤ)) ∧
  (∀ M p X : ℕ, p.Prime → Nat.Coprime M p →
    countNodes (M*p) X+countNodes M (X/p)=countNodes M X) ∧
  (∀ M p X : ℕ, p.Prime → Nat.Coprime M p →
    residual (M*p) X=(p : ℤ)*(residual M X-residual M (X/p))+
      (M.totient : ℤ)*((X%p : ℕ) : ℤ)) ∧
  (∀ J X : ℕ, countNodes (zoomLevel J).val X+
    ∑ j ∈ Finset.range J, branchCount j X=X) ∧
  (∀ h X : ℕ, 1 ≤ h → h ≤ X → X < (h+1)^2 →
    (Nat.primeCounting X : ℚ)=(Nat.primeCounting h : ℚ)-1+
      density (lcmHorizon h)*(X : ℚ)+phaseError (lcmHorizon h) X)

theorem unified_residual : ResidualLaw :=
  ⟨X10_count, X10_residual_mod, X10_residual_inverse,
    X11_count_conservation, X11_residual_zoom, X11_history_count, X12_lcm_count⟩

end TASAAppendixX


end


