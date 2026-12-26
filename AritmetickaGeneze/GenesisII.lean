import AritmetickaGeneze.Filters
set_option Elab.async false
-- SOURCE ag/TASA/GenezeII/Algebra.lean

section



/-! TASA Geneze II, G.8–G.10. Native integer operations.
    Baseline: lean-complete f6b37240922ac39023dbc02f49f99e0ac753f118.
    This module extends, rather than replaces, the frozen mathematical sources. -/
open scoped BigOperators
namespace TASA.GenezeII
open TASA.AppendixY

noncomputable section

/- G.8: complementary registers, nested cuts and exact reconstruction. -/
def cut (r n : ℕ) (a : ℤ) : ℤ := if r ∣ n then a else 0
def kept (r n : ℕ) (a : ℤ) : ℤ := a - cut r n a
def signed (r n : ℕ) (a : ℤ) : ℤ := a - 2 * cut r n a

theorem complement_sum (r n : ℕ) (a : ℤ) :
    kept r n a + cut r n a = a := by
  unfold kept
  ring

attribute [-instance] Int.instNormedCommRing in
theorem complement_product (r n : ℕ) (a : ℤ) :
    kept r n a * cut r n a = 0 := by
  by_cases h : r ∣ n <;> simp [kept, cut, h]

theorem signed_difference (r n : ℕ) (a : ℤ) :
    signed r n a = kept r n a - cut r n a := by
  unfold signed kept
  ring

theorem complement_reconstruct (r n : ℕ) (a : ℤ) :
    a + signed r n a = 2 * kept r n a ∧
    a - signed r n a = 2 * cut r n a := by
  constructor
  · unfold signed kept
    ring
  · unfold signed
    ring

attribute [-instance] Int.instNormedCommRing in
theorem signed_square (r n : ℕ) (a : ℤ) (ha : a = 0 ∨ a = 1) :
    signed r n a ^ 2 = a := by
  rcases ha with ha | ha <;> subst a <;>
    by_cases h : r ∣ n <;> norm_num [signed, cut, h]

theorem native_binary (M n : ℕ) : Y_bit n M = 0 ∨ Y_bit n M = 1 := by
  have h := Y_bit_bounds n M
  omega

theorem native_signed_square (M r n : ℕ) :
    signed r n (Y_bit n M) ^ 2 = Y_bit n M :=
  signed_square r n (Y_bit n M) (native_binary M n)

def chain (p n : ℕ) (a : ℤ) (j : ℕ) : ℤ := cut (p^j) n a
def layer (p n : ℕ) (a : ℤ) (j : ℕ) : ℤ := chain p n a j - chain p n a (j+1)

theorem chain_zero (p n : ℕ) (a : ℤ) : chain p n a 0 = a := by
  simp [chain, cut]

theorem chain_nested (p n j : ℕ) (a : ℤ) (ha : a = 0 ∨ a = 1) :
    layer p n a j = 0 ∨ layer p n a j = 1 := by
  by_cases h : p^(j+1) ∣ n
  · have h' : p^j ∣ n := dvd_trans (by rw [pow_succ]; exact dvd_mul_right (p^j) p) h
    simp [layer, chain, cut, h, h']
  · by_cases h' : p^j ∣ n
    · simpa [layer, chain, cut, h, h'] using ha
    · simp [layer, chain, cut, h, h']

attribute [-instance] Int.instNormedCommRing in
theorem chain_history (p n : ℕ) (a : ℤ) (J : ℕ) :
    (∑ j ∈ Finset.range J, layer p n a j) + chain p n a J = a := by
  induction J with
  | zero => simp [chain_zero]
  | succ J ih =>
    rw [Finset.sum_range_succ]
    change (∑ j ∈ Finset.range J, layer p n a j) +
      (chain p n a J - chain p n a (J+1)) + chain p n a (J+1) = a
    linarith only [ih]

theorem signed_layer_step (p n : ℕ) (a : ℤ) (j : ℕ) :
    signed (p^(j+1)) n a - signed (p^j) n a = 2 * layer p n a j := by
  unfold signed layer chain
  ring

/- G.9: actual native prefix counts, signed residual and finite inverse. -/
def liftWord (r : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if r ∣ n then a (n/r) else 0

def signedLift (r : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  a n - 2 * liftWord r a n

-- The bridge to the frozen Pell occupancy, not a second occupancy definition.
theorem native_removed_lift (M r n : ℕ) (hn : 0 < n) (hc : Nat.Coprime r M) :
    cut r n (Y_bit n M) = liftWord r (fun a => Y_bit a M) n := by
  by_cases hd : r ∣ n
  · have he := Nat.div_mul_cancel hd
    have hq : 0 < n/r := Nat.pos_of_ne_zero (fun hz => by
      have hh : n = 0 := by
        calc
          n = n/r*r := he.symm
          _ = 0 := by rw [hz, zero_mul]
      exact (Nat.ne_of_gt hn) hh)
    have hh : Nat.Coprime n M ↔ Nat.Coprime (n/r) M := by
      constructor
      · intro h
        exact h.coprime_dvd_left ⟨r,he.symm⟩
      · intro h
        have h' := (Zoom.coprime_product M (n/r) r).mpr ⟨h.symm,hc.symm⟩
        rw [he] at h'
        exact h'.symm
    rw [cut, if_pos hd, liftWord, if_pos hd, Y_bit_native n M hn,
      Y_bit_native (n/r) M hq]
    change (if Nat.Coprime n M then (1:ℤ) else 0) =
      (if Nat.Coprime (n/r) M then 1 else 0)
    by_cases h : Nat.Coprime n M
    · simp only [if_pos h, if_pos (hh.mp h)]
    · have h' : ¬ Nat.Coprime (n/r) M := fun hq' => h (hh.mpr hq')
      simp only [if_neg h, if_neg h']
  · simp [cut, liftWord, hd]

theorem native_signed_lift (M r n : ℕ) (hn : 0 < n) (hc : Nat.Coprime r M) :
    signed r n (Y_bit n M) = signedLift r (fun a => Y_bit a M) n := by
  unfold signed signedLift
  rw [native_removed_lift M r n hn hc]

theorem lift_prefix (M r X : ℕ) :
    (∑ i ∈ Finset.range X, liftWord r (fun a => Y_bit a M) (i+1)) =
      Y_count M (X/r) := by
  induction X with
  | zero => simp [Y_count]
  | succ X ih =>
    rw [Finset.sum_range_succ, ih, liftWord]
    by_cases hd : r ∣ X+1
    · rw [if_pos hd, Nat.succ_div_of_dvd hd, Zoom.count_succ]
    · rw [if_neg hd, Nat.succ_div_of_not_dvd hd, add_zero]

def signedPrefix (M r X : ℕ) : ℤ := Y_count M X - 2 * Y_count M (X/r)

attribute [-instance] Int.instNormedCommRing in
theorem signed_prefix_exact (M r X : ℕ) :
    (∑ i ∈ Finset.range X, signedLift r (fun a => Y_bit a M) (i+1)) =
      signedPrefix M r X := by
  simp only [signedLift, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, lift_prefix]
  rfl

theorem signed_capacity (M r : ℕ) (hr : 0 < r) :
    signedPrefix M r (M*r) = ((r:ℤ)-2)*Reference.capacity M := by
  unfold signedPrefix
  rw [Reference.count_blocks, Nat.mul_div_cancel M hr]
  change (r:ℤ)*Reference.capacity M - 2*Reference.capacity M = _
  ring

theorem native_signed_prefix (M r X : ℕ) (hc : Nat.Coprime r M) :
    (∑ i ∈ Finset.range X, signed r (i+1) (Y_bit (i+1) M)) =
      signedPrefix M r X := by
  calc
    _ = ∑ i ∈ Finset.range X, signedLift r (fun a => Y_bit a M) (i+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact native_signed_lift M r (i+1) (by omega) hc
    _ = _ := signed_prefix_exact M r X

def signedResidue (M r X : ℕ) : ℤ :=
  ((M*r : ℕ):ℤ)*signedPrefix M r X - ((r:ℤ)-2)*Reference.capacity M*(X:ℤ)

theorem signed_residue_transport (M r X : ℕ) :
    signedResidue M r X =
      (r:ℤ)*Reference.residue M X - 2*(r:ℤ)*Reference.residue M (X/r) +
        2*Reference.capacity M*((X%r:ℕ):ℤ) := by
  have hx : (X:ℤ)=(r:ℤ)*((X/r:ℕ):ℤ)+((X%r:ℕ):ℤ) := by
    exact_mod_cast (Nat.div_add_mod X r).symm
  unfold signedResidue signedPrefix Reference.residue Y_res
  push_cast only [Nat.cast_mul]
  linear_combination 2*Reference.capacity M*hx

attribute [-instance] Int.instNormedCommRing in
theorem signed_capacity_dyadic (M : ℕ) : signedPrefix M 2 (M*2) = 0 := by
  rw [signed_capacity M 2 (by decide)]
  norm_num

attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem signed_capacity_zero_iff (M r : ℕ) (hr : 0 < r)
    (hc : Reference.capacity M ≠ 0) :
    signedPrefix M r (M*r) = 0 ↔ r = 2 := by
  rw [signed_capacity M r hr, mul_eq_zero]
  constructor
  · intro h
    have he := h.resolve_right hc
    omega
  · intro h
    subst r
    left
    norm_num

attribute [-instance] Int.instNormedCommRing in
theorem signedLift_injective (r : ℕ) (hr : 1 < r) :
    Function.Injective (signedLift r) := by
  intro f g heq
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrFun heq n
    by_cases hz : n = 0
    · subst n
      simp only [signedLift,liftWord,dvd_zero,if_true,Nat.zero_div] at he
      linarith only [he]
    · by_cases hd : r ∣ n
      · have hl : n/r < n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) hr
        have hfg := ih (n/r) hl
        simp only [signedLift,liftWord,if_pos hd] at he
        rw [hfg] at he
        linarith only [he]
      · simpa [signedLift,liftWord,hd] using he

-- Bounded inverse: every positive address is recovered by depth n-1 at latest.
def inversePartial (r : ℕ) (d : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => d n
  | t+1, n => d n + 2 * liftWord r (inversePartial r d t) n

attribute [-instance] Int.instNormedCommRing in
theorem finite_inverse (r : ℕ) (a : ℕ → ℤ) (hr : 1 < r) :
    ∀ t n : ℕ, 0 < n → n ≤ t+1 → inversePartial r (signedLift r a) t n = a n := by
  intro t
  induction t with
  | zero =>
    intro n hn hnt
    have h1 : n = 1 := by omega
    subst n
    have hd : ¬ r ∣ (1:ℕ) := by
      intro h
      have he := Nat.dvd_one.mp h
      omega
    simp [inversePartial,signedLift,liftWord,hd]
  | succ t ih =>
    intro n hn hnt
    by_cases hd : r ∣ n
    · have hq : 0 < n/r := Nat.pos_of_ne_zero (fun hz => by
        have he := Nat.div_mul_cancel hd
        rw [hz,zero_mul] at he
        omega)
      have hl := Nat.div_lt_self hn hr
      have hi := ih (n/r) hq (by omega)
      rw [inversePartial]
      change signedLift r a n + 2 * liftWord r (inversePartial r (signedLift r a) t) n = a n
      rw [liftWord, if_pos hd, hi, signedLift, liftWord, if_pos hd]
      ring
    · simp [inversePartial,signedLift,liftWord,hd]

def unitWord (n : ℕ) : ℤ := if n=1 then 1 else 0

attribute [-instance] Int.instNormedCommRing in
theorem zoom_is_not_iteration :
    signedLift 4 unitWord ≠ signedLift 2 (signedLift 2 unitWord) := by
  intro h
  have he := congrFun h 2
  norm_num [signedLift,liftWord,unitWord] at he

/- G.10: sum/difference, reversible closure and the original Pell step. -/
abbrev Pair := ℤ × ℤ

def H (w : Pair) : Pair := (w.1+w.2,w.1-w.2)
def U (w : Pair) : Pair := (2*w.1+w.2,w.1)
def Uinv (w : Pair) : Pair := (w.2,w.1-2*w.2)
def B (v : Pair) : Pair := (v.1+v.2,v.2)
def Binv (w : Pair) : Pair := (w.1-w.2,w.2)
def QH (w : Pair) : ℤ := w.1^2-2*w.1*w.2-w.2^2
def det (w v : Pair) : ℤ := w.1*v.2-w.2*v.1

theorem H_square (w : Pair) : H (H w) = (2*w.1,2*w.2) := by
  apply Prod.ext <;> simp [H] <;> ring

theorem H_image_parity (w : Pair) : (∃ v : Pair, H v = w) ↔ 2 ∣ w.1-w.2 := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨v.2,?_⟩
    simp [H]
    ring
  · rintro ⟨d,hd⟩
    refine ⟨(w.2+d,d),?_⟩
    apply Prod.ext <;> simp [H]
    omega

theorem U_from_sum_difference (w : Pair) :
    U w = (w.1+(H w).1,w.2+(H w).2) := by
  apply Prod.ext <;> simp [U,H]
  ring

theorem U_left_inverse (w : Pair) : Uinv (U w) = w := by
  apply Prod.ext <;> simp [U,Uinv]

theorem U_right_inverse (w : Pair) : U (Uinv w) = w := by
  apply Prod.ext <;> simp [U,Uinv]

theorem basis_inverse (v : Pair) : Binv (B v) = v := by
  apply Prod.ext <;> simp [B,Binv]

theorem basis_inverse_other (w : Pair) : B (Binv w) = w := by
  apply Prod.ext <;> simp [B,Binv]

-- Uses the original operator, not a newly postulated Pell map.
theorem pell_intertwining (v : Pair) : U (B v) = B (GenesisRoot.step v) := by
  apply Prod.ext <;> simp [U,B,GenesisRoot.step,GenesisRoot.G_A]
  ring

theorem norm_intertwining (v : Pair) : QH (B v) = GenesisRoot.phase v := by
  rw [GenesisRoot.phase_explicit]
  simp [QH,B]
  ring

theorem determinant_form (w : Pair) : det w (U w) = QH w := by
  simp [det,U,QH]
  ring

theorem orientation_flip (w : Pair) : QH (U w) = -QH w := by
  simp [QH,U]
  ring

attribute [-instance] Int.instNormedCommRing in
theorem full_return (w : Pair) : QH (U (U w)) = QH w := by
  rw [orientation_flip,orientation_flip,neg_neg]

-- Determinant of I+cH; among nonnegative c only c=1 is nontrivial and unimodular.
theorem sum_difference_det (c : ℤ) : (1+c)*(1-c)-c*c = 1-2*c^2 := by ring

attribute [-instance] Int.instNormedCommRing in
theorem unimodular_classification (c : ℤ) :
    (1-2*c^2 = 1 ∨ 1-2*c^2 = -1) ↔ (c = -1 ∨ c = 0 ∨ c = 1) := by
  constructor
  · intro h
    have hb : c^2 ≤ 1 := by rcases h with h | h <;> nlinarith only [h]
    have hlow : -1 ≤ c := by
      by_contra hn
      have h1 : 0 ≤ -c-2 := by omega
      have h2 : 0 ≤ -c+2 := by omega
      nlinarith only [hb,mul_nonneg h1 h2]
    have hhigh : c ≤ 1 := by
      by_contra hn
      have h1 : 0 ≤ c-2 := by omega
      have h2 : 0 ≤ c+2 := by omega
      nlinarith only [hb,mul_nonneg h1 h2]
    omega
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem unique_nonnegative_step (c : ℤ) (hc : 0 < c) :
    ((1+c)*(1-c)-c*c = 1 ∨ (1+c)*(1-c)-c*c = -1) ↔ c = 1 := by
  rw [sum_difference_det, unimodular_classification]
  omega

def capState (C r : ℤ) : Pair := (C*(r-1),C)

theorem genealogy_defect (p r C : ℤ) :
    ((U (capState C r)).1-(capState C (p*r)).1,
     (U (capState C r)).2-(capState C (p*r)).2) =
      (C*(2-p)*r,C*(r-2)) := by
  apply Prod.ext <;> simp [U,capState] <;> ring

-- The raw capacity pair is NOT in general the next Pell state.
attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem capacity_pell_intersection (p r C : ℤ) (hC : 0 < C) :
    U (capState C r) = capState C (p*r) ↔ p = 2 ∧ r = 2 := by
  constructor
  · intro h
    have he := genealogy_defect p r C
    rw [h] at he
    simp only [sub_self] at he
    have h2 : 0 = C*(r-2) := congrArg Prod.snd he
    have hz : C*(r-2)=0 := h2.symm
    have hr : r-2=0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hC)
    have hr2 : r=2 := by omega
    have h1 : 0 = C*(2-p)*r := congrArg Prod.fst he
    rw [hr2] at h1
    have hz1 : C*(2-p)*2=0 := h1.symm
    have hz2 : C*(2-p)=0 := (mul_eq_zero.mp hz1).resolve_right (by norm_num)
    have hp : 2-p=0 := (mul_eq_zero.mp hz2).resolve_left (ne_of_gt hC)
    exact ⟨by omega,hr2⟩
  · rintro ⟨rfl,rfl⟩
    apply Prod.ext <;> simp [U,capState]
    ring

-- Joint certificate of the established bridges, with explicit domains.
theorem algebra_core (M r n X : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hc : Nat.Coprime r M) (v : Pair) :
    signed r n (Y_bit n M)^2 = Y_bit n M ∧
    signed r n (Y_bit n M) = signedLift r (fun a => Y_bit a M) n ∧
    signedPrefix M r (M*r) = ((r:ℤ)-2)*Reference.capacity M ∧
    signedResidue M r X =
      (r:ℤ)*Reference.residue M X - 2*(r:ℤ)*Reference.residue M (X/r) +
        2*Reference.capacity M*((X%r:ℕ):ℤ) ∧
    U (B v) = B (GenesisRoot.step v) ∧ QH (B v) = GenesisRoot.phase v :=
  ⟨native_signed_square M r n, native_signed_lift M r n hn hc,
    signed_capacity M r hr, signed_residue_transport M r X,
    pell_intertwining v, norm_intertwining v⟩

end
end TASA.GenezeII



end


-- SOURCE ag/TASA/GenezeII/Phase.lean

section



/-! G.11–G.12: the full original Pell tick, its dyadic return,
four-channel phase readout and rational rotation operator. -/
namespace TASA.GenezeII.Phase
open TASA.GenezeII

def state : ℕ → Pair
  | 0 => (1,0)
  | n+1 => GenesisRoot.step (state n)

def p (n : ℕ) : ℤ := (state n).1
def q (n : ℕ) : ℤ := (state n).2

theorem p_step (n : ℕ) : p (n+1)=p n+2*q n := rfl
theorem q_step (n : ℕ) : q (n+1)=p n+q n := rfl

theorem norm_tick (n : ℕ) : GenesisRoot.phase (state n)=(-1:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [state, GenesisRoot.phase_transport, ih, pow_succ]
    ring

theorem norm_coordinates (n : ℕ) : p n^2-2*q n^2=(-1:ℤ)^n := by
  simpa only [GenesisRoot.phase_explicit,p,q] using norm_tick n

theorem p_odd (n : ℕ) : p n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [p_step]
    omega

theorem p_two (n : ℕ) : p (n+2)=3*p n+4*q n := by
  rw [p_step (n+1),p_step n,q_step n]
  ring

theorem q_two (n : ℕ) : q (n+2)=2*p n+3*q n := by
  rw [q_step (n+1),p_step n,q_step n]
  ring

theorem p_ladder (n : ℕ) : p (n+4)=6*p (n+2)-p n := by
  change p ((n+2)+2)=_
  rw [p_two (n+2),p_two n,q_two n]
  ring

theorem q_ladder (n : ℕ) : q (n+4)=6*q (n+2)-q n := by
  change q ((n+2)+2)=_
  rw [q_two (n+2),p_two n,q_two n]
  ring

theorem four_scalar_ladders (n : ℕ) :
    p (2*(n+2))=6*p (2*(n+1))-p (2*n) ∧
    p (2*(n+2)+1)=6*p (2*(n+1)+1)-p (2*n+1) ∧
    q (2*(n+2))=6*q (2*(n+1))-q (2*n) ∧
    q (2*(n+2)+1)=6*q (2*(n+1)+1)-q (2*n+1) := by
  have h1 : 2*(n+1)=2*n+2 := by omega
  have h2 : 2*(n+2)=2*n+4 := by omega
  have h3 : 2*(n+1)+1=(2*n+1)+2 := by omega
  have h4 : 2*(n+2)+1=(2*n+1)+4 := by omega
  exact ⟨by rw [h2,h1]; exact p_ladder (2*n),
    by rw [h4,h3]; exact p_ladder (2*n+1),
    by rw [h2,h1]; exact q_ladder (2*n),
    by rw [h4,h3]; exact q_ladder (2*n+1)⟩

attribute [-instance] Int.instNormedCommRing in
theorem pair_add (n m : ℕ) :
    p (n+m)=p n*p m+2*q n*q m ∧
    q (n+m)=q n*p m+p n*q m := by
  induction m with
  | zero =>
    simp [p,q,state]
  | succ m ih =>
    change p ((n+m)+1)=_ ∧ q ((n+m)+1)=_
    rw [p_step (n+m),q_step (n+m),ih.1,ih.2,p_step m,q_step m]
    constructor <;> ring

theorem determinant_adjacent (n : ℕ) :
    p n*q (n+1)-q n*p (n+1)=(-1:ℤ)^n := by
  rw [p_step,q_step]
  calc
    _ = p n^2-2*q n^2 := by ring
    _ = _ := norm_coordinates n

theorem phase_period_four (n : ℕ) :
    p (n+4)%4=p n%4 ∧ q (n+4)%4=q n%4 := by
  change p ((n+2)+2)%4=_ ∧ q ((n+2)+2)%4=_
  rw [p_two (n+2),q_two (n+2),p_two n,q_two n]
  constructor <;> omega

theorem phase_four_blocks (m r : ℕ) :
    p (4*m+r)%4=p r%4 ∧ q (4*m+r)%4=q r%4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4*(m+1)+r=4*m+r+4 by omega]
    exact ⟨(phase_period_four (4*m+r)).1.trans ih.1,
      (phase_period_four (4*m+r)).2.trans ih.2⟩

attribute [-instance] Int.instNormedCommRing in
theorem phase_four_table (m : ℕ) :
    (p (4*m)%4=1 ∧ q (4*m)%4=0) ∧
    (p (4*m+1)%4=1 ∧ q (4*m+1)%4=1) ∧
    (p (4*m+2)%4=3 ∧ q (4*m+2)%4=2) ∧
    (p (4*m+3)%4=3 ∧ q (4*m+3)%4=1) := by
  have h0 := phase_four_blocks m 0
  have h1 := phase_four_blocks m 1
  have h2 := phase_four_blocks m 2
  have h3 := phase_four_blocks m 3
  norm_num [p,q,state,GenesisRoot.step,GenesisRoot.G_A] at h0 h1 h2 h3 ⊢
  exact ⟨h0,h1,h2,h3⟩

-- The two-step ladder is the original frozen P-orbit, not a second generator.
theorem frozen_ladder (n : ℕ) :
    p (2*n)=MPH_x n ∧ q (2*n)=MPH_y n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,p_two,q_two,
      (MPH_step n).1,(MPH_step n).2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

-- Exact 2-adic coefficient: the lower entry has precisely the stated valuation.
attribute [-instance] Int.instNormedCommRing in
theorem dyadic_coeff_succ (m : ℕ) :
    ∃ a b : ℤ, p (2^(m+1))=1+(2:ℤ)^(m+1)*a ∧
      q (2^(m+1))=(2:ℤ)^(m+1)*b ∧ b%2=1 := by
  induction m with
  | zero =>
    refine ⟨1,1,?_⟩
    decide
  | succ m ih =>
    obtain ⟨a,b,hp,hq,hb⟩ := ih
    have he : (2:ℕ)^(m+1)+(2:ℕ)^(m+1)=2^(m+2) := by
      rw [pow_succ 2 (m+1)]
      ring
    have hn : p (2^(m+1))^2-2*q (2^(m+1))^2=1 := by
      rw [norm_coordinates,pow_succ (2:ℕ) m,mul_comm (2^m) 2,pow_mul]
      norm_num
    have hpa : p (2^(m+1)+2^(m+1))=1+4*q (2^(m+1))^2 := by
      rw [(pair_add (2^(m+1)) (2^(m+1))).1]
      nlinarith only [hn]
    refine ⟨2*(2:ℤ)^(m+1)*b^2,p (2^(m+1))*b,?_,?_,?_⟩
    · change p (2^(m+2))=_
      rw [← he,hpa,hq,pow_succ (2:ℤ) (m+1)]
      ring
    · change q (2^(m+2))=_
      rw [← he,(pair_add (2^(m+1)) (2^(m+1))).2]
      conv_lhs => rw [hq]
      rw [pow_succ (2:ℤ) (m+1)]
      ring
    · rw [Int.mul_emod,p_odd,hb]
      decide

theorem dyadic_coeff (m : ℕ) :
    ∃ a b : ℤ, p (2^m)=1+(2:ℤ)^m*a ∧
      q (2^m)=(2:ℤ)^m*b ∧ b%2=1 := by
  cases m with
  | zero => exact ⟨0,1,by decide⟩
  | succ m => exact dyadic_coeff_succ m

attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem dyadic_q_not_next (m : ℕ) : ¬ (2:ℤ)^(m+1) ∣ q (2^m) := by
  obtain ⟨a,b,_,hb,hodd⟩ := dyadic_coeff m
  rintro ⟨c,hc⟩
  rw [hb,pow_succ] at hc
  have hz : (2:ℤ)^m*(b-2*c)=0 := by linear_combination hc
  have he := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
  omega

def tickMat (M : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod M) := !![1,2;1,1]

theorem tick_power (M n : ℕ) :
    tickMat M ^ n =
      !![(p n : ZMod M),2*(q n : ZMod M);(q n : ZMod M),(p n : ZMod M)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [p,q,state,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,ih,p_step,q_step]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [tickMat,Matrix.mul_apply,Fin.sum_univ_succ,Int.cast_add,Int.cast_mul] <;> ring

theorem dyadic_tick_return (m : ℕ) : tickMat (2^m) ^ (2^m) = 1 := by
  obtain ⟨a,b,ha,hb,_⟩ := dyadic_coeff m
  have h1 : ((2^m:ℕ):ℤ) ∣ p (2^m)-1 := by
    refine ⟨a,?_⟩
    push_cast
    rw [ha]
    ring
  have h2 : ((2^m:ℕ):ℤ) ∣ q (2^m) := by
    refine ⟨b,?_⟩
    push_cast
    exact hb
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd (p (2^m)-1) (2^m)).mpr h1
  push_cast at hx
  have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd (q (2^m)) (2^m)).mpr h2
  rw [tick_power]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,sub_eq_zero.mp hx,hy]

theorem dyadic_tick_half (m : ℕ) : tickMat (2^(m+1)) ^ (2^m) ≠ 1 := by
  intro h
  rw [tick_power] at h
  have hy := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod (2^(m+1))) => A 1 0) h
  simp [Matrix.one_apply] at hy
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (q (2^m)) (2^(m+1))).mp hy
  push_cast at hd
  exact dyadic_q_not_next m hd

theorem dyadic_exact_order (m : ℕ) : orderOf (tickMat (2^m))=2^m := by
  cases m with
  | zero =>
    have hd := orderOf_dvd_of_pow_eq_one (dyadic_tick_return 0)
    have h : orderOf (tickMat 1) ∣ 1 := by simpa using hd
    simpa using Nat.dvd_one.mp h
  | succ m =>
    have hd := orderOf_dvd_of_pow_eq_one (dyadic_tick_return (m+1))
    obtain ⟨e,he,ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    by_contra hn
    have hexp_le : e ≤ m := by
      by_contra hh
      have heq : e=m+1 := by omega
      exact hn (by simpa [heq] using ho)
    have hdiv : orderOf (tickMat (2^(m+1))) ∣ 2^m := by
      rw [ho]
      exact pow_dvd_pow _ hexp_le
    obtain ⟨t,ht⟩ := hdiv
    apply dyadic_tick_half m
    rw [ht,pow_mul,pow_orderOf_eq_one,one_pow]

-- G.12: four-channel phase coordinates. No analytic zeros are assumed.
abbrev Quad (R : Type) := R × R × R × R

def shift (v : Quad ℤ) : Quad ℤ := (v.2.1,v.2.2.1,v.2.2.2,v.1)
def readFour (v : Quad ℤ) : Quad ℤ :=
  (v.1+v.2.1+v.2.2.1+v.2.2.2,
   v.1-v.2.1+v.2.2.1-v.2.2.2,
   v.1-v.2.2.1,v.2.1-v.2.2.2)

def phaseShift (v : Quad ℤ) : Quad ℤ := (v.1,-v.2.1,v.2.2.2,-v.2.2.1)

theorem read_shift (v : Quad ℤ) : readFour (shift v)=phaseShift (readFour v) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [readFour,shift,phaseShift]
  all_goals ring

def decodeFour (v : Quad ℤ) : Quad ℤ :=
  (v.1+v.2.1+2*v.2.2.1,v.1-v.2.1+2*v.2.2.2,
   v.1+v.2.1-2*v.2.2.1,v.1-v.2.1-2*v.2.2.2)

theorem read_inverse_four (v : Quad ℤ) :
    decodeFour (readFour v)=(4*v.1,4*v.2.1,4*v.2.2.1,4*v.2.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [decodeFour,readFour]
  all_goals ring

attribute [-instance] Int.instNormedCommRing in
theorem phase_shift_square (v : Quad ℤ) :
    phaseShift (phaseShift v)=(v.1,v.2.1,-v.2.2.1,-v.2.2.2) := by
  simp [phaseShift]

attribute [-instance] Int.instNormedCommRing in
theorem phase_shift_fourth (v : Quad ℤ) :
    phaseShift (phaseShift (phaseShift (phaseShift v)))=v := by
  simp [phaseShift]

-- Matrix coordinates (a,b,c,d), left multiplication by H/2,
-- right multiplication by J, and exact rational energy.
def mix (v : Quad ℚ) : Quad ℚ :=
  ((v.1+v.2.2.1)/2,(v.2.1+v.2.2.2)/2,
   (v.1-v.2.2.1)/2,(v.2.1-v.2.2.2)/2)
def rightJ (v : Quad ℚ) : Quad ℚ := (-v.2.1,v.1,-v.2.2.2,v.2.2.1)
def scale (c : ℚ) (v : Quad ℚ) : Quad ℚ :=
  (c*v.1,c*v.2.1,c*v.2.2.1,c*v.2.2.2)
def energy (v : Quad ℚ) : ℚ := v.1^2+v.2.1^2+v.2.2.1^2+v.2.2.2^2

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem mix_square (v : Quad ℚ) : mix (mix v)=scale (1/2) v := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [mix,scale]
  all_goals ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rightJ_square (v : Quad ℚ) : rightJ (rightJ v)=scale (-1) v := by
  simp [rightJ,scale]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem mix_commutes_rightJ (v : Quad ℚ) : mix (rightJ v)=rightJ (mix v) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [mix,rightJ]
  all_goals ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem mix_energy (v : Quad ℚ) : energy (mix v)=energy v/2 := by
  unfold mix energy
  dsimp
  ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rightJ_energy (v : Quad ℚ) : energy (rightJ v)=energy v := by
  unfold rightJ energy
  dsimp
  ring

def rightPhase (k : ℕ) (v : Quad ℚ) : Quad ℚ :=
  if k%4=0 then v else if k%4=1 then rightJ v
  else if k%4=2 then rightJ (rightJ v) else rightJ (rightJ (rightJ v))

def G (k : ℕ) (v : Quad ℚ) : Quad ℚ := rightPhase k (mix v)

theorem G_energy (k : ℕ) (v : Quad ℚ) : energy (G k v)=energy v/2 := by
  unfold G rightPhase
  split_ifs <;> simp only [rightJ_energy,mix_energy]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem G_square (k : ℕ) (v : Quad ℚ) :
    G k (G k v)=scale (if k%2=0 then 1/2 else -1/2) v := by
  have h : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases h with h | h | h | h
  · have hh : k%2=0 := by omega
    simpa [G,rightPhase,h,hh] using mix_square v
  · have hh : k%2≠0 := by omega
    simp [G,rightPhase,h,hh]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp only [mix,rightJ,scale]
    all_goals ring
  · have hh : k%2=0 := by omega
    simp [G,rightPhase,h,hh]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp only [mix,rightJ,scale]
    all_goals ring
  · have hh : k%2≠0 := by omega
    simp [G,rightPhase,h,hh]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp only [mix,rightJ,scale]
    all_goals ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem G_fourth (k : ℕ) (v : Quad ℚ) :
    G k (G k (G k (G k v)))=scale (1/4) v := by
  rw [G_square k (G k (G k v)),G_square k v]
  by_cases h : k%2=0
  · rw [if_pos h]
    simp only [scale]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals ring
  · rw [if_neg h]
    simp only [scale]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals ring

def iterG (k : ℕ) : ℕ → Quad ℚ → Quad ℚ
  | 0,v => v
  | n+1,v => G k (iterG k n v)

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem iter_energy (k n : ℕ) (v : Quad ℚ) :
    energy (iterG k n v)=energy v/(2:ℚ)^n := by
  induction n with
  | zero => simp [iterG]
  | succ n ih =>
    rw [iterG,G_energy,ih,pow_succ]
    ring

end TASA.GenezeII.Phase



end


-- SOURCE ag/TASA/GenezeII/Spectrum.lean

section



open scoped BigOperators

/-! G.12 continuation and G.13–G.16: rotation residual, complementary
binomial spectrum, exact rational birth addresses, and the original
Pell return modulus. The complex root parametrization is a separate
obligation; the address algebra below uses exact natural numbers. -/
namespace TASA.GenezeII.Spectrum
open TASA.GenezeII
open TASA.AppendixY

-- G.12: a rational rotation and its exact residual energy.
def rotate (u v : ℚ) (x : Phase.Quad ℚ) : Phase.Quad ℚ :=
  (u*x.1-v*x.2.1,v*x.1+u*x.2.1,
   u*x.2.2.1-v*x.2.2.2,v*x.2.2.1+u*x.2.2.2)

def subQuad (x y : Phase.Quad ℚ) : Phase.Quad ℚ :=
  (x.1-y.1,x.2.1-y.2.1,x.2.2.1-y.2.2.1,x.2.2.2-y.2.2.2)

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rotation_energy (u v : ℚ) (x : Phase.Quad ℚ) :
    Phase.energy (rotate u v x)=(u^2+v^2)*Phase.energy x := by
  simp only [rotate,Phase.energy]
  ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rotation_residual (u v : ℚ) (x : Phase.Quad ℚ)
    (h : u^2+v^2=1) :
    Phase.energy (subQuad x (rotate u v (rotate u v x))) =
      4*v^2*Phase.energy x := by
  calc
    _ = (4*v^2+(u^2+v^2-1)^2)*Phase.energy x := by
      simp only [subQuad,rotate,Phase.energy]
      ring
    _ = _ := by rw [h]; ring

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem rational_rotation_unit (a b : ℚ) (h : a^2+b^2≠0) :
    ((a^2-b^2)/(a^2+b^2))^2+((2*a*b)/(a^2+b^2))^2=1 := by
  field_simp [h]
  ring

-- G.13: exact binomial identities, over any commutative ring.
def w {R : Type*} [CommRing R] (z : R) : R := 2*z^2
def classA {R : Type*} [CommRing R] (k : ℕ) (z : R) : R := 1-w z^k
def classB {R : Type*} [CommRing R] (k : ℕ) (z : R) : R := 1+w z^k

theorem w_power {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    w z^k=(2:R)^k*z^(2*k) := by
  unfold w
  rw [mul_pow,pow_mul]

theorem classA_form {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    classA k z=1-(2:R)^k*z^(2*k) := by
  rw [classA,w_power]

theorem classB_form {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    classB k z=1+(2:R)^k*z^(2*k) := by
  rw [classB,w_power]

theorem class_sum {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    classA k z+classB k z=2 := by
  unfold classA classB
  ring

theorem class_product {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    classA k z*classB k z=1-w z^(2*k) := by
  unfold classA classB
  rw [pow_mul]
  ring

theorem classA_zero {F : Type*} [Field F] (k : ℕ) (z : F) :
    classA k z=0 ↔ w z^k=1 := by
  unfold classA
  constructor
  · intro h
    exact (sub_eq_zero.mp h).symm
  · intro h
    rw [h,sub_self]

theorem classB_zero {F : Type*} [Field F] (k : ℕ) (z : F) :
    classB k z=0 ↔ w z^k= -1 := by
  unfold classB
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h,add_neg_cancel]

theorem spectrum_union {F : Type*} [Field F] (k : ℕ) (z : F) :
    w z^(2*k)=1 ↔ classA k z=0 ∨ classB k z=0 := by
  rw [← mul_eq_zero, class_product]
  constructor
  · intro h
    rw [h,sub_self]
  · intro h
    exact (sub_eq_zero.mp h).symm

theorem spectrum_disjoint {F : Type*} [Field F] [CharZero F]
    (k : ℕ) (z : F) : ¬ (classA k z=0 ∧ classB k z=0) := by
  intro h
  have hs := class_sum k z
  rw [h.1,h.2,add_zero] at hs
  exact (by norm_num : (0:F)≠2) hs

-- G.14: inherited zeros follow exact powers; signs cannot be guessed
-- from numerical proximity. These laws include both branch types.
theorem descendant_power {R : Type*} [CommRing R]
    (z : R) (k m : ℕ) (e : R) (h : w z^k=e) :
    w z^(k*m)=e^m := by rw [pow_mul,h]

theorem A_inherited {F : Type*} [Field F] (z : F) (k m : ℕ)
    (h : classA k z=0) : classA (k*m) z=0 := by
  apply (classA_zero _ _).mpr
  rw [descendant_power z k m 1 ((classA_zero _ _).mp h),one_pow]

theorem B_inherited_even {F : Type*} [Field F] (z : F) (k m : ℕ)
    (h : classB k z=0) : classA (k*(2*m)) z=0 := by
  apply (classA_zero _ _).mpr
  rw [descendant_power z k (2*m) (-1) ((classB_zero _ _).mp h),pow_mul]
  norm_num

theorem B_inherited_odd {F : Type*} [Field F] (z : F) (k m : ℕ)
    (h : classB k z=0) : classB (k*(2*m+1)) z=0 := by
  apply (classB_zero _ _).mpr
  rw [descendant_power z k (2*m+1) (-1) ((classB_zero _ _).mp h),pow_succ,pow_mul]
  norm_num

theorem common_power_constraint {R : Type*} [CommRing R]
    (z : R) (k h u v : ℕ) (e f : R)
    (hk : w z^k=e) (hh : w z^h=f) (he : k*u=h*v) :
    e^u=f^v := by
  rw [← hk,← hh,← pow_mul,← pow_mul,he]

-- G.15: exact phase-address equality j/(4k)=l/(4h), via cross products.
def sameAddress (k j h l : ℕ) : Prop := j*h=l*k

theorem sameAddress_scale (k j m : ℕ) :
    sameAddress k j (m*k) (m*j) := by
  unfold sameAddress
  ring

attribute [-instance] Int.instNormedCommRing in
theorem address_scale_in_range (k j m : ℕ) (hj : j < 4*k) (hm : 0 < m) :
    m*j < 4*(m*k) := by
  have h := Nat.mul_lt_mul_of_pos_left hj hm
  nlinarith only [h]

def fresh (k j : ℕ) : Prop :=
  ∀ h l : ℕ, 0<h → h<k → l<4*h → ¬ sameAddress k j h l

theorem coprime_minimum_depth (k j h l : ℕ) (hh : 0<h)
    (hc : Nat.Coprime k j) (he : sameAddress k j h l) : k≤h := by
  have hd : k ∣ j*h := ⟨l,by simpa [sameAddress,mul_comm] using he⟩
  exact Nat.le_of_dvd hh (hc.dvd_of_dvd_mul_left hd)

theorem coprime_fresh (k j : ℕ) (hc : Nat.Coprime k j) : fresh k j := by
  intro h l hh hlt _ he
  exact (not_le_of_gt hlt) (coprime_minimum_depth k j h l hh hc he)

attribute [-instance] Int.instNormedCommRing in
theorem common_divisor_earlier (k j g h l : ℕ)
    (hk : k=g*h) (hj : j=g*l) (hg : 1<g) (hh : 0<h)
    (hr : j<4*k) : ¬ fresh k j := by
  have hlt : h<k := by
    rw [hk]
    simpa using Nat.mul_lt_mul_of_pos_right hg hh
  have hl : l<4*h := by
    by_contra hn
    have hm := Nat.mul_le_mul_left g (show 4*h≤l by omega)
    rw [hk,hj] at hr
    nlinarith only [hr,hm]
  intro hf
  apply hf h l hh hlt hl
  unfold sameAddress
  rw [hk,hj]
  ring

theorem fresh_iff_coprime (k j : ℕ) (hk : 0<k) (hj : j<4*k) :
    fresh k j ↔ Nat.Coprime k j := by
  constructor
  · intro hf
    by_contra hn
    let g := Nat.gcd k j
    have hg0 : 0<g := Nat.gcd_pos_of_pos_left j hk
    have hg1 : g≠1 := hn
    have hg : 1<g := by omega
    obtain ⟨h,hh⟩ := Nat.gcd_dvd_left k j
    obtain ⟨l,hl⟩ := Nat.gcd_dvd_right k j
    change k=g*h at hh
    change j=g*l at hl
    have hh0 : 0<h := by
      by_contra hz
      have he : h=0 := by omega
      rw [he,mul_zero] at hh
      omega
    exact (common_divisor_earlier k j g h l hh hl hg hh0 hj) hf
  · exact coprime_fresh k j

-- Each address j has a unique quarter-sector r and remainder a.
attribute [-instance] Int.instNormedCommRing in
theorem sector_address_range (k r a : ℕ) (hr : r<4) (ha : a<k) :
    a+k*r<4*k := by
  have hb := Nat.mul_le_mul_left k (show r≤3 by omega)
  nlinarith only [ha,hb]

theorem sector_fresh (k r a : ℕ) (hk : 0<k) (hr : r<4) (ha : a<k) :
    fresh k (a+k*r) ↔ Nat.Coprime k a := by
  rw [fresh_iff_coprime _ _ hk (sector_address_range k r a hr ha)]
  exact Nat.coprime_add_mul_left_right k a r

theorem sector_decomposition (k j : ℕ) (hk : 0<k) (hj : j<4*k) :
    ∃ r a : ℕ, r<4 ∧ a<k ∧ j=a+k*r := by
  refine ⟨j/k,j%k,?_,Nat.mod_lt j hk,(Nat.mod_add_div j k).symm⟩
  apply (Nat.div_lt_iff_lt_mul hk).2
  simpa [mul_comm] using hj

theorem sector_unique (k r s a b : ℕ) (hk : 0<k)
    (ha : a<k) (hb : b<k) (he : a+k*r=b+k*s) :
    r=s ∧ a=b := by
  have hm := congrArg (fun x : ℕ => x%k) he
  simp [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hm
  have hs : k*r=k*s := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hk hs,hm⟩

-- Capacity is read from the original Pell register (X.3), rather than
-- supplied by an independent arithmetic counting function.
attribute [-instance] Int.instNormedCommRing Int.instNormMulClass in
theorem native_bit_iff (k a : ℕ) (hk : 0 < k) :
    BridgeX.rootBit k a = 1 ↔ Nat.Coprime k a := by
  unfold BridgeX.rootBit
  have he := BridgeX.X3_coprime k a hk
  change Nat.gcd (BridgeX.rootN k) (BridgeX.rootN a)=2 ↔ Nat.Coprime k a at he
  by_cases h : Nat.gcd (BridgeX.rootN k) (BridgeX.rootN a)=2
  · rw [if_pos h]
    exact ⟨fun _ => he.mp h, fun _ => rfl⟩
  · have hn : ¬ Nat.Coprime k a := fun hh => h (he.mpr hh)
    simp [h,hn]

def nativeCapacity (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun a => BridgeX.rootBit k a=1)).card

theorem native_capacity_read (k : ℕ) :
    nativeCapacity k = ((Finset.range k).filter (fun a => Nat.Coprime k a)).card := by
  by_cases hk : 0 < k
  · unfold nativeCapacity
    congr 1
    ext a
    simp only [Finset.mem_filter,native_bit_iff k a hk]
  · have h : k=0 := by omega
    subst k
    simp [nativeCapacity]

-- The half-open address register and the positive-address Y register
-- count the same full period; the endpoints have identical occupancy.
theorem native_capacity_count (k : ℕ) :
    (nativeCapacity k : ℤ) = Y_count k k := by
  rw [native_capacity_read]
  let f : ℕ → ℤ := fun a => if Nat.Coprime k a then 1 else 0
  have he : f k = f 0 := by simp [f,Nat.Coprime]
  have hs : (∑ a ∈ Finset.range k, f a) =
      ∑ a ∈ Finset.range k, f (a+1) := by
    have h1 := Finset.sum_range_succ f k
    have h2 := Finset.sum_range_succ' f k
    rw [he] at h1
    omega
  calc
    _ = ∑ a ∈ Finset.range k, f a := by
      change (((Finset.range k).filter (fun a => Nat.Coprime k a)).card : ℤ) =
        ∑ a ∈ Finset.range k, if Nat.Coprime k a then (1:ℤ) else 0
      rw [← Finset.sum_filter]
      simp
    _ = ∑ a ∈ Finset.range k, f (a+1) := hs
    _ = _ := by
      unfold Y_count
      apply Finset.sum_congr rfl
      intro a _
      rw [Y_bit_native _ _ (by omega)]
      simp [f,Nat.Coprime,Nat.gcd_comm]

private theorem native_residue_subset (k : ℕ) (hk : 1 < k) :
    (Finset.range k).filter (fun a => Nat.Coprime k a) ⊆ (Finset.range k).erase 0 := by
  intro a ha
  obtain ⟨hr,hc⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_erase.mpr ⟨?_,hr⟩
  intro h
  subst a
  have he : k=1 := by simpa [Nat.Coprime] using hc
  omega

theorem native_capacity_bound (k : ℕ) (hk : 1 < k) :
    nativeCapacity k ≤ k-1 := by
  rw [native_capacity_read]
  have h := Finset.card_le_card (native_residue_subset k hk)
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (show 0<k by omega)),
      Finset.card_range] at h
  exact h

theorem native_capacity_prime (k : ℕ) (hk : 0 < k) :
    nativeCapacity k = k-1 ↔ Nat.Prime k := by
  by_cases h1 : k=1
  · subst k
    rw [native_capacity_read]
    decide
  have hk' : 1<k := by omega
  let S := (Finset.range k).filter (fun a => Nat.Coprime k a)
  let E := (Finset.range k).erase 0
  have hsubset : S ⊆ E := native_residue_subset k hk'
  have hE : E.card=k-1 := by
    unfold E
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk),Finset.card_range]
  have hS : nativeCapacity k=S.card := native_capacity_read k
  constructor
  · intro h
    have he : S=E := Finset.eq_of_subset_of_card_le hsubset (by rw [← hS,h,hE])
    apply Nat.prime_def_lt.mpr
    refine ⟨by omega,?_⟩
    intro a ha hd
    have ha0 : a≠0 := by
      intro hz
      subst a
      have hz := Nat.zero_dvd.mp hd
      omega
    have hm : a ∈ E := Finset.mem_erase.mpr ⟨ha0,Finset.mem_range.mpr ha⟩
    rw [← he] at hm
    have hc := (Finset.mem_filter.mp hm).2
    have hg := Nat.dvd_gcd hd (dvd_refl a)
    rw [hc.gcd_eq_one] at hg
    exact Nat.dvd_one.mp hg
  · intro hp
    have he : E ⊆ S := by
      intro a ha
      obtain ⟨ha0,har⟩ := Finset.mem_erase.mp ha
      refine Finset.mem_filter.mpr ⟨har,(hp.coprime_iff_not_dvd).mpr ?_⟩
      intro hd
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd
      have hlt := Finset.mem_range.mp har
      omega
    rw [hS,Finset.eq_of_subset_of_card_le hsubset (Finset.card_le_card he),hE]

def freshSectors (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range 4) ×ˢ ((Finset.range k).filter (fun a => Nat.Coprime k a))

theorem fresh_sectors_card (k : ℕ) : (freshSectors k).card=4*nativeCapacity k := by
  rw [freshSectors,Finset.card_product,Finset.card_range,native_capacity_read]

theorem prime_maximal_birth (k : ℕ) (hk : 0<k) :
    (freshSectors k).card=4*(k-1) ↔ Nat.Prime k := by
  rw [fresh_sectors_card,← native_capacity_prime k hk]
  omega

-- G.16: the modulus is inherited from the frozen Pell return operator.
def orbitModulus (k : ℕ) : ℕ := BridgeX.rootN (2*k)

theorem modulus_coordinates (k : ℕ) :
    (orbitModulus k : ℤ)=2*Phase.q (2*k) := by
  rw [orbitModulus,BridgeX.rootN_eq,MPH_N_even,(Phase.frozen_ladder k).2]

attribute [-instance] Int.instNormedCommRing in
theorem modulus_divisibility (d k : ℕ) (hd : 0<d) :
    orbitModulus d ∣ orbitModulus k ↔ d ∣ k := by
  rw [orbitModulus,orbitModulus,BridgeX.X3_dvd _ _ (by omega)]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    nlinarith only [ha]
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [ha]; ring⟩

theorem even_tick_order (k : ℕ) (hk : 0<k) :
    orderOf (MPH_modP (orbitModulus k))=2*k :=
  BridgeX.X_full_order (2*k) (by omega)

theorem tick_square_bridge (M : ℕ) :
    Phase.tickMat M ^ 2=MPH_modP M := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Phase.tickMat,MPH_modP,Matrix.mul_apply,Fin.sum_univ_succ]

theorem full_tick_return (k : ℕ) (hk : 0<k) :
    Phase.tickMat (orbitModulus k) ^ (4*k)=1 := by
  rw [show 4*k=2*(2*k) by omega,pow_mul,tick_square_bridge,
    ← even_tick_order k hk,pow_orderOf_eq_one]

theorem full_tick_order (k : ℕ) (hk : 0<k) :
    orderOf (Phase.tickMat (orbitModulus k))=4*k := by
  let T := Phase.tickMat (orbitModulus k)
  let d := orderOf T
  have hret : T^(4*k)=1 := full_tick_return k hk
  have hd : d ∣ 4*k := orderOf_dvd_of_pow_eq_one hret
  have hd0 : 0<d := by
    by_contra hn
    have hz : d=0 := by omega
    rw [hz] at hd
    have he := Nat.zero_dvd.mp hd
    omega
  have hhalf : 2*k ∣ d := by
    rw [← even_tick_order k hk]
    apply orderOf_dvd_of_pow_eq_one
    rw [← tick_square_bridge,← pow_mul,mul_comm 2 d,pow_mul]
    change (T^d)^2=1
    rw [show T^d=1 from pow_orderOf_eq_one T,one_pow]
  obtain ⟨a,ha⟩ := hhalf
  have hle : d≤4*k := Nat.le_of_dvd (by omega) hd
  have ha0 : 0<a := by
    by_contra hn
    have hz : a=0 := by omega
    rw [hz,mul_zero] at ha
    omega
  have ha2 : a≤2 := by
    by_contra hn
    have hb := Nat.mul_le_mul_left (2*k) (show 3≤a by omega)
    rw [← ha] at hb
    omega
  have hcases : a=1 ∨ a=2 := by omega
  rcases hcases with h1 | h2
  · have hde : d=2*k := by simpa [h1] using ha
    have hbad : (MPH_modP (orbitModulus k))^k=1 := by
      rw [← tick_square_bridge,← pow_mul,← hde]
      exact pow_orderOf_eq_one T
    have hx := orderOf_dvd_of_pow_eq_one hbad
    rw [even_tick_order k hk] at hx
    have hy := Nat.le_of_dvd hk hx
    omega
  · change d=4*k
    rw [ha,h2]
    ring

end TASA.GenezeII.Spectrum



end


-- SOURCE ag/TASA/GenezeII/Polarization.lean

section



/-! G.17–G.19. Polarization of the original Pell tick and exact
separation in the norm coordinate versus the rational ratio coordinate.
No floating point calculations are used. -/
namespace TASA.GenezeII.Polarization
open TASA.GenezeII.Phase

def norm (n : ℕ) : ℤ := p n^2-2*q n^2

theorem norm_even (n : ℕ) : norm (2*n)=1 := by
  rw [norm,norm_coordinates,pow_mul]
  norm_num

attribute [-instance] Int.instNormedCommRing in
theorem norm_odd (n : ℕ) : norm (2*n+1)= -1 := by
  rw [norm,norm_coordinates,pow_succ,pow_mul]
  norm_num

theorem norm_classes (n : ℕ) : norm n=1 ∨ norm n= -1 := by
  have h : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases h with h | h
  · left
    calc
      norm n = norm (2*(n/2)) := congrArg norm h
      _ = 1 := norm_even _
  · right
    calc
      norm n = norm (2*(n/2)+1) := congrArg norm h
      _ = -1 := norm_odd _

theorem norm_flip (n : ℕ) : norm (n+1)= -norm n := by
  rw [norm,norm_coordinates,norm,norm_coordinates,pow_succ]
  ring

attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem norm_nonzero (n : ℕ) : norm n≠0 := by
  rw [norm,norm_coordinates]
  exact pow_ne_zero _ (by norm_num)

theorem norm_separation (n m : ℕ) :
    norm (2*n)-norm (2*m+1)=2 := by
  rw [norm_even,norm_odd]
  norm_num

theorem denominator_parity (n : ℕ) : q n%2=(n:ℤ)%2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [q_step]
    have hp := p_odd n
    omega

attribute [-instance] Int.instNormedCommRing in
theorem p_four_tick_ladder (n : ℕ) : p (n+8)=34*p (n+4)-p n := by
  have h0 := p_ladder n
  have h1 := p_ladder (n+2)
  have h2 := p_ladder (n+4)
  change p (n+6)=6*p (n+4)-p (n+2) at h1
  change p (n+8)=6*p (n+6)-p (n+4) at h2
  linarith only [h0,h1,h2]

attribute [-instance] Int.instNormedCommRing in
theorem q_four_tick_ladder (n : ℕ) : q (n+8)=34*q (n+4)-q n := by
  have h0 := q_ladder n
  have h1 := q_ladder (n+2)
  have h2 := q_ladder (n+4)
  change q (n+6)=6*q (n+4)-q (n+2) at h1
  change q (n+8)=6*q (n+6)-q (n+4) at h2
  linarith only [h0,h1,h2]

-- The four state branches are subsequences of the same original tick.
theorem four_state_ladder (m r : ℕ) :
    p (4*(m+2)+r)=34*p (4*(m+1)+r)-p (4*m+r) ∧
    q (4*(m+2)+r)=34*q (4*(m+1)+r)-q (4*m+r) := by
  have h1 : 4*(m+1)+r=(4*m+r)+4 := by omega
  have h2 : 4*(m+2)+r=(4*m+r)+8 := by omega
  rw [h1,h2]
  exact ⟨p_four_tick_ladder _,q_four_tick_ladder _⟩

theorem phase_polarity_table (m : ℕ) :
    (norm (4*m)=1 ∧ p (4*m)%4=1 ∧ q (4*m)%4=0) ∧
    (norm (4*m+1)= -1 ∧ p (4*m+1)%4=1 ∧ q (4*m+1)%4=1) ∧
    (norm (4*m+2)=1 ∧ p (4*m+2)%4=3 ∧ q (4*m+2)%4=2) ∧
    (norm (4*m+3)= -1 ∧ p (4*m+3)%4=3 ∧ q (4*m+3)%4=1) := by
  obtain ⟨h0,h1,h2,h3⟩ := phase_four_table m
  have e0 : 4*m=2*(2*m) := by omega
  have e1 : 4*m+1=2*(2*m)+1 := by omega
  have e2 : 4*m+2=2*(2*m+1) := by omega
  have e3 : 4*m+3=2*(2*m+1)+1 := by omega
  exact ⟨⟨by rw [e0]; exact norm_even _,h0⟩,
    ⟨by rw [e1]; exact norm_odd _,h1⟩,
    ⟨by rw [e2]; exact norm_even _,h2⟩,
    ⟨by rw [e3]; exact norm_odd _,h3⟩⟩

-- The zero-norm cone has no nonzero integral point.
-- Pure integer descent by halving both even coordinates.
attribute [-instance] Int.instNormedCommRing in
theorem separator_only_origin (a b : ℤ) (h : a^2-2*b^2=0) :
    a=0 ∧ b=0 := by
  have aux : ∀ N : ℕ, ∀ x y : ℤ, y.natAbs=N →
      x^2=2*y^2 → x=0 ∧ y=0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro x y hy he
      by_cases hz : y=0
      · subst y
        exact ⟨by nlinarith only [he],rfl⟩
      · have even_sq (u v : ℤ) (hu : u^2=2*v) : u%2=0 := by
          by_contra hn
          have ho : u%2=1 := by omega
          have hm : u^2%2=1 := by
            rw [pow_two,Int.mul_emod,ho]
            decide
          rw [hu] at hm
          omega
        have hx := even_sq x (y^2) he
        have hx2 : x=2*(x/2) := by omega
        have hyEq : y^2=2*(x/2)^2 := by
          have he' : (2*(x/2))^2=2*y^2 := by
            calc
              _ = x^2 := congrArg (fun z : ℤ => z^2) hx2.symm
              _ = _ := he
          nlinarith only [he']
        have hy2 := even_sq y ((x/2)^2) hyEq
        have hyDiv : y=2*(y/2) := by omega
        have hsmall : (y/2).natAbs < N := by
          have habs := congrArg Int.natAbs hyDiv
          rw [Int.natAbs_mul] at habs
          norm_num at habs
          have hpos : 0 < (y/2).natAbs := by
            by_contra hn
            have hz0 : (y/2).natAbs=0 := by omega
            have hz1 : y/2=0 := Int.natAbs_eq_zero.mp hz0
            exact hz (by calc
              y = 2*(y/2) := hyDiv
              _ = 0 := by rw [hz1,mul_zero])
          omega
        have hhalf : (x/2)^2=2*(y/2)^2 := by
          have he' : (2*(y/2))^2=2*(x/2)^2 := by
            calc
              _ = y^2 := congrArg (fun z : ℤ => z^2) hyDiv.symm
              _ = _ := hyEq
          nlinarith only [he']
        obtain ⟨_,hzero⟩ := ih (y/2).natAbs hsmall (x/2) (y/2) rfl hhalf
        exact False.elim (hz (by calc
          y = 2*(y/2) := hyDiv
          _ = 0 := by rw [hzero,mul_zero]))
  exact aux b.natAbs a b rfl (by linarith only [h])

theorem positive_state (n : ℕ) : 0<p n ∧ 0≤q n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [p_step,q_step]
    omega

theorem denominator_growth (n : ℕ) : q n<q (n+1) := by
  rw [q_step]
  have h := (positive_state n).1
  omega

theorem denominator_bound (n : ℕ) : (n:ℤ)≤q n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := denominator_growth n
    omega

theorem denominator_positive (n : ℕ) (hn : 0<n) : 0<q n := by
  have h := denominator_bound n
  omega

def ratio (n : ℕ) : ℚ := (p n:ℚ)/(q n:ℚ)

def gap (n : ℕ) : ℚ := 1/((q n:ℚ)*(q (n+1):ℚ))

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem signed_adjacent_gap (n : ℕ) (hn : 0<n) :
    ratio n-ratio (n+1)=(-1:ℚ)^n/((q n:ℚ)*(q (n+1):ℚ)) := by
  have h0 : (q n:ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive n hn))
  have h1 : (q (n+1):ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive (n+1) (by omega)))
  have he : (p n:ℚ)*(q (n+1):ℚ)-(q n:ℚ)*(p (n+1):ℚ)=(-1:ℚ)^n := by
    exact_mod_cast determinant_adjacent n
  unfold ratio
  rw [div_sub_div _ _ h0 h1,he]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_positive (n : ℕ) (hn : 0<n) : 0<gap n := by
  have h0 : (0:ℚ)<q n := by exact_mod_cast denominator_positive n hn
  have h1 : (0:ℚ)<q (n+1) := by
    exact_mod_cast denominator_positive (n+1) (by omega)
  exact one_div_pos.mpr (mul_pos h0 h1)

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem absolute_adjacent_gap (n : ℕ) (hn : 0<n) :
    |ratio n-ratio (n+1)|=gap n := by
  have h0 : (0:ℚ)<q n := by exact_mod_cast denominator_positive n hn
  have h1 : (0:ℚ)<q (n+1) := by
    exact_mod_cast denominator_positive (n+1) (by omega)
  rw [signed_adjacent_gap n hn,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (mul_pos h0 h1)]
  rfl

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_decreases (n : ℕ) (hn : 0<n) : gap (n+1)<gap n := by
  have h0 : (0:ℚ)<q n := by exact_mod_cast denominator_positive n hn
  have h1 : (0:ℚ)<q (n+1) := by
    exact_mod_cast denominator_positive (n+1) (by omega)
  have ht : (q n:ℚ)<q (n+2) := by
    exact_mod_cast (lt_trans (denominator_growth n) (denominator_growth (n+1)))
  have hmul := mul_lt_mul_of_pos_left ht h1
  have hd : (q n:ℚ)*(q (n+1):ℚ)<(q (n+1):ℚ)*(q (n+2):ℚ) := by
    simpa only [mul_comm (q n:ℚ) (q (n+1):ℚ)] using hmul
  exact one_div_lt_one_div_of_lt (mul_pos h0 h1) hd

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_upper_bound (n : ℕ) (hn : 0<n) :
    gap n≤1/((n:ℚ)*((n:ℚ)+1)) := by
  have h0 : (0:ℚ)<n := by exact_mod_cast hn
  have h1 : (n:ℚ)≤q n := by exact_mod_cast denominator_bound n
  have h2 : (n:ℚ)+1≤q (n+1) := by
    exact_mod_cast denominator_bound (n+1)
  apply one_div_le_one_div_of_le (mul_pos h0 (by linarith))
  exact mul_le_mul h1 h2 (by linarith) (le_trans (le_of_lt h0) h1)

-- Squared rational deviation is exactly the signed Pell invariant / q^2.
attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem ratio_squared_defect (n : ℕ) (hn : 0<n) :
    ratio n^2-2=(-1:ℚ)^n/(q n:ℚ)^2 := by
  have hq : (q n:ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive n hn))
  have he : (p n:ℚ)^2-2*(q n:ℚ)^2=(-1:ℚ)^n := by
    exact_mod_cast norm_coordinates n
  unfold ratio
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero _ hq)).2
  calc
    ((p n:ℚ)^2/(q n:ℚ)^2-2)*(q n:ℚ)^2 =
        (p n:ℚ)^2-2*(q n:ℚ)^2 := by
      rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hq)]
    _ = _ := he

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem even_ratio_above_squared (n : ℕ) (hn : 0<n) :
    2<ratio (2*n)^2 := by
  have h := ratio_squared_defect (2*n) (by omega)
  have hs : (-1:ℚ)^(2*n)=1 := by rw [pow_mul]; norm_num
  rw [hs] at h
  have hq : (q (2*n):ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive (2*n) (by omega)))
  have hp : (0:ℚ)<1/(q (2*n):ℚ)^2 := one_div_pos.mpr (sq_pos_of_ne_zero hq)
  linarith only [h,hp]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem odd_ratio_below_squared (n : ℕ) : ratio (2*n+1)^2<2 := by
  have h := ratio_squared_defect (2*n+1) (by omega)
  have hs : (-1:ℚ)^(2*n+1)= -1 := by
    rw [pow_succ (-1:ℚ) (2*n),pow_mul]
    norm_num
  rw [hs,neg_div] at h
  have hq : (q (2*n+1):ℚ)≠0 := by
    exact_mod_cast (ne_of_gt (denominator_positive (2*n+1) (by omega)))
  have hp : (0:ℚ)<1/(q (2*n+1):ℚ)^2 := one_div_pos.mpr (sq_pos_of_ne_zero hq)
  linarith only [h,hp]

end TASA.GenezeII.Polarization



end


-- SOURCE ag/TASA/GenezeII/NativeInheritance.lean

section



/-! Native phase and polarity transport, independent of analytic realization. -/
namespace TASA.GenezeII.Inheritance
open TASA.GenezeII
open TASA.GenezeII.Spectrum

-- G.21: the phase index is transported, not merely its sign.
def phaseIndex (j : ℕ) : ℕ := j%4

theorem phase_transport (m j : ℕ) :
    phaseIndex (m*j)=(phaseIndex m*phaseIndex j)%4 := by
  exact Nat.mul_mod m j 4

theorem phase_table (m j : ℕ) :
    (m%4=0 → phaseIndex (m*j)=0) ∧
    (m%4=1 → phaseIndex (m*j)=phaseIndex j) ∧
    (m%4=2 → phaseIndex (m*j)=(2*phaseIndex j)%4) ∧
    (m%4=3 → phaseIndex (m*j)=(3*phaseIndex j)%4) := by
  unfold phaseIndex
  rw [Nat.mul_mod m j 4]
  constructor
  · intro h
    simp [h]
  constructor
  · intro h
    simp [h]
  constructor
  · intro h
    rw [h]
  · intro h
    rw [h]

theorem polarity_transport (m j : ℕ) :
    Polarization.norm (m*j)=(Polarization.norm j)^m := by
  rw [Polarization.norm,Phase.norm_coordinates,Polarization.norm,Phase.norm_coordinates,
    mul_comm m j,pow_mul]

theorem A_absorbs (m j : ℕ) (hj : j%2=0) : (m*j)%2=0 := by
  rw [Nat.mul_mod m j 2,hj,mul_zero,Nat.zero_mod]

theorem B_to_A_even (m j : ℕ) (hm : m%2=0) :
    (m*j)%2=0 := by
  rw [Nat.mul_mod m j 2,hm,zero_mul,Nat.zero_mod]

theorem B_stays_B_odd (m j : ℕ) (hm : m%2=1) (hj : j%2=1) :
    (m*j)%2=1 := by
  rw [Nat.mul_mod m j 2,hm,hj]

theorem A0_absorbs (m j : ℕ) (hj : phaseIndex j=0) :
    phaseIndex (m*j)=0 := by
  rw [phase_transport,hj,mul_zero,Nat.zero_mod]

theorem address_transport (k j m : ℕ) (hj : j < 4*k) (hm : 0 < m) :
    sameAddress k j (m*k) (m*j) ∧ m*j < 4*(m*k) :=
  ⟨sameAddress_scale k j m,address_scale_in_range k j m hj hm⟩

theorem address_norm (j : ℕ) :
    Polarization.norm j=(-1:ℤ)^j := Phase.norm_coordinates j

theorem address_count (k : ℕ) : Nat.card (Fin (4*k))=4*k := by simp

end TASA.GenezeII.Inheritance



end


-- SOURCE ag/TASA/GenezeII/PrimePattern.lean

section



/-! G.22–G.23: primitive birth, prime capacity and phase asymmetry.
All counts refer to first occurrences in the native binomial spectrum. -/
namespace TASA.GenezeII.PrimePattern
open TASA.GenezeII.Spectrum
open TASA.GenezeII.Inheritance

def births (k : ℕ) : Finset ℕ :=
  (Finset.range (4*k)).filter (fun j => TASA.AppendixY.BridgeX.rootBit k j=1)

theorem mem_births (k j : ℕ) :
    j ∈ births k ↔ j < 4*k ∧ Nat.Coprime k j := by
  by_cases hk : 0 < k
  · simp [births,native_bit_iff k j hk]
  · have he : k=0 := by omega
    subst k
    simp [births]

theorem birth_is_first_address (k j : ℕ) (hk : 0 < k) (hj : j < 4*k) :
    j ∈ births k ↔ fresh k j := by
  rw [mem_births,and_iff_right hj,fresh_iff_coprime k j hk hj]

theorem birth_card (k : ℕ) (hk : 0 < k) : (births k).card=4*nativeCapacity k := by
  rw [← fresh_sectors_card]
  symm
  apply Finset.card_bij (fun x _ => x.2+k*x.1)
  · rintro ⟨r,a⟩ hx
    simp only [freshSectors,Finset.mem_product,Finset.mem_range,Finset.mem_filter] at hx
    exact (mem_births _ _).mpr ⟨sector_address_range k r a hx.1 hx.2.1,
      (Nat.coprime_add_mul_left_right k a r).mpr hx.2.2⟩
  · rintro ⟨r,a⟩ hx ⟨s,b⟩ hy he
    simp only [freshSectors,Finset.mem_product,Finset.mem_range,Finset.mem_filter] at hx hy
    obtain ⟨hr,ha⟩ := sector_unique k r s a b hk hx.2.1 hy.2.1 he
    exact Prod.ext hr ha
  · intro j hj
    obtain ⟨hj,hc⟩ := (mem_births k j).mp hj
    obtain ⟨r,a,hr,ha,he⟩ := sector_decomposition k j hk hj
    have hc' : Nat.Coprime k a := by
      apply (Nat.coprime_add_mul_left_right k a r).mp
      rw [← he]
      exact hc
    refine ⟨(r,a),?_,he.symm⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,hc'⟩⟩

theorem prime_maximum (k : ℕ) (hk : 0 < k) :
    (births k).card=4*(k-1) ↔ Nat.Prime k := by
  rw [birth_card k hk,← fresh_sectors_card]
  exact prime_maximal_birth k hk

theorem birth_capacity_bound (k : ℕ) (hk : 1 < k) :
    (births k).card≤4*(k-1) := by
  rw [birth_card k (by omega)]
  have ht := native_capacity_bound k hk
  omega

def phaseBirths (k r : ℕ) : Finset ℕ :=
  (births k).filter (fun j => j%4=r)

theorem mem_phaseBirths (k r j : ℕ) :
    j ∈ phaseBirths k r ↔ j < 4*k ∧ Nat.Coprime k j ∧ j%4=r := by
  simp [phaseBirths,mem_births,and_assoc]

-- For an odd k the four lifts of each reduced residue visit each phase once.
private theorem odd_residue_table :
    ∀ a b r : Fin 4, b.val%2=1 →
      ∃! t : Fin 4, (a.val+b.val*t.val)%4=r.val := by
  intro a b r hb
  fin_cases a <;> fin_cases b <;> fin_cases r
  all_goals norm_num at hb
  all_goals first
    | refine ⟨(0:Fin 4),by decide,?_⟩
    | refine ⟨(1:Fin 4),by decide,?_⟩
    | refine ⟨(2:Fin 4),by decide,?_⟩
    | refine ⟨(3:Fin 4),by decide,?_⟩
  all_goals intro t ht
  all_goals fin_cases t <;> norm_num at ht ⊢
  all_goals decide

theorem odd_sector_unique (k a r : ℕ) (hk : k%2=1) (hr : r < 4) :
    ∃! t : ℕ, t < 4 ∧ (a+k*t)%4=r := by
  let aa : Fin 4 := ⟨a%4,Nat.mod_lt _ (by decide)⟩
  let bb : Fin 4 := ⟨k%4,Nat.mod_lt _ (by decide)⟩
  let rr : Fin 4 := ⟨r,hr⟩
  have hb : bb.val%2=1 := by
    change (k%4)%2=1
    omega
  obtain ⟨t,ht,hu⟩ := odd_residue_table aa bb rr hb
  have hred (s : ℕ) (hs : s < 4) :
      (a+k*s)%4=(aa.val+bb.val*s)%4 := by
    change (a+k*s)%4=(a%4+(k%4)*s)%4
    calc
      _ = (a%4+((k%4)*(s%4))%4)%4 := by
        rw [Nat.add_mod a (k*s) 4,Nat.mul_mod k s 4]
      _ = _ := by
        rw [Nat.mod_eq_of_lt hs]
        omega
  refine ⟨t.val,⟨t.isLt,?_⟩,?_⟩
  · rw [hred t.val t.isLt]
    exact ht
  · intro s hs
    have he : (aa.val+bb.val*(⟨s,hs.1⟩ : Fin 4).val)%4=rr.val := by
      exact (hred s hs.1).symm.trans hs.2
    exact congrArg Fin.val (hu ⟨s,hs.1⟩ he)

theorem odd_phase_card (k r : ℕ) (hk : k%2=1) (hr : r < 4) :
    (phaseBirths k r).card=nativeCapacity k := by
  have hp : 0 < k := by omega
  rw [native_capacity_read]
  apply Finset.card_bij (fun j _ => j%k)
  · intro j hj
    obtain ⟨hj,hc,_⟩ := (mem_phaseBirths k r j).mp hj
    have he := Nat.mod_add_div j k
    have hc' : Nat.Coprime k (j%k) := by
      apply (Nat.coprime_add_mul_left_right k (j%k) (j/k)).mp
      rw [he]
      exact hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hp),hc'⟩
  · intro j hj l hl he
    obtain ⟨hj,_,hjr⟩ := (mem_phaseBirths k r j).mp hj
    obtain ⟨hl,_,hlr⟩ := (mem_phaseBirths k r l).mp hl
    have hjq : j/k < 4 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hj)
    have hlq : l/k < 4 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hl)
    obtain ⟨t,_,hu⟩ := odd_sector_unique k (j%k) r hk hr
    have h1 : (j%k+k*(j/k))%4=r := by rw [Nat.mod_add_div]; exact hjr
    have h2 : (j%k+k*(l/k))%4=r := by rw [he,Nat.mod_add_div]; exact hlr
    have hq : j/k=l/k := (hu (j/k) ⟨hjq,h1⟩).trans (hu (l/k) ⟨hlq,h2⟩).symm
    calc
      j = j%k+k*(j/k) := (Nat.mod_add_div j k).symm
      _ = l%k+k*(l/k) := by rw [he,hq]
      _ = l := Nat.mod_add_div l k
  · intro a ha
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp ha
    have ha' := Finset.mem_range.mp ha
    obtain ⟨t,ht,_⟩ := odd_sector_unique k a r hk hr
    refine ⟨a+k*t,(mem_phaseBirths k r _).mpr
      ⟨sector_address_range k t a ht.1 ha',
        (Nat.coprime_add_mul_left_right k a t).mpr hc,ht.2⟩,?_⟩
    simp [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt ha']

theorem even_birth_is_odd (k j : ℕ) (hk : k%2=0) (hj : j ∈ births k) : j%2=1 := by
  have hc := ((mem_births k j).mp hj).2
  by_contra hn
  have h0 : 2 ∣ k := ⟨k/2,by omega⟩
  have h1 : 2 ∣ j := ⟨j/2,by omega⟩
  have hd := Nat.dvd_gcd h0 h1
  rw [hc.gcd_eq_one] at hd
  norm_num at hd

theorem even_phase_zero (k r : ℕ) (hk : k%2=0) (hr : r%2=0) :
    phaseBirths k r=∅ := by
  ext j
  constructor
  · intro hj
    have h := (mem_phaseBirths k r j).mp hj
    have ho := even_birth_is_odd k j hk ((mem_births k j).mpr ⟨h.1,h.2.1⟩)
    exfalso
    omega
  · intro hj
    simp at hj

-- Reflection exchanges phases 1 and 3 while preserving primitivity.
theorem reflection_coprime (k j : ℕ) (hj : j≤4*k) (hc : Nat.Coprime k j) :
    Nat.Coprime k (4*k-j) := by
  have hk := Nat.gcd_dvd_left k (4*k-j)
  have hl := Nat.gcd_dvd_right k (4*k-j)
  have hm : Nat.gcd k (4*k-j) ∣ 4*k := dvd_trans hk (dvd_mul_left k 4)
  have hs : Nat.gcd k (4*k-j) ∣ j := by
    have h := Nat.dvd_sub hm hl
    have he : 4*k-(4*k-j)=j := by omega
    rwa [he] at h
  have hd := Nat.dvd_gcd hk hs
  rw [hc.gcd_eq_one] at hd
  exact Nat.dvd_one.mp hd

theorem reflected_phase_card (k : ℕ) :
    (phaseBirths k 1).card=(phaseBirths k 3).card := by
  apply Finset.card_bij (fun j _ => 4*k-j)
  · intro j hj
    obtain ⟨h0,hc,hr⟩ := (mem_phaseBirths k 1 j).mp hj
    exact (mem_phaseBirths k 3 _).mpr
      ⟨by omega,reflection_coprime k j (by omega) hc,by omega⟩
  · intro j hj l hl he
    have h0 := ((mem_phaseBirths k 1 j).mp hj).1
    have h1 := ((mem_phaseBirths k 1 l).mp hl).1
    omega
  · intro j hj
    obtain ⟨h0,hc,hr⟩ := (mem_phaseBirths k 3 j).mp hj
    exact ⟨4*k-j,(mem_phaseBirths k 1 _).mpr
      ⟨by omega,reflection_coprime k j (by omega) hc,by omega⟩,by omega⟩

theorem even_phase_partition (k : ℕ) (hk : k%2=0) :
    births k=phaseBirths k 1 ∪ phaseBirths k 3 := by
  ext j
  simp only [Finset.mem_union,mem_phaseBirths,mem_births]
  constructor
  · intro h
    have ho := even_birth_is_odd k j hk ((mem_births k j).mpr h)
    have hc : j%4=1 ∨ j%4=3 := by omega
    rcases hc with h1 | h3
    · exact Or.inl ⟨h.1,h.2,h1⟩
    · exact Or.inr ⟨h.1,h.2,h3⟩
  · rintro (h | h) <;> exact ⟨h.1,h.2.1⟩

theorem phase_1_3_disjoint (k : ℕ) :
    Disjoint (phaseBirths k 1) (phaseBirths k 3) := by
  apply Finset.disjoint_left.mpr
  intro j h1 h3
  have h := ((mem_phaseBirths k 1 j).mp h1).2.2
  have g := ((mem_phaseBirths k 3 j).mp h3).2.2
  omega

theorem even_phase_card (k : ℕ) (hk : 0 < k) (he : k%2=0) :
    (phaseBirths k 0).card=0 ∧ (phaseBirths k 2).card=0 ∧
    (phaseBirths k 1).card=2*nativeCapacity k ∧ (phaseBirths k 3).card=2*nativeCapacity k := by
  have h := birth_card k hk
  rw [even_phase_partition k he,Finset.card_union_of_disjoint (phase_1_3_disjoint k)] at h
  have heq := reflected_phase_card k
  refine ⟨by rw [even_phase_zero k 0 he (by decide)]; simp,
    by rw [even_phase_zero k 2 he (by decide)]; simp,by omega,by omega⟩

theorem odd_prime_phase_card (k r : ℕ) (hp : Nat.Prime k) (ho : k%2=1) (hr : r < 4) :
    (phaseBirths k r).card=k-1 := by
  rw [odd_phase_card k r ho hr,(native_capacity_prime k hp.pos).mpr hp]

-- Finite cumulative law: the excess of each B phase over each A
-- phase is exactly twice the sum of native capacities over even layers.
def oddMass (H : ℕ) : ℕ :=
  ∑ k ∈ Finset.range H, if (k+1)%2=1 then nativeCapacity (k+1) else 0
def evenMass (H : ℕ) : ℕ :=
  ∑ k ∈ Finset.range H, if (k+1)%2=0 then nativeCapacity (k+1) else 0
def phaseMass (H r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range H, (phaseBirths (k+1) r).card

theorem phase_mass_A (H r : ℕ) (hr : r < 4) (he : r%2=0) :
    phaseMass H r=oddMass H := by
  unfold phaseMass oddMass
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k+1)%2=1
  · rw [odd_phase_card _ _ hk hr,if_pos hk]
  · have h0 : (k+1)%2=0 := by omega
    rw [even_phase_zero _ _ h0 he,if_neg hk]
    rfl

theorem phase_mass_B (H r : ℕ) (hr : r < 4) (ho : r%2=1) :
    phaseMass H r=oddMass H+2*evenMass H := by
  unfold phaseMass oddMass evenMass
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k+1)%2=1
  · have h0 : ¬ (k+1)%2=0 := by omega
    rw [odd_phase_card _ _ hk hr,if_pos hk,if_neg h0]
    simp
  · have h0 : (k+1)%2=0 := by omega
    have ht := even_phase_card (k+1) (by omega) h0
    have hh : r=1 ∨ r=3 := by omega
    rcases hh with rfl | rfl
    · rw [ht.2.2.1,if_neg hk,if_pos h0]
      simp
    · rw [ht.2.2.2,if_neg hk,if_pos h0]
      simp

theorem finite_asymmetry (H : ℕ) :
    phaseMass H 1=phaseMass H 0+2*evenMass H ∧
    phaseMass H 3=phaseMass H 2+2*evenMass H := by
  rw [phase_mass_B H 1 (by decide) (by decide),
    phase_mass_B H 3 (by decide) (by decide),
    phase_mass_A H 0 (by decide) (by decide),
    phase_mass_A H 2 (by decide) (by decide)]
  exact ⟨rfl,rfl⟩

end TASA.GenezeII.PrimePattern



end


-- SOURCE ag/TASA/GenezeII/Unified.lean

section



/-! G.24–G.25: native occupancy, compatible residue projections
and the joint theorem relating the original arithmetic readout
to first occurrences of the binomial roots. -/
namespace TASA.GenezeII.Unified
open TASA.GenezeII
open TASA.GenezeII.Spectrum
open TASA.GenezeII.Inheritance
open TASA.GenezeII.PrimePattern
open TASA.AppendixY

-- No new primality oracle is introduced: rootBit is the frozen Pell readout.
attribute [-instance] Int.instNormedCommRing in
theorem native_primitive_bit (k j : ℕ) (hk : 0 < k) :
    BridgeX.rootBit k j=1 ↔ Nat.Coprime k j := by
  exact native_bit_iff k j hk

theorem native_birth_bit (k j : ℕ) (hk : 0 < k) (hj : j < 4*k) :
    BridgeX.rootBit k j=1 ↔ j ∈ births k := by
  rw [native_primitive_bit k j hk,mem_births,and_iff_right hj]

theorem native_address_birth (k j : ℕ) (hk : 0 < k) (hj : j < 4*k) :
    BridgeX.rootBit k j=1 ↔ fresh k j := by
  rw [native_birth_bit k j hk hj,birth_is_first_address k j hk hj]

-- G.24: each tuple records the depth, phase index and original tick coordinates.
abbrev Reg := ℕ × ℕ × ℤ × ℤ

def register (M k j : ℕ) : Reg :=
  (k%M,j%M,Phase.p j%(M:ℤ),Phase.q j%(M:ℤ))

def project (M : ℕ) (v : Reg) : Reg :=
  (v.1%M,v.2.1%M,v.2.2.1%(M:ℤ),v.2.2.2%(M:ℤ))

theorem register_project20 (k j : ℕ) :
    project 20 (register 60 k j)=register 20 k j := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [project,register,Nat.cast_ofNat]
  all_goals omega

theorem register_project30 (k j : ℕ) :
    project 30 (register 60 k j)=register 30 k j := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [project,register,Nat.cast_ofNat]
  all_goals omega

theorem register_project4 (k j : ℕ) :
    project 4 (register 60 k j)=register 4 k j := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp only [project,register,Nat.cast_ofNat]
  all_goals omega

theorem register_phase_read (k j : ℕ) :
    (register 4 k j).2.1=phaseIndex j := rfl

theorem natural_crt60 (a b : ℕ) :
    a%60=b%60 ↔ a%20=b%20 ∧ a%30=b%30 := by omega

theorem integer_crt60 (a b : ℤ) :
    a%60=b%60 ↔ a%20=b%20 ∧ a%30=b%30 := by omega

theorem register_joint_exact (k j h l : ℕ) :
    register 60 k j=register 60 h l ↔
      register 20 k j=register 20 h l ∧ register 30 k j=register 30 h l := by
  constructor
  · intro he
    exact ⟨by rw [← register_project20,← register_project20,he],
      by rw [← register_project30,← register_project30,he]⟩
  · rintro ⟨h20,h30⟩
    have a20 := congrArg Prod.fst h20
    have a30 := congrArg Prod.fst h30
    have b20 := congrArg (fun x : Reg => x.2.1) h20
    have b30 := congrArg (fun x : Reg => x.2.1) h30
    have c20 := congrArg (fun x : Reg => x.2.2.1) h20
    have c30 := congrArg (fun x : Reg => x.2.2.1) h30
    have d20 := congrArg (fun x : Reg => x.2.2.2) h20
    have d30 := congrArg (fun x : Reg => x.2.2.2) h30
    change k%20=h%20 at a20
    change k%30=h%30 at a30
    change j%20=l%20 at b20
    change j%30=l%30 at b30
    change Phase.p j%20=Phase.p l%20 at c20
    change Phase.p j%30=Phase.p l%30 at c30
    change Phase.q j%20=Phase.q l%20 at d20
    change Phase.q j%30=Phase.q l%30 at d30
    exact Prod.ext ((natural_crt60 k h).mpr ⟨a20,a30⟩)
      (Prod.ext ((natural_crt60 j l).mpr ⟨b20,b30⟩)
        (Prod.ext ((integer_crt60 (Phase.p j) (Phase.p l)).mpr ⟨c20,c30⟩)
          ((integer_crt60 (Phase.q j) (Phase.q l)).mpr ⟨d20,d30⟩)))

theorem register_transport_addresses (k j m : ℕ) :
    (register 60 (m*k) (m*j)).1=(m%60*(register 60 k j).1)%60 ∧
    (register 60 (m*k) (m*j)).2.1=(m%60*(register 60 k j).2.1)%60 :=
  ⟨Nat.mul_mod m k 60,Nat.mul_mod m j 60⟩

-- The old modulo-30 occupancy can be read from the common carrier.
theorem native_mod30_projection (k : ℕ) :
    BridgeX.rootBit 30 k=BridgeX.rootBit 30 (k%60) := by
  have hk : k%60+30*(2*(k/60))=k := by
    have he := Nat.mod_add_div k 60
    omega
  have hc : Nat.Coprime 30 k ↔ Nat.Coprime 30 (k%60) := by
    calc
      Nat.Coprime 30 k ↔ Nat.Coprime 30 (k%60+30*(2*(k/60))) := by rw [hk]
      _ ↔ Nat.Coprime 30 (k%60) := Nat.coprime_add_mul_left_right 30 (k%60) (2*(k/60))
  unfold BridgeX.rootBit
  have h1 := BridgeX.X3_coprime 30 k (by decide)
  have h2 := BridgeX.X3_coprime 30 (k%60) (by decide)
  change Nat.gcd (BridgeX.rootN 30) (BridgeX.rootN k)=2 ↔ Nat.Coprime 30 k at h1
  change Nat.gcd (BridgeX.rootN 30) (BridgeX.rootN (k%60))=2 ↔ Nat.Coprime 30 (k%60) at h2
  have h := h1.trans (hc.trans h2.symm)
  by_cases he : Nat.gcd (BridgeX.rootN 30) (BridgeX.rootN k)=2
  · simp [he,h.mp he]
  · have hn : Nat.gcd (BridgeX.rootN 30) (BridgeX.rootN (k%60))≠2 :=
      fun hh => he (h.mpr hh)
    simp [he,hn]

theorem native_mod30_read (k : ℕ) :
    BridgeX.rootBit k 30=BridgeX.rootBit 30 (register 60 k 0).1 := by
  calc
    _ = BridgeX.rootBit 30 k := by
      unfold BridgeX.rootBit
      rw [Nat.gcd_comm]
    _ = _ := native_mod30_projection k

-- G.25: exact equivalence between the old horizon output and root birth capacity.
attribute [-instance] Int.instNormedCommRing in
theorem native_prime_capacity (X k : ℕ) (hk : 0 < k) (hX : k≤X) :
    BridgeX.rootHorizonBit (Nat.sqrt X) k=1 ↔ (births k).card=4*(k-1) := by
  rw [BridgeX.X12_root_exact X k hX,prime_maximum k hk]
  by_cases hp : Nat.Prime k <;> simp [hp]

theorem native_primitive_transport (k j m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hj : j < 4*k) :
    0 < m*k ∧ sameAddress k j (m*k) (m*j) ∧ m*j < 4*(m*k) ∧
    Polarization.norm (m*j)=(Polarization.norm j)^m ∧
    phaseIndex (m*j)=(phaseIndex m*phaseIndex j)%4 :=
  ⟨Nat.mul_pos hm hk,(address_transport k j m hj hm).1,
    (address_transport k j m hj hm).2,polarity_transport m j,phase_transport m j⟩

theorem native_new_address_not_inherited (k j m : ℕ) (hk : 0 < k)
    (hm : 1 < m) (hj : j < 4*k) :
    (m*j) ∉ births (m*k) := by
  intro hb
  have hm0 : 0 < m := by omega
  have hp := Nat.mul_pos hm0 hk
  have hr := address_scale_in_range k j m hj hm0
  have h := (birth_is_first_address (m*k) (m*j) hp hr).mp hb
  have hlt : k < m*k := by
    simpa using Nat.mul_lt_mul_of_pos_right hm hk
  apply h k j hk hlt hj
  unfold sameAddress
  ring

theorem unified_generation (X k j m : ℕ) (hk : 0 < k) (hX : k≤X)
    (hj : j < 4*k) (hm : 0 < m) :
    (BridgeX.rootHorizonBit (Nat.sqrt X) k=1 ↔ (births k).card=4*(k-1)) ∧
    (BridgeX.rootBit k j=1 ↔ fresh k j) ∧
    Nat.card (Fin (4*k))=4*k ∧
    orderOf (Phase.tickMat (orbitModulus k))=4*k ∧
    sameAddress k j (m*k) (m*j) ∧ m*j < 4*(m*k) ∧
    Polarization.norm j=(-1:ℤ)^j ∧
    Polarization.norm (m*j)=(Polarization.norm j)^m ∧
    phaseIndex (m*j)=(phaseIndex m*phaseIndex j)%4 :=
  ⟨native_prime_capacity X k hk hX,native_address_birth k j hk hj,
    address_count k,full_tick_order k hk,(address_transport k j m hj hm).1,
    (address_transport k j m hj hm).2,address_norm j,
    polarity_transport m j,phase_transport m j⟩

end TASA.GenezeII.Unified



end


-- SOURCE ag/TASA/GenezeII/Limits.lean

section



/-! G.19: exact discrete precision, without an additional limit object. -/
namespace TASA.GenezeII.Limits
open TASA.GenezeII.Phase
open TASA.GenezeII.Polarization

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_le_reciprocal (n : ℕ) (hn : 0 < n) :
    gap n ≤ 1/(n:ℚ) := by
  have hnQ : (0:ℚ)<n := by exact_mod_cast hn
  have hden : (n:ℚ)≤(n:ℚ)*((n:ℚ)+1) := by
    nlinarith only [sq_nonneg (n:ℚ)]
  exact le_trans (gap_upper_bound n hn) (one_div_le_one_div_of_le hnQ hden)

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem gap_arbitrary_precision (M n : ℕ) (hM : 0 < M) (hn : M≤n) :
    0<gap n ∧ gap n<1/(M:ℚ) := by
  have hn0 := lt_of_lt_of_le hM hn
  have hMQ : (0:ℚ)<M := by exact_mod_cast hM
  have hnQ : (M:ℚ)≤n := by exact_mod_cast hn
  have hn1 : (1:ℚ)≤n := by exact_mod_cast (show 1≤n by omega)
  have ht : (n:ℚ)<(n:ℚ)*((n:ℚ)+1) := by
    nlinarith only [hn1, sq_nonneg ((n:ℚ)-1)]
  exact ⟨gap_positive n hn0,lt_of_le_of_lt (gap_upper_bound n hn0)
    (one_div_lt_one_div_of_lt hMQ (lt_of_le_of_lt hnQ ht))⟩

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem squared_error_exact (n : ℕ) (hn : 0 < n) :
    |ratio n^2-2|=1/(q n:ℚ)^2 := by
  have hq : (0:ℚ)<q n := by exact_mod_cast denominator_positive n hn
  rw [ratio_squared_defect n hn,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (pow_pos hq 2)]

attribute [-instance] Rat.instNormedField Rat.instDenselyNormedField Rat.instNormedAddCommGroup Int.instNormedCommRing Int.instNormMulClass NormedField.toNormedCommRing NormedCommRing.toNonUnitalNormedCommRing NormedDivisionRing.toNormedRing NormMulClass.toNoZeroDivisors in
theorem squared_error_precision (M n : ℕ) (hM : 0 < M) (hn : M<n) :
    |ratio n^2-2|<1/(M:ℚ) := by
  have hn0 : 0<n := by omega
  have hMQ : (0:ℚ)<M := by exact_mod_cast hM
  have hnQ : (M:ℚ)<n := by exact_mod_cast hn
  have hq : (n:ℚ)≤q n := by exact_mod_cast denominator_bound n
  have hn1 : (1:ℚ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hq1 : (1:ℚ)≤q n := le_trans hn1 hq
  have hs : (q n:ℚ)≤(q n:ℚ)^2 := by
    nlinarith only [hq1,sq_nonneg ((q n:ℚ)-1)]
  rw [squared_error_exact n hn0]
  exact one_div_lt_one_div_of_lt hMQ (lt_of_lt_of_le hnQ (le_trans hq hs))

attribute [-instance] Int.instNormedCommRing in
theorem integer_gap_precision (M n : ℕ) (hM : 0<M) (hn : M≤n) :
    (M:ℤ)<q n*q (n+1) := by
  have hnZ : (M:ℤ)≤n := by exact_mod_cast hn
  have h0 := denominator_bound n
  have h1 := denominator_bound (n+1)
  push_cast at h1
  have hq0 : 0<q n := denominator_positive n (by omega)
  have hq2 : 2≤q (n+1) := by omega
  nlinarith only [hnZ,h0,hq0,hq2,
    mul_nonneg (show 0≤q n by omega) (show 0≤q (n+1)-2 by omega)]

attribute [-instance] Int.instNormedCommRing in
theorem integer_squared_precision (M n : ℕ) (_hM : 0<M) (hn : M<n) :
    (M:ℤ)<(q n)^2 := by
  have hnZ : (M:ℤ)<n := by exact_mod_cast hn
  have h0 := denominator_bound n
  have hq : 1≤q n := by omega
  nlinarith only [hnZ,h0,hq,sq_nonneg (q n-1)]

theorem norm_separation_persists (n m : ℕ) :
    norm (2*n)-norm (2*m+1)=2 := by
  rw [norm_even,norm_odd]
  norm_num

theorem discrete_precision (M n : ℕ) (hM : 0<M) (hn : M<n) :
    (M:ℤ)<q n*q (n+1) ∧ (M:ℤ)<(q n)^2 ∧
    |ratio n^2-2|<1/(M:ℚ) ∧ norm n≠0 :=
  ⟨integer_gap_precision M n hM (by omega),integer_squared_precision M n hM hn,
    squared_error_precision M n hM hn,norm_nonzero n⟩

end TASA.GenezeII.Limits



end


-- SOURCE ag/TASA/GenezeII/NativeResidual.lean

section



/-! Native residual identities, moved before the analytic comparison. -/
namespace TASA.GenezeII.NativeResidual
open TASA.GenezeII.PrimePattern
open TASA.GenezeII.Unified
open TASA.AppendixY

-- Exact native residual is a recoverable record of the occupancy,
-- not a stochastic error term.
theorem residue_native_read (m n : ℕ) :
    Reference.residue m (n+1)-Reference.residue m n+Reference.capacity m =
      (m:ℤ)*BridgeX.rootBit (n+1) m := by
  rw [BridgeX.rootBit_eq]
  exact Reference.residue_recover_bit m n

attribute [-instance] Int.instNormMulClass Int.instNormedCommRing in
theorem residue_determines_birth (k n : ℕ) (hk : 0 < k) (hn : n+1 < 4*k) :
    Reference.residue k (n+1)-Reference.residue k n+Reference.capacity k = (k:ℤ)
      ↔ n+1 ∈ births k := by
  rw [residue_native_read]
  have hkZ : (k:ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  have he : BridgeX.rootBit (n+1) k=BridgeX.rootBit k (n+1) := by
    unfold BridgeX.rootBit
    rw [Nat.gcd_comm]
  rw [he,← native_birth_bit k (n+1) hk hn]
  constructor
  · intro h
    have hh : (k:ℤ)*(BridgeX.rootBit k (n+1)-1)=0 := by linear_combination h
    have hzero := (mul_eq_zero.mp hh).resolve_left hkZ
    omega
  · intro h
    rw [h,mul_one]

theorem residue_generation (j X : ℕ) :
    Reference.residue (Final.modulus (j+1)) X =
      (Final.generator j : ℤ) *
        (Reference.residue (Final.modulus j) X -
         Reference.residue (Final.modulus j) (X/Final.generator j)) +
      Reference.capacity (Final.modulus j) * ((X%Final.generator j : ℕ) : ℤ) :=
  Final.native_residue_transport j X

theorem residue_bound_exact (m X : ℕ) (hm : 0 < m) :
    |Reference.residue m X| ≤ Reference.capacity m*((m:ℤ)-Reference.capacity m) :=
  Reference.residue_bound m X hm

-- X/Y capacity is the same count read by the native birth register.
theorem native_capacity_zoom (m p : ℕ) (hp : Nat.Prime p)
    (hc : Nat.Coprime p m) :
    (Spectrum.nativeCapacity (m*p) : ℤ) =
      ((p : ℤ)-1)*(Spectrum.nativeCapacity m : ℤ) := by
  simp only [Spectrum.native_capacity_count]
  exact Reference.capacity_zoom m p hp hc

-- Multiplying an already present factor does not remove another address.
theorem native_capacity_repeat (m p : ℕ) (hd : p ∣ m) :
    (Spectrum.nativeCapacity (m*p) : ℤ) =
      (p : ℤ)*(Spectrum.nativeCapacity m : ℤ) := by
  have hbit (a : ℕ) (ha : 0 < a) : Y_bit a (m*p)=Y_bit a m := by
    rw [Y_bit_native a (m*p) ha,Y_bit_native a m ha]
    change (if Nat.Coprime a (m*p) then (1:ℤ) else 0) =
      (if Nat.Coprime a m then 1 else 0)
    by_cases h : Nat.Coprime a m
    · have hp : Nat.Coprime a p := h.coprime_dvd_right hd
      have hm : Nat.Coprime a (m*p) :=
        (Zoom.coprime_product a m p).mpr ⟨h,hp⟩
      rw [if_pos hm,if_pos h]
    · have hm : ¬ Nat.Coprime a (m*p) :=
        fun hc => h ((Zoom.coprime_product a m p).mp hc).1
      rw [if_neg hm,if_neg h]
  have hcount : Y_count (m*p) (m*p)=Y_count m (m*p) := by
    unfold Y_count
    apply Finset.sum_congr rfl
    intro a _
    exact hbit (a+1) (by omega)
  simp only [Spectrum.native_capacity_count,hcount]
  exact Reference.count_blocks m p

end TASA.GenezeII.NativeResidual




end


-- SOURCE ag/TASA/GenezeII/AnalyticConfrontation.lean

section


namespace TASA.GenezeII.AnalyticConfrontation
open TASA.GenezeII.Spectrum
open TASA.GenezeII.Inheritance
open TASA.GenezeII.PrimePattern
open TASA.GenezeII.Unified
open TASA.AppendixY
open Polynomial

noncomputable section

theorem inherited_birth_collision : 1 ∈ births 1 ∧ 2 ∉ births 2 := by
  rw [mem_births,mem_births]
  decide

theorem point_derivative_obstruction :
    ¬ ∃ d : ℚ → ℚ, ∀ f, TASA.W15_eval (TASA.W15_D f)=d (TASA.W15_eval f) :=
  TASA.W15_no_point_descent

theorem unit_observation_nonzero {R S : Type*} [Monoid R] [MonoidWithZero S]
    [Nontrivial S] (f : R →* S) (u v : R) (h : u*v=1) :
    f u≠0 := TASA.K29_unit_nonzero f u v h

end
end TASA.GenezeII.AnalyticConfrontation


end


-- SOURCE ag/LeanComplete/Concordance.lean

section



namespace TASA.LeanComplete
open TASA

noncomputable section

-- LC1: the two independently defined Pell readouts have the same bit.
theorem pell_bit_agrees (m a : ℕ) :
    (TASAAppendixX.pellOccupancy m a : ℤ) = AppendixY.Y_bit a m := by
  unfold TASAAppendixX.pellOccupancy AppendixY.Y_bit
  split <;> simp_all

-- LC2: the next generator is uniquely determined by the least missing prime.
theorem next_generator_agrees (m : ℕ) (hm : 0 < m) :
    TASAAppendixX.nextAddress m hm = AppendixY.BridgeX.nextGenerator m hm := by
  have hy := AppendixY.BridgeX.X9_next_least_missing_prime m hm
  apply le_antisymm
  · by_contra hn
    exact hy.2.1 (TASAAppendixX.X9_no_skip m hm _ hy.1 (lt_of_not_ge hn))
  · exact hy.2.2 _ (TASAAppendixX.X9_next_prime m hm)
      (TASAAppendixX.X9_next_new m hm)

-- LC3: equality of the next generators follows from equality of states.
theorem generator_agrees_of_state (j : ℕ)
    (h : TASAAppendixX.zoomLevel j = AppendixY.Final.state j) :
    TASAAppendixX.zoomPrime j = AppendixY.Final.generator j := by
  unfold TASAAppendixX.zoomPrime AppendixY.Final.generator
  calc
    TASAAppendixX.nextAddress (TASAAppendixX.zoomLevel j).val
        (TASAAppendixX.zoomLevel j).property =
      AppendixY.BridgeX.nextGenerator (TASAAppendixX.zoomLevel j).val
        (TASAAppendixX.zoomLevel j).property := next_generator_agrees _ _
    _ = AppendixY.BridgeX.nextGenerator (AppendixY.Final.state j).val
        (AppendixY.Final.state j).property :=
      congrArg (fun s : {m : ℕ // 0 < m} => AppendixY.BridgeX.nextGenerator s.val s.property) h

-- LC4: induction establishes identity of every layer, not a finite test.
theorem state_agrees (j : ℕ) :
    TASAAppendixX.zoomLevel j = AppendixY.Final.state j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    apply Subtype.ext
    change (TASAAppendixX.zoomLevel (j+1)).val = AppendixY.Final.modulus (j+1)
    rw [TASAAppendixX.X9_zoom_mul, AppendixY.Final.modulus_step]
    exact congrArg₂ (· * ·) (congrArg Subtype.val ih) (generator_agrees_of_state j ih)

theorem modulus_agrees (j : ℕ) :
    (TASAAppendixX.zoomLevel j).val = AppendixY.Final.modulus j :=
  congrArg Subtype.val (state_agrees j)

theorem generator_agrees (j : ℕ) :
    TASAAppendixX.zoomPrime j = AppendixY.Final.generator j :=
  generator_agrees_of_state j (state_agrees j)

-- LC5: the newest genealogical address agrees with the X layer.
theorem genealogy_address_agrees (j : ℕ) :
    TASA.Geneze.address (TASA.Geneze.chainSet j) =
      (TASAAppendixX.zoomLevel j).val :=
  (TASA.Geneze.chainSet_address j).trans (modulus_agrees j).symm

-- LC6: Z prediction and the corrected G readout agree below the X horizon.
theorem prediction_agrees (j a : ℕ)
    (h : a < TASAAppendixX.zoomPrime j * TASAAppendixX.zoomPrime j) :
    AppendixZ.prediction j a = TASA.Geneze.correctedPair j a := by
  rw [TASA.Geneze.corrected_pair_exact]
  apply AppendixZ.horizon_exact
  simpa only [generator_agrees j] using h

end
end TASA.LeanComplete



end


-- SOURCE ag/LeanComplete/Composition.lean

section



open scoped BigOperators

namespace TASA.LeanComplete

noncomputable section

-- LC7: equality of counts, capacities and densities.
theorem occupancy_agrees (m a : ℕ) (hm : 0 < m) :
    (TASAAppendixX.occupancy m a : ℤ) = AppendixY.Y_bit a m := by
  rw [← TASAAppendixX.X7_occupancy_bridge m a hm]
  exact pell_bit_agrees m a

theorem count_agrees (m x : ℕ) (hm : 0 < m) :
    (TASAAppendixX.countNodes m x : ℤ) = AppendixY.Y_count m x := by
  induction x with
  | zero => simp [TASAAppendixX.countNodes, AppendixY.Y_count]
  | succ x ih =>
    rw [TASAAppendixX.countNodes, Nat.cast_add, ih,
      occupancy_agrees m (x+1) hm, AppendixY.Zoom.count_succ]

theorem capacity_agrees (m : ℕ) (hm : 0 < m) :
    (m.totient : ℤ) = AppendixY.Reference.capacity m := by
  simpa only [TASAAppendixX.countNodes_cycle, AppendixY.Reference.capacity]
    using count_agrees m m hm

theorem genealogy_capacity_agrees (j : ℕ) :
    TASA.Geneze.cap (TASA.Geneze.chainSet j) =
      (TASAAppendixX.zoomLevel j).val.totient := by
  have h := TASA.Geneze.chainSet_cap j
  rw [← modulus_agrees j, ← capacity_agrees _ (TASAAppendixX.zoomLevel j).property] at h
  exact_mod_cast h

theorem genealogy_density_agrees (j : ℕ) :
    TASA.Geneze.density (TASA.Geneze.chainSet j) =
      TASAAppendixX.density (TASAAppendixX.zoomLevel j).val := by
  unfold TASA.Geneze.density TASAAppendixX.density
  rw [genealogy_capacity_agrees j, genealogy_address_agrees j]

-- LC8: identity and conservation of the phase residual.
theorem residue_agrees (m x : ℕ) (hm : 0 < m) :
    TASAAppendixX.residual m x = AppendixY.Reference.residue m x := by
  unfold TASAAppendixX.residual AppendixY.Reference.residue AppendixY.Y_res
  rw [count_agrees m x hm, capacity_agrees m hm]

theorem paired_phase_agrees (m p x : ℕ) (hm : 0 < m)
    (hp : Nat.Prime p) (hc : Nat.Coprime p m) :
    TASAAppendixX.residual (m*p) x =
      (p : ℤ)*(TASAAppendixX.residual m x-TASAAppendixX.residual m (x/p))+
        (m.totient : ℤ)*((x%p : ℕ) : ℤ) ∧
    TASA.Geneze.removedResidue m p x =
      (p : ℤ)*TASAAppendixX.residual m (x/p)-
        (m.totient : ℤ)*((x%p : ℕ) : ℤ) ∧
    TASAAppendixX.residual (m*p) x+TASA.Geneze.removedResidue m p x =
      (p : ℤ)*TASAAppendixX.residual m x := by
  simp only [residue_agrees (m*p) x (Nat.mul_pos hm hp.pos),
    residue_agrees m x hm, residue_agrees m (x/p) hm, capacity_agrees m hm]
  exact TASA.Geneze.paired_residue m p x hp hc

-- LC9: X reconstructs the formal raster; Z reconstructs its prefix.
theorem raster_prefix_agrees (m x : ℕ) (hm : 0 < m) :
    (∑ a ∈ Finset.range x,
      TASAAppendixX.decodeWord (TASAAppendixX.rasterSeries m) (a+1)) =
      AppendixY.Y_count m x := by
  unfold AppendixY.Y_count
  apply Finset.sum_congr rfl
  intro a _
  rw [TASAAppendixX.X13_raster_read m (a+1) (by omega),
    occupancy_agrees m (a+1) hm]

theorem reconstructed_prefix_agrees (m p x : ℕ) (hm : 0 < m)
    (hp : Nat.Prime p) (hc : Nat.Coprime p m) :
    (∑ a ∈ Finset.range x, TASAAppendixX.decodeWord
      (TASAAppendixX.recoverSeries p (TASAAppendixX.rasterSeries (m*p))) (a+1)) =
      AppendixZ.inversePrefix m p x x := by
  rw [TASAAppendixX.X14_raster_inverse m p hp hc.symm, raster_prefix_agrees m x hm]
  exact AppendixZ.inverse_prefix_finite m p x hp hc

-- The audit witness W16 is evaluated on the embedded native Pell state.
def rationalState (v : ℤ × ℤ) : ℚ × ℚ := ((v.1 : ℚ), (v.2 : ℚ))

theorem audit_norm_agrees (v : ℤ × ℤ) :
    W16_Q (rationalState v) = (Q v : ℚ) := by
  simp [W16_Q, rationalState, Q]

theorem audit_tick_agrees (v : ℤ × ℤ) :
    W16_P (rationalState v) = rationalState (T (T v)) := by
  apply Prod.ext <;> simp [W16_P, rationalState, T] <;> ring

theorem audit_full_tick (n : ℕ) :
    W16_Q (rationalState (pellPair n)) = 1 ∧
    W16_L (rationalState (pellPair n))
      (W16_sub (W16_P (rationalState (pellPair n))) (rationalState (pellPair n))) +
      W16_Q (W16_sub (W16_P (rationalState (pellPair n))) (rationalState (pellPair n))) = 0 ∧
    W16_P (rationalState (pellPair n)) = rationalState (pellPair (n+1)) := by
  have hn : W16_Q (rationalState (pellPair n)) = 1 := by
    rw [audit_norm_agrees, ← G_full_tick n, orbit_invariant, pow_mul]
    norm_num
  have hs := TASA.Geneze.pell_signature (rationalState (pellPair n)) hn
  exact ⟨hn, hs.2.1, audit_tick_agrees (pellPair n)⟩

-- LC10: one certificate over every layer and every finite prefix.
theorem complete_composition (j x : ℕ) :
    let m := (TASAAppendixX.zoomLevel j).val
    let p := TASAAppendixX.zoomPrime j
    m = AppendixY.Final.modulus j ∧
    p = AppendixY.Final.generator j ∧
    TASA.Geneze.address (TASA.Geneze.chainSet j) = m ∧
    TASA.Geneze.density (TASA.Geneze.chainSet j) = TASAAppendixX.density m ∧
    (TASAAppendixX.countNodes m x : ℤ) = AppendixY.Y_count m x ∧
    TASAAppendixX.residual (m*p) x + TASA.Geneze.removedResidue m p x =
      (p : ℤ)*TASAAppendixX.residual m x ∧
    (∑ a ∈ Finset.range x, TASAAppendixX.decodeWord
      (TASAAppendixX.recoverSeries p (TASAAppendixX.rasterSeries (m*p))) (a+1)) =
      AppendixZ.inversePrefix m p x x ∧
    (x < p*p → AppendixZ.prediction j x = TASA.Geneze.correctedPair j x) ∧
    W16_Q (rationalState (pellPair j)) = 1 ∧
    W16_P (rationalState (pellPair j)) = rationalState (pellPair (j+1)) := by
  dsimp only
  have hm := (TASAAppendixX.zoomLevel j).property
  have hp := TASAAppendixX.X9_zoom_prime j
  have hc : Nat.Coprime (TASAAppendixX.zoomPrime j)
      (TASAAppendixX.zoomLevel j).val :=
    (TASAAppendixX.X9_next_coprime _ hm).symm
  have hphase := paired_phase_agrees _ _ x hm hp hc
  have haudit := audit_full_tick j
  exact ⟨modulus_agrees j, generator_agrees j, genealogy_address_agrees j,
    genealogy_density_agrees j, count_agrees _ x hm, hphase.2.2,
    reconstructed_prefix_agrees _ _ x hm hp hc, prediction_agrees j x,
    haudit.1, haudit.2.2⟩

end
end TASA.LeanComplete



end


