import Matter

/-!
M03: word-order reduction and the minimal three-phase traversal.
The complete combinatorial argument and finite verification are in docs/matter/M03.md.
-/
namespace UDG.Matter.M03
attribute [-instance] Int.instNormedCommRing

-- The active phase at step i is the residue of the start plus or minus i.
def forwardDistinct (z n : ℤ) : Prop :=
  ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j < n →
    (z+i)%3 = (z+j)%3 → i=j

def backwardDistinct (z n : ℤ) : Prop :=
  ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j < n →
    (z-i)%3 = (z-j)%3 → i=j

theorem forward_distinct_iff (z n : ℤ) : forwardDistinct z n ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra hn
    have hc := h 0 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro hn i j hi hin hj hjn he
    omega

theorem backward_distinct_iff (z n : ℤ) : backwardDistinct z n ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra hn
    have hc := h 0 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro hn i j hi hin hj hjn he
    omega

theorem first_phase_return (z t : ℤ) :
    (z+t)%3=z%3 ↔ t%3=0 := by omega

theorem first_phase_return_back (z t : ℤ) :
    (z-t)%3=z%3 ↔ t%3=0 := by omega

-- One traversal means that no active phase is visited twice.
-- It permits the endpoint of the first cycle, not a second cycle.
def oneTraversal (z d : ℤ) : Prop :=
  (0 ≤ d ∧ forwardDistinct z d) ∨ (d ≤ 0 ∧ backwardDistinct z (-d))

theorem one_traversal_iff (z d : ℤ) :
    oneTraversal z d ↔ -3 ≤ d ∧ d ≤ 3 := by
  rw [oneTraversal,forward_distinct_iff,backward_distinct_iff]
  omega

def rootedCenter (a : ℤ) : ℤ :=
  (TASA.GenezeII.Phase.q 2*a) /
    (TASA.GenezeII.Phase.p 2+TASA.GenezeII.Phase.q 2)

theorem one_traversal_strip (z a : ℤ) :
    oneTraversal (rootedCenter a) (z-rootedCenter a) ↔
      -19 ≤ 5*z-2*a ∧ 5*z-2*a ≤ 15 := by
  rw [one_traversal_iff]
  simpa only [rootedCenter, UDG.Matter.seed_p, UDG.Matter.seed_q] using
    UDG.Matter.control_strip_equiv z a

-- Seven signed displacements times five Euclidean remainders.
theorem strip_decomposition (r : ℤ) :
    (-19 ≤ r ∧ r ≤ 15) ↔
      ∃ d e : ℤ, -3 ≤ d ∧ d ≤ 3 ∧ 0 ≤ e ∧ e < 5 ∧ r=5*d-e := by
  constructor
  · intro h
    refine ⟨(r+4)/5,5*((r+4)/5)-r,?_⟩
    omega
  · rintro ⟨d,e,hd0,hd1,he0,he1,h⟩
    omega

theorem strip_unique (d e d' e' : ℤ) (he : 0 ≤ e ∧ e < 5)
    (he' : 0 ≤ e' ∧ e' < 5) (h : 5*d-e=5*d'-e') :
    d=d' ∧ e=e' := by omega

-- Finite word representation: true = a, false = b.
-- These are substitution readouts, not a second Pell generator.
abbrev Word := List Bool

def morph (a b : Word) : Word → Word
  | [] => []
  | x::xs => (if x then a else b) ++ morph a b xs

theorem morph_append (a b w v : Word) :
    morph a b (w++v) = morph a b w ++ morph a b v := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [morph,ih,List.append_assoc]

-- Count coordinates (b,a) use the already certified root step.
def readCounts (w : Word) : ℤ × ℤ :=
  ((w.count false : ℤ),(w.count true : ℤ))

theorem read_counts_append (w v : Word) :
    readCounts (w++v) =
      ((readCounts w).1+(readCounts v).1,(readCounts w).2+(readCounts v).2) := by
  simp [readCounts,List.count_append,Nat.cast_add]

theorem read_counts_cons_false (w : Word) :
    readCounts (false::w) = ((readCounts w).1+1,(readCounts w).2) := by
  simp [readCounts,Nat.cast_add]

theorem read_counts_cons_true (w : Word) :
    readCounts (true::w) = ((readCounts w).1,(readCounts w).2+1) := by
  simp [readCounts,Nat.cast_add]

theorem rooted_morph_counts (u v w : Word)
    (hu : readCounts u = (2,1)) (hv : readCounts v = (1,1)) :
    readCounts (morph u v w) = TASA.GenesisRoot.step (readCounts w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · change readCounts (v++morph u v xs) = TASA.GenesisRoot.step (readCounts (false::xs))
      rw [read_counts_append,hv,ih,read_counts_cons_false]
      simp only [TASA.GenesisRoot.step,TASA.GenesisRoot.G_A]
      refine Prod.ext ?_ ?_
      all_goals (try dsimp)
      all_goals omega
    · change readCounts (u++morph u v xs) = TASA.GenesisRoot.step (readCounts (true::xs))
      rw [read_counts_append,hu,ih,read_counts_cons_true]
      simp only [TASA.GenesisRoot.step,TASA.GenesisRoot.G_A]
      refine Prod.ext ?_ ?_
      all_goals (try dsimp)
      all_goals omega

theorem rooted_count_G (w : Word) :
    readCounts (morph [false,false,true] [false,true] w) =
      TASA.GenesisRoot.step (readCounts w) :=
  rooted_morph_counts _ _ w (by decide) (by decide)

theorem rooted_count_S (w : Word) :
    readCounts (morph [false,false,true] [true,false] w) =
      TASA.GenesisRoot.step (readCounts w) :=
  rooted_morph_counts _ _ w (by decide) (by decide)

-- Moving a common leading letter to the end of both images.
theorem morph_conjugacy (c : Bool) (u v w : Word) :
    morph (c::u) (c::v) w ++ [c] =
      [c] ++ morph (u++[c]) (v++[c]) w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [morph,List.append_assoc,ih]

theorem morph_reverse (a b w : Word) :
    (morph a b w).reverse = morph a.reverse b.reverse w.reverse := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [morph,morph_append,List.reverse_append,List.reverse_cons,ih]

def morphIter (a b : Word) : ℕ → Word → Word
  | 0,w => w
  | n+1,w => morph a b (morphIter a b n w)

def conjugacyWord (c : Bool) (u v : Word) : ℕ → Word
  | 0 => []
  | n+1 => morph (c::u) (c::v) (conjugacyWord c u v n) ++ [c]

theorem iter_conjugacy (c : Bool) (u v : Word) (n : ℕ) (w : Word) :
    morphIter (c::u) (c::v) n w ++ conjugacyWord c u v n =
      conjugacyWord c u v n ++ morphIter (u++[c]) (v++[c]) n w := by
  induction n with
  | zero => simp [morphIter,conjugacyWord]
  | succ n ih =>
    have h := congrArg (morph (c::u) (c::v)) ih
    rw [morph_append,morph_append] at h
    simp only [morphIter,conjugacyWord]
    rw [← List.append_assoc,h,List.append_assoc,morph_conjugacy,← List.append_assoc]

theorem iter_reverse (a b : Word) (n : ℕ) (w : Word) :
    (morphIter a b n w).reverse = morphIter a.reverse b.reverse n w.reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [morphIter]
    rw [morph_reverse,ih]

-- Exact prefix law: G(a)=bba, G(b)=ba maps length l, count m,
-- intercept s to (2*l+m, l, l-s-1). The two integer statements below
-- derive the tile endpoints and count of completed tiles.
theorem mechanical_endpoint (l m s i : ℤ) (hl : 0 < l) :
    2*i+(i*m+s)/l = (i*(2*l+m)+s)/l := by
  have h : i*(2*l+m)+s = (i*m+s)+l*(2*i) := by ring
  rw [h,Int.add_mul_ediv_left _ _ (ne_of_gt hl)]
  omega

theorem mechanical_count_inverse (l m s i k : ℤ)
    (hl : 0 < l) (hL : 0 < 2*l+m) :
    (i*(2*l+m)+s)/l ≤ k ↔ i ≤ (k*l+(l-s-1))/(2*l+m) := by
  rw [Int.ediv_le_iff_le_mul hl,Int.le_ediv_iff_mul_le hL]
  omega

-- Difference of two Euclidean prefix counts is one of the two integer
-- neighbors of y/l. The upper neighbor is possible only for nonzero residue.
theorem mechanical_window (l x y : ℤ) (hl : 0 < l) :
    (x+y)/l-x/l = y/l ∨
    (y%l ≠ 0 ∧ (x+y)/l-x/l = y/l+1) := by
  let t := x%l+y%l
  have hx := Int.emod_add_ediv x l
  have hy := Int.emod_add_ediv y l
  have hsum : x+y = t+l*(x/l+y/l) := by
    calc
      x+y = (x%l+l*(x/l))+(y%l+l*(y/l)) := by rw [hx,hy]
      _ = t+l*(x/l+y/l) := by dsimp [t]; ring
  have hx0 := Int.emod_nonneg x (ne_of_gt hl)
  have hy0 := Int.emod_nonneg y (ne_of_gt hl)
  have hxl := Int.emod_lt_of_pos x hl
  have hyl := Int.emod_lt_of_pos y hl
  have ht0 : 0 ≤ t := by dsimp [t]; omega
  have ht2 : t < 2*l := by dsimp [t]; omega
  have hq : (x+y)/l-x/l = t/l+y/l := by
    rw [hsum,Int.add_mul_ediv_left _ _ (ne_of_gt hl)]
    omega
  by_cases ht : t < l
  · left
    rw [hq,Int.ediv_eq_zero_of_lt ht0 ht]
    omega
  · right
    have he : t=(t-l)+l*1 := by ring
    have h1 : t/l=1 := by
      conv => lhs; rw [he,Int.add_mul_ediv_left _ _ (ne_of_gt hl)]
      rw [Int.ediv_eq_zero_of_lt (by omega : 0 ≤ t-l) (by omega : t-l<l)]
      omega
    refine ⟨?_,?_⟩
    · dsimp [t] at ht
      omega
    · rw [hq,h1]; omega

-- Min/max of cyclic windows bracket the exact mean. This gives
-- inclusion of the balanced count in the interval of the other word.
theorem mean_brackets (l y lo hi : ℤ) (hl : 0 < l)
    (hlo : lo*l ≤ y) (hhi : y ≤ hi*l) :
    lo ≤ y/l ∧ y/l ≤ hi ∧ (y%l ≠ 0 → y/l+1 ≤ hi) := by
  have h0 := Int.le_ediv_of_mul_le hl hlo
  have h1 := Int.ediv_le_of_le_mul hl hhi
  refine ⟨h0,h1,?_⟩
  intro hn
  have hr := Int.emod_nonneg y (ne_of_gt hl)
  have he : y%l+(y/l)*l=y := Int.emod_add_ediv' y l
  by_contra hc
  have hEq : y/l=hi := by omega
  rw [hEq] at he
  omega

theorem mechanical_range_inclusion (l x y lo hi : ℤ) (hl : 0 < l)
    (hlo : lo*l ≤ y) (hhi : y ≤ hi*l) :
    lo ≤ (x+y)/l-x/l ∧ (x+y)/l-x/l ≤ hi := by
  obtain ⟨h0,h1,h2⟩ := mean_brackets l y lo hi hl hlo hhi
  rcases mechanical_window l x y hl with h | ⟨hr,h⟩
  · omega
  · have he := h2 hr
    omega


-- Native prefix counter (a=true).  In particular it saturates at the
-- end of the word; no rational or real-number representation is needed.
def prefixA : Word → ℕ → ℕ
  | [], _ => 0
  | _::_, 0 => 0
  | x::xs, k+1 => (if x then 1 else 0) + prefixA xs k

theorem prefixA_le_total (w : Word) (k : ℕ) :
    prefixA w k ≤ prefixA w w.length := by
  induction w generalizing k with
  | nil => simp [prefixA]
  | cons x w ih =>
    cases k with
    | zero => simp [prefixA]
    | succ k =>
      simp only [List.length_cons, prefixA]
      have h := ih k
      omega

def gWord (w : Word) : Word :=
  morph [false,false,true] [false,true] w

theorem gWord_length (w : Word) :
    (gWord w).length = 2*w.length + prefixA w w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x
    · change (false::true::gWord w).length =
        2*(w.length+1)+(0+prefixA w w.length)
      simp only [List.length_cons, ih]
      omega
    · change (false::false::true::gWord w).length =
        2*(w.length+1)+(1+prefixA w w.length)
      simp only [List.length_cons, ih]
      omega

theorem gWord_total (w : Word) :
    prefixA (gWord w) (gWord w).length = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x
    · change prefixA (false::true::gWord w) ((gWord w).length+1+1) = w.length+1
      change 0+(1+prefixA (gWord w) (gWord w).length) = w.length+1
      omega
    · change prefixA (false::false::true::gWord w) ((gWord w).length+1+1+1) = w.length+1
      change 0+(0+(1+prefixA (gWord w) (gWord w).length)) = w.length+1
      omega

-- A complete a tile is reached iff its endpoint has been reached.
-- This is the actual discrete word counterpart of mechanical_endpoint.
theorem gWord_prefix_iff (w : Word) (k i : ℕ) (hi : i ≤ w.length) :
    i ≤ prefixA (gWord w) k ↔ 2*i + prefixA w i ≤ k := by
  induction w generalizing k i with
  | nil =>
    have hz : i = 0 := by simpa using hi
    subst i
    simp [prefixA, gWord, morph]
  | cons x w ih =>
    cases i with
    | zero => simp [prefixA]
    | succ i =>
      have hi' : i ≤ w.length := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hi
      cases x
      · cases k with
        | zero => simp [gWord, morph, prefixA] <;> omega
        | succ k =>
          cases k with
          | zero => simp [gWord, morph, prefixA] <;> omega
          | succ k =>
            have h := ih k i hi'
            change i+1 ≤ 0+(1+prefixA (gWord w) k) ↔
              2*(i+1)+(0+prefixA w i) ≤ k+1+1
            omega
      · cases k with
        | zero => simp [gWord, morph, prefixA] <;> omega
        | succ k =>
          cases k with
          | zero => simp [gWord, morph, prefixA] <;> omega
          | succ k =>
            cases k with
            | zero => simp [gWord, morph, prefixA] <;> omega
            | succ k =>
              have h := ih k i hi'
              change i+1 ≤ 0+(0+(1+prefixA (gWord w) k)) ↔
                2*(i+1)+(1+prefixA w i) ≤ k+1+1+1
              omega

-- Prefix mechanical law is a property of the word, not an assumption
-- about nuclear data. The seed and preservation lemmas prove it.
def Mechanical (w : Word) (s : ℤ) : Prop :=
  0 < w.length ∧ 0 ≤ s ∧ s < (w.length : ℤ) ∧
  ∀ k : ℕ, k ≤ w.length →
    (prefixA w k : ℤ) =
      ((k : ℤ)*(prefixA w w.length : ℤ)+s)/(w.length : ℤ)

theorem mechanical_seed (x : Bool) : Mechanical [x] 0 := by
  refine ⟨by simp, by omega, by simp, ?_⟩
  intro k hk
  have h : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases h with h | h <;> subst k <;> cases x <;> decide

theorem mechanical_gWord (w : Word) (s : ℤ)
    (hm : Mechanical w s) : Mechanical (gWord w) ((w.length : ℤ)-s-1) := by
  obtain ⟨hn,hs,hs',hp⟩ := hm
  let l : ℤ := w.length
  let m : ℤ := prefixA w w.length
  let L : ℤ := 2*l+m
  let t : ℤ := l-s-1
  have hl : 0 < l := by dsimp [l]; omega
  have hm0 : 0 ≤ m := by dsimp [m]; omega
  have hL : 0 < L := by dsimp [L]; omega
  have ht : 0 ≤ t ∧ t < L := by dsimp [t,L,l]; omega
  have hlen : ((gWord w).length : ℤ) = L := by
    rw [gWord_length]
    simp [L,l,m,Nat.cast_add,Nat.cast_mul]
  have hcount : (prefixA (gWord w) (gWord w).length : ℤ) = l := by
    rw [gWord_total]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k hk
  rw [hcount, hlen]
  change (prefixA (gWord w) k : ℤ) = ((k : ℤ)*l+t)/L
  let q : ℤ := ((k : ℤ)*l+t)/L
  have hkl : (k : ℤ) ≤ L := by omega
  have hq0 : 0 ≤ q := by
    dsimp [q]
    apply Int.ediv_nonneg
    · have hprod : 0 ≤ (k : ℤ)*l := mul_nonneg (by omega) (by omega)
      omega
    · omega
  have hq1 : q ≤ l := by
    by_contra h
    have hh : l+1 ≤ q := by omega
    have hh' : (l+1)*L ≤ (k : ℤ)*l+t :=
      (Int.le_ediv_iff_mul_le hL).mp hh
    have hprod : (k : ℤ)*l ≤ L*l :=
      mul_le_mul_of_nonneg_right hkl (by omega)
    rw [add_mul, one_mul, mul_comm l L] at hh'
    omega
  have hiff (i : ℕ) (hi : i ≤ w.length) :
      i ≤ prefixA (gWord w) k ↔ (i : ℤ) ≤ q := by
    rw [gWord_prefix_iff w k i hi]
    have hn' : 2*(i : ℤ)+(prefixA w i : ℤ) ≤ (k : ℤ) ↔
        2*i+prefixA w i ≤ k := by norm_cast
    rw [← hn', hp i hi]
    change 2*(i : ℤ)+((i : ℤ)*m+s)/l ≤ (k : ℤ) ↔ (i : ℤ) ≤ q
    rw [mechanical_endpoint l m s (i : ℤ) hl]
    exact mechanical_count_inverse l m s (i : ℤ) (k : ℤ) hl hL
  have hj : prefixA (gWord w) k ≤ w.length := by
    have hh := prefixA_le_total (gWord w) k
    rwa [gWord_total] at hh
  have ha := (hiff _ hj).mp (Nat.le_refl _)
  have hc : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
  have hqn : q.toNat ≤ w.length := by omega
  have hb := (hiff q.toNat hqn).mpr (by omega)
  omega

def intercept (x : Bool) : ℕ → ℤ
  | 0 => 0
  | n+1 => ((morphIter [false,false,true] [false,true] n [x]).length : ℤ)
      - intercept x n - 1

theorem mechanical_iter_G (x : Bool) (n : ℕ) :
    Mechanical (morphIter [false,false,true] [false,true] n [x]) (intercept x n) := by
  induction n with
  | zero => exact mechanical_seed x
  | succ n ih => exact mechanical_gWord _ _ ih

-- Finite sums over integer positions. The cyclic mean and neighboring
-- count bound are derived by induction, with no imported averaging law.
def intervalSum (f : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => intervalSum f i n + f (i+n)

theorem interval_sum_shift (f : ℕ → ℤ) (i n : ℕ) :
    intervalSum f (i+1) n - intervalSum f i n = f (i+n)-f i := by
  induction n with
  | zero => simp [intervalSum]
  | succ n ih =>
    simp only [intervalSum]
    have h : i+1+n = i+(n+1) := by omega
    rw [h]
    omega

theorem interval_sum_add (f g : ℕ → ℤ) (i n : ℕ) :
    intervalSum (fun j => f j+g j) i n =
      intervalSum f i n+intervalSum g i n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intervalSum,ih]; omega

theorem interval_sum_translate (f : ℕ → ℤ) (i d n : ℕ) :
    intervalSum (fun j => f (j+d)) i n = intervalSum f (i+d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intervalSum,ih]
    have h : i+n+d=i+d+n := by omega
    rw [h]

theorem interval_sum_upper (f : ℕ → ℤ) (i n : ℕ) (c : ℤ)
    (h : ∀ j : ℕ, j<n → f (i+j) ≤ c) :
    intervalSum f i n ≤ (n : ℤ)*c := by
  induction n with
  | zero => simp [intervalSum]
  | succ n ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    simp only [intervalSum,Nat.cast_succ,add_mul,one_mul]
    omega

theorem interval_sum_lower (f : ℕ → ℤ) (i n : ℕ) (c : ℤ)
    (h : ∀ j : ℕ, j<n → c ≤ f (i+j)) :
    (n : ℤ)*c ≤ intervalSum f i n := by
  induction n with
  | zero => simp [intervalSum]
  | succ n ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    simp only [intervalSum,Nat.cast_succ,add_mul,one_mul]
    omega

theorem interval_sum_period (f : ℕ → ℤ) (n i : ℕ)
    (hp : ∀ j, f (j+n) = f j) :
    intervalSum f i n = intervalSum f 0 n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := interval_sum_shift f i n
    rw [hp i] at h
    omega

theorem cyclic_window_sum (f : ℕ → ℤ) (n a : ℕ)
    (hp : ∀ j, f (j+n) = f j) :
    intervalSum (fun i => intervalSum f i a) 0 n =
      (a : ℤ)*intervalSum f 0 n := by
  induction a with
  | zero =>
    simp only [intervalSum,Nat.cast_zero,zero_mul]
    clear hp
    induction n with
    | zero => rfl
    | succ n ih => simp [intervalSum,ih]
  | succ a ih =>
    change intervalSum (fun i => intervalSum f i a + f (i+a)) 0 n = _
    rw [interval_sum_add,ih,interval_sum_translate,zero_add,
      interval_sum_period f n a hp,Nat.cast_succ,add_mul,one_mul]

-- If a neighboring count can change by at most one, a missing integer
-- target forces every position onto the same strict side of it.
theorem interval_sum_hit (f : ℕ → ℤ) (n : ℕ) (q : ℤ)
    (hn : 0<n)
    (hstep : ∀ j, f (j+1) ≤ f j+1 ∧ f j ≤ f (j+1)+1)
    (hl : (n : ℤ)*(q-1) < intervalSum f 0 n)
    (hr : intervalSum f 0 n < (n : ℤ)*(q+1)) :
    ∃ j : ℕ, j<n ∧ f j=q := by
  by_contra h
  have he (j : ℕ) (hj : j<n) : f j ≠ q := by
    intro hh
    exact h ⟨j,hj,hh⟩
  have h0 := he 0 hn
  by_cases hs : f 0 < q
  · have allLow (j : ℕ) : j<n → f j ≤ q-1 := by
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := (hstep j).1
        have h3 := he (j+1) hj
        omega
    have hu := interval_sum_upper f 0 n (q-1) (by
      intro j hj
      simpa only [zero_add] using allLow j hj)
    omega
  · have allHigh (j : ℕ) : j<n → q+1 ≤ f j := by
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := (hstep j).2
        have h3 := he (j+1) hj
        omega
    have hh := interval_sum_lower f 0 n (q+1) (by
      intro j hj
      simpa only [zero_add] using allHigh j hj)
    omega

theorem cyclic_window_floor_ceil (f : ℕ → ℤ) (n a : ℕ)
    (hn : 0<n) (hp : ∀ j, f (j+n) = f j)
    (hb : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    let y := (a : ℤ)*intervalSum f 0 n
    let q := y/(n : ℤ)
    (∃ i : ℕ, i<n ∧ intervalSum f i a=q) ∧
    (y%(n : ℤ) ≠ 0 → ∃ i : ℕ, i<n ∧ intervalSum f i a=q+1) := by
  dsimp only
  let y := (a : ℤ)*intervalSum f 0 n
  let l : ℤ := n
  let q := y/l
  change (∃ i : ℕ, i<n ∧ intervalSum f i a=q) ∧
    (y%l ≠ 0 → ∃ i : ℕ, i<n ∧ intervalSum f i a=q+1)
  have hl : 0<l := by dsimp [l]; omega
  have hr0 := Int.emod_nonneg y (ne_of_gt hl)
  have hr1 := Int.emod_lt_of_pos y hl
  have he : y%l+q*l=y := Int.emod_add_ediv' y l
  have hsum : intervalSum (fun i => intervalSum f i a) 0 n=y :=
    cyclic_window_sum f n a hp
  have hstep (i : ℕ) : intervalSum f (i+1) a ≤ intervalSum f i a+1 ∧
      intervalSum f i a ≤ intervalSum f (i+1) a+1 := by
    have h := interval_sum_shift f i a
    have h1 := hb i
    have h2 := hb (i+a)
    omega
  have hlo : l*(q-1)<y := by
    rw [mul_sub,mul_one,mul_comm l q]
    omega
  have hhi : y<l*(q+1) := by
    rw [mul_add,mul_one,mul_comm l q]
    omega
  constructor
  · apply interval_sum_hit (fun i => intervalSum f i a) n q hn hstep
    · rw [hsum]; exact hlo
    · rw [hsum]; exact hhi
  · intro hnonzero
    apply interval_sum_hit (fun i => intervalSum f i a) n (q+1) hn hstep
    · rw [hsum]
      change l*(q+1-1)<y
      have hh : q+1-1=q := by omega
      rw [hh,mul_comm l q]
      omega
    · rw [hsum]
      change y<l*(q+1+1)
      rw [mul_add,mul_add,mul_one,mul_comm l q]
      omega

-- Read a single bit of the actual finite word; it is zero outside.
def bitAt : Word → ℕ → ℤ
  | [], _ => 0
  | x::_, 0 => if x then 1 else 0
  | _::w, k+1 => bitAt w k

theorem prefixA_zero (w : Word) : prefixA w 0 = 0 := by
  cases w <;> rfl

theorem bitAt_bounds (w : Word) (i : ℕ) : 0 ≤ bitAt w i ∧ bitAt w i ≤ 1 := by
  induction w generalizing i with
  | nil => simp [bitAt]
  | cons x w ih =>
    cases i with
    | zero => cases x <;> simp [bitAt,prefixA,prefixA_zero]
    | succ i => exact ih i

theorem prefixA_succ (w : Word) (i : ℕ) :
    (prefixA w (i+1) : ℤ) = (prefixA w i : ℤ)+bitAt w i := by
  induction w generalizing i with
  | nil => simp [prefixA,bitAt]
  | cons x w ih =>
    cases i with
    | zero => cases x <;> simp [bitAt,prefixA,prefixA_zero]
    | succ i =>
      have h := ih i
      cases x <;> simp only [prefixA,bitAt,Nat.cast_add,Nat.cast_zero,Nat.cast_one] <;> omega

theorem interval_sum_prefix (w : Word) (i a : ℕ) :
    intervalSum (bitAt w) i a = (prefixA w (i+a) : ℤ)-(prefixA w i : ℤ) := by
  induction a with
  | zero => simp [intervalSum]
  | succ a ih =>
    simp only [intervalSum,ih]
    have h := prefixA_succ w (i+a)
    rw [← Nat.add_assoc i a 1]
    omega

theorem bitAt_append_left (w v : Word) (i : ℕ) (hi : i<w.length) :
    bitAt (w++v) i = bitAt w i := by
  induction w generalizing i with
  | nil => simp at hi
  | cons x w ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

theorem bitAt_append_right (w v : Word) (i : ℕ) :
    bitAt (w++v) (w.length+i) = bitAt v i := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.cons_append,List.length_cons]
    have h : w.length+1+i = w.length+i+1 := by omega
    rw [h]
    exact ih

theorem interval_sum_congr (f g : ℕ → ℤ) (i a : ℕ)
    (h : ∀ j, j<a → f (i+j)=g (i+j)) :
    intervalSum f i a = intervalSum g i a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [intervalSum,ih (fun j hj => h j (by omega)),h a (by omega)]

def periodicBit (w : Word) (i : ℕ) : ℤ := bitAt w (i%w.length)

theorem periodicBit_return (w : Word) (i : ℕ) :
    periodicBit w (i+w.length) = periodicBit w i := by
  simp [periodicBit,Nat.add_mod]

theorem periodicBit_left (w : Word) (i : ℕ) (hi : i<w.length) :
    periodicBit w i = bitAt w i := by
  simp [periodicBit,Nat.mod_eq_of_lt hi]

theorem periodicBit_double (w : Word) (i : ℕ) (hi : i<2*w.length) :
    periodicBit w i = bitAt (w++w) i := by
  by_cases h : i<w.length
  · rw [periodicBit_left w i h,bitAt_append_left w w i h]
  · have hh : i=w.length+(i-w.length) := by omega
    have hj : i-w.length<w.length := by omega
    conv => lhs; rw [hh]
    have hh' : w.length+(i-w.length)=(i-w.length)+w.length := by omega
    rw [hh',periodicBit_return,periodicBit_left w _ hj]
    conv => rhs; rw [hh]
    rw [bitAt_append_right]

theorem periodicBit_total (w : Word) :
    intervalSum (periodicBit w) 0 w.length = (prefixA w w.length : ℤ) := by
  rw [interval_sum_congr (periodicBit w) (bitAt w) 0 w.length (by
    intro j hj
    simpa only [zero_add] using periodicBit_left w j hj)]
  rw [interval_sum_prefix]
  simp [prefixA_zero]

-- Actual consecutive windows, expressed as a predicate rather than
-- storing a second factor list. A window in w++w is a circular window of w.
def WindowCount (w : Word) (a : ℕ) (z : ℤ) : Prop :=
  ∃ i : ℕ, i+a ≤ w.length ∧ intervalSum (bitAt w) i a=z

theorem cyclic_word_window (w : Word) (i a : ℕ) (hi : i<w.length)
    (ha : a≤w.length) :
    intervalSum (periodicBit w) i a = intervalSum (bitAt (w++w)) i a := by
  apply interval_sum_congr
  intro j hj
  apply periodicBit_double
  omega

theorem word_window_floor_ceil (w : Word) (a : ℕ) (hn : 0<w.length)
    (ha : a≤w.length) :
    let y := (a : ℤ)*(prefixA w w.length : ℤ)
    let q := y/(w.length : ℤ)
    WindowCount (w++w) a q ∧
      (y%(w.length : ℤ)≠0 → WindowCount (w++w) a (q+1)) := by
  have h := cyclic_window_floor_ceil (periodicBit w) w.length a hn
    (periodicBit_return w) (fun j => bitAt_bounds w (j%w.length))
  dsimp only at h ⊢
  rw [periodicBit_total] at h
  constructor
  · obtain ⟨i,hi,hq⟩ := h.1
    refine ⟨i,by simp only [List.length_append]; omega,?_⟩
    rwa [cyclic_word_window w i a hi ha] at hq
  · intro hn'
    obtain ⟨i,hi,hq⟩ := h.2 hn'
    refine ⟨i,by simp only [List.length_append]; omega,?_⟩
    rwa [cyclic_word_window w i a hi ha] at hq

theorem mechanical_actual_window (w : Word) (s : ℤ) (hm : Mechanical w s)
    (i a : ℕ) (h : i+a ≤ w.length) :
    let y := (a : ℤ)*(prefixA w w.length : ℤ)
    let q := y/(w.length : ℤ)
    intervalSum (bitAt w) i a=q ∨
      (y%(w.length : ℤ)≠0 ∧ intervalSum (bitAt w) i a=q+1) := by
  obtain ⟨hn,hs,hs',hp⟩ := hm
  dsimp only
  rw [interval_sum_prefix,hp (i+a) h,hp i (by omega)]
  push_cast
  have he : ((i : ℤ)+(a : ℤ))*(prefixA w w.length : ℤ)+s =
      ((i : ℤ)*(prefixA w w.length : ℤ)+s)+(a : ℤ)*(prefixA w w.length : ℤ) := by ring
  rw [he]
  exact mechanical_window (w.length : ℤ) ((i : ℤ)*(prefixA w w.length : ℤ)+s)
    ((a : ℤ)*(prefixA w w.length : ℤ)) (by omega)

theorem mechanical_counts_in_double (w v : Word) (s : ℤ) (hm : Mechanical w s)
    (hl : w.length=v.length)
    (hc : prefixA w w.length=prefixA v v.length)
    (a : ℕ) (z : ℤ) (hw : WindowCount w a z) :
    WindowCount (v++v) a z := by
  obtain ⟨i,hi,hz⟩ := hw
  have hn : 0<v.length := by have := hm.1; omega
  have ha : a≤v.length := by omega
  have h := mechanical_actual_window w s hm i a hi
  dsimp only at h
  rw [hz,hc,hl] at h
  have hv := word_window_floor_ceil v a hn ha
  dsimp only at hv
  rcases h with he | ⟨hr,he⟩
  · rw [he]
    exact hv.1
  · rw [he]
    exact hv.2 hr

theorem prefixA_total_read (w : Word) :
    (prefixA w w.length : ℤ) = (readCounts w).2 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x
    · rw [read_counts_cons_false]
      change ((0+prefixA w w.length : ℕ) : ℤ) = (readCounts w).2
      simpa using ih
    · rw [read_counts_cons_true]
      change ((1+prefixA w w.length : ℕ) : ℤ) = (readCounts w).2+1
      rw [Nat.cast_add,Nat.cast_one,ih]
      omega

theorem read_counts_length (w : Word) :
    (w.length : ℤ)=(readCounts w).1+(readCounts w).2 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x
    · rw [read_counts_cons_false,List.length_cons,Nat.cast_succ]
      simp only [Prod.fst,Prod.snd]
      omega
    · rw [read_counts_cons_true,List.length_cons,Nat.cast_succ]
      simp only [Prod.fst,Prod.snd]
      omega

theorem g_s_iter_counts (x : Bool) (n : ℕ) :
    readCounts (morphIter [false,false,true] [false,true] n [x]) =
      readCounts (morphIter [false,false,true] [true,false] n [x]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [morphIter,rooted_count_G,rooted_count_S,ih]

theorem g_counts_in_s_double (x : Bool) (n a : ℕ) (z : ℤ)
    (h : WindowCount (morphIter [false,false,true] [false,true] n [x]) a z) :
    WindowCount
      (morphIter [false,false,true] [true,false] n [x]++
        morphIter [false,false,true] [true,false] n [x]) a z := by
  have hc := g_s_iter_counts x n
  apply mechanical_counts_in_double _ _ (intercept x n) (mechanical_iter_G x n) _ _ a z h
  · have hG := read_counts_length (morphIter [false,false,true] [false,true] n [x])
    have hS := read_counts_length (morphIter [false,false,true] [true,false] n [x])
    rw [hc] at hG
    omega
  · have hG := prefixA_total_read (morphIter [false,false,true] [false,true] n [x])
    have hS := prefixA_total_read (morphIter [false,false,true] [true,false] n [x])
    rw [hc] at hG
    omega

theorem interval_sum_embed (pre mid post : Word) (i a : ℕ) (h : i+a ≤ mid.length) :
    intervalSum (bitAt (pre++mid++post)) (pre.length+i) a =
      intervalSum (bitAt mid) i a := by
  have h0 : pre.length+i=i+pre.length := by omega
  rw [h0,← interval_sum_translate (bitAt (pre++mid++post)) i pre.length a]
  apply interval_sum_congr
  intro j hj
  have he : i+j+pre.length = pre.length+(i+j) := by omega
  simp only [List.append_assoc]
  rw [he,bitAt_append_right,bitAt_append_left mid post (i+j) (by omega)]

theorem window_embed (pre mid post : Word) (a : ℕ) (z : ℤ)
    (h : WindowCount mid a z) :
    WindowCount (pre++mid++post) a z := by
  obtain ⟨i,hi,hz⟩ := h
  refine ⟨pre.length+i,by simp only [List.length_append]; omega,?_⟩
  rw [interval_sum_embed pre mid post i a hi,hz]

-- Compare the two prefixes of an equality of concatenated words.
theorem append_prefix_compare (x u v y : Word)
    (h : x++u=v++y) :
    (∃ t : Word, x=v++t ∧ y=t++u) ∨
      (∃ t : Word, v=x++t ∧ u=t++y) := by
  induction x generalizing v with
  | nil =>
    right
    refine ⟨v,by simp,?_⟩
    simpa using h
  | cons a xs ih =>
    cases v with
    | nil =>
      left
      refine ⟨a::xs,by simp,?_⟩
      simpa using h.symm
    | cons b vs =>
      have hh : a=b ∧ xs++u=vs++y := by simpa using h
      obtain ⟨rfl,hh⟩ := hh
      rcases ih vs hh with ⟨t,h1,h2⟩ | ⟨t,h1,h2⟩
      · exact Or.inl ⟨t,by simp [h1],h2⟩
      · exact Or.inr ⟨t,by simp [h1],h2⟩

def Rotation (x y : Word) : Prop :=
  ∃ u v : Word, x=u++v ∧ y=v++u

theorem conjugacy_rotation (x y u : Word) (h : x++u=u++y) :
    Rotation x y := by
  by_cases hx : x=[]
  · subst x
    have hh := congrArg List.length h
    simp only [List.length_append,List.length_nil,zero_add] at hh
    cases y with
    | nil => exact ⟨[],[],rfl,rfl⟩
    | cons b ys => simp at hh
  · rcases append_prefix_compare x u u y h with ⟨t,h1,h2⟩ | ⟨t,h1,h2⟩
    · exact ⟨u,t,h1,h2⟩
    · have hlen : 0<x.length := by
        cases x with
        | nil => contradiction
        | cons a xs => simp
      have h' : x++t=t++y := h1.symm.trans h2
      have hlt : t.length<u.length := by
        rw [h1,List.length_append]
        omega
      exact conjugacy_rotation x y t h'
termination_by u.length
decreasing_by exact hlt

theorem rotation_window_double (x y : Word) (a : ℕ) (z : ℤ)
    (hr : Rotation x y) (hx : WindowCount x a z) :
    WindowCount (y++y) a z := by
  obtain ⟨u,v,rfl,rfl⟩ := hr
  have h := window_embed v (u++v) u a z hx
  simpa only [List.append_assoc] using h

theorem morphIter_append (u v w x : Word) (n : ℕ) :
    morphIter u v n (w++x)=morphIter u v n w++morphIter u v n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [morphIter,ih,morph_append]

theorem morphIter_add (u v w : Word) (n k : ℕ) :
    morphIter u v n (morphIter u v k w)=morphIter u v (n+k) w := by
  induction n with
  | zero => simp [morphIter]
  | succ n ih => simp only [Nat.succ_add,morphIter,ih]

def FamilyCount (u v : Word) (a : ℕ) (z : ℤ) : Prop :=
  ∃ n : ℕ, WindowCount (morphIter u v n [false]) a z

def LegalBB (u v : Word) : Prop :=
  ∃ k : ℕ, ∃ pre post : Word, morphIter u v k [false]=pre++[false,false]++post

theorem family_double (u v : Word) (n a : ℕ) (z : ℤ) (hb : LegalBB u v)
    (hw : WindowCount (morphIter u v n [false]++morphIter u v n [false]) a z) :
    FamilyCount u v a z := by
  obtain ⟨k,pre,post,hk⟩ := hb
  refine ⟨n+k,?_⟩
  rw [← morphIter_add,hk]
  change WindowCount (morphIter u v n (pre++([false]++[false])++post)) a z
  simp only [morphIter_append]
  simpa only [List.append_assoc] using window_embed
    (morphIter u v n pre) (morphIter u v n [false]++morphIter u v n [false])
    (morphIter u v n post) a z hw

theorem conjugate_family (c : Bool) (u v : Word) (a : ℕ) (z : ℤ)
    (hb : LegalBB (u++[c]) (v++[c]))
    (h : FamilyCount (c::u) (c::v) a z) :
    FamilyCount (u++[c]) (v++[c]) a z := by
  obtain ⟨n,hx⟩ := h
  apply family_double _ _ n a z hb
  apply rotation_window_double _ _ a z _ hx
  exact conjugacy_rotation _ _ _ (iter_conjugacy c u v n [false])

theorem conjugate_family_back (c : Bool) (u v : Word) (a : ℕ) (z : ℤ)
    (hb : LegalBB (c::u) (c::v))
    (h : FamilyCount (u++[c]) (v++[c]) a z) :
    FamilyCount (c::u) (c::v) a z := by
  obtain ⟨n,hx⟩ := h
  apply family_double _ _ n a z hb
  apply rotation_window_double _ _ a z _ hx
  obtain ⟨l,r,hl,hr⟩ := conjugacy_rotation _ _ _ (iter_conjugacy c u v n [false])
  exact ⟨r,l,hr,hl⟩

-- A factor as an actual list decomposition; its count agrees with the
-- interval counter above. This also yields the reversal without any fit.
theorem window_factor (w : Word) (a : ℕ) (z : ℤ)
    (h : WindowCount w a z) :
    ∃ pre mid post : Word, w=pre++mid++post ∧ mid.length=a ∧
      (prefixA mid mid.length : ℤ)=z := by
  obtain ⟨i,hi,hz⟩ := h
  let pre := w.take i
  let mid := (w.drop i).take a
  let post := (w.drop i).drop a
  have hpre : pre.length=i := by
    simp [pre,Nat.min_eq_left (by omega : i≤w.length)]
  have hmid : mid.length=a := by
    have hh : a≤w.length-i := by omega
    simp [mid,List.length_drop,Nat.min_eq_left hh]
  have hw : w=pre++mid++post := by
    simp [pre,mid,post,List.append_assoc,List.take_append_drop]
  refine ⟨pre,mid,post,hw,hmid,?_⟩
  have hh := interval_sum_embed pre mid post 0 a (by omega)
  rw [← hw,hpre,add_zero,hz,interval_sum_prefix,zero_add,prefixA_zero] at hh
  simp only [Nat.cast_zero,sub_zero] at hh
  rw [hmid]
  exact hh.symm

theorem prefixA_total_reverse (w : Word) :
    (prefixA w.reverse w.reverse.length : ℤ)=(prefixA w w.length : ℤ) := by
  rw [prefixA_total_read,prefixA_total_read]
  simp [readCounts]

theorem window_reverse (w : Word) (a : ℕ) (z : ℤ) (h : WindowCount w a z) :
    WindowCount w.reverse a z := by
  obtain ⟨pre,mid,post,hw,hm,hz⟩ := window_factor w a z h
  have hr : mid.reverse.length=a := by simpa using hm
  have hmid : WindowCount mid.reverse a z := by
    refine ⟨0,by omega,?_⟩
    rw [interval_sum_prefix,zero_add,prefixA_zero]
    simp only [Nat.cast_zero,sub_zero]
    rw [← hr,prefixA_total_reverse,hz]
  have hh := window_embed post.reverse mid.reverse pre.reverse a z hmid
  rw [hw]
  simpa only [List.reverse_append,List.append_assoc] using hh

theorem family_reverse (u v : Word) (a : ℕ) (z : ℤ)
    (h : FamilyCount u v a z) : FamilyCount u.reverse v.reverse a z := by
  obtain ⟨n,hw⟩ := h
  have hr := window_reverse _ a z hw
  rw [iter_reverse] at hr
  exact ⟨n,by simpa using hr⟩

-- The witnesses for bb are finite and are checked by ordinary Lean reduction.
theorem bb_G : LegalBB [false,false,true] [false,true] := by
  exact ⟨2,[false,true],[true],by decide⟩

theorem bb_S : LegalBB [false,false,true] [true,false] := by
  exact ⟨2,[],[true,true,false],by decide⟩

theorem bb_abb_ab : LegalBB [true,false,false] [true,false] := by
  exact ⟨2,[true],[true,false],by decide⟩

theorem bb_bab_ba : LegalBB [false,true,false] [false,true] := by
  exact ⟨3,[false,true,false,true],[true,false,true,false,false,true],by decide⟩

theorem g_family_in_s (a : ℕ) (z : ℤ)
    (h : FamilyCount [false,false,true] [false,true] a z) :
    FamilyCount [false,false,true] [true,false] a z := by
  obtain ⟨n,hw⟩ := h
  exact family_double _ _ n a z bb_S (g_counts_in_s_double false n a z hw)

-- The six word orderings from the original update, with no free choice.
def SixFamily (a : ℕ) (z : ℤ) : Prop :=
  FamilyCount [true,false,false] [true,false] a z ∨
  FamilyCount [true,false,false] [false,true] a z ∨
  FamilyCount [false,true,false] [true,false] a z ∨
  FamilyCount [false,true,false] [false,true] a z ∨
  FamilyCount [false,false,true] [true,false] a z ∨
  FamilyCount [false,false,true] [false,true] a z

theorem six_family_eq_s (a : ℕ) (z : ℤ) :
    SixFamily a z ↔ FamilyCount [false,false,true] [true,false] a z := by
  constructor
  · intro h
    rcases h with h | h | h | h | h | h
    · exact g_family_in_s a z (conjugate_family true [false,false] [false] a z bb_G h)
    · exact family_reverse _ _ a z h
    · exact g_family_in_s a z (conjugate_family_back false [false,true] [true] a z bb_G h)
    · have h1 := conjugate_family false [true,false] [true] a z bb_abb_ab h
      exact g_family_in_s a z (conjugate_family true [false,false] [false] a z bb_G h1)
    · exact h
    · exact g_family_in_s a z h
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

end UDG.Matter.M03
