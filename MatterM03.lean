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

end UDG.Matter.M03
