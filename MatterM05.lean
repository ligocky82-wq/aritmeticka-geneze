import MatterM03
import AritmetickaGeneze.Book

/-!
M05: the Gram self-overlap of a monotone isobaric phase displacement.
The zero is an exact geometric first-traversal criterion. It is not
an imposed bound on the number of nucleons or an energy calibration.
-/
namespace UDG.Matter.M05
attribute [-instance] Int.instNormedCommRing

-- Pair the two oriented walls of each plane from the original Root matrix.
def wall0 (i : Fin 3) : Fin 6 := ⟨2*i.val, by have h := i.isLt; omega⟩
def wall1 (i : Fin 3) : Fin 6 := ⟨2*i.val+1, by have h := i.isLt; omega⟩
def pairedGram (i j : Fin 3) : ℤ :=
  TASA.gram6 (wall0 i) (wall0 j) + TASA.gram6 (wall0 i) (wall1 j) +
  TASA.gram6 (wall1 i) (wall0 j) + TASA.gram6 (wall1 i) (wall1 j)

def diag : ℤ := pairedGram 0 0
def off : ℤ := pairedGram 0 1
def gap : ℤ := diag-off

theorem paired_gram_all : ∀ i j : Fin 3,
    pairedGram i j = if i=j then 18432 else 10240 := by decide
theorem diag_value : diag=18432 := by decide
theorem off_value : off=10240 := by decide
theorem gap_value : gap=8192 := by decide

def planeForm (x y z : ℤ) : ℤ :=
  diag*(x*x+y*y+z*z)+2*off*(x*y+y*z+z*x)

theorem plane_form_split (x y z : ℤ) :
    planeForm x y z = off*(x+y+z)^2+gap*(x*x+y*y+z*z) := by
  unfold planeForm gap
  ring

-- The old canonical occupation, up to a fixed permutation of planes.
-- s is the start of the walk, t its nonnegative length.
def visits (s t i : ℤ) : ℤ := (s+t+i)/3-(s+i)/3

theorem visit_sum (s t : ℤ) :
    visits s t 0+visits s t 1+visits s t 2=t := by
  unfold visits
  omega

theorem visit_nonneg (s t i : ℤ) (ht : 0≤t) : 0≤visits s t i := by
  unfold visits
  omega

theorem visit_at_most_one (s t : ℤ) :
    (visits s t 0≤1 ∧ visits s t 1≤1 ∧ visits s t 2≤1) ↔ t≤3 := by
  unfold visits
  omega

theorem visit_next_pass (s t i : ℤ) :
    visits s (t+3) i=visits s t i+1 := by
  unfold visits
  omega

-- Subtract the collective mode and the sum of individual self-terms.
-- What remains is twice the Gram gap times the number of repeated
-- unordered visits to the same plane.
def overlap (x y z : ℤ) : ℤ :=
  planeForm x y z-off*(x+y+z)^2-gap*(x+y+z)

theorem overlap_split (x y z : ℤ) :
    overlap x y z=8192*(x*(x-1)+y*(y-1)+z*(z-1)) := by
  rw [overlap,plane_form_split,gap_value]
  ring

theorem self_nonneg (x : ℤ) (hx : 0≤x) : 0≤x*(x-1) := by
  by_cases h : x=0
  · simp [h]
  · exact mul_nonneg hx (by omega)

theorem self_zero (x : ℤ) (hx : 0≤x) : x*(x-1)=0 ↔ x≤1 := by
  rw [mul_eq_zero]
  omega

theorem overlap_nonneg (x y z : ℤ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0≤overlap x y z := by
  rw [overlap_split]
  have h1 := self_nonneg x hx
  have h2 := self_nonneg y hy
  have h3 := self_nonneg z hz
  omega

theorem overlap_zero (x y z : ℤ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    overlap x y z=0 ↔ x≤1 ∧ y≤1 ∧ z≤1 := by
  rw [overlap_split, ← self_zero x hx, ← self_zero y hy, ← self_zero z hz]
  have h1 := self_nonneg x hx
  have h2 := self_nonneg y hy
  have h3 := self_nonneg z hz
  omega

def walkOverlap (s t : ℤ) : ℤ :=
  overlap (visits s t 0) (visits s t 1) (visits s t 2)

theorem walk_overlap_zero (s t : ℤ) (ht : 0≤t) :
    walkOverlap s t=0 ↔ t≤3 := by
  unfold walkOverlap
  rw [overlap_zero _ _ _ (visit_nonneg s t 0 ht) (visit_nonneg s t 1 ht)
    (visit_nonneg s t 2 ht)]
  exact visit_at_most_one s t

theorem walk_overlap_strict (s t : ℤ) (ht : 3<t) : 0<walkOverlap s t := by
  have h := overlap_nonneg (visits s t 0) (visits s t 1) (visits s t 2)
    (visit_nonneg s t 0 (by omega)) (visit_nonneg s t 1 (by omega))
    (visit_nonneg s t 2 (by omega))
  change 0≤walkOverlap s t at h
  have hn : walkOverlap s t≠0 := by
    intro he
    have := (walk_overlap_zero s t (by omega)).mp he
    omega
  omega

theorem walk_overlap_cycle (s t : ℤ) :
    walkOverlap s (t+3)-walkOverlap s t=16384*t := by
  simp only [walkOverlap,visit_next_pass,overlap_split]
  have h := visit_sum s t
  calc
    _ = 16384*(visits s t 0+visits s t 1+visits s t 2) := by ring
    _ = _ := by rw [h]

-- Both directions use the same magnitude of visits (backward starts at s+d).
def signedOverlap (s d : ℤ) : ℤ :=
  if 0≤d then walkOverlap s d else walkOverlap (s+d) (-d)

theorem signed_overlap_zero (s d : ℤ) :
    signedOverlap s d=0 ↔ -3≤d ∧ d≤3 := by
  unfold signedOverlap
  split
  · rename_i h
    rw [walk_overlap_zero s d h]
    omega
  · rename_i h
    rw [walk_overlap_zero (s+d) (-d) (by omega)]
    omega

theorem same_first_traversal (s d : ℤ) :
    signedOverlap s d=0 ↔ UDG.Matter.M03.oneTraversal s d := by
  rw [signed_overlap_zero,UDG.Matter.M03.one_traversal_iff]

-- Re-derive the integer action of the *same* Book operator from its
-- explicit finite matrix, in the local instance environment. This avoids
-- importing a previously elaborated generic proof into the native closure.
theorem dphase_action_native (a b c : ℤ) :
    UDG.Chapter06.Dphase.mulVec ![a,b,c] = ![-b+c,a-c,-a+b] := by
  rw [UDG.Chapter06.Dphase_matches_geometry, UDG.Chapter05.Dgeom_explicit]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

-- Dphase sees the relative mode and annihilates each completed uniform
-- cycle. The Gram overlap distinguishes cycles that Dphase alone cannot.
theorem dphase_cycle (s t : ℤ) :
    UDG.Chapter06.Dphase.mulVec ![visits s (t+3) 0,visits s (t+3) 1,visits s (t+3) 2] =
    UDG.Chapter06.Dphase.mulVec ![visits s t 0,visits s t 1,visits s t 2] := by
  rw [dphase_action_native,dphase_action_native]
  simp only [visit_next_pass]
  have h0 : -(visits s t 1+1)+(visits s t 2+1) =
      -visits s t 1+visits s t 2 := by omega
  have h1 : visits s t 0+1-(visits s t 2+1) =
      visits s t 0-visits s t 2 := by omega
  have h2 : -(visits s t 0+1)+(visits s t 1+1) =
      -visits s t 0+visits s t 1 := by omega
  rw [h0,h1,h2]

-- Polarized displacement norm of the historical mass diagnostic:
-- three lifts of each species' plane form plus its existing 96 cross-term.
def massDisplacement (x y z : ℤ) : ℤ :=
  3*(planeForm x y z + planeForm (-x) (-y) (-z))+
  96*(x+y+z)^2

theorem mass_displacement_split (x y z : ℤ) :
    massDisplacement x y z =
      61536*(x+y+z)^2+49152*(x+y+z)+6*overlap x y z := by
  simp only [massDisplacement,overlap,plane_form_split,off_value,gap_value]
  ring

theorem first_pass_mass_form (s t : ℤ) (ht : 0≤t) :
    massDisplacement (visits s t 0) (visits s t 1) (visits s t 2) =
      61536*t^2+49152*t ↔ t≤3 := by
  rw [mass_displacement_split,visit_sum]
  change 61536*t^2+49152*t+6*walkOverlap s t=61536*t^2+49152*t ↔ t≤3
  rw [← walk_overlap_zero s t ht]
  omega

-- For the rooted center this selects exactly the existing R-strip,
-- without selecting a numerical radius separately.
theorem rooted_overlap_strip (z a : ℤ) :
    signedOverlap (UDG.Matter.M03.rootedCenter a)
      (z-UDG.Matter.M03.rootedCenter a)=0 ↔
      -19≤5*z-2*a ∧ 5*z-2*a≤15 := by
  rw [same_first_traversal]
  exact UDG.Matter.M03.one_traversal_strip z a


-- Polarization at the actual source state, not just its displacement.
def planeBilinear (x y z u v w : ℤ) : ℤ :=
  diag*(x*u+y*v+z*w)+off*(x*v+x*w+y*u+y*w+z*u+z*v)

def gramState (p0 p1 p2 n0 n1 n2 : ℤ) : ℤ :=
  3*(planeForm p0 p1 p2+planeForm n0 n1 n2)+
  96*((p0+p1+p2)^2+(n0+n1+n2)^2+(p0+p1+p2)*(n0+n1+n2))

-- One signed transfer from N to P. The cross-term can compensate J.
theorem gram_state_change (p0 p1 p2 n0 n1 n2 x y z : ℤ) :
    gramState (p0+x) (p1+y) (p2+z) (n0-x) (n1-y) (n2-z)-
      gramState p0 p1 p2 n0 n1 n2 =
      massDisplacement x y z+
      6*planeBilinear (p0-n0) (p1-n1) (p2-n2) x y z+
      96*((p0+p1+p2)-(n0+n1+n2))*(x+y+z) := by
  unfold gramState massDisplacement planeBilinear planeForm
  ring

theorem gram_whole_cycle_change (p0 p1 p2 n0 n1 n2 k : ℤ) :
    gramState (p0+k) (p1+k) (p2+k) (n0-k) (n1-k) (n2-k)-
      gramState p0 p1 p2 n0 n1 n2 =
      77920*(3*k)*((3*k)+(p0+p1+p2)-(n0+n1+n2)) := by
  rw [gram_state_change]
  simp only [massDisplacement,planeBilinear,planeForm,diag_value,off_value]
  ring

-- Compact diagnostic already obtained in the previous revision.
def phaseResidue (k : ℤ) : ℤ := (k%3)*(3-k%3)
def compactMass (z a : ℤ) : ℤ :=
  19528*a^2+19480*(a-2*z)^2+8192*(phaseResidue z+phaseResidue (a-z))

theorem compact_mass_change (z a d : ℤ) :
    compactMass (z+d) a-compactMass z a =
    77920*d*(d-(a-2*z))+
    8192*(phaseResidue (z+d)+phaseResidue (a-(z+d))-
          phaseResidue z-phaseResidue (a-z)) := by
  unfold compactMass
  ring


-- Retain the orientation differences discarded by pairing the two walls.
def oddGram (i j : Fin 3) : ℤ :=
  TASA.gram6 (wall0 i) (wall0 j) - TASA.gram6 (wall0 i) (wall1 j) -
  TASA.gram6 (wall1 i) (wall0 j) + TASA.gram6 (wall1 i) (wall1 j)

def mixedGram (i j : Fin 3) : ℤ :=
  TASA.gram6 (wall0 i) (wall0 j) - TASA.gram6 (wall0 i) (wall1 j) +
  TASA.gram6 (wall1 i) (wall0 j) - TASA.gram6 (wall1 i) (wall1 j)

theorem odd_gram_all : ∀ i j : Fin 3,
    oddGram i j = if i=j then 1152 else -320 := by decide

-- Exact original difference operator, not a separately fitted matrix.
theorem mixed_gram_Dphase : ∀ i j : Fin 3,
    mixedGram i j = 768 * UDG.Chapter06.Dphase i j := by decide

-- Integer pair polarization; applying this to all nine plane pairs gives
-- the full six-orientation decomposition without introducing halves.
theorem orientation_pair_polarization (a b c e p n p' n' : ℤ) :
    4*(p*p'*a+p*n'*b+n*p'*c+n*n'*e) =
      (p+n)*(p'+n')*(a+b+c+e)+
      (p-n)*(p'-n')*(a-b-c+e)+
      (p+n)*(p'-n')*(a-b+c-e)+
      (p-n)*(p'+n')*(a+b-c-e) := by
  ring


-- Diagnostic lift of the old beta-III filling order xy,zx,yz by the
-- actual Pell polarity. A choice of the initial oriented wall is retained.
theorem clock_root_sign (n : ℕ) :
    TASA.GenezeII.Polarization.norm n = if n%2=0 then 1 else -1 := by
  by_cases h : n%2=0
  · rw [if_pos h]
    have hn : n=2*(n/2) := by omega
    exact (congrArg TASA.GenezeII.Polarization.norm hn).trans
      (TASA.GenezeII.Polarization.norm_even (n/2))
  · rw [if_neg h]
    have hn : n=2*(n/2)+1 := by omega
    exact (congrArg TASA.GenezeII.Polarization.norm hn).trans
      (TASA.GenezeII.Polarization.norm_odd (n/2))

def clockPlane (n : ℕ) : Fin 3 :=
  if n%3=0 then 0 else if n%3=1 then 2 else 1

def clockWall (n : ℕ) : Fin 6 :=
  ⟨2*(clockPlane n).val+n%2, by have h := (clockPlane n).isLt; omega⟩

theorem clock_wall_return (n : ℕ) : clockWall (n+6)=clockWall n := by
  have h3 : (n+6)%3=n%3 := by omega
  have h2 : (n+6)%2=n%2 := by omega
  apply Fin.ext
  change 2*(clockPlane (n+6)).val+(n+6)%2 = 2*(clockPlane n).val+n%2
  simp only [clockPlane,h3,h2]

theorem clock_wall_polarity (n : ℕ) :
    TASA.GenezeII.Polarization.norm n =
      if (clockWall n).val%2=0 then 1 else -1 := by
  have h : (clockWall n).val%2=n%2 := by
    change (2*(clockPlane n).val+n%2)%2=n%2
    omega
  rw [h,clock_root_sign]

def clockBump (s l : ℕ) : ℤ :=
  if s%2=1 ∧ (l%6=2 ∨ l%6=4) then 1 else 0

def clockTail (s r : Fin 6) : ℤ :=
  (List.range r.val).foldl (fun total i =>
    (List.range r.val).foldl (fun acc j =>
      acc+TASA.gram6 (clockWall (s.val+i)) (clockWall (s.val+j))) total) 0

def clockTailBase (r : Fin 6) : ℤ := ![0,4896,14304,30208,53216,82720] r

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem clock_tail_energy : ∀ s r : Fin 6,
    clockTail s r = clockTailBase r+1536*clockBump s.val r.val := by decide

-- A complete six-tick block occupies each wall once. The compact norm
-- uses the original row sum of G6 and the finitely checked tail.
def clockBlockBase (l : ℕ) : ℤ :=
  116736*((l/6 : ℕ) : ℤ)^2+38912*((l/6 : ℕ) : ℤ)*((l%6 : ℕ) : ℤ)+
    clockTailBase ⟨l%6, Nat.mod_lt _ (by decide)⟩

def clockBlockNorm (s l : ℕ) : ℤ :=
  clockBlockBase l+1536*clockBump s l

-- Single pooled lane of the older two-shift diagnostic, with one
-- orientation selected on each visit (not the paired-wall norm).
def clockState (z n : ℕ) : ℤ :=
  3*(clockBlockNorm 0 z+clockBlockNorm z n)+
    24*((z : ℤ)^2+(n : ℤ)^2+(z : ℤ)*(n : ℤ))

theorem clock_zero_bump (l : ℕ) : clockBump 0 l=0 := by simp [clockBump]

theorem clock_mirror_delta (z n : ℕ) :
    clockState z n-clockState n z=4608*(clockBump z n-clockBump n z) := by
  simp only [clockState,clockBlockNorm,clock_zero_bump]
  ring

theorem clock_bump_values (s l : ℕ) : clockBump s l=0 ∨ clockBump s l=1 := by
  unfold clockBump
  split <;> simp

theorem clock_mirror_values (z n : ℕ) :
    clockState z n-clockState n z = -4608 ∨
    clockState z n-clockState n z = 0 ∨
    clockState z n-clockState n z = 4608 := by
  rw [clock_mirror_delta]
  have h1 := clock_bump_values z n
  have h2 := clock_bump_values n z
  omega

theorem clock_mirror_even (z n : ℕ) (h : (z+n)%2=0) :
    clockState z n=clockState n z := by
  have h1 : ¬ (z%2=1 ∧ (n%6=2 ∨ n%6=4)) := by omega
  have h2 : ¬ (n%2=1 ∧ (z%6=2 ∨ z%6=4)) := by omega
  have he := clock_mirror_delta z n
  simp [clockBump,h1,h2] at he
  omega

-- Keeping the four time lanes separately makes the three orientations
-- in each lane equiangular in the Gram readout (same off-diagonal).
theorem clock_lane_gram : ∀ l : Fin 4, ∀ i j : Fin 3,
    TASA.gram6 (clockWall (l.val+4*i.val)) (clockWall (l.val+4*j.val)) =
      if i=j then 4896 else 2480 := by decide

end UDG.Matter.M05
