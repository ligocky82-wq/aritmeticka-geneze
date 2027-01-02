import MatterM05

/-!
M06. Exact integer channel and extinction identities.
The FCC and diamond inputs are the specified conventional translation
bases. Their factors are read by the same four-slot operator as M00.
No matter catalogue or physical parameter enters this module.
-/
namespace UDG.Matter.M06
attribute [-instance] Int.instNormedCommRing

open UDG.Matter
open UDG.Matter.M05

-- The historical 12 coordinates: plane j % 3, slot j % 4.
theorem clock_address_bijection :
    ∀ i : Fin 3, ∀ s : Fin 4, ∃! j : Fin 12,
      j.val%3=i.val ∧ j.val%4=s.val := by
  have hex : ∀ i : Fin 3, ∀ s : Fin 4, ∃ j : Fin 12,
      j.val%3=i.val ∧ j.val%4=s.val := by decide
  have hinj : ∀ j k : Fin 12, j.val%3=k.val%3 → j.val%4=k.val%4 → j=k := by decide
  intro i s
  obtain ⟨j,hj⟩ := hex i s
  exact ⟨j,hj,fun k hk => hinj k j (hk.1.trans hj.1.symm) (hk.2.trans hj.2.symm)⟩

def clockVector (p n : Fin 3 → ℤ) : Fin 12 → ℤ :=
  ![p 0,n 1,p 2,n 0,p 1,n 2,p 0,n 1,p 2,n 0,p 1,n 2]

theorem clock_slot (p n : Fin 3 → ℤ) (j : Fin 12) :
    clockVector p n j =
      if j.val%2=0 then p ⟨j.val%3,by omega⟩ else n ⟨j.val%3,by omega⟩ := by
  fin_cases j <;> rfl

-- The original F is reused, and B is just its alternating sign read.
def signedFactor : Matrix (Fin 3) (Fin 12) ℤ :=
  fun i j => UDG.Chapter06.F i j * (if j.val%2=0 then 1 else -1)

theorem factor_clock (p n : Fin 3 → ℤ) :
    UDG.Chapter06.F.mulVec (clockVector p n) = fun i => 2*(p i+n i) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,UDG.Chapter06.F,clockVector,Fin.sum_univ_succ] <;> ring

theorem signed_factor_clock (p n : Fin 3 → ℤ) :
    signedFactor.mulVec (clockVector p n) = fun i => 2*(p i-n i) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,signedFactor,UDG.Chapter06.F,clockVector,Fin.sum_univ_succ] <;> ring

theorem clock_read_four (p n : Fin 3 → ℤ) (i : Fin 3) :
    TASA.GenezeII.Phase.readFour (p i,n i,p i,n i) =
      (UDG.Chapter06.F.mulVec (clockVector p n) i,
       signedFactor.mulVec (clockVector p n) i,0,0) := by
  rw [factor_clock,signed_factor_clock,repeated_four_read]

-- Original cyclic difference operator and its norm, not a new matrix.
def relativeNorm (a b c : ℤ) : ℤ := (-b+c)^2+(a-c)^2+(-a+b)^2

theorem relative_norm_read (a b c : ℤ) :
    relativeNorm a b c =
      (UDG.Chapter06.Dphase.mulVec ![a,b,c] 0)^2+
      (UDG.Chapter06.Dphase.mulVec ![a,b,c] 1)^2+
      (UDG.Chapter06.Dphase.mulVec ![a,b,c] 2)^2 := by
  rw [dphase_action_native]
  rfl

theorem relative_norm_zero (a b c : ℤ) :
    relativeNorm a b c=0 ↔ a=b ∧ b=c := by
  constructor
  · intro h
    have ha := sq_nonneg (-b+c)
    have hb := sq_nonneg (a-c)
    have hc := sq_nonneg (-a+b)
    unfold relativeNorm at h
    have h1 : (-b+c)^2=0 := by omega
    have h2 : (a-c)^2=0 := by omega
    have e1 : (-b+c)*(-b+c)=0 := by simpa only [pow_two] using h1
    have e2 : (a-c)*(a-c)=0 := by simpa only [pow_two] using h2
    have z1 := mul_eq_zero.mp e1
    have z2 := mul_eq_zero.mp e2
    omega
  · rintro ⟨rfl,rfl⟩
    simp [relativeNorm]

theorem dphase_kernel_native (a b c : ℤ) :
    UDG.Chapter06.Dphase.mulVec ![a,b,c]=0 ↔ a=b ∧ b=c := by
  rw [dphase_action_native]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    omega
  · rintro ⟨rfl,rfl⟩
    ext i
    fin_cases i <;> simp

theorem relative_norm_translate (a b c t : ℤ) :
    relativeNorm (a+t) (b+t) (c+t)=relativeNorm a b c := by
  unfold relativeNorm
  ring

theorem difference_translate (a b c t : ℤ) :
    UDG.Chapter06.Dphase.mulVec ![a+t,b+t,c+t] =
      UDG.Chapter06.Dphase.mulVec ![a,b,c] := by
  rw [dphase_action_native,dphase_action_native]
  ext i
  fin_cases i <;> simp <;> ring

-- The historical plane order (2,0,1) of the native visit counter.
def occupation (k : ℤ) : Fin 3 → ℤ := ![visits 0 k 2,visits 0 k 0,visits 0 k 1]
def proton (v : Address) : Fin 3 → ℤ := occupation v.1
def neutron (v : Address) : Fin 3 → ℤ := fun i => occupation (A v) i-proton v i
def U (v : Address) : Fin 3 → ℤ := fun i => proton v i+neutron v i
def V (v : Address) : Fin 3 → ℤ := fun i => proton v i-neutron v i

theorem occupation_sum (k : ℤ) :
    occupation k 0+occupation k 1+occupation k 2=k := by
  have h := visit_sum 0 k
  simp [occupation]
  omega

theorem occupation_return (k t : ℤ) (i : Fin 3) :
    occupation (k+3*t) i=occupation k i+t := by
  fin_cases i <;> simp [occupation,visits] <;> omega

theorem sum_U (v : Address) : U v 0+U v 1+U v 2=A v := by
  have h := occupation_sum (A v)
  simp only [U,neutron,proton]
  omega

theorem sum_V (v : Address) : V v 0+V v 1+V v 2= -D v := by
  have h1 := occupation_sum v.1
  have h2 := occupation_sum (A v)
  simp only [V,neutron,proton]
  unfold A D at *
  omega

theorem occupied_collective_read (v : Address) (h : 0<A v) :
    0 < (UDG.Chapter06.F.mulVec (clockVector (proton v) (neutron v)) 0)+
      (UDG.Chapter06.F.mulVec (clockVector (proton v) (neutron v)) 1)+
      (UDG.Chapter06.F.mulVec (clockVector (proton v) (neutron v)) 2) := by
  rw [factor_clock]
  have hs := sum_U v
  simp only [U] at hs
  change 0<2*(proton v 0+neutron v 0)+2*(proton v 1+neutron v 1)+
    2*(proton v 2+neutron v 2)
  omega

theorem advance_occupation (v : Address) (t : ℤ) (i : Fin 3) :
    proton (advance v t) i=proton v i+2*t ∧
    neutron (advance v t) i=neutron v i+3*t := by
  have ha := (inter_isobar_transport v t).1
  have hz : (advance v t).1=v.1+3*(2*t) := by
    simp only [advance,seed_p,seed_q]
    omega
  have ha' : A (advance v t)=A v+3*(5*t) := by omega
  constructor
  · simp only [proton,hz,occupation_return]
  · simp only [proton,neutron,hz,ha',occupation_return]
    omega

theorem advance_modes (v : Address) (t : ℤ) (i : Fin 3) :
    U (advance v t) i=U v i+5*t ∧ V (advance v t) i=V v i-t := by
  have ⟨hp,hn⟩ := advance_occupation v t i
  simp only [U,V,hp,hn]
  omega

theorem advance_relative_reads (v : Address) (t : ℤ) :
    UDG.Chapter06.Dphase.mulVec ![U (advance v t) 0,U (advance v t) 1,U (advance v t) 2] =
      UDG.Chapter06.Dphase.mulVec ![U v 0,U v 1,U v 2] ∧
    UDG.Chapter06.Dphase.mulVec ![V (advance v t) 0,V (advance v t) 1,V (advance v t) 2] =
      UDG.Chapter06.Dphase.mulVec ![V v 0,V v 1,V v 2] := by
  have hu (i : Fin 3) := (advance_modes v t i).1
  have hv (i : Fin 3) : V (advance v t) i=V v i+(-t) := by
    have h := (advance_modes v t i).2
    omega
  simp [hu,hv,difference_translate]

-- Spectral form of the existing Gram diagnostic for arbitrary plane vectors.
-- The 96 cross-term is inherited from M05, not fitted here.
theorem spectral_gram_split (p0 p1 p2 n0 n1 n2 : ℤ) :
    3*(planeForm p0 p1 p2+planeForm n0 n1 n2)+
      96*((p0+p1+p2)^2+(n0+n1+n2)^2+(p0+p1+p2)*(n0+n1+n2)) =
    19528*(p0+p1+p2+n0+n1+n2)^2+
      19480*(n0+n1+n2-(p0+p1+p2))^2+
      4096*(relativeNorm (p0+n0) (p1+n1) (p2+n2)+
        relativeNorm (p0-n0) (p1-n1) (p2-n2)) := by
  simp only [plane_form_split,off_value,gap_value,relativeNorm]
  ring

-- Integer parity phase, matching the root polarity on natural ticks.
def sign2 (k : ℤ) : ℤ := if k%2=0 then 1 else -1

theorem sign_root (n : ℕ) :
    sign2 (n : ℤ)=TASA.GenezeII.Polarization.norm n := by
  rw [clock_root_sign]
  unfold sign2
  split_ifs <;> omega

-- Conventional FCC input: (0,0,0),(1/2,1/2,0),
-- (1/2,0,1/2),(0,1/2,1/2). The first readFour channel sums them.
def fccSlots (h k l : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (1,sign2 (h+k),sign2 (h+l),sign2 (k+l))
def fccAmplitude (h k l : ℤ) : ℤ :=
  (TASA.GenezeII.Phase.readFour (fccSlots h k l)).1
def sameParity (h k l : ℤ) : Prop := h%2=k%2 ∧ k%2=l%2
instance (h k l : ℤ) : Decidable (sameParity h k l) :=
  inferInstanceAs (Decidable (h%2=k%2 ∧ k%2=l%2))

theorem fcc_formula (h k l : ℤ) :
    fccAmplitude h k l=1+sign2 (h+k)+sign2 (h+l)+sign2 (k+l) := by
  rfl

theorem fcc_amplitude (h k l : ℤ) :
    fccAmplitude h k l=if sameParity h k l then 4 else 0 := by
  rw [fcc_formula]
  unfold sameParity sign2
  split_ifs <;> omega

def fccIntensity (h k l : ℤ) : ℤ := (fccAmplitude h k l)^2

theorem fcc_allowed (h k l : ℤ) :
    fccIntensity h k l≠0 ↔ sameParity h k l := by
  rw [fccIntensity,fcc_amplitude]
  split_ifs <;> simp_all

theorem fcc_extinction (h k l : ℤ) :
    fccIntensity h k l=0 ↔ ¬sameParity h k l := by
  rw [fccIntensity,fcc_amplitude]
  split_ifs <;> simp_all

-- Conventional diamond input: add the second equal scatterer at
-- (1/4,1/4,1/4). One unit at slot 0 plus one at slot (h+k+l)%4.
-- The quadrature channels are the integer pair of its Fourier amplitude.
def diamondSlots (s : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (1+(if s%4=0 then 1 else 0), if s%4=1 then 1 else 0,
    if s%4=2 then 1 else 0, if s%4=3 then 1 else 0)

def diamondPair (s : ℤ) : ℤ × ℤ :=
  (TASA.GenezeII.Phase.readFour (diamondSlots s)).2.2

def diamondBasisNorm (s : ℤ) : ℤ :=
  (diamondPair s).1^2+(diamondPair s).2^2

theorem diamond_pair_table (s : ℤ) :
    diamondPair s =
    if s%4=0 then (2,0) else if s%4=1 then (1,1) else
      if s%4=2 then (0,0) else (1,-1) := by
  have hr : s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 := by omega
  rcases hr with h | h | h | h <;>
    simp [diamondPair,diamondSlots,TASA.GenezeII.Phase.readFour,h]

theorem diamond_basis_table (s : ℤ) :
    diamondBasisNorm s=if s%4=0 then 4 else if s%4=2 then 0 else 2 := by
  rw [diamondBasisNorm,diamond_pair_table]
  split_ifs <;> norm_num at * <;> omega

theorem diamond_basis_extinction (s : ℤ) :
    diamondBasisNorm s=0 ↔ s%4=2 := by
  rw [diamond_basis_table]
  split_ifs <;> omega

def diamondIntensity (h k l : ℤ) : ℤ :=
  fccIntensity h k l*diamondBasisNorm (h+k+l)

theorem diamond_allowed (h k l : ℤ) :
    diamondIntensity h k l≠0 ↔
      sameParity h k l ∧ (h%2=1 ∨ (h+k+l)%4=0) := by
  rw [diamondIntensity,mul_ne_zero_iff,fcc_allowed,ne_eq,diamond_basis_extinction]
  unfold sameParity
  omega

theorem diamond_additional_extinction (h k l : ℤ) (hp : sameParity h k l) :
    diamondIntensity h k l=0 ↔ (h+k+l)%4=2 := by
  rw [diamondIntensity,mul_eq_zero,diamond_basis_extinction]
  have hf := (fcc_allowed h k l).mpr hp
  simp [hf]

theorem crystal_witnesses :
    fccIntensity 1 0 0=0 ∧ fccIntensity 2 0 0=16 ∧
    diamondIntensity 2 0 0=0 ∧ diamondIntensity 1 1 1=32 ∧
    diamondIntensity 2 2 0=64 := by decide

end UDG.Matter.M06
