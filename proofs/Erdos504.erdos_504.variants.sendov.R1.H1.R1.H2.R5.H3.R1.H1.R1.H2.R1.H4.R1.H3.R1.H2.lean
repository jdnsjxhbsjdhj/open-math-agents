import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
# At most 57 points of grade 5 in the case `n = 8`: one group of words

A branch and bound proof with linear programming duality, checked by the kernel.

* A point has a sign word with period 30, sign change after 15 steps, and five sign changes in a half-turn. There are
  756 such words (`W`). Their numbers are chosen such that a rotation (`rho`) and the reflection (`sg`) are arithmetic.
* A cut is a list of lists of words. The words of one list exclude each other, and it is not possible that each list
  has a word that occurs; `run` proves this by propagation of the possible directions. A cut and its images under
  rotation and reflection give valid inequalities. A list in `qo` contains words that exclude each other when the words
  of a second list occur.
* A leaf of the tree is a nonnegative integer combination of valid inequalities. It is added in one natural number
  with one digit for each word (`covS`, `covC`, `covQ`, `chk`), and it gives at most 57 points.

-- Credit: @bigdegenenergy

The bound was first verified outside Lean by metavert-io (github.com/metavert-io/erdos-504).
The method of a dual certificate tree with packed digits was used for `n = 7` by @JuliBD.
-/

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2

def RT : ℕ := 0x38000000e0000003c000000f0000003e000000f8000003f000000fc000003f800000fe000003fc00000ff000003fe00000ff800003ff00000ffc00003ff80000ffe00003ffc0000fff00003ffe0000fff80003fff0000fffc0001fff00007ffc7ff8fff1ffe3ffc7ffc0001fff00007ffe0001fff80003ffe0000fff80001ffe00007ff80000ffe00003ff800007fe00001ff800003fe00000ff800001fe000007f800000fe000003f8000007e000001f8000003e000000f8000001e00000078000000e00000038000000000000000000000000000000000

def WT : ℕ := 0x861861870c30c3061861860c30c30c1861861830c30c3831870870630e1060c61c20c18c3841831870830630e1860c61c10c18c3821831870430630e0860c61e10c18c3c2183187843063070860c60e10c18c1c2183183843063870860c70e10c1861c21830c3843061870860e30e10c1c61c21818c3843031870860630e10c0c61c21818c38438310708f0620e11e0c41c21c1883843831070870620e18e0c41c11c1883823831070470620e08e0c41e11c1883c23831078470620708e0c40e11c1881c23831038470620708e0c60e11c1841c23830838470610708e0e20e11c1c41c23818838470310708e0620e11c0c41c2381883847830c70c10618e1820c31c3041863860830c70e10618e1c20c31c1841863830830c70610618e0c20c31e1841863c30830c7861061870c20c30e1841861c30830e3861061c70c20c18e1841831c3083063861060c70c20e18e1841c31c3081863861030c70c20618e1840c31c3081863861830870c70610e1860c21c30c1843861830870e30610e1c60c21c18c1843831830870630610e0c60c21e18c1843c3183087863061070c60c20e18c1841c3183083863061870c60c10e18c1821c3183043863060870c60e10e18c1c21c3181843863030870c60610e18c0c21c3181843863823871070470e20608e1c40c11c3881823871030470e20608e1c60c11c3841823870830470e10608e1e20c11c3c41823878830470710608e0e20c11c1c41823838830478710608f0e20c11e1c41821c3883043871060870e20c18e1c41811c3883023871060470e20c08e1c41811c38838230710f0460e21e08c1c41c1183883823071070460e20e08c1c61c1183843823070870460e10e08c1e21c1183c43823078870460710e08c0e21c1181c43823038870460710e08e0e21c11c1c43821838870430710e0860e21c18c1c43811838870230710e0460e21c08c1c4381183887821871870430e3060861c60c10c38c1821871830430e3860861c70c10c3861821870c30430e1860861e30c10c3c61821878c3043071860860e30c10c1c61821838c3043871860870e30c1061c61820c38c3041871860830e30c1861c61810c38c3021871860430e30c0861c61810c38c38210718f0420e31e0841c61c10838c3821071870420e38e0841c71c1083863821070c70420e18e0841e31c1083c63821078c70420718e0840e31c1081c63821038c70420718e0860e31c1041c63820838c70410718e0820e31c1841c63810838c70210718e0420e31c0841c63810838c7820c71c10418e3820831c70410638e0820c71e10418e3c20831c7841063870820c70e10418e1c20831e3841063c70820c78e1041871c20830e3841061c70820e38e1041c71c20818e3841031c70820638e1040c71c20818e3841831c70810638e1020c71c20418e3840831c70810638e1820871c70410e3860821c70c10438e1820871e30410e3c60821c78c1043871820870e30410e1c60821e38c1043c71820878e3041071c60820e38c1041c71820838e3041871c60810e38c1021c71820438e3040871c60810e38c1821c71810438e3020871c60410e38c0821c71810438e381c478210388f0420711e0840e23c1881c478110388f0220711e0440e23c0881c478110388f8220711f0440e23e0881c47c11038878220710f0440e21e0881c63c11038478220708f0440e11e0881e23c1103c478220788f0440711e0880e23c1101c478220388f0440711e0880e23c11818c78410318f0820631e1040c63c20818c78610318f0420631e0840c63c10818c78210318f8420631f0840c63e10818c7c21031878420630f0840c61e10818e3c21031c78420618f0840c31e1081863c21038c78420718f0840631e1080c63c21018c78420318f0840631e1080c63c21818878470310f0860621e10c0c43c21818878630310f0460621e08c0c43c11818878230310f8460621f08c0c43e1181887c23031078460620f08c0c41e1181883c23031878460610f08c0c21e1181843c23038878460710f08c0621e1180c43c23018878460310f08c0621e1180c43c23818478610308f0c20611e1840c23c38818478710308f0620611e0c40c23c18818478310308f8620611f0c40c23e1881847c31030878620610f0c40c21e1881863c31030478620608f0c40c11e1881823c31038478620708f0c40611e1880c23c31018478620308f0c40611e1880c23c31811c78810238f1020471e20408e3c40811c78810238f1820471e10408e3c20811c78410238f8820471f10408e3e20811c7c41023878820470f10408e1e20811e3c41023c78820478f1040871e20810e3c41021c78820638f1040471e20808e3c41011c78820238f1040471e20808e3c41811878870230f1060461e20c08c3c41811878830230f1860461e10c08c3c21811878430230f8860461f10c08c3e2181187c43023078860460f10c08c1e2181183c43023878860470f10c0861e21810c3c43021878860630f10c0461e21808c3c43011878860230f10c0461e21808c3c438110788f0220f11e0441e21c0883c43811078870220f18e0441e11c0883c23811078470220f88e0441f11c0883e2381107c470220788e0440f11c0881e2381103c470220788e0460f11c0841e2381083c470210788e0620f11c0441e2380883c470110788e0220f11c0441e2380883c47810c78c10218f1820431e3040863c60810c78e10218f1c20431e1840863c30810c78610218f8c20431f1840863e30810c7c61021878c20430f1840861e30810e3c61021c78c20418f1840831e3081063c61020c78c20618f1840431e3080863c61010c78c20218f1840431e3080863c61810878c70210f1860421e30c0843c61810878e30210f1c60421e18c0843c31810878630210f8c60421f18c0843e3181087c63021078c60420f18c0841e3181083c63021878c60410f18c0821e3181043c63020878c60610f18c0421e3180843c63010878c60210f18c0421e3180843c63810478e10208f1c20411e3840823c78810478f10208f1e20411e1c40823c38810478710208f8e20411f1c40823e3881047c71020878e20410f1c40821e3881063c71020478e20408f1c40811e3881023c71020478e20608f1c40411e3880823c71010478e20208f1c40411e3880823c7180c47c210188f8420311f0840623e1880c47c110188f8220311f0440623e0880c47e110188fc220311f8440623f0880c47e1101887c220310f8440621f0880c63e1101847c220308f8440611f0880e23e1101c47c220188f8440311f0880623e1100c47c220188f8440311f0880623e11808c7c410118f8820231f1040463e20808c7c610118f8420231f0840463e10808c7e210118fc420231f8840463f10808c7e2101187c420230f8840461f10808e3e21011c7c420218f8840431f1080863e21018c7c420118f8840231f1080463e21008c7c420118f8840231f1080463e2180887c470110f8860221f10c0443e2180887c630110f8460221f08c0443e1180887e230110fc460221f88c0443f1180887e2301107c460220f88c0441f1180883e2301187c460210f88c0421f1180843e2301887c460110f88c0221f1180443e2300887c460110f88c0221f1180443e2380847c610108f8c20211f1840423e3880847c710108f8620211f0c40423e1880847e310108fc620211f8c40423f1880847e3101087c620210f8c40421f1880863e3101047c620208f8c40411f1880823e3101847c620108f8c40211f1880423e3100847c620108f8c40211f1880423e3180447e210088fc420111f8840223f1880447e110088fc220111f8440223f8880447f110088fe220111fc440223f8880447f1100887e220110fc440221f8880463f1100847e220108fc440211f8880623f1100447e220088fc440111f8880223f1100447e220088fc440111f8880223f11

def SGT : ℕ := 0x264b584cb22e39485cb68456f5c0c8318cc324c532cce31ccd328e2384e438d00

def NW : ℕ := 756

def LIM : ℕ := 58

def GR : ℕ := 5

def B : ℕ := 16777216

seal B RT WT NW LIM GR

/-- The triangle condition on the directions of `x → y`, `y → z`, `z → x`. -/
def T (a b c : ℕ) : Prop :=
  let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 15 - p
  let u := turn a b
  let v := turn b c
  let w := turn c a
  (2 ≤ u ∧ u ≤ 15 ∧ 2 ≤ v ∧ v ≤ 15 ∧ 2 ≤ w ∧ w ≤ 15) ∨
  (15 ≤ u ∧ u + 2 ≤ 2 * 15 ∧ 15 ≤ v ∧ v + 2 ≤ 2 * 15 ∧ 15 ≤ w ∧ w + 2 ≤ 2 * 15)

instance (a b c : ℕ) : Decidable (T a b c) := by unfold T; infer_instance

/-- Third directions of the triangles with first directions `a`, `b`, as a bit set. -/
def R (a b : ℕ) : ℕ := (RT >>> (60 * ((b + 30 - a) % 30) + 30 - a)) % 1073741824

seal R

lemma R_spec : ∀ a < 30, ∀ b < 30, ∀ c < 30, T a b c → (R a b).testBit c = true := by
  decide +kernel

lemma T_rot : ∀ a < 30, ∀ b < 30, ∀ c < 30, T a b c →
    T ((a + 29) % 30) ((b + 29) % 30) ((c + 29) % 30) := by
  decide +kernel

def inner (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, b, S => bif Nat.beq S 0 then 0 else
      (bif Nat.beq (S % 2) 1 then R a b else 0) ||| inner a n (b + 1) (S / 2)

def outer (S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, A => bif Nat.beq A 0 then 0 else
      (bif Nat.beq (A % 2) 1 then inner a 30 0 S else 0) ||| outer S n (a + 1) (A / 2)

def third (A S : ℕ) : ℕ := outer S 30 0 A

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

lemma ne_zero_of_bit {S j : ℕ} (h : S.testBit j = true) : S ≠ 0 := by
  rintro rfl; simp at h

lemma inner_spec (a c : ℕ) : ∀ n b S j, j < n → S.testBit j = true →
    (R a (b + j)).testBit c = true → (inner a n b S).testBit c = true := by
  intro n
  induction n with
  | zero => intro b S j hj; omega
  | succ n ih =>
    intro b S j hj hS hR
    rw [inner, beq_false (ne_zero_of_bit hS), cond_false, Nat.testBit_or, Bool.or_eq_true]
    cases j with
    | zero =>
      left
      rw [Nat.testBit_zero, decide_eq_true_eq] at hS
      rw [hS]
      simpa using hR
    | succ j =>
      right
      rw [Nat.testBit_succ] at hS
      exact ih (b + 1) (S / 2) j (by omega) hS (by rwa [show b + 1 + j = b + (j + 1) by ring])

lemma outer_spec (S c : ℕ) : ∀ n a A j, j < n → A.testBit j = true →
    (inner (a + j) 30 0 S).testBit c = true → (outer S n a A).testBit c = true := by
  intro n
  induction n with
  | zero => intro b A j hj; omega
  | succ n ih =>
    intro a A j hj hS hR
    rw [outer, beq_false (ne_zero_of_bit hS), cond_false, Nat.testBit_or, Bool.or_eq_true]
    cases j with
    | zero =>
      left
      rw [Nat.testBit_zero, decide_eq_true_eq] at hS
      rw [hS]
      simpa using hR
    | succ j =>
      right
      rw [Nat.testBit_succ] at hS
      exact ih (a + 1) (A / 2) j (by omega) hS (by rwa [show a + 1 + j = a + (j + 1) by ring])

lemma third_spec {A S a b c : ℕ} (ha : a < 30) (hb : b < 30) (hc : c < 30)
    (hA : A.testBit a = true) (hS : S.testBit b = true) (h : T a b c) :
    (third A S).testBit c = true := by
  apply outer_spec S c 30 0 A a ha hA
  apply inner_spec _ c 30 0 S b hb hS
  rw [Nat.zero_add, Nat.zero_add]
  exact R_spec a ha b hb c hc h

/-- Reverse all directions of a bit set (bits from 30 on are not used). -/
def opp (m : ℕ) : ℕ := (m <<< 15) ||| (m >>> 15)

lemma opp_spec {m d : ℕ} (hd : d < 30) (h : m.testBit ((d + 15) % 30) = true) :
    (opp m).testBit d = true := by
  rw [opp, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true]
  by_cases h15 : d < 15
  · right
    rwa [Nat.mod_eq_of_lt (by omega), add_comm] at h
  · left
    rw [show (d + 15) % 30 = d - 15 by omega] at h
    simp [h]; omega

/-- The word number `v`: bit `t` is set when `t` and `t + 1` are true. -/
def W (v : ℕ) : ℕ := (WT >>> (30 * v)) % 1073741824

seal W

def cmp (u v : ℕ) : ℕ := W u &&& opp (W v)

structure Conf (N : ℕ) where
  ix : Fin N → ℕ
  d : Fin N → Fin N → ℕ
  ixlt : ∀ x, ix x < NW
  inj : Function.Injective ix
  dlt : ∀ x y, x ≠ y → d x y < 30
  rev : ∀ x y, x ≠ y → d y x = (d x y + 15) % 30
  mem : ∀ x y, x ≠ y → (W (ix x)).testBit (d x y) = true
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x)

lemma cmp_spec {N : ℕ} (c : Conf N) {x y : Fin N} (h : x ≠ y) :
    (cmp (c.ix x) (c.ix y)).testBit (c.d x y) = true := by
  rw [cmp, Nat.testBit_and, c.mem x y h, Bool.true_and]
  apply opp_spec (c.dlt x y h)
  rw [← c.rev x y h]
  exact c.mem y x h.symm

/-- Union of the possible directions from the words of a list to the words of another list. -/
def ucmp1 (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: t => cmp u v ||| ucmp1 u t

def ucmp : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | u :: t, S => ucmp1 u S ||| ucmp t S

lemma ucmp1_spec (u k : ℕ) : ∀ S : List ℕ, ∀ v ∈ S, (cmp u v).testBit k = true →
    (ucmp1 u S).testBit k = true := by
  intro S
  induction S with
  | nil => intro v hv; simp at hv
  | cons a t ih =>
    intro v hv h
    rw [ucmp1, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Or.inl h
    · exact Or.inr (ih v hv h)

lemma ucmp_spec (k : ℕ) (S : List ℕ) : ∀ A : List ℕ, ∀ u ∈ A, ∀ v ∈ S, (cmp u v).testBit k = true →
    (ucmp A S).testBit k = true := by
  intro A
  induction A with
  | nil => intro u hu; simp at hu
  | cons a t ih =>
    intro u hu v hv h
    rw [ucmp, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Or.inl (ucmp1_spec u k S v hv h)
    · exact Or.inr (ih u hu v hv h)

def get (C : List (List ℕ)) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], i, j => ucmp (C.getD i []) (C.getD j [])
  | e :: t, i, j => bif Nat.beq e.1 i && Nat.beq e.2.1 j then e.2.2 else get C t i j

/-- One point `p i` for each list, with its word in the list. -/
structure Pick {N : ℕ} (c : Conf N) (C : List (List ℕ)) (p : ℕ → Fin N) : Prop where
  mem : ∀ i < C.length, c.ix (p i) ∈ C.getD i []
  ne : ∀ i < C.length, ∀ j < C.length, i ≠ j → p i ≠ p j

def Val {N : ℕ} (c : Conf N) (p : ℕ → Fin N) (st : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ e ∈ st, e.2.2.testBit (c.d (p e.1) (p e.2.1)) = true

lemma get_spec {N : ℕ} (c : Conf N) {C : List (List ℕ)} {p : ℕ → Fin N} (hp : Pick c C p) {i j : ℕ}
    (hi : i < C.length) (hj : j < C.length) (hij : i ≠ j) : ∀ st, Val c p st →
    (get C st i j).testBit (c.d (p i) (p j)) = true := by
  intro st
  induction st with
  | nil =>
    intro _
    exact ucmp_spec _ _ _ _ (hp.mem i hi) _ (hp.mem j hj) (cmp_spec c (hp.ne i hi j hj hij))
  | cons e t ih =>
    intro hv
    rw [get]
    cases hb : (Nat.beq e.1 i && Nat.beq e.2.1 j) with
    | false => exact ih (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))
    | true =>
      rw [Bool.and_eq_true] at hb
      have := hv e List.mem_cons_self
      rwa [Nat.eq_of_beq_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2] at this

/-- Constraint propagation on the directions between the picked points. -/
def run (C : List (List ℕ)) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => false
  | n + 1, s, st =>
    Nat.blt (s % 16) C.length && Nat.blt (s / 16 % 16) C.length && Nat.blt (s / 256 % 16) C.length &&
    !Nat.beq (s % 16) (s / 16 % 16) && !Nat.beq (s / 16 % 16) (s / 256 % 16) &&
    !Nat.beq (s % 16) (s / 256 % 16) &&
    (let m := third (get C st (s % 16) (s / 16 % 16)) (get C st (s / 16 % 16) (s / 256 % 16)) &&&
        get C st (s / 256 % 16) (s % 16)
     Nat.beq m 0 || run C n (s / 4096) ((s / 256 % 16, s % 16, m) :: (s % 16, s / 256 % 16, opp m) :: st))

lemma nbeq {a b : ℕ} (h : (!Nat.beq a b) = true) : a ≠ b := by
  rintro rfl; simp at h

lemma run_sound {N : ℕ} (c : Conf N) (C : List (List ℕ)) (p : ℕ → Fin N) (hp : Pick c C p) :
    ∀ n s st, Val c p st → run C n s st = true → False := by
  intro n
  induction n with
  | zero => intro s st _ h; simp [run] at h
  | succ n ih =>
    intro s st hv h
    rw [run] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, n1⟩, n2⟩, n3⟩, h⟩ := h
    have l1 := Nat.le_of_ble_eq_true l1
    have l2 := Nat.le_of_ble_eq_true l2
    have l3 := Nat.le_of_ble_eq_true l3
    have n1 := nbeq n1
    have n2 := nbeq n2
    have n3 := nbeq n3
    generalize s % 16 = i at *
    generalize s / 16 % 16 = j at *
    generalize s / 256 % 16 = k at *
    have h1 := hp.ne i l1 j l2 n1
    have h2 := hp.ne j l2 k l3 n2
    have h3 := hp.ne i l1 k l3 n3
    have key : (third (get C st i j) (get C st j k) &&& get C st k i).testBit (c.d (p k) (p i)) = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨third_spec (c.dlt _ _ h1) (c.dlt _ _ h2) (c.dlt _ _ h3.symm) (get_spec c hp l1 l2 n1 st hv)
        (get_spec c hp l2 l3 n2 st hv) (c.tri _ _ _ h1 h2 h3), get_spec c hp l3 l1 n3.symm st hv⟩
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.eq_of_beq_eq_true h] at key
      simp at key
    · refine ih _ _ ?_ h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact key
      rcases List.mem_cons.mp he with rfl | he
      · apply opp_spec (c.dlt _ _ h3)
        rw [← c.rev _ _ h3]
        exact key
      · exact hv e he

/-- No repetition in a list; `m` is the bit set of the earlier entries. -/
def ndm : List ℕ → ℕ → Bool
  | [], _ => true
  | v :: t, m => Nat.beq (m >>> v % 2) 0 && ndm t (m ||| 1 <<< v)

lemma ndm_spec : ∀ S m, ndm S m = true → S.Nodup ∧ ∀ v ∈ S, m.testBit v = false := by
  intro S
  induction S with
  | nil => intro m _; simp
  | cons v t ih =>
    intro m h
    rw [ndm, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    have h0 := Nat.eq_of_beq_eq_true h.1
    have hv : m.testBit v = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h0]; rfl
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, h1⟩, ?_⟩
    · have := h2 v hm
      rw [Nat.testBit_or, Nat.testBit_shiftLeft] at this
      simp at this
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · have := h2 u hu
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

/-- The words of a list exclude each other in pairs. -/
def pw : List ℕ → Bool
  | [] => true
  | u :: t => t.all (fun v => Nat.beq (cmp u v) 0) && pw t

def RowV {N : ℕ} (c : Conf N) (k : ℕ) (S : List ℕ) : Prop :=
  (∀ v ∈ S, v < NW) ∧ ∑ x, S.count (c.ix x) ≤ k

lemma sum_count {N : ℕ} (c : Conf N) {S : List ℕ} (hS : S.Nodup) :
    ∑ x, S.count (c.ix x) = (Finset.univ.filter (fun x => c.ix x ∈ S)).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun x _ => hS.count)

lemma pw_pair : ∀ S : List ℕ, pw S = true → S.Pairwise (fun u v => cmp u v = 0) := by
  intro S
  induction S with
  | nil => intro _; exact List.Pairwise.nil
  | cons u t ih =>
    intro h
    rw [pw, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun v hv => Nat.eq_of_beq_eq_true (h.1 v hv)) (ih h.2)

lemma cmp_ne {N : ℕ} (c : Conf N) {x y : Fin N} (h : x ≠ y) : cmp (c.ix x) (c.ix y) ≠ 0 := by
  intro e
  have := cmp_spec c h
  rw [e] at this; simp at this

lemma pw_sound {N : ℕ} (c : Conf N) {S : List ℕ} (h : pw S = true) (hS : S.Nodup) :
    ∑ x, S.count (c.ix x) ≤ 1 := by
  rw [sum_count c hS, Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  rw [Finset.mem_filter] at hx hy
  have hne : c.ix x ≠ c.ix y := fun h => hxy (c.inj h)
  have tot : ∀ (l : List ℕ), l.Pairwise (fun u v => cmp u v = 0) →
      ∀ u ∈ l, ∀ v ∈ l, u ≠ v → cmp u v = 0 ∨ cmp v u = 0 := by
    intro l hl
    induction hl with
    | nil => intro u hu; simp at hu
    | cons h1 _ ih =>
      intro u hu v hv huv
      rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd rfl huv
      · exact Or.inl (h1 v hv')
      · exact Or.inr (h1 u hu')
      · exact ih u hu' v hv' huv
  rcases tot S (pw_pair S h) _ hx.2 _ hy.2 hne with h | h
  · exact cmp_ne c hxy h
  · exact cmp_ne c (Ne.symm hxy) h

/-- Directions from a point with word `u` to a point with word `v` that agree with the points of `req`. -/
def jn (u v : ℕ) : List ℕ → ℕ
  | [] => cmp u v
  | f :: t => (bif Nat.beq f u || Nat.beq f v then 1073741823 else opp (third (cmp u f) (cmp f v))) &&& jn u v t

set_option maxRecDepth 20000 in
lemma full_bit : ∀ k < 30, Nat.testBit 1073741823 k = true := by decide +kernel

lemma jn_spec {N : ℕ} (c : Conf N) {x y : Fin N} (hxy : x ≠ y) : ∀ req : List ℕ,
    (∀ f ∈ req, ∃ z, c.ix z = f) → (jn (c.ix x) (c.ix y) req).testBit (c.d x y) = true := by
  intro req
  induction req with
  | nil => intro _; exact cmp_spec c hxy
  | cons f t ih =>
    intro h
    rw [jn, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨?_, ih (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩
    cases hb : (Nat.beq f (c.ix x) || Nat.beq f (c.ix y)) with
    | true => exact full_bit _ (c.dlt x y hxy)
    | false =>
      rw [Bool.or_eq_false_iff] at hb
      obtain ⟨z, rfl⟩ := h f List.mem_cons_self
      have h1 : x ≠ z := by
        rintro rfl
        have := hb.1
        rw [show Nat.beq (c.ix x) (c.ix x) = true from Nat.beq_refl _] at this
        simp at this
      have h2 : z ≠ y := by
        rintro rfl
        have := hb.2
        rw [show Nat.beq (c.ix z) (c.ix z) = true from Nat.beq_refl _] at this
        simp at this
      apply opp_spec (c.dlt x y hxy)
      rw [← c.rev x y hxy]
      exact third_spec (c.dlt _ _ h1) (c.dlt _ _ h2) (c.dlt _ _ hxy.symm) (cmp_spec c h1) (cmp_spec c h2)
        (c.tri x z y h1 h2 hxy)

/-- The words of a list exclude each other in pairs when the words of `req` occur. -/
def pwq (req : List ℕ) : List ℕ → Bool
  | [] => true
  | u :: t => t.all (fun v => !Nat.beq u v && (Nat.beq (cmp u v) 0 || Nat.beq (jn u v req) 0)) && pwq req t

lemma pwq_spec {N : ℕ} (c : Conf N) {req : List ℕ} (hreq : ∀ f ∈ req, ∃ x, c.ix x = f) :
    ∀ S, pwq req S = true → S.Pairwise (fun u v => u ≠ v ∧
      ∀ x y, x ≠ y → c.ix x = u → c.ix y = v → False) := by
  intro S
  induction S with
  | nil => intro _; exact List.Pairwise.nil
  | cons u t ih =>
    intro h
    rw [pwq, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons ?_ (ih h.2)
    intro v hv
    have := h.1 v hv
    rw [Bool.and_eq_true, Bool.or_eq_true] at this
    refine ⟨nbeq this.1, ?_⟩
    rintro x y hxy rfl rfl
    rcases this.2 with h | h
    · exact cmp_ne c hxy (Nat.eq_of_beq_eq_true h)
    · have h' := jn_spec c hxy req hreq
      rw [Nat.eq_of_beq_eq_true h] at h'
      simp at h'

lemma pwq_sound {N : ℕ} (c : Conf N) {req S : List ℕ} (h : pwq req S = true)
    (hreq : ∀ f ∈ req, ∃ x, c.ix x = f) : ∑ x, S.count (c.ix x) ≤ 1 := by
  have hp := pwq_spec c hreq S h
  rw [sum_count c (hp.imp (fun h => h.1)), Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  rw [Finset.mem_filter] at hx hy
  have hne : c.ix x ≠ c.ix y := fun h => hxy (c.inj h)
  have tot : ∀ (l : List ℕ), l.Pairwise (fun u v => u ≠ v ∧
      ∀ x y, x ≠ y → c.ix x = u → c.ix y = v → False) →
      ∀ u ∈ l, ∀ v ∈ l, u ≠ v → ∀ x y, x ≠ y → c.ix x = u → c.ix y = v → False := by
    intro l hl
    induction hl with
    | nil => intro u hu; simp at hu
    | cons h1 _ ih =>
      intro u hu v hv huv x y hxy e1 e2
      rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
      · exact huv rfl
      · exact (h1 v hv').2 x y hxy e1 e2
      · exact (h1 u hu').2 y x hxy.symm e2 e1
      · exact ih u hu' v hv' huv x y hxy e1 e2
  exact tot S hp _ hx.2 _ hy.2 hne x y hxy rfl rfl

/-- A valid inequality: in each configuration at most `k` points have their word in `S`. -/
def Valid (k : ℕ) (S : List ℕ) : Prop :=
  (∀ v ∈ S, v < NW) ∧ ∀ (N : ℕ) (c : Conf N), ∑ x, S.count (c.ix x) ≤ k

def cliqueOk (S : List ℕ) : Bool := S.all (fun v => Nat.blt v NW) && ndm S 0 && pw S

lemma clique_sound {S : List ℕ} (h : cliqueOk S = true) : Valid 1 S := by
  rw [cliqueOk, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun v hv => Nat.le_of_ble_eq_true (h.1.1 v hv), fun N c => pw_sound c h.2 (ndm_spec S 0 h.1.2).1⟩

/-- A cut: lists of words that exclude each other, such that no choice of one word from each list occurs. -/
def cutOk (r : List (List ℕ) × ℕ) : Bool :=
  r.1.flatten.all (fun v => Nat.blt v NW) && ndm r.1.flatten 0 && r.1.all pw && run r.1 99 r.2 []

lemma sum_blocks {N : ℕ} (c : Conf N) : ∀ C : List (List ℕ), (∀ S ∈ C, ∑ x, S.count (c.ix x) ≤ 1) →
    ∑ x, C.flatten.count (c.ix x) ≤ C.length ∧
    ((∃ S ∈ C, ∑ x, S.count (c.ix x) = 0) → ∑ x, C.flatten.count (c.ix x) ≤ C.length - 1) := by
  intro C
  induction C with
  | nil => intro _; simp
  | cons S t ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (fun S hS => h S (List.mem_cons_of_mem _ hS))
    have h3 := h S List.mem_cons_self
    simp only [List.flatten_cons, List.count_append, Finset.sum_add_distrib, List.length_cons]
    refine ⟨by omega, ?_⟩
    rintro ⟨S', hS', h0⟩
    rcases List.mem_cons.mp hS' with rfl | hS'
    · omega
    · have := h2 ⟨S', hS', h0⟩
      have : 0 < t.length := List.length_pos_of_mem hS'
      omega

lemma cut_sound {r : List (List ℕ) × ℕ} (h : cutOk r = true) : Valid (r.1.length - 1) r.1.flatten := by
  obtain ⟨C, s⟩ := r
  rw [cutOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun v hv => Nat.le_of_ble_eq_true (h1 v hv), ?_⟩
  intro N c
  have hnd := (ndm_spec _ 0 h2).1
  change ∑ x, C.flatten.count (c.ix x) ≤ C.length - 1
  have hnd' := List.nodup_flatten.mp hnd
  apply (sum_blocks c C (fun S hS => pw_sound c (h3 S hS) (hnd'.1 S hS))).2
  by_contra hno
  push Not at hno
  have ex : ∀ i, ∃ x : Fin N, i < C.length → c.ix x ∈ C.getD i [] := by
    intro i
    by_cases hi : i < C.length
    · have hm : C.getD i [] ∈ C := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      have := hno _ hm
      by_contra hall
      push Not at hall
      exact this (Finset.sum_eq_zero (fun x _ => List.count_eq_zero_of_not_mem (hall x).2))
    · have h0 : 0 < C.length ∨ C.length = 0 := by omega
      rcases h0 with h0 | h0
      · have hm : C.getD 0 [] ∈ C := by rw [List.getD_eq_getElem _ _ h0]; exact List.getElem_mem h0
        have := hno _ hm
        by_contra hall
        push Not at hall
        exact this (Finset.sum_eq_zero (fun x _ => absurd (hall x).1 hi))
      · rw [List.length_eq_zero_iff] at h0
        rw [h0] at h4
        change run [] 99 s [] = true at h4
        rw [run] at h4
        simp at h4
  choose p hp using ex
  refine run_sound c C p ⟨hp, ?_⟩ 99 s [] (fun e he => by simp at he) h4
  intro i hi j hj hij e
  have m1 := hp i hi
  have m2 := hp j hj
  rw [← e] at m2
  rw [List.getD_eq_getElem _ _ hi] at m1
  rw [List.getD_eq_getElem _ _ hj] at m2
  have hd := List.pairwise_iff_getElem.mp hnd'.2
  rcases lt_or_gt_of_ne hij with h | h
  · exact hd i j hi hj h m1 m2
  · exact hd j i hj hi h m2 m1

/-! ### Rotation and reflection of a configuration -/

/-- Rotation by `t` steps on the word numbers. -/
def rho (t v : ℕ) : ℕ :=
  bif Nat.blt v 750 then 30 * (v / 30) + (v % 30 + t) % 30 else 750 + (v - 750 + t) % 6

/-- Reflection on the word numbers. -/
def sg (v : ℕ) : ℕ :=
  bif Nat.blt v 750 then 30 * (SGT / 1024 ^ (v / 30) % 32) + (SGT / 1024 ^ (v / 30) / 32 % 32 + 30 - v % 30) % 30
  else 750 + (SGT / 1024 ^ 25 / 32 % 32 + 6 - (v - 750)) % 6

set_option maxRecDepth 20000 in
lemma rho_ok : ∀ v < NW, rho 29 v < NW ∧ rho 1 v < NW ∧ rho 29 (rho 1 v) = v ∧ rho 0 v = v ∧
    sg v < NW ∧ sg (sg v) = v := by decide +kernel

set_option maxRecDepth 20000 in
lemma W_rho : ∀ v < NW, ∀ d < 30, (W v).testBit d = true →
    (W (rho 29 v)).testBit ((d + 29) % 30) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma W_sg : ∀ v < NW, ∀ d < 30, (W v).testBit d = true →
    (W (sg v)).testBit (29 - d) = true := by decide +kernel

lemma T_ref : ∀ a < 30, ∀ b < 30, ∀ c < 30, T a b c → T (29 - a) (29 - b) (29 - c) := by
  decide +kernel

set_option maxRecDepth 20000 in
lemma rho_inj {u v : ℕ} (hu : u < NW) (hv : v < NW) (h : rho 29 u = rho 29 v) : u = v := by
  have e : ∀ w < NW, rho 1 (rho 29 w) = w := by decide +kernel
  rw [← e u hu, h, e v hv]

def rotC {N : ℕ} (c : Conf N) : Conf N where
  ix x := rho 29 (c.ix x)
  d x y := (c.d x y + 29) % 30
  ixlt x := (rho_ok _ (c.ixlt x)).1
  inj x y h := c.inj (rho_inj (c.ixlt x) (c.ixlt y) h)
  dlt x y _ := Nat.mod_lt _ (by norm_num)
  rev x y h := by have := c.rev x y h; have := c.dlt x y h; omega
  mem x y h := W_rho _ (c.ixlt x) _ (c.dlt x y h) (c.mem x y h)
  tri x y z h1 h2 h3 := T_rot _ (c.dlt _ _ h1) _ (c.dlt _ _ h2) _ (c.dlt _ _ h3.symm) (c.tri x y z h1 h2 h3)

def refC {N : ℕ} (c : Conf N) : Conf N where
  ix x := sg (c.ix x)
  d x y := 29 - c.d x y
  ixlt x := (rho_ok _ (c.ixlt x)).2.2.2.2.1
  inj x y h := c.inj (by
    have h : sg (c.ix x) = sg (c.ix y) := h
    rw [← (rho_ok _ (c.ixlt x)).2.2.2.2.2, h, (rho_ok _ (c.ixlt y)).2.2.2.2.2])
  dlt x y _ := by omega
  rev x y h := by have := c.rev x y h; have := c.dlt x y h; omega
  mem x y h := W_sg _ (c.ixlt x) _ (c.dlt x y h) (c.mem x y h)
  tri x y z h1 h2 h3 := T_ref _ (c.dlt _ _ h1) _ (c.dlt _ _ h2) _ (c.dlt _ _ h3.symm) (c.tri x y z h1 h2 h3)

lemma count_map (f g : ℕ → ℕ) (v : ℕ) : ∀ S : List ℕ, (∀ u ∈ S, g (f u) = u) →
    (S.map f).count v ≤ S.count (g v) := by
  intro S
  induction S with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    have ih := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.map_cons, List.count_cons, List.count_cons]
    have ha := h a List.mem_cons_self
    by_cases e : f a = v
    · have h2 : a = g v := by rw [← e, ha]
      rw [if_pos (beq_iff_eq.mpr e), if_pos (beq_iff_eq.mpr h2)]; omega
    · rw [if_neg (by rw [beq_iff_eq]; exact e)]; omega

lemma valid_rot {k : ℕ} {S : List ℕ} (h : Valid k S) : Valid k (S.map (rho 1)) := by
  refine ⟨?_, fun N c => ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (rho_ok u (h.1 u hu)).2.1
  · exact (Finset.sum_le_sum (fun x _ => count_map (rho 1) (rho 29) (c.ix x) S
      (fun u hu => (rho_ok u (h.1 u hu)).2.2.1))).trans (h.2 N (rotC c))

lemma valid_sg {k : ℕ} {S : List ℕ} (h : Valid k S) : Valid k (S.map sg) := by
  refine ⟨?_, fun N c => ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (rho_ok u (h.1 u hu)).2.2.2.2.1
  · exact (Finset.sum_le_sum (fun x _ => count_map sg sg (c.ix x) S
      (fun u hu => (rho_ok u (h.1 u hu)).2.2.2.2.2))).trans (h.2 N (refC c))

lemma rho_succ (t v : ℕ) : rho 1 (rho t v) = rho (t + 1) v := by
  unfold rho
  by_cases h : v < 750
  · have e : Nat.blt v 750 = true := Nat.ble_eq_true_of_le h
    have h' : 30 * (v / 30) + (v % 30 + t) % 30 < 750 := by omega
    have e' : Nat.blt (30 * (v / 30) + (v % 30 + t) % 30) 750 = true := Nat.ble_eq_true_of_le h'
    rw [e, cond_true, cond_true, e', cond_true]; omega
  · have e : Nat.blt v 750 = false := by
      rw [Bool.eq_false_iff]; exact fun h' => h (Nat.le_of_ble_eq_true h')
    have e' : Nat.blt (750 + (v - 750 + t) % 6) 750 = false := by
      rw [Bool.eq_false_iff]; intro h'; have := Nat.le_of_ble_eq_true h'; omega
    rw [e, cond_false, cond_false, e', cond_false]; omega

lemma valid_rho {k : ℕ} {S : List ℕ} (h : Valid k S) : ∀ t, Valid k (S.map (rho t)) := by
  intro t
  induction t with
  | zero =>
    have : S.map (rho 0) = S := by
      conv_rhs => rw [← List.map_id S]
      exact List.map_congr_left (fun v hv => (rho_ok v (h.1 v hv)).2.2.2.1)
    rw [this]; exact h
  | succ t ih =>
    have := valid_rot ih
    rwa [List.map_map, show rho 1 ∘ rho t = rho (t + 1) from funext (rho_succ t)] at this

/-- Packed left side of an inequality (one digit per word), its right side, and an overflow digit. -/
def pk : List ℕ → ℕ
  | [] => 0
  | v :: t => (B ^ v + B ^ (NW + 1)) + pk t

def rv (S : List ℕ) (k : ℕ) : ℕ := pk S + k * (B ^ NW + B ^ (NW + 1))

def Good {N : ℕ} (c : Conf N) (acc : ℕ) : Prop :=
  ∃ (g : ℕ → ℕ) (r t : ℕ), acc = ∑ v ∈ Finset.range NW, g v * B ^ v + r * B ^ NW + t * B ^ (NW + 1) ∧
    (∀ v, g v ≤ t) ∧ r ≤ t ∧ ∑ x, g (c.ix x) ≤ r

lemma good_zero {N : ℕ} (c : Conf N) : Good c 0 := ⟨fun _ => 0, 0, 0, by simp, by simp, le_rfl, by simp⟩

lemma good_add {N : ℕ} (c : Conf N) {a b : ℕ} (ha : Good c a) (hb : Good c b) : Good c (a + b) := by
  obtain ⟨g, r, t, h1, h2, h3, h4⟩ := ha
  obtain ⟨g', r', t', h1', h2', h3', h4'⟩ := hb
  refine ⟨fun v => g v + g' v, r + r', t + t', ?_, fun v => Nat.add_le_add (h2 v) (h2' v),
    Nat.add_le_add h3 h3', ?_⟩
  · rw [h1, h1']; simp only [add_mul, Finset.sum_add_distrib]; ring
  · rw [Finset.sum_add_distrib]; exact Nat.add_le_add h4 h4'

lemma good_mul {N : ℕ} (c : Conf N) (w : ℕ) {a : ℕ} (ha : Good c a) : Good c (w * a) := by
  obtain ⟨g, r, t, h1, h2, h3, h4⟩ := ha
  refine ⟨fun v => w * g v, w * r, w * t, ?_, fun v => Nat.mul_le_mul_left _ (h2 v),
    Nat.mul_le_mul_left _ h3, ?_⟩
  · rw [h1]; simp only [mul_assoc, ← Finset.mul_sum]; ring
  · rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ h4

lemma pk_eq : ∀ S : List ℕ, (∀ v ∈ S, v < NW) →
    pk S = ∑ v ∈ Finset.range NW, S.count v * B ^ v + S.length * B ^ (NW + 1) := by
  intro S
  induction S with
  | nil => intro _; simp [pk]
  | cons a t ih =>
    intro h
    rw [pk, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    have e : ∀ v, (a :: t).count v * B ^ v = t.count v * B ^ v + if a = v then B ^ v else 0 := by
      intro v
      rw [List.count_cons]
      by_cases hv : a = v
      · simp [hv, add_mul]
      · simp [hv]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range,
      h a List.mem_cons_self, if_true, List.length_cons]
    ring

lemma good_row {N : ℕ} (c : Conf N) {k : ℕ} {S : List ℕ} (h : RowV c k S) : Good c (rv S k) := by
  refine ⟨fun v => S.count v, k, S.length + k, ?_, fun v => ?_, by omega, h.2⟩
  · rw [rv, pk_eq S h.1]; ring
  · have := List.count_le_length (a := v) (l := S)
    change S.count v ≤ S.length + k
    omega

/-- All digits are at least `D`, and the right side is less than `E`. -/
def chk (D E : ℕ) : ℕ → ℕ → Bool
  | 0, a => Nat.blt (a % B) E && Nat.blt (a / B) B
  | n + 1, a => Nat.ble D (a % B) && chk D E n (a / B)

lemma shift (g : ℕ → ℕ) (r t n : ℕ) :
    ∑ v ∈ Finset.range (n + 1), g v * B ^ v + r * B ^ (n + 1) + t * B ^ (n + 1 + 1)
      = g 0 + B * (∑ v ∈ Finset.range n, g (v + 1) * B ^ v + r * B ^ n + t * B ^ (n + 1)) := by
  rw [Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum]
  have : ∀ v, B * (g (v + 1) * B ^ v) = g (v + 1) * B ^ (v + 1) := fun v => by ring
  simp only [this]
  ring

set_option maxRecDepth 20000 in
lemma B_pos : 0 < B := by decide +kernel

lemma chk_sound (D E : ℕ) : ∀ (n : ℕ) (g : ℕ → ℕ) (r t : ℕ), (∀ v, g v < B) → r < B →
    chk D E n (∑ v ∈ Finset.range n, g v * B ^ v + r * B ^ n + t * B ^ (n + 1)) = true →
    (∀ v < n, D ≤ g v) ∧ r < E := by
  intro n
  induction n with
  | zero =>
    intro g r t _ hr h
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one, pow_one, chk,
      Bool.and_eq_true] at h
    refine ⟨fun v hv => by omega, ?_⟩
    have := Nat.le_of_ble_eq_true h.1
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at this
    omega
  | succ n ih =>
    intro g r t hg hr h
    rw [shift, chk, Bool.and_eq_true] at h
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0), Nat.add_mul_div_left _ _ B_pos,
      Nat.div_eq_of_lt (hg 0), zero_add] at h
    obtain ⟨h1, h2⟩ := ih (fun v => g (v + 1)) r t (fun v => hg _) hr h.2
    refine ⟨fun v hv => ?_, h2⟩
    cases v with
    | zero => exact Nat.le_of_ble_eq_true h.1
    | succ v => exact h1 v (by omega)

lemma dig : ∀ (f n : ℕ) (g : ℕ → ℕ) (r t : ℕ), (∀ v, g v < B) → f < n →
    (∑ v ∈ Finset.range n, g v * B ^ v + r * B ^ n + t * B ^ (n + 1)) / B ^ f % B = g f := by
  intro f
  induction f with
  | zero =>
    intro n g r t hg hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [shift, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0)]
  | succ f ih =>
    intro n g r t hg hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [shift, show B ^ (f + 1) = B * B ^ f from pow_succ' B f, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ B_pos,
      Nat.div_eq_of_lt (hg 0), zero_add]
    exact ih m (fun v => g (v + 1)) r t (fun v => hg _) (by omega)

lemma top_lt (D E : ℕ) : ∀ n a, chk D E n a = true → a / B ^ (n + 1) < B := by
  intro n
  induction n with
  | zero =>
    intro a h
    rw [chk, Bool.and_eq_true] at h
    simpa using Nat.le_of_ble_eq_true h.2
  | succ n ih =>
    intro a h
    rw [chk, Bool.and_eq_true] at h
    have := ih _ h.2
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

/-- Excess of the digits of the words that occur. -/
def bon (D a : ℕ) : List ℕ → ℕ
  | [] => 0
  | f :: t => (a / B ^ f % B - D) + bon D a t

lemma good_chk {N : ℕ} (c : Conf N) {D acc : ℕ} {F : List ℕ} (hF : ∀ f ∈ F, ∃ x, c.ix x = f)
    (hnd : F.Nodup) (h : Good c acc) (hc : chk D (D * LIM + bon D acc F) NW acc = true) : N < LIM := by
  obtain ⟨g, r, t, h1, h2, h3, h4⟩ := h
  have ht : t < B := by
    refine lt_of_le_of_lt ?_ (top_lt D _ NW acc hc)
    rw [Nat.le_div_iff_mul_le (pow_pos B_pos _), h1]
    exact Nat.le_add_left _ _
  have hg : ∀ v, g v < B := fun v => lt_of_le_of_lt (h2 v) ht
  have hb : ∀ F : List ℕ, F.Nodup → (∀ f ∈ F, f < NW) → bon D acc F = ∑ f ∈ F.toFinset, (g f - D) := by
    intro F
    induction F with
    | nil => intro _ _; rfl
    | cons f t' ih =>
      intro hn hl
      rw [List.nodup_cons] at hn
      rw [bon, ih hn.2 (fun u hu => hl u (List.mem_cons_of_mem _ hu)), List.toFinset_cons,
        Finset.sum_insert (by rw [List.mem_toFinset]; exact hn.1), h1, dig f NW g r t hg (hl f List.mem_cons_self)]
  have hlt : ∀ f ∈ F, f < NW := by
    intro f hf
    obtain ⟨x, rfl⟩ := hF f hf
    exact c.ixlt x
  rw [hb F hnd hlt, h1] at hc
  obtain ⟨h5, h6⟩ := chk_sound D _ NW g r t hg (lt_of_le_of_lt h3 ht) hc
  have e1 : ∑ x : Fin N, g (c.ix x) = N * D + ∑ x : Fin N, (g (c.ix x) - D) := by
    have : ∀ x ∈ (Finset.univ : Finset (Fin N)), g (c.ix x) = D + (g (c.ix x) - D) := fun x _ => by
      have := h5 _ (c.ixlt x); omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have e2 : ∑ f ∈ F.toFinset, (g f - D) ≤ ∑ x : Fin N, (g (c.ix x) - D) := by
    have : ∑ x : Fin N, (g (c.ix x) - D) = ∑ v ∈ Finset.univ.image c.ix, (g v - D) := by
      rw [Finset.sum_image]
      exact fun x _ y _ h => c.inj h
    rw [this]
    apply Finset.sum_le_sum_of_subset
    intro f hf
    obtain ⟨x, hx⟩ := hF f (List.mem_toFinset.mp hf)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
  have h7 : N * D < D * LIM := by omega
  rw [mul_comm] at h7
  exact lt_of_mul_lt_mul_left h7 (Nat.zero_le _)

/-- Weighted sum of the exclusion lists. The weights are in `cs`, with the gaps between them. -/
def covS (q : ℕ) : List (List ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | S :: t, cs, 0 => bif Nat.beq cs 0 then 0 else
      (cs % q) * rv S 1 + covS q t (cs / (16 * q)) (cs / q % 16)
  | _ :: t, cs, j + 1 => covS q t cs j

/-- The image of a cut: number of the cut, rotation, reflection. -/
def img (co : List (List (List ℕ) × ℕ)) (i t e : ℕ) : ℕ :=
  rv ((bif Nat.beq e 0 then (co.getD i ([], 0)).1.flatten else (co.getD i ([], 0)).1.flatten.map sg).map (rho t))
    ((co.getD i ([], 0)).1.length - 1)

/-- Weighted sum of images of cuts. -/
def covC (co : List (List (List ℕ) × ℕ)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, cs => (cs % 4096) * img co (cs / 4096 % 2048) (cs / 8388608 % 32) (cs / 268435456 % 2) +
      covC co n (cs / 536870912)

def covF (D k : ℕ) : List ℕ → ℕ
  | [] => 0
  | f :: t => D * rv [f] k + covF D k t

def Claim (F X : List ℕ) : Prop :=
  ∀ (N : ℕ) (c : Conf N), (∀ f ∈ F, ∃ x, c.ix x = f) → (∀ v ∈ X, ∀ x, c.ix x ≠ v) → N < LIM

lemma branch {F X : List ℕ} (v : ℕ) (h1 : Claim (v :: F) X) (h2 : Claim F (v :: X)) : Claim F X := by
  intro N c hF hX
  by_cases h : ∃ x, c.ix x = v
  · exact h1 N c (fun f hf => (List.mem_cons.mp hf).elim (fun e => e ▸ h) (hF f)) hX
  · push Not at h
    exact h2 N c hF (fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ h) (hX u))

/-- Weighted sum of lists of words that exclude each other when the words of the second list occur. -/
def covQ (F : List ℕ) (qo : List (List ℕ × List ℕ)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, cs => (bif (qo.getD (cs / 4096 % 4096) ([], [])).2.all (fun f => F.contains f) then
      (cs % 4096) * rv (qo.getD (cs / 4096 % 4096) ([], [])).1 1 else 0) + covQ F qo n (cs / 16777216)

def condOk (r : List ℕ × List ℕ) : Bool := r.1.all (fun v => Nat.blt v NW) && pwq r.2 r.1

def leafOk (st : List (List ℕ)) (F X : List ℕ) (co : List (List (List ℕ) × ℕ))
    (qo : List (List ℕ × List ℕ)) (D q ws j m cs m' cq : ℕ) : Bool :=
  Nat.blt 0 D && F.all (fun v => Nat.blt v NW) && X.all (fun v => Nat.blt v NW) && ndm F 0 &&
  (let a := covQ F qo m' cq + covS q st ws j + (covC co m cs + (covF D 1 F + covF D 0 X))
   chk D (D * LIM + bon D a F) NW a)

lemma good_covS {N : ℕ} (c : Conf N) (q : ℕ) : ∀ (st : List (List ℕ)),
    (∀ S ∈ st, cliqueOk S = true) → ∀ cs j, Good c (covS q st cs j) := by
  intro st
  induction st with
  | nil => intro _ cs j; rw [covS]; exact good_zero c
  | cons S t ih =>
    intro hst cs j
    have ih := ih (fun S hS => hst S (List.mem_cons_of_mem _ hS))
    cases j with
    | succ j => rw [covS]; exact ih cs j
    | zero =>
      rw [covS]
      cases Nat.beq cs 0 with
      | true => exact good_zero c
      | false =>
        have h1 := clique_sound (hst S List.mem_cons_self)
        exact good_add c (good_mul c (cs % q) (good_row c ⟨h1.1, h1.2 N c⟩)) (ih _ _)

lemma good_img {N : ℕ} (c : Conf N) {co : List (List (List ℕ) × ℕ)} (hco : ∀ r ∈ co, cutOk r = true)
    (i t e : ℕ) : Good c (img co i t e) := by
  have h0 : Valid ((co.getD i ([], 0)).1.length - 1) (co.getD i ([], 0)).1.flatten := by
    by_cases hi : i < co.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact cut_sound (hco _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (by omega)]
      exact ⟨fun v hv => by simp at hv, fun N c => by simp⟩
  rw [img]
  cases Nat.beq e 0 with
  | true => have h := valid_rho h0 t; exact good_row c ⟨h.1, h.2 N c⟩
  | false => have h := valid_rho (valid_sg h0) t; exact good_row c ⟨h.1, h.2 N c⟩

lemma good_covC {N : ℕ} (c : Conf N) {co : List (List (List ℕ) × ℕ)} (hco : ∀ r ∈ co, cutOk r = true) :
    ∀ n cs, Good c (covC co n cs) := by
  intro n
  induction n with
  | zero => intro cs; exact good_zero c
  | succ n ih =>
    intro cs
    rw [covC]
    exact good_add c (good_mul c _ (good_img c hco _ _ _)) (ih _)

lemma good_covQ {N : ℕ} (c : Conf N) {F : List ℕ} (hF : ∀ f ∈ F, ∃ x, c.ix x = f)
    {qo : List (List ℕ × List ℕ)} (hqo : ∀ r ∈ qo, condOk r = true) :
    ∀ n cs, Good c (covQ F qo n cs) := by
  intro n
  induction n with
  | zero => intro cs; exact good_zero c
  | succ n ih =>
    intro cs
    rw [covQ]
    refine good_add c ?_ (ih _)
    generalize cs / 4096 % 4096 = i
    cases hr : (qo.getD i ([], [])).2.all (fun f => F.contains f) with
    | false => exact good_zero c
    | true =>
      rw [cond_true]
      refine good_mul c _ (good_row c ?_)
      by_cases hi : i < qo.length
      · rw [List.getD_eq_getElem _ _ hi] at hr ⊢
        have h := hqo _ (List.getElem_mem hi)
        rw [condOk, Bool.and_eq_true, List.all_eq_true] at h
        rw [List.all_eq_true] at hr
        exact ⟨fun v hv => Nat.le_of_ble_eq_true (h.1 v hv),
          pwq_sound c h.2 (fun f hf => hF f (List.contains_iff_mem.mp (hr f hf)))⟩
      · rw [List.getD_eq_default _ _ (by omega)]
        exact ⟨fun v hv => by simp at hv, by simp⟩

lemma good_covF {N : ℕ} (c : Conf N) (D k : ℕ) : ∀ F : List ℕ, (∀ f ∈ F, RowV c k [f]) →
    Good c (covF D k F) := by
  intro F
  induction F with
  | nil => intro _; rw [covF]; exact good_zero c
  | cons f t ih =>
    intro h
    rw [covF]
    exact good_add c (good_mul c D (good_row c (h f List.mem_cons_self)))
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

lemma leaf {st : List (List ℕ)} (hst : ∀ S ∈ st, cliqueOk S = true) {co : List (List (List ℕ) × ℕ)}
    (hco : ∀ r ∈ co, cutOk r = true) {qo : List (List ℕ × List ℕ)} (hqo : ∀ r ∈ qo, condOk r = true)
    {F X : List ℕ} {D q ws j m cs m' cq : ℕ} (h : leafOk st F X co qo D q ws j m cs m' cq = true) : Claim F X := by
  intro N c hF hX
  rw [leafOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h0⟩, h4⟩ := h
  have g1 := good_covS c q st hst ws j
  have g2 := good_covC c hco m cs
  have g3 := good_covF c D 1 F (by
    intro f hf
    refine ⟨fun v hv => ?_, pw_sound c rfl (List.nodup_singleton f)⟩
    rw [List.mem_singleton] at hv
    rw [hv]; exact Nat.le_of_ble_eq_true (h2 f hf))
  have g4 := good_covF c D 0 X (by
    intro f hf
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [List.mem_singleton] at hv
      rw [hv]; exact Nat.le_of_ble_eq_true (h3 f hf)
    · refine le_of_eq (Finset.sum_eq_zero (fun x _ => List.count_eq_zero_of_not_mem ?_))
      intro hx
      rw [List.mem_singleton] at hx
      exact hX f hf x hx)
  exact good_chk c hF (ndm_spec F 0 h0).1 (good_add c (good_add c (good_covQ c hF hqo m' cq) g1)
    (good_add c g2 (good_add c g3 g4))) h4

/-- Rotation by `-t`. -/
def bk : ℕ → ℕ → ℕ
  | 0, v => v
  | t + 1, v => bk t (rho 29 v)

def closed (X : List ℕ) : Bool := X.all (fun v => X.contains (rho 1 v) && X.contains (sg v) && Nat.blt v NW)

def reach (r : ℕ) (O : List ℕ) : Bool :=
  O.all (fun v => (List.range 30).any (fun t => Nat.beq (bk t v) r || Nat.beq (bk t (sg v)) r))

set_option maxRecDepth 20000 in
lemma norm {r : ℕ} {X O : List ℕ} (hX : closed X = true) (hO : reach r O = true) (h : Claim [r] X)
    {N : ℕ} (c : Conf N) (hx : ∃ x, c.ix x ∈ O) (hv : ∀ v ∈ X, ∀ x, c.ix x ≠ v) : N < LIM := by
  rw [closed, List.all_eq_true] at hX
  have cl : ∀ u ∈ X, rho 1 u ∈ X ∧ sg u ∈ X ∧ u < NW := by
    intro u hu
    have := hX u hu
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    exact ⟨this.1.1, this.1.2, Nat.le_of_ble_eq_true this.2⟩
  have hrot : ∀ c : Conf N, (∀ v ∈ X, ∀ x, c.ix x ≠ v) → ∀ v ∈ X, ∀ x, (rotC c).ix x ≠ v := by
    intro c hv v hvX x e
    have e : rho 29 (c.ix x) = v := e
    have h1 : ∀ w < NW, rho 1 (rho 29 w) = w := by decide +kernel
    exact hv _ (cl v hvX).1 x (by rw [← e, h1 _ (c.ixlt x)])
  have hsg : ∀ c : Conf N, (∀ v ∈ X, ∀ x, c.ix x ≠ v) → ∀ v ∈ X, ∀ x, (refC c).ix x ≠ v := by
    intro c hv v hvX x e
    have e : sg (c.ix x) = v := e
    exact hv _ (cl v hvX).2.1 x (by rw [← e, (rho_ok _ (c.ixlt x)).2.2.2.2.2])
  have it : ∀ t, ∀ c : Conf N, (∀ v ∈ X, ∀ x, c.ix x ≠ v) → (∃ x, bk t (c.ix x) = r) → N < LIM := by
    intro t
    induction t with
    | zero =>
      rintro c hv ⟨x, hx⟩
      exact h N c (fun f hf => ⟨x, by rw [List.mem_singleton.mp hf]; exact hx⟩) hv
    | succ t ih =>
      rintro c hv ⟨x, hx⟩
      exact ih (rotC c) (hrot c hv) ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hx
  rw [reach, List.all_eq_true] at hO
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp (hO _ hx)
  rw [Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · exact it t c hv ⟨x, Nat.eq_of_beq_eq_true ht⟩
  · exact it t (refC c) (hsg c hv) ⟨x, Nat.eq_of_beq_eq_true ht⟩

/-! ### From sign words to configurations -/

def encodeBits : (k : ℕ) → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => (if f k then 2 ^ k else 0) + encodeBits k f

lemma encodeBits_lt (k : ℕ) (f : ℕ → Bool) : encodeBits k f < 2 ^ k := by
  induction k with
  | zero => simp [encodeBits]
  | succ k ih =>
    rw [encodeBits, pow_succ]
    split_ifs <;> omega

lemma testBit_encodeBits (f : ℕ → Bool) : ∀ k i, i < k → (encodeBits k f).testBit i = f i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [encodeBits]
    have hlt := encodeBits_lt k f
    by_cases hik : i = k
    · subst hik
      cases h : f i with
      | true => rw [if_pos rfl, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; rfl
      | false => rw [if_neg (by simp), zero_add, Nat.testBit_lt_two_pow hlt]
    · have hik' : i < k := by omega
      split_ifs
      · rw [Nat.testBit_two_pow_add_gt hik', ih i hik']
      · rw [zero_add, ih i hik']

/-- The set of directions that a sign word allows. -/
def msk (f : ℕ → Bool) : ℕ := encodeBits 30 (fun t => f t && f (t + 1))

lemma msk_bit (f : ℕ → Bool) {t : ℕ} (h : t < 30) : (msk f).testBit t = (f t && f (t + 1)) :=
  testBit_encodeBits _ 30 t h

lemma msk_congr {f g : ℕ → Bool} (h : ∀ t ≤ 30, f t = g t) : msk f = msk g := by
  have : ∀ k ≤ 30, encodeBits k (fun t => f t && f (t + 1)) = encodeBits k (fun t => g t && g (t + 1)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [encodeBits, h k (by omega), h (k + 1) (by omega)]
      rw [ih (by omega)]
  exact this 30 le_rfl

/-- The word with the first fifteen signs `c`. -/
def bc (c t : ℕ) : Bool :=
  bif Nat.blt t 15 then c.testBit t else bif Nat.blt t 30 then !(c.testBit (t - 15)) else c.testBit (t - 30)

def chg (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => chg f n + bif f n == f (n + 1) then 0 else 1

lemma chg_eq (f : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter (fun t => f t ≠ f (t + 1))).card = chg f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [Finset.sum_range_succ, ih, chg]
    cases f n <;> cases f (n + 1) <;> rfl

lemma chg_congr {f g : ℕ → Bool} (h : ∀ t ≤ 15, f t = g t) : chg f 15 = chg g 15 := by
  have : ∀ k ≤ 15, chg f k = chg g k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [chg, chg, ih (by omega), h k (by omega), h (k + 1) (by omega)]
  exact this 15 le_rfl

def look (m : ℕ) : ℕ → Bool
  | 0 => false
  | v + 1 => Nat.beq (W v) m || look m v

lemma look_spec (m : ℕ) : ∀ n, look m n = true → ∃ v < n, W v = m := by
  intro n
  induction n with
  | zero => intro h; simp [look] at h
  | succ n ih =>
    intro h
    rw [look, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, by omega, Nat.eq_of_beq_eq_true h⟩
    · obtain ⟨v, hv, e⟩ := ih h
      exact ⟨v, by omega, e⟩

/-- All words without isolated signs, sign by sign. -/
def go : ℕ → ℕ → ℕ → Bool
  | 0, _, c => ((bc c 12 != bc c 13) && (bc c 13 != bc c 14)) || ((bc c 13 != bc c 14) && (bc c 14 != bc c 15)) || ((bc c 14 != bc c 15) && (bc c 15 != bc c 16)) ||
      (!Nat.beq (chg (bc c) 15) GR || look (msk (bc c)) NW)
  | n + 1, i, c =>
    (Nat.ble 3 i && (c.testBit (i - 3) != c.testBit (i - 2)) && (c.testBit (i - 2) != c.testBit (i - 1))) ||
      (go n (i + 1) c && go n (i + 1) (2 ^ i + c))

set_option maxRecDepth 20000 in
lemma go_ok : go 15 0 0 = true := by decide +kernel

lemma go_spec {f : ℕ → Bool} (anti : ∀ t, f (t + 15) = !(f t))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (gr : chg f 15 = GR) :
    ∀ n i c, i + n = 15 → c < 2 ^ i → (∀ t < i, f t = c.testBit t) → go n i c = true →
      ∃ v < NW, W v = msk f := by
  intro n
  induction n with
  | zero =>
    intro i c hi hc hf h
    obtain rfl : i = 15 := by omega
    have e : ∀ t ≤ 30, f t = bc c t := by
      intro t ht
      rw [bc]
      by_cases h1 : t < 15
      · rw [show Nat.blt t 15 = true from Nat.ble_eq_true_of_le h1, cond_true, hf t h1]
      · rw [show Nat.blt t 15 = false by
          rw [Bool.eq_false_iff]; exact fun h => h1 (Nat.le_of_ble_eq_true h), cond_false]
        by_cases h2 : t < 30
        · rw [show Nat.blt t 30 = true from Nat.ble_eq_true_of_le h2, cond_true, ← hf _ (by omega),
            ← anti, show t - 15 + 15 = t by omega]
        · obtain rfl : t = 30 := by omega
          rw [show Nat.blt 30 30 = false from rfl, cond_false, show 30 = 0 + 15 + 15 from rfl, anti,
            anti, Bool.not_not]
          exact hf 0 (by omega)
    rw [go, ← msk_congr e, ← chg_congr (fun t ht => e t (by omega)), gr, Bool.or_eq_true,
      Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, ← e 12 (by omega), ← e 13 (by omega), ← e 14 (by omega), ← e 15 (by omega),
      ← e 16 (by omega), Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, bne_iff_ne,
      bne_iff_ne, bne_iff_ne] at h
    rcases h with ((h | h) | h) | h | h
    · exact (h.2 (isl 12 h.1)).elim
    · exact (h.2 (isl 13 h.1)).elim
    · exact (h.2 (isl 14 h.1)).elim
    · simp at h
    · exact look_spec _ _ h
  | succ n ih =>
    intro i c hi hc hf h
    rw [go, Bool.or_eq_true] at h
    rcases h with h | h
    · exfalso
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have h1 : 3 ≤ i := Nat.le_of_ble_eq_true h1
      rw [bne_iff_ne] at h2 h3
      rw [← hf _ (by omega), ← hf _ (by omega)] at h2 h3
      have := isl (i - 3)
      rw [show i - 3 + 1 = i - 2 by omega, show i - 3 + 2 = i - 1 by omega] at this
      exact h3 (this h2)
    · rw [Bool.and_eq_true] at h
      cases hb : f i with
      | false =>
        refine ih (i + 1) c (by omega) (by rw [pow_succ]; omega) ?_ h.1
        intro t ht
        by_cases hti : t = i
        · subst hti; rw [hb, Nat.testBit_lt_two_pow hc]
        · exact hf t (by omega)
      | true =>
        refine ih (i + 1) (2 ^ i + c) (by omega) (by rw [pow_succ]; omega) ?_ h.2
        intro t ht
        by_cases hti : t = i
        · subst hti; rw [hb, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hc]; rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega)]
          exact hf t (by omega)

structure Hyp {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) : Prop where
  bd : ∀ x y, x ≠ y → d x y < 30
  rev : ∀ x y, x ≠ y → d y x = (d x y + 15) % 30
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x)
  anti : ∀ x t, b x (t + 15) = !(b x t)
  isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)
  fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true
  gr : ∀ x, ((Finset.range 15).filter (fun t => b x t ≠ b x (t + 1))).card = GR

lemma conf {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) :
    ∃ c : Conf N, ∀ x, W (c.ix x) = msk (b x) := by
  have ex : ∀ x, ∃ v < NW, W v = msk (b x) := fun x =>
    go_spec (h.anti x) (h.isl x) ((chg_eq _ _).symm.trans (h.gr x)) 15 0 0 rfl (by norm_num)
      (fun t ht => by omega) go_ok
  choose ix hlt hW using ex
  have mem : ∀ x y, x ≠ y → (W (ix x)).testBit (d x y) = true := by
    intro x y hxy
    rw [hW, msk_bit _ (h.bd x y hxy), (h.fit x y hxy).1, (h.fit x y hxy).2]; rfl
  refine ⟨⟨ix, d, hlt, ?_, h.bd, h.rev, mem, h.tri⟩, hW⟩
  intro x y hxy
  by_contra hne
  have h1 := mem x y hne
  rw [hxy, hW, msk_bit _ (h.bd x y hne), Bool.and_eq_true] at h1
  have h2 := (h.fit y x (Ne.symm hne)).1
  rw [h.rev x y hne] at h2
  have h3 := h.anti y (d x y)
  have b1 := h.bd x y hne
  by_cases h15 : d x y < 15
  · rw [Nat.mod_eq_of_lt (by omega), h3, h1.1] at h2
    simp at h2
  · have h4 := h.anti y (d x y - 15)
    rw [show d x y - 15 + 15 = d x y by omega, h1.1] at h4
    rw [show (d x y + 15) % 30 = d x y - 15 by omega] at h2
    rw [h2] at h4
    simp at h4

lemma per {f : ℕ → Bool} (anti : ∀ t, f (t + 15) = !(f t)) (t : ℕ) : f (t + 30) = f t := by
  rw [show t + 30 = t + 15 + 15 by ring, anti, anti, Bool.not_not]

/-- The word `v` has the set of directions `c`, up to rotation. -/
def same (v c r : ℕ) : Bool :=
  (List.range 30).all (fun t => (W v).testBit ((r + t) % 30) == c.testBit t)

lemma same_has {f : ℕ → Bool} (anti : ∀ t, f (t + 15) = !(f t)) {v : ℕ} (hW : W v = msk f) {r : ℕ} (hr : r < 30)
    (c : ℕ) : same v c r = true ↔ ∀ t < 30, (f (r + t) && f (r + t + 1)) = c.testBit t := by
  have e : ∀ t < 30, (W v).testBit ((r + t) % 30) = (f (r + t) && f (r + t + 1)) := by
    intro t ht
    rw [hW, msk_bit _ (Nat.mod_lt _ (by norm_num))]
    by_cases h : r + t < 30
    · rw [Nat.mod_eq_of_lt h]
    · have p0 := per anti (r + t - 30)
      have p1 := per anti (r + t - 30 + 1)
      rw [show r + t - 30 + 30 = r + t by omega] at p0
      rw [show r + t - 30 + 1 + 30 = r + t + 1 by omega] at p1
      rw [show (r + t) % 30 = r + t - 30 by omega, p0, p1]
  rw [same, List.all_eq_true]
  constructor
  · intro h t ht
    rw [← e t ht]
    exact beq_iff_eq.mp (h t (List.mem_range.mpr ht))
  · intro h t ht
    rw [e t (List.mem_range.mp ht), h t (List.mem_range.mp ht)]
    exact beq_self_eq_true _

def covers (O C : List ℕ) : Bool := O.all (fun v => C.any (fun c => (List.range 30).any (fun r => same v c r)))

def inside (O C : List ℕ) : Bool :=
  (List.range NW).all (fun v => O.contains v || C.all (fun c => (List.range 30).all (fun r => !same v c r)))

lemma avoid {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) {c : Conf N}
    (hc : ∀ x, W (c.ix x) = msk (b x)) {O C : List ℕ} (hO : covers O C = true)
    (hn : ∀ k ∈ C, ¬ ∃ x, ∃ r < 30, ∀ t < 30, (b x (r + t) && b x (r + t + 1)) = k.testBit t) :
    ∀ v ∈ O, ∀ x, c.ix x ≠ v := by
  intro v hv x e
  rw [covers, List.all_eq_true] at hO
  obtain ⟨k, hk, h1⟩ := List.any_eq_true.mp (hO v hv)
  obtain ⟨r, hr, h2⟩ := List.any_eq_true.mp h1
  have hr := List.mem_range.mp hr
  rw [← e] at h2
  exact hn k hk ⟨x, r, hr, (same_has (h.anti x) (hc x) hr k).mp h2⟩

lemma occurs {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) {c : Conf N}
    (hc : ∀ x, W (c.ix x) = msk (b x)) {O C : List ℕ} (hO : inside O C = true)
    (hn : ∃ k ∈ C, ∃ x, ∃ r < 30, ∀ t < 30, (b x (r + t) && b x (r + t + 1)) = k.testBit t) :
    ∃ x, c.ix x ∈ O := by
  obtain ⟨k, hk, x, r, hr, h1⟩ := hn
  refine ⟨x, ?_⟩
  rw [inside, List.all_eq_true] at hO
  have h2 := hO _ (List.mem_range.mpr (c.ixlt x))
  rw [Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true] at h2
  rcases h2 with h2 | h2
  · exact h2
  · have h3 := List.all_eq_true.mp (h2 k hk) r (List.mem_range.mpr hr)
    rw [(same_has (h.anti x) (hc x) hr k).mpr h1] at h3
    simp at h3

def st0 : List (List ℕ) := [[0,1,30,60,90,120], [0,30,60,89,90,120,209,269,299,389], [0,30,89,90,119,120,209,239,299,329,389,419], [0,30,59,89,119,120,179,209,239,359,389,419], [0,59,89,119,120,149,359,389,419,449], [0,29,59,89,119,149], [1,30,60,90,120,121,330,360,390,420], [1,30,31,60,90,121,150,180,210,330,360,390], [30,60,90,120,209,269,299,330,360,389,390,420,580,659,719,749], [30,60,90,150,180,209,210,269,299,330,360,390,479,539,569,659,719,749], [30,90,120,209,239,299,329,330,389,390,419,420,485,520,580,659,689,749], [30,90,150,209,210,239,299,329,330,390,455,479,485,509,569,659,689,749], [30,120,179,209,239,330,359,389,419,420,520,580,622,659,689,700], [30,150,179,209,239,323,330,479,509,622,659,689], [1,31,60,90,91,121,180,210,270,300,360,390], [1,31,60,61,91,121,180,240,270,360], [60,90,180,210,269,270,299,300,360,390,539,569,599,629,719,749], [60,180,240,269,270,360,439,539,599,719], [1,2,31,61,91,121], [90,156,210,299,300,329,390,455,485,569,629,749], [120,250,359,389,419,420,449,520,580,700], [31,121,150,180,210,330,331,360,390,421,521,581,623,630,660,701], [31,150,151,180,210,324,331,450,480,623,630,660], [150,180,210,330,360,390,479,521,539,551,563,569,581,611,623,630,659,660,678,701,719,731,749,755], [150,180,210,234,324,450,479,480,504,539,563,569,623,630,660,678,684,755], [150,210,330,390,455,461,479,485,509,521,545,551,563,569,623,641,659,660,689,701,731,743,749,755], [150,210,234,324,414,455,479,480,509,515,545,563,569,623,660,684,743,755], [150,293,323,330,479,509,563,592,622,623,641,659,689,701,731,743], [114,150,234,293,323,324,414,479,509,563,623,743], [31,91,121,180,210,270,300,331,360,390,391,421,486,521,581,630,660,720], [31,91,151,180,210,211,270,300,331,391,450,456,480,486,540,630,660,720], [31,61,91,121,180,240,270,331,360,361,391,421,581,630,690,720], [31,61,91,151,180,181,211,240,270,331,361,391,450,510,540,630,690,720], [180,210,270,300,360,390,486,521,539,551,569,581,599,611,629,630,648,660,666,678,719,720,749,755], [180,210,270,300,450,456,480,486,504,539,540,569,599,629,630,636,648,660,666,678,684,720,738,755], [180,240,270,349,360,439,539,581,599,611,630,648,678,690,719,720], [180,240,270,349,409,439,450,504,510,539,540,599,630,648,678,690,720,738], [2,31,61,91,121,122,331,361,391,421], [2,31,32,61,91,122,151,181,211,331,361,391], [156,210,216,300,390,455,461,485,486,521,545,551,569,629,660,666,749,755], [156,186,210,216,300,455,456,480,486,515,545,569,629,636,660,666,684,755], [61,91,181,211,240,270,271,301,361,391,510,540,570,600,690,720], [61,181,240,241,271,361,440,510,570,690], [240,270,349,379,409,439,510,540,570,599,600,648,690,708,720,738], [140,240,349,379,409,439,440,510,570,690], [2,32,61,91,92,122,181,211,271,301,361,391], [2,32,61,62,92,122,181,241,271,361], [2,3,32,62,92,122], [91,157,211,270,300,301,391,456,486,540,600,720], [157,270,300,337,456,486,540,599,600,629,636,648,666,708,720,738], [37,156,157,186,216,300,337,456,486,629,636,666], [121,251,330,360,390,420,421,521,581,701], [251,281,330,360,390,420,521,551,580,581,611,659,701,719,731,749], [191,251,281,330,390,420,461,485,520,521,551,580,641,659,689,701,731,749], [191,251,281,330,371,420,520,580,592,622,641,659,689,700,701,731], [71,191,250,251,281,371,420,520,580,700], [151,294,324,331,450,480,564,593,623,624,630,642,660,702,732,744], [115,151,235,294,324,325,415,450,480,564,624,744], [204,234,294,324,450,474,480,498,504,533,563,564,593,623,630,642,654,660,672,678,684,732,744,755], [55,115,175,204,234,235,294,324,355,415,450,474,480,504,564,654,684,744], [204,234,294,324,384,414,480,515,533,545,563,575,593,605,623,642,654,660,672,684,713,743,744,755], [55,115,145,204,234,294,324,355,384,414,415,445,480,515,575,654,684,744], [84,114,204,234,263,293,294,324,384,414,533,563,593,623,713,743], [25,55,84,114,115,145,204,234,294,324,384,414], [151,211,331,391,450,456,462,480,486,522,540,546,552,564,624,630,642,660,661,702,720,732,744,750], [151,211,235,325,415,450,456,480,481,516,540,546,564,624,661,685,744,750], [151,181,211,331,361,391,450,510,522,540,552,564,582,612,624,630,631,661,679,690,702,720,732,750], [151,181,211,235,325,450,451,481,505,510,540,564,624,631,661,679,685,750], [450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750,755], [175,235,355,415,450,456,474,480,504,516,540,546,558,564,618,636,654,684,685,696,726,738,744,750], [169,229,349,409,450,468,474,498,504,510,540,552,558,564,612,630,648,678,679,690,720,732,738,750], [175,229,235,319,409,450,474,504,505,510,540,558,564,618,679,685,738,750], [32,122,151,181,211,331,332,361,391,422,522,582,624,631,661,702], [32,151,152,181,211,325,332,451,481,624,631,661], [186,216,276,306,456,462,480,486,492,515,545,546,575,605,636,642,654,660,666,672,684,726,744,755], [186,246,276,355,415,445,456,480,515,516,546,575,636,654,684,696,726,744], [181,211,271,301,361,391,487,510,522,540,552,570,582,600,612,631,649,661,667,679,690,720,721,750], [181,211,271,301,451,457,481,487,505,510,540,541,570,600,631,637,649,661,667,679,685,721,739,750], [181,241,271,350,361,440,510,570,582,612,631,649,679,690,691,721], [181,241,271,350,410,440,451,505,510,511,541,570,631,649,679,691,721,739], [169,199,229,349,379,409,468,510,528,540,552,558,570,600,612,648,649,667,679,690,708,720,738,750], [199,229,289,319,379,409,505,510,528,540,558,570,588,600,618,637,649,667,679,685,708,738,739,750], [50,140,169,199,229,349,350,379,409,440,510,570,612,649,679,690], [50,110,140,199,229,289,319,350,379,409,410,440,505,510,570,649,679,739], [32,92,122,181,211,271,301,332,361,391,392,422,487,522,582,631,661,721], [32,92,152,181,211,212,271,301,332,392,451,457,481,487,541,631,661,721], [32,62,92,122,181,241,271,332,361,362,392,422,582,631,691,721], [32,62,92,152,181,182,212,241,271,332,362,392,451,511,541,631,691,721], [3,32,62,92,122,123,332,362,392,422], [3,32,33,62,92,123,152,182,212,332,362,392], [157,211,217,301,391,456,462,486,487,522,540,546,552,600,661,667,720,750], [157,187,211,217,301,456,457,481,487,516,540,546,600,637,661,667,685,750], [157,217,337,397,456,462,468,486,492,528,540,546,552,558,600,636,648,666,667,708,720,726,738,750], [157,187,217,337,367,397,456,516,528,540,546,558,588,600,618,636,637,667,685,696,708,726,738,750], [37,97,157,186,216,217,276,306,337,397,456,462,486,492,546,636,666,726], [37,67,97,157,186,187,217,246,276,337,367,397,456,516,546,636,696,726], [241,271,350,380,410,440,511,541,570,571,601,649,691,709,721,739], [141,241,350,380,410,440,441,511,571,691], [50,80,110,140,199,259,289,350,379,380,410,440,570,649,709,739], [21,50,80,110,140,141,350,380,410,440], [62,92,182,212,241,271,272,302,362,392,511,541,571,601,691,721], [62,182,241,242,272,362,441,511,571,691], [3,33,62,92,93,123,182,212,272,302,362,392], [3,33,62,63,93,123,182,242,272,362], [3,4,33,63,93,123], [158,271,301,338,457,487,541,570,600,601,637,649,667,709,721,739], [199,259,289,338,379,428,528,570,588,600,637,649,667,708,709,739], [92,158,212,271,301,302,392,457,487,541,601,721], [38,157,158,187,217,301,338,457,487,600,637,667], [38,128,157,187,217,337,338,367,397,428,528,588,600,637,667,708], [8,37,38,67,97,128,157,187,217,337,367,397], [192,252,282,331,372,421,521,581,593,623,630,642,660,701,702,732], [192,222,282,312,372,402,498,521,533,551,563,581,593,611,623,630,642,660,672,678,701,731,732,755], [162,192,222,342,372,402,461,521,533,545,551,563,593,605,623,641,642,660,672,701,713,731,743,755], [263,293,342,372,402,432,533,563,592,593,623,641,701,713,731,743], [192,252,282,331,391,421,462,486,521,522,552,581,630,642,660,702,720,732], [252,282,331,361,391,421,522,552,581,582,612,630,690,702,720,732], [192,222,282,312,462,468,486,492,498,521,551,552,581,611,630,642,648,660,666,672,678,720,732,755], [169,282,312,349,468,498,552,581,611,612,630,648,678,690,720,732], [122,252,331,361,391,421,422,522,582,702], [162,192,216,222,306,461,462,486,492,521,545,551,605,642,660,666,672,755], [72,192,251,252,282,372,421,521,581,701], [72,102,192,222,251,281,282,312,372,402,521,551,581,611,701,731], [42,72,102,162,191,192,222,251,281,342,372,402,461,521,551,641,701,731], [42,72,102,132,191,251,281,342,371,372,402,432,592,641,701,731], [12,42,71,72,102,132,191,251,281,371], [85,115,205,235,264,294,295,325,385,415,534,564,594,624,714,744], [26,56,85,115,116,146,205,235,295,325,385,415], [55,85,115,175,204,205,235,264,294,355,385,415,474,534,564,654,714,744], [26,55,56,85,115,146,175,205,235,355,385,415], [55,85,115,145,204,264,294,355,384,385,415,445,575,654,714,744], [26,55,85,115,145,146,355,385,415,445], [25,55,84,85,115,145,204,264,294,384], [25,26,55,85,115,145], [205,235,295,325,385,415,481,516,534,546,564,576,594,606,624,643,655,661,673,685,714,744,745,750], [56,116,146,205,235,295,325,356,385,415,416,446,481,516,576,655,685,745], [205,235,295,325,451,475,481,499,505,534,564,565,594,624,631,643,655,661,673,679,685,733,745,750], [56,116,176,205,235,236,295,325,356,416,451,475,481,505,565,655,685,745], [175,205,235,355,385,415,474,516,534,546,558,564,576,606,618,654,655,673,685,696,714,726,744,750], [56,146,175,205,235,355,356,385,415,446,516,576,618,655,685,696], [175,205,229,235,319,474,475,499,505,534,558,564,618,655,673,679,685,750], [56,175,176,205,235,319,356,475,505,618,655,685], [152,295,325,332,451,481,565,594,624,625,631,643,661,703,733,745], [116,152,236,295,325,326,416,451,481,565,625,745], [246,276,355,385,415,445,516,546,575,576,606,654,696,714,726,744], [146,246,355,385,415,445,446,516,576,696], [451,457,463,469,475,481,487,493,499,505,541,547,553,559,565,631,637,643,649,655,661,667,673,679,685,721,727,733,739,745,750,751], [176,236,356,416,451,457,475,481,505,517,541,547,559,565,619,637,655,685,686,697,727,739,745,751], [170,230,350,410,451,469,475,499,505,511,541,553,559,565,613,631,649,679,680,691,721,733,739,751], [176,230,236,320,410,451,475,505,506,511,541,559,565,619,680,686,739,751], [199,229,289,319,469,475,493,499,505,528,558,559,588,618,637,649,655,667,673,679,685,727,739,750], [176,289,319,356,475,505,559,588,618,619,637,655,685,697,727,739], [50,110,170,199,229,230,289,319,350,410,469,475,499,505,559,649,679,739], [110,176,230,289,319,320,410,475,505,559,619,739], [152,212,332,392,451,457,463,481,487,523,541,547,553,565,625,631,643,661,662,703,721,733,745,751], [152,212,236,326,416,451,457,481,482,517,541,547,565,625,662,686,745,751], [152,182,212,332,362,392,451,511,523,541,553,565,583,613,625,631,632,662,680,691,703,721,733,751], [152,182,212,236,326,451,452,482,506,511,541,565,625,632,662,680,686,751], [33,123,152,182,212,332,333,362,392,423,523,583,625,632,662,703], [33,152,153,182,212,326,333,452,482,625,632,662], [187,217,277,307,457,463,481,487,493,516,546,547,576,606,637,643,655,661,667,673,685,727,745,750], [187,247,277,356,416,446,457,481,516,517,547,576,637,655,685,697,727,745], [187,217,277,307,367,397,493,516,528,546,558,576,588,606,618,637,655,667,673,685,696,726,727,750], [187,247,277,356,367,446,516,576,588,618,637,655,685,696,697,727], [67,97,187,217,246,276,277,307,367,397,516,546,576,606,696,726], [67,187,246,247,277,367,446,516,576,696], [170,200,230,350,380,410,469,511,529,541,553,559,571,601,613,649,650,668,680,691,709,721,739,751], [200,230,290,320,380,410,506,511,529,541,559,571,589,601,619,638,650,668,680,686,709,739,740,751], [51,141,170,200,230,350,351,380,410,441,511,571,613,650,680,691], [51,111,141,200,230,290,320,351,380,410,411,441,506,511,571,650,680,740], [50,80,110,170,199,200,230,259,289,350,380,410,469,529,559,649,709,739], [80,110,200,230,259,289,290,320,380,410,529,559,589,619,709,739], [21,50,51,80,110,141,170,200,230,350,380,410], [21,51,80,110,111,141,200,230,290,320,380,410], [182,212,272,302,362,392,488,511,523,541,553,571,583,601,613,632,650,662,668,680,691,721,722,751], [182,212,272,302,452,458,482,488,506,511,541,542,571,601,632,638,650,662,668,680,686,722,740,751], [182,242,272,351,362,441,511,571,583,613,632,650,680,691,692,722], [182,242,272,351,411,441,452,506,511,512,542,571,632,650,680,692,722,740], [33,93,123,182,212,272,302,333,362,392,393,423,488,523,583,632,662,722], [33,93,153,182,212,213,272,302,333,393,452,458,482,488,542,632,662,722], [33,63,93,123,182,242,272,333,362,363,393,423,583,632,692,722], [33,63,93,153,182,183,213,242,272,333,363,393,452,512,542,632,692,722], [4,33,63,93,123,124,333,363,393,423], [4,33,34,63,93,124,153,183,213,333,363,393], [158,218,338,398,457,463,469,487,493,529,541,547,553,559,601,637,649,667,668,709,721,727,739,751], [158,188,218,338,368,398,457,517,529,541,547,559,589,601,619,637,638,668,686,697,709,727,739,751], [199,259,289,338,398,428,469,493,528,529,559,588,637,649,667,709,727,739], [259,289,338,368,398,428,529,559,588,589,619,637,697,709,727,739], [158,212,218,302,392,457,463,487,488,523,541,547,553,601,662,668,721,751], [158,188,212,218,302,457,458,482,488,517,541,547,601,638,662,668,686,751], [38,98,158,187,217,218,277,307,338,398,457,463,487,493,547,637,667,727], [38,68,98,158,187,188,218,247,277,338,368,398,457,517,547,637,697,727], [38,98,128,187,217,277,307,338,367,397,398,428,493,528,588,637,667,727], [38,68,98,128,187,247,277,338,367,368,398,428,588,637,697,727], [8,38,67,97,98,128,187,217,277,307,367,397], [8,38,67,68,98,128,187,247,277,367], [51,81,111,141,200,260,290,351,380,381,411,441,571,650,710,740], [22,51,81,111,141,142,351,381,411,441], [21,51,80,81,111,141,200,260,290,380], [21,22,51,81,111,141]]

def st1 : List (List ℕ) := [[242,272,351,381,411,441,512,542,571,572,602,650,692,710,722,740], [142,242,351,381,411,441,442,512,572,692], [63,93,183,213,242,272,273,303,363,393,512,542,572,602,692,722], [63,183,242,243,273,363,442,512,572,692], [4,34,63,93,94,124,183,213,273,303,363,393], [4,34,63,64,94,124,183,243,273,363], [4,5,34,64,94,124], [200,260,290,339,380,429,529,571,589,601,638,650,668,709,710,740], [80,200,259,260,290,380,429,529,589,709], [159,272,302,339,458,488,542,571,601,602,638,650,668,710,722,740], [93,159,213,272,302,303,393,458,488,542,602,722], [39,129,158,188,218,338,339,368,398,429,529,589,601,638,668,709], [129,259,338,368,398,428,429,529,589,709], [39,158,159,188,218,302,339,458,488,601,638,668], [9,38,39,68,98,129,158,188,218,338,368,398], [9,38,68,98,128,129,338,368,398,428], [8,9,38,68,98,128], [264,294,343,373,403,433,534,564,593,594,624,642,702,714,732,744], [204,264,294,343,403,433,474,498,533,534,564,593,642,654,672,714,732,744], [204,264,294,343,384,433,533,575,593,605,642,654,672,713,714,744], [84,204,263,264,294,384,433,533,593,713], [163,193,223,343,373,403,462,522,534,546,552,564,594,606,624,642,643,661,673,702,714,732,744,750], [193,223,283,313,373,403,499,522,534,552,564,582,594,612,624,631,643,661,673,679,702,732,733,750], [163,223,343,403,462,468,474,492,498,534,546,552,558,564,606,642,654,672,673,714,726,732,744,750], [169,223,229,313,403,468,474,498,499,534,552,558,564,612,673,679,732,750], [193,253,283,332,373,422,522,582,594,624,631,643,661,702,703,733], [163,276,306,343,462,492,546,575,605,606,642,654,672,714,726,744], [193,223,283,313,463,469,487,493,499,522,552,553,582,612,631,643,649,661,667,673,679,721,733,750], [170,283,313,350,469,499,553,582,612,613,631,649,679,691,721,733], [169,199,223,229,313,468,469,493,499,528,552,558,612,649,667,673,679,750], [50,169,170,199,229,313,350,469,499,612,649,679], [193,253,283,332,392,422,463,487,522,523,553,582,631,643,661,703,721,733], [253,283,332,362,392,422,523,553,582,583,613,631,691,703,721,733], [123,253,332,362,392,422,423,523,583,703], [163,193,217,223,307,462,463,487,493,522,546,552,606,643,661,667,673,750], [163,217,223,307,397,462,468,492,493,528,546,552,558,606,667,673,726,750], [97,163,217,276,306,307,397,462,492,546,606,726], [43,73,103,133,192,252,282,343,372,373,403,433,593,642,702,732], [43,103,133,192,222,282,312,343,372,402,403,433,498,533,593,642,672,732], [43,133,162,192,222,342,343,372,402,433,533,593,605,642,672,713], [133,263,342,372,402,432,433,533,593,713], [43,73,103,163,192,193,223,252,282,343,373,403,462,522,552,642,702,732], [73,103,193,223,252,282,283,313,373,403,522,552,582,612,702,732], [43,103,163,192,222,223,282,312,343,403,462,468,492,498,552,642,672,732], [103,169,223,282,312,313,403,468,498,552,612,732], [73,193,252,253,283,373,422,522,582,702], [43,162,163,192,222,306,343,462,492,605,642,672], [13,43,72,73,103,133,192,252,282,372], [13,43,72,102,103,133,192,222,282,312,372,402], [13,42,43,72,102,133,162,192,222,342,372,402], [13,42,72,102,132,133,342,372,402,432], [12,13,42,72,102,132], [26,56,85,86,116,146,205,265,295,385], [26,27,56,86,116,146], [56,86,116,146,205,265,295,356,385,386,416,446,576,655,715,745], [27,56,86,116,146,147,356,386,416,446], [56,86,116,176,205,206,236,265,295,356,386,416,475,535,565,655,715,745], [27,56,57,86,116,147,176,206,236,356,386,416], [86,116,206,236,265,295,296,326,386,416,535,565,595,625,715,745], [27,57,86,116,117,147,206,236,296,326,386,416], [176,206,236,356,386,416,475,517,535,547,559,565,577,607,619,655,656,674,686,697,715,727,745,751], [57,147,176,206,236,356,357,386,416,447,517,577,619,656,686,697], [176,206,230,236,320,475,476,500,506,535,559,565,619,656,674,680,686,751], [57,176,177,206,236,320,357,476,506,619,656,686], [206,236,296,326,386,416,482,517,535,547,565,577,595,607,625,644,656,662,674,686,715,745,746,751], [57,117,147,206,236,296,326,357,386,416,417,447,482,517,577,656,686,746], [206,236,296,326,452,476,482,500,506,535,565,566,595,625,632,644,656,662,674,680,686,734,746,751], [57,117,177,206,236,237,296,326,357,417,452,476,482,506,566,656,686,746], [153,296,326,333,452,482,566,595,625,626,632,644,662,704,734,746], [117,153,237,296,326,327,417,452,482,566,626,746], [247,277,356,386,416,446,517,547,576,577,607,655,697,715,727,745], [147,247,356,386,416,446,447,517,577,697], [200,230,290,320,470,476,494,500,506,529,559,560,589,619,638,650,656,668,674,680,686,728,740,751], [177,290,320,357,476,506,560,589,619,620,638,656,686,698,728,740], [51,111,171,200,230,231,290,320,351,411,470,476,500,506,560,650,680,740], [111,177,231,290,320,321,411,476,506,560,620,740], [452,458,464,470,476,482,488,494,500,506,542,548,554,560,566,632,638,644,650,656,662,668,674,680,686,722,728,734,740,746,751,752], [177,237,357,417,452,458,476,482,506,518,542,548,560,566,620,638,656,686,687,698,728,740,746,752], [171,231,351,411,452,470,476,500,506,512,542,554,560,566,614,632,650,680,681,692,722,734,740,752], [177,231,237,321,411,452,476,506,507,512,542,560,566,620,681,687,740,752], [153,213,333,393,452,458,464,482,488,524,542,548,554,566,626,632,644,662,663,704,722,734,746,752], [153,213,237,327,417,452,458,482,483,518,542,548,566,626,663,687,746,752], [153,183,213,333,363,393,452,512,524,542,554,566,584,614,626,632,633,663,681,692,704,722,734,752], [153,183,213,237,327,452,453,483,507,512,542,566,626,633,663,681,687,752], [34,124,153,183,213,333,334,363,393,424,524,584,626,633,663,704], [34,153,154,183,213,327,334,453,483,626,633,663], [188,218,278,308,368,398,494,517,529,547,559,577,589,607,619,638,656,668,674,686,697,727,728,751], [188,248,278,357,368,447,517,577,589,619,638,656,686,697,698,728], [188,218,278,308,458,464,482,488,494,517,547,548,577,607,638,644,656,662,668,674,686,728,746,751], [188,248,278,357,417,447,458,482,517,518,548,577,638,656,686,698,728,746], [68,98,188,218,247,277,278,308,368,398,517,547,577,607,697,727], [68,188,247,248,278,368,447,517,577,697], [51,81,111,171,200,201,231,260,290,351,381,411,470,530,560,650,710,740], [81,111,201,231,260,290,291,321,381,411,530,560,590,620,710,740], [22,51,52,81,111,142,171,201,231,351,381,411], [22,52,81,111,112,142,201,231,291,321,381,411], [171,201,231,351,381,411,470,512,530,542,554,560,572,602,614,650,651,669,681,692,710,722,740,752], [201,231,291,321,381,411,507,512,530,542,560,572,590,602,620,639,651,669,681,687,710,740,741,752], [52,142,171,201,231,351,352,381,411,442,512,572,614,651,681,692], [52,112,142,201,231,291,321,352,381,411,412,442,507,512,572,651,681,741], [183,213,273,303,363,393,489,512,524,542,554,572,584,602,614,633,651,663,669,681,692,722,723,752], [183,213,273,303,453,459,483,489,507,512,542,543,572,602,633,639,651,663,669,681,687,723,741,752], [183,243,273,352,363,442,512,572,584,614,633,651,681,692,693,723], [183,243,273,352,412,442,453,507,512,513,543,572,633,651,681,693,723,741], [34,94,124,183,213,273,303,334,363,393,394,424,489,524,584,633,663,723], [34,94,154,183,213,214,273,303,334,394,453,459,483,489,543,633,663,723], [34,64,94,124,183,243,273,334,363,364,394,424,584,633,693,723], [34,64,94,154,183,184,214,243,273,334,364,394,453,513,543,633,693,723], [5,34,64,94,124,125,334,364,394,424], [5,34,35,64,94,125,154,184,214,334,364,394], [200,260,290,339,399,429,470,494,529,530,560,589,638,650,668,710,728,740], [260,290,339,369,399,429,530,560,589,590,620,638,698,710,728,740], [159,219,339,399,458,464,470,488,494,530,542,548,554,560,602,638,650,668,669,710,722,728,740,752], [159,189,219,339,369,399,458,518,530,542,548,560,590,602,620,638,639,669,687,698,710,728,740,752], [159,213,219,303,393,458,464,488,489,524,542,548,554,602,663,669,722,752], [159,189,213,219,303,458,459,483,489,518,542,548,602,639,663,669,687,752], [39,99,129,188,218,278,308,339,368,398,399,429,494,529,589,638,668,728], [39,69,99,129,188,248,278,339,368,369,399,429,589,638,698,728], [39,99,159,188,218,219,278,308,339,399,458,464,488,494,548,638,668,728], [39,69,99,159,188,189,219,248,278,339,369,399,458,518,548,638,698,728], [9,39,68,98,99,129,188,218,278,308,368,398], [9,39,68,69,99,129,188,248,278,368], [22,52,81,82,112,142,201,261,291,381], [22,23,52,82,112,142], [52,82,112,142,201,261,291,352,381,382,412,442,572,651,711,741], [23,52,82,112,142,143,352,382,412,442], [243,273,352,382,412,442,513,543,572,573,603,651,693,711,723,741], [143,243,352,382,412,442,443,513,573,693], [64,94,184,214,243,273,274,304,364,394,513,543,573,603,693,723], [64,184,243,244,274,364,443,513,573,693], [5,35,64,94,95,125,184,214,274,304,364,394], [5,35,64,65,95,125,184,244,274,364], [5,6,35,65,95,125], [81,201,260,261,291,381,430,530,590,710], [201,261,291,340,381,430,530,572,590,602,639,651,669,710,711,741], [160,273,303,340,459,489,543,572,602,603,639,651,669,711,723,741], [94,160,214,273,303,304,394,459,489,543,603,723], [130,260,339,369,399,429,430,530,590,710], [40,130,159,189,219,339,340,369,399,430,530,590,602,639,669,710], [40,159,160,189,219,303,340,459,489,602,639,669], [10,39,69,99,129,130,339,369,399,429], [10,39,40,69,99,130,159,189,219,339,369,399], [9,10,39,69,99,129], [85,205,264,265,295,385,434,534,594,714], [205,265,295,344,385,434,534,576,594,606,643,655,673,714,715,745], [205,265,295,344,404,434,475,499,534,535,565,594,643,655,673,715,733,745], [265,295,344,374,404,434,535,565,594,595,625,643,703,715,733,745], [164,224,344,404,463,469,475,493,499,535,547,553,559,565,607,643,655,673,674,715,727,733,745,751], [170,224,230,314,404,469,475,499,500,535,553,559,565,613,674,680,733,751], [164,194,224,344,374,404,463,523,535,547,553,565,595,607,625,643,644,662,674,703,715,733,745,751], [194,224,284,314,374,404,500,523,535,553,565,583,595,613,625,632,644,662,674,680,703,733,734,751], [194,254,284,333,374,423,523,583,595,625,632,644,662,703,704,734], [164,277,307,344,463,493,547,576,606,607,643,655,673,715,727,745], [170,200,224,230,314,469,470,494,500,529,553,559,613,650,668,674,680,751], [51,170,171,200,230,314,351,470,500,613,650,680], [194,224,284,314,464,470,488,494,500,523,553,554,583,613,632,644,650,662,668,674,680,722,734,751], [171,284,314,351,470,500,554,583,613,614,632,650,680,692,722,734], [194,254,284,333,393,423,464,488,523,524,554,583,632,644,662,704,722,734], [254,284,333,363,393,423,524,554,583,584,614,632,692,704,722,734], [124,254,333,363,393,423,424,524,584,704], [164,218,224,308,398,463,469,493,494,529,547,553,559,607,668,674,727,751], [164,194,218,224,308,463,464,488,494,523,547,553,607,644,662,668,674,751], [98,164,218,277,307,308,398,463,493,547,607,727], [134,264,343,373,403,433,434,534,594,714], [44,134,163,193,223,343,344,373,403,434,534,594,606,643,673,714], [44,104,134,193,223,283,313,344,373,403,404,434,499,534,594,643,673,733], [44,74,104,134,193,253,283,344,373,374,404,434,594,643,703,733], [44,104,164,193,223,224,283,313,344,404,463,469,493,499,553,643,673,733], [104,170,224,283,313,314,404,469,499,553,613,733], [44,74,104,164,193,194,224,253,283,344,374,404,463,523,553,643,703,733], [74,104,194,224,253,283,284,314,374,404,523,553,583,613,703,733], [74,194,253,254,284,374,423,523,583,703], [44,163,164,193,223,307,344,463,493,606,643,673], [14,43,73,103,133,134,343,373,403,433], [14,43,44,73,103,134,163,193,223,343,373,403], [14,44,73,103,104,134,193,223,283,313,373,403], [14,44,73,74,104,134,193,253,283,373], [13,14,43,73,103,133], [27,57,86,87,117,147,206,266,296,386], [27,28,57,87,117,147], [57,87,117,147,206,266,296,357,386,387,417,447,577,656,716,746], [28,57,87,117,147,148,357,387,417,447], [57,87,117,177,206,207,237,266,296,357,387,417,476,536,566,656,716,746], [28,57,58,87,117,148,177,207,237,357,387,417], [87,117,207,237,266,296,297,327,387,417,536,566,596,626,716,746], [28,58,87,117,118,148,207,237,297,327,387,417], [177,207,237,357,387,417,476,518,536,548,560,566,578,608,620,656,657,675,687,698,716,728,746,752], [58,148,177,207,237,357,358,387,417,448,518,578,620,657,687,698], [177,207,231,237,321,476,477,501,507,536,560,566,620,657,675,681,687,752], [58,177,178,207,237,321,358,477,507,620,657,687], [207,237,297,327,387,417,483,518,536,548,566,578,596,608,626,645,657,663,675,687,716,746,747,752], [58,118,148,207,237,297,327,358,387,417,418,448,483,518,578,657,687,747], [207,237,297,327,453,477,483,501,507,536,566,567,596,626,633,645,657,663,675,681,687,735,747,752], [58,118,178,207,237,238,297,327,358,418,453,477,483,507,567,657,687,747], [154,297,327,334,453,483,567,596,626,627,633,645,663,705,735,747], [118,154,238,297,327,328,418,453,483,567,627,747], [248,278,357,387,417,447,518,548,577,578,608,656,698,716,728,746], [148,248,357,387,417,447,448,518,578,698], [201,231,291,321,471,477,495,501,507,530,560,561,590,620,639,651,657,669,675,681,687,729,741,752], [178,291,321,358,477,507,561,590,620,621,639,657,687,699,729,741]]

def st2 : List (List ℕ) := [[52,112,172,201,231,232,291,321,352,412,471,477,501,507,561,651,681,741], [112,178,232,291,321,322,412,477,507,561,621,741], [453,459,465,471,477,483,489,495,501,507,543,549,555,561,567,633,639,645,651,657,663,669,675,681,687,723,729,735,741,747,752,753], [178,238,358,418,453,459,477,483,507,519,543,549,561,567,621,639,657,687,688,699,729,741,747,753], [172,232,352,412,453,471,477,501,507,513,543,555,561,567,615,633,651,681,682,693,723,735,741,753], [178,232,238,322,412,453,477,507,508,513,543,561,567,621,682,688,741,753], [154,214,334,394,453,459,465,483,489,525,543,549,555,567,627,633,645,663,664,705,723,735,747,753], [154,214,238,328,418,453,459,483,484,519,543,549,567,627,664,688,747,753], [154,184,214,334,364,394,453,513,525,543,555,567,585,615,627,633,634,664,682,693,705,723,735,753], [154,184,214,238,328,453,454,484,508,513,543,567,627,634,664,682,688,753], [35,125,154,184,214,334,335,364,394,425,525,585,627,634,664,705], [35,154,155,184,214,328,335,454,484,627,634,664], [189,219,279,309,369,399,495,518,530,548,560,578,590,608,620,639,657,669,675,687,698,728,729,752], [189,249,279,358,369,448,518,578,590,620,639,657,687,698,699,729], [189,219,279,309,459,465,483,489,495,518,548,549,578,608,639,645,657,663,669,675,687,729,747,752], [189,249,279,358,418,448,459,483,518,519,549,578,639,657,687,699,729,747], [69,99,189,219,248,278,279,309,369,399,518,548,578,608,698,728], [69,189,248,249,279,369,448,518,578,698], [52,82,112,172,201,202,232,261,291,352,382,412,471,531,561,651,711,741], [82,112,202,232,261,291,292,322,382,412,531,561,591,621,711,741], [23,52,53,82,112,143,172,202,232,352,382,412], [23,53,82,112,113,143,202,232,292,322,382,412], [172,202,232,352,382,412,471,513,531,543,555,561,573,603,615,651,652,670,682,693,711,723,741,753], [202,232,292,322,382,412,508,513,531,543,561,573,591,603,621,640,652,670,682,688,711,741,742,753], [53,143,172,202,232,352,353,382,412,443,513,573,615,652,682,693], [53,113,143,202,232,292,322,353,382,412,413,443,508,513,573,652,682,742], [184,214,274,304,364,394,490,513,525,543,555,573,585,603,615,634,652,664,670,682,693,723,724,753], [184,214,274,304,454,460,484,490,508,513,543,544,573,603,634,640,652,664,670,682,688,724,742,753], [184,244,274,353,364,443,513,573,585,615,634,652,682,693,694,724], [184,244,274,353,413,443,454,508,513,514,544,573,634,652,682,694,724,742], [35,95,125,184,214,274,304,335,364,394,395,425,490,525,585,634,664,724], [35,95,155,184,214,215,274,304,335,395,454,460,484,490,544,634,664,724], [35,65,95,125,184,244,274,335,364,365,395,425,585,634,694,724], [35,65,95,155,184,185,215,244,274,335,365,395,454,514,544,634,694,724], [6,35,65,95,125,126,335,365,395,425], [6,35,36,65,95,126,155,185,215,335,365,395], [201,261,291,340,400,430,471,495,530,531,561,590,639,651,669,711,729,741], [261,291,340,370,400,430,531,561,590,591,621,639,699,711,729,741], [160,220,340,400,459,465,471,489,495,531,543,549,555,561,603,639,651,669,670,711,723,729,741,753], [160,190,220,340,370,400,459,519,531,543,549,561,591,603,621,639,640,670,688,699,711,729,741,753], [160,214,220,304,394,459,465,489,490,525,543,549,555,603,664,670,723,753], [160,190,214,220,304,459,460,484,490,519,543,549,603,640,664,670,688,753], [40,100,130,189,219,279,309,340,369,399,400,430,495,530,590,639,669,729], [40,70,100,130,189,249,279,340,369,370,400,430,590,639,699,729], [40,100,160,189,219,220,279,309,340,400,459,465,489,495,549,639,669,729], [40,70,100,160,189,190,220,249,279,340,370,400,459,519,549,639,699,729], [10,40,69,99,100,130,189,219,279,309,369,399], [10,40,69,70,100,130,189,249,279,369], [23,53,82,83,113,143,202,262,292,382], [23,24,53,83,113,143], [53,83,113,143,202,262,292,353,382,383,413,443,573,652,712,742], [24,53,83,113,143,144,353,383,413,443], [244,274,353,383,413,443,514,544,573,574,604,652,694,712,724,742], [144,244,353,383,413,443,444,514,574,694], [65,95,185,215,244,274,275,305,365,395,514,544,574,604,694,724], [65,185,244,245,275,365,444,514,574,694], [6,36,65,95,96,126,185,215,275,305,365,395], [6,36,65,66,96,126,185,245,275,365], [6,7,36,66,96,126], [82,202,261,262,292,382,431,531,591,711], [202,262,292,341,382,431,531,573,591,603,640,652,670,711,712,742], [161,274,304,341,460,490,544,573,603,604,640,652,670,712,724,742], [95,161,215,274,304,305,395,460,490,544,604,724], [131,261,340,370,400,430,431,531,591,711], [41,131,160,190,220,340,341,370,400,431,531,591,603,640,670,711], [41,160,161,190,220,304,341,460,490,603,640,670], [11,40,70,100,130,131,340,370,400,430], [11,40,41,70,100,131,160,190,220,340,370,400], [10,11,40,70,100,130], [86,206,265,266,296,386,435,535,595,715], [206,266,296,345,386,435,535,577,595,607,644,656,674,715,716,746], [206,266,296,345,405,435,476,500,535,536,566,595,644,656,674,716,734,746], [266,296,345,375,405,435,536,566,595,596,626,644,704,716,734,746], [165,225,345,405,464,470,476,494,500,536,548,554,560,566,608,644,656,674,675,716,728,734,746,752], [171,225,231,315,405,470,476,500,501,536,554,560,566,614,675,681,734,752], [165,195,225,345,375,405,464,524,536,548,554,566,596,608,626,644,645,663,675,704,716,734,746,752], [195,225,285,315,375,405,501,524,536,554,566,584,596,614,626,633,645,663,675,681,704,734,735,752], [195,255,285,334,375,424,524,584,596,626,633,645,663,704,705,735], [165,278,308,345,464,494,548,577,607,608,644,656,674,716,728,746], [171,201,225,231,315,470,471,495,501,530,554,560,614,651,669,675,681,752], [52,171,172,201,231,315,352,471,501,614,651,681], [195,225,285,315,465,471,489,495,501,524,554,555,584,614,633,645,651,663,669,675,681,723,735,752], [172,285,315,352,471,501,555,584,614,615,633,651,681,693,723,735], [195,255,285,334,394,424,465,489,524,525,555,584,633,645,663,705,723,735], [255,285,334,364,394,424,525,555,584,585,615,633,693,705,723,735], [125,255,334,364,394,424,425,525,585,705], [165,219,225,309,399,464,470,494,495,530,548,554,560,608,669,675,728,752], [165,195,219,225,309,464,465,489,495,524,548,554,608,645,663,669,675,752], [99,165,219,278,308,309,399,464,494,548,608,728], [135,265,344,374,404,434,435,535,595,715], [45,135,164,194,224,344,345,374,404,435,535,595,607,644,674,715], [45,105,135,194,224,284,314,345,374,404,405,435,500,535,595,644,674,734], [45,75,105,135,194,254,284,345,374,375,405,435,595,644,704,734], [45,105,165,194,224,225,284,314,345,405,464,470,494,500,554,644,674,734], [105,171,225,284,314,315,405,470,500,554,614,734], [45,75,105,165,194,195,225,254,284,345,375,405,464,524,554,644,704,734], [75,105,195,225,254,284,285,315,375,405,524,554,584,614,704,734], [75,195,254,255,285,375,424,524,584,704], [45,164,165,194,224,308,345,464,494,607,644,674], [15,44,74,104,134,135,344,374,404,434], [15,44,45,74,104,135,164,194,224,344,374,404], [15,45,74,104,105,135,194,224,284,314,374,404], [15,45,74,75,105,135,194,254,284,374], [14,15,44,74,104,134], [28,58,87,88,118,148,207,267,297,387], [28,29,58,88,118,148], [58,88,118,148,207,267,297,358,387,388,418,448,578,657,717,747], [29,58,88,118,148,149,358,388,418,448], [58,88,118,178,207,208,238,267,297,358,388,418,477,537,567,657,717,747], [29,58,59,88,118,149,178,208,238,358,388,418], [88,118,208,238,267,297,298,328,388,418,537,567,597,627,717,747], [29,59,88,118,119,149,208,238,298,328,388,418], [178,208,238,358,388,418,477,519,537,549,561,567,579,609,621,657,658,676,688,699,717,729,747,753], [59,149,178,208,238,358,359,388,418,449,519,579,621,658,688,699], [178,208,232,238,322,477,478,502,508,537,561,567,621,658,676,682,688,753], [59,178,179,208,238,322,359,478,508,621,658,688], [208,238,298,328,388,418,484,519,537,549,567,579,597,609,627,646,658,664,676,688,717,747,748,753], [59,119,149,208,238,298,328,359,388,418,419,449,484,519,579,658,688,748], [208,238,298,328,454,478,484,502,508,537,567,568,597,627,634,646,658,664,676,682,688,736,748,753], [59,119,179,208,238,239,298,328,359,419,454,478,484,508,568,658,688,748], [155,298,328,335,454,484,568,597,627,628,634,646,664,706,736,748], [119,155,239,298,328,329,419,454,484,568,628,748], [249,279,358,388,418,448,519,549,578,579,609,657,699,717,729,747], [149,249,358,388,418,448,449,519,579,699], [202,232,292,322,472,478,496,502,508,531,561,562,591,621,640,652,658,670,676,682,688,730,742,753], [179,292,322,359,478,508,562,591,621,622,640,658,688,700,730,742], [53,113,173,202,232,233,292,322,353,413,472,478,502,508,562,652,682,742], [113,179,233,292,322,323,413,478,508,562,622,742], [454,460,466,472,478,484,490,496,502,508,544,550,556,562,568,634,640,646,652,658,664,670,676,682,688,724,730,736,742,748,753,754], [179,239,359,419,454,460,478,484,508,520,544,550,562,568,622,640,658,688,689,700,730,742,748,754], [173,233,353,413,454,472,478,502,508,514,544,556,562,568,616,634,652,682,683,694,724,736,742,754], [179,233,239,323,413,454,478,508,509,514,544,562,568,622,683,689,742,754], [155,215,335,395,454,460,466,484,490,526,544,550,556,568,628,634,646,664,665,706,724,736,748,754], [155,215,239,329,419,454,460,484,485,520,544,550,568,628,665,689,748,754], [155,185,215,335,365,395,454,514,526,544,556,568,586,616,628,634,635,665,683,694,706,724,736,754], [155,185,215,239,329,454,455,485,509,514,544,568,628,635,665,683,689,754], [36,126,155,185,215,335,336,365,395,426,526,586,628,635,665,706], [36,155,156,185,215,329,336,455,485,628,635,665], [190,220,280,310,370,400,496,519,531,549,561,579,591,609,621,640,658,670,676,688,699,729,730,753], [190,250,280,359,370,449,519,579,591,621,640,658,688,699,700,730], [190,220,280,310,460,466,484,490,496,519,549,550,579,609,640,646,658,664,670,676,688,730,748,753], [190,250,280,359,419,449,460,484,519,520,550,579,640,658,688,700,730,748], [70,100,190,220,249,279,280,310,370,400,519,549,579,609,699,729], [70,190,249,250,280,370,449,519,579,699], [53,83,113,173,202,203,233,262,292,353,383,413,472,532,562,652,712,742], [83,113,203,233,262,292,293,323,383,413,532,562,592,622,712,742], [24,53,54,83,113,144,173,203,233,353,383,413], [24,54,83,113,114,144,203,233,293,323,383,413], [173,203,233,353,383,413,472,514,532,544,556,562,574,604,616,652,653,671,683,694,712,724,742,754], [203,233,293,323,383,413,509,514,532,544,562,574,592,604,622,641,653,671,683,689,712,742,743,754], [54,144,173,203,233,353,354,383,413,444,514,574,616,653,683,694], [54,114,144,203,233,293,323,354,383,413,414,444,509,514,574,653,683,743], [185,215,275,305,365,395,491,514,526,544,556,574,586,604,616,635,653,665,671,683,694,724,725,754], [185,215,275,305,455,461,485,491,509,514,544,545,574,604,635,641,653,665,671,683,689,725,743,754], [185,245,275,354,365,444,514,574,586,616,635,653,683,694,695,725], [185,245,275,354,414,444,455,509,514,515,545,574,635,653,683,695,725,743], [36,96,126,185,215,275,305,336,365,395,396,426,491,526,586,635,665,725], [36,96,156,185,215,216,275,305,336,396,455,461,485,491,545,635,665,725], [36,66,96,126,185,245,275,336,365,366,396,426,586,635,695,725], [36,66,96,156,185,186,216,245,275,336,366,396,455,515,545,635,695,725], [7,36,66,96,126,127,336,366,396,426], [7,36,37,66,96,127,156,186,216,336,366,396], [202,262,292,341,401,431,472,496,531,532,562,591,640,652,670,712,730,742], [262,292,341,371,401,431,532,562,591,592,622,640,700,712,730,742], [161,221,341,401,460,466,472,490,496,532,544,550,556,562,604,640,652,670,671,712,724,730,742,754], [161,191,221,341,371,401,460,520,532,544,550,562,592,604,622,640,641,671,689,700,712,730,742,754], [161,215,221,305,395,460,466,490,491,526,544,550,556,604,665,671,724,754], [161,191,215,221,305,460,461,485,491,520,544,550,604,641,665,671,689,754], [41,101,131,190,220,280,310,341,370,400,401,431,496,531,591,640,670,730], [41,71,101,131,190,250,280,341,370,371,401,431,591,640,700,730], [41,101,161,190,220,221,280,310,341,401,460,466,490,496,550,640,670,730], [41,71,101,161,190,191,221,250,280,341,371,401,460,520,550,640,700,730], [11,41,70,100,101,131,190,220,280,310,370,400], [11,41,70,71,101,131,190,250,280,370], [24,54,83,84,114,144,203,263,293,383], [24,25,54,84,114,144], [54,84,114,144,203,263,293,354,383,384,414,444,574,653,713,743], [25,54,84,114,144,145,354,384,414,444], [245,275,354,384,414,444,515,545,574,575,605,653,695,713,725,743], [145,245,354,384,414,444,445,515,575,695], [66,96,186,216,245,275,276,306,366,396,515,545,575,605,695,725], [66,186,245,246,276,366,445,515,575,695], [7,37,66,96,97,127,186,216,276,306,366,396], [7,37,66,67,97,127,186,246,276,366], [7,8,37,67,97,127], [83,203,262,263,293,383,432,532,592,712], [203,263,293,342,383,432,532,574,592,604,641,653,671,712,713,743], [162,275,305,342,461,491,545,574,604,605,641,653,671,713,725,743], [96,162,216,275,305,306,396,461,491,545,605,725], [132,262,341,371,401,431,432,532,592,712], [42,132,161,191,221,341,342,371,401,432,532,592,604,641,671,712], [42,161,162,191,221,305,342,461,491,604,641,671], [12,41,71,101,131,132,341,371,401,431], [12,41,42,71,101,132,161,191,221,341,371,401], [11,12,41,71,101,131], [87,207,266,267,297,387,436,536,596,716], [207,267,297,346,387,436,536,578,596,608,645,657,675,716,717,747], [207,267,297,346,406,436,477,501,536,537,567,596,645,657,675,717,735,747], [267,297,346,376,406,436,537,567,596,597,627,645,705,717,735,747], [166,226,346,406,465,471,477,495,501,537,549,555,561,567,609,645,657,675,676,717,729,735,747,753]]

def st3 : List (List ℕ) := [[172,226,232,316,406,471,477,501,502,537,555,561,567,615,676,682,735,753], [166,196,226,346,376,406,465,525,537,549,555,567,597,609,627,645,646,664,676,705,717,735,747,753], [196,226,286,316,376,406,502,525,537,555,567,585,597,615,627,634,646,664,676,682,705,735,736,753], [196,256,286,335,376,425,525,585,597,627,634,646,664,705,706,736], [166,279,309,346,465,495,549,578,608,609,645,657,675,717,729,747], [172,202,226,232,316,471,472,496,502,531,555,561,615,652,670,676,682,753], [53,172,173,202,232,316,353,472,502,615,652,682], [196,226,286,316,466,472,490,496,502,525,555,556,585,615,634,646,652,664,670,676,682,724,736,753], [173,286,316,353,472,502,556,585,615,616,634,652,682,694,724,736], [196,256,286,335,395,425,466,490,525,526,556,585,634,646,664,706,724,736], [256,286,335,365,395,425,526,556,585,586,616,634,694,706,724,736], [126,256,335,365,395,425,426,526,586,706], [166,220,226,310,400,465,471,495,496,531,549,555,561,609,670,676,729,753], [166,196,220,226,310,465,466,490,496,525,549,555,609,646,664,670,676,753], [100,166,220,279,309,310,400,465,495,549,609,729], [136,266,345,375,405,435,436,536,596,716], [46,136,165,195,225,345,346,375,405,436,536,596,608,645,675,716], [46,106,136,195,225,285,315,346,375,405,406,436,501,536,596,645,675,735], [46,76,106,136,195,255,285,346,375,376,406,436,596,645,705,735], [46,106,166,195,225,226,285,315,346,406,465,471,495,501,555,645,675,735], [106,172,226,285,315,316,406,471,501,555,615,735], [46,76,106,166,195,196,226,255,285,346,376,406,465,525,555,645,705,735], [76,106,196,226,255,285,286,316,376,406,525,555,585,615,705,735], [76,196,255,256,286,376,425,525,585,705], [46,165,166,195,225,309,346,465,495,608,645,675], [16,45,75,105,135,136,345,375,405,435], [16,45,46,75,105,136,165,195,225,345,375,405], [16,46,75,105,106,136,195,225,285,315,375,405], [16,46,75,76,106,136,195,255,285,375], [15,16,45,75,105,135], [29,59,88,89,119,149,208,268,298,388], [59,89,119,149,208,268,298,359,388,389,419,449,579,658,718,748], [59,89,119,179,208,209,239,268,298,359,389,419,478,538,568,658,718,748], [89,119,209,239,268,298,299,329,389,419,538,568,598,628,718,748], [89,209,268,269,299,389,438,538,598,718], [179,209,239,359,389,419,478,520,538,550,562,568,580,610,622,658,659,677,689,700,718,730,748,754], [179,209,233,239,323,478,479,503,509,538,562,568,622,659,677,683,689,754], [209,239,299,329,389,419,485,520,538,550,568,580,598,610,628,647,659,665,677,689,718,748,749,754], [209,239,299,329,455,479,485,503,509,538,568,569,598,628,635,647,659,665,677,683,689,737,749,754], [209,269,299,348,389,438,538,580,598,610,647,659,677,718,719,749], [209,269,299,348,408,438,479,503,538,539,569,598,647,659,677,719,737,749], [269,299,348,378,408,438,539,569,598,599,629,647,707,719,737,749], [139,269,348,378,408,438,439,539,599,719], [156,299,329,336,455,485,569,598,628,629,635,647,665,707,737,749], [250,280,359,389,419,449,520,550,579,580,610,658,700,718,730,748], [203,233,293,323,473,479,497,503,509,532,562,563,592,622,641,653,659,671,677,683,689,731,743,754], [54,114,174,203,233,234,293,323,354,414,473,479,503,509,563,653,683,743], [455,461,467,473,479,485,491,497,503,509,545,551,557,563,569,635,641,647,653,659,665,671,677,683,689,725,731,737,743,749,754,755], [174,234,354,414,455,473,479,503,509,515,545,557,563,569,617,635,653,683,684,695,725,737,743,755], [168,228,348,408,467,473,479,497,503,539,551,557,563,569,611,647,659,677,678,719,731,737,749,755], [174,228,234,318,408,473,479,503,504,539,557,563,569,617,678,684,737,755], [168,198,228,348,378,408,467,527,539,551,557,569,599,611,629,647,648,666,678,707,719,737,749,755], [198,228,288,318,378,408,504,527,539,557,569,587,599,617,629,636,648,666,678,684,707,737,738,755], [49,139,168,198,228,348,349,378,408,439,539,599,611,648,678,719], [49,109,139,198,228,288,318,349,378,408,409,439,504,539,599,648,678,738], [156,216,336,396,455,461,467,485,491,527,545,551,557,569,629,635,647,665,666,707,725,737,749,755], [156,186,216,336,366,396,455,515,527,545,557,569,587,617,629,635,636,666,684,695,707,725,737,755], [49,79,109,139,198,258,288,349,378,379,409,439,599,648,708,738], [20,49,79,109,139,140,349,379,409,439], [198,258,288,337,378,427,527,587,599,629,636,648,666,707,708,738], [37,127,156,186,216,336,337,366,396,427,527,587,629,636,666,707], [191,221,281,311,371,401,497,520,532,550,562,580,592,610,622,641,659,671,677,689,700,730,731,754], [191,221,281,311,461,467,485,491,497,520,550,551,580,610,641,647,659,665,671,677,689,731,749,754], [168,281,311,348,467,497,551,580,610,611,647,659,677,719,731,749], [71,101,191,221,250,280,281,311,371,401,520,550,580,610,700,730], [54,84,114,174,203,204,234,263,293,354,384,414,473,533,563,653,713,743], [25,54,55,84,114,145,174,204,234,354,384,414], [174,204,234,354,384,414,473,515,533,545,557,563,575,605,617,653,654,672,684,695,713,725,743,755], [55,145,174,204,234,354,355,384,414,445,515,575,617,654,684,695], [174,204,228,234,318,473,474,498,504,533,557,563,617,654,672,678,684,755], [55,174,175,204,234,318,355,474,504,617,654,684], [198,228,288,318,468,474,492,498,504,527,557,558,587,617,636,648,654,666,672,678,684,726,738,755], [175,288,318,355,474,504,558,587,617,618,636,654,684,696,726,738], [49,109,169,198,228,229,288,318,349,409,468,474,498,504,558,648,678,738], [109,175,229,288,318,319,409,474,504,558,618,738], [186,216,276,306,366,396,492,515,527,545,557,575,587,605,617,636,654,666,672,684,695,725,726,755], [186,246,276,355,366,445,515,575,587,617,636,654,684,695,696,726], [49,79,109,169,198,199,229,258,288,349,379,409,468,528,558,648,708,738], [79,109,199,229,258,288,289,319,379,409,528,558,588,618,708,738], [20,49,50,79,109,140,169,199,229,349,379,409], [20,50,79,109,110,140,199,229,289,319,379,409], [198,258,288,337,397,427,468,492,527,528,558,587,636,648,666,708,726,738], [258,288,337,367,397,427,528,558,587,588,618,636,696,708,726,738], [37,97,127,186,216,276,306,337,366,396,397,427,492,527,587,636,666,726], [37,67,97,127,186,246,276,337,366,367,397,427,587,636,696,726], [20,50,79,80,110,140,199,259,289,379], [20,21,50,80,110,140], [79,199,258,259,289,379,428,528,588,708], [128,258,337,367,397,427,428,528,588,708], [8,37,67,97,127,128,337,367,397,427], [203,263,293,342,402,432,473,497,532,533,563,592,641,653,671,713,731,743], [162,222,342,402,461,467,473,491,497,533,545,551,557,563,605,641,653,671,672,713,725,731,743,755], [168,222,228,312,402,467,473,497,498,533,551,557,563,611,672,678,731,755], [168,198,222,228,312,467,468,492,498,527,551,557,611,648,666,672,678,755], [49,168,169,198,228,312,349,468,498,611,648,678], [162,216,222,306,396,461,467,491,492,527,545,551,557,605,666,672,725,755], [42,102,132,191,221,281,311,342,371,401,402,432,497,532,592,641,671,731], [42,102,162,191,221,222,281,311,342,402,461,467,491,497,551,641,671,731], [102,168,222,281,311,312,402,467,497,551,611,731], [12,42,71,101,102,132,191,221,281,311,371,401], [88,208,267,268,298,388,437,537,597,717], [208,268,298,347,388,437,537,579,597,609,646,658,676,717,718,748], [208,268,298,347,407,437,478,502,537,538,568,597,646,658,676,718,736,748], [268,298,347,377,407,437,538,568,597,598,628,646,706,718,736,748], [138,268,347,377,407,437,438,538,598,718], [167,227,347,407,466,472,478,496,502,538,550,556,562,568,610,646,658,676,677,718,730,736,748,754], [173,227,233,317,407,472,478,502,503,538,556,562,568,616,677,683,736,754], [167,197,227,347,377,407,466,526,538,550,556,568,598,610,628,646,647,665,677,706,718,736,748,754], [197,227,287,317,377,407,503,526,538,556,568,586,598,616,628,635,647,665,677,683,706,736,737,754], [48,138,167,197,227,347,348,377,407,438,538,598,610,647,677,718], [48,108,138,197,227,287,317,348,377,407,408,438,503,538,598,647,677,737], [48,78,108,138,197,257,287,348,377,378,408,438,598,647,707,737], [19,48,78,108,138,139,348,378,408,438], [197,257,287,336,377,426,526,586,598,628,635,647,665,706,707,737], [167,280,310,347,466,496,550,579,609,610,646,658,676,718,730,748], [173,203,227,233,317,472,473,497,503,532,556,562,616,653,671,677,683,754], [54,173,174,203,233,317,354,473,503,616,653,683], [197,227,287,317,467,473,491,497,503,526,556,557,586,616,635,647,653,665,671,677,683,725,737,754], [174,287,317,354,473,503,557,586,616,617,635,653,683,695,725,737], [48,108,168,197,227,228,287,317,348,408,467,473,497,503,557,647,677,737], [108,174,228,287,317,318,408,473,503,557,617,737], [48,78,108,168,197,198,228,257,287,348,378,408,467,527,557,647,707,737], [78,108,198,228,257,287,288,318,378,408,527,557,587,617,707,737], [19,48,49,78,108,139,168,198,228,348,378,408], [19,49,78,108,109,139,198,228,288,318,378,408], [197,257,287,336,396,426,467,491,526,527,557,586,635,647,665,707,725,737], [257,287,336,366,396,426,527,557,586,587,617,635,695,707,725,737], [19,49,78,79,109,139,198,258,288,378], [19,20,49,79,109,139], [78,198,257,258,288,378,427,527,587,707], [127,257,336,366,396,426,427,527,587,707], [167,221,227,311,401,466,472,496,497,532,550,556,562,610,671,677,730,754], [167,197,221,227,311,466,467,491,497,526,550,556,610,647,665,671,677,754], [48,167,168,197,227,311,348,467,497,610,647,677], [101,167,221,280,310,311,401,466,496,550,610,730], [137,267,346,376,406,436,437,537,597,717], [47,137,166,196,226,346,347,376,406,437,537,597,609,646,676,717], [47,107,137,196,226,286,316,347,376,406,407,437,502,537,597,646,676,736], [47,77,107,137,196,256,286,347,376,377,407,437,597,646,706,736], [18,47,77,107,137,138,347,377,407,437], [47,107,167,196,226,227,286,316,347,407,466,472,496,502,556,646,676,736], [107,173,227,286,316,317,407,472,502,556,616,736], [47,77,107,167,196,197,227,256,286,347,377,407,466,526,556,646,706,736], [77,107,197,227,256,286,287,317,377,407,526,556,586,616,706,736], [18,47,48,77,107,138,167,197,227,347,377,407], [18,48,77,107,108,138,197,227,287,317,377,407], [18,48,77,78,108,138,197,257,287,377], [18,19,48,78,108,138], [77,197,256,257,287,377,426,526,586,706], [47,166,167,196,226,310,347,466,496,609,646,676], [17,46,76,106,136,137,346,376,406,436], [17,46,47,76,106,137,166,196,226,346,376,406], [17,47,76,106,107,137,196,226,286,316,376,406], [17,47,76,77,107,137,196,256,286,376], [17,18,47,77,107,137], [16,17,46,76,106,136]]

def st : List (List ℕ) := st0 ++ (st1 ++ (st2 ++ (st3)))

set_option maxRecDepth 20000 in
lemma st0_ok : st0.all cliqueOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st1_ok : st1.all cliqueOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st2_ok : st2.all cliqueOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st3_ok : st3.all cliqueOk = true := by decide +kernel

lemma st_ok : ∀ r ∈ st, cliqueOk r = true := by
  intro r h
  simp only [st, List.mem_append] at h
  rcases h with h | h | h | h
  · exact List.all_eq_true.mp st0_ok r h
  · exact List.all_eq_true.mp st1_ok r h
  · exact List.all_eq_true.mp st2_ok r h
  · exact List.all_eq_true.mp st3_ok r h

def co0 : List (List (List ℕ) × ℕ) := [([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,128],[18,77,138,377],[47,107,137,196,286,376],[158,338,457,487,637,667],[200,260,290,429,529,589]],0x520540534564634624614514431), ([[0,89],[38,128,187,217,338,367,397,428,528,588,637,667],[150,210,234,324,414,455,479,480,509,515,545,563,569,623,660,684,743,755],[162,222,342,402,533,605,672,713],[185,215,365,395,514,526,544,556,586,616,635,665,683,694,724,754],[256,706],[258,337,427,708]],0x320340460260650615635632634613341461451501453), ([[0,30,89,90,120,209,299,389],[36,155,156,185,215,329,455,485,628,665],[60,180,269,270,360,599,719],[77,107,256,286,377,407,706,736],[178,208,238,322,478,508,621,658,688],[197,257,287,336,426,526,586,635,707,737],[348,408,438,539,569,598,647,749]],0x432462634423362352302412463453251653513561625), ([[150,210,330,390,479,521,623,659,701],[156,216,569,629,755],[168,228,611],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750],[455,461,467,473,485,491,497,503,509,545,551,557,563,635,641,647,653,665,671,677,683,689,725,731,737,743,749,754]],0x430423413), ([[30,179,209,239,330,659],[173],[203,233,293,323,383,413,509,514,544,562,574,592,604,622,641,653,671,683,689,743,754],[262,292,341,401,431,532,591,640,712,742],[454,460,466,472,478,484,490,496,502,508,550,556,568,634,646,652,658,664,670,676,682,688,724,730,736,748,753]],0x432412402210312410), ([[30,179,209,239,330,622,689],[161,221,341,401,532,604,640,671,712,730],[173,233,616],[203,293,323,473,479,497,503,509,562,563,592,641,653,659,677,683,731,743],[454,460,466,472,478,484,490,496,502,508,544,550,556,568,634,646,652,658,664,670,676,682,688,724,736,742,748,753,754]],0x432413403320), ([[150],[384],[671]],0x210), ([[0,89,120,389],[150,180,210,330,360,390,479,521,539,551,563,569,611,623,630,659,678,701,719,731,749,755],[240,349,439,690],[241,350,380,410,440,511,571,691],[252,282,331,421,581,702,732],[324,450,480,660]],0x310321352513150140351421452251542), ([[0,30,60,90,120],[2,61],[14,73,103,134,373,403],[18,77,107,138,377,407],[20,49,79,109,349,379,409],[24,83,144,383],[26,56,85,115,146,205,235,385,415],[32,62,92,122,181,241,271,332,361,362,392,422,582,631,691,721],[50,140,169,199,229,350,440,510,570,612,649,679,690],[168,228,348,408,467,473,497,503,557,647,677,737],[192,252,331,421,581,630,702,732],[222,282,312,372,402,498,521,533,551,563,593,611,623,642,660,672,678,701,731,755]],0xa80a78a07790a909606808b0b688368038707a0a60790950843b484936939a6a96a799759479b4b244525727828424a27627959b5b255a2a12a71a677969377139b7947482321b94a14a48ab7ab69b6b265125717853922a19b0936b92ab19b3ba9847), ([[0,30,89,90,120,209,299],[119,239,268,298,329,389,419,538,568,628,718,748],[156,455,569,629],[174,234,473,563,755],[198,228,288,318,468,474,492,498,504,527,557,558,587,617,636,648,654,666,672,678,684,726,738],[269,438,598]],0x431421201250451534523), ([[150],[305],[371]],0x210), ([[0,30,89,90,120,209,299,389],[4,33,63,93,124,333,363,393],[6,126],[22,142],[34,183,334,633],[172,285,315,352,471,501,555,584,614,615,651,681,693,723,735],[194,224,314,464,470,488,494,500,553,583,613,644,650,668,674,680,751],[241,350,440,691],[254,284,423,523,524,554,632,662,704,722,734]],0x650530360650580870740764640674847714724732342683452412840450645684786845864543514), ([[0,30,89,119,120,209,239,389,419],[8,67],[12,42,71,132,191,371],[18,47,77,107,347,407],[48,138,197,348,377,438,598,647],[49,109,198,228,288,318,349,409,504,648,678,738],[128,258,337,367,397,427,428,528,588,708],[150,210,234,324,480,563,569,623,660,684,755],[169,229,468,552,558,612,679,750],[174,354,414,473,479,503,509,653,683,743],[241,271,350,440,570,649,691,721],[253,283,332,392,422,523,553,582,631,703,733]],0x8428148212414a2a646044808348036808908606505a0a101606505a0590540461654826652695625a565a2a959859a8a19a848a0615534582a828b2ba2a828a24818b1a81430a898948924319589788a7ba1b8ab58a58), ([[0,30,89,90,120,209,299,389],[14,43,73,103],[158,338,457,487,541,601,637,649,667,709,721,739],[170,200,230,469,529,553,559,613,650,668,680,751],[172,232,471,477,501,561,567,615,682,735,753],[196,226,286,316,525,555,585],[255,285,424,584]],0x621652251542462532502651641560540652632561654), ([[0,89],[6,65,126,365],[158,212,218,302,488,541,601,662,668,751],[187,217,277,307,457,463,481,487,493,516,546,547,606,637,643,655,661,667,673,685,727,745,750],[188,278,517,577],[192,252,282,462,522,552,642,702,732],[247,446,576]],0x641431321241451504530360361534563543463423362642), ([[0,89,120,389],[31,121,150,180,210,330,360,390],[50,140,350,440],[151,324,331,450,480,623,630,660],[158,301,338,457,487,600,637,667],[240,690]],0x321201251541431524130), ([[0],[9,39,68,98,99,129,188,218,278,308,368,398],[14,43,73,103],[69,248,369,698],[164,277,307,344,463,493,547,576,606,607,643,673,715],[176,236,356,416,475,517,559,565,655,697,727,745],[230,320,476,500,506,619,656,674,680,686,751]],0x650630613341401420450530350543452651560564), ([[0,30,90,120],[2,31,61,91],[14,73,134,373],[34,94,154,214,334,394,543,633],[142,381,442],[152,451],[183,213,273,303,453,459,483,489,507,512,542,572,602,639,651,663,669,681,687,723,741,752],[338,428,528,588,600,637,667,708]],0x730723762756320240753642452625352542543514421632342462563645634), ([[0,30,89,90,120,209,389],[2,61,122,361],[8,67,128,367],[10,69,130,369],[20,79,140,379],[60,299,330,360,390,420,580,659,749],[119,268,298,419,718,748],[131,340,370,400,430],[164,194,224,344,374,404],[170,200,230,350,380,410],[269,348,438,719],[284,314,470,500,554,734]],0xb92ba2a122616426146313919a1a71a67a47651531b499a4a64a566355939a5ab9a69b5a9b6a84a688365a3a376a3ab3b6ab868068a0a18a57876b939637366939434634535044606a4b06b50ba5b1ab81a38926602250603350605a535a3), ([[150,330,479,509,563,623,641,659,689,701,731],[263,293,342,432,592,713],[275,305,461,491,545,574,604,653,671,725,743]],0x210), ([[0],[156],[360],[568]],0x321302), ([[150],[162],[186]],0x210), ([[240],[288],[350],[428]],0x321201), ([[150],[162],[540]],0x210), ([[150],[162],[371]],0x210), ([[150],[256],[384],[401]],0x210231301320), ([[150],[256],[366],[384]],0x310321201230), ([[0,30,89,120,209,389],[156,216,300,486,629,666],[168,228,348,408,467,539,551,557,569,611,647,678,719,737,749,755],[194,254,284,333,423,523,583,632,644,662,704,734],[196,226,286,316,502,525,555,585,615,634,646,664,676,682,736,753],[198,258,288,337,427,527,587,636,648,708,738],[263,293,342,402,432,533,563,592,641,713,731,743],[497,671,677,754],[516,546,558,618,685,696,726,750]],0x873713381803310381371763743701180840874871867847827852764724), ([[150],[263],[305]],0x210), ([[150],[256],[384],[396]],0x210231301320), ([[150],[256],[311],[384]],0x310321201230), ([[150],[275],[432]],0x210), ([[30,60,90,120,209,269,299,360,389,390,420,580,719,749],[81,111,260,290,381,411,710,740],[150,330,479,623,659,701],[166,226,465,555],[168,467,551,611],[201,231,291,321,507,530,560,590,620,639,651,669,681,687,741,752],[263,293,342,402,432,533,563,592,641,713,731,743],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750,755]],0x754735713721261651645605520524703320532302360643763724762702640620746624260), ([[150],[432],[557]],0x210), ([[0,30,89,120],[8,128],[18,47,77,107,347,407],[44,104,164,193,224,283,344,404,463,643,733],[48,138,197,348,377,438,598,647],[174,228,318,473,557,617],[194,284,314,523,553,583,613],[202,232,292,322,382,412,531,561,591,621,711,741],[209,239,389,419,520,538,550,568,580,610,659,677,689,718,748,754],[264,294,343,433,593,642,714,744],[276,306,492,575,605],[450,456,462,468,474,480,486,498,504,540,546,552,558,564,630,636,648,654,660,666,672,678,684,720,726,732,738,750,755]],0x5434034101303717637967535035a03a0a204a3a42a74ab7b979a79b77b5b87361a93ba7a87ab8b48a24b989489a4a14451521241741a673606106a1a96936a91420421ba9824), ([[60],[174],[250],[378]],0x321302210130), ([[0,30,59,89,119,120,179,209,239,359,389,419],[10,40,69,130,189,369],[14,73,134,373],[33,63,93,182,242,272,333,363,393,632,692,722],[150,330,623,701],[174,354,473,557,617,653,695,725],[184,214,274,304,454,460,484,490,508,513,543,544,573,603,634,640,652,664,670,682,688,724,742,753],[206,266,296,345,435,535,595,644,656,674,716,746],[243,352,442,693],[263,293,342,402,432,533,563,592,641,713,731,743],[536,566,675,752]],0xa65a46a266949566959169a1a29a12251a515315233a25a2a929129516828568959719a78a5a95a39a89a09a70740784a808408948247247a2a82942542a788178a17a1950a723a1a78a71490945), ([[30],[305],[371],[439]],0x321302310120), ([[150],[256],[341],[384]],0x310321201230), ([[150],[161],[256],[384]],0x320312201130), ([[0,30,89,90,120,209,299,389],[2,32,92,122],[18,48,108,138,197,287],[37,127,156,186,216,336,337,366,396,427,527,587,629,636,666,707],[77,107,256,286,377,407,706],[155,215,335,395,454,460,466,484,490,526,544,550,556,568,628,634,646,664,665,724,736,748,754],[172,232,412,453,471,477,501,507,513,543,555,561,567,615,651,681,682,735,741,753],[183,243,273,352,442,512,572,633,693,723],[257,426,586],[540,552,600,667,720,750]],0x975937753785837743714761945984413491954904461481421231674764624381935983543845524843342483), ([[0,30,60,89,90,120,269,299,389],[21,51,141],[40,70,100,189,190,249,279,370,519,549,639,699,729],[160,220,340,400,459,531,543,561,603,670,711,741,753],[187,247,277,367,446,516,576,696],[209,239,329],[262,292,341,401,431,532,562,591,640,712,730,742],[303,489,602,669]],0x310340413361601630370720230360320453573523503250473371650673623), ([[0,30,89,120,209,389],[39,69,99,188,248,278,339,369,638,698],[138,377,407,438,538,598],[154,214,453,543,567,627,664,753],[176,206,236,475,535,559,565,619,656,674,686,751],[189,219,399,518,530,548,560,590,620,639,669,687,728,752],[290,320,506,589,740]],0x432312251241452502510160560640650453530563513564514645), ([[0,30,89,90,120,209,299,389],[2,61],[154,214,453,543,567,627,664],[172,232,471,555,561,615,682,753],[198,258,288,648,708,738],[208,238,298,328,454,478,484,508,568,658,688,748],[241,271,350,440,570,649,691,721],[459,483,489,507,633,639,651,663,669,681,687,723,741,752]],0x741704460650615571731530750520735725523), ([[0,30,59,89,119,120,179,209,239,359,389,419],[8,67,128,367],[158,338,457,541,637,709,739],[184,214,274,304,490,513,543,573,603,652,664,682,724,753],[202,262,292,341,431,531,591,640,670,712,742],[256,286,335,425,585,634,706,736],[257,336,396,426,527,707],[268,298,347,437,597,646,718,748],[272,302,458,488,542,571,601,650,668,722],[280,310,496,579,609,658,676,730],[290,320,506,589,619,638,686,740]],0x9859259788278929529a2a49a54584a848648568166516a5a255022808708575828959a8a398a5a35a73a277a2a17817a15a812707127515616959752a1694570946573750795974), ([[30],[250],[268]],0x210), ([[150],[245],[263]],0x210), ([[150],[162],[366],[558]],0x320210), ([[150],[162],[366],[384]],0x320210), ([[240],[252],[281]],0x210), ([[150],[312],[540]],0x210), ([[30],[421],[439]],0x210), ([[0,30,89,90,120,209,299,389],[4,34,63,94,124,183,273,363],[8,67,128,367],[31,61,91,180,240,270,331,361,391,630,690,720],[48,138,167,197,227,347,348,377,407,438,538,598,610,647,677,718],[159,219,339,399,458,464,470,488,494,530,542,548,554,560,602,638,668,669,722,728,752],[184,214,274,304,513,543,573,603,652,664,670,682,724,753],[200,260,290,650,710,740],[256,286,335,425,585,706,736],[450,540,564,750],[454,460,466,484,490,544,550,556,568,634,646,748,754]],0x9549159149614216313818434536535735839844524828548258a55a16a5a255929a55a4a75a878738278928123912919819689a6a79937893918a27a17752a92a89938908a678178a1a618404a18648a6a64), ([[240],[252],[551]],0x210), ([[240],[252],[337]],0x210), ([[150],[162],[366],[552]],0x321302210), ([[150],[155],[167],[371]],0x321301), ([[60],[312],[324],[378]],0x321302), ([[30],[155],[167],[371]],0x321301), ([[150],[162],[204],[366]],0x320310)]

def co1 : List (List (List ℕ) × ℕ) := [([[0],[155],[167],[371]],0x321301), ([[60],[156],[168],[372]],0x321301), ([[150],[162],[263],[366]],0x320310), ([[150],[252],[540]],0x210), ([[60],[250],[268]],0x210), ([[150],[282],[540]],0x210), ([[150],[162],[444],[552]],0x321302210), ([[150],[282],[306],[671]],0x321301), ([[150],[252],[281]],0x210), ([[150],[276],[305]],0x210), ([[150],[263],[275]],0x210), ([[150],[318],[384],[540]],0x321302), ([[0,30,89,90,120,209,299,389],[10,130],[39,99,129,188,218,278,308,339,368,398,399,429,494,529,589,638,668,728],[156,336,396,455,527,557,569,629,635,666,707,725,737,755],[186,216,276,306,492,515,545,575,605,636,654,672,684,726],[193,223,313,499,522,552,612,631,643,661,673,679,733,750],[196,226,286,316,502,646,676,736],[252,282,702,732],[253,283,332,392,422,523,553,582,703,721],[460,466,472,490,496,544,550,556,562,640,652,670,724,730,742,754]],0x521562675291962786856615591961671791952957985975945692964634673796572967706750743754584857), ([[0,30,89,120,209,389],[18,77],[35,65,95,184,244,274,335,365,395,634,694,724],[37,97,186,216,276,306,337,397,492,636,666,726],[44,104,164,193,223,283,313,344,404,463,493,499,643,673,733],[157,217,456,540,546,600,667,750],[166,226,346,406,465,537,549,567,609,645,717,735,747,753],[170,224,230,314,469,500,553,559,613,674,680,751],[172,232,316,471,502,555,561,615,676,682],[259,289,338,428,588,637,709,739],[454,544,568,754]],0x7404a0a909409a47a4a94a699364707909a3a59a05a033505606858058a09505a04a08156a5a24a54a35a25512591590947a86a20954935), ([[0],[155],[316],[382]],0x320310120231), ([[0,30,60,89,90,120,209,269,299,389],[5,64,94,125,364,394],[13,72],[17,76,137,376],[21,80,141,380],[27,86,147,386],[138,268,347,377,407,437,438,538,598,718],[157,337],[185,245,275,444,514,574],[250,359,449,700],[333]],0x9809a8a688568757355a3a65a05a909a0a406a5a10a699767a6a46a16a21a72a70a767a3a97a29a36a47947), ([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,38,67,98,128,187,277,367],[26,85],[156,216,336,396,455,527,545,569,629,635,666,707,725,737,755],[162,222,342,402,461,533,551,563,605,641,672,713,731,743],[168,228,348,408,467,647],[174,234,318,473,504,557,617,678,684],[196,226,286,316,376,406],[202,232,292,322,472,478,496,502,508,531,561,562,591,621,640,652,658,670,676,682,688,730,742,753],[546,564,744,750]],0x9629525a2a02a606306838969359839a89a6a399039a0a69a49843a32a896a2a868463a0a35a83a488a4a08a40460a50a18a515315636706434a3a54a65a64a76), ([[30],[250],[298]],0x210), ([[30],[331],[439]],0x210), ([[240],[252],[666]],0x210), ([[240],[282],[684]],0x210), ([[150],[286],[384],[401]],0x210231301320), ([[150],[186],[665]],0x210), ([[240],[288],[299]],0x210), ([[60],[156],[677]],0x210), ([[150],[359],[671]],0x210), ([[150],[419],[671]],0x210), ([[150],[155],[359]],0x210), ([[240],[252],[563]],0x210), ([[240],[252],[755]],0x210), ([[240],[252],[684]],0x210), ([[150],[252],[349]],0x210), ([[240],[337],[348]],0x210), ([[240],[282],[337]],0x210), ([[150],[155],[173],[389]],0x310120), ([[240],[288],[551]],0x210), ([[150],[204],[671]],0x210), ([[150],[252],[666]],0x210), ([[240],[348],[684]],0x210), ([[150],[286],[311],[384]],0x310321201230), ([[150],[158],[362],[409]],0x210230310120321), ([[150],[158],[349],[362]],0x310320210130231), ([[0],[176],[259],[436]],0x321302), ([[0,89,120,389],[38,128,187,338,367,428,588,637],[166,226,346,406,465,471,495,501,537,549,555,561,645,675,676,717,729,735,747,753],[172,232,352,412,513,543,615,651,693,723,741],[178,238,358,418,477,519,567,621,657,688,699],[180,240,270,349,439,539,599,630,648,678,690,720],[184,214,274,304,490,573,603,634,652,664,670,682,724],[227,317,407,503,538,556,568,616,677,683,736,754],[246,276,355,445,575,654,696,726],[280,310,496,579,609,658,730],[282,312,581,611]],0x8727427848a7a97a29a52a39a23a122518248525a2a42a32241792732532a02230390392963943), ([[0,89],[28,87,148,387],[47,77,107,196,256,286,347,377,407,646,706,736],[56,146,205,356,385,446,576,655],[162,342,461,605,713],[170,350,469,553,613,649,691,721],[260,290,710,740],[288,318,504,587,617,636,684,738],[455,467,473,479,485,491,497,503,509,545,551,557,563,569,635,641,647,653,659,665,671,677,683,689,725,731,737,743,749,754,755],[522,552,582,612,631,661,679,750]],0x640480850865846614491845634594431934483823392982978371590930873842902950957793953), ([[150],[260],[298],[667],[674]],0x430420412410130341), ([[0,30,89,120,209,389],[12,71,132,371],[14,73],[20,79,140,379],[38,98,128,187,338,367,398,428,588,637,727],[157,217,337,397,456,528,540,546,558,600,636,667,708,726,738,750],[172,352,471,501,651],[192,222,282,312,498,521,551,581,611,630,642,660,672,678,732,755],[231,321,507,560,620,681,687,752],[247,277,356,446,576,655,697],[270,300,486,599,629,648,666,720],[280,310,496,730]],0x9818318b3b68b56b95b19b159015818759515717817617868078508578677568958656456a5a26a429503015a0350570750540492a549a57455a4), ([[240],[551],[564]],0x210), ([[0,89,120,389],[33,63,93,182,242,272,333,363,393,632,692,722],[55,85,115,204,264,294],[166,226,346,406,465,537,549,555,567,609,645,676,717,735,747,753],[183,213,512,542,633,663,681,752],[190,250,280,359,370,449,519,579,591,658,699,700,730],[192,222,282,312,372,402],[200,230,290,320,506,529,559,589,619,638,650,668,680,686,740,751],[202,232,292,322,508,531,561,621,640,652,670,682,688,742],[243,273,352,412,442,513,543,572,651,693,723,741]],0x963653645504503580840460614691986946846624472432514604836603340794843814891941413), ([[0,89,120,389],[14,73,134,373],[35,65,95,184,244,274,335,365,395,634,694,724],[36,96,156,185,216,275,336,396,455,545,635,725],[47,137,166,196,226,346,376,406],[86,116,206,236,296,326,386,416],[151,211,450,540,564,624,661,750],[158,338,457,541,601,637,709,739],[172,352,412,471,513,543,555,615,651,693,723,741],[178,232,238,322,477,508,561,567,621,682,688,753],[215,544,665,754]],0xa64a266526456746045a4a74a676a0a56a25a34a24670704a36a15a81a98a388212a1a20), ([[150],[349],[438]],0x210), ([[240],[291],[348],[368]],0x321201), ([[150],[161],[286],[384]],0x320312201130), ([[0,89,120,389],[39,99,188,218,278,308,339,399,494,728],[42,132,342,432],[158,338,368,398,529,589,638,709],[212,302,488,541,601,662,668,751],[260,429,710],[334,394,465,489,525,555,633,645,663,705,723,735]],0x521532362603610120241310251231342452502510653431), ([[240],[281],[438]],0x210), ([[0,30,59,89,119,120,179,209,239,359,389,419],[4,63,124,363],[12,132],[35,95,155,184,214,215,274,304,335,395,454,460,484,490,544,634,664,724],[53,113,202,232,292,322],[92,158,212,271,301,302,392,457,487,541,601,721],[156,216,336,396,455,527,557,666,707,725,737,755],[178,358],[180,210,270,300,569,599,629],[245,275,354,414,444,515,545,574,653,695,743],[269,299,348,408,438,539,598,719],[479,485,503,509,635,647,659,665,677,683,689,749,754]],0xb656055405b4b959756909709179414017404808909b8864b688366939439747647b6b377535b3ba58b3b459b76a4ba4a844b07b4b64b346b3ba3b93b15b97927b919219626b0b909b0b60ba8ba99a6ab6), ([[150],[263],[557]],0x210), ([[60],[156],[268]],0x210), ([[0,30,89,120,209,389],[22,142],[46,76,106,166,195,226,255,285,346,376,406,465,525,645,705],[151,211,331,391,450,522,540,552,564,624,630,661,702,720,732,750],[160,214,220,304,459,490,543,549,603,664,670,753],[186,216,276,306,456,462,480,486,492,515,545,546,575,605,636,642,654,660,666,672,684,726,744,755],[196,286,316,585,615],[240,690],[334,394,555,633,723,735]],0x865635583683873847835803843473784817370821827762603680310613371), ([[150],[281],[438]],0x210)]

def co2 : List (List (List ℕ) × ℕ) := [([[150],[246],[354],[564]],0x321302), ([[150],[286],[341],[384]],0x310321201230), ([[150],[162],[204],[444]],0x320310), ([[240],[338],[671],[684]],0x321201130230), ([[0],[150],[250],[440]],0x321301), ([[150],[359],[665]],0x210), ([[0,89],[44,104,164,193,224,283,344,404,463,553,643,733],[56,116,146,205,235,295,325,356,385,415,416,446,481,516,576,655,685,745],[81,201,260,261,291,381,430,530,590,710],[154,238,328,453,484,567,627,688,753],[156,216,336,396,455,527,545,557,569,629,635,707,725,737,755],[182,212,272,302,488,632,662,722],[184,214,274,304,490,513,543,573,603,634,652,664,670,682,724],[186,276,306,492,636,666,726],[346,436],[350,440,510,570,649,679],[568,628,665,754]],0x8718979289129a1a717b1b61b968218929b2b32b62b366939b3b73ba3b7aa97b93b899a8a69a099088505b0947b96ba1b5aa85a87b59b578577b5b85), ([[240],[438],[551]],0x210), ([[150],[156],[354],[564]],0x321302), ([[240],[337],[564]],0x210), ([[150],[262],[359]],0x210), ([[30,120,209,330,389,420,580,659],[48,138,348,377,438,598],[167,197,227,347,407,466,526,538,550,556,568,610,628,646,647,665,677,706,718,736,754],[208,238,298,328,484,658,688,748],[245,275,354,414,444,515,545,574,653,695,725,743],[250,359,449,700],[260,339,429,710],[272,302,571,601]],0x542432472732712762602502260612631603650675301320312302350), ([[0,30,90,120],[57,147,176,206,236,356,357,386,416,517,577,656,697],[154,214,334,394,705],[177,320,476,506,619],[196,226,286,316,376,406,502,525,537,555,567,585,597,615,627,634,646,664,676,682,735,736,753],[248,447,698],[326,482,686]],0x520210160650520512231352540514241512431461634423352420), ([[150],[384],[438],[540]],0x210231301302), ([[150],[252],[362],[371]],0x320210231301), ([[30],[155],[167],[449]],0x321301), ([[150],[282],[359],[440]],0x321301320302), ([[0,30,89,90,120,209,299,389],[2,61,122,361],[22,51,81,111],[34,94,124,183,273,334,363,394,424,584,633,723],[47,107,196,226,286,316],[93,272,302,393,488,722],[202,232,292,322,508,531,561,591,621,640,682,742,753],[213,303,489,542,602,663,669,752],[338,428],[342,432,532,592,641,671],[454,460,466,472,478,484,490,496,502,544,550,556,562,568,634,646,652,658,664,670,676,688,724,730,736,748,754]],0x9729477847424828545144914929329133519815838758979488244818048738378239729577345719a7a37a67756534732), ([[0],[153],[289],[447]],0x310120), ([[150],[204],[286],[444]],0x210231302310), ([[150],[276],[354],[564]],0x321302), ([[0,30,89,90,120,209,299,389],[4,63],[14,134,373],[73,103,193,223,252,282,283,313,403,522,552,582,612,702,732],[168,348,467,497,551,611,647,659,677,719,731,749],[243,273,352,442,572,651,693,723],[245,275,354,444,574,653,695,725],[247,277,356,446,576,655,697,727],[257,287,336,426,586,635,707,737],[263,293,342,432,592,641,713,743],[296,326,482,595,625,644,662,746],[481,661,685,750]],0xb52b35513361623b626126012011606b0b16b71b51230690721251b866836913b05b2b05b809868368b3b788979a7a29937923840927ba5623a32732ab9a73b7a7b3), ([[150],[349],[362],[661]],0x320210130), ([[150],[362],[409],[661]],0x310120230), ([[240],[247],[380],[434]],0x321302210130), ([[150],[438],[666]],0x210), ([[0,89,120,389],[31,61,91,180,240,270,331,361,391,630,690,720],[38,98,158,187,218,277,338,398,457,547,637,727],[44,104,134,193,283,344,373,404,434,594,643,733],[52,142,201,352,381,411,442,512,572],[87,117,266,296,387,417,716,746],[162,222,342,402,461,551,641,731],[174,354,473,503,557,617,635,653,683,695,725,737],[231,291,321,507,530,560,590,620,639,651,669,681,687,752],[261,340,400,430,531,561,711,729,741],[540,750]],0xa85a08a60a266525a2a75685a878678466a4a86806876897a48a24a84a38a35583a58a14895845a13a12), ([[0],[177],[249],[447]],0x210230), ([[150],[256],[298],[384],[427]],0x310341421402430), ([[60],[306],[338],[372],[440]],0x431403420210130), ([[150],[250],[298],[440]],0x321302310), ([[30,179,209,239,323,479,509,622,659],[150,210,330,390,455,461,485,521,545,551,563,569,623,641,660,689,701,731,743,749,755],[156,629],[355,445,515,575,617,654,684,695]],0x310320312301120), ([[0],[33],[158],[324]],0x310120), ([[150],[155],[173],[261]],0x320310), ([[0],[159],[177],[441],[676]],0x432403310120312), ([[150],[162],[355],[444]],0x320310), ([[0],[150],[263],[440]],0x321301), ([[30],[155],[291],[449]],0x320210), ([[30,60,90,209,269,299,330,360,390,659,719],[62,92,241,271,362,392,691,721],[150,210,479,521,551,563,569,623,660,701,731,749,755],[159,219,339,399,458,530,548,602,638,669,710,728],[167,197,221,227,311,466,467,497,526,550,556,610,647,677],[171,351,411,470,512,542,554,614,650,681,692,722,740],[177,231,237,321,476,507,560,566,620,687,752],[185,215,275,305,491,514,544,574,604,635,653,665,683,725,754],[203,233,293,323,509,532,562,592,622,641,671,689,743],[249,279,358,418,448,519,549,578,657,699,729,747],[252,282,331,421,581,630,702,732],[347,437,597,646]],0xb64b54b65b266525929656a26725245a25725325025b24b2ba2b929829a2ab9b2ab02b3aa53a15561a218727a2a02), ([[0],[2,32,61,92,122,181,271,361],[6,65,126,365],[37,97,186,216,276,306,337,397,492,636,666,726],[55,85,115,204,264,294,355,385,654,714,744],[160,214,304,394,459,489,543,603,723],[162,342,461,641],[235,415,516,546,564,685,750],[242,272,441,571],[244,274,353,443,573,652,694,724],[247,277,356,446,576,655,697,727],[346,436]],0xba2b122a1ab1b5aa757959a7a69ab6b366838138a1a787b58b73713b17b1b73b077303202b02404b2b62b06b41b34b73ba7b87b37a763724717a1a71731b08672673746a72725472732b077a24737a3743a47), ([[0,89,120,389],[38,98,128,187,277,338,367,398,428,588,637,727],[42,102,162,222,342,402],[50,110,170,199,230,289,350,410,469,559,649,739],[160,190,214,220,304,459,460,484,490,519,543,603,640,664,670,688],[166,196,226,346,376,406,465,525,537,549,567,597,609,627,645,676,705,717,735,747,753],[172,232,352,412,453,471,477,501,507,513,555,561,633,651,681,693,723,741],[198,258,288,337,427,527,587,636,648,666,708,738],[229,528,558,667,679,750],[249,358,418,448,699],[250,280,359,449,579,658,700,730],[286,316,502,585,615,634,646,682,736]],0xa96a066b0b266a2a466848a48268a2a48874704a04a101807808208929a2a49904692920a92982a81a98978958918b525828758054a08068b5b189525025b0ba08308103101809b5837831), ([[150],[246],[318],[677]],0x210130321), ([[0],[154],[250],[260],[388]],0x432413403), ([[0],[3],[150],[252]],0x310120), ([[150],[445],[671],[750]],0x310120), ([[150],[251],[348],[384]],0x320312), ([[150],[204],[432],[444]],0x320310), ([[240],[245],[263],[287],[373]],0x320342402210), ([[150],[249],[267],[291],[377]],0x320310120240432312), ([[0],[249],[267],[291]],0x320310120), ([[0,30,89,90,120,209,299,389],[10,69,130,369],[18,77,138,377],[81,111,201,231,260,290,291,321,381,411,530,560,590,620,710,740],[119,239,268,298,419,538,568,718,748],[154,214,334,394,525,543,555,567,627,633,664,705,735,753],[170,230,350,410,469,511,541,553,559,613,649,680,691,721,739,751],[178,238,358,418,477,549,561,621,657,688,699,729,747],[188,218,278,308,494,517,547,577,607,638,656,668,674,686,728],[190,220,280,310,519,579,609],[270,300,456,486,540,720],[453,459,483,489,507,639,651,663,669,681,687,723,741,752]],0x9819a18a1a21a82a08a30a63a93a79ab7ab8b3aa236936733407233929839289b2b9a8b2b38782837382893b2a9b88b2b92b59915541401120b78b583b22717929425b1471904731973b52b797b3b53), ([[0],[11],[166],[428]],0x320312), ([[0],[156],[250],[262],[271],[360]],0x432412431453504), ([[0],[156],[250],[262],[301],[360]],0x543423412402504401450), ([[150],[154],[260],[384],[562]],0x432402412403), ([[0],[4],[151],[362]],0x321302210), ([[150],[276],[564],[671]],0x321302), ([[150],[162],[384],[401]],0x320310), ([[150],[162],[354],[552]],0x320312), ([[60],[264],[268],[310],[318],[432]],0x432413301120231351320)]

def co3 : List (List (List ℕ) × ℕ) := [([[150],[246],[444],[665]],0x321301120), ([[150],[246],[275],[318]],0x310120), ([[150],[155],[246],[444]],0x320210231), ([[150],[242],[263],[440]],0x321302), ([[0],[175],[241],[439]],0x321201230), ([[60],[156],[248],[446]],0x320310), ([[30],[264],[268],[310],[318],[432]],0x432413301120231351320), ([[30],[161],[169],[257],[421],[425]],0x542504520512231532351240), ([[150],[246],[305],[444]],0x310120), ([[0],[155],[243],[323],[441]],0x420230310), ([[0],[161],[169],[257],[421],[425]],0x542504520512231532351240), ([[0],[153],[249],[447]],0x321201130230), ([[150],[162],[444],[546],[754]],0x432403413), ([[150],[162],[444],[546],[665]],0x432413403), ([[150],[162],[444],[546],[677]],0x432403413412), ([[0],[159],[177],[441],[543]],0x432403310120420412312), ([[150],[162],[444],[544],[546]],0x432413403320210), ([[0],[169],[301],[303],[565]],0x410430420421), ([[150],[276],[444],[665]],0x321301), ([[150],[243],[291],[449],[557]],0x210230342412403), ([[150],[286],[355],[444]],0x321201), ([[150],[155],[291],[449]],0x320210), ([[150],[342],[438],[540]],0x321302301), ([[240],[551],[750]],0x210), ([[0,89],[22,81,142,381],[55,85,115,175,204,205,235,264,294,355,385,415,474,534,564,654,714,744],[150,330,479,563,623,659,701,731],[176,236,356,416,451,457,475,481,505,517,547,559,565,619,637,655,685,686,697,727,745,751],[212,302,488,601,662,668],[241,271,350,410,440,511,541,570,649,691,721,739],[252,331,421,702],[522,552,582,612,631,661,679,750]],0x872852812241462672716601604480850650530543413381481801871751501580860830853865845573765786685876874), ([[150],[371],[665]],0x210), ([[0],[180],[420],[440]],0x321301), ([[30],[155],[265],[273],[321]],0x420230340410), ([[30],[178],[250],[665]],0x310120), ([[0],[170],[346],[435],[687]],0x320310340120231341423), ([[150],[246],[311],[438]],0x310120231230), ([[150],[246],[256],[396]],0x321201), ([[150],[348],[384],[540]],0x210231302), ([[0],[4],[151],[306],[689]],0x430320210), ([[0],[153],[247],[259],[301]],0x321201341401130), ([[0],[153],[367],[435],[447]],0x421401430310201140), ([[150],[355],[432],[444]],0x320310), ([[150],[364],[432],[437],[444]],0x432413401420), ([[30],[155],[437],[449]],0x321301), ([[150],[244],[256],[328],[384],[540]],0x431451521504321), ([[150],[155],[437],[449]],0x321301), ([[150],[249],[267],[321],[377]],0x320310120240432312), ([[0],[157],[421],[439]],0x310120320), ([[30],[151],[155],[167],[672]],0x420210412231140), ([[30],[312],[324],[328],[556]],0x420230432312340), ([[150],[204],[256],[444]],0x210231302310), ([[150],[256],[355],[444]],0x321201), ([[150],[155],[261],[449]],0x320210), ([[30],[155],[261],[449]],0x320210), ([[150],[256],[366],[558]],0x321301201230), ([[150],[244],[256],[298],[384],[540]],0x321341451521504), ([[0],[153],[158],[294]],0x310120321), ([[0],[156],[158],[360],[540]],0x310140430420), ([[0],[80],[176],[436]],0x321301), ([[0],[5],[158],[422]],0x321201), ([[150],[241],[349],[371]],0x310120), ([[0],[156],[250],[262],[360],[546]],0x532502542540514), ([[0],[151],[169],[295],[686]],0x431401120240430320312), ([[30],[155],[173],[439]],0x321302310120), ([[150],[256],[336],[384],[540]],0x310321342403)]

def co4 : List (List (List ℕ) × ℕ) := [([[0],[4],[151],[440]],0x320210), ([[150],[153],[160],[164],[240],[364]],0x320240452352543514421), ([[0],[177],[249],[267]],0x310120), ([[240],[248],[299],[388]],0x210130320321302), ([[240],[248],[337],[388]],0x210130320321201), ([[0],[56],[248],[320]],0x310120), ([[150],[204],[356],[366],[434]],0x210230312241310), ([[150],[256],[274],[300],[384],[427]],0x432452532312512541401453), ([[60],[156],[306],[332],[372],[440]],0x320310312351341240401), ([[0],[155],[305],[331],[371],[439]],0x531301150530320240), ([[150],[204],[252],[444]],0x320310), ([[150],[240],[258],[320],[384],[389]],0x520240432403312301350513521), ([[150],[240],[258],[281],[320],[384]],0x421401432430453423312130321), ([[150],[240],[251],[258],[320],[384]],0x421401420452432120231352312), ([[150],[155],[316],[382]],0x320310120231), ([[150],[154],[166],[305]],0x321302310120), ([[150],[154],[286],[305]],0x210130320312), ([[150],[154],[286],[341]],0x210130320312), ([[150],[154],[161],[286]],0x310120230312), ([[60],[156],[174],[378]],0x320210), ([[150],[162],[341],[384]],0x320210), ([[30],[159],[171],[263],[423],[688]],0x530543514421), ([[150],[162],[200],[254],[444],[679]],0x532543504410), ([[150],[162],[254],[444],[679],[754]],0x543514524502432403310), ([[60],[164],[176],[268],[310],[428],[663]],0x432402230362653615521430), ([[150],[162],[254],[444],[550],[679]],0x210240241452534514532503310), ([[150],[162],[254],[444],[665],[679]],0x420452534514532503310), ([[60],[268],[310],[322],[428],[542]],0x520512510541531321), ([[30],[155],[173],[247],[437],[672]],0x543524504412410120), ([[150],[162],[254],[444],[677],[679]],0x543524402514532503310), ([[0],[163],[175],[267],[309],[427],[662]],0x643653615604620430521), ([[150],[162],[190],[254],[326],[444],[679]],0x432462652632302310361653605510), ([[150],[162],[254],[444],[544],[679]],0x420452534514503430310), ([[150],[162],[254],[277],[444],[679]],0x532542504410), ([[150],[155],[173],[247],[437],[672]],0x543524504412410120), ([[150],[162],[254],[337],[444],[679]],0x542534504413301410), ([[150],[162],[254],[307],[444],[679]],0x532542504410), ([[0],[157],[169],[261],[421],[686]],0x542502540534514421), ([[0],[150],[157],[162]],0x320210), ([[0,30,89,90,120,209,299,389],[2,122],[16,75,136,375],[24,83],[48,138,167,197,227,347,348,377,407,438,538,598,677],[119,268,298,419,718,748],[168,311,467,497,610,647],[260,290,339,429,589,638,710,740],[263,432],[454,460,466,472,478,484,490,496,502,508,544,550,556,562,568,634,640,646,652,658,664,670,676,682,688,724,730,736,742,753,754],[470,530,554,560,669,752]],0x7434234929727327537838577549577a53525a3a05a65a16a31a03a40a64a14491951452592542705a457a3987958461631a86683896846a788578353505434939538a7956645945905954564504), ([[0,30,89,90,120,209,299,389],[6,126],[158,218,338,398,457,547,637,727],[168,198,228,348,378,408,539,611,648,678,719],[172,226,232,316,471,502,555,615,676,753],[180,210,270,300,360,390,569,599,629,749],[194,254,284,333,423,523,583,632,644,662,704],[202,292,322,508,531,561,591,621,640,652,670,682,688,742],[206,236,296,326,482,535,565,595,625,656,674,686,746,751],[233,323,509,562,622,683,689,754],[554,566,734,752]],0x8528323727525929323a28a3a53a957959858a5a656059826808907a39a8a39a137a2a79a75a47a84351a83a618a6), ([[150],[246],[270],[318],[440],[550]],0x542514521542532502231), ([[30],[151],[243],[247],[319],[327],[441]],0x531501560341521201260160620), ([[150],[158],[246],[326],[418],[440],[444],[675]],0x530340423472752513420462260), ([[150],[241],[325],[439]],0x321302210130), ([[0],[152],[171],[305],[323],[688]],0x321302210201341401150531130543530340450), ([[0],[155],[173],[307],[356],[569]],0x430320342452450412401520210150), ([[0],[155],[173],[307],[416],[569]],0x430320342452450412401520210150), ([[0],[155],[173],[307],[446],[569]],0x430320342450412401520210150), ([[0],[155],[173],[569],[688]],0x432413403410130), ([[0],[155],[173],[442],[569]],0x320210140), ([[0],[155],[173],[243],[569]],0x320210140), ([[0],[64],[155],[173],[569]],0x310320240), ([[0],[88],[323],[688]],0x320210), ([[0],[155],[250],[569]],0x310120), ([[0],[155],[280],[569]],0x310120), ([[0],[155],[421],[569]],0x321201130), ([[0],[155],[267],[569]],0x310120), ([[0],[155],[173],[567],[569]],0x432413403420210140), ([[0],[71],[305],[323],[688]],0x210230340)]

def co5 : List (List (List ℕ) × ℕ) := [([[0],[155],[173],[412]],0x320310120230), ([[0],[155],[569],[676]],0x310120), ([[0],[155],[173],[569],[753]],0x432413403410130), ([[0],[155],[173],[543],[569]],0x432413302403210130310), ([[0],[48],[155],[173],[569]],0x310320240), ([[0],[155],[173],[197],[569]],0x320210140), ([[0],[155],[173],[569],[670]],0x432413403410130), ([[0],[155],[173],[296],[307],[569]],0x432402430403312301350523320512520210150), ([[0],[155],[310],[569]],0x310120), ([[0],[155],[173],[266],[307],[569]],0x432402430403312301350523520320210150), ([[0],[155],[173],[436],[569]],0x320210140), ([[0],[155],[173],[352]],0x320310120230321), ([[0],[12],[155],[167],[551]],0x210231341), ([[0],[77],[155],[173],[569]],0x310320240), ([[0],[155],[173],[256],[569]],0x320210140), ([[0],[88],[155],[569]],0x320210), ([[0],[4],[159],[177],[543]],0x320210241), ([[0],[155],[208],[569]],0x310120), ([[0],[155],[261],[436]],0x320210), ([[150],[152],[244],[247],[316],[434],[548]],0x650640630620613652635513351), ([[150],[152],[244],[316],[320],[434],[548]],0x650640630620652645514), ([[150],[152],[170],[244],[316],[434],[548]],0x650620640630612653625512), ([[240],[251],[350],[685]],0x210130321320), ([[0],[156],[428],[438],[540]],0x310140420230), ([[60],[251],[261],[323],[688]],0x430310420210), ([[150],[422],[432],[444],[564]],0x430320413321), ([[30],[155],[439],[449]],0x321302), ([[150],[204],[434],[444]],0x321302), ([[150],[245],[422],[432]],0x321301), ([[60],[158],[176],[430],[440],[542]],0x420410430350520230), ([[150],[157],[168],[422],[432]],0x410431423), ([[0],[175],[429],[439],[541]],0x430310320240410120), ([[150],[152],[168],[339],[432],[667]],0x541504530421513), ([[150],[152],[159],[168],[314],[432],[667]],0x654615531504420260642412), ([[30],[159],[171],[173],[423],[688]],0x543524502413530), ([[60],[268],[308],[310],[322],[542]],0x531503510521241), ([[150],[152],[168],[432],[665],[667]],0x543514421504403), ([[150],[152],[168],[432],[436],[561],[667]],0x532563605540410160420452615541302), ([[150],[164],[423],[444],[679]],0x310321342413403420210), ([[150],[152],[168],[175],[432],[667]],0x543514401130403320), ([[150],[152],[168],[355],[432],[667]],0x543514401130403320), ([[150],[152],[168],[432],[436],[550],[667]],0x543403460654615521605630613321635614), ([[150],[152],[168],[347],[432],[436],[667]],0x643603613423351320), ([[150],[152],[168],[432],[667],[754]],0x543504514521), ([[150],[152],[168],[432],[667],[683]],0x521541504534), ([[30],[155],[157],[173],[437],[672]],0x432452504410130), ([[150],[152],[168],[432],[562],[667]],0x421451504534), ([[0],[157],[169],[171],[421],[686]],0x542502540534413), ([[150],[156],[282],[671]],0x321302), ([[150],[341],[430],[665]],0x210130), ([[150],[430],[665],[670]],0x310320), ([[0],[161],[177],[257],[295],[337],[664]],0x540530340453514431361653615645504604420), ([[60],[161],[175],[241],[279],[351],[678]],0x631641634453524432362653625605), ([[30],[291],[301],[317],[333],[431],[563]],0x652642654514431453563615631601), ([[30],[161],[175],[241],[279],[351],[678]],0x631641634453524432362653625605), ([[60],[291],[317],[431],[563]],0x320342413421401310120), ([[0],[161],[175],[241],[279],[351],[678]],0x631641624432362653625605620402230), ([[30],[278],[304],[318],[350],[448],[550]],0x653643654514421452562615621601), ([[30],[162],[178],[258],[296],[338],[665]],0x632642634453514431361653615605), ([[240],[288],[357],[446],[554]],0x321341401423)]

def co6 : List (List (List ℕ) × ℕ) := [([[150],[272],[286],[289],[444],[552]],0x540420452534413502), ([[150],[258],[348],[432],[437],[667]],0x543524502512513301140421), ([[150],[258],[268],[348],[432],[667]],0x532503513542514401130321), ([[60],[151],[259],[349],[433],[668]],0x510530513523541524412201230), ([[150],[306],[564],[671]],0x321302), ([[150],[162],[318],[546],[754]],0x432403413), ([[150],[162],[318],[546],[665]],0x432413403), ([[0],[155],[323],[551]],0x320210), ([[60],[156],[324],[552]],0x320210), ([[150],[263],[318],[546]],0x321201), ([[150],[162],[318],[546],[677]],0x432403413), ([[150],[164],[256],[259],[294],[328],[446],[560]],0x420452574734764713736613361), ([[60],[161],[253],[309],[325],[345],[443],[678]],0x763703743723423352512561271762706650635520240), ([[30],[161],[253],[309],[325],[345],[443],[678]],0x763703743723423352512561271762706650635520240), ([[30],[154],[170],[246],[284],[318],[436],[550]],0x762602610270732703310341463624612271742754534423701), ([[150],[154],[246],[302],[318],[338],[436],[671]],0x653615571705725702240), ([[150],[152],[164],[256],[294],[328],[446],[560]],0x430453564604620270740714675764716621), ([[60],[162],[176],[268],[276],[310],[428]],0x431453524502260640430530), ([[0],[161],[175],[267],[275],[309],[427]],0x431453524502260640430530), ([[150],[268],[312],[354],[667],[754]],0x543504514421), ([[150],[162],[268],[354],[667],[754]],0x543504524412), ([[30],[293],[439],[755]],0x320210), ([[180],[294],[440],[750]],0x320210), ([[0],[88],[172],[320],[687]],0x430420410210), ([[0],[158],[306],[540],[665]],0x310340423), ([[0],[5],[158],[306],[540]],0x432312201), ([[0],[158],[306],[312],[540]],0x430420230410), ([[0],[158],[306],[421],[540]],0x430420410230), ([[0],[46],[172],[320],[687]],0x431401301340420210430), ([[0],[73],[158],[306],[540]],0x421401201240430310420), ([[0],[158],[282],[306],[540]],0x430420320410), ([[0],[158],[252],[306],[540]],0x430420320410), ([[60],[317],[319],[351],[449],[551],[751]],0x640430463654625615621201620230), ([[30],[317],[319],[351],[449],[551],[751]],0x430463654625615621201230362340), ([[150],[152],[177],[260],[298],[667]],0x432402430230350523512), ([[150],[152],[260],[298],[357],[667]],0x421201150250530513341423), ([[150],[152],[206],[260],[298],[667]],0x542432453504530523512), ([[30],[153],[155],[263],[271],[670]],0x320312251351541524402430), ([[0],[180],[354],[689]],0x321201130), ([[180],[342],[420],[440]],0x321301320), ([[30],[341],[439],[449]],0x321201230), ([[240],[278],[347],[436],[544]],0x320210140431321423), ([[240],[243],[253],[291],[449],[557]],0x531501140450534513521542402120240432403320312), ([[0],[3],[150],[158]],0x310120), ([[150],[282],[440],[449],[750]],0x420230410), ([[150],[250],[282],[440],[750]],0x432302310), ([[60],[169],[271],[429],[751]],0x432312301), ([[0],[155],[287],[445],[755]],0x431301140421), ([[60],[156],[288],[446],[750]],0x432312301), ([[150],[263],[282],[440],[750]],0x432302310), ([[0],[170],[172],[267],[306],[424],[568]],0x651641631301623635523352), ([[0],[168],[172],[264],[306],[308],[689]],0x510561560625635613341), ([[0],[160],[170],[172],[306],[424],[568]],0x310120261260642652360615531), ([[0],[3],[172],[264],[306],[424],[689]],0x621652635613341641601), ([[0],[84],[150],[440]],0x321302), ([[0],[5],[247],[445]],0x320210130320), ([[240],[428],[553],[752]],0x320310120321), ([[240],[428],[553],[566]],0x320310120321), ([[150],[152],[154],[164],[309],[366],[665]],0x630623352512531563503241643403402560460624), ([[150],[152],[154],[164],[279],[366],[665]],0x630623352512241543531503643403564460624462560)]

def co7 : List (List (List ℕ) × ℕ) := [([[150],[152],[154],[164],[249],[366],[665]],0x653523362643603512241531503624462560), ([[150],[204],[366],[665]],0x320210), ([[30],[155],[371],[670]],0x310320), ([[150],[366],[384],[665]],0x310120), ([[60],[324],[378],[558]],0x310320), ([[150],[366],[558],[665]],0x321302), ([[150],[155],[371],[670]],0x320310), ([[150],[154],[164],[366],[665],[670]],0x520532513301340540), ([[150],[164],[199],[366],[665]],0x310321201230340), ([[150],[164],[289],[366],[665]],0x310321201230340), ([[150],[155],[166],[382],[681]],0x420410120421231342), ([[150],[164],[319],[366],[665]],0x310321201230340), ([[150],[263],[366],[665]],0x320210), ([[60],[156],[372],[671]],0x320310), ([[0],[155],[371],[670]],0x321201), ([[150],[246],[564],[671]],0x321302), ([[150],[246],[335],[671]],0x321301120231230), ([[150],[155],[246],[671]],0x321302210130), ([[150],[152],[164],[168],[382],[409]],0x321341423302352502530), ([[150],[152],[164],[275],[382]],0x320312341), ([[150],[152],[164],[305],[382]],0x431321302), ([[240],[251],[350],[750]],0x210130321), ([[150],[244],[246],[256],[550],[564]],0x530543514521231524), ([[60],[154],[248],[250],[260],[554]],0x410120231352342543542), ([[0],[153],[247],[249],[259],[553]],0x530310340450510521542201140), ([[30],[325],[429],[439],[441],[674]],0x532513501520301210140), ([[150],[244],[246],[256],[550],[552]],0x543514531523503524432302), ([[150],[244],[246],[256],[550],[750]],0x530543514521231524), ([[150],[244],[246],[256],[550],[685]],0x543514521231503524), ([[150],[244],[246],[256],[540],[550]],0x431451504524532302), ([[150],[163],[244],[246],[256],[550]],0x521241431531543403), ([[180],[420],[440],[685]],0x320210), ([[30],[439],[449],[684]],0x310120), ([[60],[248],[266],[268],[542]],0x431423302210140420412), ([[60],[312],[426],[428],[446],[661]],0x420250530340420542412), ([[150],[244],[246],[256],[372],[384],[550]],0x432413451521261231302631), ([[150],[244],[246],[256],[282],[550]],0x432413451534403524532302), ([[150],[246],[256],[267],[550]],0x321341421201), ([[60],[241],[259],[261],[565]],0x432312302412), ([[240],[242],[252],[371],[546]],0x410130120421420), ([[240],[252],[293],[546]],0x321201), ([[30],[167],[243],[261],[263],[567]],0x530320240540524412), ([[150],[192],[244],[246],[256],[550]],0x431421251531543403), ([[0],[167],[243],[261],[263],[567]],0x420450530320240524412), ([[60],[168],[244],[262],[264],[372],[568]],0x420230350543463423624412), ([[240],[245],[263],[373],[569]],0x432302210412), ([[150],[244],[246],[256],[550],[667]],0x543524514531503523), ([[0],[247],[265],[267],[541]],0x320210140420412), ([[240],[280],[299],[544]],0x321201), ([[240],[280],[544],[569]],0x310321), ([[150],[191],[260],[282],[298],[316]],0x543423352513503412251501), ([[0],[158],[259],[542]],0x310320210), ([[0],[170],[242],[248],[346],[687]],0x510541421540530), ([[0],[170],[242],[346],[447],[687]],0x510531321540530), ([[0],[7],[151],[289],[315],[423],[547]],0x650530320260610130641634453631360), ([[0],[69],[170],[242],[346],[687]],0x520542432540510), ([[30],[275],[301],[439],[563]],0x321201130320240), ([[0],[170],[188],[242],[346],[687]],0x510541431540520), ([[0],[39],[170],[242],[346],[687]],0x520542432540510), ([[0],[50],[282],[308],[446],[540]],0x530523342520510)]

def co8 : List (List (List ℕ) × ℕ) := [([[0],[170],[242],[278],[346],[687]],0x510541421540530), ([[0],[170],[172],[242],[346],[687]],0x420250510140421251231531523), ([[30],[155],[257],[319],[331]],0x431301340413140421401), ([[0],[74],[282],[308],[446],[540]],0x321302310120150231351530523342520), ([[30],[160],[298],[324],[432]],0x321301120231320342302), ([[0],[15],[155],[257],[331],[672]],0x421402201140150540420250542432), ([[60],[264],[312],[426],[428],[446]],0x421431403350402450530523), ([[150],[244],[246],[256],[372],[384],[438]],0x650645614431423451302), ([[30],[247],[325],[439],[441]],0x321302240), ([[30],[167],[243],[261],[263],[425]],0x541431403320240412), ([[150],[192],[244],[246],[256],[438]],0x530513521231302241431350403), ([[0],[167],[243],[261],[263],[425]],0x541431403420320240412), ([[60],[168],[244],[262],[264],[372],[426]],0x650635503320240412), ([[150],[163],[244],[246],[256],[438]],0x530320312241431403), ([[0],[151],[158],[362]],0x320310120), ([[0],[243],[248],[687]],0x320310), ([[150],[162],[354],[550],[667]],0x420432403410431423413), ([[150],[162],[354],[419],[667]],0x420432403410431423302), ([[150],[162],[354],[667],[670],[752]],0x320342403350510453513541521542), ([[150],[162],[354],[359],[667]],0x420432403410431423302301), ([[150],[160],[183],[252],[308],[362]],0x540430420210230342452), ([[150],[160],[252],[280],[308],[362],[409]],0x654524604462634413403450310150560520562602620), ([[30],[156],[176],[248],[304],[388]],0x521501520201240452432502230210), ([[240],[251],[350],[552]],0x210130321), ([[0],[258],[672],[689]],0x310321), ([[0],[258],[287],[689]],0x310321), ([[150],[348],[350],[384],[391]],0x432413403301), ([[0],[9],[156],[168],[685]],0x421201402230410130321), ([[150],[241],[263],[439]],0x310120), ([[30],[325],[361],[439],[441]],0x320210140), ([[150],[243],[261],[263],[371]],0x431401120240), ([[60],[312],[378],[426],[428],[446]],0x531503540420), ([[30],[167],[243],[261],[263],[371]],0x421402230350), ([[0],[167],[243],[261],[263],[371]],0x530320240412), ([[150],[252],[263],[431]],0x310320), ([[0],[153],[325],[541]],0x320310), ([[150],[154],[166],[320],[439],[552],[671]],0x542432413512541461654605), ([[60],[156],[170],[174],[310],[542],[661]],0x652605530543630310), ([[60],[158],[312],[324],[328],[556]],0x541531501540430350543423), ([[60],[153],[307],[319],[323],[551]],0x531501541401130340423450), ([[150],[154],[166],[245],[320],[552],[671]],0x210130341453503360), ([[0],[151],[155],[167],[321],[672]],0x541524504510120250512231), ([[0],[159],[175],[680]],0x310320312201230), ([[30],[168],[244],[298],[432],[540]],0x543514523502401120230352512543503), ([[30],[257],[311],[331],[445],[688]],0x521531543504201240430453524513130503), ([[0],[64],[242],[326],[346],[430],[673]],0x653625532362602630310321210150540), ([[0],[5],[157],[263],[287],[421],[559]],0x531563623613621201501130341301320250), ([[0],[258],[282],[569]],0x210130), ([[0,30,89,120,209,389],[28,87],[44,74,104,134,193,253,283,344,373,374,404,434,594,643],[97,276,306,397,492,726],[198,228,288,318,504,527,557,587,617,636,648,666,678,684,738,755],[208,238,298,328,454,478,484,502,508,537,567,568,597,627,634,646,658,664,676,682,688,736,748,753],[256,706],[257,287,336,426,586,635,707,737],[332,631,661,703,733]],0x653503340420482483874824250560615571761681821521582805820860863876847827270875782837817763741673764), ([[150],[276],[354],[665]],0x321301), ([[150],[154],[248],[260],[388],[544]],0x540510140420230514), ([[150],[154],[248],[260],[305]],0x421402230), ([[150],[246],[294],[305]],0x210130), ([[150],[162],[268],[335],[366],[428]],0x543504423410), ([[30],[259],[315],[327],[381],[449]],0x432413401450), ([[150],[268],[366],[428],[665]],0x432413403320), ([[150],[162],[268],[297],[366],[428]],0x543504410523), ([[150],[162],[268],[348],[366],[428]],0x543523503504540410), ([[150],[162],[250],[378],[440]],0x431401420), ([[150],[162],[366],[378],[428]],0x421431423402321210)]

def co9 : List (List (List ℕ) × ℕ) := [([[150],[162],[198],[366],[428]],0x431403421402430310), ([[60],[162],[174],[378],[440]],0x432402430413321230), ([[150],[162],[268],[366],[428],[544]],0x543524514504532513430), ([[150],[162],[268],[366],[428],[754]],0x543524514504403430310), ([[60],[259],[315],[327],[381]],0x432413401), ([[150],[162],[366],[387],[428]],0x432402210), ([[150],[162],[268],[366],[428],[677]],0x543524514504403430310), ([[150],[162],[268],[366],[383],[428]],0x532342312412503310), ([[150],[162],[268],[366],[428],[682]],0x543523513403310), ([[150],[162],[203],[268],[366],[428]],0x543423413312504410), ([[150],[162],[313],[366],[428]],0x431421432403310), ([[150],[162],[366],[428],[439]],0x321341421423302210), ([[150],[162],[349],[366],[428]],0x431403421402430310), ([[150],[157],[168],[384],[446]],0x432403410421432231302), ([[60],[250],[306],[318],[372]],0x421201240140431423), ([[30],[161],[173],[377],[439]],0x432413402410431321), ([[0],[161],[173],[377],[439]],0x432402230430413321), ([[150],[155],[162],[268],[366],[428]],0x541504431420), ([[0],[156],[241],[250],[262],[360],[540]],0x653523362613603543564624502650614), ([[0],[156],[262],[445],[540]],0x421402210140430), ([[0],[156],[250],[262],[360],[441],[540]],0x620652605640610140532), ([[0],[156],[250],[259],[262],[540]],0x420450520532530514), ([[0],[156],[360],[428],[540]],0x430420410120), ([[0],[81],[322],[388],[687]],0x320240430410), ([[0],[250],[257],[262],[360],[540]],0x421231201250540), ([[0],[156],[338],[360],[540]],0x310140430420), ([[0],[38],[156],[360],[540]],0x320240430410), ([[0,89,120,389],[12,71,132,371],[32,92,122,181,271,332,361,392,422,582,631,721],[46,136,165,195,225,345,346,375,405,436,536,596,608,645,675,716],[158,218,338,398,457,547,727],[174,234,354,414,473,515,545,557,563,617,653,684,695,725,743,755],[180,240,270,349,439,539,599,630,648,678,690,720],[187,247,277,356,446,516,576,637,655,685,697],[227,317,503,556,616,677,683,754],[256,286,706,736],[260,290,339,429,589,638,710,740],[282,312,581,611]],0xba2b32ba3b6ab1aa62ab6b0ab82b4ab13b84b83b81b788478545b48678566b5b95b69b09a42b74b64897893b98891985895a74), ([[150],[154],[246],[260],[316],[671]],0x543403350523542402513), ([[150],[281],[568]],0x210), ([[150],[204],[444],[568]],0x320210), ([[150],[355],[444],[568]],0x320210), ([[150],[155],[449],[543]],0x321201), ([[30],[155],[449],[543]],0x321201), ([[0],[153],[447],[541]],0x310120), ([[150],[191],[568]],0x210), ([[150],[154],[305],[316]],0x321302210130), ([[150],[154],[161],[316]],0x310120230312), ([[150],[154],[316],[341]],0x210130320312), ([[150],[258],[281],[336],[388]],0x210140430423312421), ([[150,330,479,509,623,659,689,701,731],[263,293,342,402,432,533,592,713,743],[461,467,473,491,497,545,551,557,563,641,653,671,725,755]],0x210), ([[240],[551],[667]],0x210), ([[240],[432],[544],[684]],0x321301), ([[240],[667],[755]],0x210), ([[240],[660],[667]],0x210), ([[240],[667],[684]],0x210), ([[150],[162],[332],[366],[403]],0x432413403310), ([[150],[162],[289],[332],[346],[366]],0x432403420452250510), ([[150],[250],[268],[440]],0x321302310), ([[150],[162],[337],[446]],0x310320312201), ([[150],[162],[301],[446]],0x310320312201), ([[150],[262],[669],[676]],0x320210231130), ([[0],[155],[267],[323]],0x310120), ([[150],[155],[173],[439]],0x321302310120), ([[0],[175],[429],[680]],0x310120), ([[60],[268],[312],[324],[556]],0x430310413321), ([[0],[155],[167],[421],[672]],0x410130431321), ([[30],[268],[312],[324],[556]],0x430310413321), ([[30],[155],[167],[421],[672]],0x410130431321), ([[60],[154],[248],[260],[340],[388]],0x510540420410421201130432)]

def co10 : List (List (List ℕ) × ℕ) := [([[0],[3],[156],[250],[262],[342],[360]],0x432452512312561601241), ([[30],[289],[325],[361],[429],[441]],0x410130120320250), ([[60],[289],[361],[429],[441]],0x410130120), ([[0],[156],[262],[342],[360],[397]],0x541534503340423412), ([[150],[244],[256],[336],[384],[685]],0x521531543423402523502), ([[0],[156],[250],[262],[342],[360],[362]],0x642614421261642604631450534513432), ([[0],[86],[286],[322],[388],[426],[438]],0x632613312621201240452534301120251652), ([[0],[156],[250],[262],[342],[360],[392]],0x643614621642654605534513432), ([[240],[252],[332],[380],[442]],0x432412402403410), ([[0],[156],[243],[250],[262],[342],[360]],0x641654625602230352542), ([[240],[252],[293],[332]],0x321201), ([[0],[175],[286],[426],[438]],0x210231341), ([[0],[159],[250],[262],[342],[360]],0x431451501421432), ([[0],[9],[250],[262],[342],[360]],0x321341401150), ([[240],[245],[263],[355],[373]],0x432402210312), ([[0],[156],[250],[262],[342],[360],[423]],0x640614421261631651605645450534513432), ([[0],[156],[262],[307],[342],[360]],0x531503543524512), ([[240],[243],[252],[332],[380]],0x431321301401130320), ([[150],[249],[267],[359],[377]],0x420230412431403312), ([[0],[156],[250],[262],[342],[360],[682]],0x531543504460620634), ([[180],[252],[332],[440]],0x320210), ([[150],[184],[298],[444]],0x321302310321), ([[150],[152],[154],[170],[305],[386]],0x542504530513), ([[150],[152],[168],[307],[384]],0x421431321342402), ([[150],[152],[168],[277],[384]],0x421431321342402), ([[150],[152],[168],[187],[384]],0x421431321342402), ([[150],[152],[157],[168],[384]],0x431421231342403), ([[0,89,120,389],[33,93,182,272,302,333,393,488,632,722],[152,212,332,392,523,625,662,703],[178,238,358,418,477,519,549,561,567,621,657,688,699,729,747,753],[205,235,295,325,451,475,481,499,505,534,564,565,594,624,631,643,655,661,673,679,685,733,745,750],[243,273,352,412,442,513,543,572,651,693,723,741],[252,282,522,552,702,732],[257,287,336,396,426,527,557,586,635,707,725,737],[258,288],[342,432],[453,483,507,633,663,681,687,752]],0xa868368a3a78a47794924784a64a36653a566a5a16a06982693a505908979a89a5a399033a0a19a28a24a12a51a31412), ([[150],[244],[256],[359],[448]],0x320342412401430), ([[240],[252],[444],[569]],0x321301), ([[0],[151],[305],[371],[439]],0x432403410), ([[150],[154],[256],[358],[384],[540]],0x321342453513541521402502504), ([[0],[177],[253],[295],[355],[381]],0x521532543504430310), ([[150],[153],[176],[252],[294],[380]],0x532543504510130341421), ([[0],[173],[177],[249],[291]],0x321201140430320), ([[150],[154],[256],[305]],0x210130320312), ([[150],[154],[251],[256],[298],[384]],0x320312251541534503), ([[150],[154],[161],[256]],0x310120230312), ([[150],[154],[256],[341]],0x210130320312), ([[150],[154],[256],[298],[384],[685]],0x521531543423402523502), ([[0],[162],[186],[270]],0x210230310321), ([[150],[288],[294],[312],[348]],0x432412402), ([[150],[294],[348],[354],[402]],0x421231201), ([[0],[151],[177],[295],[349],[355]],0x543413403320), ([[60],[151],[295],[349],[355]],0x432312302), ([[150],[348],[354],[558]],0x321302301), ([[150],[275],[335],[359]],0x210230), ([[150],[154],[298],[352],[358],[371]],0x320350523342312), ([[150],[298],[341],[352],[358],[384]],0x532302503310341250), ([[30],[287],[293],[311],[347]],0x432412402), ([[150],[298],[352],[358],[384],[401]],0x542502402210231540), ([[150],[240],[252],[263],[366]],0x431321301), ([[150],[252],[262],[439]],0x321301), ([[150],[157],[168],[298],[384]],0x310321241402), ([[150],[162],[280],[349]],0x321302), ([[150],[162],[280],[366],[439]],0x431421402), ([[150],[154],[260],[368],[388],[544]],0x431403320420452412512450514), ([[150],[154],[260],[305],[368],[388]],0x530310150540420514513), ([[150],[156],[304],[434],[671]],0x310341423403), ([[0],[155],[257],[447]],0x321301)]

def co11 : List (List (List ℕ) × ℕ) := [([[150],[240],[348],[384],[427]],0x320312341421), ([[150],[157],[240],[348],[384]],0x430413321), ([[0],[165],[303],[367],[547]],0x431321302240), ([[0],[155],[243],[323],[567]],0x420230410130310), ([[150],[152],[320],[384],[564],[675]],0x530540534523312514341), ([[150],[152],[266],[320],[384],[564]],0x431403350523542512502240452451), ([[60],[156],[324],[446],[661]],0x430310420210), ([[60],[160],[248],[328],[542]],0x430420410423302130340410423), ([[150],[152],[262],[384],[564]],0x320240412432), ([[150],[152],[240],[320],[384],[556],[564]],0x653623352562615501130350563645623605), ([[150],[152],[240],[320],[384],[436],[564]],0x520562560645635615623), ([[150],[152],[240],[267],[320],[384],[564]],0x431301320342463653613624160), ([[150],[263],[318],[440],[685]],0x432312301201), ([[240],[373],[427],[672]],0x320310), ([[150],[305],[373],[672]],0x321201130), ([[150],[275],[382],[562]],0x320210130), ([[150],[185],[382],[562]],0x320210130), ([[0],[151],[319],[441],[686]],0x420210410431301140431420), ([[60],[157],[159],[361],[541]],0x310140430420), ([[150],[152],[173],[240],[320],[384],[564]],0x421261642634423402462634602652), ([[150],[256],[336],[353],[384]],0x410421432413), ([[150],[256],[336],[384],[670]],0x310321342413), ([[150],[157],[256],[336],[384]],0x420432413), ([[150],[157],[263],[343],[361]],0x421432403420), ([[150],[162],[296],[301],[366],[448]],0x532512531503540301410), ([[0],[159],[177],[293],[363],[445]],0x531503501520542120412), ([[240],[368],[380],[667]],0x310120230), ([[0],[184],[388],[675]],0x321201), ([[150],[154],[246],[318],[436],[544]],0x320250542514), ([[150],[163],[318],[432]],0x320312), ([[60],[176],[268],[310],[314],[378],[428]],0x641624432413301160650320), ([[0],[165],[169],[261],[303],[371],[421]],0x431351561621241402430350260), ([[30],[173],[263],[381]],0x310321302), ([[150],[240],[337],[388]],0x320310321), ([[0],[155],[261],[371]],0x320210), ([[150],[256],[263],[366]],0x210231301320), ([[150],[155],[173],[371]],0x310120), ([[0],[152],[164],[303],[380]],0x321302340), ([[150],[268],[318],[348],[384]],0x432413403), ([[150],[197],[268],[318],[384]],0x431421401), ([[30],[162],[250],[300],[366]],0x430410420), ([[150],[155],[173],[291]],0x320310), ([[0],[159],[252],[382]],0x321201), ([[150],[154],[260],[356],[388],[544]],0x320340413420240452412512450514), ([[150],[154],[260],[305],[356],[388]],0x530310150540514420230352513512312), ([[150],[282],[311],[384]],0x320210), ([[60],[174],[246],[358],[378],[430]],0x321341423352512531321453502504510210140), ([[150],[252],[334],[366],[384],[436]],0x210240412251501520210452531534503301340), ([[150],[252],[311],[384]],0x320210), ([[0],[151],[241],[439]],0x310120), ([[150],[263],[311],[377]],0x320210), ([[150],[242],[386],[429],[440]],0x420210140430320240412231341), ([[150],[240],[384],[427],[438]],0x420412231341), ([[150],[157],[240],[384],[438]],0x430413421), ([[150],[241],[243],[263],[381]],0x321302210241401201130), ([[240],[242],[262],[449]],0x321302), ([[30],[361],[439],[441],[449]],0x432312402302240), ([[150],[155],[171],[311],[377],[431],[443]],0x632312201240603452504560301160340), ([[30],[155],[171],[311],[431],[443]],0x530523342403402450510), ([[0],[155],[171],[311],[377],[431],[443]],0x630623352503502560640610)]

def co12 : List (List (List ℕ) × ℕ) := [([[60],[168],[246],[258],[308],[324],[372]],0x210241431403301320260250), ([[60],[151],[319],[381],[563]],0x420432413302210140), ([[150],[291],[328],[562]],0x321301), ([[30],[173],[321],[688]],0x320310), ([[150],[153],[173],[321],[361],[688]],0x521541534401130320352), ([[150],[154],[302],[322],[384],[391],[566]],0x653605643604610120231342620625240250452512531543403504261), ([[150],[154],[302],[322],[384],[540],[566]],0x430453513561625645504), ([[150],[160],[328],[368],[540],[665]],0x510531523341421452504), ([[150],[160],[291],[328],[368],[665]],0x543413504401420514501120230350), ([[150],[153],[160],[240],[252],[364]],0x321301150540), ([[0],[180],[294],[440]],0x321301), ([[0],[155],[157],[323],[445]],0x420230410130), ([[60],[156],[158],[324],[446]],0x420230410), ([[0],[151],[153],[241],[319],[385]],0x521201240130), ([[150],[152],[263],[318],[440]],0x321241402), ([[150],[251],[384],[438]],0x320312301), ([[150],[161],[316],[384]],0x320312201130), ([[150],[275],[316],[382]],0x320310120231), ([[150],[185],[316],[382]],0x320310120231), ([[30],[155],[257],[449]],0x321301), ([[150],[155],[257],[449]],0x321301), ([[150],[252],[444],[672]],0x320210), ([[150],[252],[355],[444]],0x320310), ([[150],[161],[263],[425]],0x320310321120), ([[0],[153],[155],[243],[323],[387]],0x521201130340240420), ([[150],[152],[240],[320],[384],[447]],0x510140530320240412452312251532531), ([[60],[156],[324],[326],[362],[446]],0x531503301320342501510210), ([[150],[158],[252],[273],[294],[362]],0x430423312351), ([[150],[274],[295],[334],[384]],0x420230310), ([[0],[249],[297],[357]],0x310120230320), ([[30],[273],[307],[333],[373],[441]],0x432403350510), ([[0],[360],[371],[568]],0x321201230), ([[0],[153],[158],[176]],0x321201), ([[150],[155],[173],[443]],0x310120), ([[0],[155],[439],[447]],0x321301), ([[0],[9],[162],[426]],0x321201), ([[150],[154],[251],[286],[298],[384]],0x320312251541534503), ([[0],[168],[264],[380],[545]],0x410430423312241), ([[0],[168],[264],[293],[380]],0x310340423412231), ([[0],[155],[302],[310],[368],[424]],0x532342302210241451401130340453513), ([[150],[154],[166],[341],[372]],0x210130320240432312), ([[150],[154],[161],[166],[372]],0x310120230340423312), ([[0],[158],[303],[372]],0x321201302), ([[0],[175],[247],[421],[427]],0x430410120), ([[0],[177],[249],[443]],0x321301320210)]

def co : List (List (List ℕ) × ℕ) := co0 ++ (co1 ++ (co2 ++ (co3 ++ (co4 ++ (co5 ++ (co6 ++ (co7 ++ (co8 ++ (co9 ++ (co10 ++ (co11 ++ (co12))))))))))))

set_option maxRecDepth 20000 in
lemma co0_ok : co0.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co1_ok : co1.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co2_ok : co2.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co3_ok : co3.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co4_ok : co4.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co5_ok : co5.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co6_ok : co6.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co7_ok : co7.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co8_ok : co8.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co9_ok : co9.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co10_ok : co10.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co11_ok : co11.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co12_ok : co12.all cutOk = true := by decide +kernel

lemma co_ok : ∀ r ∈ co, cutOk r = true := by
  intro r h
  simp only [co, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact List.all_eq_true.mp co0_ok r h
  · exact List.all_eq_true.mp co1_ok r h
  · exact List.all_eq_true.mp co2_ok r h
  · exact List.all_eq_true.mp co3_ok r h
  · exact List.all_eq_true.mp co4_ok r h
  · exact List.all_eq_true.mp co5_ok r h
  · exact List.all_eq_true.mp co6_ok r h
  · exact List.all_eq_true.mp co7_ok r h
  · exact List.all_eq_true.mp co8_ok r h
  · exact List.all_eq_true.mp co9_ok r h
  · exact List.all_eq_true.mp co10_ok r h
  · exact List.all_eq_true.mp co11_ok r h
  · exact List.all_eq_true.mp co12_ok r h

def qo0 : List (List ℕ × List ℕ) := [([150,192,252,282,421],[540]), ([258,259,427,428],[540]), ([150,192,252,282,421,563],[540]), ([241,259,350,410,440],[540]), ([150,192,282,312,551],[540]), ([150,192,282,312,551,563],[540]), ([246,247,277,445,446],[540]), ([163,246,276,343,445],[540]), ([151,324,552,564,672],[360]), ([268,269,437,438],[754]), ([27,146,246,446],[174,540]), ([2,32,122,671,689,754],[156,250,262,360]), ([195,254,255,285,423,424],[296]), ([204,264,294,343,433,445],[540]), ([163,246,276,307,445],[540]), ([151,169,324,552,564],[360]), ([250,251,420,449],[754]), ([78,168,198,257,312,551],[174,540]), ([242,243,351,411,441,442],[340]), ([19,49,78,139,168,198,312],[174,540]), ([165,194,195,254,284,423,554],[296]), ([169,324,552,564,684],[360]), ([540,661,689,750],[156,174,360]), ([311,329,419,550,665,677,689,754],[360]), ([135,254,284,333,423,435],[308]), ([266,267,435,436],[752]), ([129,248,278,357,368,429,447],[302]), ([540,568,689,754],[156,174,360]), ([67,97,163,246,276,343],[540]), ([246,247,445,446],[540]), ([244,245,443,444],[754]), ([198,258,259,427,428],[438,540]), ([243,285,315,352,442,681],[160]), ([36,126,155,185,329,336,426,665],[174]), ([150,324,414,445,563],[540]), ([179,244,274,544],[262]), ([64,243,255,285,334,364,424],[160]), ([151,169,181,540,552,564,679,750],[360]), ([165,195,267,346,436,675],[296]), ([150,192,282,312],[540]), ([78,257,269,299,348,438],[174]), ([161,166,310],[340]), ([150,324,414,445],[540]), ([150,252,282,421],[540]), ([243,255,334,394,424],[752]), ([257,299,329,336,426,665],[174]), ([195,267,285,315,346,406,436,675],[296]), ([131,250,280,370,431,449],[304]), ([153,266,296,333,435,566],[308]), ([71,101,167,250,280,311,371,401,550],[322]), ([540,671,689,754],[156,174,360]), ([288,558,689],[156,174,360]), ([147,266,296,345,386,435,447],[320]), ([342,540,671],[306,324,360]), ([36,126,155,185,329,336,365,426,665],[174]), ([164,344,404,553,559,673,685],[326]), ([0,89,151,540],[158,360,440]), ([150,282,312],[540]), ([121,122,421,422],[540]), ([74,135,254,284,423],[308])]

def qo1 : List (List ℕ × List ℕ) := [([150,162,192,545,551],[540]), ([161,166,310,676],[340]), ([242,243,441,442],[752]), ([260,261,429,430],[752]), ([53,54,113,173,202,292,354],[244,432]), ([69,99,165,248,278,309,399,548],[320]), ([256,257,425,426],[754]), ([169,198,288,318,557,558,684],[360]), ([179,274,304,544],[262]), ([171,243,315,352,442,681],[340]), ([150,312,551,557],[432,540]), ([177,249,321,358,448,687],[346]), ([87,117,153,266,296,327,417,566],[308]), ([0,89,151,540],[338,360,440]), ([29,148,248,448],[176,326]), ([540,568,689,754],[306,324,360]), ([540,558,689,750],[156,174,360]), ([257,329,336,426,665],[174]), ([3,544,689,754],[156,328]), ([50,140,169,199,313,350,379,440,679],[158]), ([258,288,367,397,546,558],[156]), ([204,264,294,384,433,445],[673]), ([251,263,342,402],[754]), ([171,254,284,315,423,554],[296]), ([251,269,330,390,420],[754]), ([150,162,192,551],[540]), ([35,65,95,125,244,444],[426]), ([255,267,346,406,436],[752]), ([254,255,423,424],[752]), ([195,254,284,285,315,423,554],[296]), ([438,669,677,752],[302,304,308,322,360]), ([324,552,564,672,684],[360]), ([150,162,275,305,545],[432,540]), ([20,49,50,79,109,139,140],[540]), ([152,177,326],[356]), ([151,324,552,564],[360]), ([177,260,290,321,429],[554]), ([243,255,334,394,424],[554]), ([266,327,417,435,566],[346]), ([245,287,317,354,444],[689]), ([540,568,689,754],[156,324,360]), ([243,255,285,334,364,394,424],[340]), ([171,254,284,351,423,554],[326]), ([179,544,556,568,683,754],[262]), ([286,544,556,669,675,687,752],[154,172,310]), ([41,71,101,131,250,420],[432]), ([301,540,661,667,689,750],[156,174,328,360]), ([258,288,397,558,689],[156,174,328,360]), ([168,169,198,312,557],[360]), ([540,661,689,750],[306,324,360]), ([2,3,32,62,92,122,689],[0,156,250,262,360]), ([69,99,165,248,278,309,548],[260]), ([179,274,304,359,544],[262]), ([179,359,544,550,556,568,754],[262]), ([69,99,165,248,278,309,369,399,548],[320]), ([540,558,689,750],[306,324,360]), ([178,179,208,322,567],[280]), ([179,244,274,359,544,688],[262]), ([2,32,122,671,689,754],[156,262,280,306,360]), ([241,259,271,350,380,410,440],[673])]

def qo2 : List (List ℕ × List ℕ) := [([5,65,244,444],[156,306]), ([2,122,329,689],[250,322,360]), ([38,68,98,128,258,428],[246]), ([540,661,689,750],[156,324,360]), ([540,558,689,750],[156,324,360]), ([167,250,280,347,449,550],[322]), ([62,241,253,283,332,362,422],[158]), ([56,62,205,356,362,685],[158,246,326]), ([206,266,296,345,386,435,447],[290]), ([187,259,277,307,338,398,428,667],[288]), ([163,324,343,552,564,672],[246,360]), ([198,288,318,546,558,672],[156]), ([80,241,259,271,350,380,440],[176]), ([175,288,318,355,546,558],[156]), ([329,336,557,665],[360]), ([151,181,253,332,422,661],[282]), ([259,271,301,338,428],[673]), ([181,253,271,301,332,392,422,661],[282]), ([344,554,673,752],[266,308,320]), ([344,554,675,752],[266,308,320]), ([22,81,111,179,359],[172,274]), ([207,266,267,297,435,436],[278]), ([171,254,284,351,554],[266]), ([195,334,394,424,663,675],[316]), ([78,168,198,257,312],[174,540,754]), ([344,554,560,673,675,752],[170,266,308,430]), ([160,190,549,550],[172]), ([54,144,317,354,444,683],[432]), ([170,200,259,350,410,680],[540]), ([47,77,107,137,256,426],[438]), ([133,252,282,421,433],[306]), ([42,71,72,102,191,250,251,281],[262]), ([41,42,71,101,161,190,191,250,280],[262]), ([42,71,101,102,191,250,280,281,311],[262]), ([56,176,205,257,356],[174,306,540]), ([116,146,246,416,446],[266,540]), ([67,246,416,446],[266,540]), ([247,259,338,398,428,547],[540]), ([160,303,340,561,669],[274]), ([154,303,328,567],[274]), ([173,202,292,322,561,562],[274]), ([102,281,311,342,402,432,671,683],[324,438]), ([259,428,556,665,754],[298,324,438]), ([342,402,432,557,671,683],[324]), ([242,243,441,442],[340]), ([206,266,296,435,447],[752]), ([206,266,296,435,566,680],[308]), ([322,327,681],[298,340]), ([178,322,327],[298]), ([49,79,198,258,259,428],[438,540]), ([55,56,85,115,204,205,264,294,295],[246,540]), ([64,243,255,285,334,424],[160]), ([5,35,125,154,184,328],[160,426]), ([247,277,445,446],[540]), ([243,261,352,412,442],[752]), ([135,267,435,436],[308,752]), ([247,257,287,356,446],[276,540]), ([194,254,284,423,435],[752]), ([255,334,394,424,682],[752]), ([196,255,286,316,406,676,682],[752])]

def qo3 : List (List ℕ × List ℕ) := [([264,315,434],[256,266,432]), ([92,121,122,392,421,422],[0,242,540]), ([200,259,290,320,410,680],[540]), ([346,406,436,549,561,567,675,753],[268]), ([257,269,348,408,438],[754]), ([58,88,118,148,358,418,448,687],[266]), ([58,88,118,178,208,358,418,687],[172,266]), ([195,255,267,285,424],[296,444]), ([36,126,155,329,336,426,665],[444]), ([150,252,282,421,563],[540]), ([150,282,312,563],[540]), ([56,176,257,287,356],[306,540]), ([554,566,667,673,685,750,752],[302,308,320]), ([356,554,566,667,685,752],[302,308,320]), ([150,162,192],[540]), ([194,254,255,423,424],[278,752]), ([166,208,268,298,437,549],[556]), ([321,322,412,681,682],[340]), ([20,49,50,79,140,259],[438,540]), ([281,311,562,671,683,689,754],[438]), ([56,146,205,257,356,446],[174,276,540]), ([56,176,205,257,356],[174,276,540]), ([58,88,118,148,248,448],[266]), ([179,274,304,359,544,688],[262]), ([71,101,167,250,280,311,550],[262]), ([34,124,153,183,327,334,424,663],[172]), ([17,47,137,166,196,310],[172,438]), ([118,154,208,297,327,328,418],[172]), ([58,118,178,207,208,297,327,358,418,687],[172]), ([60,251,269,281,330,420],[156]), ([176,289,319,356,667,685],[308]), ([149,268,298,347,388,437,449],[322]), ([259,277,307,338,398,428,547],[540]), ([27,146,246],[174,540]), ([248,447,689],[268,322,360]), ([68,129,248,278,368,447],[302]), ([6,36,118,126,297,327],[304,322]), ([54,174,203,293,317,354,683],[322]), ([150,162,545,551,557],[432,540]), ([241,259,350,410],[540]), ([153,296,333,435,566],[308]), ([135,284,314,404,435,680],[308]), ([257,336,396,426,551,665],[174]), ([32,332,544,671,689,754],[156,250,252,262,444]), ([135,136,405,435,436],[308]), ([338,428,565],[440]), ([283,313,338,428],[440]), ([299,329,336,426,665],[174]), ([158,338,565],[440]), ([158,283,313,338],[440]), ([33,152,153,182,332,392,542],[284,308]), ([200,260,290,399,548,560],[158]), ([344,542,560,673,752],[284,308,326]), ([241,283,313,350,440],[158]), ([243,255,285,334,394,424],[340]), ([178,321,322,412,682],[340]), ([186,246,276,445,557],[540]), ([114,293,323,324,414,683],[162]), ([104,283,313,314,404,673],[302]), ([190,250,280,431,449],[754])]

def qo4 : List (List ℕ × List ℕ) := [([42,71,101,161,191,280],[262]), ([283,313,338,428],[320,540]), ([150,324,414,445,557],[432,540]), ([260,290,291,321,429],[554]), ([188,248,278,357,429,447],[554]), ([260,261,291,429,430],[554]), ([164,206,266,296,435,547],[554]), ([152,177,326,662],[356]), ([54,84,114,144,244,444],[262]), ([177,206,266,357,417,435,566],[346]), ([150,162,192,545,551,563],[540]), ([206,266,554,566,680],[164]), ([56,108,146,287,317,356,446],[312,540]), ([56,78,108,146,257,287,356,446],[312,540]), ([56,108,176,287,317,356],[312,540]), ([135,254,284,423,435],[308]), ([19,56,78,108,146,356,446],[312,540]), ([173,245,317,354,444],[689]), ([160,273,340,669,681],[322]), ([310,400,549,555,681],[322]), ([2,122,671,689,754],[156,250,262,360]), ([50,140,169,313,350,440,679],[338]), ([160,340,400,549,555,669,681],[322]), ([246,276,277,307,445],[540]), ([70,249,261,291,340,430],[166]), ([155,298,328,335,556,568],[166]), ([346,544,556,562,675,687],[172,310,328]), ([67,97,163,246,276,307],[540]), ([155,184,244,274,335,395,443,544],[354]), ([256,257,335,395,425,426],[354]), ([168,198,257,312,408,551],[354,540]), ([75,105,171,254,284,315,405,554],[326]), ([208,298,328,556,568,682,688],[166]), ([268,298,335,556,568],[166]), ([154,179,328,664],[358]), ([100,310,400,669],[358]), ([178,358,568,669,687],[154,172,310]), ([135,136,435,436],[554]), ([259,277,307,338,398,428],[540]), ([169,198,258,288,409,427,558],[338]), ([23,176],[282,540]), ([198,258,259,427,428],[282,540]), ([208,268,298,556,568,682],[166]), ([42,162,191,192,342,671],[156]), ([256,286,395,544,556],[154]), ([51,81,111,260,430],[352]), ([322,406,567,682],[310]), ([39,69,99,129,248,448],[430]), ([71,101,167,250,280,550],[292]), ([51,52,111,142,171,351,352,411,442],[430]), ([52,142,171,315,352,442,681],[430]), ([172,316,321],[292]), ([167,250,280,347,449,550],[292]), ([208,268,298,347,388,437,449],[292]), ([104,313,314,404,673],[302]), ([246,247,277,416,445,446,547],[266,540]), ([298,328,335,556,568],[166]), ([208,268,298,407,556,568],[166]), ([179,359,544,550,556,568,688,754],[262]), ([189,358,448,568,669,687],[154,172,310,438])]

def qo5 : List (List ℕ × List ℕ) := [([19,78,139,168,198,312],[174,540]), ([2,32,689,754],[156,250,262,360]), ([297,327,352,442,567,681],[424]), ([250,280,311,419,449,550],[292,360]), ([167,250,280,311,449,550],[292]), ([191,263,311,342,402,432,671],[292]), ([159,188,248,278,339,399,447,548],[358]), ([39,158,159,188,548],[320]), ([108,287,288,318,408,557,558],[324,356]), ([254,284,423,754],[156,160,174,328]), ([65,95,161,244,274,305,544],[256]), ([162,275,305,342,671,683],[324]), ([154,328,543,549,670,688,753],[256]), ([162,342,402,557,671,683],[324]), ([540,671,689,754],[306,324,360]), ([147,296,326,386,416,447,662],[320]), ([165,248,278,345,447,548],[320]), ([2,32,122,671,689,754],[156,262,280,360]), ([179,208,298,328,567,568],[280]), ([163,324,552],[246,360]), ([169,324,552],[360]), ([16,136,673],[246,264,302]), ([96,305,306,396,665],[174]), ([163,540,552,661,667,750],[246]), ([163,379,409,540,552,558,667,750],[246,360]), ([350,410,440,565,661,679],[302]), ([34,154,183,273,327,334,663],[302]), ([163,258,288,379,409,558],[246,360]), ([24,27],[174,246]), ([2,112,122],[262,360]), ([166,309,321,675,687],[370]), ([161,274,304,544,682],[370]), ([161,179,274,304,544],[262,370]), ([129,278,308,368,398,429,674],[302]), ([173,255,286,316],[352]), ([4,151,325],[302,440]), ([72,102,162,192,342,372,402,545],[360]), ([95,161,274,304,335,395,544],[156]), ([23,83,262,432],[324,677]), ([42,102,162,198,342,402],[360,677]), ([152,206,326,386,416,662,686],[673]), ([179,208,268,298,437,568],[280]), ([542,554,560,661,685,750,752],[158,326,440]), ([170,283,313,350,661,679],[302]), ([125,244,274,353,364,425,443],[328]), ([173,256,286,353,425,556],[328]), ([241,283,313,350,440,679],[338]), ([159,164,308,674],[338]), ([131,280,310,370,400,431,676],[304]), ([131,250,280,359,370,431,449],[304]), ([242,272,381,411,542,560],[170]), ([290,560,661,673,750],[158,170,176]), ([344,404,434,559,673,685],[326]), ([58,178,207,297,321,358,687],[326]), ([324,552,564,672],[360]), ([135,254,284,333,374,423,435],[308]), ([207,346,387,436,675,687],[328]), ([166,196,346,406,675,687],[160,328]), ([23,26],[324,432]), ([164,194,344,404,673,685],[158,326])]

def qo6 : List (List ℕ × List ℕ) := [([34,124,153,183,327,334,363,424,663],[172]), ([301,356,446,685],[428]), ([81,242,260,272,351,381,441],[177]), ([155,250,280,335,550],[268]), ([10,130,313],[288,360]), ([10,130,163],[288,360]), ([38,98,128,258,428],[246]), ([165,290,320,345,560,674],[248]), ([11,40,70,100,130,340,400,430,669],[248,302]), ([11,40,70,100,160,340,400,669],[248,302]), ([163,343,379,409,540,552,558,667,672,750],[246,360]), ([176,271,301,356,541,685],[428]), ([661,689,750],[156,324,360]), ([168,198,312,402,408,557],[324,360]), ([288,318,355,546,558],[156]), ([253,314,332,392,422],[673]), ([151,264,294,564,672],[246,360]), ([205,344,404,434,673,685],[326]), ([2,3,32,62,122,689,754],[156,178,250,292,360]), ([2,32,122,671,689,754],[156,250,292,360]), ([40,130,159,189,303,340,430,669],[178]), ([152,301,326,565],[272]), ([151,540,546,552,564,672,750],[360]), ([167,260,429],[12,360]), ([162,311,342,402,545,671,672],[360]), ([159,189,261,340,430,669],[290]), ([0,89,119,540,558,750],[324,350,360,428]), ([151,169,181,540,564],[360]), ([162,191,311,342,402,671,672],[360]), ([109,288,318,408,409,558],[324]), ([168,312,402,408,557],[324]), ([170,200,259,314,410],[326,673]), ([253,314,332,422],[673]), ([54,114,144,244,444],[292]), ([198,258,288,397,546,558],[156]), ([151,181,540,552,564,672,750],[360]), ([329,557,665,677,683,689,754],[360]), ([177,290,320,548,560],[158]), ([241,259,350,380,410,440],[356]), ([241,283,313,350,440,679],[158]), ([2,32,122,568,754],[156,160,292,360]), ([259,271,301,338,667],[176]), ([99,165,278,339,399,548],[160]), ([59,178,179,208,359,568],[160]), ([47,166,196,556],[178]), ([57,147,176,206,320,357,386,447,686],[165]), ([248,290,320,357,447,686],[165]), ([168,311,312,402,672],[360]), ([40,130,159,189,303,340,369,430,669],[178]), ([152,182,541,542,686],[284]), ([152,314,332,392,662,680],[673]), ([241,319,350,409,410,440,679],[338]), ([85,115,151,264,294],[246]), ([409,433,540],[246,360]), ([52,82,112,142,242,442],[260]), ([177,290,320,357,548,560],[158]), ([82,243,261,273,352,382,442],[178]), ([52,142,285,315,352,442],[160,542]), ([165,248,278,345,447],[542]), ([69,99,165,248,278,345],[542])]

def qo7 : List (List ℕ × List ℕ) := [([258,288,355,546,558],[156]), ([246,247,445,446],[673]), ([189,358,369,448,669,687],[310]), ([151,294,564,672],[360])]

def qo : List (List ℕ × List ℕ) := qo0 ++ (qo1 ++ (qo2 ++ (qo3 ++ (qo4 ++ (qo5 ++ (qo6 ++ (qo7)))))))

set_option maxRecDepth 20000 in
lemma qo0_ok : qo0.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo1_ok : qo1.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo2_ok : qo2.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo3_ok : qo3.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo4_ok : qo4.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo5_ok : qo5.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo6_ok : qo6.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo7_ok : qo7.all condOk = true := by decide +kernel

lemma qo_ok : ∀ r ∈ qo, condOk r = true := by
  intro r h
  simp only [qo, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact List.all_eq_true.mp qo0_ok r h
  · exact List.all_eq_true.mp qo1_ok r h
  · exact List.all_eq_true.mp qo2_ok r h
  · exact List.all_eq_true.mp qo3_ok r h
  · exact List.all_eq_true.mp qo4_ok r h
  · exact List.all_eq_true.mp qo5_ok r h
  · exact List.all_eq_true.mp qo6_ok r h
  · exact List.all_eq_true.mp qo7_ok r h

def X0 : List ℕ := [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749]

def O1 : List ℕ := [540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689]

def X1 : List ℕ := O1 ++ X0

/-- The check of one leaf with the lists of this file. -/
def K (F X : List ℕ) (D q ws j m cs m' cq : ℕ) : Prop := leafOk st F X co qo D q ws j m cs m' cq = true

instance (F X : List ℕ) (D q ws j m cs m' cq : ℕ) : Decidable (K F X D q ws j m cs m' cq) :=
  inferInstanceAs (Decidable (leafOk st F X co qo D q ws j m cs m' cq = true))

lemma E {F X : List ℕ} {D q ws j m cs m' cq : ℕ} (h : K F X D q ws j m cs m' cq) : Claim F X :=
  leaf st_ok co_ok qo_ok h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g0 : (K [2,172,426,266,174,308,540] X0 240 241 0x139cc77c5ff069ab8ce68b33422e528ae0b87828372ff551d79721411a48ed06183f26b11649254b507e01ebfe64d42ff46b1a28321427b09c195becac3efcdecd3baead804be7f544ae9b7f780fdab2cbac53f85abff830215dea5efeb5c68d13a741f2a2c694f8f3a08cc01c637dcc6a5d7ecfe1abc17dfc57b1b251068ab9a27564e03d3bbf477f12d6519d0800db631b1043a2bbb11c7d5087a1872d592fe003ded84dc601508ca3f644f08367e91a8dacf3a3b6fe3afc2f0747cc33f4aeab067a7f23fb35497952c610b84af690c1388b504323183d00b58ba19647b188b105298cb0db8f68bbd5b7126af11b3d06bbeb2a8e7b85dd3a77f97d6b660957fc418843cdf3ba5432cb8ceafd30210cab1b9197b5947698591a532d376ae3a5d41f6d6be91d8ef4a80f43e4483c91bb5c5897dcd0 1 25 0x302007aa00481b0403003900040517008049d80001b2400c190801c06d80010402804009ec00804a001c05e100d00a08000338c130047833a1e1101f0f08810878060703c023381e1c19b0f060108786e0703c1803e1e0119a0f0 2 0xba0230b9005 ∧
    K [172,426,266,174,308,540] (2 :: X0) 1000 1001 0x1ef688020e84cd707a6d34ab7dcd25dac0ce2be99337bd40069fe94ea98b978d7ad6e3f8e855a9a4552ab04b894dfce38c1c1b6017a12583c174fdfc0c051f4b9c9196c3063e656f831e905d2a64b5bcc6ab8a4434843fdd7f07b5ee5d417dcd7b21f66a19e05ace84ac1b979d7f806de16e342a2fc8abbfa24249927abac9c0c9d79156c815d20a4d986bbdd7994893746de29c45d5514c5ec3fe350a3072752b1570d1d627ae236e69e77ff1e176f985f3089c0146de88396defc9f564ab6a61947c7af3520488d7e9b158291eed3f41c15165a0af3bf48fd1938cde3b396554ee62267bb20a94a70e0e01151836b6901fd2a9a3d41d6b190d5c3630b260042f5983b79a0fa015490fa62d08abdb5cf1410e80ac856a80ee1f8172b2f8e8ec509f384b25366b55b18560fb59950dfaf9e7f828e6563796d5beae444572be0feed617513cf100c5d5f7b999c4ac7b89a5151f3aa312c6788549297a8762021efeebd978b39bc18f91b72b38aad1c8f7d860dcdae6832d 0 24 0x480606b0c080463b00a0c160070f59010020ec000353200229290031f0c00084d440045076004090d00f008600084c2400019d60020c1101f3e888109f406070fa162827d0b1403e860109f46e070fa1803e7d0b13f3e8 2 0x30ec03a048 ∧
    K [274,160,426,266,174,308,540] (172 :: X0) 10 11 0x7efdf4b9d6d05516094396587695654920a8b7f5bd411fcf1062d2794592d0a836015dc2cff605b5d7cb77c6b0bc23898beff9c73cda2cc1131005e1b98253da3ab5cd7adaa1d167350eaeb4e1330ee9c445f40c664e9ee9ef44e2ba4d2f65510f5d9c42b2dbb29cedbd64e94634be8ab9a24cb4a19668332306a380ba0fac145971f2b6f3b37b55d824890725a33fd77df87047be126791807e139d722ff11151dd8fbf6daf3c7422fd74e0e5736cd823209b5ccb53457c8708c51dce30263490e47063d3 0 22 0xb008007400000488058012400c017000200250160014800002f801c009d2f4015101f00a881080506070029c2f2014517800a98bb805285d802ad2ea014c02100ab4ba0056e070029803e014517300a 0 0 ∧
    K [160,426,266,174,308,540] (274 :: 172 :: X0) 180 181 0xf6511c4a26c7246514ed6dd6447309e6053c731de7393a3280c1d076c47ff9ceb85f2a10db8528618528ac0cbd676f70c168b7f87229137d47b3e41d855fc7dd4fe51e4febb08ceb816a91d4cbee8dd3941ad24bd06f6a33da29688e5bd41680c247ca160ac578ad329c5e71ee4248a3d72c1d1456ca3256e8795edee23a837e23936f657aa44d2564b379f2b769c6527611d0c61b1549d9f1a05bab644fb4477b516471b66eae84ddbaa1568f36613fdf61b998af07ab2fe56c0fd112ce08910009f727e11d853ef01ce3c63aafbdf012bddf9db012572ad849876155e6629b3420a2d7646cb48ab40d8bdc16a82322876847596c1324ff56c6cbc885a1348981c30ce109884f0c2e4ce45c2b26a90cc527cc3b6f6ae88d2d3e24825aeb9ca6c454ce2cc2384d8288d298f163fa943e3b86b94ec 0 22 0x1201810b6007007e402803c8080043600000d9001003c000801cc10c059a010007507c0031000004a8000065a02c0041000013900880b5a014026203e16910210b40c0e05a300842d37038168c01f0b4 5 0x130070560130ac06c0ab017020006 ∧
    K [320,426,266,174,308,540] (160 :: 172 :: X0) 21 22 0x15577965fd263887f7a7d134c4a266a58159de972efc62f510dc43a39fad8ba737fb46a2d15db0113db3af6d6f5d2abd6f94b02bb4faa1aaa41f6d112470cf0cad791fb4c781db1fd0c00f02f4cad71fc1a1e55fd1382df121353b953ae6f2910baef23481075a403aece5159283fb160475fa96e6a49134123fd240e9246ff6f9c2386ddf501377b9b79591dcf4b11b95c4fe00c17867347bdcf35be069f4e15879bf2d94d302fd55fca1b491772363afc6b69426500f6cf090eca6ba5b44abbf9d9437db02a6e66c3d673f7cb0b9d9827f1012a78a5 0 35 0x6c000017022c00500010019801001b403c0098002006300b009d001001ea454056e22802b71130159c8900adc444056e22002b710f015ac4d00ac407c056e13602bd90e015b88680a86070056e0f402b98870159c8600ab842c056e02a02b710a015b88480af8420056e20e02ac021015b88300aee414057703802ac01f015 0 0 ∧
    K [426,266,174,308,540] (320 :: 160 :: 172 :: X0) 16 17 0x13d141d83d5786901deed1c060db4cd136f5da518f8d8844c62ec98fab47873ce37d1658ea39e389c0522c20acd32ba439719402622262a04f41ff6bbd24b13d6b876357d01917c8772307e3d8edfc4112f1a101e70967802573d774c6b46b0edb8c28183c9aed784ec1d17b2a3cb9c479edc8037324539bb7c5f0a611ec1437abb6fbe4085e3fd5914ccd7b516225ec2698a7c89045a14084d513fe5dbaf82a600ea1d61ab4a0537dc8ce33a1786f6c1d958af2862d93f42b61bfe4781c37b1f737c74a46 1 12 0x600d800a4030031200600580010025000001b00040098042020181c010880f808440840437038020c01f010 0 0 ∧
    K [170,430,316,262,266,174,308,540] (426 :: X0) 60 61 0x275559b283e407a730c86b4f955e182f608aa5499eea3d7e50c7702ea20f40f9cce38022e620876be53b59d0f56bfe9b71a39bdfe504fdc492ebb1b26ac03de2adbf4403a1bd39841df88dae8a8fe6951eefd77e85082837d634336663245c002bc493c1a73b3b4548029e10a4a2a00bc8094c57d515c332e3e6f3ad197973e83f945c1e729a2b760b28834a09333b99afaef9db6a771bf46c24fc59f049e3541839452fbab76c10e8677ed997213f66bf81f0011e4e4e395952defcd69112135b2991c95c21691aa06455f38846de98b7dfca2eecd742674ed565f0e835906b29008e7bcfce18801df4025c1520970772cd58c7a705eea3683e06187c15506cdcbeb942e885ce 0 29 0x102200dd8068044c03403f605600f100b0128c02003a4000025a00e01da8be03c9c5e81e542f00f240fe079a8bb03c705d01e1c2e40f160fe07928b803c505b81e4407c0f2a16c078a0b503ca88d81e264680f160e407950b403c508c81e060700f1c166079207203c 2 0x9102200000a ∧
    K [430,316,262,266,174,308,540] (170 :: 426 :: X0) 2000 2001 0xb0702d95015263b79284cf299ba351fe4dff9ca536f2d4c1987cef541345d38a32231a9e6168846f74a11f3a9de43656c9e05503181d3ecd5987e9fbd0a6c76db83a6f995d1dd3656a6933ce78f4144db7fa1c498f69d0ab528c01654136b2ec34930f29e0119b79ef2dc390201a413ae584861c9f5ddb6aac0e7e9a9ff9ba8d79321345e179c4ebe053cbabb54b6fab9d8e3f69af46e635c8c1ee16f1001794a61cd2ec2c5beeba84b220899aeef427d952babe58231b6369c0c9667b329ef49498bd75f90a7350aad01654a17638fbe8e4784d5bd5fd40029e884055426d929d028efbf9c5859f4598c1d5f059b408fed9989055c87b7356da2ef17497bc8e656df92b80c8a5eb02f6f53d1a2d80573445d703b0f9dab17615c851e8c0091620d46b05cf68a22f978e8258732262adae05f00ae00122b22839c451bee679f5e7d70d762992c2b60b693d978df76f89a4d77ea3a98044e11fb2b4120cc4c5916169a84f88a24598bbf41ad767019b9e8b6ec04bda0aa479311dbad552ee6bc6476f8dbec47ce9438e4dba55528b1ba05c3c222d42dfbec85c93a6a0124843f2dc0837098 0 31 0x4c00c2042044103400025b90100814402c341c01e18560110bca80193f9802c21e100a33a20000816000840a4000ec7a01204f28b87d0d45f3e84407df422042fa150b67d0a85e3e82c1c9f42a168fa0181c7d0903fbe86a2edf41c174fa0e0b37d0548e3e85a2fdf4160fefa120727d0 2 0x1313d011225 ∧
    K [316,262,266,174,308,540] (430 :: 426 :: X0) 2000 2001 0x36b4855a072e0c4d66f8186f98d88f20847c34c3c9b7b8dcde93abfe3472a9fc7db67cc4fcfc12a0455c594bb27c2b199d80d522ba8ae7049dc4004cf7ead42f4a4b53d66d492a5f8d6da3f9b06205df31f35ea339cf6e39b1bc7715c6af4a10b380ec91b474ff1eb0a85ddcba504d859fb99b9750102b5469b4ec873a72e3c4b8060ae92474f8f41b534195c08177da144ff440592075f548c21c3643a99d6361940b705fcb8d512848b31748f39393df95c9fa59891dedcfec135e55a4a7eda3a1918f1216dc0f07e6fe8d24bfbf841fbae2b6b9097d5cf983b57a75e6fa274c0ae9379d01337578aadad12d8d0fecf793a1609841205609142483f01b1ad610094133f22379b133f7d776d6731c48febfd8f98382c2dd3b5ccb3133ab503a94837641b4eb1147ca2a3d9cb297627d9f02f1948667f0f5172e0643d8afee7fded78891de19f9b8dc4d93d517545cb4f9ef8b71eea03602be8e0724bd1c11eec4c37d0ec0a589969f9c03be1a21985430ad461abec8f107513b577faf494b42891f3134cfafed2dafc686dc096d8687f6112be8c7 0 26 0x26006120800000d08110b9a20a41040020003400949a080589fcc0002cb204009a900313f8800051b4090106605435390000088c0281dc60102d2c02220448290af680786a9819c0e360062081000248b4028484407df422042fa0181c7d0 5 0x1311e00124808f07208e020000219 ∧
    K [320,306,262,266,174,308,540] (316 :: 426 :: X0) 24 25 0x503ad3eb4ec877a400317cddf7fbe5a631c6d6ff383ef3287e0a6759e5d604cb462e23a19179a3b97e25fc92843be392e16e3d0679f7a3ede1bd526f4e2fca988b78eac8381a9aebdf97d8643e3e46958303ba26fb5b7d0be1b2849cf3ca7b27fe7e9f851170c82f8188f08837a2f51c07bdc3a23b2002d4db5d7a958de6ae240c0df4f80bbae5ce32e106aefe2d3f7f220ccc2f490fe97e5dde54732995d6a7db31712059aa98decbc2d3c6e95a398489dd86117786d541f41e819f35ac4b235d79cd6388abcfef412ff52e9bacd1122b156f91a3a 0 32 0x4000005f002400b713c00300c600998ae000b002003752b6031115a0189cac80c5c05406222b0031115701888ab00c4455406222a80311153018b8a900c5626806222a2031101f018b84d80c0a31406222a003100320180c0e00c5c1e8063310e030e14f018802900c6e538062229a031114c018 4 0x99001098002097001096004 ∧
    K [306,262,266,174,308,540] (320 :: 316 :: 426 :: X0) 60 61 0xb50d94137fca2deeb7e17fcacfddd48e52a5c7735c53ef35b21ba0bd9915cbb6fdc07f307331367e86320f47f376579b882e626fccdc07cc88fe1e724ad63b212eb4671f13cdcb80916b9635b0d8d35d2adcf9b5b593de2be765e1cc872543724d22e1aaf9ded58fd4359f7bf7f80b20d8a1f88d74d7e10adcbaaf5137856328d11033ad374d29956e99276f649f8af042465d8ba4c9cf5428edd0d00794fbaebe09804dc1c6bbf101c5c7cd61cc81b19327166ea47652ee7e4c4b061014ecb254f4a0a2102cdceb5ee1d7d616268542ea1e1675b78ac7a3b160a055b0c264c0a8db6f03a9c97ac044ed9c99410f254588c87659c11617ba8c25d30bbea216a6f392847e162d9e49a0 0 22 0x2600603bb02b0078063005ec000020200400e8009008880080916014017d00a0042000019d80180404000045200001cb001003880f81e440840f202bc079015d03c146281e400c80f200a4078181c03c 5 0x2800b03b00109c01309b00909a021 ∧
    K [276,262,266,174,308,540] (306 :: 316 :: 426 :: X0) 480 481 0x12a6feb3e40764b984128b2c836448404adfda455dca0bc1868831e94bf1a676dc4a269fcaaeef7033289256f2cf27e95fa6d10918142665a465673d97f5bc3fd1344a4e90d5b85d3a86cd8e7bafdb5a9f62f7cff2b74e00f39f711edf9c906001455627073f8ba08ef0debc7ae9f61f44313cac576fee70da30344a90bbc0044a3f6974c69701be1161e3ba7da25e697357591391b6d44554f2f7d6174bf39e3123e7cb32d2689e5232f127e5c1bc6922afe0345ceca29fb70eeaa9d552b3235b9014fb73ff17fb8962c8836f9bcc58751ec22c00f66029abf8f91776067a530cc4d34d9e6d707a57c8eb16d713a041dd3808aeddb2f59bd937258402d344f3ec90eb6f8815213d21c16eee0262a3df3538dc904505f3118cbb6262d02dfb26dc75515b3d2608a6d9a352989577eff0e07e87a7233b7b2dd6d6ecb1b3724a5a06435ffb51186b08fbcafc2a09f2d07c5a8095c78bc359383f914742f48298650d32b 0 19 0x5402409460060874000055901000b0800c0f82012191b000043880080f880000676006040a000148600081504000260a0020f3101f1e088108f034754781a3a83c0181c1e0 6 0x1101702809b0ca1290c90480c8085003011) ∧
  (K [262,266,174,308,540] (276 :: 306 :: 316 :: 426 :: X0) 720 721 0x46e6fd54dc058b6380c94ffa94851c413552349ffff721aa91e1a5438284dfb59c3c1206d9a938a7a14f24d08d343fde57b658a7bcb9151ea06994d639f86c1e3c4fc5822120b7991c0fd935ac99004dcbea07f6095052625d61ca5a361503ea5c444bf7e932520822581a6bcbe4b2ef3f1885167152043061dd43fe4374a47a39227d6a1db2be55faf7e822ea1c02fc284bca73772cd44f7560338c29f12e846e3b10ec4c7be4abd2f93c11403431e163bdaa59a53ae1397d7ab840f33bc6864dc6fb99013b88e8218c0b67629dfd359fb4b58005d4472b941cf16bbd516c0e652ef9301bb77dff06f46282ef86652b221da07eb06429afed8bd197f6d1132d31ff23b7c88d61aebe7093422cd0bb8d7135ec474a74c583f023d5d11890ee08941587c36e080da4b07c0d9c401575fe89b21b96ad85b0661acea595df0c0a2dd45aa986d04d5f3dad87a7839761ea5a9bd95222af6b7b42e96b25cc9487fceffb42846d8d3972cd49759bd6e3fd6b7acd4ab50b32ad 0 10 0x20200832020104080100bc400431c20002089000082680384106070b42203e5a110212d0 5 0x10580cc08201118e0cb08003b01f ∧
    K [440,290,266,174,308,540] (262 :: 426 :: X0) 13 14 0x5b85254e007026f1194b0134dab5a65a86600c975e584375602abcf2c4b12216fdb06fe35766a3445d78f8147f67b3687be1c5945152f081ef016c44167d42297196535adff9ed0dc1a8a1794365f5d3d07e05b01a171bb1377438640869e2419e6b3e498859dde6be2d4f93501b2ad249612d50b14fb4c94e8d651f672e10309e226bcd70f4e0e24ff614a54a1246a40f42c1f61e5a79825b1ab1e9b931cc3bf6f5c972b55f55b4d19aa65b981285cb991bcf346973f65c50b0aab529e49a4713a54691dbafe6c40 1 9 0x300300460350010800001d4000005196b00d88b5006c45a4034303801b101f00d 0 0 ∧
    K [290,266,174,308,540] (440 :: 262 :: 426 :: X0) 180 181 0x280b5e4e84645598a86318dbf501f115de7ff6457d6318f5648be47d93199144ba44e07d2308e5dc0043a721d83fece7c174cc08fa1a348a6f5a96979a80ac85509d910126f8d7f9146ee9a4082f497265f3b7030b123ed99c1b812661b472e0d99f2b3654aa57fb95ee9144a29e4c1ec92819603d65567f4107e846dfbb89dd835afd95fb25699720781b80f2a075d1bbab04ef2056cde37ef5aa7450eedd081f11aacfabe69945b982ffff31cfd4c59939c56c9d6a89b41f8b41d43f61bf3668d8736642bee1f5483e4aa0c592e3e0c86c2f7492f429620b52d70b29c6895406f0248e38782a6256ce8c052c6e20eac165a2d052f8264c6538de671166de7372abfc9235039616f04e79d4e82c30a055832eb93eeeb34977bc9aae6447a67161d5f156b7c8b8bacfe2cb74d2a728acc7ca46e52330b0d7122f413aa39272e6e71ee0 0 10 0x40040aaa002003180182b64038024d09601708050511000000a80001683038169101f0b4 0 0 ∧
    K [346,266,174,308,540] (290 :: 262 :: 426 :: X0) 720 721 0x190b898380ea8de204f01b002333c72beb8fa66fcffbe0b4932fd23658adfb2f09065d16e39fbe763a83aa0e4692071b402de9c071bdcbaf1cb34c5e60a8f7c122e8a95e81b635cc6e44a718d0baec5d8e44f2beb31b2ee01682ec222705f93e21a1503caae62568a2a9fa6c3369286548b2382ace0c45773922fbcdac4f57e0f8278527136d70f69ca714ae9fca8d479764e02c27730049b4a10eafaab4e26346d20a1864490f976c9a1fc384a6d82079aa08a61ca15e279ab3340080fdae6558418add0792feada0432975a8898e3cea4554fac46ff594822d344b3cb6af0a1cc54cedf26bbed7b96b8aac59403a352d536d461bddb2b60bfe880280d5e5ae08ced1603c64a50154a24d1517a87403a22d7b86cf74b84fae0f3aab19f2a0693056dfa572ccf302121d657e5580468b3eba673931281e54d412aa0d910171f3af9c5853a04f9e15d3996120199fd0b1e44c68f88fdbda812364efdb887b32f63191293993d9a7b752e2acb6606d317ff85c12 0 14 0x204411f500003f1801871040081fe300811ed00f07e5008004b405810d800207d6805040e8000aa86070b42203e5a110212d0 7 0x1306400102001118c02807601c0c600307a00002a ∧
    K [320,266,174,308,540] (346 :: 290 :: 262 :: 426 :: X0) 23 24 0x86c76475ddb16b73025bd8519f82d1b268b73d978ac0d1357c18d479662d00bc94b1015e1226e61c605e0406ade781c4b46c77b3b19bcd2f874b8758284ba08860e823b942ab486730fd377bb2f179317c326a8abe7856577bbc64d019a4cf79d6faba68b9886df7de74e6eaae14b79d4fd107e69ec84a3a9c364776078fa6f25d2f6c273c2543e1a881822b459ec3add342c1ab4c377c8df5a4a34a4a53ee3cd6c44dd963e108fa257e374e28d1128f4a87064df4805bbf6b3331ffaf59b6dbfee0f87afcfbc2302b06ae1711b500756d74e3a19f809b0fd2481 0 10 0x26006002400100118018015c26c05eb13402f70150170c0e00bdc1e805e203e02f9887017 4 0x8b00101c00108a007000008 ∧
    K [266,174,308,540] (320 :: 346 :: 290 :: 262 :: 426 :: X0) 18 19 0x16e3d9e9e4dc11596b27c6dcc5f92f4bbf057fab2c5f1613120cfc3c3bd1096b3c3e1d3149278a48f2e2c9c55ed170cb25503214c04acaed53d89bf7f1f2163479dde40a1e7e4845f7a5bd3c80dc2597d7d5a607d341e8e4307ab6b8aa790cdfeb8054706e21173a38342aba7881d51f302d9e009474ff6442f3f77e3ce134a29d775933986d8905d1a7d2a69f423fa5da376c7601113257a712667ce0b0af4f2f5b0c730fadeb5c8a7dc4e128f711e5c1ff804597a4a34f844a5289a2162a68cd03dd59a0c4466dc5ae89adebe05ac6e953f5164e9eb6d3409a4eab1 0 5 0xa0000041801802c407c04a2042024181c012 0 0 ∧
    K [428,438,156,174,308,540] (266 :: X0) 84 85 0x3ca63de65634c1def0c953a82d292971481504f7d8c88b378a790b0c648d2da932e81a502bd5c4a6e84165c76920fb14d2aa6c5c66f7bd42cbb7ed97e2c8be7159a15de08a35f6cf13553a56762e925dfa01d6a0f277680530bedeab86f0ced9a5b211dff78d5b5998ab2dcb86e35468a633c395c2d6dd6b11c4dfeaf873d2c42257def6dbb16164f0a895d3c2a0758420221a9edeb59a1f468178cd09fb43559ec11cefa75fba43150a07142cf3a5a0570bc69e4e51748c69b65b575c4bcc56257d6fbac2478c4c0a5f9342a5365b7ab443f00ebd659b1b77084e9ad626ccbf5a92c623cc58b469df5719831e1f4331124b86b82aae2f71f69eb38b8ca23f3606fb93c6effd1bb7556db 7 23 0x7401c05ba01e01d10010138000806500400284000018100000c606202a3630c151d2960a8314a05470a482a0c07c15250380a83148054606102a3051c151328c0a83145054606082a3030015372880a80143054 0 0 ∧
    K [438,156,174,308,540] (428 :: 266 :: X0) 480 481 0x7cd39b89717b180dc491ec5a73d798d4e2150552d04ba5b9d9b8e8e366599d79278fef41fd27333bf0e6fdbfca3551dc246822e1dd1bb4d57c5ba30f78c8a4a133f7e53da3fb87dccf0ba4e26c0eed022a1c1bb6c605c33bf1ba1b082df5464f12834735aef0c97c0e090ec04f1551abc53f56c033de2078890b5d083b5de018aac431a1cc91024be3a693384dc0660457ba86be7ac23285b95cc8a4353317a6a25db612e14e2280457dfde0527cf4da31b861fb23b276e2e16a1d5d19754a9a469d318e9aef71fab102d92212f3f22531f1f408efdaf3c7145a301ba2f148df6b97a33c817ab36fdb13af30ea7f8b69bcf6672ee6ed5fd0672b6b862b77248fdb744cbdbf5f08ee4d9e02d5bdd1adcf89a19e43c4548152ea0a4e25d3fd74748552858456537d9ad73d170cf604025f05e0e55237f4925632f444016ca964471f2b44bdcb32fd64f10ad00a18fa71d5f87f28cfdea03dd94628c0c3384 0 21 0x800002ee80381624080059801c036308c07cc8000644400414ee00206a600907c8000824960141246098026c0c41e06c618f00c07c78250383c0c0c21e0603d0f02621c78181823c0c0c01e0 5 0x9505601805a094019003089000049 ∧
    K [312,156,174,308,540] (438 :: 266 :: X0) 29 30 0x12bd6a49494730e2c17a1ff66cc1ce9eb4c31ec3f4e1b2bc3d16cf4f6c5bf8e85d4d7cde2d4f400bd97006ca8114319cb91743054c1ed7a69fde30bb663d9afb37b5675f7578097ef4418037292d0b0b6583817bd7768b3f6ef093231e7383c337d3d02cd73293d8a7d65cad1f12ff1a0d913a14465e9dea5d76a0cad83ae41a4e3f3f793846941c4be9046dfaf0b4c21a8d91bc93873ed317876038652bdce660b001c2abec6b890b79f6ddfffa1d34c00ef40b2669839c6df76cd63ec2b8b9e9b0653d4785cf628e21bfe6dd258579c8348fb5e23c2 1 18 0x1400400e8805008c800807c4000007d00a01de804008982b00eb05c807660aa03ac17101d48b800ea65bc07582dc03ac16d01d18b600ecc10c076c0a803a003201d 2 0x1800d003001 ∧
    K [1,156,174,308,540] (312 :: 438 :: 266 :: X0) 1 2 0x852ef8c66f7e6108421484a148423184fbd9f67b7c639cefb99431886bb07be5d8bf77942137da13bc63af463ac5312e49ef8cf92c61f27e6fe84210bc250a421084210ec2148421094631d4250b42b 0 34 0x3727c002093d0016c9e000824ec004127400209390014c9c000824dc004126c0020935001049a000824cc004126400209310010498000824bc004125c002092d0010496000ee4ac0041254002092900104940008249c004124c003b92500104920008248c0041244002092100104900008247c004123c003b91d001 0 0 ∧
    K [268,156,174,308,540] (1 :: 312 :: 438 :: 266 :: X0) 2000 2001 0xf22f0ea1e744d38d2ad7f82030524222e383afb056b2020db83e5cc8919a2df0ce0550d3bd77eced0b588013c13dc48c9386f199debb11ce6ab8a59625e89d64b4dae2bed5f46eb928e25d58507a81d9a548d0b662fb61eb81af334057e159ad496121adf277b125b9eeeda4b3afece042bcacd9b64dd921b7bd2bd6998d914e32d6d2db21cfb053bcac9bd48a0311464399b76d70bae6d74599ccaf19fe3dae4564c34251072dc46180084da78724e1ecbc5025b836e1700dcaebc8994d192525737ae059d910bbf0ba2fe057666f97737a604bccc717f04cbe2b42f29d7f8c9767afdd37158215ba386774dc74781e382c55266e939409a2d03c1002d36a58ee56faa23e82d24a10587fcc7ffa8052a93ecab178e5824fc3e111cc602dbd1445bfc96af5340e83f904f5e437dcba5a8a5de97b68816db9c73a7015bfbd1df0efeb4e83b22e552079cb1f77657da738606343e87f0d781acd09803c64735684de5bbf0b0e699434b897f50cf673ee8425a83598c6be0e75b3b6e472039424b020d3d060be5bf29a190fe6f4baf36f6b5147784b8e433749b22c062de1dd3 0 26 0x80261dfa01b08118018045000000d6024011700805498000a60c2301d7600001d900128660000012400da42e0020f37805073bc020035403088280201e6200014fa004004a80001f020001029000005e0058202e0140286104fa000757d0 5 0xb706a01c00c00a42f0b60a1003008 ∧
    K [296,156,174,308,540] (268 :: 1 :: 312 :: 438 :: 266 :: X0) 180 181 0x3ea5530bac632c838336405e25d1bf69131e63e244b4d7997005547a33ee1fd66d507ba57ea1b287a6a8247d65bd80b48846b2be9d15b3f04a869093924b758d110f1d8a28ba3596f856c982922120a3806a5fd4899639ae91cf45a2ca15accf96f027c3f5028b3f16f2b94c5255099a4e6c4c8bd94995d696df75188de339360f2471e9eedb8b87b08d715a509b82574cb6a2f1b828a19618d5ae9f378b564decdf8f7738d0a46f470316c84badca113b3b6abb145210f1c62836bc3a183b6ca6619adac77792790fd8b210b27c25eedbab539a39a09c75b11fef98e4959f019b7325215e3888c3e10dc05f31b04bbefa0b659b293ee98c989243b81c1f1de4e4b9bb29de5f1c67ebf47c4da484b1816a23888a57f8be174311a390f4af0aa69bddc5ff14796cc18b7f26453e877e 1 9 0x17008026100180d4c00006b200200e900309a3804819440040d2e0020354008008 3 0x2e02d00c02703a014) ∧
  (K [28,156,174,308,540] (296 :: 268 :: 1 :: 312 :: 438 :: 266 :: X0) 13 14 0x1bac3971df1c4668e5238286bb7872bff29cc64567c246a04a0d3fd8910ee8ab7dd6cd09f353c768994a4aa81e9b53baf1c0354f3cf48344a71e79b0049b2617d54dd467563716d152b83f9ddfe28118756fa3a3f8e3b86e7309bd4f838ac8d22465b2bbf83668e4a686d5745667eb22463e22e1674fb7fc960ec5eef6d70653d57d227929a86e559d45b540c14ee398297777ac23c75e8d243139099b32da165104a1c045f591fa2fcbbb1d4ea5899526d83702 1 7 0x24024006e0100089003008c000800840000056002002e1d700d 0 0 ∧
    K [156,174,308,540] (28 :: 296 :: 268 :: 1 :: 312 :: 438 :: 266 :: X0) 4000 4001 0x7bbaa11d0cdc4337be9099b97948720cf382e9a6466b2ecc8b050d4463d84951a3e7c67ff30e8f63ef48c1ffc2c6e41b909d7f501b69c0a86dc6656645d3fb5fd2b218ee002a3769d9e5099c021c87019115060ee5e0d8296c74b09e2c243505d173ee68b43ddb82b4b60758cb5c4d7cd11fe64bcf11b72c031b7e480a70fa75ea91ce615046b56e988160722d66cff072722fd999e35f9b23b207d2c286b5d6bcbb4f633064e96a49546152fbe0110dd21898656e217af1293ae0452da0e9145e4cbe21f3606b031e962f8ca948eb837591ff477b893908f7da0fdadf116d824c1e24774541b1c6be50f93e20b95f42f447c8936341a7604d112131f1aebccdc2bdf018a3137fd611741ce726fd31dbc242a46885dd3e9047a47c310744a38657d8db36c22bdcbfb53778fb4651121ee0064620450b5c4036a98f52d1c40ec9e6243ca8313b102f630afddeebe8358318576d9e237b85b2a906831fdfda2a4369600063b7db1f92e0b8ab0c6bb8a32b70f40b3e73da508fb44dea636f55c2ea5e0bab2cf1ae0552882cb8511ef59b0fc34f91324d6880b767fd07bad6e628fbd69e51e4a0cb480fbc33b2ccd7a20b6acc0c236b74be6c4bc4f17859cbb331817daf77e437ac1a399877ba705b565236057ce8112fe50 1 12 0xc0009859c0242f62002135700130b08001859004ccb8b00844a100203dc8008a62c004b5520041cc900381e 2 0xa8430d11dd ∧
    K [754,752,174,308,540] (156 :: 266 :: X0) 720 721 0x34838e4fbc61deb4509485cc4db19dffcaa82e7121f7baa57e1a252318f089504fe483b70f1cc7f2811baf12ff1708d31155a097bfbb6c532d07fe388a9542725f7d69ddd21cd3dfff2b3a32ffd4c6982f6b4bd0a70f3076c7ac228abe5dbcf66b737bb0aa9a1b8e9a7fc79bc997adc3bb331b04f245d4b348bdf08f68d1d27c193c82fd2905105fda6359d25df22e6cc11484319a0561bb28fc89db5cdeadd70144d376fd0ae8dffb9801dd9ea1da84f6fe9c404d0f5ff5c5860338ba78a39547564444809e4e07efcae209012962b2c7bdcc80d49d0b42f0aa354a69170188c0f1ad95f68d620d725ca9fec9a4160188139f2212ce6dea6e48bf9789e9c9963ad76a848a37cc221b366e29806818c5c9590ef53bdb211cef757b7e71c0e487d33106ea174635d607931025ff4ea99a8681d51a0d5b4c54d537acbf7850e935c7b449cfef605f54b6532557274a9456fe41bc660b748d2bb9b5f0061cbe5a76a6bae18d80ff27dc49052120fa7332dec3b2e7ae6bdd48b7cf8ad2c7f1698 0 19 0x241f80a19008112b01b0e35024069a003000b2230053201b0c94808814240080f34036144102803cc00d8587806c362a04401f700104f9024071a00d003d002c050e003001 7 0x900240010c501e09b00a0a0010001054060027027 ∧
    K [284,430,752,174,308,540] (754 :: 156 :: 266 :: X0) 120 121 0x2ac25e8ca2eca2e841935ba232cc83306189f3c84a2d5dca9ef86ecf92a9a49f51784093e5b38f1f08a70377dea23d62e72b7f5bb17e1461192a3e44c3ca4b749fc9267a2fcb5117d849ed1dfaf11ae2f26be4be68e6286b9f599e020173019e8bc51acac69c981240bee7ddf8279ab7a12842731cfb670d0648587466670051df761e59e1d4608f750db8bf00e310c95ac1c6d8798089e23c672392922cdba806c05bbe7b77af52a5fbb44f28064ac5bab25fe940bf593f99f17b925c4169ef80a4b5fc097b97f1e93a48b970d4d6fea59f4f06598b32ea9b1546fb8f9d0f02a2f91d6766df449f3e742926db76f52924b5d75b6c2abdf2fb2a434e79665cb5a1d49906afb9e1927085df55625bc219b3696d66312a1801ffb405f14a053d1db79db605a94cc1dd355e0ac4e02134dbbc695482eebf12b2ece7babfcb5d06 0 16 0xa804002840d005840fc0154008010003600528048008b008062401600a600401c0419c00a70ae0f0a17e07854be83c4832c1e222f80f1117b078 2 0x1301f03a00f ∧
    K [430,752,174,308,540] (284 :: 754 :: 156 :: 266 :: X0) 120 121 0x29b9be886a07490741cc14db156314c4cf2d0d34eb0286d8d94418bf43c61506648493d18172be71b6cfbd67e7f09893d255fd29793fa793208bbe9c38a34bc366b781ab57015f44e35f3c53e99aa226548f813ab37acc173c8b0e3a87ba1ca94048f7fb2c7cbfcc8d2833eeb21ad34e1d3973097a47889dd45f60801fb0aabaa6823278b108df4853cd019c50a2646637e397b0f20a046d9e3b846b7b8a7d484471e3408adc93b1a63bacb1ff0fc081c8368543e2b5717ccada9a8e55ee1198fe287598bad3fc330b30da9f22b6fd7c3bc4020da585f08fcbcce7229380196c74e5c3d904758a50735ce1c37d56596ad5acd67940ba8f3f9dd1b89b89737cfb911818fc322a1f1abcd3649e5d512f10cf36da9a3525faf71aa5e9363b68d0c9315324ac1271fac4 0 11 0x240a004e6056005701b0027000801960140106054004200000a08000019e67c009200000720cb078 4 0x1100202101700a003000002 ∧
    K [752,174,308,540] (430 :: 754 :: 156 :: 266 :: X0) 4000 4001 0x8a5add49fb66f91654487da3b5adbf6723c9dcb632fbf0f9e486fd64cc8e510a96f4aceb64436c9c9a6d41dc178afcec3bfa27796c77f1f1136c873bf500cfa65e600ac5f94881242d4ec9b668276125184a0c786bf7693dbb496df3f28ef438d0df8ff02582d5fafc0df6610f298241fd02490335b60b407e129e316897b93a478936256ee67b55c610c943718bd3cd5ff398b0114f5d67867f7f6ff1fb55bb46cd86d192f455cf540abf7b3bb870f6e30eac0ccbf478d08fc815700c456bb805e6d0f1b432a0ebc9a4d0302502537fc717515e2eea63da5714338f507d756d3e4e413c1ddc0b0c81a675eeb920a99751c4d5f6bffdfdb5c818f4f36d16e09c3f2b1f184cbac262fb5312aebc3c41c5ae6b9c1eba3cfadb5e9fd934d966b735c3cb2e43412aec254dca1b1100becb144d1eed353b2b77d9fd370d44695ad0d0a64e0747f7aa88ec7ec3ff617cfd8349235fcc352a5513693f4a18fbfc367f59f70a3489d6fed9a912ff13d5bd111e28696c9a9973c297e25243584792a79278ed878b88de9ee0f28a7c4a2a9145ed1c79de8f6c97c6a9a61ec151906198baaa41f1ab1d3dc03dd9d1280f6dc8bbcc6be03eeb866affd5c3ae28ba74a60f4f7bfb416 0 14 0x260062dac8042b7441481488004a0f900a12bc804633d00da5e4c00081a4112053700107380009f9780381f42068082100043a 11 0x16f102d0790571820af2830215b202c3dd0ae71e00a25303e0290040260002b6 ∧
    K [754,242,0,174,308,540] (752 :: 156 :: 266 :: X0) 120 121 0x717bdce3efac68e65e5774cbafb6af837e0e142d4984970beee69d02e7b72292d4cc307a541ed983ac1561b46b696550377a89525d3bea2863f4d68f18ec9c8749017b9560bb8e3c46ceab980ebf9f35a3309056b884ae3c6fb30956782ce03aa6ecbaa50e5f7d2640de1ddc7e8bc1835fb1d77f9b292a17f552295dc5a717227fd97a64a007760df4fef1d49d734a8dadecd30e8671c0b0b8cdeaa1e33c0c031c34d2b682c97ea2e50ee06eb030fb0aeaaf21772b4ff6fc91852bbd2d5168b5785ecfb7cb7141e9008f2daa30e1baf3408d102eb23cc1a33613ae21636d8b9b2347d8c0a3c320b7f238bbb6fb05863828c0b7f4524645c0f61d21cb5331696b961c668d166b3535869afe65fd586046c4c2f4546fdff899df48128fdf6257b5494ae3ed6764bdcc12b65445b2cb620ee03f8 0 9 0x900c013a8c980dd2014039a000040a01201388000103409003b00000408016007 0 0 ∧
    K [242,0,174,308,540] (754 :: 752 :: 156 :: 266 :: X0) 2000 2001 0x6426bfa39ceabffa75627a34507964a5dfc01af253699e6d59df608cb7987eb140e58afd55164be3850c44c56573c1e0504c2548b1f03d779dc9d9bd87aeccfa14abae5ca4bf4c9ee8f0cdee74a778831d1838f5eca431bdb1bcbf25756732540ef1d3d13bf6b8c44d848d9692457bee653a1d5eb5ed52cb6c83b30f5cac25b9a5950b76e2432e207495a29a7b04d7c30a12e2be2761710a9bb8af17ac180078badec7d796a7201a0097c60136f8aa693b64719e39b5fbdfcfb59a2d7f7fafb586ec10c2cfe08b03083dd18f4d0e8a8c892e08d702d993cc93c60c920559417f9115ad0ae3a5a97fefb7cd33ed55376259c0d78b84903dd151a87df2c6fae44f45cc33151d9e3a10cc846161fada335164c88f45ced32acf0b6256376984a558ab3d23e804aeebd66c5c2b6a0c1092ea8a3cd814a986870bf8e495c25b83797be31a0b632a2df39224af78992e07b814ec770c3ed0b0368d670658d5287ff62ecac2b527b6ea6fa062d06aafab9acc9709051d35167a44e5e8ad4258a6e4781231f42183d9bc36192ada365012af127e4d0 0 11 0x4400012d2018096200004bc8000535c00412e201612c10000a5a4029076000025a000212c5805097 4 0x10a500a1870b500e000096 ∧
    K [282,446,0,174,308,540] (242 :: 752 :: 156 :: 266 :: X0) 16 17 0x104cffdd376d8c9ecc6438aeb0546dade4b11154190b190f1eede80e0fcd445977f6745855befeabe6474180b0aa6289dc462b549152964284c3b93255237422d8cd3a944261181158878ea7bb36e92264ca03a1d9752c3fe4fbbf336936bed470260120dd2b90246977ade2dfd1acac36d65113f2539931df2b42d9dd5747e0e357263532ed6328bd5c99e7861297481be9989b06abb0b884684f35976d06de24765e2bc79b05054249e599caa32c971b51758af50b297fe20df05d908dab821039805671ac6688dc88f3256977932110 0 19 0x3201002761a202139e501038f20080078c04273c4021b1e1010d8f00084034004003be021b1de010d8ee8080e77004363b6020b9da010d8ec8086c76004000820211044010 0 0 ∧
    K [446,0,174,308,540] (282 :: 242 :: 752 :: 156 :: 266 :: X0) 48 49 0x2027112b08cb0716ac76b1c2fdf387268f015d66c0ca11d3ef4afec4151831f34ffc0b25af5ada7821f59fe1bb8e5ab70803a511d921580c85b073acf5d7b605c318e396fa23d91dfea7ce3dafd860fbc3a81b8a90fb596425f8810406a04294038d7bee756362a60d03fa7ab9fdccbe84c4e0fb96bab9adce266bcc1a4a9755188d2da4c294fa4e39eb3da91811f81a3206ade70d243c5941be83d15766c8d3e0daf2f8e64003080e58a8e5d60cdeb9d46864a99f8aa9fcb260acbe960a8775d5b20da55e3a4a4f886ddd7d77137a38afe4de7238629a390548cf806c1770778e30454d4d3c826348a95c330 0 8 0x4806001240a0006c00e004200d015080480b8800000a208806100d0030 1 0x13003 ∧
    K [0,174,308,540] (446 :: 242 :: 752 :: 156 :: 266 :: X0) 4000 4001 0x74e2fb15e2b83fdf85cdbd9f7ac3a1a4acab96c74318892f57aa6706e3ead449c3c671da2f84858ffcd8207fe05778ff61249cbd11593f11f22cc67d533aa67f776b07a06b549cd7246600eda2f4601569024e9c948484c3ea09cbe4eb05e239f502c20084b957e69b3534cc095e229545af343cef932124d3f02c901379057a93525f48aa149c20617300b5ef7d8b4c56fbb99d33ec197aa31b4170912ca28e744db8a5eec05a3e91f66384add787891acf590bd2433bbb7010819bfbf7c00bfe0fe415174a9e518847fc6bc90d6843797a103790966a53717830cf10bbf9a31be5de12cda8493c38d55645fde92feb6e89d913aa078d42939cd76f1fed2d18cc3c4337f09874f467e71cc606ffd1a4155a64f03108af8e5b50b6023b75cebd39888c14fa5d6ecdbd85838ada3765b319a95b0fd55ded33606aa2f0d6f84cf60659852c85f6bd6d3e44686f3c431a0ba531a8e41444e88dcf5bd43a4d37259fa39488adfc111c362cc6de0ecd84bbf723ab9ffd71b7e22a456f6f14973f89f24efc3b1f32b779f646bbd5baea36a7a0153888864e9a0 0 10 0x3601a126c8043dab003929b0038fb36000b98100209a380481d40004252600631e100017d 7 0x132170017ab0111c101c0d601811c0d517d004223 ∧
    K [320,28,2,174,308,540] (0 :: 752 :: 156 :: 266 :: X0) 15 16 0x603032303830c57250404056f1f1f4612435502431356319f0f0f0f0f0f21bf1f1fa5032b5913582c392303067457024a07160373111b64123330f5261112139314117f0f090101140f01077f424f09562b014544181718170103822103e71b113311181101111562373f1f1f1f148924071f0f0f2610fc5f061316472f1f1f634115337f1f1faf0f0f0f36112f0f323d2223060507614621328d019312031320f3097f1f1f1f11bf3f56d8012d22c81921af0f0f0f056d0f0f110f0f4f0f0f0f0f0f0f0fef0f0f0f0f1f1f2f0f0f1f1f1f7e3f9b14 6 9 0xa001004b8040034c000006e00200530020018000800dc05403f81aa01fa1fb00f 2 0xf1001004001) ∧
  (K [28,2,174,308,540] (320 :: 0 :: 752 :: 156 :: 266 :: X0) 40 41 0xc6b36f41b1fbd77d495b92ae3b7f811f9f22de5a09ce7457e31beaa00853eff8d034236f2dd2a57b8e271dfb938e61cc11261806a1e6799bbc0e2bcdc1a9815886893564c7c54946f0169249756a3e8d641093d4efca4fc1d7a2b46bb2ce8f68636b7a24042cd27af088864cc5a8a6465816c1215a7d2e2ea488877b8711923b09dba8f1b8e64f998c0ad3cc8f71631bfb95397ba82947d9eb11dc0d7b231ec8f1c41e52e1d8c17e809ebfc08af9133f2c66379aa1b291088442f5ccc7225af501815042de13b11fb46741b2601a5839c769ed35cc0aa8b562af0e3bad566a49 8 5 0x1100000310000028800803d2004007c0d5028 0 0 ∧
    K [2,174,308,540] (28 :: 0 :: 752 :: 156 :: 266 :: X0) 360 361 0x361844e370c5171212d25df6c05b6631e534bf6938b4ea6bf0571adea0cc3bcd382679b124fed6c85eef1375f077c86fed4b7d6933ad7e629061798f136a854e4e2ebc49e0f7a68828bbbfbc64803ddf199373c5dcfeff4ae7b87274b0df552208ca8561975ccb4f3e3cd3e56c19f94f22bd08b669c3b0cf3a6e97cc53b06154c02a70d5f0ffa21f32ad2f4e0d0bb7cd76e4719d1108e0e4375c35f5fa639fc68956117f6ce114f82bbaef22be4a6a153ac613631b21ba1b61b7bdd38a6df5d82fd941bc96fb32a0942425fe29e76d86723876ff04602f8e499957dca1a87929a6bb12b64fdb83bfcfab01a73ad6cf0140ed714fbe387217ebe7976eaa01d170aa36192d554d82380a1bc9333e651586b07c536342283fce856a1eea1a939fecdaf84e1a9491bfcb79816cccd8994b18400e3ca0903a80a8ea630730ce7e56697dce9033b2672d7e2316b 1 6 0xb008010900200c880001040004037c0020181000014 3 0x1100202d07200a014 ∧
    K [288,440,174,308,540] (2 :: 0 :: 752 :: 156 :: 266 :: X0) 31 32 0x8c41aeb1084cd6338f8fc7e3f1f883ce05ef87cbe1f2f87c3e1f0f87c3e1f0f87d7e170f97c7e3f1f8fc4c8c009acda1435a1c8226111400645095200c2c0386102060c00622827079844f75c89b56274a09c085f0247c986a2f83c022c43918c846118341e241b08c6e462292c420a3150486ed12a053822149bc0ac31109c30862d9fc221f0f87c8e441079cb0041611828031c17c7e3f61e9d3e3f1f81e481446a9cd42a0701c9478e0e3b5804028cd4e37b502feae7907b8ce311389c71281f828827f0f87c3e5f0f87c3e180327c3e1f0f87c3e1f0fa7c3e1f0f87c3e1f0fb29fe1f3f87c3e1f4f8fc7e3f770c7220e 6 8 0x640200296010006c00e002900200cd00000344004006000200e1000001 6 0xe300202100501800700a0030e20040e1009 ∧
    K [440,174,308,540] (288 :: 2 :: 0 :: 752 :: 156 :: 266 :: X0) 10 11 0x1510d92b3fd1c3919996f645cf96048a5e5b13d83d1639d7b6cc3734abce3d85894e8316fffe0b0fa1f1211f8d6af25d7e545fc8bf4d78c68bd9d738df6fdc492ea025a66b5baef6ebe75328cecf01c6a6d1a080e6f67969a06152c1347ff8b5526052289fbced9703983fdebecd5411d2115f5bde04302c13acfcfa30ad73efe087270f50318437c137fc6124fe5f141692edd77e9dce2cfea2df46ce0bdaa4de2b345dd06e1bfddf1a05c09aa9354f8482085fc224e35 6 3 0x160100060002003c805005 3 0x210010e50020e4002 ∧
    K [174,308,540] (440 :: 2 :: 0 :: 752 :: 156 :: 266 :: X0) 240 241 0x138066172d968ddd04cebe2c7c1a8d9d991bda4be7e6a079e514890ea49ca3f8b5c37ae6e054899f6ff538f10602014e95731e1778a618bc5cf10a41401c4ffc0b92b16bc8c9d8fa9327f28868e78242b7acaf4cf794fb127465c27ca665583da0a52933588d1e66a6c5f00271378a0435fd305408fd8675bf62b9d5f4bc6e5f8e56c74aa8387fe8990bfb28d7f23d26d23ba8d0d8a8564d163b2ef7ce44461170d854eaaa68646c0d77ec39f946563b781fc3d8ab23b54b651b647188ba826ed31d77b6114c244175f5adc964abc7d78ac8b7bf43d92282e9943c2f7f3f3f19bc3091bffed51aa516d8d0a02d1e10f8180d48d581fb15ffcc2370769a415717a52d2b7c1682ed6e7c00b1831171e4ae648f43d7f3d303822b2806ce51623ac26b34d8c00febb6b2d26 6 8 0x640200d52014018b008007c805017e4020032400800e200200d0805006 10 0x101d0de01002d08202801a02104001801c0dd0220dc01900a00d0db017 ∧
    K [306,752,438,340,308,540] (174 :: X0) 144 145 0x66e38fd0553e5676b5c2b4887fb5fbe7b796f67931caa60af1d124a68b2bf7b3331ba14c0fdcbf4502af0098326eb63dfb21c0107c50cec3f08c34a70a4ef29c5d176933255f8ad54815b8a68a21fba356357861857b03e64474d3c3693292d7175ad002bdb55b37f72bd8846bed8c18f4d1b492f1b040cfb6290610e6fddd7eb61119057573499f1e8076725f99e08a39149f8069fbb9d34dcd607da107a45352adaf165f88befb5c34b537d37cc92c8edfbb8001ae49224a7a04f8d9adf5b4ff36c374889bbff65196fc88dc2b66919b7dab6ed66cce3954d4097813d0d5a61dc5c011ab04d6326ffb519ae6539f4e1883b89986dd78c22f6ab87268ca01faade5cbbede396abf135eae03586723ea03ca2f0b1fe87e936c6733314d8da20c19c703bb85c4651a0d2fc8fce46a96dabc577b65a1a2aac953efdcedad3a32ce01c9f63924a0056b65ead4d9 0 39 0x4c00c08f601a0052034001580d80a480080dca00e019a00d0013000002080040b3900a077c80400bd00d806cc0240132006015300000790018054800005ce018013a000034c0100042000c01a2002032e002003b800813c0004073c01c0280003023980100af403803d80d801a282901194c6848446302422316121118a0904cc4848441a424133101210052090 2 0x1902602b00a ∧
    K [752,438,340,308,540] (306 :: 174 :: X0) 1000 1001 0x466f8ad0d02ac597ad0d82fc2f6e771824eae84d14bc12b29e67ff1cb738488bee9d9824fc682dcfc250f4bfa0bd8687a89cf024f870a6944eebe58870775e0128c4869334a2adc0b360fe018471d4d002ad45846751c25bc9f6929e20215903fae5b067db3476001b1e326b05ce4bbd369ff9567eb12e8cea66b4eed0cd80c60a0daf0d30c6a17cb1e6c4e998c282137e213dcde1e13e7d7563c0a55874c08eec4a0a465c5b2191e1a45183d09fcdeb23b0e41d0a1776ca5e46f180b1bd68c7b504bdea2bdcb96c8932e9ed9dae2684e4468a4a338d5f117fd55b9ff57671c81803c6bb6f3f7bf1b270e12b2d3b21de0ea18747a4e4845c1404156ff53fcd372c6995784e6b337657005d8985dc7626e4b72c04f228015e92e5f1c689d0b5eedaf0588e2aa4fb1211a317313536bfd86cf305e71d530e5399e5183d135529c3e4cdaacb21a40ea57217e665bac93dd1eff48f782d867d2612dfca4b291f534cd7d16c88bac34a4f9c54ce9dbff846b26ab1aad6f46951e19dbe0a18a2bc485054abf1cdebaf3974efc21f7764adb99576a9dd 0 17 0x10220689001046d40002db90083d3a01b0139001846c80006fc6100103404802ed0000b9480a004d00060871001046700105b5c00454450521f910693e8 10 0x3d08c01f2e40191510a50ae00719e00d0400a414003c00c00004302a17f ∧
    K [324,298,438,340,308,540] (752 :: 174 :: X0) 1000 1001 0x3fc68eded34cb654370abf13aea0e988ec4cfaef2e73f56a31b356c54d327fb84ef2d04f647cc2c72b69ca7bd3031af114bc41150dc31aabd2abaeab14c3e51c3c00260eb40d6ccc1fb2295cbd4d510b2f407a9dc6b6427e1976c0b8a2ba6e5724f4d1cf437f8f441bb4a70b5efd8206d339520d4f39937d17e06fc241f4a0f66fe1b58b627fb431f254e87c0c87c185a7ddd8b142f2cfffce672f11f40eaff6ca334eadc1b14ae322b46fa5e5f1ffa57bb98546e6ffc1592bfc5e6311fce042cde555c81a8aceef74179001e1632cee60e1550b360271f1044bc8445c1e7539865e04e594ed538d2c299af56837e7fa833d7c19cd9916e7209d999bbbe37db8b5e414637dc2951da0d8a6a361643ca94676b7ca2bb6edee87101475ad1dd3fe0c9863a861dca8b943235bd673c42721e28dc6ca0948d75c6ca9ad91e140358729f90c142da16a69bd9f0970f6756bab415d537f1f6008ce1935541a661e8e54e9543703ce447cdae901b68645f5645a74a14c7c84b412f13ec7aef720ff5d020442b9edd458ab23a735576640c1d516a9a01d79e09581a8053ebbdf9b 0 22 0x2b00822f20021be180081c80040168e0201412000072d000085b409014b200006300012f3980182514058097a01602120110ac80b31f428594fa2d2c87d039633e8b4b11f40e584fa2d2c07d1e95f3e8 4 0xa30550a20e90a1080029026 ∧
    K [298,438,340,308,540] (324 :: 752 :: 174 :: X0) 4000 4001 0xeb1dc5e667657616e44982fb408a22ceb2eda4d59c770515f228adb2e8914f2da1a0da93aeda904d7f453b7e5b6feb1a6227f8d7dcca1e86b01cd4bfab8f4451569756cece405f8c2f38923cdce1d132ecc6352a46739d20810eb74a10dfe467745b75e4b3152ef021717e5062c736c4b232dc4a56d7b5ecc11f250e095614825d0a524f8808b296cd80f2877a710ef1c358cc95e4c3e1c3bbe4f3a2cd4020915c532365aded9324eeb68b6a760a6048a4561b47e24662b806411a1dac7ac30117d3f37b35af4ffb8c908983199aeb8b4fe725a1e677ae5ccfaaf5435fef152a59e8bf9253bcc475b5f9bd5e4e687b3a0a1d8426ae34f75f82313be894ff7d9faa7b1cdd1bd6bde10a7bb7359f24b1ff1707d67b8e89a88a8d77fa2bb89d2b23ff1d6845f1a9e577e9bd97f108ba42629fa14d67a9febc3922c90c3bf19ad0de1f9267e051b2e730227124bc4b289795cf17f4faddb682b58f4465e7d3edb419fdd3b2c93c9acbb682bdaba8e4734028d2ce300819fda74d1e824db3858cd3ff000a5aad55c83f728ebc27fd74b800c56ee0f31d5e7004b4898600512a37ecaa1eea641840b493ae54ebb9514c3b5287d7760f62a8ebc959e497cfdabbf85972bed2c5c9bccc69b62 0 19 0x64040c572004305d805175ec020902400470460e60d1c804113006530b1c040afba11a0692000709d0001fa6400057ee0022ea40080be00019fa0c02c86740041151069fa0 9 0x1f81d0a92890290c30a80be0a70620a600901252f00d4020003a1 ∧
    K [356,172,438,340,308,540] (298 :: 752 :: 174 :: X0) 1000 1001 0x4f01db8a7f52f4283e1c6b3d81e47af31ba163a61f570edb76b5bf690513905668a984fe6d515594aeb5bc3c3715b78af00a0ca1ea3c4354aeb3aecbfb0de513887969ecc39f9f8320c0056effd80613f5c7f019f6c010dc2d647e145f66a0d99b6585728f845decf74be6de1fa8b0269643ff7ee8d3bf797ec2dcd86a1ebeb68678186616432d437a8e69a62ac3d45ffea248b7095b8cd336efd7c6da62b6580f167fdb5f53b2db29a64814a8ae6c12b5e1e93395b279b7d63966fac1f4eaa313a432b0c0e21efacbbe2ff36f2ce059775337c2b9934841b6e9cc58d30c516d3adf4c2c9c3fbcdc44eb0e8e18562d761833330fe05ddeb6ce614d8ddc39f0f1d114e8e50b8187e5fdb6d66ba32d3317c105b59ef305132c8b623a4e9a7774fa78213fcec83d04c5d8c6e90bb6061fb18dc1a035964ccd728143d7bff05a85fccfa10f26366b1c8f51e5f9db642cf9440344cf985017559cb7e756e89fe751b9eea47e232f7449c16e43eff9784b204c1569f07c968a85b5c6ae03cb2aa8530c14ca3d2eef 0 23 0x48008728600202850070adec0200fd401c1d7200603720030198810006d403c1da4000273a000168c0008335c00421e000210e0003058080000de800860d600202968050e05c028434e33cfa220d27d111d63e8 6 0xce07302a17c02917500d0260cd0e305e0c9 ∧
    K [172,438,340,308,540] (356 :: 298 :: 752 :: 174 :: X0) 720 721 0x1397d7a0e05239a0506e2309e3c658c3b58c0fc96c126ff49d4897aae5cee986aa48b76ef95b9bf03d6df8c09aa1ad0c123d073fb6a52a81ae2c2cb117462252436432e4a9bac24c4f3bdf53a33275e06071c82c9810365748996c8488ad1ed1755ae70c2eb622ac36c90ca65e991aaeb640c8315d714c0436d6c6d2bbd6a072895747c066029da1b245dfe78bea4f7898410015476ff4866ce196c9a7d1930c05dc43ea5e4e81a1453aafbbdfc91f64e52bdb8f950338daac77c3d56625852236db08a567cba533404d94bb3dee00274921eecf473e706584b4ee56513549a14637ce698f7cfc992b443bb4c57b5f43e90a94e19f78b565655b09cb36ae559cd1c584e2e96d88bc4e08d31d32d979fda9963c3cdbe83c8c70bfae06170c1e10d177799deccaff27a221fcafc6c10ffb79cc93918b237b5be711af005507ab2441c4e94ce33e51d8c024f88a55756d3e0e3e40a4e886f48d3c11acf5499311c65b204a091dd76583f4febfb04059a659e1a28b9aa0de02a8c90e717e1 0 14 0x2400416bd805012e402036a00081ba4006093200015cd00006e6000404ae002151000101200018422c00404a20d25a138cf2d0 4 0x1f0c002905d0d00910cf0c9 ∧
    K [16,438,340,308,540] (172 :: 298 :: 752 :: 174 :: X0) 360 361 0x1175fea9def04213deb6c541c780f57e740593ce54be0b96962894986a3047c2791e7693f8785acc7cb1c0dbef2dbb4e8ce466ab8c57422c75e94e5511b60b8bd17fecfa111ec95594900710428511fa2dc30fd1f46d145a46e3f4749e74b9cf8785f797cc6cbed1dcff754b6920f96e225234ba2967df96e754c84c353611523b1294d08a7c3f2761c1d73d70b742db08b14e1b6fba1676c451327bb04d2bc69d8d5550c55abe2ee0949c6d58efa37cd153038045881a8cd9d6502ad641703f0ca1aa2fc0d9f170d6be689f4eee10253294d982cd2720709fda2c680e13639f7afdb5002b7b3c31fe9a8c8bb2785bf42d2ab8b79afa189257c4bdf1b3c0dd9b101cbaf3807e3f061236878b6e0f5cc8bdc247cea164119d7c841e0c6a5ffaa235661ed4a21fd1864230801d5195c6728a077e9e61d198cbf774bdb4297272e922d51f702f0d47d6 0 12 0xc801035c800830820fc005c805002e402021c800c00b00060052000004d0000014400021720000651069168 9 0x3d02b01f07e0c702d0c60320c504101c01600703501204402a037) ∧
  (K [438,340,308,540] (16 :: 172 :: 298 :: 752 :: 174 :: X0) 720 721 0x2b2e269c1e2f54fd5db2701acc01714e85738c99cc29c0324deacd623f2c64fae7d64ae46af19156dd140cbbd423f12b7cbe3c84bf12a83e389c10c9b461106b366b1aec7a82bcc60e38253623f8acfe613a30d28d419b7514f50f1aaa84917d7d39fd7ac151f0ca5494a3ede397f427741aaddf57e0c6bcc8d09ba148ec90bdb8ddf94ddf6732d14d05ed5aab228855a2caf1775ff9f4fd0f054e35cf6153e7ad19f9ac0a1c68c169e4b9b6e978d316b58139d4aa7e5f2d312959fde34d3966a6e590a7ea404f34d3074f6976e9cb610adad85fd0e42e3a548dcb3e34549c06337f60fb59e68bbcd54b641ef242723e72128b70bc7fd2a2c35ec6a5111da362d18c6e024e909e812f6c1f9527891ae2fc0645977ea3bec4ca6f736b73c549e30fd98b1f28c91f5857c6af018eaea4a868cf9fe246cbaf19e96c8baa62ca2143dbc02a90c38014e52a9ce207fc3bad4fcef8bb5288277e8d26fef9931b1a5bf75b9418cf3e07dd 0 14 0x3200400d5805029ac0203e480085a7b0080a5c80406af0330074800006340120311000070c8000935c0040a7400405310692d0 5 0x1f1460e002900707304504100d074 ∧
    K [0,356,340,308,540] (438 :: 174 :: X0) 4000 4001 0xd03843f612093227354454ae902192b8e55c35bb21ba31f3cbb538a7a7096e2fca4a12ab03f42930193c4d3a882204fd580b9ee2529c2c1fa62c34765ce4627e0b52971314e52090f7bb96e157b7f575a9fbe70e313dbd0bb8e3cee3292c86d78b81076e3363c9583ddae9d493c96d59087b53087c57a6b6fe5dc37a9d30dfdfcbf2d83f99aff7ac300fbb30a81c8c06447e5a378b0cde28836e01c88b5ca199244ba455fbf44968686cc1b28a57fb0cffd736df29b6ce9060068d22d2da14e3962dd5bbe9f5fbb1cbbd53e5646485e62ed4558f9617e0c0a742267a50c81b811bb4153959d3a9a806397c1a87da4f0360b9eb9fd7a2ddbe8dc40231d9d59c14147527fed5c9e25aabd30d4ea43f31f56e83a581d9b7abc805053aa80e47c0d35b05a964fffbd29b896138108c4c2359060bc761434f4c63b23b274649152fccae0c492df18c2f1495e5b63cd3e1e6a7442ebba9e6148483e79c7923ffa72ef97cebaf2ad55bbb79ef00f462bd7b1259e58b0826803668e141e79f33333cac2fb64b87fcfeac2be9e444e0c9bea6e3172de166dcb4725fd67a34410027e2713b0dc9ad3c07f326eba3e08cab6722f03075fb5fbd411f8ec1b4aee1740034e9a0 0 19 0x4c00ccbd401623b20022eeec020a5540012a8002002d40094c5e4021df1c04017260007e920032ed90002f368000fd3200006d500c09c98010388c02c273400505f68051fa 7 0x190603b38a00d1920120600052d400207102234e ∧
    K [158,356,340,308,540] (0 :: 438 :: 174 :: X0) 2000 2001 0x2ef057bb2112a64594fd66f7936ea13ea8ebe7077b94d512c5dac6eb31f8a4945356119f19d517792e324631d1549ef454f2e04c92147e512bb677366c0f9396b3aac04019e168924abdcce206e8b02e80d024ecb1a756271825af5c7f69a5f412c737af2449e2dc3f75b03a69d681cdc5ad60e4d26acdd16080f4cb026e3aa903247fde995de7640e95a9b74dfdf2783a48d3a79f63ad20d0b854b7a1b5e0456ce9c1360e7f89484a25dbb08cdf339519583f525c3de1c02cb7f2bf719cf1adf0aac37949aae70454307e9aa1a6efe35f86f789848e59d77d0b371c8add9016d6f38dce8de9c1a4265ee81a5f412811e78be95807d79ed7d5abea23357ee17503da46c19fc9f2c9c44f7cd966167544c8fc43c19dd4ddd997b022732f21864b9f499ff8600ad8e2feb3972e3357fe0c05f7810de72d056c93f5d8f4f477e359cf2f4e323aa1747d79340307e4fdb6bdc7952be816c151898eddaabe12056f1e1b9f2f9b45be9d199ca2b4d3dd8ba4be10d733214f4952cb6a8617baf821e543352c14738c5121bbf3224c91d8226378c88bf35d5dd62af7968f17d710edb896c6b9916fa3a322be1439afa28af613f3d9dd1fd26b1bb18dff36f38d8c 1 17 0x13003068ac02029d40b00be4004794300105c280382c0c04c14d60260d730000219000084e800081300400d71001196f4028358400014f4004b996805204 13 0x3d0400011090ec19e0eb0cf0070c00ea1c10452bb03035f00d0b201203905e2040e90f302204c ∧
    K [356,340,308,540] (158 :: 0 :: 438 :: 174 :: X0) 32 33 0xb0f5906abb6d6a9e5f998d896bf9a68b085235b46010381fd597a729af1ce5b01315d01705beb525f5eb4135fbdbfdb185396f8e11947c39c19b8324b4bca5cce32353c1da74d3628ad53ca50cb3a01ca294650ce5bf0bbd3679c13b6d7d35837e9d6dc721a4b68fb626ba627ec7794adffbfd43502d5f48918fd0e703e6460c2ebf90296b51a29955bdef4734499e1c523676eaa23175593d02eca17b0fee3f633d5f305f2e2aa9521c5e88d95e3fc2dac97108ded895845c4164f369bc1d12b6697e1d85cb8a408fe5f7bf9cd6e0a9a1bd0f9ffe3ca29306193c8157d67c584127f5fba05d8acaada 6 9 0x19002009ac02005c800802523ee00990030019000000e400000f4004029680500b 0 0 ∧
    K [754,340,308,540] (356 :: 438 :: 174 :: X0) 720 721 0x171f2cb361c9bf0db492b5f20a6dc6508c2efdd74ed88a2d447513b37e1880ec1f8f6b99050534f7e39226afd10cabc2bde76bafda7188ba88db98b39ef7041551064aa18306622dc69686a90184d71a2a36588de8c9c90776cdc866d39345ce9a624a3ad92dfeb12ce0d05f905ebe63311c481d2672443faa0abd8006b742c61edf3fb0c406469cae8bceefb3be426dbe6b91942e9a2ba8e737874b658452ad49458566d752515387a9b294a113ba95493e66a33e096155c7c1fa9d779f00edc14a9f7ae8872e5413d5f81723553e06a41b80acd059ffeae6a67567155a4f16e981957856b9647aa02fabf3df5d990407ca17738e03712149e08db26dc88eb748bbe350650ba328c8ad52ce14cc7c370cba725e10ea056f522a8b3c1dbc60fd9f6237c67b6509e8fceeae7330e26a5b7077ce86d4b364d71e47c9361b629801f0a0b1cf28b568f85f57c609dba48c2d18910c22113d87bd2b03c502f32535b090842e0abb653f6bd64c93d965f6ee61168593314e091255b80 0 25 0x1022009ac028019a0102304018004b01b003900102a8c00415bb00a2d5d804027a800001f201025200d0093200300ac00d8274800023dc058019a0000ca241480190090159a0d8086b0cc03e280d80fac030250505201f201104b 8 0x4203a0011e301e09201809403002c0120fe01005305405b ∧
    K [162,16,340,308,540] (754 :: 356 :: 438 :: 174 :: X0) 180 181 0x3e63d4723388df057801b734084e7ba2e8c1dbdbd1183a9900d172aeb4fd6c85911ec10e5645b1aefbfc97fe70c5da5d611d7bc086b7d1a2e164315695863d1b9b06040d3d397a0a562e3ae2367c412aae65e194b884d22942004d7a4fc2866be82d30c21c37033bfbfe291ffdb19558f9ce1a8cec15010d15a3c8aff9a5cdf7329b7f0ae6e9c89511b2e4f8f87ea2ba265e26630aa4fb14c4739b446eb9ed0b314025cb36f534a10f7a867cc75da0755d68f37c884d824f0012683165ef6470c2d9f3eb7b582bc6359b32f386801b6bb89cb41e4e6856d6aed621a0e7edffc2de8810129a1a1960097dbbc93525d32615c1a331cbfa90cc78e42e5e834d7fc6b9e932acb9ee3c671e22654dab1c3ab6617e4f0941173abea367733dfb1c7ae54c9117cd94 1 14 0x140160452002008ec0281154000072400005c308000ae80100468000052605402910a301e50000280a0a401fa00001000170b4 2 0x10500ed02a ∧
    K [16,340,308,540] (162 :: 754 :: 356 :: 438 :: 174 :: X0) 720 721 0x25724f94ca71a59dddce3bdb6a7aeae36191563345ec44e49d51ded8307f538186ff33af9e745edea040253f2114304f190c859279753b0d18e1a6268d9dd6feebf1d0557f95f744e933807f18e13d1f6777f227321f7d5891b30367cfe13bab2d816a3de5d290f6666493d12398461a5098387b3202916c077727463bfe859921002d3478c6785d627a10f8818a6a0d8f01914fc5bbf79d546c32fd270c194143d0e9329f5b1e3498359782b56d906ea1cc3e3245348dfb79bb834660da8ac2f9e5615d78c8e48296a9fda7ce87e1374be64ffb5fcb2569079dc7d9d5c8f78369f21119c342cebac78bd87d14f2c0951a3377792951df729d657f2880948b1931daf64962716ce167d2fc7b4d58cf768932a639996e7f4b3a1b2da7c67641c707e028472874378015defc98cc03d72b5a0837151c4a6bf07bfd07c7b3a1534c6dbe33253326f27aef1aa10dadbd2bbb0fa234b345757e4988fce19f2d 0 8 0x900107d1401c40f9008264701004d9000035e80004ca60860acb00801a 3 0x119e012108002103 ∧
    K [14,340,308,540] (16 :: 754 :: 356 :: 438 :: 174 :: X0) 720 721 0x4536b14233d17ed8bde8c9f5936c1fc9085c5fc64bb6bc95772910254c6ff9a044d3c29189a86096bad5adcdd8fcf1defb94a3fed2725b1133a6fe84c67999b6e15f615abd76a8de426a5bf51de532e9220a23536f8cb9dd1f3819a71b45e3c4043e6f79225014da23a078977e30e01f236b42658f8f139339ba723d60d9871dc1343d8592554c9b16650c793c2ee2e1e88730faa1db317e7352a4aa37062dfe817ec8508fed13e6b32f4542cb82a65adf097172d765a73fa962dd346b093f9ba75aaf5b2e50753ff6986ab6cc7f39790fe2e2fa89061a7fc06660439cb19254118b9dc00e4f561147476c93dee84652a64cbcaeaa0c241bc708780c8190f26af9b9298739e948d30d32ff68f05019b0632951504ff5fcde5f9a0d967bb99ef638c650b9ed7cfcd0463b704b6973837ca1c31be82d7821239e143d4476076d2ae1ec3eac752ad0079ed44535abcc41240fb304bfd8dae4eae1679675b20600dcff499d43fa69b15a27647c6aff3dcce129e48e99409e96a 1 16 0x98018075601401d401602f2002087ec0288dec02413390080e52000059c800803e8000132200203e6013083f402814e8044021400013c500104c 2 0x113c002045 ∧
    K [26,340,308,540] (14 :: 16 :: 754 :: 356 :: 438 :: 174 :: X0) 30 31 0x535e3e6c3064643b9b8ea2989d48b2ca1b79e943f13a81f16d726714d0a9b2a33e2e29a09764e821e48fb7d8e9eb24a54b62d8af15cadd13da566299082ca21188a8e544f73515a29e25b3450e960dda2064b8f772b1af07b22ecbe8c5f43c1584c2d0137e8c7fd6ee80c49bb07ef1e38b26766eab099714a721d05be90e18c479a90261eceab68d2924cb3598d4a91b693f9c52e8dd2e1177c8af5992447e68488680bb3098b8ca3351ce9e04ed24d471031069bfb02f55dd9cb2d478c74553eb0807bb2a67eeec57b1594495626d810178910c83809c0 0 3 0x76014026400000f909c00e 0 0 ∧
    K [340,308,540] (26 :: 14 :: 16 :: 754 :: 356 :: 438 :: 174 :: X0) 96 97 0x2217be5d026ce419bfbe78e4cc3f27b6d2462ee277bdb9bada5f82d45fb88b10a93abe6ecf191273e13bf20ca78a3edd39de5f79b9118eff0583d32c82ce879c5b610a01f05bd98e7c3ee0307b6883c03862573c806decb8145ca824bd48f056537867dee8a2d091c26b20c72ec4241adf36418c9af37c68876b5353bdef607361051b342482d9c2a0c60f8935a3bbf194c7a22fb3d91d870d920dc6733dd8832b8fe557c366ece6c87ac1e05933ccd740bbbe7f59cc3f17ec014289f2a414cda930682620c057a80c40410acdf8f2c8d27bd0c9c44664daf6b0de34b30ef4c6c5c9d3339061bbdca5bd5a97f844dccf9b1d5131aa4f2974576a401262ddf5069561f4c2b608 0 3 0x48008073b00a03d200000e 0 0 ∧
    K [284,754,326,308,540] (340 :: 174 :: X0) 720 721 0x3f385ca0955e8543955c870ae45a11f597b2c6a9472dd75c81b7a6b2f5a1fb13092376bdbe1cea36949e18014435d8138de2c81b98397208fad663abe019393da2c5ece58ea763e2057bb2d176d527a32a4853f83b96fab708d740101ab37ae1364751d9046d932521f9eaba81fd04aa8a5d8a1a9e882da0520191e8f9c7e167430be5c8a303af28ccf5cf159055d08818a1733ef53d3d54f9b0d887074b3f3e4b0fd2f722325ed5bd28cbb87fada3bd37fca3dc040abb6c040dbd4f45246763aea1ac3e7004a231666100b7adce4089487fa0164697275b1ac3a203632ec04b8c37a31f7f2dc3fff79e4edc783b1972e0831c69bedb9976f799eb629495082825e9f9409e0f989a031956ed1fccf00c3d30e44632b1be6743ba47c3419f1c7baed3b56582249a361a474f40705554562f469d02158da580d5506b0964ee5e82d0f9a69719f68023664a174d0da8a3590bbd3d8d41d6783b9bbce89e066fd054155d72a3efdfc082e7ec9580ba7e1a7698b90026945084df8c6434c2eb290 1 25 0x1900c094e03981b080300bd2058068e00006dc801836e809006e8090115800103e183c001041b01d5a0480dbc00c02bb00582f801b408ea01a136d06c0a4b81204bec00c1aa70ae5a110152d088f9968447c8b4223e25a111f02d0 3 0x90710e816e000019 ∧
    K [252,754,326,308,540] (284 :: 340 :: 174 :: X0) 360 361 0x1929bb27996e355093cd0bf986fd4921fb539f115500643cae3663dbbb67e15ad3de57cfac30c67a18634e3138b4fa764b6017e6f4a512b5c2a16a51e69e35df10166479adf4c13cb6a21adb94e8bc524b02379d2aeac165a239245c4412fa203b6a6eeff1316fcadd88f6434036c17073709eec02867a02e727302b55de975cb7eb65a1d269d243be9591491513f0d999414ac616be2aadd7e4bbc2c57ad2b16e648e480d9e56e461ad3f415997c0c43babc1d7b430426ce674d31b7ecba60a3cdf9d9cdf2d5edbedf5873c1a0b757654df19026fe9d3a1782b7e4e947693b84953445d8b52a4ca13796ae51f5a28b49d20c79acc6bb3dce54bae512830e6b8bfde9e66be6714b2d84caa8b9ae7e2687bf9d8be6899174fb5442157926e6f560b5ee468d47edf50420c2ced4038c2cb4d9ed97f9af33219e9d37d2f668dc0809cd8cb5db37e23bde2e2b74c726de70 1 22 0x260060f7900c01e2849034941a807460f001f500d0cff402006341b0079a00214a200007ad80180f14004076402203f680505c9d2b0b4440545a0e4aa2d13a5416839298b4723b85a2f4a42d0003f168 2 0x4203600906c) ∧
  (K [754,326,308,540] (252 :: 284 :: 340 :: 174 :: X0) 2000 2001 0x666cb1cd25b86a1030379ef11110a981e40a97ccffc756adbaa07a0b21d8bb8b0c9963c82442801c0a568b8d9a0fe5c62aa1eb8eb5fb419005b1bc4a47dd18de92b5f96df49c86f29cf7a060869bd371f239bdb1657a2003fb5f5383974c991a4c3ebf3845b279364657788f98b58380a57c67a9725069f878a61eadfb2d4f26a83feef21bfda561ba3b1e31361e05f7df7b074491025f428aa3d44f99d4f0b24cbe3b6c3a0afd7d4057e22d1caeb81aad3343a33b4e715b992c8acd6a0c35b876ce23c8d7c48ab48e7160314818c1a9732d22317d0f4ec2ab99e2dafb7f1739879add8ca4a97d21e74083f956e0c6f2fb9495c521bdc6a0fd08e2b735d616fc9395be126030707250a61be13a5fdffe8e6be1311a4922741ceba4724c6b7eba802f8bef2f8b1f25d932dee1cf95ad3d6b1ed362326705b2ede6df991bc1ba04ceb1cfe8bcb1b44917aea9bf0b39129b46d73bded2cbac59b2f1a8008ff526cb4796176b79754d9740420eb1a04cfbb0659cf9249cdbd76a6033b2a226c80aeee7ed4c454cffe625945bc35a29db0e11d76aaaee980f21f40acf00f058aec4b4853b655ae78db7422da30e73 0 24 0x98018909000408d2018095900c121e8120370803036920581b5c8051212849090a89cc006400016ab09f02388008118012409e001c08e00031921000090ac280483600608f20110944800049740242e7a00008f10157d0 3 0x10910092fa010165 ∧
    K [172,312,689,326,308,540] (754 :: 340 :: 174 :: X0) 11 12 0xb62a2f877a240ea4a57ac3033c79bc04e6987434164ad929a7c7b5e9350d66a7fdad0a0099ebd43f2bdfe0e861adff8f0634bb5dc55cc7a2d633175bea6a7f83b84d71e0a2eb98d3623ef7f4d731ea1c264682391c7695937ebb79714fc79a11eb0fac5cb3bbc4140b720482722cd383c24fafdef0b9eda0ad1a2d8e4e3f4b5ead5ae768753826c316ad0634ab1b2f4d5e855bd53465b8adc7d90d9417b6994045297e8d79e86bd601d26eb7b46bd6a6089a1fb35b672fb4efaa38ab 1 23 0x4c00c01680120059001006c800001c400400fd008006a00000460008019400400e4022007305600b982a805ce82402e64100169a0700bb02a005cc18002ce1c0016720600b9c6f805c405402fa40a017320400b 4 0xff0020fe0050fd0010fc001 ∧
    K [312,689,326,308,540] (172 :: 754 :: 340 :: 174 :: X0) 31 32 0x9014902807120da12091b5847cc88040b5f3f87c3e4d1902c1281207fc259f1faa03e1f0f87cc41d04016147722847d00b029fdd46d24009245f3388cd03f3f92896ff1f8fc7e60f1228100f3faa0fe44348b03e16894e18d4834010946127184603f780c0c533007d106bf2f87c3e422f803d4172680c286a3717c7e3f72c4844224f8fc7f495f87c3e1f0f87d3e1f0ac7c901f0fa7c41edb208c2a4826804d0ad528a05484df8fc7e2a7a8fdd22208175741f2b87c3e9f2682984221e9fc3e1f0f8fdbe1f2f87d3e1f0f87c3e1f0f87c54ff0f9fc3e9f1f9a03e3f1f8fcbe3f450dd3e1f0f87e2e08 0 14 0x3900a01070670039801809080000094000011201100d9c6f80fcc15807e60aa03f101501f387000fde82807ec0a803f306001f 3 0x63001101009100001 ∧
    K [442,689,326,308,540] (312 :: 754 :: 340 :: 174 :: X0) 1000 1001 0xc3dfdf623a57a3a018d9629c6b7f692a0e58eacf7816eeb6e18aadcd1a6c9d25047020c0ed98ac7dbeaf7852e0163f869812e671305b20efd9f8d8ceaa01ea6983fc83c4fbb4d6bd1376f424d685704a1ad4696125afba0f197b421ff60838172bf6c13bd4d7dd934a746d3f4255901ae89beb51ab228220a3a9c37fe324175df464ec027ef37bc91b288736f8a54377480b1849fe0533352c9164c3aaea870ccecbfbeb5be9a1d75dfc692398a42c754817520f364df9a4706c2b3d321f46e6ea2b7db2e755f0af98927ca7ffd037e35a7afe71d8bf8451977bd7804ff5584396679ec0e21f09cb2387a3ce3a2f1c4c89d85997fe5d15f2cf03f6390f3e445a9c5dd8608ae7ac86413f8f9786fbdbfedd988e379bae778caf7d4564450f0bf108e0ef2cadce22f64ce1e229280f7963797d81998b2398eda77269779d810deb95b71e86215d5469df93b5a550e0a6201dd0585244f1344e238ca5d6da2b05f0b97d150731be040e4c7c412fa42997bad4c32be15fe39f7e76b4646293a1248ae7402c98847faecca4fd53dc4546b5bdcb 0 16 0x2000801d6010018d00841230011d02c02001d002416a800001f7008003d800001c800030620023f4e067003800087a24000065600220710153e8 0 0 ∧
    K [689,326,308,540] (442 :: 312 :: 754 :: 340 :: 174 :: X0) 20 21 0x3f4934815c5ee5a42f6b6d40f900cc639aaa7f45fa8faca40354ebe66db8d101aca8e66001a75cdbe005444787216ab54a9f0b066d50272ba55ae60d80b360700de405c17e8571dd841d2f824504ea29a76d11a9e17f4e2a9451e7e9c5861396ffff6d07c1e1435c31d3cc0d938a06ed25e8d3d2e841f4e6da7eadcd4d63569ed05ec1579c7f61279d1c04967bababd73e8902c1dcd4f460653f962e4129a26b86b848848178f3167f16de2853147c05656b3ddb3985dc64755af0a0bdad1e7dca4a8b10d6a1bf4e7b4571763bd4a01e974e21c0815a1f4639c9f2af971f 0 10 0x2b0080083001002e402800e4000016000200858050041000000c804402960020051015014 2 0x100306300c ∧
    K [442,426,176,326,308,540] (689 :: 754 :: 340 :: 174 :: X0) 48 49 0x36d954db9f92a209c6b4c65cf106d5d27af5411c4c3567e29ac64d69c611e35c0d8cbb445b991e091e4ae7703cc803e4cd2cfb3c1a1096c299a0f323d979730549936a93b2a45e67bf69a67bb1a520d3b060c36da5255b504e4a3025258728f085924834b32631dd066827747da4642969e1a84d2cbd7f525a6d11587f7aec47420d4022833efe9fc3e59054aec37c1bd31dc46e13fec5e68ce5793146aa7a1f6869b662958bfc3508e4322f3157a8e5e855af9333d85b57a4d7fd3c933b345b71e3021062b5dc640126740fe62796404cc6d21cd62b063a93cb6afa1187c271cd935a814aa92a95ce295f04471eb62fdf7e8a7fa9aea42fb2639b6a6e2852d9db4f8e04a 0 10 0x8002004e02c002f0040036400001a2002040600b00210000077402400664700611015030 2 0x4a010002004 ∧
    K [426,176,326,308,540] (442 :: 689 :: 754 :: 340 :: 174 :: X0) 180 181 0x5220ecf097602a64cf41491396e6838ee1ac1ac56f61c3f8d17192734a9867972dd22c7ace9f8584b0f478bdee1e1f3b680cf3b6452011240b51457d3628b0ecb54618e9e37c44171647797fa3ba298be8757e5b2d050ce31f2619a7b9323c9961af55f7148d2bfca901b14a952268ea676172cd42e1a6f36c05b650917523dee79398f33fb93b3bc75cd12b336c48bcf75d815460881740288aaf890b9c05b015928079ef6439d4666c42184f0d3b00b0fe5a36823c260e92a0153bdb637d224bb9b02183d6f0a7724a3fc801e70d3890471cd2190f383209aaa104b18c1d01b1e6fd5f523a679dfb5aee7887f01baeb1fd37c2fd13615526489d3f2032330fff54ed49f74df31a078d41edd9001a1cd22efb7b4ff11771f7a1462c104a976f548e15b322b366b350457d131be52af2045 0 6 0x1201801fc804007c80002d080000b6402204510150b4 1 0x4a01c ∧
    K [352,176,326,308,540] (426 :: 689 :: 754 :: 340 :: 174 :: X0) 28 29 0x1ebe78b2e3a097a257f38d86b5ee4987814741d481bfa253bc0a4c52e28738b677e24c7ab046923529c218f47b9cc688c955f0a158715291236941fde48d7cdb3dee7b77b043536b466a8172d34f4237328c79bcedabc7b1e54834e44a6abfe50f26f4c220b190b445e84c69ef812bb0f9e309203bbcd7ea841ac3fec545e4b8a9a37d2457061b2f180e1b282e60acfd05e75ea74340f9b61779e51126e41ef11d3039c6ce2d4ff7e4475da71c3db3259d683266d90119f92b9bef0e559aaefea031b28da97b6484d4a55d707644b2b1b5621c0becb501ab173b56632661646c5205ba52800c 0 8 0x8801002f40080062000003b02a00510000028405800e4022015101501c 0 0 ∧
    K [242,176,326,308,540] (352 :: 426 :: 689 :: 754 :: 340 :: 174 :: X0) 16 17 0x432a588c111c7ade1164f4ff027990b9c119b18f601c719bdbcef00fd31262ef884e79ef3d26a5f30d93aa64dab83f11d8d379272d41d60a5ea0db4bedfbe0ea32db7d8aaf7e194d11e2a0efa939aa48c95cc6012bb95104d139d1ab641555f22728dd827c97006c77e4839f29aec1a27343e3edf9f55069745741e79d2b01dccb18891bb9969097e7658b9fbc524e2e74949bd929ac53ff3118870fea362b3917324fa557ac549c3f8cee24e6fcb7e86b321a1bbca242ffa5b354f9d251fa9713b01f49b460d8b82436fc57f63 4 5 0x1b02a007d136803609b000440160071015010 2 0x100304a005 ∧
    K [176,326,308,540] (242 :: 352 :: 426 :: 689 :: 754 :: 340 :: 174 :: X0) 18 19 0x1680c55de7b67a872f0037626b740d701bf5a26aa78cb877efa7fe4837a9a76a2596cbf908514df28d9780c190d48fd05660e6feed03644632418f2e7e5774b2bd7763856662a18571769461b6cabfd264fdd7dd10daae0b46cba1e77a32a7dee3dd70c0294c752c2631ea6eda240b12740249a7777624f3f27fa570c9c7c8c503c3ac818eff8e6d76a5353e94512ab6819809e5dfcaab2f354365e462669eac2ada8659390f0fee1bf95fdfb116f8a50dbbcfd75ab438c9454c2fb3c26c097ac5d89193455d00b8950de6121708f8ab8afdac31 3 2 0x40000051015012 0 0 ∧
    K [168,358,326,308,540] (176 :: 689 :: 754 :: 340 :: 174 :: X0) 480 481 0x2f1a5f7c075d77a8c377d06c71b908f217b733c7b294f530a68d59f64cdf04f0b1c9c7032f90eba2c09f42d742b4bd3ca222201269fac4bfaab17ac641beaa054359cbf2084246a2cec6f9ff704807ba359f345452d37684e78540081720e473d88c8a08bdc2a6e99dc533accd85c9201f06d2a708e9c5c8f7bb8c02873dc17a8add16f1e568004609eb6d6482238ec5b6a37973433d0b46a093a216e8cc28c1344e802b505e0ad5b204feadeaa30eed720ff3de091decb5e994d07e09e59c50360471a46b5392c7049fdbca91084c915e54c76c6e64738415e7e629a557effc327851a089679d8f0e6318f8c7f58de23c348ffd5cdacab7fb3a96983d0e71fb801b963ba0f078b78f7ebeb05f3a70c4cd3540a80287f6771f8b24846063b52d8a2fda6609076b93abf50230a9962432178c5ba72131ca9be7b06962760a4b9dbe76d06103ac33b5f300326023005b88a6dabbc9cfc85da40a43afe93dee354b3c70f4e1594f04d8e58f9b856bedbe0 0 14 0x20200574000030a024015940200ff2000022d0080258000878500080958010015b0110252007817d000c092d00a04b10151e0 4 0x11302511201d00709300010c ∧
    K [358,326,308,540] (168 :: 176 :: 689 :: 754 :: 340 :: 174 :: X0) 180 181 0x2b71ed90c3c84278892e80f9489838adfa7f24c53449861561df5cd46eb44c5faf0d57dafda862062f2311f3cc8eed33402ebdf2423b03f7ad385c556d1c28658a8455b75b143db15ac6a47cd29f8a710820e1e356a3b72c2394e7da8f7c8669c2ced5f7e0358d29a7a30bb2dc8880f6be9c42f637ebc52786c884f30c9d1c4e0cfea065508f3dad7391eaf26cd2244118fff5f25ec59a4b29c9b48ad2b145f4f30fcb4758eeb025dda2ec30bff61de497b4338d6eabbd1f2b190489c2b36f05cdc043d6e12d5df26287b20a129929c6d28a0ba18fa700492e2fa0b3c9be913130d799c458024f9e79773ea15e0d253824cbfabbeffcc7c24183cc5d9d4e63818ee2da1a69aeadf5d378f6b16b7e4905cb936009ac5fb6af40672911233ff91721e6add62256099bd78c03ee24b44204bb1b3015a4bdcb6f2216f22e20ebed8015f3f76ccdcee1d74302117d8bfb8e17e5d406 0 18 0x3402400b5805003485500380040026800000d00120019800002482a80124000002e00f007183c002c02a8007c01c011b011009f402846dc8dc00a402201310150b4 1 8341) ∧
  (K [286,332,326,308,540] (358 :: 176 :: 689 :: 754 :: 340 :: 174 :: X0) 40 41 0xff5a755e8c21619b060b6ddd0cbdcbf80d1fd9a0f4f0c6b62bd18df5457e4dbe62075fbb579af216ec932b6710311c0f5d30bacf1935d6d6cc87ac1a646b565b766fb30df429dcc4154e50737a3a96f9860dbf3d4cef981c8283a95ac6cb88c22f962719a3e8d21c20d9503bfe1e1296738dfd3aa845e96864ddd319406985eba641b4dcd8679fa690b1a3eb4cb65c356cde3dc2bca7718c237f168fc358cfdd9c46f4f7848527f9c5f98de37300c2189fb4dcebc0a2e969fc4ec7b7c6b02ae0b870001218cc8c50b9d8259af3482e788fe6346ad494b149200972b135b8dd57c49dc2215990d04aca3397d92a28041638b71f88fe897864b89fdbfce63141889339 4 10 0x3801200c3001002d001803c003c004e010011d00200d80008043403c0040000011a8ed028 0 0 ∧
    K [332,326,308,540] (286 :: 358 :: 176 :: 689 :: 754 :: 340 :: 174 :: X0) 720 721 0x442b8f23846fa0c0b1837eb64cabfee215f12285b56d48c1a39fabc6c9a40a1555151573f805217e121fcbee2be48c948bf8fec8647372dd519a8b48b2413fb488c742c00d826a8ec100ffc14063706d374a021dffede781b4495cfc14cae93241804e95eb397a3dc84369a968f12b7575308099aba03b3aa83890004de28906558bc23eeeff6e02c74e6f4f4d8c54545084b4e5d19cb804cbbc7bfbc32e253efc8a943cdca9a5f649b5f01907e9bc77ac2aa9fec4eb311db98c164fe38236d8182990d0f1a078566e293a1baad6ae003ed3d8a2db7baa0835e6d01d07b3ef6939f1e210e87bb925c379b07dae927964ab163980afce8248b72109af227a99d98cd8cd38afb81e885a33a3346197efcb72bd1d1d2d1b34a9c0f4cb202cae95800c58f8e20616ff58da0db87c81220f987dfc3ba19c06aac8d7c0f173520680d8ca18ea6b75f88c375a4a6e553557e25c1bd4e2c922c093663597e61af13484d67dfe2b299fc8db29e3d384937ccf01cbec6734802e57aa15e8debd96820179f61a7 1 15 0x10004063900a0813000015380401864038075d0260052000021e801003c400000b200000500010212c028057a0140c2402202ba8ed2d0 1 0x7037 ∧
    K [326,308,540] (332 :: 358 :: 176 :: 689 :: 754 :: 340 :: 174 :: X0) 480 481 0x19bc25a814ccb0a70655607b13a3ab4d2414b4d61f4732e67f58f305da17ac02b7fcd86caa1ce1666302edb72f145078baa7b2e01a6aac7653c283abce37dacb4c214b41b58d3d59b92d28fc2a4e4f8219d31429d215671140696b0261199ca7ec966ee11b6d50b6602e54019becc482943620437c321ce8ebc01c2e760826ea5a1d853fcb403cf7157956f8cdb98d0684496acc838ddfc348f39ead23bbb815855ac1561af976b272c03772224be90db063aec657a82a714e3a530b8e02641acec41d888525633fc355e227da1745060adc7a2b373cd2c0f430832f1f88881cf7b6613d69571db1ede80dc98561e55b040cac5881d958d43b1d59999387139275f67906ab39c56fd6cb02ea502cfcd925dbce5cba0d0f8fdf5a789518cfc33a16f466209b1acb59342f956bed3529e85b3023bf37eb36e24a848a336cfbd2fd7605ebb296b8dd1ae1075 0 7 0x6019804a0002130c0080063009836cc00801b01d203110151e0 5 0x101110f04d00703706609e002080 ∧
    K [282,298,284,308,540] (326 :: 340 :: 174 :: X0) 96 97 0x1a098a89a6ae9e5874abef703d9004a4b7d14636621195231642d8612573f39f16cdb924d1f4ed43c0677b394df31242d94f4dea66c2efefd4618eaa46d8cfefddc873f6fba2dd9e8e5797f5141cee202efff18deb831e91ffbeffeda16a492d0526f16ddc558199256a2038d77c77a0c09174900396d32784bca7af13c70c86dd59a28c8ca71d4f0518d1678fd396c2ac33643ebad41596925b45d94d7159b1b8672c38d616fac030349e386c445409e9e1ee3df027e3cbc8ad2fb19ab1d6492df0109344dce2f3d73eceb8eb150ec9359c22104e131bc14b8a3abef0371e97ac4194ad4fb46a8d1a18cfd5ad73657e868ecf4c4f52f63ea3c1b5c96843ef60b1e99ff03ba56e46c82ab1944c520bd4978f1619dcde7a0b244456ab25a1f238eec8dcc5dfbab99fbec9724f57c1bdce3 0 17 0xc01602f200b0009800002cc0d4016e00000bc801804b400002c61180041043017701600a0c04802dc00402b000100c300101eb803400a20f00300041060 0 0 ∧
    K [298,284,308,540] (282 :: 326 :: 340 :: 174 :: X0) 4000 4001 0x80469ac882ac89ebb8b6f84ee981b9e96faa0c49b62ba58c5f88e8bebd46cc10f88cad5c3ee272f9d5294e35086fa49b3862885ad8533af57a992fbec3a871ac5a1255e9e1708ccbbf17cb7f708987b0e0fbb076e00a7461abfebf692b8c40c847fd2605f52b16d2ccb2252829383583d84d84507f89e764193a3025eaa258df8352ec6125e922d20d2a5bf62d250420acf2d17b955532e4a448a103bac6095f35b176f88a3222fb18b2352bf1165decd978cc3df6026de968dce4d6822f780d2e5ccb27884d73b307652b02395a8fd736c5e066c93b1db0a9bf96a0be639b2f4ad6623b0ceea0fb02db40cd9a5a7f2f0c1151fba7f2c4bf55bf9d92df7cb1efd7d01b7cc0850b32f403d4f72ff477ca007c756788205fc635202781827ff5d64c5d25fe3464c476f718bba28d06e43bfc0eadbf5757708ed55bd6be4a353dfb78f50bedd0d9ed1b33f7ff5ed5f8923e48798d93d58f363f4b740fc14d23538eb385d75d27be66a05ba3fc7db1d50e53552610335658653adf5178001d78f0711364534a46702b5278e881865ad3fa89ebbc8a6b42ab105ed44f2326b3ae6f9e726ffe9da7582f434dda1c4ade957 1 16 0x200b0091001c20cc00009f40000477000011a013082f200604780220237006053180b083f00180b0e02c04870011ea54021b7840005653857fa0 1 0xe6203 ∧
    K [172,0,284,308,540] (298 :: 326 :: 340 :: 174 :: X0) 240 241 0xbf623841b07112fe3e5f9a79a2747f8741aca8e19203cc7884782b9d4f90ff4bc85124ed4d5ee232390da20c4730115dee87596bfec7e688c7cf602cb5778df3238b3c03c8ae3df0320b9416b4199255dd98d0b2cfbf4f541858e4d10b1771d079aa0e64f46e4f2b0548308f0192a006454e1f77c85069617fdb7539a906bb2da30e3ac55bff66caa1b0da90aff4795a0786379294583fe6c27b5578ae0d8bf297bfa82366b0f92d1fea6daada9e8acc47258aeff0a97bcb62d57e7942c36de7847a1c334f6f37adacb82b345e1c7b38d5ad60bdf0aaf16ab9cf053265824a3217001f8451a9cc73cdc1e66206b2ccc90c9f9c09433ef87f7bb32cfe4c32a0677398098d0807a9e10f72503d5b9540884ba23f7e16d2086e29fdee5390fbf868c7148136aa8d0d2ca2eed6c4e7e648b53f31ef11a98df6825dc01604f7be8c4b00ff0 0 23 0x2403004f601a035900c009ac0280854000013900a009400004470000156400c068a0d4026200301060070020c23003d70080274048003b00400980034040c02600db01002a8003801ba0100e4000007b38570f0 3 0x502900200102201e ∧
    K [0,284,308,540] (172 :: 298 :: 326 :: 340 :: 174 :: X0) 22 23 0x13567f7f53c03c4608cdb8b638dffcf5735f0e1c073e6e164d09559a44b6358cb36960fb6a4a69cf00bf3f8d9932d44e23671ac718778e2f4abe68652132be409f38100064cca25127a03281395d7095bce4d211835abb0b2555efdc4844842239b09fef175798faadec057abc635cd77421c413d74d177efc18763d04e3ad962275ec0791c1a4db236cb472c387c8be8393438b7f181ae94faf9ecca201515a0a538e775e1288658caad9cf823623c3c5510db2d4f55dec471c97453900edb9080b433650016083013dda6395a0ded35b6 0 8 0xac028033800002f200000cd008001e80900088000006402200b3857016 2 0x48001005007 ∧
    K [282,284,308,540] (0 :: 298 :: 326 :: 340 :: 174 :: X0) 16 17 0x199ad5cd1ae417d26013f0ddaff140454f084c57306a4aad6a16f70d84495f3842515ac7b73d7bf25e9d75e6b1be450f441d55e2bd17300a501df43dd83b5c951b3a5edb09b2711dc7d77997379bf5b6d3873a05a143af6cdf4bc16214d3ef6a6f45c2dc6aa8857a8ef2f93d418d84ce9eb87fa506792b57b78f0c9ccc5c99f738d2aeeea987c865195dbf4588ca12cfbb3de6cf22a0f2455c2653a97073eec14cc86866f4d8db9da694a6be9ced86eeef940c050726676230e600052259433ee4b40a4cff61daefc0 6 8 0x600b0045000000f002400610430018000801a800000e20f000e0041010 0 0 ∧
    K [284,308,540] (282 :: 0 :: 298 :: 326 :: 340 :: 174 :: X0) 120 121 0x81f3aaa80b2962df4d877a2eccfc10e31af6b840f8d22321b8a8ac91a30c070c14738f7afa68680c0dd61e78f92715a4734e48d5083b65b18b9a90a6abb143d24427b258af4bffa7dda11399378328a9b7b0b829e7eb307f92eec17017326e5e6f58c742fdd438169f596e7021b74612f4646f4cc25a0e761205391a77b42ec9743c812166c8177bf740a039e19711f116754bf2658a3651c4c56677f1397664d663d2511fc86b9338e144119f7955689ee38a61de0fd67c408f3e8ff51578cb12ae7c8c062b887a78475670f7d3031e7df631ea6ac043396dab1dd4825436eaa914d6ea123988ca8fb6ae2dde05ecfe60150ad4a3dcdbd6482bc3899552e36c1b0e5daedf2123 6 10 0xd008014300100990000074400003bc010013900000ff0008057a01000c40000073857078 0 0 ∧
    K [436,14,246,308,540] (284 :: 326 :: 340 :: 174 :: X0) 720 721 0x3282c095664e32a67b38e4ace47990bb423fa73b36353d476c697eb2c678944e2ac737a61297615cb31e448a036e24b01cbd337aac1c3656f7c174bebf1f9b6796a59df0d0b20ef53719064e9b547e629d3cf9714ba1dfd71cba5313fc963a62aefb61756c557b452a2296fe838d87bfdf7398adecdef7c605490c98816ea12dc0dbbaeccfcbfd60208b00759260ed1e93823659d6bb0b83dbc5d413b1bfbc6d7a49d292184b641ec1c45258b51dffd5f6f604cc197a0a1c03b91644ea42e22df41c1f852ab9a8cff253e58ea92e13591238e510dc9057646d433c20d8b5e015a94e62f832b75bab65e023935c030617cbe00e4606362a7cbc7ee4049640b0961eae58dabf58ff3832cc7e1777cb394b69eb2a00bf27a08b52c49ddfec4bf99233965c30918cf02f94f0b6d8340970e273834551259565f7cbce5bf03cdf10f670d28b0751899cd9169e0d1d34b8c711479327fe549a3cd1c255c3f4419e0772663956a9213e8be6fa436e566788651 0 19 0x4c00c48d0000026900c0091800804900582502018029c805040c801804b803016300240b1500f02d90000559c030160a010013e00107d50260148c1acb4221045a140752d0 1 0x512c ∧
    K [14,246,308,540] (436 :: 284 :: 326 :: 340 :: 174 :: X0) 4000 4001 0x98c60512d80a36472a1030b3e15c2100114f98c7d89c9cfa945467175b37893e576c5ef6f103022b5735b4179b2be6cee318801e38173ef1eaba03f66850988af2cac3c7069a925ee09dc088572c2b29fd27c2aadb9616549bfd34cd96cd43db9e026c61cd30c4495a50eea840ef283a249b826bbbf29b357a66967c8439cf0a73c3d6867c47ebd058fb1f8b00ba32d800af303e662c49604c3d173ebd95d3d6069aa724dffe8c373dd074455670b0d0d9125c642c7b6dcb8b836c04d4f9cd4d9f94145dd87e54389a2ddc8874169d440ffa3198273438fe0f6b6e23643d1c0a932f585143f659efabb7daa884a5aa773e660a064b36c606c9a62c42394ea6d27eed74813415c08380389c762b1e1e9708a02944590d43080a9bff8d6a394217e4c94db3415825f406cbb0c00a6bd5a47eb95721336bb6d8350a7aace91b6d4b7bc9dbe46ba318e6755de2763ea1a1ec0077fd631777846dcfa3aaa240c606e1240215bb7de569a958184e254c9cd7103b876957a900b8681d20449ba7469fde55a0b4ffb4eacefb73c693278f315bc73c8d9e8c645040713aa8f210fd9869db0 1 20 0x9801b7ea8004227201845fd0071138108842f2014450400600b3000113d800089c8000d362000125000e1a530098cafa01043c4000227b0030859008889a40004696002234306bfa0 3 0x48d7200510a00211c ∧
    K [0,246,308,540] (14 :: 284 :: 326 :: 340 :: 174 :: X0) 144 145 0x80962d8c5b5cd913023b85def98955ac4fffaa94c201672996c9a4bbfad95a6a39fd08ece1a5e2c2f8f901feb2a5f9f16cbfa80a87d2e9302c31dd040a5103fcc2b842feafb31a212492d82079165a991b815698f9310fa8f8b969d061c93d80e8537e5d98f0bb1418e84200aec3bffdc8affeffe755ce75629b57afc73804d013c35fbbb55b5d2711a715909d5225aeb3665fbeb5d82ceba9fc169e413d65953bddfeb56bf4afed17c8b245306e1b59ffe9c240e28c343194857e5db8a15abcdc92f90046ff0d0d51b12ea929379718cb3b04b245af67eed4a4e549505b0a93b0c4e86b95fb90a1f2a2b16b3a0780b8e6ba971ce373e774f8d2a59ba475210545192999ece03b14d5efe3fbc3f18f986be078296e2a9ec8be52e6f0a990 0 13 0xa001042d80680f1004c108019400b9003012a4020036c00004a0002019e001019000180c9a1d02406102120306b090 1 0x3002a) ∧
  (K [4,246,308,540] (0 :: 14 :: 284 :: 326 :: 340 :: 174 :: X0) 1000 1001 0x730417a070ffc08f45eab70c000fd1a5bf1e10412149da6ede8b8cfcf86a5b43a7d8754d4e3175226b17f4a30fa6cc34d31c59ad8f61c9f064adb2f77e021c9b87ba1cf2d8bb9bbd82c3a05ffff24fb630ac02f0b6826a0e94f15ef89693345ba4fcd689907a0ee02b91826d750ab63fe0ebb704c401b6611ea8b2621ba8125a4a160962793145b42e4be7affc6c0a66d2606545a3b75dd9d1a3f1a6d54dea93f439d77f01a0c827c6ae5966442b7d427f479a8105fb024be23f18fb36bc9659e8a68298d81b1988603d322d69448c4938acd214b9da26e4f17fcd7e3785cbe7b0874c431bb6c76fb51d1433692b7a820dee2a51223eabff36af95d7537386d0344db2966139dc10c36653ca4dbde7eb8634762d4a356baf67e86e5de194e9146de1f8ab6dabc30afea7ff2ef4f2fee1eecbe4d4c3a461283d6362306d016307587c2ef0c4d9c60c878a6c60766dd0fc541b3d49dc6e547fa8fdece31a9b96ce65d3 6 13 0x30010b32009810960101e7900a24b900300e900005b4000465fa01c0f2881303a5c028401a1d0fa061027d0306b3e8 0 0 ∧
    K [246,308,540] (4 :: 0 :: 14 :: 284 :: 326 :: 340 :: 174 :: X0) 14 15 0x25311d201ef8fab818c8533719a5a610b785ee3e784651849c98c4b4a926c9f59800668338bd8a24e2a171061cfab277fef7bccf536d610347ece1854a00cbe05e3fc808233352d1fb96ab9309e5238ceeaa414d37a52ce1dea8f704cde7237f9770e9b14834d4fa7560a11119351741db96f6ac67244f739b3148b46d9caeaf381fcae55860e6d8b79b2b60f40b8bbb86ae7e831b7ec94902e56cd7d67c30d539bb24e453b67cc563511d30098f942a63318be073f0c52e723aba96cb7 6 5 0x300100280008011a1d0038610201c306b00e 0 0 ∧
    K [272,0,308,540] (246 :: 284 :: 326 :: 340 :: 174 :: X0) 720 721 0x5fae989d123c0f17bfb57f0f15385d7641eeb762134c1ebfab27251d86f393ded3e03c56081df6d058660dbe723b847ebb7fd3918ba70b6b69dfbdc9061e26fd93137aab7a2bb288cc09746cf9904c49a239d1464650e4dfa27e046d0470e497601cf19629a8a1ede39f3ba792742f25c7570e33daae15d174a9ce233d640ec970e20eb3b067e61da411adb0a54253f800abbed77a298149db85ceb905b084eaf8492868771de12a611d1fc66e2fdbe92530b9aa40d14df1332e0237687cf2fa044a9104e7be1e0c1cdeaa29023ea3f4cb54d31365bf837cf6c152372d39a719ae00c97e8be07b9b74ef78358512d90198a5212886fc96b6c70a060ef29ed540fb5d2a319f9b505a243e18dfc5def90d06eb34d4a8cf669bd33c9d1d1e399100a4a88937d3638556fbbd758a7c8ab147c0f74195f1bc1bc37c0d9dfabaf28bcd83a3aec0d70daab25408fd0 0 4 0xe812005800a031c400029800000bc 0 0 ∧
    K [282,0,308,540] (272 :: 246 :: 284 :: 326 :: 340 :: 174 :: X0) 29 30 0x757ded7bbfd3f5ac8b4e530257efffe5e8fe8932f25b7d2543f2e572211d0f1944780a59721c2a3b3cbdb4ccf8ed19ff408d8e06221c3641caf29e58dee9141689d38dde9bab95a9deed916436cac1977110f12200d61b59230cd55eec4de4364b179a5b980499573521b94766361acb319f6f8b7d96b8e666d8f6c78dfcee1b4a226c323f19438e8ee9805977e52a9821acd09c84cd853ffed1bbde28af24221ffe732ca8f3b0e3110d3064506549239c5cda6b312d093531fab81f609673db574ec993333e50ec26237d6e81d414637f42c543425935faa7d 0 9 0x1022002e4020076c0a800a600600e20000085000002e803c00b61a203a004101d 2 0x11900c118002 ∧
    K [0,308,540] (282 :: 272 :: 246 :: 284 :: 326 :: 340 :: 174 :: X0) 2000 2001 0x7167d122770386785006fb29ed6cb0adf1ba505b69ffb497c99341f309f35b4588a1fd02f57de0c3c418a4f0c907b934e8dddb8be96f48905c06b74f63a6e7a10531cdb8d94f6fdabc947c3588d5647d9bb67b8c96c28d3cfb126bd85d488f7b38383738f9f330127db2e70b578c5d062e275165a1b30de98094081370dd51c9adaa991bee819097111cfef7d1e94ae9c10bfa7705ee34d2980c4d7a4bf4b505fe89f31ee91bf324b9770bbecd37597fb448575803a23995471252267602f5b6373dd3988f6c3b7addb7b3ff72f4c87d8fff316c54bdb60679c501af048661aa4f16ac97d5ec3e210b69dd873b6cec0f240d4468372790d1b226e108e4cb915099333e2d3df6178456f973053639736226738648d7ef9b28b03da9af6dbd6032d679f4937576880b110edda9077dfcf770c5716c1455daee33542f88d1af2b1e0972ee11557c94d620298a068fb4412ca4650921ed10aab97eb76f80c46743589071a2cbba64422eaf18ac5bdc75b39df410d6aed2f6f7181f96514ce79929042cb96cd36a4531ce8085bbaafa91c61815b0e066bc03cf345034d03388de6556e7133029f27e4d0 0 11 0x260a40342044010900c008a81600424044010802c009c8044afd80080ae40003cec0100122000226 3 0x157703011904809d ∧
    K [28,308,540] (0 :: 246 :: 284 :: 326 :: 340 :: 174 :: X0) 48 49 0x157ac5a1405d1c411a083dc5e46d01ba6906b03fd4b842ca8a8e79a98451c8fa968f1a088d4cb18329adee410034a03e89a5712fee9af4d6e2eab9c10535a6a8b4bcb099842568e7ffa05f2b718d2532e057b8075211f57432beac6f927c4bf6ec95d05eff0fa2f8c64d67c26fa5c99e9e7311dea2b9787135a48c6ccd754cc09d071b4fa0f77b3161fc6228b2b1e56d673944820262ffb6e352979ebe68f4d26c1e35fe9765442629bd12ddec5b5f98909473988590d7c96140df45fd2e8d17c8562c021480a5714f55615d9b2498b93f545eb14416d11ad2ea3927c80e36bb91325279c9d3044a5a5c1eb863982a6e40e272449e882f5a9835ca820ed1422 4 8 0xe40280088044004405600390000028800800c00040044000015a00f001 0 0 ∧
    K [308,540] (28 :: 0 :: 246 :: 284 :: 326 :: 340 :: 174 :: X0) 720 721 0x179ade62a6bd94b2c10fe03f206eef49bb6e12cad201df3db3426fc52a58cff38f258e07018fac5986667605f0b9cd78f74e465139d3525b292dd8554f6a2590a0b21c860b8da6168d53e6551a82d14768530c18bd230dc32616aacec4ad2363f7fac468b291c2479d69105054383b722d93e777722059c53427d431ebb6cad5e3c33eefab53f50ee499d09336c1527c3cd3976283468b08453f91eab5c0839020bc337ef5be5589167cd7447402bb4c6d18dd38ecd30caac4bfdec3261c84439322f45b05814f4b1feabe2cc1474bf21f8825266bf56e1ee2de10c79c3df6958329a076ed1be84d2438235b9acff9e2934120e63a4f3f66242c532c2b54863a472c6cb66545ab2fa5c071267f16eaba94888e272abaa3edb82e60a9ea2f304b42cbad88e536fabc13610201313f756c4b497f1dca19888f0741f52f047deaeed7a0d37bbda6c77c88e3deba9acfd7870c18e563f15799ea9d6efce8262a342dbb424d72bad3133ff53305fd8dd 6 8 0x340200b9004c33b900802e301305275018303601411dd12602f120203b 3 0x10eb00d17e02206f ∧
    K [754,172,274,432,540] (308 :: X0) 1000 1001 0x171b66bb8e01f29abbee1c2882e375daa944a02a186a87422d64b011b4e61ecebd9300c9e126a42250f2b60ffe42a11c77667a66dd638cde65bd05717ee30cd34d975c30cc7bab1ab98e2b9beb4df0d7b4a3295c508cf66b7645272b70b53f7272616ad20cccb622edd6bfbd601ca9721032337479ecee1c9f47071e3f64fff8ca86bd357c858dabd23f8f72f923927b18360112fa0764fddae387889b7e7c2f9027adfc97178c4881fe91e6b680035dc2e0f665d7fabb4d356a97c138f5d2601906c6420880e523986f80cbea4f44c22ef2bc18c42cf05e26e72d6a11a1c202ba2bf75551abeda5ce696504033a526466435aee42ef2f30d7c29978740b49da6550849c39afd1f66b780c6fd09725532c2ca5ba9cf00a94baae59510e4bc500f48250969de72b13bfb1614009d4d3169b751bd58425c3508a18f6e792b7cf398eafdc8cdda3b09d183b7f7e4a24f22639315208eb5eb2a21c2607b6ccaea8cae7f6b1ea0e5836cc0531938c1726d63fa43b873445cd77c995e572085f44f0e114be7dea518196410bec5d05e885cd9245ff45e0a4bc80688e8fac6f6 1 22 0xd0082b2200214f1810010880306e4600617e2003081600706b6433035000501c1a829104681201080124228201a146b00208148000bd2c664fa103307d089973e80ccb1f42c654fa163287d0b0883e8 2 0xb802c000312 ∧
    K [276,172,274,432,540] (754 :: 308 :: X0) 120 121 0x2190f32fe4f79a4110f59ad230ca06a06118d3e9737b2a7caff97019fe9870d05b2cb65c6f36f06c98f969fa11afa942327b5e2b608a28f949d3b360b966fd191c80da2ee80818102aaca86c6bc812733833cf0b9f2156080b551737e61057ffbe16f400e6769a6c7aea1d36793ed9eef89a16bf885efb046097ef942a1ed48bc507efaebd57421154bd09ddee9046be6e5aa7af0b5a668762a63b1df7a43fc9750cf292d1feaa3acef4fe0cb58244b3882f48695af5d943b8904633a757370e0b265eb62798cc0fcfd3c575cc8de10a1f50dbc91a112ba6725ffe793ba47e6256a02bf77ac8d9cd4c49eefe1f46a6a602913bd67d31e64d23fbd943df70a7935fae3cb93508dac837070c17754f36508a97409f2fb3c9aee8818a19bbe884548353061ea9de5a31927e52ba 0 19 0x80080906040025a00b01250010015801c01d20120722009007b008004685080592006026d0660108000802ac1f00914000060e804008480001f8c00807d60820f0b088078 4 0x9300b09200105500900005e ∧
    K [278,172,274,432,540] (276 :: 754 :: 308 :: X0) 144 145 0xa10dc12468630f5878ff3f03de0ab8699e408f4af0df2a62f89f67f2b07828dce2bdb162f2e362022cfa8d56263bb9167a42c94471c2b1bcd23af60b8282b5ef4522ca0ce8e8eafbed59424b97fa901e6d75dccf4891672eec511e26a4a3cac3c2f776aaeb184286782a886ba51b36f03dc0f6ccd022e9bf22babe1f330c677ead094a7c251b9acce0fdec5ce88a0485eddf6e5752561719931ad6c851ba6358775740c3f1a0923c9f218d793cfe709e008a7c724483d225682ed9748c129ef0274d6d91378b551373254046829ff8d809d3f22ef8d17548f1ef62ee00e87f03fd737f67c3417e6acbd028097320b9ea7f1a293ee87cdc4120b54867684180fca5002c6c8f51f577f777b95176f0690e11d13e1f892b0baf79ee9b479ca30b876dc916cb37577348e0ac78c759f4afebedb3469a66219bd95031557a6c1f 0 13 0x1028010100100628044091d00a0c6100000c1808800e003c0412000090900200d8807804ac10424260f6120b088090 3 0x8d00f08c02000003c ∧
    K [172,274,432,540] (278 :: 276 :: 754 :: 308 :: X0) 7 8 0xc1120209504660549c0249a81722d781023078204145013463d20f824c9104048a74425b874e6471f0e5c3ced8ac0d90bbd4db4604181322629f1e4c49b12257943e3d505be1c3870e1c3871e3c78f235cf951cb15012474a022204d4b4408e831454c8f0e1c3e19283dda25704911e286824ecc87c3804d1e148c9c13244581423551a526749a2f3e5211a7c3870e081370e5c3a70e1c3870e1c3811b7c381045c79a0e3c78f9429e12020cd02 0 13 0x20020015008800ac270006001000290020024801800b41980060002002b07c00148000012c22001e60f600eb041007 1 5 ∧
    K [290,168,256,274,432,540] (172 :: 308 :: X0) 27 28 0x4f526f3461685124fb8b286416d720c49c8282851a3a4b152dbb66455b42a788623e24e0c9c4f975f2fc2bb7421f4aef936e2c99fc3d2d6907a654cf021bd174f86b01bdd9cdd0515019b4fb836d155960827560307f61adf808e3f41e067c210d4236833e8b596a799750c70467cb13c8a3aaf2faa4f25d22819391e19fba08fdd34f2a9d3120c4ccc8bf1cf0c7dca3c565d59a2a7f5d220753e9984cf1d629640776ba32a666f4de6fc51bed9d4825fe28ea4ee1667a90c73cef62aae3c7feb3cac230d7fbba53299387cb255f4bda50936c8b2ac136b3cefb7abdb50105de3b5e9044e584693a 0 18 0x4004023b0010088000805900a80046000019b00f00448000031a27406cf11403668c901b486400da014c06d22d0036805f01bf42700d8c13406d2116036904201b 0 0) ∧
  (K [168,256,274,432,540] (290 :: 172 :: 308 :: X0) 480 481 0x263488dedff66edcff214ec3bac57390de92e6d7a31ef0804f23f0817bdc40351c9e4fc62c0e840db86acb7dada6c24505ccb4472e2b99459995a53b8b8a8310b4c420498bd45410c282ec0fca30899d552fc447a4a89a8dd628eaa1e5726b8d3618eb7f4a38f06d3a8671f20d4ac144516724d6e0b7ebdd980ef48cba2afe0aa5f543a67c5077431dfe82ffdc56e8c9fb62a87cd9fac3dd1e8d507d47cafcbd5265ce8f9a3f772ffa042422e1469f5d3c484036f9fa0845753d6626e0df631f4bc79eff426688681a16aaa6e5d5271b5c8d5b74023449ee6c244cc9b4d661b493908d2968547c7eb5e30f2ae5e54cbe9cba91702538c5ee5af875dc7f26db141a0d1c1d09c0c13dc95666888e292b6ff32c319a708979bf06aa900531ca83c4169013bb30d54a33064f264cdfe43fd6cda0f8882e71783696fc6cb4b9be6713b3d6347f0a1afad9c32458beddb0334 0 15 0x3800029a00d001bb00704b800083c0c0001e121163c0689d1e0402f8f01a32478121903c080531e0f4270f01e228780609a3c090421e0 0 0 ∧
    K [266,256,274,432,540] (168 :: 172 :: 308 :: X0) 480 481 0x172e37c4c0e3caf3db4841d900a2bc71e642e251ae5f6ae1aafd4636e92effde2a3a14a997ed09b2b5ab7fb7f47a88cfadf9ba1d619bc75f71ad0d8b67107389f5c3b6b11af715ee21def3011db6977a5f97616a4137b5b43e963107613c8fd45145891a7c7a68ee88c5624f2e84f66f61b0e0628883ab5804574477b80dd6d0145f7f3204d7ad2707503614a62a0a13e380a102fd3cdaaefca1b3bf940015fa9b35932aa5fcc323ae1ed943fe2556125c4e8538f673e7b4e56a5f1b0d4c293b9b3faf0b535746b7bd879f89c686a5d8ef45e49ca554b1a8dcc010d3d7bb738f6441b0b5bd241093661acf28df5278cba4756ab4fea8a49dd908d445aba6eaf2e565911c414af0b3c69d7dd0fef2c53c0763b19d56017626bbaebe7e70314874f57522b719747e72b2fda41c363fcfb557ca65452b7627283932e9f1b39636f04995f3728eed2d5eb5e8c6875c8d96cd2f3c2b4789ed72d4fc1180bd9 0 21 0x2002086b000042d40001ace01c088300307cb00802b660101f230080ebb00c00148000607400003500be3c068c71e034c90f03464478293203c080531e0983d8f07a138782a31e3c0304d1e0 3 0xb405603c0160000d7 ∧
    K [256,274,432,540] (266 :: 168 :: 172 :: 308 :: X0) 28 29 0x2f423b40603f5a5ac0ef50a74ed16d280027f9cccfcf3e02353cade751b072d9135a84e5e797039822e7b2677b9289597e305801e0c834981c4ec84ba6d307f6b6937b1ec4f88133b4e1c1453fbacbc4b2a4c3e8c48948d5c2895a11e6ab8d5784c60793522c4c93d5e77b1f50dd6ee0cbea8e80e3b04efef9d20415715aa078327d395c4cd0d3846b3630d1fbab643d9488b16358c5caeb619e808dbb9de0e89119861487394cd671ba5c91577894947177599aaf685035e4c2d1aeea12e1c075b09f96aad1295faab0e5cf7c9cc10eebea4096f9b5e293c41ae8c4a22ff98943a73cc2ab 0 11 0x6806c017600200f60100074800006a014c07100be039e84e01c182680e1a31c07102ce039307b01c 2 0x3c00b004012 ∧
    K [168,276,274,432,540] (256 :: 172 :: 308 :: X0) 360 361 0xac47c625ac8b086a093d8f9d7d360d89c3ebb6d47a70d919ed397ddfb5ddb34494be72d6242683d96bcf2ed97611ab2f995bb496bcd68503775585119302097dae8533441875f8325d8fd45c5ebd552903966f60a5d62e8fa5a2205cb00aa929d62f04ac0a284499b95659bfc8dfd72557ed155ddbcaa0814ca16ed7c63c0d46e96c18daab49f6f5ca3076d1f3daf544b038c10d3c5e41152408254587a61f19718c5abc3dd667b445af5afe8e5329093a0179bbae8f16151ff74462a3f0f0de037c3bacfb8b8b98ac84a67540aa637a737ae32d72dbb9f18fb534d17cd184844bae45944a2b06c0999b8988c2ab988c08c380106202b53bb56730b7f296b3bc08aeb13edc023e4cf6741c447ef842b4f7ba26260308ceee277bd593a0633e587c2a837ccbb38eaed9029d2b43b44042942256baebb8cbcdb4930aff30cd 0 12 0x340202d080080ed400404d000105d1800020a80002792000087e00709e48458b41a2745a0f1142d09042168 0 0 ∧
    K [276,274,432,540] (168 :: 256 :: 172 :: 308 :: X0) 480 481 0x9be10a9df55afc63b7b901ce2984e197ca42a2d331c79a63279bb247e56a4caa6e341632139a8edd0ae2ff54b673faeeb0e3fd0a90206c724068475d42c02e3bcbdfe9253b01988dfa430742c618b14d31795015980532477ea59065570d4f62916d1593e949ddc9fd8ba3be6d26da80afa9d55e98061e115e968f0621ba34a2f67b3e755e310e9b5ff8e2f0ab06bcf2b67202d4ce45eeb15ad6658e7ce327669db4ae61bd07dce87af175e087d926ce132cf7fd222bc550458f6b3b7158b59f85f967c2976682dc8b6704afa72ff9d6e0060ede1308ccd838fdcbf0b74cb3104f2c9fe081809642961bf80caf8b412d168140953234fff36095fe3969a5b473cff283570c7543c05d56c671af354bd881a5ddfc7c23a7b66f2d623a540744c92320c7111d50699e198594bf93eb9a8b70ba8fb9190dcf8f861ca9afdbac7fc4bc72b16508fec74371535a8852c 0 9 0x501306a340204a080083c14004021304308d1800046a800012d200010ca028049 7 0xa004209f09409e03909d0030030950551030000d4 ∧
    K [246,274,432,540] (276 :: 256 :: 172 :: 308 :: X0) 2000 2001 0x11a28726882cf047ebcb7962af924ce50be8f6b6d3887273d5fa235091906353da1e16cebdc44d417d5dd071e268b139b6f74ac5dcd08303816c7e02565b8d9ed2c4dbc540c655f0fbe9d0c7203460c72b91d927bae4a01f68bd6f6c9620cdc6c2e3bdd8550c69ed6b00af2d87daa722f5f9270379be2cf95598414181b2b85c559c7b4e0d77d22f879ea8dcf495649d08a33615ac624b257524539409e1690a370bcf3e8afd07c17639fc437c8649235566996ed5c0150121e1321f96a3de054aee696d7ed951fec877cfb1e5f219c914d77d0cea29fe005cf936482f16b953787ca3cc1430f70475a8b29a84cb3e03fa0d2cf2b4dad1c4079ab8daa40bf55bcad041b1419a476faa2f6184c1b0e8aaea606a5e4e35a6a22c06feb173b985c7e4edb4a853ade045ecd7364059d4599ad91a3861c7f4411158933027f088941f378b8cb7e6fea42dc389d6670af5d0a62ca19f7238d6c51e28670b7c8157e90c98a9d5daf7d35c6136dc7ce4b6dc685f2762dfa1393f0b1c41d72aaec542c6322b636a5e7953c06eecd01efc91a73aebfe99f51414eb6743e145f9bf8c099bb65066e675c893c438eef0ad6687cd101d783dbb9546b791744e8dc423d626606e51ba1bb750a254667f618683 0 17 0x102204d280981e0800833040180b730000cc880581ca400c2d620001dd8001066800083d8c00070ec0480cc90003b510110441a1d1f406102fa0306b7d0 2 0xaa06600060d ∧
    K [754,274,432,540] (246 :: 276 :: 256 :: 172 :: 308 :: X0) 16 17 0x1ee2ef32bc2ef2dc732029c90c5fa87e54802be548633a33ecb3cca68dd2576d16c1d4740a06e1314335dc18766b7f6d1f84cd91c7ff4bdf40436095c728dd421f7b8650313ff5c07eb2219abdb16de387ecdd4740d935b8ce13d262c13e8a0dcdacf7279c7b14b6110bb94ce5d48d32e799da022a292584c7c9d7abbdf88dd309979580449001f1eab2e34fd7d6751b5f95518d1092158d27067f6c93dac602aa12bacbb29f40bf20770303d51dad14ba6b6dcf07043c3c894c0e687073936496351 0 5 0x1b00100218000008000c004619c002900000e 1 15 ∧
    K [274,432,540] (754 :: 246 :: 276 :: 256 :: 172 :: 308 :: X0) 120 121 0x50b52f576c8ab02938a8cb69f2e1b405b825b104c7314a8097ea88ed502a22a9d02a6c43e2d3192341db93b78e3073d99d30beaf220d9675ea756b23c97a1b8ad6b07c04b413eea07fbf6b0c2a2c507c7b9bd151e879cba3bd4a1694185565e45c6f292d72f68fb219dc460b3a2d96b9679e787193bd30a0d7ece4e09c04e532cd572c29b343f0c4fa14cb19e1b10b7cac36feabffbab011d5fed541401e2f43cfae666b814b0025f8705866719155eb4404f3a605a0425e3cfd7fbc37501b575f02f3825ce1b95aeab8616e4cefdbba1db4408f43f55e8c8abc221a7c546015269154f1c723ec9ef6d2106ec75fe98b8d075497f3ea0e76a2e582ab902a6c77363b8015bc4edb89441f89e638a0424bd024a4cc40d98e2973f0eafdf384c895157730d92ca6111fb2383 0 6 0xa02603220020362c020059e04c051200002f307b078 3 0xad00f00302d000055 ∧
    K [276,312,752,432,540] (274 :: 308 :: X0) 2000 2001 0xf020c82c5816f9b056ca865ef3fae7273ff0df2721c6e2203398ddbeede9e7e2bd15b63901233314a7abbf6d66f1ddd87e4c9644c20ad5de0cd31fb48a5873f8811affe193c336e400fddb3ca1f045f811f0fb8a2ba628308f401dcf78f584bfa5db43f9f6f55b122466492923c13bab9176bf3ec12872780b2443566a9198d7237885a81c968cff4b622dedb85eef215b1415c2e8bb055c6053ef0d8f189177fc09c6710dc80d58e54c7f434729494108ea7303cb5ed4d4e35bfc4fde96d2116fb0a31c96e394f0ef304f25fcd5c5f1bb94cc9134a21a61214d05db629518909c5649c2b6433265a51810ae82a8c0e6b62f846517f94f4089edbd864d99c7ec258ec129bd99775d2e0a3d9b1668d856eb3d22e8785a320e89e969a3b24fe1dca20860c11016d393d4ada85237ecedcd0c90446272a3ccd6624660c7c957b90a748f23e3e51a9b69ec11e107e80c49b0014f0bf5e0ec587fff03431048538badb21846659ba263931e5e22c90d847e8e9dc1cf8e9be48c5c9d04bc8c35516da62883fba0d240b3c85255ad573f4d92755330133d5827a0034 0 34 0x3c09212b580504ca0008c8580002570140098a048079ec028e0e802c14f40363723003046e0c7037740082f18054099304306ef011016c81c40b6a0180c4680504fc04f82bac0082d14000448c0010c574020675809044880181185001079b40208b280a0c00600436730567d0982abe858151f4260c0fa000327d0 8 0xb30340190830b21310b11c905807903f37902c1460b00c4 ∧
    K [426,312,752,432,540] (276 :: 274 :: 308 :: X0) 480 481 0x455b08b318745789b7082ffdb0eb3f5cc97d03d22aa4463b5da3875753964f16e4698ffb20b9f3eb4d1bcc2a211ff54c552c5dee99e48bb964a079e5083b88a7680cba065b5934150977c62f13a1cf00ae21d35d43cdfffea6b25008711d16c8b0a352490816de7c1cc2998476d6c0ba8496da41706d7b1a515cc2ec6a30782e3d003d024488a66835a2fc773b94de90e947a6c12651d2af8419e393fc30bc2743aced4034c31c4005c8f99c2b6445d3e696527379d51a225e1eb878a7a56ec60672cda0b1c05e96a8a2c15f407b79c4444c00a4d70124a8dcd9ab7724b5348abf26fe57564e84fd9ef3b8f27934a7d7c6f37ae1383954ecb4fb77e8a56d9d935bec3b27e9f00ab8eb4b7c79ff5577e6351478ba35b696289cdfb96cdca596d00e3984b4ea01df94d3c3a1cd0da84f5c9c941cac9e5c6bccec109e5fceaca63323431b82bac036362ab33d2d4d446518fb5723c1056b8b9d35126ee9c83124e8eac01fdb7408cbc104 1 26 0x3c0da00760000159006011181a800c402c0389073004e83682f6601016660860d9d00d02214020142c008165d0081216024087200601c262780e0404401368040d0982b0f04c154782636a3c131b41e098d98f05815078260c03c000321e0 4 0x5605305800303f01401d0cd ∧
    K [312,752,432,540] (426 :: 276 :: 274 :: 308 :: X0) 720 721 0x2cc4f39f9265d937706b0986ce83f2df289de509bea89f563dd80371bee4cebb1e8384a591b996a50f99c85d7b2de10c45c32af1b6b343ad2069d0a8b0289b6226c05f0f53c445eeb69ae7396735dfc8c67d86ea1a068fae59cea4466e7609667085b1be83b780d0a177b3cc082673019e7daea1a2fbbfb98b60c6c26ba81467e7d92a1979b18a134f4c0fe9c62abbe8f8be438485f32a785392314489d46b05e20544fdc4dc2bfb421fa496cb3d2c4f1c40a07ad9c215c318a4b6ee9e29e1c639d75bb0640b22e285cebae79fcc6d620bdba55e02067586b188e6b5e1ac2b728bb06bedc6e1098e239a60ab83f15493eede87632533d15c27ccb26c737d91c19af30b81062150d8ae3cc05907c90c74bb50a0916e859efa842e8d0e4d9c073eb5d8e8436acd3939bc79c8a83eb75c40d28ebd3c8bb7ddafc0fa8cc0a69784a4accd36956a0776b61b82ba2b68f78e53e49e1fc6cb15c37501e2b0c355fddeeb8144833440b9e63596819172c5617664d5bf386ec252126cf9e9121b1db3b8a0 0 20 0xf0248095601004ac0000a4100c022d00d85f880581db00060a9980412ca806029ec030095a0900ca501b012200602028030102d00820130562d0982a96858150b4260c05a000322d0 3 0x3f09a02c0b703e03d ∧
    K [156,278,752,432,540] (312 :: 274 :: 308 :: X0) 180 181 0x52286aeb3871fe6297fbde23f2712311e3ddc89ab9760e5abf47da0b94b1029ebe82e50ec4ca690d5f606df0a65c97d4ba8cad2b84fe12e2476c82935b6b90cec08772913f009cfae993f1c0f0835fc8f7621c2e3a7e76b0fa6a2400d084c6f710c33317f0b28ceee7ff6622f36b7048cb2595239e5d7afb44da51578c034826553f0d0e10e557935a479d6006b0b90da19b6e45920d972f2ddd64bc01093fa2fbbce2c539965e7aefd4864cd0792baf047d6f8952da4d8c32271a6bf189fb729c63037c02b7f44d7059eab73881493b5c2e8eb1fbe80c13ec2c4009823f5d82da378fcdcb5dc05ee6b5d65f8f210e8ef171a841db169d24072fa04e758899caf1b5f0fc911cb3705c773059b4ebfd6ae552c9d5806456003b5fba8c68230341760a90313626bc6d8d590ebed60c39df0b452d165d5e18f60f4d334dec23ad785af644f9b 0 28 0x81101056014026b00801d200c007e414802e806c06d2084012204900ee83680a48000020610002ce02c011b050802280d002ae002059a02c003d44f004c000407cd00a00c2804041d806001ac00007260ec03cb00201d2001019ba0100a6c048020a00c004 5 0x5701c0190020c30110c200300006c) ∧
  (K [278,752,432,540] (156 :: 312 :: 274 :: 308 :: X0) 2000 2001 0x31c2f1f23ae24c07d21fcab2560c22699d798b6d2b10a17b808119f8e9816c4fb8d48d4c895cfba4791f364cd1dd1bcc97eadaa74be36eb4286a190118472442a3d8be5cc66b2922fad1d1d78e2ba6af2c082610cf77e25cc697c69dc91be350d65589560c02b765c3802bcd61d0c5bbd76b3563e4e70bda1fb17db2a95b7a585cc479793ff43030fe9cb823edff2138a3b823106db296a7cade1c4d2bcff952520bdd607567e302dc2450648dc0e3d13bd5762c0df0e8aaa25df068f6b21ff1f2f11a3a5382ca9ea0eaf338d53ab63de8f1630e95266429e02dbf22f356fe95dadd504019906a0f681685206569d218ab32a2796cb765c635031d9d186ba3445886569aa3da9fd3c06eaf9a4e2ded66f2b53ebe93c25ba75623a56e92c84497def7f6c717685d767bf3d6f07817cd2b083f72336540994b8d0a7ab6fedc269b7b4f069bd31c2d55b2fe5b1cabc29069038754ed0bf93d8a271f66be79bb1aa11a6f0b0665f8e20745a2480105ffac27395e5e0d352b2de0b4c99df7716317343ad674b9c84dd8e7ca7c8ddd69b7a469e90d948429b74fb72e8cbd2b852560fb15d961889332aedc5e2f99c1fc41 0 18 0x340363a3c82902cd8008160805829300063a22049119e83681648000423637224a1049145501a00ce40002b2e002233000114514022174c1d84654018358a02808d 7 0x12f905d0dd01911a05c08c02c0b703e3150005ff ∧
    K [244,752,432,540] (278 :: 312 :: 274 :: 308 :: X0) 84 85 0xb9ec7dd646cc83dad3a79f2554b02f168a14a98534cdf78e3b3d5260085f992635e568f85b1a47514f4c68666217193bd2a25d3e0cb9c28533a4a5615991a03d7117ca217041b154adae3b5cc8cc1bbd775400847ed5ccee1e7d9aa469af4f3fb56a6796871d4b9f43f85a05ea6cd3aae447223f335a5779b7ea286d66e36bac70e19a4c3db60e1e7cd626bc18cd3822144d75922182c12a7f145ea28e08b3df53cfc59e5ffb0c23f92b54628ca71cbe83ab141e5c034672db9ec4d2428f155bcb01043bbb6c43c7290edc95bb96f6e4c50b2204e2691fc4014848875bb85d483c9f9d53c7de1f4fb0495cf65f616e74bb6dc1d77bac3e477b5c5a02fc1daad1ce80c9c4d2844e91ac434701bee18591d2a53b4712e4d581b13385 0 13 0x9042005c00600808124037a0da006d02800d4024002680b0036000202e00030107001801d809004043420a931a0054 4 0x1900d04001000e00900003f ∧
    K [752,432,540] (244 :: 278 :: 312 :: 274 :: 308 :: X0) 480 481 0xefa46abbab27726e3b8b15a56a1b26f97ba07135bfc531de07edfcabb27127aa0c32889ea391dd0b959f5bbf51db5e9093032281b268c8c3effb31d686f21f52298c40c8bfdc1ac260ea03c583337225739428248b1637dc96fd5d3675bc50f6f1ea99aa449d3ba64998af16cb72bd6fd8663f23155dd7cc07d2a68a3d328d1e580abab22a740f7f4219bb5c0a826e840d16f0fef893d5bfa64f78f78103d5aba5063ee4858d1b2b61d4fb1f2fa10d8b215908c463bb4a5ffd18319e8cfe39fbb835a607c11a440a4e9b34cb188a499f2715fa9c0df55342d2786c76e955b0efe56fef42052058d31862a870e91c2a5931ecf54f3a942023d983232c12558b94a3683ea071ec3fd785e3f5aaaa6aa1d16726261742fe1630fef24b6df00770f45750936004e2cccd25a4f9d0ec32f953e15495d572983e04f5ad74eecf72924c247fa9a13ca3769faae6f194803496ede4cb8cdbce3a3d933f8bc3d1524f232e4eff26427d4d9e95120b9eb689e01a65d4392 0 14 0x2c00e09fb09f050d800801581b000ac01e004d000002482102900024008610000490030039000848280d00690006003000109d 1 398 ∧
    K [298,244,16,168,432,540] (752 :: 274 :: 308 :: X0) 30 31 0x27d08957ef9b340b8710eabb7086666aab6dc1b6247461e187f411425c4e7ba29e76feb162c7d0fe375cff6347fe33db9d181c1efd1d54f8fc3dea0272ae3e5d2d62d141162dae8f46c31c72ee92dfeeeec1ebc81af2655a419658fd77e82b5ffee52f3216c9355fd7228f4d0921e97450f8c5e0adc93e9d9bf9ffc88fe30a059764c1b33d61c95c6e14d32083cb4b393d0d20aa377629a3dccdcce2ebad520fba8b19a40a31117e9616ae2e86bb0faa3035335b6eff8eb23aafa85ff74f4dd6f1f2db246279f426f3d3ef57fe772e8939a8fd00472d3e9c8338d06916c7d8830771a116e2c2b32cc4c969bb 0 16 0x500880298000021c000011b00700380008084c04000cd1c803c68e301e487100f2083c078b41c03d420d01e487080f2410807b741803c020b01e 1 0x40008 ∧
    K [244,16,168,432,540] (298 :: 752 :: 274 :: 308 :: X0) 40 41 0x1e494b36bce951345f96e223165f9fa5248d5d650a2716827b55fb50ed26b789cb286653f666e77268aa9690d97b3e6c45804bd28350ff03b1e927e46092ce241a50205e873a4df1e5633f7ca2c83c52b1a163a28aeadd1aec05b187d8b0b3088fa3fb8be31d535e7ea6ad81db92b5d21d1cd30c174cd27cf18f03638e762f32f1da18dc7cd627e0bf3fec1c46316f5e62340b81a9c6b682d176c5f15b949f7704eee5c273e9fcc5b0fb7f0c2fc24f29cee9abc12bab9c1af308d51fc4f591e2b6943e4e17de5b8e14f6acd7d968db4f71d15a40a21c09afe493789f2c6e275002ebc1491aa8152a1a117e5abb5bd 0 12 0x90040012000000d4022004a00000308000016484000a802000290e102834720141a38c0a121c40509042028 1 0x4000c ∧
    K [158,16,168,432,540] (244 :: 752 :: 274 :: 308 :: X0) 720 721 0x4e262f7fc18113735d334060d3b42852a2956441234a8ebb482d86642f41e9bba8f2211fa7fdfd1e4d755302ddb6412f63030639a9eaf2d25c02b4b7857c6adcbb2862f03a405978b0534f9f0151345528cccea3d4e7ad7bda468efefae2f35c41fc0ee65b0ea7474e01e0c463871b393e3b11ebb4dc47c43ccd6e8b210a7bfeebc7324ac57a946dc941c4506947f1eb38d6ba2db9b4e86fed4a71852ebff1b6cf164b6d9c5af0cc04d797564752a3b6539a7ecdb36b1176fedc514e3a5cafc2334d50b209c80fa9ebea815cc7d59aa2060828d8722cb480737880fa2d1729d1cbca02bd0a6c0e8558c742a9e54f77700857014fac0b6323174d5e0635070a9d83ea01c7a7a4c0fbf60a434cbbfe02f91492413a3a06f0069a4e899eb09aab327078a980efd02bc004481fcd51940fbd5635061dff960581e1d26349cb10c46a6a30d8f70df757cf1cc45fc0 0 8 0x3402018ec03c0c60002246100d027b003827c800443f000e24690422d0 2 0x10c50e7031 ∧
    K [16,168,432,540] (158 :: 244 :: 752 :: 274 :: 308 :: X0) 40 41 0x43a818b55916a568edb653d0309eff115bc69a74c8fffa718c1ed5e21ca63f4658c2b30a36213d0cd25b8baa3d0f737e5c2dc47cddc740f9f85f08005df6902127e8380f60709987a55736ef86a56b4966c1e6b3462f28ac1115ae1fe8e1ccc9d99822ed00d96533e59832b60428f0f83287ecce17f99c98dbd0a03858420bb9471e03e156f755b8f724bc346d5baf0293a21a7a25ae216064bcfdb68ccc239a5628006cde9c8554bdd98ac9a76ae12d7fcbc0aa404be5ef89494ac9e76126b4cfd26eeb2a856a5517cf20a43d66338e9e2b6cdad20924d9314660e645e7f36db0d0c439bb 0 4 0xd8008034000401ba0160089042028 0 0 ∧
    K [554,168,432,540] (16 :: 752 :: 274 :: 308 :: X0) 144 145 0x542a7f1d74630a3b36b4152f558989d872cf852e2dfd18787e44efc28196d952b4c245f7d189d98a4ee0abbb28b5aab106c515e3d4c2629d0733cc837ebea130e29b20506ab0777d44ec7afae79f0a9b7bb5a2d48a5f9f8d2fb2dbbf7b4d6aacfe86b17061dac9cfc777015d30a4e055a25b4a690f260ea8860e01948e7713cdc1d9fb950057aa5ca67648c0126954143904b4274157b2df0e65eeb78c6b30aca682ec9e6867bde3d1adc25306deebf7dcceda3d8c5e1c7871231c5c75797935d6cf2384b5c48fbea174e7aa21dc95104ded84f4694734af73c6b67c8065ff6412540e075a05cbd85acf2f6f4ed27ed2c315fce632add9e74a17fac1bf43f223733641cb93221af77c 0 7 0x5803c00ba11a06650ea013800082e8c000008f17e0469042090 3 0x115002061009060038 ∧
    K [556,168,432,540] (554 :: 16 :: 752 :: 274 :: 308 :: X0) 11 12 0x3796627a1de4901b7dceacf04463bbc42b29a8556affc35655436be2cf53f9a3d323c81c7438f33bcf9d4913be3592c092021a1162113e8111a8b7ca483a4d1ef4a2730bb931cc3c0354fa9d334cf9ef7c236b63ea3f9898ffb4d07e66deab2f82f762defaac4b86cb2d611771b48f1e1722d177af43687ff5b90eff46e58fbb31d90a4d366935d312b8721d427ab8e7dfd517a62823a271ff4b016cbe062a37 0 10 0x1400000aa016002491f8059e8f802cd47a0166a3c00b491d805a48e802d2084016923900b 0 0 ∧
    K [168,432,540] (556 :: 554 :: 16 :: 752 :: 274 :: 308 :: X0) 60 61 0x4852f3cdf1b0a8f487b1a76bcdbba2b2502e5d6361a91d6561a2d8fd8926b27d04ae5d9ba76d3041b00f6ced880a5b0409d554550f1cab0bc64901387ae76f6dd66481b180db148a2a8d568a1afebc7779ce5f68ce519ed414420e63cc97018baa8be3822d2cc708d0d7afe1699ef4a06b503c7cdc6ecc3793ca5498c481f60cc0ac2ba4f4dc532f9d2a3621dd8605c3c6c1c2b1c47af83f0d4c25b91bbb84379e6b3f34f4ba123bc36cbf9a5858f9b8843c582bf8c74447ff12d2ea394cec07f1120985a116f4baae411388990d014ac3b246824adfcf4d7859e605ee4d89fde07b7906efdf6179f45f0b624909da81d34b4c69549a01fee62726 0 5 0x170080012806000f00200052024002904203c 1 4097 ∧
    K [330,302,266,16,432,540] (168 :: 752 :: 274 :: 308 :: X0) 15 16 0xf212224162215197b03046e782728315f5f0490f0f0fe1f0f0f0f0f0a01521f3c1233533f4f0f0c1f0f040b1417111b1f00f253cc5102034120ff1c30fa2c254f0f0f0fd4344f4a4f683338511213143132585c4f1f1f1f137f4f5f4ff53f87c87221672f10ff20ff030f330c1c031f70f7081f071f0f3f3f189f0f8f0f2f0f20ff1fc0ff9f6f4f1f07084f0f0f0f8f0f2f0f330f0f0f0f0f0f0f0f031c6f0f0f0f1f0f4f1f330f1f1f1f2f1f1f1f7f0f0f0f0f0f0f0f112e 1 7 0x58000030402c007402a0019821801cc14003fd08c01f305d00f 0 0 ∧
    K [302,266,16,432,540] (330 :: 168 :: 752 :: 274 :: 308 :: X0) 2000 2001 0x1b2f1ba1e79603a0cb5fafd206afbc1c648b7e0a566c63a91e7db4a8b3345715c2475cf95d0ceeb2b799f895d831a2deec795e1e4ed56a76d950f76fd58031e7c8718f926b690b79d9a9291a203abcddc42f04550057130d51e57614883160bd16db9e9ac51c118e6568a090c5e7582f5a2f21d0efc0c30f95bdfce65f470804af217ebf29142b3460a150d511b73602e5ef53f0e90ba8efa1e2b89e53b4f0993212d9de008dd6c1f490038b1d4de67e814c7bc50a3d0085639461485b0cf5b12cccaec633d0fbfcfcac31727428a29a697d2454867a151eeaf85d1fae34f675b3effb8a0068be1d7014dca5d41d63a250dadc691095558a1c346bf2e06666cdc13c16203cbe9273ce7147e589269d0d251b3a27dcbecd9e45e26c8a5c5f20637fc86f9882481a75ebd6b796dfbf9069c81ecc01a6d0e50e7a29a965e94b14c7f2a469bed3de97bdb0988a92e2e332d3accb05bc0bd8ced0a2450ce823c0cf2ab5ac9cb1686998534984bf818b5bcae918080cb1855d5c24faadf7edf4720024289fe1b5a679f0e76ba571467a3e2f02fd3c856f 0 8 0xb00032f880580f240001bd402a09b400981bac0081358002185d0000d6 5 0x137311604d0694ee0460af004220) ∧
  (K [428,266,16,432,540] (302 :: 168 :: 752 :: 274 :: 308 :: X0) 60 61 0x1422d7519b04560981b2c91324da802d7b79bdb291629e722254ad8030f621717e26b6f60ab22e436d3ddcd75015cbb31fce4345743aa0623c504c06117deae3710de1130ab37441a8598004395bd6e0e5068000424f3dc79c9b1953975a09d286b8ce717d28110abd9efe4aabe744b497ccbe93f417361acd100767b1dc1aca3b87e1b1f67695dd1e81317e07e6c23aef90d0439c78b550df50c33309bf2ee34113e78c303f5c141088dd3f482c90a05739665d90deba6939405efa7f4d08d02c17768017e2a566ef2df86d316282313452ae4397cbe010f2c44683cc042880c78d36f1b7a0793bd0d451d1b13d4f8cf62da388f 0 15 0x5800006c201200d900100c700400610000030600000d80070075800003b4004019d008045124903c892401e4491c0f1a48c079124503c 2 0x69026000009 ∧
    K [354,266,16,432,540] (428 :: 302 :: 168 :: 752 :: 274 :: 308 :: X0) 4 5 0x338dcec592814303256e47aed0e2ea99fb04d7c9e39d6d8e119538f45448d3cd248886035264ba361e02e0ce57357f650e5b360d44c59013bf1bc297292574ecaa595b7277e3dd05eb248a1f0caa89427ddcdcb8eca7685c158d360e8d9dccd288fe64fd443d1d8b1fd3cb1252f3b71b723ad6c76be450a43bc2b4f4b56072 0 5 0x13043001100b00260134011709c0093053004 1 1 ∧
    K [266,16,432,540] (354 :: 428 :: 302 :: 168 :: 752 :: 274 :: 308 :: X0) 32 33 0x34aab5ecfcaebb783334281053fb1f867b42cc41f3c08e28bdc5b51b2fb1345b79b1d5c607d29a488ab33da8e7fbf5d6e6659c08ab89201632d9c72c035f9d4e0cb14728c364d80cc05457c00ec4f3df2437dfd9f0dba08a3b0bd7d9cf385c12d8ba6072b839f41e5038990cd0c12a8e6800ddea76993b3071754efc0a4d573a3f069913678f336553ab3822348f922c3387c6b3808deb81111635f17a03572ec5df4dc5b8f0e40ef8a37a9ea30bd3e0b79c96fed6542147a79e336a4ae25addecefb1fb9f0f4119532dca34eeb26badaad24603cd8c823d25be5de7c2420 0 3 0x4c10c00dc0100087008002 5 0x12700400300c05c00404600400000e ∧
    K [172,16,432,540] (266 :: 168 :: 752 :: 274 :: 308 :: X0) 120 121 0x26cdbd59fc3404e6a3ca672d5093b81e37a7e6bdef237a27acdf06444ab8627a3d3ae489a8ed217d46c710e6ec3892fb9915d8da994caf4759a8c63b03dd94ceffbec0ef6dff2bf383eb7c8b27008e21b60010580f9f3f217e0ce289781a2cbab53cc2ee65db727835e7eb5caf0c46810eff5561374a93f4382b06fb63682bca6a35d553ecdea19704243e0d4970598f95a8d906de8fc27bf4c3aa9eaad0e63bcdbac19d705ac5f1019fa31e28a94b7b8fde213313fb5076445df2924a581004d2e31b8bca7d2abc007bbca14511e7eb3d19d03580bd9da5042da52414b8f21d97af396c98da5f68958b1cfe24bd435bcb538164187b5ff18c4aed63a88ec360cfe265e29695fe3d340c33ad0dcd06f381fedb8f7d89f24ef2 1 6 0x2401004ea01101a0806805d802006a601600b4010004 2 0xda00b00404d ∧
    K [16,432,540] (172 :: 266 :: 168 :: 752 :: 274 :: 308 :: X0) 360 361 0x2539c08df07da5b580d6f98aa2cf4202db118389c16ed252b9e25cc19672c6c94f12955a0b31793afc15d3b7dfaceb22857529b7e776aa35ad884a72bd63c7142ba532cc1b59bb9c59e757d2aae6e0e7fad0e606bf255ceff331fbc1e868e9cce21ad1dd159a8f9c48a4dab05e1dd79b78fa6d2f11334095f79db32029f38a5f67ce2edff80b29a1670ee0310d11c8fb5bbca498664a98787dedae780906500335b3748688df6e0f304a62ff625f21eb2b03d184a80837b982da40572c28b150557135f61d2901d4d7e086f1113ad388e5fd3e3d70f8e2a58b543da59fed163bc16f4112f9239d3b8e4af07474290446ba90f230120b449998ad1e17323a4459453ea3f0986495aead89ecc283a7a3cd06b322440afc47e57c2354a4161c520e1019cab4cac 1 3 0x4802008ec14228a3008004 3 0x101b0d4023004023 ∧
    K [554,432,540] (16 :: 168 :: 752 :: 274 :: 308 :: X0) 60 61 0x62fc8d6a0bb637bf1355a45f0cecf447ce3d0856a80d9910358bec5979e56c2c6f47a110f0555a03e0e03f147e9bbe72677221eeaf2c3ecf04694a892d5ede76aad1589bb00004ec0b556c87e0c55285fbedca109c8064e74dbe8fbfba72cc32a61380c8ad5124d782ee8ce158644f1a305c995e6ed6afc6da3599740e3b337436fa14b362e81ffc466fea1209c7e55881a793ff8f05aed25fe8218efa26e0410fbc8a9143a17295970677df63e895f3fefcb51ae79feb940290538f4ffd57ec952a18f600e1536557bd22532b1405fc635e05a5bc3eb587953259ba0568ac2f685fb7a7cac18be731c864e8e750c6a10d4cb2d19c285a4a8f7df59465a62e1cc8a7dc5b6d3ba7742278882a4 0 13 0xd80400520008050408800eb00801b39fc002ec028056003c01dc01600d8001006501a0043601402d60040185001006 9 0x10160610070f60040f50100f40090f300306001800401a0f200a ∧
    K [290,278,432,540] (554 :: 16 :: 168 :: 752 :: 274 :: 308 :: X0) 144 145 0x303c2896cb7ff391f9b3f88aeb67aaa38bec0c0f124486333e941016c5a528c35de0105836522b2372b60edaea8bb50638cad74011627a68a65618df870bbda9948d503297aac9432b0efc8570760cbc526dbf777f372c8fd15a41c4f4ab35c9f846fcc637f5c9ec129b38ec61b7c26d7cf5305abf44175c8fd5e20dc5cf50ae0c2363d45de1efbcee1307ec3925d2ab13972cfb6d687a9bd06c4d45f45632eae3a14ffd3a10a500576304e98d59318d7c49cdc0b6f2b2214f8577b058d35276ff4fbb8cf7da8be7f21743f69908092469aa78109b14416bda9bdb004b3114bf30be2e8a2397456736f4d45e6468c13457178276fa303ae8c70f0edbe48d4335c5c39707c17da8f2253c2393114ed5c104639b1a6e46ae5cccf01cb9c1ef88a2eae9259e816ce9be1167d831 0 7 0x4c02c0446004022b00000b58010122800004540040226805011 1 6 ∧
    K [278,432,540] (290 :: 554 :: 16 :: 168 :: 752 :: 274 :: 308 :: X0) 240 241 0xd029618834ea11fea4c0bb27632e0bd90f59bc02a58c7ca08c0ae61290ae0f159a2c9e36b0e6289843eb73f19c230b4a6a7523f69b8fe1ced129043442135944c310f5c9bec29eee577ddc5f2e48de89629c97c0897196c4ab1969a60867c9146b62dad8f49faf21fa6dd48cec03a990e7070882f8c2ff966e666a60c237555079e16d5331c14f03c68e978381545b9473dfa7779034500f3278937656833453ffa35fb1ef005036d955aa29969404d72f06ed92fa5bc2675dcc06e76efe2c8e2d2c53e0fe1ef0884e11767576db65212c008afff5f5289e35cf3d28d7a398454c3fd5c3f37b944d0732d2f9269a45a0abe84a249037aba1fb93812b3d0807972f4df44247547294db595197934dec8d1a9b9d355c375336a2c889d0ed19a188988b3895210d 1 4 0x5800011ac0081a7b00a08aa016007 2 0x46045000022 ∧
    K [2,432,540] (278 :: 554 :: 16 :: 168 :: 752 :: 274 :: 308 :: X0) 144 145 0x49b149afc061698f6b5c3369386b31f95decddae7e1929488016707b9a3143a825d9711229557f26609420ce6b9dc8f1513fa458cc9560c211684697fcfafdc559c49d6154fc97acd5e79e5423b77a569cec6841d38d4fff3905ab3fa2c79d1c13e6e3b2f1bc047b4233e93063291c4bc2eef58344d67885005a4b075cf2df9c5df191593790a69da926e2999db45f88dd8e784332c307f408addac478546c0d44771b9d4cf76d4b583bba1acaaadc743e081b6b8401d5374edf72e9151e061e94e9c9d4be709be8381b14b6e04d3ae04d3dade3f6b5630ff4c497812d856225137ee01dc3195a2f96f589e2cfd59ad40e8a3cb99aa749b3c91bbb9c7db7135e746d70aadbe547ac03d04d1a5e115302588d3bfb29008b44e40b83f2c079f30ba28399ff89c0aca820fba010 1 5 0x3078002181a002b000401783f2121c1f8090 1 0x400f ∧
    K [432,540] (2 :: 278 :: 554 :: 16 :: 168 :: 752 :: 274 :: 308 :: X0) 22 23 0x32dac61dd0515f2fa13e56f293503e9bae9e51673c4c913a120be1dc6185760b50272d7e5b418752be1de79cacb93833612f141fc1faecf7beb3b4ecc7196670f2bc5617b5203338b90bd94643fc999965e3b8b38d332f1b20a44b63d42c7b4669bb860480d06dcb7c4a6b7b42bdbe40a640a41fe9b7b4ded8a7d435c4a8a14e4edd33bc66085935bf96a39bb50b3beee2f2774b2c4560ed099a48604e1534bac72723dce918628e328b4c0cfdea0462a2fcf1240f637dd52c674d1db3583ab9fece28e6a1f710dab23cd0eb9f0c923bb02b494 1 0 0 0 0 ∧
    K [172,306,754,296,540] (432 :: 308 :: X0) 360 361 0x1b6c2fba4d9b5ae6a38733aa0644ef395f38525c49b4e3e626767dcf7db0c632442255a0a52cd089d260ce53da1cbdd9b7ef72a53a8bd2f718fb624b71e862d9d0f72d9b2f46bf936b5f2cbdc5ed5351bd5a215ef378c3158140eeb37b9b6a1d2972638d8791c8e0984d5b3f4f27be0cff29f26b8b9f69b4d08128563cd6d92b1f058dd8b1a0ce7dbb1323b637a31c75cd84161720ed1fbbc3aa5845c81846a990061b267a82e550f603c4cfb5d0d2304e8aa438a0dc65415ded98fb4c0c3e22a839709978eaaaa0450d6488f11107730ff3be0cac878294e1d3854f9fc3584075f8bdb4ac5d9ec2757b59e61d41c115d599d94645e8fcdfb8337e23784af068ddf4e8928027ce8a3bc99606291e047018f1df216455e8438a50b488f3935a5dceb3322a9fa38cb41601eb401d69f08aa07bbfff250fa21a75d9d6d870c8f937be899f772bbe956ced0fb0e887561b8f5257059c6cd5c6cb9450ece1b73affa05 0 22 0x180360515007076c8018598800c018201202e108903fd80000ea400c0e7c0e20598001042681201b2000c0f22002061300304e000183b4c00815e6018005702403a08000300808803200fa2d10052168 3 0x90390390c602b004 ∧
    K [306,754,296,540] (172 :: 432 :: 308 :: X0) 1000 1001 0x3ed5776b9f8456e59ed51ce0ff8567615498a9c0faf08bde0ffc5efb6c4504175c169dd2bba3267045f2ad18692ce505dae7cf7d0f00c1a467921788d0edcb0ec43a7608810b2e38cce18992fefe20f4f1dc0b0b3e41225d5d3f2f6bee9ec0757fcca1ab6f338c6f51e6bcc2b44892f4cce5d5d6073c6d6de0d2b6bf21887c8ae554d34d6c8e271fe2f3e73d6887b6c8b15324d341aacec74583cc572ef49fd3a7cbfe31022dae3472ba7959564f70b5b8f90a30d60db6d4a1f4e306266ea3393ac51b9914dcd4fcc3e3abde24d250851ca1c8c76f32bed0ac1e2fe68501e54c1b8efe6fde398f34609375a558a39cd2f11e9a08bf6a810a6a1d4db7a262a4daf02c1cf14a67f58b03bc7a9ae100e90a03937cb1e0e18e6173426c4066e3b6d3a37b66f4633d1308dcb1f13db154c18f56f9566d723993ca496fb7fa3e53b9716dba9537c70289dde75b08d9c67c37c213d72a7cd5569eceafb34710ac2ab68b427e4c03991d34f706ab60b23f44304e53856d70e7 0 11 0x3800030b20065b5b000106f00d875c80001bd216435b100009f681209fc000402200fa7d100523e8 6 0x91930260eb00c11e01d06f0520a403923b) ∧
  (K [298,754,296,540] (306 :: 432 :: 308 :: X0) 720 721 0x20b7c9b703788f3a02087828a057cf8fe8b1d8eaddb2fb58a99ab5472eb341a280d8a43cdf01a61f13b114e8277920f0c4590dd828223652b72cc3dd6ca7e628a2ad72855c4f736ccf850aaf7e5fdd3ce499bbe55f8b51553c178dc79b4f830859a496a639806343746a5949b0334216699b6143f396df9df6a58fbb803b8faaff54b23cf28691809b15246336ac86e15c7ba8bdc5e5e430c42f9e4fff973242c4117b4416e02af1c7525234c494e490cd5ff8f066c5530af2c41954a7da7d3baf9947162f34bff649b836c2c90e5052c7a8edf7496d951b9e67257ae07d22c7ce7fc9ab72449b5da5262083d80aeba0c0a7841c4cec894d9e4ade1e655a6fe6d5d7b0e42763e4c029406be6d22346e5216f7a61a05544e60bdc5a4c924a57a6443815f9afe9ce56517361878f72b25d97e6593c4632fffc44fba5e6d84d9e57b5c08089b8f4eac7b721c0cf9c39c541e2a53c0f424c2a40fd0da469752a2e4476a145e6109a20080004d3c7e753d128d56828c4b5484076e0fcdd57a26c83f122efde357fbc6ffa0f922f6caad8df6d931ebffa1 0 20 0xc80600e9045c01e403603a60000e9080480b34000215c018040e00905b6812098c4004089c004045c84b0462814007140240bbc00202200030b370018061406c088404403ba00f16e 2 0x2707f00017c ∧
    K [754,296,540] (298 :: 306 :: 432 :: 308 :: X0) 360 361 0xbc74e9c59d4bf3537112ac86b848f4e9011c116ea60dc362e54e06c964b89fa124115e1abb12d0462ed24d7babcc7399aafb3f81cd1d0494addb7f7515b50f1ac5fad2fbb6d7012d1c324918fde1fda3a77b5c1f979740b3df844f5cc2004612c0009f4fb9c2fa318716fcc102098b854c2f4e23498504e63736301411d33cd53cf256b5d44954a4e4ba1611f9ec2f32fb62bf9be22ef87ea382f1f21ee3c05f84ac5a7678d41d14343324577e221c5bf5b43f8988f783fd85bbd5a419322e1824d72789ec821113df9e245af54dfe2d91d6e37f94ff9a7769f41a147940295592c8b7fd203337a4b8bac04a9b5e7b8ef1f12d63aa7e90dbb6420a245c75490ed2f925e52e83368405f5927094b5c89f5393a664c2b9d0a9d70ffa38079ec1f0efd6db682d183d9a57549b7ba811ee6d5aa20799bdbb6146e4cec9c6eb4208d26c6ef26b9c5f01736dd30006aaa739e93b8f0ce0cae44bf467349e86215eb0a172f78a3f373b 4 9 0x1900c034803401f04224087c03608290030a4f0388098806c04e6018027884b00d 5 0x9155014034053021027121000013 ∧
    K [158,306,0,296,540] (754 :: 432 :: 308 :: X0) 6 7 0x74961fe5749b6043406a0028a19e30395e46ab360cb21ce8a1c0a335f48f03a3dfe28a8e656fc2e3c2a074708cbe9a31d7d9f519267b5f2dccbe4ed25d2d3cb0a510e50f2c46c8d834723f25910bba0d4190af8048fed83ef2a12a350342e81fe34a28bfa2299b93f67ffe9b737caba2504772cb9b899709f8175f47f9a546df07cf463367186593a2370a293f73644d957c8a6 0 13 0x500d003400680140004008030e00c018600600c28036c610018030600c018200600c08030060001a00a400db17f006 0 0 ∧
    K [306,0,296,540] (158 :: 754 :: 432 :: 308 :: X0) 720 721 0x24cc418e4c7c0a4259f68ec493d51cdb6e1c3f183b5601d07f12fba0e585a36c0e246492670bc8a0f05c520a8daef137e9cc097247f94cc61de2189a1fac9c342a45128a76009b9446b1d0f06e15b79f381b90cf9ef808e1748efd95154d622d3b15ec10af9358e08641e3062aa6ef85090964c98c9fb99b471e7858e22bb073ad20e40782939d7f625964ca4a0f0176f3189150c4c8470d02c124e44d610ea5b7c43813d3914f2c2e141fddc2c109677203af07f29fbc0846b06f532d966065eeebd2a77b37c7b0132223c83d410b8b2204ec30cf470539845267f6d9c54f766c762afcf4831015da904b7119d3e457af98bd54410f586c21d4686d736fd3ee83ec4e8c0107c0cb4ede09d3c9dc69185a751e9825b9f67e1a8fd13da05e7647790b9201028e31a75396a172f998abc2eef232415a5cbbd4e75242ff73066abad32b6ea3b5fcfb1924313d31b8cb352b4780f6e6bf0ed86cecd15040a22693cf08354e889392954811119f6d0f34cf75990752a1fa401de0437dec8fe4c8b7548edd108fd0 0 15 0x2403009ab00a1ce6000026700001fe400c0f5a00004de07108e480988d64000418c01204d00010a29801052d003c13600fa5a100522d0 8 0x1400e05303200c12e01d1060bf16400301f0be1d00bd08e ∧
    K [274,174,0,296,540] (306 :: 754 :: 432 :: 308 :: X0) 26 27 0x29b83287957b9cc941b81b0b259e51cf95fdca1a098b7d6327a13a311d040d035c49012272072c3e2831ea41110e06af662550f2008cebe9e495714f2d6c5ca4a7c7513f016bec13b71282924b275cdddee6c8dd6be815e9b92a4077581c3ce61578471fdc477548c7ee891d20a3027627c9a28e02cc039a143ce95320ff15d25fe280cead7cc87ebdb18c9370b2a6061893837c1acfa7721b357041afacecc5150351ca23e514dd7dcf4ff08980ae1c3a79c4f113a09e6dd65581fdfbad26029f651e7d76dc0f93b6362b1fd62d5b911af618eb84f3e736599bec119595e118ecb360515fa 0 5 0x900200560070030800001d2000007e00700e 1 0x4013 ∧
    K [174,0,296,540] (274 :: 306 :: 754 :: 432 :: 308 :: X0) 2000 2001 0x2d269d4028c24c91bb8bd3a565b47c83d85c3cb6ec82c7b12975264bde257e00a41f7e5fc719142680790c55d1330a4bcaf639d521971eac4aa003c88aa60d22cb652ef454ba62b8e304e1a447941eb22abf2a48edf8858c5f13105975556209e8349f5ab39b9c1237fe543a2123759e4c89454e6c5434db006a5e31d65a4a8042b82fdbb2a9d98d7fe1712c0187e80469d948c9d199e77fe292283c93d15f52f43730dcd403b0d483c57622843a38e1533bc054d2de1f648fba68023902147ca5eb87cd948c2ce5888bfebecf133ea83010a421c3b9a5aad477905b6907fd5f129bfa244d4228092d335d77c1b2a0e78ea81a7696d433eb791d1f1ecadeca27441a77bb7f3540c1bd7f5f8e14ba61c20e97bc11eb27865fbacae2e39d3fd9e661c4b71a3e5d40710409a9a0399d1a290f8e82bb6be8ea8f107d75be71bcd5f9afa00b3e44b82157d6b4e872d5b0f961e26230a7e04959c93d4d357cae3338c05148528e77daf017f9e4ed0f64ee47622d66214b213c8dd6851405331720e70d1017a2bd392e876aaedf377bc2493404e6e75ba9127e4d0 0 9 0xa00214d3000029b400000f610843bb00c0a5a0080da8800015360200a81000177 5 0x11ef01405100c0a400455f00021d ∧
    K [0,296,540] (174 :: 306 :: 754 :: 432 :: 308 :: X0) 2000 2001 0x3ca5a4ba77bbbc6f45ad403bc83dbe959ee471592003e41411304e5748c4b56943b400641f00012d272350329986efc73c18ade7cd4d5f834c89eec49c07fedf6a969e7fec7faf346c6eab8bb2c87b6c484b67254dfd42d06757c456fa5a22c2757a51e4ff710469074660d18404cd356b93a0ff93338c1d0f7cef44b1480ba1dadfddf8c28e3e43aa0dde72f13316fe5da4cfae1e264fd17a925402857b9e2bae3a72557cc6d4ce0115795f4e0ccb994da4e777f6410e1cb8dd9959cb01e2c5bf989d990a60c348cc204de23fe2b50e7ebe5d7e63282d65af79c15c8551824727d28a42b9ee73d5b017ef79051bf840cfcb919879b7a6770197c5fd3c2169f7b8d6d2c2d38aa2ef4f29cbb7199f86776500d8b4dc055531695a1f1bd6b6783022cf239a987f9e07477aee5296ad85f6e3a6c8caf57b0c0885467b9a295462f201845f427d2f228c897d6ac56d3498a5ecb2889ac49228fb41d4f448db6bd0a24aa6fd3d76447398d20fd8c96b0e12a46058eea9a51a22f26a1044737cfbc148c3e73dba7c054bf2266b958159359c54cef256185f9aefae08b7334b4fb82c94d009899b9cc5cf7e4d0 0 12 0x811003c803004da000027800c013d8f786460004025c004034d002013f000803d402005c0006012400c002 3 0xe0130054bd0022cd ∧
    K [342,320,296,540] (0 :: 754 :: 432 :: 308 :: X0) 480 481 0xf2dda3f44f8e8b49e0842a05dfdeccaeb037a6d6d0b33b03f3419186d7d428eac8598e6af969c3ca3845000e0fd3e4dee623400bc68f4578804d736bee101807441d01064f83f4d1973fc62c543cd58f153ade0172dbbc5b23108460f362fa2a2d9607ba16a55327eadb43f62bf1def5f5b2abfe739b0888c6164522451acb5dabefc19765693cf0fb1c1f7960a6c36c39cee5c0229693494b6a7ebd248a2a21395ef55d3d912cd6c7b087789847790b0ee1a31dbe1ddd5707f68d601f96deef5989507d5158c7e67f564297114cabf569e69c6d87347e79765082351a90d7c3ed78599f05d04812f0fc37b40dd28c6c97a31fe7c011e548347917541090277f2de2a1d2423753209a650031c8a89d75d48ae28e9ddc6c4771db6db62ad653ee4a0fb886d5aefc144188070a228adda9511d9d7dc4dc1c6e279337867e98d0a74f517a121852f9f732d3c517dfc5858d53bbbff408c98d7ba0412b096e3fba93bdfd76481efff08f56c02492667108186f71c232149884f0ef 6 11 0x48040176a0ce009900301a9800044681f8007c0e200fa0000888000847b002014260040b0100001e 5 0x4101001403f00c0b00390af02b065 ∧
    K [671,320,296,540] (342 :: 0 :: 754 :: 432 :: 308 :: X0) 18 19 0x1398fc0ef650a0b331ce63e67b6cd93552dd936c3b24d4503c0e5db8c39d618b1d24e99c34cbc2347683d38e70a94ddf1f7594489c55251ab32e23e15d434f4297c285368b2e0f04011d09445e2cf8cc7fc53f8aafafde9af3e43f74678cb8d79bc05d2882ed3ec71d22f90a765783f9fbb539e4fcf35a305713ef00efe669311b837077031c45c2cdba9784c4d74ee94282783483abc77b5e12bd21b20903c41c13a33811b4a456d4a04e8b9cc0420d908b35595d728d911e844e0e3e2899ef48abc4d81753a5ad798d0dc83d24f8135a538e61430729afca7e403e30ec7aee6be7b139ab2fe 6 5 0x1202200400018010422401200020102001004 6 0x2e00204100600e00201400800c008027006 ∧
    K [320,296,540] (671 :: 342 :: 0 :: 754 :: 432 :: 308 :: X0) 144 145 0x11e95c8fb6853249d0d88b8ca60bdc412e459bfd4f8ab4825122645c3de1d4958174a3eb6202cb951945e80a7849d7da4a84d7a86242eef92dd563ebccf97cb2552c69da98b9650fa986f2c8faa263d7107ee983e28a36fd34e91a376af9a89cec80f15c19cd2ea5fb0b1fa168338da64983ed56504c38aa47384788a0e3c98d762a48eb08020fc01d94c14cc38e4b68caa74659bd98430db30a7112bc2469f72abd49ff7193cb5f73440dff90d1b8220fe36013399bac98201ab0ad9d0b45404829565e3c215475af823a6268ba867efe878c3f9c98bfb16f1b1fc397dddb277a8646195c70a5966aa4e733b2bfec45ebdfc0076f022b2fd11511ea4bf6c85769152b7a6071e2e7558fe1fbfdd9cd8b3788389b156ad19eec08b81c066e 6 1 0x10001037 0 0 ∧
    K [444,296,540] (320 :: 0 :: 754 :: 432 :: 308 :: X0) 21 22 0x1763883ad9569bdc42bbf65fe149e70b924125f18e2cc6d44497abf76b95238a7134fbb5a69c84c5e54d82d50376dc565d30d7700210c977a6f6ae30c1949f1ee6eacfc5d5080cb299a17ff3a662d0fb3aabb5704fc62d52b71c1854aaf0fe71952b31229bc6ae9fa628adf1ad6e5913f3ea78a341093bc009c35e0356d60ea55b370a48a0843556b3bc6db644effdd951637e3f197487c22bbec24e2bb19daf06176b14aa3eb70d73c1060fa4d6d3c0e218aca4ca55ec0fc0bd8e7cd69419d01a97a6dbf0561e59e4dacd4a03f6730aaeae95ed282a49551f03b8a907fc7972 6 7 0x8008004200000c58040054800001a400c014b00a006d00e002 9 0x10080260020bc0010bb005059002014007003003005005002008 ∧
    K [296,540] (444 :: 320 :: 0 :: 754 :: 432 :: 308 :: X0) 480 481 0x74e2d2512b1d5305603a0a8e700e3e74830089bbc8e6f94de3c563de9b756dfe6de01fb25fd74a6f850ce146d3ed74a65f3715e56d7a62c1dd288c5d766f9139075c0f6330a615a1714387a04e0b7c7c5a828ca339f67983421c5816df47a1d2f3ee207b2d1a85f18d1fcea4a908e13eb463b5cc7c3a93a59dbcfabb48e3b7d514ddee24d67edb0875d51c77d12ffb8a318d3d7cdf83ac83a2dc91a0aeb8504fde39a24c9847798f8610d8f5f6c3c525b6119393586bec3d3c7abbad24fb91fc3d09a141fbf5a955bbdaad7eae3d9f07b24cc43cfdd1125a1e95f4ad58b04ca20e8a1b5a71944bd376fe15a94d768e17d7771bb9b1c9876065f78c029a00a06a82b13da54e5b4d71ad3ff9a255cde6132d607996734918ee43ab3b537b29a4cef6d15aff2c1eaf39ebf35cac108026fa13048b27d0aa4b698a0c6e1d8ccd9e0f47041f7ec1378ae4884e4449e392d7662f18e20ee76126e9bb7b8bbe3de3896bf9c60716904dc21365f07962532356877bb6d52da70b 6 7 0x56010029c01a029008300a800080a0c67802bc0e208de00100e 4 0x2600602e022005032002125) ∧
  (K [346,312,754,540] (296 :: 432 :: 308 :: X0) 1000 1001 0x5a1cefa6ecf5d9b0d5162fc26f52077cbcbd3aab804e2df99f10e1b451e34b6df046f24f5eb93ba7d807fc348f35a7f4cc614d4c5c790cea0fa859b9476ef66ea3ff220be5203e5a2a072da91ffa70e5378c73071c919cdc0cd40bee8a696763851084da29eb07886f29725e7a97963a0acfc3394f0b9b6948e399f9b4f4313d46dd6846cc02552674142f18613d1acc4e87e91afc494470361af1f37f54ee777209987e041e5f958eefd267861ce92789cb46a805f86ef8742a627ef125975593af3d0b1f31f7dba72ebd2cef58c5286f8ca5aca44a8a370466edd787569d8ab10eaaf75da532fc6df7148cf9661b530a817b07034df029ff8c1527fe697efaeebe1eaa87f436a3db03a97ef4e6718328717f94f4fa7ec2e7a6893fdb6222803582a370c568db83d5851c8581b537467f2124b0a491415ab008f6f07df338ff856bcee510f52ef024b6959046eb19f39b64818879338dcd9a8be0f163456c3a6018a79c63b8c1d00d9023dac4361a5b385a622e2e36dc71ca4e3e019c86cf96df2558e303e8b2b1057b75eed15386b 0 21 0x204c03bc83402e382341eac124062204805f70060a7740084166086194800309400248574601039aa006129e8051f1682401e3000468e60ac7d130a43e8982a9f458150fa260c07d000323e8 2 0x1e100047094 ∧
    K [158,312,754,540] (346 :: 296 :: 432 :: 308 :: X0) 360 361 0x64510fa5910aa5a6e0ea6e7b2eeb5989cc43782d57f8e1a06253b7295730c32d5f34050ac4b24367e6b6e9ef68e0b7473f08a424b76f2ad1eaa4cad1299456a16aafbd1ad59d15c6cb1c80176a48b355ba48856007481f73862c8ab87a6c388f990b676be40f14b3918398884b8cd754efaf3db598e3bb8051a290d4dbf5c5296101994d3ab55d63ab54b4448fb8858168239101b8062b25d7008a9fb2f3039942459571d89a269d72c843773a85a6f306bd223f512279593255a41d9ad215513147c69dca51f24ee104daca891de247690808279ca6ac3981de73e4c1738b7f02b29bd2674720ca61e24b68f371fb555d0613d157838dd80dc15ebfb8e62676650c0c2a7bb8653f4250762b7149c7e3e2abe5241c478088d4ad0647510736a9e0b664a8090b075f466c6fe135c1c65da22a7a557aa1dc791307dd398efe2c1a3efd509db514e77c6e9310d75101a40ef1386b86f9327b7933f62af252496f2a5dd7 1 20 0x600d805200301c52006088400e02b90008186000402a608607f100100af402868100900d66018014100000a48000267801c01660ac2d130a4168982a8b4581505a260c02d00032168 2 0xef021009045 ∧
    K [312,754,540] (158 :: 346 :: 296 :: 432 :: 308 :: X0) 17 18 0x12bc537b2e078df1b2c9e2fbb02f28852b5922da95d3a4aff6d170a80c5254a998881cbf437cabf266c9cad3fe92e554282f60fe29656a6defbc2ba70553c644c16f6abdec32cd15cffa3a953a1358df20d527ba4b233b1a639c18575311238a1da1c9b9f2cc27d9d4991c2a781624665650df1b09daba5cfb7a7ca92cf9240da9d14a83c313beabf0ce3020f1dd2e806c1815226ad4e3512e692f4be3e0a53f99f2b5a55f701b3d1b95a0314ce04a3a95606284d660c6f898cbd54fa0016b3a2d0e9d837d 1 10 0x320d000b900300390000017a01402660ac02330550119852008d815004660c00220032011 0 0 ∧
    K [306,346,754,540] (312 :: 296 :: 432 :: 308 :: X0) 240 241 0x10853c7788b572f4ea9508c56861d6e93b308ba08b069f173d90bb596cd494fbcd278af92bb920923e0cb1f9aac218dbd7321d16d44389a9398851049031396c6d8fb5c2a603b980b227e43ac7699704309d583a86609e704fbbeacb9b4cd49bc4e9e2fdebb0b0c6fd707f08a9563d307fcc76d64f2fe21b2a6b1bf5e69dd556ee2360a42a991d0dd4c53cfeb15c78569a615e7a76ac0c9e3f1617f9c94d43d4d5a0f9e16fdfd48401aaa65baf7e69db403578c095744a19e7b16a62469b08699eaf4d0c2eb041293d3367e0e822fd91687275e8e3b2adb10f48b86745a5433115b7fd6bb35638bdb9c275f8ccb9bc5c0fd144b55700f4ce416a3cae03da54f77d5703a29fe70439c8a275345783a8222a40ccf4cb6b88658d5b1f69f1f7eb8d6e6d5b8bc07b3ae88720d5919d32b32d4028e9730b973ada62409e6f556a860fbaf588014a4f963508d97945848cad2facb76db622 0 18 0x1900800390030aa700600e6006c0b76000055e01b0526812014581a0011000606d180402dd016000c0004073804401800030761c14800840000b600fa1e100520f0 4 0x6204304700a01006e02b02d ∧
    K [346,754,540] (306 :: 312 :: 296 :: 432 :: 308 :: X0) 480 481 0x26aac92384e49e70e83730851b656ff3eab94552332505bd55a03082fdaa047d2e96e25f50fa29627148a937a7f0ccf2c99cace58efd0f50db051cbeb377be859359aa8881740c43c93d92721a3caaea26dcbad6c1312c65f9de96448d24b9b83798578b5907baf96450ef79245a219a7028dcf34816ddebcd550eb408942bdf0a2f77f812986d5d7ad42cc28289d3f1c8246d09028ddd1c82acf48165382a442f70b974dd42fa5b5ce0d3b032270d52b0d2c02d177a4edee8fe6ca7cb9c31921c9c6ee5f6e59be81cd490f22c21720f8e5e223218cebb4e5bcc1fcd564439d94a777afbbb95b1a10f5de046b07ba4a58505360c217069582a3cca7e63f4e6cdde6626cf19d6b5011701355fc70503620381d5feb8e406a2557184964c980cf60ac48c8c24c9e4a9998c588e26722fac5d9bbc623aeddb9baa8aac89aa05396d95b8acc0cd8adfddac52b17e3c64a710ffc60556ae2a4c6ebe778b1c7a2f67e0ca0b7e45afda6fff61559ab5b562b2ea90bd6c 0 13 0xc804094a833813401a0184201204ce00c0a0f00d81fb409009d000610a0049019100d8164601021d006803600030a0 4 0x6209e0470a00f90070000a0 ∧
    K [164,754,540] (346 :: 312 :: 296 :: 432 :: 308 :: X0) 2000 2001 0xe6a8bdc86c42fb688f876e91e6789ca3fcea1da72d76cf8899b4a75d85f83d73a541520935976e7bd8cace38b20f946a7181fc9e0521d75b0a87f24fa75e5ceaf172ce266287cfeb97b7850b3c6fa318bccf06e6633d7eae1c13767e8267dfd2faf550f4c2c3c4fb0f5541b842d35a40d26a183ecf6463076a64b4ab228a85848f1420b6c33ee7f1ceab42ccc0bec82bdc72141fda561b7d3861025b9bd96d794093ffd56ef447dd41e1aa013b005861d5aa564128f3e71577654afc1924ec5e82bcc1d8b52e1fdac51f2b7c264003a3f069778ccdf45533e1d06b6f1f9be8eaaf9bca5dc914fd668c0dba454aeeb37ec3a3862a99aa95bd4f7b787a075c4fb8501e5112f3b853ba3fefbdad9fce6dcf52e20f2ccb24fae471430315f7fb3b3f96910dab2aad30bc28f1d2673c69643727a0b5585456f008c679854c0b8b847277466af8e6635ab3c89280fead62a5c5c2bfb999bdc9710123091e9ea0274ae888574355db9fe98b7b537f7a7fa8033d75d12615baee600bddbee24e86816bfebd9c33b96b1927e45272d153ae236e7533b8e6fde9652a9775360aa37b0953e7f 0 20 0xa012042a0030625c0000ab9003137284909c000b004f0036209200000a70140031003827f0002114d02407a00248a38806c1c8c02201b000113864028760000c671401c26bb0220c6 6 0x927501e24d01d28905208201019c000634 ∧
    K [442,260,754,540] (164 :: 346 :: 312 :: 296 :: 432 :: 308 :: X0) 480 481 0x7a1e89cc6bba5a2cdb0cff23fcfafe8893319aac60ac5870da30d29e4e6b1cf22f184fcf29622639ac9dbb45b136854c807dcfa09dd3a8b5132b849dcb9afdcb57799218b399a6e0338e4f77b2b4b5b678bbe9d0fb8c62099dcd31911429c6a7b7684974b3a13b5e84675a7f7df25bc1ccaa25778f3922f162a4ca1c4b8f177b8c5638756ace1113425fb4279c90cbd74d2de414f868b751660b7a7dd2d57f0297f86575b2619f3b345e10ee611caf19f888065b9cc6b29aac8c35709c525dcc99efad0c9ab7561ca1fbf19b2bf330e716e1cec691c3ac7609a4cb31057870fc1990b29e0f64cf64b927418f3050f5a4d12f26ef1cf089b6371e184a530c8bdf2298925677b700e09f6d001afac46c9c633811efc67a847e369a0dfac86a96a064e52a75d82d5b87a3246e8565fe7b1b90aece75a1ab30852777baade79d545eb35ba50c0dc067da5cdea21fd01a2a1ff9fb6f4d2943c7aada158abddd36425639b010033fa36b547d3bcf5e05bc105659 0 19 0x4c00c165803601b900c01ee80380b3201012c600203dd80501e400600a6400c110005004120000635c020142400c0d8801c091000101f00018474c0081d0200005c3805026 5 0x909306f02700e04d01008e00005d ∧
    K [260,754,540] (442 :: 164 :: 346 :: 312 :: 296 :: 432 :: 308 :: X0) 7 8 0x109a9693051dc23c3870e928817da411f039c7a90e1c3870a68c812444f050237c8218e588a0225b8728fc3970e99f870e1c3870e1c079444432132ec90c22304a4742c08e360c499b1e48bd32b948c028c60a02044813c4410111ec9961e7c18c14985cf0e03f8706a74b90a84484026c5026248ab948844a70e348891e3c583044812a08a3d0a164595b120908203eb7870e1c4b70e180870e9c3870e1c3870f887870c7c7a71e3c7d9b810c82 0 8 0xc806000d601000d90080034805001c801801e400000500680020003001 2 0x10001000005 ∧
    K [754,540] (260 :: 164 :: 346 :: 312 :: 296 :: 432 :: 308 :: X0) 720 721 0x342287a138575817b30e165f0a739c83904d9b358ac878fa55fdcf6edf4337af49ba52131b482087f9ec7e4b0a2818589acb0e6e0edeb880a2d0b9c30c46eb96cabe3d4c1a6a458dc04bc053f0de6249bdca94b58a0d7c8d3b9a9ff5fe69cd8681e5238b4b92eeedfd22445915888e53bb612e189c6768c6dfa4d1cf2632df2d8a6f7022a6ab1165474829fd44076f11233543ce39f89b2e6aaf57879992d9312df26d3669db2799814d60140551d3a8556782e6d2634056c2779c20bf931f33d36c53fc120d70f3886a3f2d6df467e31b48bae77964280492316ac187d7d2a20efcfdd640df6e3ca60f2589645f8ffd36bb45c2eb76c69836324b42213095db40b37ddb646ea9a44d60ee2a88fe29cac8238ac0539dca8e2160d4a929958bbd60815fd5a8f0e370b2c1a450d06b73085cbd08a5cb0eb390c729fb806652609f530a9390e81c5b72bda38be2198e440e1bb0f7ea446293f1508df43e9a981d033c45319088d20c93bd28716ac5b6995a38a93a824ff1436b7ffa597a9394 0 17 0x13003005600d800d601403d9008028580400bc805801c02800096026013801b0019000005a400c0260002006c80529f401a0048000c02c400000c900000b 7 0x11c300900304201401e01a01000c0001da02a081 ∧
    K [154,262,174,16,310,540] (754 :: 296 :: 432 :: 308 :: X0) 1000 1001 0x674a33142373ea698c45a756fc88a82e86a5829f8b18a5e69299d3d5ed0236e3d4a4be993186a64a6e022e552d95e3ab28dedf3f112380d948aab001b6d518354e973ae14344316accdb9da257e6dfd605cb213e8547c417f505cfb108146f9a2da48ed0f83d3ab65c5f80ba9296ee64d478167d469be7905b573cf8e434c6dc013f53b7d11e9f539f9ad642720479ada4b8bf7e103147b15dfd633da59e5a072dc1aa00e2ee35a875a93dbe33c192329a231373db449cf99d88321e8a9c8c3ca38a3469c7617e15cd0d34cd2a8f9d9b0d60e864ec126a243c604889c1c1da9c7f6bef1d5edcce03a05fc255097a5fc7d42ded4b6e930acbe8e177cf43d29b117038dde86bed141c7bbe14b12332b8c0942dbae39c33adb4c316e014fe8cad65c00a25426193f7df543c7c0a920151167b0531d5ab46cbb0fc0880b76e86a1de9d47d8b39ce896c1a9989a3adadfb6f653eeb10305cddc7f079eb86b7b82794fad6ec601e5dd21c586331881a8a223a2c85054833871d50b08326c722af8cb291894710ebc 0 16 0x40000950c08003e6000057b0000fff035009a400c4aa000225540100bb2c028e93405804d80020489000089b40208320260fa240dc7d120773e8 4 0x10bb11c03f003126000024 ∧
    K [262,174,16,310,540] (154 :: 754 :: 296 :: 432 :: 308 :: X0) 480 481 0xfd496726efb16453fdfe1172440fd109893ca0c5bfe5ec33a232b060c5a3845653bb81eccf5a4b43d4bff1c697a890ea311a8d753ea6cb04fe33e29e10b4ec1d72cfcb4e42023c076ecb795228e2be59012a91137964fa801b790d37c9e376da8cf8a5dba7680991fe0bc0de6e77575cd6079095cab85e6448f621221b8e75ec7c9977e9be4ea571e7378638374cde8fdd5eaaedf7cde93c57a0ddef0b23128d4bf7ccd36590bf149dd8c11d4eecd5c1d68d179832d4ea1b611c48f5c23b8eb4ac197bcb4ce36d4fe491d0bdf320f8eda86207262355487a48bd687f3f8f1a35ce46aa256609487ff80bac534bfce5fc48d50820fb956b64108a00bfc1b5a30da9e3885154cc0f60677975d053b2dc0705ec2bcc32b9a02186894f733d11e964db3d448aa37fc0c9b853f33dd8171e20566db7eb5468488ee7587199bff2951b3ca2220415eea5b2bdfd3012d4b90308edb9bfcf 0 15 0x2403005ec000065200c03f480184fc8004013a01a0ad401006c08000271400415920000a5680405790488f0481b878101303c120771e0 5 0x104212c03201106202d01a00a0a4 ∧
    K [178,174,16,310,540] (262 :: 754 :: 296 :: 432 :: 308 :: X0) 144 145 0xeac6136929c903ec716859ddf2dd3defe88eb99afa10e7bfd1099b1138ebbe7dc5c1778d0f0e950ad8e4bcb34575ffc9bf115ba8bc8e65fdf227f14e7d9e1ab2c11bbb46ff06dd4c1c5402d4c58ce5cbe2062b886458389cf6ddcc7a8d271164c3565505e0bd8314dc93731e424727b13629c74b764dd0b44a211295adf2d2e0a47626797391caf86191fb5d1948ad0817a008a55bf1df7734835647808079f87115aff409b1a3f07c6c7aea25d563a357389701fd320b56d679637099ab2d4463a4255c1fbb24650c06810e0f5b84ae8cf6118615725d56d57561e39f76c540a79becdb673e16242b9f5c396f22da41d689a2f8f0d6e2342f9ef1c803379509d27fbd9455c252b9d83ff83d9adffafcfe89684d5519bf0b81636d022d26 0 16 0x4000000cc02c0084012006c06a002b8040024c000009d00a106b0000059004000ac00800d8484120e0320909019048202602418482120c240090 0 0) ∧
  (K [174,16,310,540] (178 :: 262 :: 754 :: 296 :: 432 :: 308 :: X0) 10 11 0xb951c127ebe8cec98d8e21a7f35d8d01ae4d8b7a02872bf138daa9ba51dfaecfd69bcdecf8151b06508bd66bd998201438435723784436a539fbd8d12bb8622ffbf56972009e587c8143681d61351ca6a91533d619310ff6debf32768f6157712466da9994b2de5c18504e98456182f6f546bd3e5f1fc6c5bbfc680975d56e00afd2eeea3ce42d15b5df205b7c755e5bc36998444a2100483b8e4c83f87db376c8d641a5874c42941ece9589425e0677e79c8d7 0 3 0xc08000a8020004809800a 0 0 ∧
    K [356,16,310,540] (174 :: 754 :: 296 :: 432 :: 308 :: X0) 2000 2001 0xb06fc36ec07dc33eab23d7c3ee260744ef160ee9890b3d68ad45aa1567db807cb6195d4f36f1b4c791815912be28c313bbb3b82a36cdf5178b7561f253bc0f37fd257899bd86ad53efa4c259911941d2717a7c309fa7859cc560df690e0d49fc2633b8590c8fe1fbd24c74a918f30b2eccd0f6b2283813d8eae1233d42616e9cc330a9b327a1a9a3f1902f48a9ac90e3c4e8fb6c83b51a7737f824cf15fdc80b3791f4dc841f925ce4713e40c9447a75156138179399563bddac7df08ddc740ffb5b014264077f479f1354bcf9db104b203a63e728fab3370abebc20ce5104015b01dc52a3754fbbd0fa9c1325420471fe75054c513de05fde5e80994d5d8beb5c82652140015e68fd04620720a2c56fb25368645ff64a27dec6ce4b1e78266ae115cb1de40893dcad295bd029a11d62a3710f9fbc2e1ee6996175cdbad057712c5f5852360fa49a2f45544a5c2328e28b22e6d962174fdd594dc8951b6f5cbbb15e8e89ff6dd985ab25af09666ed76819bdb134654615eeeae71397eb5314ca70f619219494a1654ea76575dda4fcc855bac6a3fb35176736088911b0055f3315953c627 0 16 0xb000007f601022f200602f300002290000246800008a201c02f900000b3007818c00042790106062b00b017680784f7a01439740049d4d007139 2 0xe199002017 ∧
    K [244,16,310,540] (356 :: 174 :: 754 :: 296 :: 432 :: 308 :: X0) 180 181 0x582fcbedb0e48bba6e93858b3dc92206c5da1e1bc520ae7a00ea86351af9cc78c0944e3e2412cfa6d3c0b633db0ad17e62361848fe22713a6006076bbe263c816ba8227f79ef7a8f1acab664d7a65df74a8ba655de753cb47031362b93412fefbeb3973af18b8aefd34798706404e74d224404cfa2560862ee8d87cc161a184222727fb7e0ead404194de563f876683cac397e5fbfec7731bfb5a428c0d1283dd297fe8735df37765a123431ac1a8723d4db0dcc3dc03b8ff2267cd45fbdd83669e7a65056243c82b67803328772045cc2d823cda584fafd346832384bbb42c0897f3e2e2af5728f29bd9a9348bdb2835df71442a9a9dd4f5431706b275abb75575a2d46b353d2b7665fc335577d4656dbbda6e50c790032f5454eff394d13f0148970b9c068f46daabdf928f54593 0 14 0x100000075805003f05580118000009c00000b200000c88398009802c0074058017000100240418015003c0054020010d016002 1 0x6015 ∧
    K [16,310,540] (244 :: 356 :: 174 :: 754 :: 296 :: 432 :: 308 :: X0) 480 481 0x86e499dbb19baa1199dc5214e8447ab115a281f14a6adfc1c66ef7237126c1a94df92b10b021a1f8855ced0357792445b5e9552d70166bcdaafb8317cefc47a1f239c2d4fafa91c18736c44aa3732d4a82bb57c5022bb34ddc294a7cd0702b9448bbf32250c83a516bd3f2496a88b596aa96090f18d8a02609c6f787c77b076330d0f9653db3da0dc8a33cd21a2852358cb54021f506c76ed7093e2dd493027acf0abe96af1e7119082e48f89188268c6588b22cdde6a47d9381e683423d6bf4cf5fb0d955e76833de91ee616fbb07d6f76fe4c4c6e0298a9aa5523b28a9cbe006e44343d79e747cbac410b60d3efe2b3d81cd1f287ce7f0dcf445f37b990e274b4ba15c40e4f0fe18c1fa0fa252d6857dcedc7b797a27c841350bd6a7b393570ac2c470a901bf64d269bc186dcaa42a4951449c69b74628fa889b872d7ca83b265d13acdbfde3f41a807e4994ca5cd528038 0 6 0x300980c4404c004d806004740b001220e60085073004 3 0x11e004006100002004 ∧
    K [438,154,172,310,540] (16 :: 754 :: 296 :: 432 :: 308 :: X0) 240 241 0x5796e1da26517581357d74ba8d287d981f40921322f0870ffea8217c1185d1cd45e46e31ca8ecc4465aa84cf936f78ba98ff21514f894573202740f44bf8356afea9170fcc17bfa0d8e3afe592808ed5a04d008a0475b6e9bee38fc791ec1eabdcad1cff01ef189b5d52174c674454499e38205f35ca6873c113921ca4f69f1aee6ba0ca1a0b36e20cf190ec00e61d8e467ca01258df736f84e81403b616dd569f8db97daf8c8945f03a2871fde139473e15d3449c25e305311ddccd8e4117fc08ec7cadba40dbc1cc47216501db8955de8d671dcb04429e33308fefc8b20165fb3b250c0ca8918fa36eaa149357d9a401b94a5011ecf741909a7412b9d1f9b00ab4b1fecbb094a97950a337ee29b1e393bef6be4fae97b4a002ae769343e8db6a5f9dc97d91d4f4762cd1da1b9667ad4ef19d12bfaeac2730c6293eb90047e8b704d8a43d9b127b3 0 17 0x302ec000818b2010085b00a025000105f9000010a4000139d4a21e120820f074770782c0543c294a01e1224f0f0a83a8782c05c3c1649c1e0b24d0f0 5 0x12b06006809100e01e00602500d027 ∧
    K [154,172,310,540] (438 :: 16 :: 754 :: 296 :: 432 :: 308 :: X0) 480 481 0x97d573fb627922e8649acf7cd71c507627ba8eec9b21d3795191c4a68ec609961454cc8f20317a3458da54e91829ce6e445981992e23408330de6835917b8b79db7aa52966da0b5233d85004704cf9b5403749db7a4b4ee1c6838bb493183286d0b8d015a5432b8c0bcd55d7ffe6b29ade33d1b66794b3c1fbfeaa80d588763564a4eac03a90c150ca19c05a6c005ba9b2c5eac6825d986dac9e8cddb88d2fe45da143dd6b06c8d7d64b6b2508a2124b18f2ddac3f4b21691c518f347151c02e3710ea32ee5a50460c187dd0a7553ae8225ecff63010002792dd87bf44946bdc266afd4d75b30707af47034a883d0eb8ac75cfa3c79c9b75053f76ba6467c1c6abb1d28ff263789646ecc7a3aca4d06c773cbb3c14bd1010b91ce37ed4e6c2f05f7526524170573a548879424a820d2b9fbc8a16df902c19817930179a0cf09583c7c02a84b6ecfca097755f336 1 11 0x60004386600604c6007026180080284000098f026074900001f480180d6800004d602e3c0b0151e0 2 0x1140040680e1 ∧
    K [328,172,310,540] (154 :: 16 :: 754 :: 296 :: 432 :: 308 :: X0) 10 11 0x157bd08d8d7ad28860c0dd42267edf559a154cc9e7515a453b5e91a254502c51559e9cf03b5c13aec0a13347ce135d9fbefd23bb225c3f21e754017a44333c8534ad73dbb1cf92f5b01e065135d6ef2be93d00fad1e64ec7c1cad0e232f6a1a276d78dc43602f13ab9389614150cde96ca527d7ff92bda46e1264ce5b50be5644c6608d398dd76b45de5372fa5c67429530ea7dfb99e8ee506ccc706c3cc6c1bdf7832ed49760f130ceee 1 6 0x1201800778050016000801da01000e402e015201500a 2 0x10a001002003 ∧
    K [172,310,540] (328 :: 154 :: 16 :: 754 :: 296 :: 432 :: 308 :: X0) 84 85 0x1372647b95c5243849a192ebf313d78a17bf6340a25f72889d5844cc9f74bda6474a4e8959f49a311a394916374e74247d62c55b957a45ad52f856fa7e39917cd5f3db39a6357291587ccda8c83f1ec430ccbb3a8f94cc53e398f0ff6a6d7a45fadde588fa0999e40401912b8b5b55fd95aa2440868cfb98c054eec22add0100a27e6e18efb2890580147bf54828e8cbb7dce8fb2e39a9b1ed8fc90c3fb6209c7f236f70226caec87aeda978c16dc6b8ab4cd163abaf44f35daa3adad1b8beaa063e25860fa86fc1c617e1504465957b3a8a349a2fd6fe4f68664562b75962faac7bf05f58c615e07afc604cf0cf49ad4eb6ad908f14e2762f4979e36794357cf46a47505b7c06cf3b7f745 4 8 0xac028008c08000fb00802320000054801801e800002020000029000019 0 0 ∧
    K [354,310,540] (172 :: 16 :: 754 :: 296 :: 432 :: 308 :: X0) 4000 4001 0x4162f98fb4751abcc5081cec576ecfe536409897e96852d43976fb3d3d89b343735ee748baf0096507245eb8e22f6a2a82b3e1f95d0b8a05d1b99577c7bcf3783a272dd48dc654a314223aa233ad75cc3e66d12c197b4549c90e8b3c5ddc67a269601a146bf0c49d8a54a373e688d062f0d177340b0d1881a3115f83b491c9e38e5c5c2302debb8b52fa58c29752f999189c43e651f95e8b2bb801c36ea1472e2ccc584aa02bfec325d5c21f1d0332bdeec76c344ce960e8d0ef4d6bb6f4c445f295c628640e2eac43142c1906eb1a56d207b32f499fa5dc6e2346ec02c6bff994a5e4c2b4e895f5b9818b9909ba1fed0addfa1ca4edb936a11ee1f48b24e2a1fe53ddbc5a7595ca4a20a10376dc2ccbfb497192bc7db82c20c5b4cbc1baabc76ab29b743d304d6a420cac8f7b4898369e05f1b7c5a5c20366aed8bf3cb762fbe8f0dbc0d1e2dffb9788f7427d97a9c9f1ea73fb3eb2a2d4f0c092bcd1150bc4cfd2172e54b2e618e1d12bdc80b367000614e5518fb51e43ce068e8cab3c2eca9f285494256cb17c284bb9487480c1d8ee8464ee95dae307cc25ea3ad299a0bccff506c2f2433b8ce55c83951a9114df278785b19d90d 1 9 0x501310fc801a8b56010a52c1ce69d200226fec0229e1e04da724000feba002038 5 0x179810e01310d87e10c08210b282 ∧
    K [446,310,540] (354 :: 172 :: 16 :: 754 :: 296 :: 432 :: 308 :: X0) 29 30 0x629829c43d929f0ac735371bec286847841340ee71edadb34b0dae2e4852ce06d3b20fb81a13d189785212b61545bdf3563986a18211450d0c79b32f647a76202223f21b8058c3f1304e387119ee0158c558bcc5da1d8ca3084a292c97b4cebc3893ba9fde26a9459e3afe56e3f555b6dc07375a68701dff0e526944583ef018475cf72ae3ab76120ddb3cc0c60ce4fbe47fff407f18f03a5d9786ee32aae2bb04d82d384584c33cd675b493f8d3ac9a754c1b91fd4f801e416b95c7f4980c53a18290f9e91707d64bab1e423d8d9e1bcfe0e03e71c07f7508a0b8b38d10b303d87f1c70fbb45138f9 0 4 0x28098088800800cf0260149000003 1 0x300b ∧
    K [310,540] (446 :: 354 :: 172 :: 16 :: 754 :: 296 :: 432 :: 308 :: X0) 4000 4001 0x5bb0b49a416336233d50a2497c9c09b7afd977dc96bf6a6149791fec80df798a1da0e76425a2f67201046db8abecea6e73f83208b8556234aa5d9b7237f0e159bf128c0971d103dc2797331c9d84af252c34627c2ba3599e6eb1c550b294cbcbbbf4c2da1cc5758a33e855e974c0d3a91d616065cd85bc20a54dc1cb3f20a01d82de2eaf498b3af870de5f04ea86134ae270cbe653d0803e462f9dbfb0a8213328183c780933ccfbe1a8c09510b1a46c97d943a6547ba8d900e16ce17990f00d28401b191184a3c3c137dc03f4351fcb2aab0530166928da0a5803f0336803eb466e6f4c67b4eb9d05bab05c1f17843ef70297e456447fad2e743450a56ad4c4504d1b28be2b33ad504404cb31ed2329bfcfe4c373670c95ec8280a0297c9a491a9a4d263aa7f7f3618efcf3dd085e0f7879d70668fed92fb1bc808e8b3a405eeb2142a237f475541ebd55fc7887d95ed3493fb6c77999133415a9bc104f0069799cc9102537734a13102b4d07b4f70e688c2252f0543f00c7f605ac0eb8cf8035df8925816517f4bd14a2b1bd362ae66b4235cf25870dc8637f0fc47968055a501049b06939f76896cf05e95b665e7340f6726bb464d0e2e759 0 9 0x501382fec020201e04ddc6405601d300000e880000ac0004054200002a9000047 2 0x710400e65f ∧
    K [354,28,14,166,540] (310 :: 754 :: 296 :: 432 :: 308 :: X0) 96 97 0xfa56f0ad1236f229e3af809d896962ac1b6926129a638e3534021449079f200ad8bab8746cd20e40a78faef6c49e5123492ca9f6a0667902565cb692918919548240b34eae0dabc6348b272bc1bfe36095be00a56b139ddd6b1d6abe5ee65edf56d962fb77b49999e58344f3bca32ab9de2d9d2bc9c2edd33ed03c57be06ce8334e722865aab1dcc627d0044b6224311b4daf74791d594ce0f1684a29d46df48047a501fe879e2b8350a0be01f5ded2d4468fedb69b9e30212b28b7d3e4c51293409cf7e018e0da55f03c7a20a6514473f74c93ef35c2986590c647b97f7e4c17855c45faae4d3cfb997cdac76192f1d4114fa5fc8653eff90be46bc39573782a7fea7d976f6b249eeb6c6b561e60e1921680bb6e133f056b78d1399949a9c84f15191 0 11 0x40d0017a01c05e900c001980000804130010801000fa02c0075c02005a00d0005700a009902c00b 4 0x11100211000f00400f000022) ∧
  (K [28,14,166,540] (354 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 84 85 0xfb911b3b82469cde5815b4cf25bea3c819d06ba33afc2bdd7101454796abf2896aea979cd3e4378bba235304bf156a42ae67292b80e3fa729ac29297aa9bc052738271cbd1bf800b23e86592c79f8c47f75acab9e6b5adffcfe2d4b4b61e27eaf8508c148088589fb963a11fa8ca794c22f8b6e568a278dc6151c4f8807bc4e30699fdc148a996a9eccdc80cecded06885c30e21025b3c2ef0bbf85623713e4cccf2ae4f013c8d94656576afffb53493c9b6e7af00b92a766b9ece01f9203a8589b5407e87c1294bb537c44e6fa06b189edfd5ee93258b9494591de313cca88960366b2c98d76498237e4f2be6606e9f3f7108de670c8681323cab6dfc881e68e4a8dbb4c7b173ba851b66be1fbb66775f3071498538bc3037b9c7 1 6 0x1c000047700800498000051c0440112024008b805024 4 0x1017006002005023002031 ∧
    K [14,166,540] (28 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 720 721 0x4b82d15219d50d149011330957014ed5407cd2fd7cd32dd913e4e497abe09acbccdd9c536ac67583320e12c4a9707a8436880a21a03ffb028653e8bbc4fb709a7980a971fc3c4a9b95f379964e1069d4cbbc8931cd8a721130608ff8ba39ed50ba49c99499476a969b01a4979d2fc26ff75ad66e601142414ae3dbba57912098cefcf5a65561f78bd97209a3342b7224a524ae1b6c07bd580c1cd891fd9deb9d119f9801539035e10c308ccfbc1bdb1f29084847eec235db1fc835043406b79ce720adaa603ec8726c061c53f75192eb17fd86e37aeb0ddce0343d45c4f62336fa0e62297fa00fcf436bfc7d7e53028993066069afa12f1614e9fbdb2e0ceae18f386cf7f8621aea8faa8b3df64b80dc4d42f9dcdf9a8dc9032430a53b89be026b76bde1661eb56950bf2b427f69c8b0fd45a13ed59ec80bcffe80e93ae9feea1c540554ab40f99722e9dd8575ba2c4b98721e34358b5db21ef 0 10 0x4002090b80407e8800058c000410d900a0125009011f00081528038079700a17228050ca 7 0x115710907e1080721070450060cb00524500208b ∧
    K [356,10,166,540] (14 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 48 49 0x117b6e9c493c1b1423c68ac3ef009f89c027c87561861e8a0e99e91adfa3dddc26179d658c52a7a2c9929b1c11f31d0ccffe3e5898104b18bb2713bb268d1d449dab658a308fba0083a5e52712be6135ee2e2339ff24bd1125bfb6cecd757b96a1417a2b10078b0219ca76475e2caca08f0e3e2505839d3a13a939e6dbdf393849e77d87d51f6405cf8b8307a539cfb2b383776deabcbefc2bd050489b37ecfdcaa2b99ed1bcfb127416ce9637ac80692893c37964b95d8af83010006dfa2386207c00c49f776afbcc34d61505918e819a8e6d2739c42e0608f0ee49a689e4b5591141111499a3a7fc38b9e9fd95ecd1bde332e109963a27df3c5248d198e9ad5e89bb2c39d05397888bb1c90aa344c6ccee 0 5 0x100000580008052e0100174004028b80500a 2 0x11a005007008 ∧
    K [10,166,540] (356 :: 14 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 180 181 0x1f26f1c98690ecc62030befe0ab6a345762de13e0f91ae4df48fb3320fe1614929807ae430414b3ce98ac1230cab33410fe6fc5e5d3a385c5ddb55a5fe3181f4aebca4edc3a732252cc318bfcb97bf9e2f3e8348572cae7fa66a97d402ea9ffb151ab543708cc85f2faa71b8ef439984eee4f6815ca4a9a743a344747aeb8ada1b5e3f33326404a2d651de98812eec5875f679ca4ba8c12c325f0b90302f78ecb9c9469188d17548289874d20f5d85e9fc601cd5b757271581b1fe95ef642003cbcabcabfe09fe8cbad10c66964b47e3d40fdba47032e73c14c5580a4bf7e9d80a48e641881c5ac82b07f0cafdb886477c3c91bcf9aa1681a94a5c12dc2abf8a3132450257d2e7e7bacafa82160483cc6afba5deed163e055d22161a2fa8caf5142c6ec7e6befafc 0 3 0x40240682000080b80501a 1 8212 ∧
    K [156,166,540] (10 :: 14 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 96 97 0xa545b791853e7b54607f2105ea6a3a8eaa1a8613032e601cd0edf537eff813b5191159f708e9585b07c1309645357ebdc9da1104f501ae9dd4b0a821cdd4930b8e1642841df037cca3767aae884b801d855bfca4ed4c074d6978a720607d6831a6dd7e39d9f67a8be8e9dc019afbd1fe61264fc7c1456a1d0c72e0616ac6b64654d79d5a1a5353c5f2a4f59f07028e7c74eb8309dccee8dda5262bceeb1598de9783ffff0c7c06e5fe3882862763a300a8dc1a9d6bfd106adda9d474555f40b3fa79089bc2e1047140d219fa1d15c1348578327ab3f4921199ee0bc3cde5cce3d535f61e7383c0383cabefd9b4022ab8274764495c87f681d6a7c8c4d32ed1e1c241e9a1035c2da219a9cf0e2e0df9254709af4a1 0 4 0x5c0200a1802408a0002016b80500b 5 0x12900912800b007001002022022010 ∧
    K [166,540] (156 :: 10 :: 14 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 1000 1001 0x1336f3c965fef509b5bebc0b445a993df1fb1165f410d2cb70de50c4db513a81527180b3e4b63457fe364693735f195edf030461fa00780061b943af31c73921b5345096e6ce4a0a1d01e0c114392aa8db05d932ccb12e99c773dfeeb2d412a6039ed5fedb5950fcb36115cd91a91c8ddfee9c8a9f2b9b252eca29596b8a6447297b34cb6bd887d4169009f9cfb0e4390ff7935ee4143ba5bc98df4031e7b8bb7789c28bdbfffacf49d87d27986e8b44d1396c994abe2239635a95ee9d039371e962a282d1862b9e89bcf2bfc11a8ef137f6c51f8dd72982cb73427f2589b74c4964ce3644bec6770f11f1a6d2962951bd836acc02f16e07c2e5c071e95e51b2b847fdf47334ba5c97f2ec6a52bdc7b1826f7041e6bb5a39a1cdda5ad98eb102290730b3a2c46c962c2b6b4c399397bf82ab0b458fc0455324712058d55ab45392666d3b81b4dcb63801d2be0b318e25591e01d8b8f9c6c01fb02fbef3010d3b84ed3fd40b8a5c574a70b5f17d9b75c95b97aff92c25524c2b0a2d872fc88a209b0357d039fcbbeb6357346456f53bc473bc451cf1c8dc7a4f1ff6ae 0 4 0x103303a600001b440020a55001074 3 0xe05b006186002125 ∧
    K [320,28,14,540] (166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 28 29 0x1ace894c4c7d58f52a017e61d2db7674190d17541700bd6e53ae12e7abc013f4dc7ccac8e23aaa16706586ac7aa887550fc33c9d7d15f8cdd993b64e32653c8edb8e1b120773650a9496d2b62c1e31051dbcf6b6f39cf0bc28755500db30cd6d31e8424218b4d220609857593563f235dffa7a5a521c16b8bbb2ff58983039f5f54075db3416add6166009b65956c2fc04a0efc9beb5e84e4716b75cd910a7883344cb9e6303ce8354a70b71fec44b65b1309673a8d5f3c5d009138d5b030bc2725c0fefda36e7bb421e6561a6589549b4c0 1 4 0x58058027a01400a6000002d007003 3 0x4100d00600500201a ∧
    K [332,28,14,540] (320 :: 166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 19 20 0x179cdd29b6ae1fc35d8dd7131cbae45f205941e926cf580ca3823f40e07528deb24e8ecfed1398964ea20347c8860f561dbfd7b76efc3325aaf5897b9d9a68473708382bab15f940f720e8f3cefccd4673b9d76c6692c543c62f182bf4e8ce6d415de1e3387d2b80f29f256515e3a9f8e9dc56e8d37583f92c9590cc8c257c5928d67d636310217d570ee9ee2db790e0c1e9c132ba83b2d4c42ef1d25b1f1f68ee0651bba7212a9ab278c86d0d0e7d30f267edb4bf9447afe2194fab389004fbb9 1 2 0x20000049000002 1 8211 ∧
    K [28,14,540] (332 :: 320 :: 166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 720 721 0x39f289cfff43c48b4e8c83b5e3e96ca6bbb9a7e5d30461b58ae2644f3dc884c89ca2ab11128ab05c21ab8d03b51dfebf908070e254e252222849fcd4f60ddc111871739b9221763b82069a1f6784b2a38780352ee988bd0b350e807ef214d383c5faee31e4a0aeaeb00a29d5846fe6ed1e7940b59ce1753a30ee003e023dc0a6178785cbfabd165b1faf4e44f9cfc88a8cc7c369a9e78db8b209411edfdaf73beb158a2a6915deaf66f0079c3a390b625dcad6d162254314e68cd226026c159502266e2db8ac654fdcda90b8ae7b56dc4ca496507a1a2ff4c23971b8a1cef0f5b12bcc90760cae38c3712ae4fa91eac4c628371abcb8b676f0699a47143c0725cb57ee2301a8c204f0dece9a7b63685cc62468e1d091319d94c36d40650e12359cfa6f07352e206ae7cc98d458625eabc89dcbfb5a80beeb116a7f1f8127f81f6745b7635357ad2f02d26749edb27475bb9286ea076a554d5878a6004de151f8c0395a2257a5bfc67 1 4 0x1001007960100e7c00e108580500f 4 0x61a100301d0050cb002205 ∧
    K [14,540] (28 :: 166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 4000 4001 0x96a1eee91a7e65799af10c9f4fdcdb915f378b2d6f0216825a8dac96c93f0dde04f100be1650f7f9db6a6ffc01e509b2aed5e5959d142e0bc54b557067b315013aa00eb4990425363ccf1cc77d21570a57cd17a455e51732ce77282e49e75783ec51316285397d00c7c161b6a5b47c829c54a3e93e470ca2e93fe257b13bdf76fa438b0c784f6e66c946fa86707fc5664f68b3c20d090c9735a94bccf28e7f4b62e0eaa5679b99c1436e003db70e6802f10f19fbb822770ed90eb589baec837ceb4d9ad2c4c4694efbabdd3b9259ffa2e9081bcf6b186759631cc7a2ae6a606fd8f06b0a07a34958de1e7e20ced3cb013681367628f67b8ff7525b417f3c8d1a5f446c563e5141cf960e15c2c41f889ddd5709d5c75a2e8b47bf2e541ad26192e4ad3845735f8932edbae8ceb08906693a4670b53eab6fbd0975d554e507aa51b91612aaa42b24d7b959310e508ebbfb7b50c5a783742af10c0da7f7604b8d9620e4e6b5fe35153298de603dbcbf3d8c10a1798388c17b2315df84b19adaf60a9f00dd759f8667dff27c6ee3c7958731ed42a873b09487d88021ffd6e02b8fa4a1977c947cd54 1 3 0x4000040f0268812000010 4 0x163605d10500684100277f ∧
    K [164,540] (14 :: 166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 19 20 0x1af516def51206ddd06944003409ee65ebc0bc61365b0e7cb023f9976457b5e36d439883952757b7671b1189b67fcfe1c9051d4faca3b21438310f517afc848508a619212924a17db770c24a80083be647af339b0d79d8622432d43a6591c54163a6d9926deb081afa1f91a44f52e1f00ad12b0f3c13ee923a643e993f819442f60a9ea35ab07c152fd688ea04d7d2be085d2a0625ce19cc7dd93650c7a0c7df7d03f3480ef1174158adfe980b1509054209bd3f75bfae31571bb28dd5c56749955ad05e80f 0 2 0x12164002d016001 5 0xfb00101d0070fa002005007002004 ∧
    K [324,20,540] (164 :: 14 :: 166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 360 361 0x203f21d4978129e770d5421ac8f70605124ba863b237171b848c73dd619a7a5e0cba9208fda1f08818dde1750997c2488f05e888c63ff65f7bc0cfb6ac81d98571e3849678aefc98c925d42e488c89f020910049a9f9e838c035dc5d3ced0a53181333e51835d132c0a22b1e9d39e6c7028d30f060ab3eb8b90455bf1bcc2357b1fdf3c02cb65bc5a67193f7084ecbd335c4e85e558a97ff1e0ca1d713795fd9d265bd5e86a39c4aeee6f72ff0294f6a1dbdd9ffb9709663ebd70d195b063367684944e7d1e1450252c0b000e8c39ca4f8ea66f720df0f0b90cec7af0c9d7a509299372e1bfd8d944236c323508edf8236a3a9a6eea58c09caa0e5968cbc45bfc8ccda7fd024e5d2a92d023201e0860f17d20a45c15032bcd0486df7a7d7df2a9f277709e2268f7f287725d007d9e9c2e658c70f4775746f692b2099e603c9f260057101dc4b06204e237a38d77561f49bef93d924bbfd972b0ba6db003768447dee9213 0 13 0x1e8050171000006d601400ab00803c100900364020031e04c040b008014e8130068000803a4000019a00e0229003009 0 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g1 : (K [322,20,540] (324 :: 164 :: 14 :: 166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 3 4 0x24534d26d733d38d24b1c34c3d415e634f141691dc0f8a1997b213d5670c30e30e51fe2cb6463511533550725c71c73553cf44234d78194a066bd34e0f3e13e07f8ea2fb7cf2d72896a0ff7bdde40fc30c38c30c70d30c30c30c30f21c30cf1d31c71c957504104d 0 0 0 0 0 ∧
    K [20,540] (322 :: 324 :: 164 :: 14 :: 166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 40 41 0x7ea8b587bca5117d35ff5295fceba7c7587bb478775e4a2b3655da9bace86f54e5a614fe4c8315840d5f844fa86c6cba96e03170e7caee4bb57d1dde0a8b37b18f68e92b790065f746c6319f46b6a3ce042936c5193dbdc5074764d17439e3830436225b03f0979398a1932034b143aff2aaf2fe9f03b87fbcbde0faa3d8c0d8beb06b94a0a3a3f90c0974a1d9ee3767919f95dd26631d88f094d9565de2a1424382eacb08989dce1288e98f56ec1ef46a6f5eb373a9c958227ba101c79fc650993cd2b7c585e262c7b5f15e1e764077cd3a1d0c9d243bfca9ebb49505d9ca0a7f255056ff6547f4151c213c3b 0 0 0 2 0x600b00d003 ∧
    K [442,540] (20 :: 164 :: 14 :: 166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 8 9 0x458b55350c3fee152f863c9f19b62b492f521acf65cf26676f6d479bd81b4260024887220cdfb22cbf876e082f200a21983e8a92855e067769ea7c852a54921a7abfa346d6dff5c063065c881fe1659c066610d5815828f2ed6e59cae598f59b0f121660fe398c3c20dd367a3eac6583e08112b83182777a582c8e03781c85a5654a6cf2937665bdaf9d06be8fc3d7a5322b1253cd42d7ddf5e7bb29876b5b67a857519d5be584b2b0445ae4c87 0 0 0 0 0 ∧
    K [540] (442 :: 20 :: 164 :: 14 :: 166 :: 310 :: 754 :: 296 :: 432 :: 308 :: X0) 360 361 0x164478ebf0179773726483a16423122426570635e40e6962d0bfdc0f74f55dcbe8947d45d7497ff5cf86616eb1e9336e0141b245a9e580ddf7f4e6e348cec9684cc6059a7b7cd8ce477bf34e5d7d67e4b1d2fafe2a2ea398e5b0225559f8bd95a66c6b942bade497f58a713b738e610189f7514cb06ea54b54a65fde8b233a13f5f3b85747c407b88a49c7b386163a51ce09f518fd34ba9ced754db30cbc84bcad8215aa3344c51dd1cd23afb2525f6c455429c6bf3f14f536cdede49081d2eef30a7920c6ab6379b06b99039f1a01c70b0a82f22fb9446704a6a61cf27be1621b4c4912cfada3649dbbc28997b5be1d411f0a561c0a10b54767fec3dd36528bfc5e37e7b65caecc012d0b48c933e4cf11ceaa805aabdb0c33ca764da48974f410d4264d10d6e8990f7cee5bf8a19845964598cf8d4c5999671f8cdeaced2caab035ab6e2f25426a704902bf9ca27d9d1683b5386ffb86f705c509959d2b0ad68e84fc5cb018f2901ef2318e0baa5e6c78d4f033d6fdbc0abe81804852aa1e7b62a3f193314cac5e0e2 0 0 0 2 0xe00c006034) := by decide +kernel

theorem root1 : Claim [540] X0 :=
  (branch 308 (branch 174 (branch 266 (branch 426 (branch 172 (branch 2 (E g0.1.1)
 (E g0.1.2.1))
 (branch 160 (branch 274 (E g0.1.2.2.1)
 (E g0.1.2.2.2.1))
 (branch 320 (E g0.1.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.1))))
 (branch 262 (branch 316 (branch 430 (branch 170 (E g0.1.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.1))
 (E g0.1.2.2.2.2.2.2.2.2.1))
 (branch 306 (branch 320 (E g0.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 276 (E g0.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.1.1))))
 (branch 290 (branch 440 (E g0.2.1.2.1)
 (E g0.2.1.2.2.1))
 (branch 346 (E g0.2.1.2.2.2.1)
 (branch 320 (E g0.2.1.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.1))))))
 (branch 156 (branch 438 (branch 428 (E g0.2.1.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.1))
 (branch 312 (E g0.2.1.2.2.2.2.2.2.2.2.1)
 (branch 1 (E g0.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 268 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 296 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 28 (E g0.2.2.1.1)
 (E g0.2.2.1.2.1)))))))
 (branch 752 (branch 754 (E g0.2.2.1.2.2.1)
 (branch 430 (branch 284 (E g0.2.2.1.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.1))
 (E g0.2.2.1.2.2.2.2.2.1)))
 (branch 0 (branch 242 (branch 754 (E g0.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.1))
 (branch 446 (branch 282 (E g0.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 2 (branch 28 (branch 320 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.1.1))
 (E g0.2.2.2.1.2.1))
 (branch 440 (branch 288 (E g0.2.2.2.1.2.2.1)
 (E g0.2.2.2.1.2.2.2.1))
 (E g0.2.2.2.1.2.2.2.2.1)))))))
 (branch 340 (branch 438 (branch 752 (branch 306 (E g0.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.1))
 (branch 298 (branch 324 (E g0.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 172 (branch 356 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 16 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.1.1)))))
 (branch 356 (branch 0 (E g0.2.2.2.2.1.2.1)
 (branch 158 (E g0.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.1)))
 (branch 754 (E g0.2.2.2.2.1.2.2.2.2.1)
 (branch 16 (branch 162 (E g0.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 14 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 26 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))))))
 (branch 326 (branch 754 (branch 284 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 252 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.1.1)))
 (branch 689 (branch 312 (branch 172 (E g0.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.1.2.2.1))
 (branch 442 (E g0.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.1)))
 (branch 176 (branch 426 (branch 442 (E g0.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 352 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 242 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 358 (branch 168 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 332 (branch 286 (E g0.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.1.2.1))
 (E g0.2.2.2.2.2.2.1.2.2.1))))))
 (branch 284 (branch 298 (branch 282 (E g0.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 0 (branch 172 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 282 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))))
 (branch 246 (branch 14 (branch 436 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 0 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 4 (E g0.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.1.2.1))))
 (branch 0 (branch 272 (E g0.2.2.2.2.2.2.2.1.2.2.1)
 (branch 282 (E g0.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.1)))
 (branch 28 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))))))
 (branch 432 (branch 274 (branch 172 (branch 754 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 276 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 278 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))))
 (branch 256 (branch 168 (branch 290 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.1.1))
 (branch 266 (E g0.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.1)))
 (branch 276 (branch 168 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 246 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 754 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))))
 (branch 752 (branch 312 (branch 276 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 426 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 278 (branch 156 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.1.1))
 (branch 244 (E g0.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.1))))
 (branch 168 (branch 16 (branch 244 (branch 298 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 158 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
 (branch 554 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 556 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 16 (branch 266 (branch 302 (branch 330 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 428 (E g0.2.2.2.2.2.2.2.2.2.2.1.1)
 (branch 354 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.1))))
 (branch 172 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))
 (branch 554 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 278 (branch 290 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 2 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))))))
 (branch 296 (branch 754 (branch 306 (branch 172 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 298 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.1)))
 (branch 0 (branch 306 (branch 158 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
 (branch 174 (branch 274 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
 (branch 320 (branch 342 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 671 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))
 (branch 444 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))))
 (branch 754 (branch 312 (branch 346 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (branch 158 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)))
 (branch 346 (branch 306 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 164 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 260 (branch 442 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))))
 (branch 310 (branch 16 (branch 174 (branch 262 (branch 154 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 178 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)))
 (branch 356 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 244 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))))
 (branch 172 (branch 154 (branch 438 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 328 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
 (branch 354 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 446 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 166 (branch 14 (branch 28 (branch 354 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 10 (branch 356 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 156 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))
 (branch 14 (branch 28 (branch 320 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 332 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 164 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 20 (branch 324 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
 (branch 322 (E g1.1)
 (E g1.2.1)))
 (branch 442 (E g1.2.2.1)
 (E g1.2.2.2)))))))))))

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro N d b bd rev tri anti isl fit gr has av ex
  have h : Hyp d b := by
    refine ⟨bd, ?_, tri, anti, isl, fit, fun x => (gr x).trans (by decide +kernel)⟩
    intro x y hxy
    have h1 := rev x y hxy
    have h2 := bd x y hxy
    have h3 := bd y x hxy.symm
    omega
  obtain ⟨c, hc⟩ := conf h
  have av0 : ∀ v ∈ X0, ∀ x, c.ix x ≠ v :=
    avoid h hc (C := [17053923, 17184993, 18364551, 25704519, 25442403, 25966659, 18626691, 8797281, 17316039, 12860451]) (by decide +kernel) av
  have key : N < LIM := by
    by_cases o1 : ∃ x, c.ix x ∈ O1
    · exact norm (by decide +kernel) (by decide +kernel) root1 c o1 av0
    have av1 : ∀ v ∈ X1, ∀ x, c.ix x ≠ v := by
      intro v hv x e
      rcases List.mem_append.mp hv with hv | hv
      · exact o1 ⟨x, by rw [e]; exact hv⟩
      · exact av0 v hv x e
    exfalso
    obtain ⟨x, hx⟩ := occurs h hc (O := O1) (C := [17578179, 25573473]) (by decide +kernel) ex
    exact o1 ⟨x, hx⟩
  rw [show LIM = 58 by decide +kernel] at key
  omega
