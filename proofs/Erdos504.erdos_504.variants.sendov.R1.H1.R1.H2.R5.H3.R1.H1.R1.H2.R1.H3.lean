import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1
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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H3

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

def st0 : List (List ℕ) := [[0,1,30,60,90,120], [0,30,60,89,90,120,209,269,299,389], [0,30,89,90,119,120,209,239,299,329,389,419], [0,30,59,89,119,120,179,209,239,359,389,419], [0,59,89,119,120,149,359,389,419,449], [0,29,59,89,119,149], [1,30,60,90,120,121,330,360,390,420], [1,30,31,60,90,121,150,180,210,330,360,390], [30,60,90,120,209,269,299,330,360,389,390,420,580,659,719,749], [30,60,90,150,180,209,210,269,299,330,360,390,479,539,569,659,719,749], [30,90,120,209,239,299,329,330,389,390,419,420,485,520,580,659,689,749], [30,90,150,209,210,239,299,329,330,390,455,479,485,509,569,659,689,749], [30,120,179,209,239,330,359,389,419,420,520,580,622,659,689,700], [30,150,179,209,239,323,330,479,509,622,659,689], [1,31,60,90,91,121,180,210,270,300,360,390], [1,31,60,61,91,121,180,240,270,360], [60,90,180,210,269,270,299,300,360,390,539,569,599,629,719,749], [60,180,240,269,270,360,439,539,599,719], [1,2,31,61,91,121], [90,156,210,299,300,329,390,455,485,569,629,749], [120,250,359,389,419,420,449,520,580,700], [31,121,150,180,210,330,331,360,390,421,521,581,623,630,660,701], [31,150,151,180,210,324,331,450,480,623,630,660], [150,180,210,330,360,390,479,521,539,551,563,569,581,611,623,630,659,660,678,701,719,731,749,755], [150,180,210,234,324,450,479,480,504,539,563,569,623,630,660,678,684,755], [150,210,330,390,455,461,479,485,509,521,545,551,563,569,623,641,659,660,689,701,731,743,749,755], [150,210,234,324,414,455,479,480,509,515,545,563,569,623,660,684,743,755], [150,293,323,330,479,509,563,592,622,623,641,659,689,701,731,743], [114,150,234,293,323,324,414,479,509,563,623,743], [31,91,121,180,210,270,300,331,360,390,391,421,486,521,581,630,660,720], [31,91,151,180,210,211,270,300,331,391,450,456,480,486,540,630,660,720], [31,61,91,121,180,240,270,331,360,361,391,421,581,630,690,720], [31,61,91,151,180,181,211,240,270,331,361,391,450,510,540,630,690,720], [180,210,270,300,360,390,486,521,539,551,569,581,599,611,629,630,648,660,666,678,719,720,749,755], [180,240,270,349,360,439,539,581,599,611,630,648,678,690,719,720], [2,31,61,91,121,122,331,361,391,421], [2,31,32,61,91,122,151,181,211,331,361,391], [156,210,216,300,390,455,461,485,486,521,545,551,569,629,660,666,749,755], [156,186,210,216,300,455,456,480,486,515,545,569,629,636,660,666,684,755], [61,91,181,211,240,270,271,301,361,391,510,540,570,600,690,720], [61,181,240,241,271,361,440,510,570,690], [240,270,349,379,409,439,510,540,570,599,600,648,690,708,720,738], [140,240,349,379,409,439,440,510,570,690], [2,32,61,91,92,122,181,211,271,301,361,391], [2,32,61,62,92,122,181,241,271,361], [2,3,32,62,92,122], [91,157,211,270,300,301,391,456,486,540,600,720], [157,270,300,337,456,486,540,599,600,629,636,648,666,708,720,738], [37,156,157,186,216,300,337,456,486,629,636,666], [121,251,330,360,390,420,421,521,581,701], [251,281,330,360,390,420,521,551,580,581,611,659,701,719,731,749], [191,251,281,330,390,420,461,485,520,521,551,580,641,659,689,701,731,749], [191,251,281,330,371,420,520,580,592,622,641,659,689,700,701,731], [71,191,250,251,281,371,420,520,580,700], [151,294,324,331,450,480,564,593,623,624,630,642,660,702,732,744], [115,151,235,294,324,325,415,450,480,564,624,744], [204,234,294,324,450,474,480,498,504,533,563,564,593,623,630,642,654,660,672,678,684,732,744,755], [55,115,175,204,234,235,294,324,355,415,450,474,480,504,564,654,684,744], [204,234,294,324,384,414,480,515,533,545,563,575,593,605,623,642,654,660,672,684,713,743,744,755], [55,115,145,204,234,294,324,355,384,414,415,445,480,515,575,654,684,744], [84,114,204,234,263,293,294,324,384,414,533,563,593,623,713,743], [25,55,84,114,115,145,204,234,294,324,384,414], [151,211,331,391,450,456,462,480,486,522,540,546,552,564,624,630,642,660,661,702,720,732,744,750], [151,211,235,325,415,450,456,480,481,516,540,546,564,624,661,685,744,750], [151,181,211,331,361,391,450,510,522,540,552,564,582,612,624,630,631,661,679,690,702,720,732,750], [151,181,211,235,325,450,451,481,505,510,540,564,624,631,661,679,685,750], [450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750,755], [175,235,355,415,450,456,474,480,504,516,540,546,558,564,618,636,654,684,685,696,726,738,744,750], [169,229,349,409,450,468,474,498,504,510,540,552,558,564,612,630,648,678,679,690,720,732,738,750], [175,229,235,319,409,450,474,504,505,510,540,558,564,618,679,685,738,750], [32,122,151,181,211,331,332,361,391,422,522,582,624,631,661,702], [32,151,152,181,211,325,332,451,481,624,631,661], [186,216,276,306,456,462,480,486,492,515,545,546,575,605,636,642,654,660,666,672,684,726,744,755], [186,246,276,355,415,445,456,480,515,516,546,575,636,654,684,696,726,744], [181,211,271,301,361,391,487,510,522,540,552,570,582,600,612,631,649,661,667,679,690,720,721,750], [181,211,271,301,451,457,481,487,505,510,540,541,570,600,631,637,649,661,667,679,685,721,739,750], [181,241,271,350,361,440,510,570,582,612,631,649,679,690,691,721], [181,241,271,350,410,440,451,505,510,511,541,570,631,649,679,691,721,739], [169,199,229,349,379,409,468,510,528,540,552,558,570,600,612,648,649,667,679,690,708,720,738,750], [199,229,289,319,379,409,505,510,528,540,558,570,588,600,618,637,649,667,679,685,708,738,739,750], [50,140,169,199,229,349,350,379,409,440,510,570,612,649,679,690], [50,110,140,199,229,289,319,350,379,409,410,440,505,510,570,649,679,739], [32,92,122,181,211,271,301,332,361,391,392,422,487,522,582,631,661,721], [32,92,152,181,211,212,271,301,332,392,451,457,481,487,541,631,661,721], [32,62,92,122,181,241,271,332,361,362,392,422,582,631,691,721], [32,62,92,152,181,182,212,241,271,332,362,392,451,511,541,631,691,721], [3,32,62,92,122,123,332,362,392,422], [3,32,33,62,92,123,152,182,212,332,362,392], [157,211,217,301,391,456,462,486,487,522,540,546,552,600,661,667,720,750], [157,187,211,217,301,456,457,481,487,516,540,546,600,637,661,667,685,750], [157,217,337,397,456,462,468,486,492,528,540,546,552,558,600,636,648,666,667,708,720,726,738,750], [157,187,217,337,367,397,456,516,528,540,546,558,588,600,618,636,637,667,685,696,708,726,738,750], [37,97,157,186,216,217,276,306,337,397,456,462,486,492,546,636,666,726], [37,67,97,157,186,187,217,246,276,337,367,397,456,516,546,636,696,726], [241,271,350,380,410,440,511,541,570,571,601,649,691,709,721,739], [141,241,350,380,410,440,441,511,571,691], [50,80,110,140,199,259,289,350,379,380,410,440,570,649,709,739], [21,50,80,110,140,141,350,380,410,440], [62,92,182,212,241,271,272,302,362,392,511,541,571,601,691,721], [62,182,241,242,272,362,441,511,571,691], [3,33,62,92,93,123,182,212,272,302,362,392], [3,33,62,63,93,123,182,242,272,362], [3,4,33,63,93,123], [158,271,301,338,457,487,541,570,600,601,637,649,667,709,721,739], [199,259,289,338,379,428,528,570,588,600,637,649,667,708,709,739], [92,158,212,271,301,302,392,457,487,541,601,721], [38,157,158,187,217,301,338,457,487,600,637,667], [38,128,157,187,217,337,338,367,397,428,528,588,600,637,667,708], [8,37,38,67,97,128,157,187,217,337,367,397], [192,252,282,331,372,421,521,581,593,623,630,642,660,701,702,732], [192,222,282,312,372,402,498,521,533,551,563,581,593,611,623,630,642,660,672,678,701,731,732,755], [162,192,222,342,372,402,461,521,533,545,551,563,593,605,623,641,642,660,672,701,713,731,743,755], [263,293,342,372,402,432,533,563,592,593,623,641,701,713,731,743], [192,252,282,331,391,421,462,486,521,522,552,581,630,642,660,702,720,732], [252,282,331,361,391,421,522,552,581,582,612,630,690,702,720,732], [192,222,282,312,462,468,486,492,498,521,551,552,581,611,630,642,648,660,666,672,678,720,732,755], [169,282,312,349,468,498,552,581,611,612,630,648,678,690,720,732], [122,252,331,361,391,421,422,522,582,702], [162,192,216,222,306,461,462,486,492,521,545,551,605,642,660,666,672,755], [72,192,251,252,282,372,421,521,581,701], [72,102,192,222,251,281,282,312,372,402,521,551,581,611,701,731], [42,72,102,162,191,192,222,251,281,342,372,402,461,521,551,641,701,731], [42,72,102,132,191,251,281,342,371,372,402,432,592,641,701,731], [12,42,71,72,102,132,191,251,281,371], [85,115,205,235,264,294,295,325,385,415,534,564,594,624,714,744], [26,56,85,115,116,146,205,235,295,325,385,415], [55,85,115,175,204,205,235,264,294,355,385,415,474,534,564,654,714,744], [26,55,56,85,115,146,175,205,235,355,385,415], [55,85,115,145,204,264,294,355,384,385,415,445,575,654,714,744], [26,55,85,115,145,146,355,385,415,445], [25,55,84,85,115,145,204,264,294,384], [25,26,55,85,115,145], [205,235,295,325,385,415,481,516,534,546,564,576,594,606,624,643,655,661,673,685,714,744,745,750], [56,116,146,205,235,295,325,356,385,415,416,446,481,516,576,655,685,745], [205,235,295,325,451,475,481,499,505,534,564,565,594,624,631,643,655,661,673,679,685,733,745,750], [56,116,176,205,235,236,295,325,356,416,451,475,481,505,565,655,685,745], [175,205,235,355,385,415,474,516,534,546,558,564,576,606,618,654,655,673,685,696,714,726,744,750], [56,146,175,205,235,355,356,385,415,446,516,576,618,655,685,696], [175,205,229,235,319,474,475,499,505,534,558,564,618,655,673,679,685,750], [56,175,176,205,235,319,356,475,505,618,655,685], [152,295,325,332,451,481,565,594,624,625,631,643,661,703,733,745], [116,152,236,295,325,326,416,451,481,565,625,745], [246,276,355,385,415,445,516,546,575,576,606,654,696,714,726,744], [146,246,355,385,415,445,446,516,576,696], [451,457,463,469,475,481,487,493,499,505,541,547,553,559,565,631,637,643,649,655,661,667,673,679,685,721,727,733,739,745,750,751], [176,236,356,416,451,457,475,481,505,517,541,547,559,565,619,637,655,685,686,697,727,739,745,751], [170,230,350,410,451,469,475,499,505,511,541,553,559,565,613,631,649,679,680,691,721,733,739,751], [176,230,236,320,410,451,475,505,506,511,541,559,565,619,680,686,739,751], [199,229,289,319,469,475,493,499,505,528,558,559,588,618,637,649,655,667,673,679,685,727,739,750], [176,289,319,356,475,505,559,588,618,619,637,655,685,697,727,739], [50,110,170,199,229,230,289,319,350,410,469,475,499,505,559,649,679,739], [110,176,230,289,319,320,410,475,505,559,619,739], [152,212,332,392,451,457,463,481,487,523,541,547,553,565,625,631,643,661,662,703,721,733,745,751], [152,212,236,326,416,451,457,481,482,517,541,547,565,625,662,686,745,751], [152,182,212,332,362,392,451,511,523,541,553,565,583,613,625,631,632,662,680,691,703,721,733,751], [152,182,212,236,326,451,452,482,506,511,541,565,625,632,662,680,686,751], [33,123,152,182,212,332,333,362,392,423,523,583,625,632,662,703], [33,152,153,182,212,326,333,452,482,625,632,662], [187,217,277,307,457,463,481,487,493,516,546,547,576,606,637,643,655,661,667,673,685,727,745,750], [187,247,277,356,416,446,457,481,516,517,547,576,637,655,685,697,727,745], [187,217,277,307,367,397,493,516,528,546,558,576,588,606,618,637,655,667,673,685,696,726,727,750], [187,247,277,356,367,446,516,576,588,618,637,655,685,696,697,727], [67,97,187,217,246,276,277,307,367,397,516,546,576,606,696,726], [67,187,246,247,277,367,446,516,576,696], [170,200,230,350,380,410,469,511,529,541,553,559,571,601,613,649,650,668,680,691,709,721,739,751], [200,230,290,320,380,410,506,511,529,541,559,571,589,601,619,638,650,668,680,686,709,739,740,751], [51,141,170,200,230,350,351,380,410,441,511,571,613,650,680,691], [51,111,141,200,230,290,320,351,380,410,411,441,506,511,571,650,680,740], [50,80,110,170,199,200,230,259,289,350,380,410,469,529,559,649,709,739], [80,110,200,230,259,289,290,320,380,410,529,559,589,619,709,739], [21,50,51,80,110,141,170,200,230,350,380,410], [21,51,80,110,111,141,200,230,290,320,380,410], [182,212,272,302,362,392,488,511,523,541,553,571,583,601,613,632,650,662,668,680,691,721,722,751], [182,212,272,302,452,458,482,488,506,511,541,542,571,601,632,638,650,662,668,680,686,722,740,751], [182,242,272,351,362,441,511,571,583,613,632,650,680,691,692,722], [182,242,272,351,411,441,452,506,511,512,542,571,632,650,680,692,722,740], [33,93,123,182,212,272,302,333,362,392,393,423,488,523,583,632,662,722], [33,93,153,182,212,213,272,302,333,393,452,458,482,488,542,632,662,722], [33,63,93,123,182,242,272,333,362,363,393,423,583,632,692,722], [33,63,93,153,182,183,213,242,272,333,363,393,452,512,542,632,692,722], [4,33,63,93,123,124,333,363,393,423], [4,33,34,63,93,124,153,183,213,333,363,393], [158,218,338,398,457,463,469,487,493,529,541,547,553,559,601,637,649,667,668,709,721,727,739,751], [158,188,218,338,368,398,457,517,529,541,547,559,589,601,619,637,638,668,686,697,709,727,739,751], [259,289,338,368,398,428,529,559,588,589,619,637,697,709,727,739], [158,212,218,302,392,457,463,487,488,523,541,547,553,601,662,668,721,751], [158,188,212,218,302,457,458,482,488,517,541,547,601,638,662,668,686,751], [38,98,158,187,217,218,277,307,338,398,457,463,487,493,547,637,667,727], [38,68,98,158,187,188,218,247,277,338,368,398,457,517,547,637,697,727], [38,98,128,187,217,277,307,338,367,397,398,428,493,528,588,637,667,727], [38,68,98,128,187,247,277,338,367,368,398,428,588,637,697,727], [8,38,67,97,98,128,187,217,277,307,367,397], [8,38,67,68,98,128,187,247,277,367], [51,81,111,141,200,260,290,351,380,381,411,441,571,650,710,740], [22,51,81,111,141,142,351,381,411,441], [21,51,80,81,111,141,200,260,290,380], [21,22,51,81,111,141], [242,272,351,381,411,441,512,542,571,572,602,650,692,710,722,740], [142,242,351,381,411,441,442,512,572,692], [63,93,183,213,242,272,273,303,363,393,512,542,572,602,692,722]]

def st1 : List (List ℕ) := [[63,183,242,243,273,363,442,512,572,692], [4,34,63,93,94,124,183,213,273,303,363,393], [4,34,63,64,94,124,183,243,273,363], [4,5,34,64,94,124], [200,260,290,339,380,429,529,571,589,601,638,650,668,709,710,740], [80,200,259,260,290,380,429,529,589,709], [159,272,302,339,458,488,542,571,601,602,638,650,668,710,722,740], [93,159,213,272,302,303,393,458,488,542,602,722], [39,129,158,188,218,338,339,368,398,429,529,589,601,638,668,709], [129,259,338,368,398,428,429,529,589,709], [39,158,159,188,218,302,339,458,488,601,638,668], [9,38,39,68,98,129,158,188,218,338,368,398], [9,38,68,98,128,129,338,368,398,428], [8,9,38,68,98,128], [264,294,343,373,403,433,534,564,593,594,624,642,702,714,732,744], [204,264,294,343,403,433,474,498,533,534,564,593,642,654,672,714,732,744], [204,264,294,343,384,433,533,575,593,605,642,654,672,713,714,744], [84,204,263,264,294,384,433,533,593,713], [163,193,223,343,373,403,462,522,534,546,552,564,594,606,624,642,643,661,673,702,714,732,744,750], [193,223,283,313,373,403,499,522,534,552,564,582,594,612,624,631,643,661,673,679,702,732,733,750], [163,223,343,403,462,468,474,492,498,534,546,552,558,564,606,642,654,672,673,714,726,732,744,750], [169,223,229,313,403,468,474,498,499,534,552,558,564,612,673,679,732,750], [193,253,283,332,373,422,522,582,594,624,631,643,661,702,703,733], [163,276,306,343,462,492,546,575,605,606,642,654,672,714,726,744], [193,223,283,313,463,469,487,493,499,522,552,553,582,612,631,643,649,661,667,673,679,721,733,750], [170,283,313,350,469,499,553,582,612,613,631,649,679,691,721,733], [169,199,223,229,313,468,469,493,499,528,552,558,612,649,667,673,679,750], [50,169,170,199,229,313,350,469,499,612,649,679], [193,253,283,332,392,422,463,487,522,523,553,582,631,643,661,703,721,733], [253,283,332,362,392,422,523,553,582,583,613,631,691,703,721,733], [123,253,332,362,392,422,423,523,583,703], [163,193,217,223,307,462,463,487,493,522,546,552,606,643,661,667,673,750], [163,217,223,307,397,462,468,492,493,528,546,552,558,606,667,673,726,750], [97,163,217,276,306,307,397,462,492,546,606,726], [43,73,103,133,192,252,282,343,372,373,403,433,593,642,702,732], [43,103,133,192,222,282,312,343,372,402,403,433,498,533,593,642,672,732], [43,133,162,192,222,342,343,372,402,433,533,593,605,642,672,713], [133,263,342,372,402,432,433,533,593,713], [43,73,103,163,192,193,223,252,282,343,373,403,462,522,552,642,702,732], [73,103,193,223,252,282,283,313,373,403,522,552,582,612,702,732], [43,103,163,192,222,223,282,312,343,403,462,468,492,498,552,642,672,732], [103,169,223,282,312,313,403,468,498,552,612,732], [73,193,252,253,283,373,422,522,582,702], [43,162,163,192,222,306,343,462,492,605,642,672], [13,43,72,73,103,133,192,252,282,372], [13,43,72,102,103,133,192,222,282,312,372,402], [13,42,43,72,102,133,162,192,222,342,372,402], [13,42,72,102,132,133,342,372,402,432], [12,13,42,72,102,132], [26,56,85,86,116,146,205,265,295,385], [26,27,56,86,116,146], [56,86,116,146,205,265,295,356,385,386,416,446,576,655,715,745], [27,56,86,116,146,147,356,386,416,446], [56,86,116,176,205,206,236,265,295,356,386,416,475,535,565,655,715,745], [27,56,57,86,116,147,176,206,236,356,386,416], [86,116,206,236,265,295,296,326,386,416,535,565,595,625,715,745], [27,57,86,116,117,147,206,236,296,326,386,416], [176,206,236,356,386,416,475,517,535,547,559,565,577,607,619,655,656,674,686,697,715,727,745,751], [57,147,176,206,236,356,357,386,416,447,517,577,619,656,686,697], [176,206,230,236,320,475,476,500,506,535,559,565,619,656,674,680,686,751], [57,176,177,206,236,320,357,476,506,619,656,686], [206,236,296,326,386,416,482,517,535,547,565,577,595,607,625,644,656,662,674,686,715,745,746,751], [57,117,147,206,236,296,326,357,386,416,417,447,482,517,577,656,686,746], [206,236,296,326,452,476,482,500,506,535,565,566,595,625,632,644,656,662,674,680,686,734,746,751], [57,117,177,206,236,237,296,326,357,417,452,476,482,506,566,656,686,746], [153,296,326,333,452,482,566,595,625,626,632,644,662,704,734,746], [117,153,237,296,326,327,417,452,482,566,626,746], [247,277,356,386,416,446,517,547,576,577,607,655,697,715,727,745], [147,247,356,386,416,446,447,517,577,697], [200,230,290,320,470,476,494,500,506,529,559,560,589,619,638,650,656,668,674,680,686,728,740,751], [177,290,320,357,476,506,560,589,619,620,638,656,686,698,728,740], [51,111,171,200,230,231,290,320,351,411,470,476,500,506,560,650,680,740], [111,177,231,290,320,321,411,476,506,560,620,740], [452,458,464,470,476,482,488,494,500,506,542,548,554,560,566,632,638,644,650,656,662,668,674,680,686,722,728,734,740,746,751,752], [177,237,357,417,452,458,476,482,506,518,542,548,560,566,620,638,656,686,687,698,728,740,746,752], [171,231,351,411,452,470,476,500,506,512,542,554,560,566,614,632,650,680,681,692,722,734,740,752], [177,231,237,321,411,452,476,506,507,512,542,560,566,620,681,687,740,752], [153,213,333,393,452,458,464,482,488,524,542,548,554,566,626,632,644,662,663,704,722,734,746,752], [153,213,237,327,417,452,458,482,483,518,542,548,566,626,663,687,746,752], [153,183,213,333,363,393,452,512,524,542,554,566,584,614,626,632,633,663,681,692,704,722,734,752], [153,183,213,237,327,452,453,483,507,512,542,566,626,633,663,681,687,752], [34,124,153,183,213,333,334,363,393,424,524,584,626,633,663,704], [34,153,154,183,213,327,334,453,483,626,633,663], [188,218,278,308,368,398,494,517,529,547,559,577,589,607,619,638,656,668,674,686,697,727,728,751], [188,248,278,357,368,447,517,577,589,619,638,656,686,697,698,728], [188,218,278,308,458,464,482,488,494,517,547,548,577,607,638,644,656,662,668,674,686,728,746,751], [188,248,278,357,417,447,458,482,517,518,548,577,638,656,686,698,728,746], [68,98,188,218,247,277,278,308,368,398,517,547,577,607,697,727], [68,188,247,248,278,368,447,517,577,697], [51,81,111,171,200,201,231,260,290,351,381,411,470,530,560,650,710,740], [81,111,201,231,260,290,291,321,381,411,530,560,590,620,710,740], [22,51,52,81,111,142,171,201,231,351,381,411], [22,52,81,111,112,142,201,231,291,321,381,411], [171,201,231,351,381,411,470,512,530,542,554,560,572,602,614,650,651,669,681,692,710,722,740,752], [201,231,291,321,381,411,507,512,530,542,560,572,590,602,620,639,651,669,681,687,710,740,741,752], [52,142,171,201,231,351,352,381,411,442,512,572,614,651,681,692], [52,112,142,201,231,291,321,352,381,411,412,442,507,512,572,651,681,741], [183,213,273,303,363,393,489,512,524,542,554,572,584,602,614,633,651,663,669,681,692,722,723,752], [183,213,273,303,453,459,483,489,507,512,542,543,572,602,633,639,651,663,669,681,687,723,741,752], [183,243,273,352,363,442,512,572,584,614,633,651,681,692,693,723], [183,243,273,352,412,442,453,507,512,513,543,572,633,651,681,693,723,741], [34,94,124,183,213,273,303,334,363,393,394,424,489,524,584,633,663,723], [34,94,154,183,213,214,273,303,334,394,453,459,483,489,543,633,663,723], [34,64,94,124,183,243,273,334,363,364,394,424,584,633,693,723], [34,64,94,154,183,184,214,243,273,334,364,394,453,513,543,633,693,723], [5,34,64,94,124,125,334,364,394,424], [5,34,35,64,94,125,154,184,214,334,364,394], [200,260,290,339,399,429,470,494,529,530,560,589,638,650,668,710,728,740], [260,290,339,369,399,429,530,560,589,590,620,638,698,710,728,740], [159,219,339,399,458,464,470,488,494,530,542,548,554,560,602,638,650,668,669,710,722,728,740,752], [159,189,219,339,369,399,458,518,530,542,548,560,590,602,620,638,639,669,687,698,710,728,740,752], [159,213,219,303,393,458,464,488,489,524,542,548,554,602,663,669,722,752], [159,189,213,219,303,458,459,483,489,518,542,548,602,639,663,669,687,752], [39,99,129,188,218,278,308,339,368,398,399,429,494,529,589,638,668,728], [39,69,99,129,188,248,278,339,368,369,399,429,589,638,698,728], [39,99,159,188,218,219,278,308,339,399,458,464,488,494,548,638,668,728], [39,69,99,159,188,189,219,248,278,339,369,399,458,518,548,638,698,728], [9,39,68,98,99,129,188,218,278,308,368,398], [9,39,68,69,99,129,188,248,278,368], [22,52,81,82,112,142,201,261,291,381], [22,23,52,82,112,142], [52,82,112,142,201,261,291,352,381,382,412,442,572,651,711,741], [23,52,82,112,142,143,352,382,412,442], [243,273,352,382,412,442,513,543,572,573,603,651,693,711,723,741], [143,243,352,382,412,442,443,513,573,693], [64,94,184,214,243,273,274,304,364,394,513,543,573,603,693,723], [64,184,243,244,274,364,443,513,573,693], [5,35,64,94,95,125,184,214,274,304,364,394], [5,35,64,65,95,125,184,244,274,364], [5,6,35,65,95,125], [81,201,260,261,291,381,430,530,590,710], [201,261,291,340,381,430,530,572,590,602,639,651,669,710,711,741], [160,273,303,340,459,489,543,572,602,603,639,651,669,711,723,741], [94,160,214,273,303,304,394,459,489,543,603,723], [130,260,339,369,399,429,430,530,590,710], [40,130,159,189,219,339,340,369,399,430,530,590,602,639,669,710], [40,159,160,189,219,303,340,459,489,602,639,669], [10,39,69,99,129,130,339,369,399,429], [10,39,40,69,99,130,159,189,219,339,369,399], [9,10,39,69,99,129], [85,205,264,265,295,385,434,534,594,714], [205,265,295,344,385,434,534,576,594,606,643,655,673,714,715,745], [205,265,295,344,404,434,475,499,534,535,565,594,643,655,673,715,733,745], [265,295,344,374,404,434,535,565,594,595,625,643,703,715,733,745], [164,224,344,404,463,469,475,493,499,535,547,553,559,565,607,643,655,673,674,715,727,733,745,751], [170,224,230,314,404,469,475,499,500,535,553,559,565,613,674,680,733,751], [164,194,224,344,374,404,463,523,535,547,553,565,595,607,625,643,644,662,674,703,715,733,745,751], [194,224,284,314,374,404,500,523,535,553,565,583,595,613,625,632,644,662,674,680,703,733,734,751], [194,254,284,333,374,423,523,583,595,625,632,644,662,703,704,734], [164,277,307,344,463,493,547,576,606,607,643,655,673,715,727,745], [170,200,224,230,314,469,470,494,500,529,553,559,613,650,668,674,680,751], [51,170,171,200,230,314,351,470,500,613,650,680], [194,224,284,314,464,470,488,494,500,523,553,554,583,613,632,644,650,662,668,674,680,722,734,751], [171,284,314,351,470,500,554,583,613,614,632,650,680,692,722,734], [194,254,284,333,393,423,464,488,523,524,554,583,632,644,662,704,722,734], [254,284,333,363,393,423,524,554,583,584,614,632,692,704,722,734], [124,254,333,363,393,423,424,524,584,704], [164,218,224,308,398,463,469,493,494,529,547,553,559,607,668,674,727,751], [164,194,218,224,308,463,464,488,494,523,547,553,607,644,662,668,674,751], [98,164,218,277,307,308,398,463,493,547,607,727], [134,264,343,373,403,433,434,534,594,714], [44,134,163,193,223,343,344,373,403,434,534,594,606,643,673,714], [44,104,134,193,223,283,313,344,373,403,404,434,499,534,594,643,673,733], [44,74,104,134,193,253,283,344,373,374,404,434,594,643,703,733], [44,104,164,193,223,224,283,313,344,404,463,469,493,499,553,643,673,733], [104,170,224,283,313,314,404,469,499,553,613,733], [44,74,104,164,193,194,224,253,283,344,374,404,463,523,553,643,703,733], [74,104,194,224,253,283,284,314,374,404,523,553,583,613,703,733], [74,194,253,254,284,374,423,523,583,703], [44,163,164,193,223,307,344,463,493,606,643,673], [14,43,73,103,133,134,343,373,403,433], [14,43,44,73,103,134,163,193,223,343,373,403], [14,44,73,103,104,134,193,223,283,313,373,403], [14,44,73,74,104,134,193,253,283,373], [13,14,43,73,103,133], [27,57,86,87,117,147,206,266,296,386], [27,28,57,87,117,147], [57,87,117,147,206,266,296,357,386,387,417,447,577,656,716,746], [28,57,87,117,147,148,357,387,417,447], [57,87,117,177,206,207,237,266,296,357,387,417,476,536,566,656,716,746], [28,57,58,87,117,148,177,207,237,357,387,417], [87,117,207,237,266,296,297,327,387,417,536,566,596,626,716,746], [28,58,87,117,118,148,207,237,297,327,387,417], [177,207,237,357,387,417,476,518,536,548,560,566,578,608,620,656,657,675,687,698,716,728,746,752], [58,148,177,207,237,357,358,387,417,448,518,578,620,657,687,698], [177,207,231,237,321,476,477,501,507,536,560,566,620,657,675,681,687,752], [58,177,178,207,237,321,358,477,507,620,657,687], [207,237,297,327,387,417,483,518,536,548,566,578,596,608,626,645,657,663,675,687,716,746,747,752], [58,118,148,207,237,297,327,358,387,417,418,448,483,518,578,657,687,747], [207,237,297,327,453,477,483,501,507,536,566,567,596,626,633,645,657,663,675,681,687,735,747,752], [58,118,178,207,237,238,297,327,358,418,453,477,483,507,567,657,687,747], [154,297,327,334,453,483,567,596,626,627,633,645,663,705,735,747], [118,154,238,297,327,328,418,453,483,567,627,747], [248,278,357,387,417,447,518,548,577,578,608,656,698,716,728,746], [148,248,357,387,417,447,448,518,578,698], [201,231,291,321,471,477,495,501,507,530,560,561,590,620,639,651,657,669,675,681,687,729,741,752], [178,291,321,358,477,507,561,590,620,621,639,657,687,699,729,741], [52,112,172,201,231,232,291,321,352,412,471,477,501,507,561,651,681,741], [112,178,232,291,321,322,412,477,507,561,621,741], [453,459,465,471,477,483,489,495,501,507,543,549,555,561,567,633,639,645,651,657,663,669,675,681,687,723,729,735,741,747,752,753]]

def st2 : List (List ℕ) := [[178,238,358,418,453,459,477,483,507,519,543,549,561,567,621,639,657,687,688,699,729,741,747,753], [172,232,352,412,453,471,477,501,507,513,543,555,561,567,615,633,651,681,682,693,723,735,741,753], [178,232,238,322,412,453,477,507,508,513,543,561,567,621,682,688,741,753], [154,214,334,394,453,459,465,483,489,525,543,549,555,567,627,633,645,663,664,705,723,735,747,753], [154,214,238,328,418,453,459,483,484,519,543,549,567,627,664,688,747,753], [154,184,214,334,364,394,453,513,525,543,555,567,585,615,627,633,634,664,682,693,705,723,735,753], [154,184,214,238,328,453,454,484,508,513,543,567,627,634,664,682,688,753], [35,125,154,184,214,334,335,364,394,425,525,585,627,634,664,705], [35,154,155,184,214,328,335,454,484,627,634,664], [189,219,279,309,369,399,495,518,530,548,560,578,590,608,620,639,657,669,675,687,698,728,729,752], [189,249,279,358,369,448,518,578,590,620,639,657,687,698,699,729], [189,219,279,309,459,465,483,489,495,518,548,549,578,608,639,645,657,663,669,675,687,729,747,752], [189,249,279,358,418,448,459,483,518,519,549,578,639,657,687,699,729,747], [69,99,189,219,248,278,279,309,369,399,518,548,578,608,698,728], [69,189,248,249,279,369,448,518,578,698], [52,82,112,172,201,202,232,261,291,352,382,412,471,531,561,651,711,741], [82,112,202,232,261,291,292,322,382,412,531,561,591,621,711,741], [23,52,53,82,112,143,172,202,232,352,382,412], [23,53,82,112,113,143,202,232,292,322,382,412], [172,202,232,352,382,412,471,513,531,543,555,561,573,603,615,651,652,670,682,693,711,723,741,753], [202,232,292,322,382,412,508,513,531,543,561,573,591,603,621,640,652,670,682,688,711,741,742,753], [53,143,172,202,232,352,353,382,412,443,513,573,615,652,682,693], [53,113,143,202,232,292,322,353,382,412,413,443,508,513,573,652,682,742], [184,214,274,304,364,394,490,513,525,543,555,573,585,603,615,634,652,664,670,682,693,723,724,753], [184,214,274,304,454,460,484,490,508,513,543,544,573,603,634,640,652,664,670,682,688,724,742,753], [184,244,274,353,364,443,513,573,585,615,634,652,682,693,694,724], [184,244,274,353,413,443,454,508,513,514,544,573,634,652,682,694,724,742], [35,95,125,184,214,274,304,335,364,394,395,425,490,525,585,634,664,724], [35,95,155,184,214,215,274,304,335,395,454,460,484,490,544,634,664,724], [35,65,95,125,184,244,274,335,364,365,395,425,585,634,694,724], [35,65,95,155,184,185,215,244,274,335,365,395,454,514,544,634,694,724], [6,35,65,95,125,126,335,365,395,425], [6,35,36,65,95,126,155,185,215,335,365,395], [201,261,291,340,400,430,471,495,530,531,561,590,639,651,669,711,729,741], [261,291,340,370,400,430,531,561,590,591,621,639,699,711,729,741], [160,220,340,400,459,465,471,489,495,531,543,549,555,561,603,639,651,669,670,711,723,729,741,753], [160,190,220,340,370,400,459,519,531,543,549,561,591,603,621,639,640,670,688,699,711,729,741,753], [160,214,220,304,394,459,465,489,490,525,543,549,555,603,664,670,723,753], [160,190,214,220,304,459,460,484,490,519,543,549,603,640,664,670,688,753], [40,100,130,189,219,279,309,340,369,399,400,430,495,530,590,639,669,729], [40,70,100,130,189,249,279,340,369,370,400,430,590,639,699,729], [40,100,160,189,219,220,279,309,340,400,459,465,489,495,549,639,669,729], [40,70,100,160,189,190,220,249,279,340,370,400,459,519,549,639,699,729], [10,40,69,99,100,130,189,219,279,309,369,399], [10,40,69,70,100,130,189,249,279,369], [23,53,82,83,113,143,202,262,292,382], [23,24,53,83,113,143], [53,83,113,143,202,262,292,353,382,383,413,443,573,652,712,742], [24,53,83,113,143,144,353,383,413,443], [244,274,353,383,413,443,514,544,573,574,604,652,694,712,724,742], [144,244,353,383,413,443,444,514,574,694], [65,95,185,215,244,274,275,305,365,395,514,544,574,604,694,724], [65,185,244,245,275,365,444,514,574,694], [6,36,65,95,96,126,185,215,275,305,365,395], [6,36,65,66,96,126,185,245,275,365], [6,7,36,66,96,126], [82,202,261,262,292,382,431,531,591,711], [202,262,292,341,382,431,531,573,591,603,640,652,670,711,712,742], [161,274,304,341,460,490,544,573,603,604,640,652,670,712,724,742], [95,161,215,274,304,305,395,460,490,544,604,724], [131,261,340,370,400,430,431,531,591,711], [41,131,160,190,220,340,341,370,400,431,531,591,603,640,670,711], [41,160,161,190,220,304,341,460,490,603,640,670], [11,40,70,100,130,131,340,370,400,430], [11,40,41,70,100,131,160,190,220,340,370,400], [10,11,40,70,100,130], [86,206,265,266,296,386,435,535,595,715], [206,266,296,345,386,435,535,577,595,607,644,656,674,715,716,746], [206,266,296,345,405,435,476,500,535,536,566,595,644,656,674,716,734,746], [266,296,345,375,405,435,536,566,595,596,626,644,704,716,734,746], [165,225,345,405,464,470,476,494,500,536,548,554,560,566,608,644,656,674,675,716,728,734,746,752], [171,225,231,315,405,470,476,500,501,536,554,560,566,614,675,681,734,752], [165,195,225,345,375,405,464,524,536,548,554,566,596,608,626,644,645,663,675,704,716,734,746,752], [195,225,285,315,375,405,501,524,536,554,566,584,596,614,626,633,645,663,675,681,704,734,735,752], [195,255,285,334,375,424,524,584,596,626,633,645,663,704,705,735], [165,278,308,345,464,494,548,577,607,608,644,656,674,716,728,746], [171,201,225,231,315,470,471,495,501,530,554,560,614,651,669,675,681,752], [52,171,172,201,231,315,352,471,501,614,651,681], [195,225,285,315,465,471,489,495,501,524,554,555,584,614,633,645,651,663,669,675,681,723,735,752], [172,285,315,352,471,501,555,584,614,615,633,651,681,693,723,735], [195,255,285,334,394,424,465,489,524,525,555,584,633,645,663,705,723,735], [255,285,334,364,394,424,525,555,584,585,615,633,693,705,723,735], [125,255,334,364,394,424,425,525,585,705], [165,219,225,309,399,464,470,494,495,530,548,554,560,608,669,675,728,752], [165,195,219,225,309,464,465,489,495,524,548,554,608,645,663,669,675,752], [99,165,219,278,308,309,399,464,494,548,608,728], [135,265,344,374,404,434,435,535,595,715], [45,135,164,194,224,344,345,374,404,435,535,595,607,644,674,715], [45,105,135,194,224,284,314,345,374,404,405,435,500,535,595,644,674,734], [45,75,105,135,194,254,284,345,374,375,405,435,595,644,704,734], [45,105,165,194,224,225,284,314,345,405,464,470,494,500,554,644,674,734], [105,171,225,284,314,315,405,470,500,554,614,734], [45,75,105,165,194,195,225,254,284,345,375,405,464,524,554,644,704,734], [75,105,195,225,254,284,285,315,375,405,524,554,584,614,704,734], [75,195,254,255,285,375,424,524,584,704], [45,164,165,194,224,308,345,464,494,607,644,674], [15,44,74,104,134,135,344,374,404,434], [15,44,45,74,104,135,164,194,224,344,374,404], [15,45,74,104,105,135,194,224,284,314,374,404], [15,45,74,75,105,135,194,254,284,374], [14,15,44,74,104,134], [28,58,87,88,118,148,207,267,297,387], [28,29,58,88,118,148], [58,88,118,148,207,267,297,358,387,388,418,448,578,657,717,747], [29,58,88,118,148,149,358,388,418,448], [58,88,118,178,207,208,238,267,297,358,388,418,477,537,567,657,717,747], [29,58,59,88,118,149,178,208,238,358,388,418], [88,118,208,238,267,297,298,328,388,418,537,567,597,627,717,747], [29,59,88,118,119,149,208,238,298,328,388,418], [178,208,238,358,388,418,477,519,537,549,561,567,579,609,621,657,658,676,688,699,717,729,747,753], [59,149,178,208,238,358,359,388,418,449,519,579,621,658,688,699], [178,208,232,238,322,477,478,502,508,537,561,567,621,658,676,682,688,753], [59,178,179,208,238,322,359,478,508,621,658,688], [208,238,298,328,388,418,484,519,537,549,567,579,597,609,627,646,658,664,676,688,717,747,748,753], [59,119,149,208,238,298,328,359,388,418,419,449,484,519,579,658,688,748], [208,238,298,328,454,478,484,502,508,537,567,568,597,627,634,646,658,664,676,682,688,736,748,753], [59,119,179,208,238,239,298,328,359,419,454,478,484,508,568,658,688,748], [155,298,328,335,454,484,568,597,627,628,634,646,664,706,736,748], [119,155,239,298,328,329,419,454,484,568,628,748], [249,279,358,388,418,448,519,549,578,579,609,657,699,717,729,747], [149,249,358,388,418,448,449,519,579,699], [202,232,292,322,472,478,496,502,508,531,561,562,591,621,640,652,658,670,676,682,688,730,742,753], [179,292,322,359,478,508,562,591,621,622,640,658,688,700,730,742], [53,113,173,202,232,233,292,322,353,413,472,478,502,508,562,652,682,742], [113,179,233,292,322,323,413,478,508,562,622,742], [454,460,466,472,478,484,490,496,502,508,544,550,556,562,568,634,640,646,652,658,664,670,676,682,688,724,730,736,742,748,753,754], [179,239,359,419,454,460,478,484,508,520,544,550,562,568,622,640,658,688,689,700,730,742,748,754], [173,233,353,413,454,472,478,502,508,514,544,556,562,568,616,634,652,682,683,694,724,736,742,754], [179,233,239,323,413,454,478,508,509,514,544,562,568,622,683,689,742,754], [155,215,335,395,454,460,466,484,490,526,544,550,556,568,628,634,646,664,665,706,724,736,748,754], [155,215,239,329,419,454,460,484,485,520,544,550,568,628,665,689,748,754], [155,185,215,335,365,395,454,514,526,544,556,568,586,616,628,634,635,665,683,694,706,724,736,754], [155,185,215,239,329,454,455,485,509,514,544,568,628,635,665,683,689,754], [36,126,155,185,215,335,336,365,395,426,526,586,628,635,665,706], [36,155,156,185,215,329,336,455,485,628,635,665], [190,220,280,310,370,400,496,519,531,549,561,579,591,609,621,640,658,670,676,688,699,729,730,753], [190,250,280,359,370,449,519,579,591,621,640,658,688,699,700,730], [190,220,280,310,460,466,484,490,496,519,549,550,579,609,640,646,658,664,670,676,688,730,748,753], [190,250,280,359,419,449,460,484,519,520,550,579,640,658,688,700,730,748], [70,100,190,220,249,279,280,310,370,400,519,549,579,609,699,729], [70,190,249,250,280,370,449,519,579,699], [53,83,113,173,202,203,233,262,292,353,383,413,472,532,562,652,712,742], [83,113,203,233,262,292,293,323,383,413,532,562,592,622,712,742], [24,53,54,83,113,144,173,203,233,353,383,413], [24,54,83,113,114,144,203,233,293,323,383,413], [173,203,233,353,383,413,472,514,532,544,556,562,574,604,616,652,653,671,683,694,712,724,742,754], [203,233,293,323,383,413,509,514,532,544,562,574,592,604,622,641,653,671,683,689,712,742,743,754], [54,144,173,203,233,353,354,383,413,444,514,574,616,653,683,694], [54,114,144,203,233,293,323,354,383,413,414,444,509,514,574,653,683,743], [185,215,275,305,365,395,491,514,526,544,556,574,586,604,616,635,653,665,671,683,694,724,725,754], [185,215,275,305,455,461,485,491,509,514,544,545,574,604,635,641,653,665,671,683,689,725,743,754], [185,245,275,354,365,444,514,574,586,616,635,653,683,694,695,725], [185,245,275,354,414,444,455,509,514,515,545,574,635,653,683,695,725,743], [36,96,126,185,215,275,305,336,365,395,396,426,491,526,586,635,665,725], [36,96,156,185,215,216,275,305,336,396,455,461,485,491,545,635,665,725], [36,66,96,126,185,245,275,336,365,366,396,426,586,635,695,725], [36,66,96,156,185,186,216,245,275,336,366,396,455,515,545,635,695,725], [7,36,66,96,126,127,336,366,396,426], [7,36,37,66,96,127,156,186,216,336,366,396], [202,262,292,341,401,431,472,496,531,532,562,591,640,652,670,712,730,742], [262,292,341,371,401,431,532,562,591,592,622,640,700,712,730,742], [161,221,341,401,460,466,472,490,496,532,544,550,556,562,604,640,652,670,671,712,724,730,742,754], [161,191,221,341,371,401,460,520,532,544,550,562,592,604,622,640,641,671,689,700,712,730,742,754], [161,215,221,305,395,460,466,490,491,526,544,550,556,604,665,671,724,754], [161,191,215,221,305,460,461,485,491,520,544,550,604,641,665,671,689,754], [41,101,131,190,220,280,310,341,370,400,401,431,496,531,591,640,670,730], [41,71,101,131,190,250,280,341,370,371,401,431,591,640,700,730], [41,101,161,190,220,221,280,310,341,401,460,466,490,496,550,640,670,730], [41,71,101,161,190,191,221,250,280,341,371,401,460,520,550,640,700,730], [11,41,70,100,101,131,190,220,280,310,370,400], [11,41,70,71,101,131,190,250,280,370], [24,54,83,84,114,144,203,263,293,383], [24,25,54,84,114,144], [54,84,114,144,203,263,293,354,383,384,414,444,574,653,713,743], [25,54,84,114,144,145,354,384,414,444], [245,275,354,384,414,444,515,545,574,575,605,653,695,713,725,743], [145,245,354,384,414,444,445,515,575,695], [66,96,186,216,245,275,276,306,366,396,515,545,575,605,695,725], [66,186,245,246,276,366,445,515,575,695], [7,37,66,96,97,127,186,216,276,306,366,396], [7,37,66,67,97,127,186,246,276,366], [7,8,37,67,97,127], [83,203,262,263,293,383,432,532,592,712], [203,263,293,342,383,432,532,574,592,604,641,653,671,712,713,743], [162,275,305,342,461,491,545,574,604,605,641,653,671,713,725,743], [96,162,216,275,305,306,396,461,491,545,605,725], [132,262,341,371,401,431,432,532,592,712], [42,132,161,191,221,341,342,371,401,432,532,592,604,641,671,712], [42,161,162,191,221,305,342,461,491,604,641,671], [12,41,71,101,131,132,341,371,401,431], [12,41,42,71,101,132,161,191,221,341,371,401], [11,12,41,71,101,131], [87,207,266,267,297,387,436,536,596,716], [207,267,297,346,387,436,536,578,596,608,645,657,675,716,717,747], [207,267,297,346,406,436,477,501,536,537,567,596,645,657,675,717,735,747], [267,297,346,376,406,436,537,567,596,597,627,645,705,717,735,747], [166,226,346,406,465,471,477,495,501,537,549,555,561,567,609,645,657,675,676,717,729,735,747,753], [172,226,232,316,406,471,477,501,502,537,555,561,567,615,676,682,735,753], [166,196,226,346,376,406,465,525,537,549,555,567,597,609,627,645,646,664,676,705,717,735,747,753], [196,226,286,316,376,406,502,525,537,555,567,585,597,615,627,634,646,664,676,682,705,735,736,753]]

def st3 : List (List ℕ) := [[196,256,286,335,376,425,525,585,597,627,634,646,664,705,706,736], [166,279,309,346,465,495,549,578,608,609,645,657,675,717,729,747], [172,202,226,232,316,471,472,496,502,531,555,561,615,652,670,676,682,753], [53,172,173,202,232,316,353,472,502,615,652,682], [196,226,286,316,466,472,490,496,502,525,555,556,585,615,634,646,652,664,670,676,682,724,736,753], [173,286,316,353,472,502,556,585,615,616,634,652,682,694,724,736], [196,256,286,335,395,425,466,490,525,526,556,585,634,646,664,706,724,736], [256,286,335,365,395,425,526,556,585,586,616,634,694,706,724,736], [126,256,335,365,395,425,426,526,586,706], [166,220,226,310,400,465,471,495,496,531,549,555,561,609,670,676,729,753], [166,196,220,226,310,465,466,490,496,525,549,555,609,646,664,670,676,753], [100,166,220,279,309,310,400,465,495,549,609,729], [136,266,345,375,405,435,436,536,596,716], [46,136,165,195,225,345,346,375,405,436,536,596,608,645,675,716], [46,106,136,195,225,285,315,346,375,405,406,436,501,536,596,645,675,735], [46,76,106,136,195,255,285,346,375,376,406,436,596,645,705,735], [46,106,166,195,225,226,285,315,346,406,465,471,495,501,555,645,675,735], [106,172,226,285,315,316,406,471,501,555,615,735], [46,76,106,166,195,196,226,255,285,346,376,406,465,525,555,645,705,735], [76,106,196,226,255,285,286,316,376,406,525,555,585,615,705,735], [76,196,255,256,286,376,425,525,585,705], [46,165,166,195,225,309,346,465,495,608,645,675], [16,45,75,105,135,136,345,375,405,435], [16,45,46,75,105,136,165,195,225,345,375,405], [16,46,75,105,106,136,195,225,285,315,375,405], [16,46,75,76,106,136,195,255,285,375], [15,16,45,75,105,135], [29,59,88,89,119,149,208,268,298,388], [59,89,119,149,208,268,298,359,388,389,419,449,579,658,718,748], [59,89,119,179,208,209,239,268,298,359,389,419,478,538,568,658,718,748], [89,119,209,239,268,298,299,329,389,419,538,568,598,628,718,748], [89,209,268,269,299,389,438,538,598,718], [179,209,239,359,389,419,478,520,538,550,562,568,580,610,622,658,659,677,689,700,718,730,748,754], [179,209,233,239,323,478,479,503,509,538,562,568,622,659,677,683,689,754], [209,239,299,329,389,419,485,520,538,550,568,580,598,610,628,647,659,665,677,689,718,748,749,754], [209,239,299,329,455,479,485,503,509,538,568,569,598,628,635,647,659,665,677,683,689,737,749,754], [209,269,299,348,389,438,538,580,598,610,647,659,677,718,719,749], [209,269,299,348,408,438,479,503,538,539,569,598,647,659,677,719,737,749], [269,299,348,378,408,438,539,569,598,599,629,647,707,719,737,749], [139,269,348,378,408,438,439,539,599,719], [156,299,329,336,455,485,569,598,628,629,635,647,665,707,737,749], [250,280,359,389,419,449,520,550,579,580,610,658,700,718,730,748], [203,233,293,323,473,479,497,503,509,532,562,563,592,622,641,653,659,671,677,683,689,731,743,754], [54,114,174,203,233,234,293,323,354,414,473,479,503,509,563,653,683,743], [455,461,467,473,479,485,491,497,503,509,545,551,557,563,569,635,641,647,653,659,665,671,677,683,689,725,731,737,743,749,754,755], [174,234,354,414,455,473,479,503,509,515,545,557,563,569,617,635,653,683,684,695,725,737,743,755], [168,228,348,408,467,473,479,497,503,539,551,557,563,569,611,647,659,677,678,719,731,737,749,755], [174,228,234,318,408,473,479,503,504,539,557,563,569,617,678,684,737,755], [168,198,228,348,378,408,467,527,539,551,557,569,599,611,629,647,648,666,678,707,719,737,749,755], [198,228,288,318,378,408,504,527,539,557,569,587,599,617,629,636,648,666,678,684,707,737,738,755], [49,139,168,198,228,348,349,378,408,439,539,599,611,648,678,719], [49,109,139,198,228,288,318,349,378,408,409,439,504,539,599,648,678,738], [156,216,336,396,455,461,467,485,491,527,545,551,557,569,629,635,647,665,666,707,725,737,749,755], [156,186,216,336,366,396,455,515,527,545,557,569,587,617,629,635,636,666,684,695,707,725,737,755], [49,79,109,139,198,258,288,349,378,379,409,439,599,648,708,738], [20,49,79,109,139,140,349,379,409,439], [198,258,288,337,378,427,527,587,599,629,636,648,666,707,708,738], [37,127,156,186,216,336,337,366,396,427,527,587,629,636,666,707], [191,221,281,311,371,401,497,520,532,550,562,580,592,610,622,641,659,671,677,689,700,730,731,754], [191,221,281,311,461,467,485,491,497,520,550,551,580,610,641,647,659,665,671,677,689,731,749,754], [168,281,311,348,467,497,551,580,610,611,647,659,677,719,731,749], [71,101,191,221,250,280,281,311,371,401,520,550,580,610,700,730], [54,84,114,174,203,204,234,263,293,354,384,414,473,533,563,653,713,743], [25,54,55,84,114,145,174,204,234,354,384,414], [174,204,234,354,384,414,473,515,533,545,557,563,575,605,617,653,654,672,684,695,713,725,743,755], [55,145,174,204,234,354,355,384,414,445,515,575,617,654,684,695], [174,204,228,234,318,473,474,498,504,533,557,563,617,654,672,678,684,755], [55,174,175,204,234,318,355,474,504,617,654,684], [198,228,288,318,468,474,492,498,504,527,557,558,587,617,636,648,654,666,672,678,684,726,738,755], [175,288,318,355,474,504,558,587,617,618,636,654,684,696,726,738], [49,109,169,198,228,229,288,318,349,409,468,474,498,504,558,648,678,738], [109,175,229,288,318,319,409,474,504,558,618,738], [186,216,276,306,366,396,492,515,527,545,557,575,587,605,617,636,654,666,672,684,695,725,726,755], [186,246,276,355,366,445,515,575,587,617,636,654,684,695,696,726], [49,79,109,169,198,199,229,258,288,349,379,409,468,528,558,648,708,738], [79,109,199,229,258,288,289,319,379,409,528,558,588,618,708,738], [20,49,50,79,109,140,169,199,229,349,379,409], [20,50,79,109,110,140,199,229,289,319,379,409], [198,258,288,337,397,427,468,492,527,528,558,587,636,648,666,708,726,738], [258,288,337,367,397,427,528,558,587,588,618,636,696,708,726,738], [37,97,127,186,216,276,306,337,366,396,397,427,492,527,587,636,666,726], [37,67,97,127,186,246,276,337,366,367,397,427,587,636,696,726], [20,50,79,80,110,140,199,259,289,379], [20,21,50,80,110,140], [79,199,258,259,289,379,428,528,588,708], [128,258,337,367,397,427,428,528,588,708], [8,37,67,97,127,128,337,367,397,427], [203,263,293,342,402,432,473,497,532,533,563,592,641,653,671,713,731,743], [162,222,342,402,461,467,473,491,497,533,545,551,557,563,605,641,653,671,672,713,725,731,743,755], [168,222,228,312,402,467,473,497,498,533,551,557,563,611,672,678,731,755], [168,198,222,228,312,467,468,492,498,527,551,557,611,648,666,672,678,755], [49,168,169,198,228,312,349,468,498,611,648,678], [162,216,222,306,396,461,467,491,492,527,545,551,557,605,666,672,725,755], [42,102,132,191,221,281,311,342,371,401,402,432,497,532,592,641,671,731], [42,102,162,191,221,222,281,311,342,402,461,467,491,497,551,641,671,731], [102,168,222,281,311,312,402,467,497,551,611,731], [12,42,71,101,102,132,191,221,281,311,371,401], [88,208,267,268,298,388,437,537,597,717], [208,268,298,347,388,437,537,579,597,609,646,658,676,717,718,748], [208,268,298,347,407,437,478,502,537,538,568,597,646,658,676,718,736,748], [268,298,347,377,407,437,538,568,597,598,628,646,706,718,736,748], [138,268,347,377,407,437,438,538,598,718], [167,227,347,407,466,472,478,496,502,538,550,556,562,568,610,646,658,676,677,718,730,736,748,754], [173,227,233,317,407,472,478,502,503,538,556,562,568,616,677,683,736,754], [167,197,227,347,377,407,466,526,538,550,556,568,598,610,628,646,647,665,677,706,718,736,748,754], [197,227,287,317,377,407,503,526,538,556,568,586,598,616,628,635,647,665,677,683,706,736,737,754], [48,138,167,197,227,347,348,377,407,438,538,598,610,647,677,718], [48,108,138,197,227,287,317,348,377,407,408,438,503,538,598,647,677,737], [48,78,108,138,197,257,287,348,377,378,408,438,598,647,707,737], [19,48,78,108,138,139,348,378,408,438], [197,257,287,336,377,426,526,586,598,628,635,647,665,706,707,737], [167,280,310,347,466,496,550,579,609,610,646,658,676,718,730,748], [173,203,227,233,317,472,473,497,503,532,556,562,616,653,671,677,683,754], [54,173,174,203,233,317,354,473,503,616,653,683], [197,227,287,317,467,473,491,497,503,526,556,557,586,616,635,647,653,665,671,677,683,725,737,754], [174,287,317,354,473,503,557,586,616,617,635,653,683,695,725,737], [48,108,168,197,227,228,287,317,348,408,467,473,497,503,557,647,677,737], [108,174,228,287,317,318,408,473,503,557,617,737], [48,78,108,168,197,198,228,257,287,348,378,408,467,527,557,647,707,737], [78,108,198,228,257,287,288,318,378,408,527,557,587,617,707,737], [19,48,49,78,108,139,168,198,228,348,378,408], [19,49,78,108,109,139,198,228,288,318,378,408], [197,257,287,336,396,426,467,491,526,527,557,586,635,647,665,707,725,737], [257,287,336,366,396,426,527,557,586,587,617,635,695,707,725,737], [19,49,78,79,109,139,198,258,288,378], [19,20,49,79,109,139], [78,198,257,258,288,378,427,527,587,707], [127,257,336,366,396,426,427,527,587,707], [167,221,227,311,401,466,472,496,497,532,550,556,562,610,671,677,730,754], [167,197,221,227,311,466,467,491,497,526,550,556,610,647,665,671,677,754], [48,167,168,197,227,311,348,467,497,610,647,677], [101,167,221,280,310,311,401,466,496,550,610,730], [137,267,346,376,406,436,437,537,597,717], [47,137,166,196,226,346,347,376,406,437,537,597,609,646,676,717], [47,107,137,196,226,286,316,347,376,406,407,437,502,537,597,646,676,736], [47,77,107,137,196,256,286,347,376,377,407,437,597,646,706,736], [18,47,77,107,137,138,347,377,407,437], [47,107,167,196,226,227,286,316,347,407,466,472,496,502,556,646,676,736], [107,173,227,286,316,317,407,472,502,556,616,736], [47,77,107,167,196,197,227,256,286,347,377,407,466,526,556,646,706,736], [77,107,197,227,256,286,287,317,377,407,526,556,586,616,706,736], [18,47,48,77,107,138,167,197,227,347,377,407], [18,48,77,107,108,138,197,227,287,317,377,407], [18,48,77,78,108,138,197,257,287,377], [18,19,48,78,108,138], [77,197,256,257,287,377,426,526,586,706], [47,166,167,196,226,310,347,466,496,609,646,676], [17,46,76,106,136,137,346,376,406,436], [17,46,47,76,106,137,166,196,226,346,376,406], [17,47,76,106,107,137,196,226,286,316,376,406], [17,47,76,77,107,137,196,256,286,376], [17,18,47,77,107,137], [16,17,46,76,106,136]]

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

def co0 : List (List (List ℕ) × ℕ) := [([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,128],[18,77,138,377],[47,107,137,196,286,376],[158,338,457,487,637,667],[200,260,290,429,529,589]],0x520540534564634624614514431), ([[0,89],[38,128,187,217,338,367,397,428,528,588,637,667],[150,210,234,324,414,455,479,480,509,515,545,563,569,623,660,684,743,755],[162,222,342,402,533,605,672,713],[185,215,365,395,514,526,544,556,586,616,635,665,683,694,724,754],[256,706],[258,337,427,708]],0x320340460260650615635632634613341461451501453), ([[30,179,209,239,330,622,689],[161,221,341,401,532,604,640,671,712,730],[173,233,616],[203,293,323,473,479,497,503,509,562,563,592,641,653,659,677,683,731,743],[454,460,466,472,478,484,490,496,502,508,544,550,556,568,634,646,652,658,664,670,676,682,688,724,736,742,748,753,754]],0x432413403320), ([[0,30,89,90,120,209,299,389],[36,155,156,185,215,329,455,485,628,665],[60,180,269,270,360,599,719],[77,107,256,286,377,407,706,736],[178,208,238,322,478,508,621,658,688],[197,257,287,336,426,526,586,635,707,737],[348,408,438,539,569,598,647,749]],0x432462634423362352302412463453251653513561625), ([[0,89,120,389],[150,180,210,330,360,390,479,521,539,551,563,569,611,623,630,659,678,701,719,731,749,755],[240,349,439,690],[241,350,380,410,440,511,571,691],[252,282,331,421,581,702,732],[324,450,480,660]],0x310321352513150140351421452251542), ([[0,30,60,90,120],[2,61],[14,73,103,134,373,403],[18,77,107,138,377,407],[20,49,79,109,349,379,409],[24,83,144,383],[26,56,85,115,146,205,235,385,415],[32,62,92,122,181,241,271,332,361,362,392,422,582,631,691,721],[50,140,169,199,229,350,440,510,570,612,649,679,690],[168,228,348,408,467,473,497,503,557,647,677,737],[192,252,331,421,581,630,702,732],[222,282,312,372,402,498,521,533,551,563,593,611,623,642,660,672,678,701,731,755]],0xa80a78a07790a909606808b0b688368038707a0a60790950843b484936939a6a96a799759479b4b244525727828424a27627959b5b255a2a12a71a677969377139b7947482321b94a14a48ab7ab69b6b265125717853922a19b0936b92ab19b3ba9847), ([[150,330,479,509,563,623,641,659,689,701,731],[263,293,342,432,592,713],[275,305,461,491,545,574,604,653,671,725,743]],0x210), ([[0,30,89,90,120,209,299,389],[4,33,63,93,124,333,363,393],[6,126],[22,142],[34,183,334,633],[172,285,315,352,471,501,555,584,614,615,651,681,693,723,735],[194,224,314,464,470,488,494,500,553,583,613,644,650,668,674,680,751],[241,350,440,691],[254,284,423,523,524,554,632,662,704,722,734]],0x650530360650580870740764640674847714724732342683452412840450645684786845864543514), ([[30,179,209,239,323,479,509,622,659],[150,210,330,390,455,461,485,521,545,551,563,569,623,641,660,689,701,731,743,749,755],[156,629],[355,445,515,575,617,654,684,695]],0x310320312301120), ([[0,30,89,90,120,209,299],[119,239,268,298,329,389,419,538,568,628,718,748],[156,455,569,629],[174,234,473,563,755],[198,228,288,318,468,474,492,498,504,527,557,558,587,617,636,648,654,666,672,678,684,726,738],[269,438,598]],0x431421201250451534523), ([[0],[9,39,68,98,99,129,188,218,278,308,368,398],[14,43,73,103],[69,248,369,698],[164,277,307,344,463,493,547,576,606,607,643,673,715],[176,236,356,416,475,517,559,565,655,697,727,745],[230,320,476,500,506,619,656,674,680,686,751]],0x650630613341401420450530350543452651560564), ([[30,179,209,239,330,659],[173],[203,233,293,323,383,413,509,514,544,562,574,592,604,622,641,653,671,683,689,743,754],[262,292,341,401,431,532,591,640,712,742],[454,460,466,472,478,484,490,496,502,508,550,556,568,634,646,652,658,664,670,676,682,688,724,730,736,748,753]],0x432412402210312410), ([[0],[213],[428],[601]],0x320310), ([[0],[175],[260],[619]],0x320310), ([[0],[153],[428],[601]],0x320310), ([[0],[5],[247],[445]],0x320210130320), ([[0,30,89,90,120,209,299,389],[14,43,73,103],[158,338,457,487,541,601,637,649,667,709,721,739],[170,200,230,469,529,553,559,613,650,668,680,751],[172,232,471,477,501,561,567,615,682,735,753],[196,226,286,316,525,555,585],[255,285,424,584]],0x621652251542462532502651641560540652632561654), ([[150,210,330,390,479,521,623,659,701],[156,216,569,629,755],[168,228,611],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750],[455,461,467,473,485,491,497,503,509,545,551,557,563,635,641,647,653,665,671,677,683,689,725,731,737,743,749,754]],0x430423413), ([[0],[155],[622]],0x210), ([[0],[176],[259],[436]],0x321302), ([[0,30,90,120],[2,31,61,91],[14,73,134,373],[34,94,154,214,334,394,543,633],[142,381,442],[152,451],[183,213,273,303,453,459,483,489,507,512,542,572,602,639,651,663,669,681,687,723,741,752],[338,428,528,588,600,637,667,708]],0x730723762756320240753642452625352542543514421632342462563645634), ([[30],[250],[268]],0x210), ([[150],[263],[617]],0x210), ([[0,89],[6,65,126,365],[158,212,218,302,488,541,601,662,668,751],[187,217,277,307,457,463,481,487,493,516,546,547,606,637,643,655,661,667,673,685,727,745,750],[188,278,517,577],[192,252,282,462,522,552,642,702,732],[247,446,576]],0x641431321241451504530360361534563543463423362642), ([[30],[421],[439]],0x210), ([[60],[250],[268]],0x210), ([[150],[245],[263]],0x210), ([[240],[252],[281]],0x210), ([[240],[252],[563]],0x210), ([[240],[252],[551]],0x210), ([[150],[252],[540]],0x210), ([[240],[288],[299]],0x210), ([[30],[250],[298]],0x210), ([[210],[276],[600]],0x210), ([[150],[252],[281]],0x210), ([[150],[211],[252]],0x210), ([[240],[252],[755]],0x210), ([[240],[252],[666]],0x210), ([[240],[252],[684]],0x210), ([[240],[252],[337]],0x210), ([[0],[2],[245],[622]],0x321302), ([[0],[249],[357],[626]],0x310120230321), ([[0],[150],[263],[440]],0x321301), ([[240],[288],[551]],0x210), ([[240],[242],[260],[447]],0x321302), ([[150],[282],[540]],0x210), ([[60],[156],[623]],0x210), ([[30],[331],[439]],0x210), ([[150],[246],[354],[628]],0x321301), ([[150],[252],[349]],0x210), ([[0],[249],[261],[436]],0x320210130321), ([[0],[7],[259],[436]],0x321302), ([[0,30,89,90,120,209,389],[2,61,122,361],[8,67,128,367],[10,69,130,369],[20,79,140,379],[60,299,330,360,390,420,580,659,749],[119,268,298,419,718,748],[131,340,370,400,430],[164,194,224,344,374,404],[170,200,230,350,380,410],[269,348,438,719],[284,314,470,500,554,734]],0xb92ba2a122616426146313919a1a71a67a47651531b499a4a64a566355939a5ab9a69b5a9b6a84a688365a3a376a3ab3b6ab868068a0a18a57876b939637366939434634535044606a4b06b50ba5b1ab81a38926602250603350605a535a3), ([[240],[337],[624]],0x210), ([[0],[622],[628]],0x210), ([[270],[563],[624]],0x210), ([[30],[331],[629]],0x210), ([[0],[164],[303],[601]],0x320210231), ([[0],[155],[436],[443]],0x310320312201130), ([[240],[252],[427],[622]],0x320312201301)]

def co1 : List (List (List ℕ) × ℕ) := [([[240],[288],[350],[428]],0x321201), ([[150],[276],[444],[624]],0x321302), ([[150],[409],[624]],0x210), ([[150],[349],[624]],0x210), ([[150],[624],[666]],0x210), ([[0],[164],[213],[601]],0x320210130320), ([[150],[252],[439],[617]],0x321201), ([[0],[155],[261],[436]],0x320210), ([[0],[245],[263],[622]],0x321301), ([[0,89,120,389],[31,121,150,180,210,330,360,390],[50,140,350,440],[151,324,331,450,480,623,630,660],[158,301,338,457,487,600,637,667],[240,690]],0x321201251541431524130), ([[0],[3],[252],[439]],0x310120), ([[0],[4],[151],[440]],0x320210), ([[0],[249],[436],[603]],0x310120231), ([[150],[156],[444],[624]],0x321302), ([[150],[359],[628]],0x210), ([[210],[246],[600]],0x210), ([[60],[268],[622]],0x210), ([[30],[421],[629]],0x210), ([[150],[444],[558],[624]],0x321201130), ([[150],[186],[628]],0x210), ([[150],[211],[282]],0x210), ([[150],[161],[263],[628]],0x310120), ([[240],[247],[434],[445]],0x310120231), ([[0],[252],[261],[429]],0x321301), ([[0,30,89,120,209,389],[39,69,99,188,248,278,339,369,638,698],[138,377,407,438,538,598],[154,214,453,543,567,627,664,753],[176,206,236,475,535,559,565,619,656,674,686,751],[189,219,399,518,530,548,560,590,620,639,669,687,728,752],[290,320,506,589,740]],0x432312251241452502510160560640650453530563513564514645), ([[150],[246],[444],[624]],0x321302), ([[150],[216],[628]],0x210), ([[150],[191],[628]],0x210), ([[150],[371],[628]],0x210), ([[240],[563],[624]],0x210), ([[240],[551],[624]],0x210), ([[240],[521],[624]],0x210), ([[0,30,89,119,120,209,239,389,419],[8,67],[12,42,71,132,191,371],[18,47,77,107,347,407],[48,138,197,348,377,438,598,647],[49,109,198,228,288,318,349,409,504,648,678,738],[128,258,337,367,397,427,428,528,588,708],[150,210,234,324,480,563,569,623,660,684,755],[169,229,468,552,558,612,679,750],[174,354,414,473,479,503,509,653,683,743],[241,271,350,440,570,649,691,721],[253,283,332,392,422,523,553,582,631,703,733]],0x8428148212414a2a646044808348036808908606505a0a101606505a0590540461654826652695625a565a2a959859a8a19a848a0615534582a828b2ba2a828a24818b1a81430a898948924319589788a7ba1b8ab58a58), ([[30,60,90,120,209,269,299,360,389,390,420,580,719,749],[81,111,260,290,381,411,710,740],[150,330,479,623,659,701],[166,226,465,555],[168,467,551,611],[201,231,291,321,507,530,560,590,620,639,651,669,681,687,741,752],[263,293,342,402,432,533,563,592,641,713,731,743],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750,755]],0x754735713721261651645605520524703320532302360643763724762702640620746624260), ([[0],[3],[241],[263],[622]],0x431401120240432), ([[240],[281],[438]],0x210), ([[0],[80],[176],[436]],0x321301), ([[150],[263],[431],[438]],0x321302210), ([[0],[177],[249],[443]],0x321301320210), ([[0],[245],[252],[569]],0x210130320312), ([[30],[151],[629]],0x210), ([[240],[624],[684]],0x210), ([[240],[624],[755]],0x210), ([[240],[624],[666]],0x210), ([[0],[8],[600],[628]],0x310120), ([[0],[180],[276],[600]],0x310120230), ([[150],[540],[605]],0x210), ([[150],[246],[628],[671]],0x321301120), ([[240],[252],[446],[515]],0x210230312301), ([[30],[245],[263],[439]],0x321302310120), ([[180],[246],[264],[440]],0x321302310120), ([[150],[342],[527],[624]],0x320210), ([[0],[175],[425],[447],[628]],0x431321301340423342403), ([[0],[33],[158],[324]],0x310120), ([[0],[245],[432],[629]],0x310120231), ([[0],[3],[150],[252]],0x310120), ([[0],[155],[439],[447]],0x321301), ([[240],[252],[604],[629]],0x321301), ([[150],[349],[438]],0x210), ([[150],[242],[263],[440]],0x321302)]

def co2 : List (List (List ℕ) × ℕ) := [([[0],[155],[436],[603]],0x310120231), ([[0],[176],[248],[626]],0x320310120), ([[0],[150],[282],[600]],0x320310), ([[0],[246],[600],[628]],0x310120), ([[150],[156],[252],[604]],0x321302), ([[150],[162],[371]],0x210), ([[0],[519],[622]],0x210), ([[0],[245],[421],[439]],0x210130320), ([[150],[281],[628]],0x210), ([[0],[9],[175],[241]],0x320210), ([[150],[432],[438],[540]],0x210231301302), ([[150],[281],[438]],0x210), ([[0],[180],[420],[440]],0x321301), ([[0],[241],[432],[439]],0x310120231302310), ([[0],[177],[249],[626]],0x320210310120), ([[0],[7],[259],[346]],0x321302), ([[0,30,89,90,120,209,299,389],[2,61],[154,214,453,543,567,627,664],[172,232,471,555,561,615,682,753],[198,258,288,648,708,738],[208,238,298,328,454,478,484,508,568,658,688,748],[241,271,350,440,570,649,691,721],[459,483,489,507,633,639,651,663,669,681,687,723,741,752]],0x741704460650615571731530750520735725523), ([[0],[153],[308],[601]],0x310120), ([[0],[170],[235],[619]],0x320210), ([[0],[170],[175],[619]],0x320210), ([[0],[11],[166],[428]],0x320312), ([[150],[256],[263],[431]],0x321301320), ([[240],[444],[617],[622]],0x321302), ([[0],[177],[249],[447]],0x210230), ([[240],[251],[528],[628]],0x321301201120), ([[0],[245],[252],[629]],0x210130320312), ([[0],[166],[430],[519]],0x210230), ([[0],[180],[246],[600]],0x310120230), ([[150],[263],[305]],0x210), ([[240],[249],[359],[438]],0x321302), ([[150],[252],[306],[604]],0x321301), ([[0],[180],[440],[600]],0x310120), ([[150],[252],[558],[604]],0x321302310), ([[0],[31],[276],[600]],0x310120230), ([[0],[276],[539],[600]],0x320210130), ([[0],[180],[354],[622]],0x321201130), ([[30],[275],[447],[629]],0x320210231130), ([[150],[245],[432],[612]],0x321301201120), ([[150],[438],[618],[671]],0x321302210), ([[0],[156],[386],[434],[523],[618]],0x321251541431301320250540420542), ([[240],[289],[427],[607]],0x321302210), ([[150],[628],[666]],0x210), ([[240],[289],[431],[613]],0x321302210231130), ([[240],[341],[352],[620]],0x320310120230231), ([[150],[245],[422],[432]],0x321301), ([[0],[159],[241],[263],[622]],0x421231342402), ([[150],[254],[262],[319],[613]],0x420210241432), ([[150],[229],[254],[262],[613]],0x430320342413), ([[60],[177],[251],[259],[610]],0x431321342403), ([[0],[3],[158],[439]],0x310120), ([[0],[4],[73],[154],[264],[623]],0x532513321302201250510541521), ([[240],[251],[438],[605]],0x321201), ([[150],[263],[425],[431]],0x321302210310), ([[0],[243],[266],[620]],0x321301), ([[0],[241],[252],[439]],0x321302310), ([[0,30,89,90,120,209,299,389],[2,32,92,122],[18,48,108,138,197,287],[37,127,156,186,216,336,337,366,396,427,527,587,629,636,666,707],[77,107,256,286,377,407,706],[155,215,335,395,454,460,466,484,490,526,544,550,556,568,628,634,646,664,665,724,736,748,754],[172,232,412,453,471,477,501,507,513,543,555,561,567,615,651,681,682,735,741,753],[183,243,273,352,442,512,572,633,693,723],[257,426,586],[540,552,600,667,720,750]],0x975937753785837743714761945984413491954904461481421231674764624381935983543845524843342483), ([[0,89,120,389],[38,128,187,338,367,428,588,637],[166,226,346,406,465,471,495,501,537,549,555,561,645,675,676,717,729,735,747,753],[172,232,352,412,513,543,615,651,693,723,741],[178,238,358,418,477,519,567,621,657,688,699],[180,240,270,349,439,539,599,630,648,678,690,720],[184,214,274,304,490,573,603,634,652,664,670,682,724],[227,317,407,503,538,556,568,616,677,683,736,754],[246,276,355,445,575,654,696,726],[280,310,496,579,609,658,730],[282,312,581,611]],0x8727427848a7a97a29a52a39a23a122518248525a2a42a32241792732532a02230390392963943), ([[150],[431],[449],[604]],0x310120), ([[30],[425],[443],[628]],0x321302), ([[30],[251],[263],[610]],0x321302)]

def co3 : List (List (List ℕ) × ℕ) := [([[0],[249],[267],[626]],0x321301120), ([[60],[246],[264],[623]],0x321301), ([[240],[252],[629],[671]],0x320310321), ([[150],[425],[443],[628]],0x321302), ([[240],[252],[532],[629]],0x320210231), ([[240],[252],[275],[629]],0x321301), ([[180],[247],[259],[606]],0x310120230), ([[240],[252],[383],[629]],0x320210231301), ([[240],[252],[293],[629]],0x321201), ([[240],[245],[252],[629]],0x321302), ([[150],[243],[265],[305],[624]],0x431321301140342403), ([[150],[384],[604]],0x210), ([[150],[432],[510],[605]],0x321201230), ([[150],[409],[432],[605]],0x321201130), ([[150,330,479,509,623,659,689,701,731],[263,293,342,402,432,533,592,713,743],[461,467,473,491,497,545,551,557,563,641,653,671,725,755]],0x210), ([[0],[245],[432],[439]],0x210130320312), ([[240],[438],[551]],0x210), ([[240],[438],[563]],0x210), ([[0],[3],[150],[158]],0x310120), ([[0],[176],[248],[333]],0x320310120), ([[0],[153],[176],[248]],0x320210130), ([[0],[151],[302],[440]],0x310120), ([[0],[240],[245],[622]],0x320210231130), ([[150],[162],[420],[600]],0x321301), ([[240],[247],[434],[601]],0x310120231), ([[0],[245],[257],[622]],0x321301), ([[240],[247],[259],[624]],0x321301), ([[240],[247],[258],[445]],0x321302), ([[150],[282],[337],[446]],0x310320312201), ([[150],[157],[282],[446]],0x320310321201), ([[30],[173],[275],[439]],0x321301320210), ([[150],[186],[282],[446]],0x320310321201), ([[30],[155],[421],[603]],0x320310), ([[60],[268],[324],[618]],0x320310), ([[150],[282],[446],[600]],0x210230312301), ([[0],[155],[421],[603]],0x320310), ([[0],[180],[282],[600]],0x320310), ([[150],[204],[434],[444]],0x321302), ([[0],[31],[246],[600]],0x310120230), ([[0],[246],[539],[600]],0x320210130), ([[240],[528],[660]],0x210), ([[240],[660],[667]],0x210), ([[150],[263],[275]],0x210), ([[0],[7],[166],[259]],0x321302), ([[0,30,89,120,209,389],[22,142],[46,76,106,166,195,226,255,285,346,376,406,465,525,645,705],[151,211,331,391,450,522,540,552,564,624,630,661,702,720,732,750],[160,214,220,304,459,490,543,549,603,664,670,753],[186,216,276,306,456,462,480,486,492,515,545,546,575,605,636,642,654,660,666,672,684,726,744,755],[196,286,316,585,615],[240,690],[334,394,555,633,723,735]],0x865635583683873847835803843473784817370821827762603680310613371), ([[0],[5],[158],[422]],0x321201), ([[150],[312],[540]],0x210), ([[150],[263],[341],[628]],0x320210), ([[240],[337],[348]],0x210), ([[240],[289],[427],[624]],0x320210), ([[0],[9],[175],[440]],0x320210), ([[0],[9],[360],[601]],0x321302310120), ([[0],[9],[67],[628]],0x320210), ([[0],[240],[293],[628]],0x321302201230), ([[0],[174],[352],[620],[622]],0x431403423), ([[0],[9],[162],[426]],0x321201), ([[0],[176],[528],[601],[663]],0x432412402430320), ([[270],[342],[515],[610]],0x310120), ([[0],[186],[270],[628]],0x321302), ([[0],[180],[294],[440]],0x321301)]

def co4 : List (List (List ℕ) × ℕ) := [([[0],[10],[155],[629]],0x321201), ([[150],[162],[540]],0x210), ([[150],[156],[600],[605]],0x321302), ([[0],[288],[622],[660]],0x321201130), ([[0],[210],[288],[622]],0x321302210), ([[150],[251],[438],[618]],0x321302201), ([[0],[210],[282],[600]],0x320310), ([[0],[177],[249],[436]],0x310120), ([[240],[250],[348],[427]],0x320310), ([[0],[6],[174],[438],[618],[620]],0x532503510130140431542504430423), ([[150],[162],[186]],0x210), ([[0],[180],[204],[440]],0x321301), ([[0],[180],[444],[622]],0x320210231130), ([[150],[162],[446],[600]],0x210230312301), ([[0],[155],[447],[629]],0x321201), ([[270],[330],[515]],0x210), ([[0],[150],[162],[600]],0x320310), ([[150],[354],[438],[618]],0x321302301), ([[0],[156],[174],[438],[618]],0x310140431430423), ([[0],[158],[303],[372]],0x321201302), ([[180],[276],[446],[600]],0x310120), ([[0],[240],[515],[622]],0x210130), ([[0],[9],[175],[613]],0x320210), ([[0],[241],[439],[618]],0x321301120), ([[0],[248],[289],[602]],0x310320210231), ([[0],[248],[259],[602]],0x310320210231), ([[0],[155],[421],[439]],0x321201130320), ([[0],[33],[278],[602]],0x320310), ([[0],[278],[289],[602]],0x310320210231), ([[0],[259],[278],[602]],0x210130320231), ([[150],[162],[276],[600]],0x321301), ([[0],[156],[168],[286],[618]],0x210140431430423), ([[150],[258],[355],[422],[434]],0x431421401120), ([[150],[155],[263],[427],[439]],0x432412402201), ([[30],[155],[263],[427],[439]],0x432412402201), ([[150],[258],[422],[434],[533]],0x431321301140), ([[150],[258],[422],[434],[672]],0x431321301140), ([[150],[186],[282],[606]],0x321201), ([[30],[173],[275],[629]],0x210230), ([[150],[157],[282],[606]],0x321201), ([[150],[282],[337],[606]],0x321201), ([[150],[282],[301],[606]],0x321201), ([[150],[282],[600],[606]],0x321201), ([[150],[252],[666]],0x210), ([[0],[12],[150],[348],[600]],0x321341403401420), ([[0],[12],[180],[348],[600]],0x420210231341403401420), ([[0],[12],[210],[348],[600]],0x420210231341403401420), ([[0],[12],[31],[348],[600]],0x420210231341403401420), ([[150],[250],[298],[332],[600]],0x431421402), ([[150],[285],[349],[427],[609]],0x431423402), ([[240],[277],[288],[352],[620]],0x430420412), ([[240],[247],[288],[352],[620]],0x430420412), ([[0],[156],[445],[600]],0x321302), ([[150],[248],[349],[628]],0x310321201130230), ([[150],[248],[439],[628]],0x310321201130230), ([[30],[305],[447],[629]],0x320210231130), ([[0],[166],[249],[447]],0x320310321), ([[60],[168],[242],[250],[266],[601]],0x531503320312521241432403420250), ([[30],[311],[423],[439],[447],[620]],0x530513301340413421432302240450), ([[150],[161],[243],[265],[624]],0x421231342402)]

def co5 : List (List (List ℕ) × ℕ) := [([[150],[262],[359]],0x210), ([[150],[252],[305],[443]],0x320210), ([[150],[252],[431],[443]],0x210230), ([[150],[252],[275],[443]],0x320210), ([[150],[245],[252],[443]],0x210231302310), ([[0],[33],[159],[541]],0x320210310), ([[60],[156],[174],[437]],0x320210), ([[0],[10],[43],[158],[438],[611]],0x431453523321352503251541), ([[0],[10],[56],[260],[300],[619]],0x430453524420452514250530), ([[0],[76],[250],[258],[320],[609]],0x543413423452514451504), ([[0],[10],[158],[163],[444],[611]],0x521231201140431351451531), ([[0],[10],[158],[223],[444],[611]],0x521231201140431351451531), ([[0],[158],[313],[430],[444],[611]],0x430310351321423352521), ([[0],[10],[158],[343],[444],[611]],0x410421432453120251231352502531), ([[0],[10],[158],[403],[444],[611]],0x410421432453120251231352502531), ([[0],[158],[430],[433],[438],[611]],0x521231241451501130351501350540), ([[0],[10],[268],[519]],0x321301), ([[0],[10],[260],[268],[619],[688]],0x432413352512531351502510140420), ([[0],[10],[260],[543],[619]],0x420410130320), ([[0],[10],[260],[268],[549]],0x421402410431), ([[0],[10],[260],[268],[619],[753]],0x531521502510140420), ([[0],[10],[155],[158],[438],[611]],0x531341453503320352502210140421201), ([[0],[10],[158],[335],[438],[611]],0x521241452502230352543503310140431301150541), ([[0],[10],[158],[418],[438],[444],[611]],0x531341523542534423362603320342402260642452512501160641), ([[0],[10],[158],[328],[438],[444],[611]],0x632603320342402260642452512501160641), ([[0],[10],[158],[438],[444],[611],[627]],0x632602650625302250532342412632401150531635), ([[0],[10],[158],[238],[438],[444],[611]],0x652615531341523542534423362603320342402260642452512501160641), ([[0],[10],[158],[438],[444],[567],[611]],0x642614451531524432453523562605520532302260632342412401645160631), ([[0],[10],[61],[254],[260],[619]],0x540510130320342452512), ([[0],[10],[240],[254],[260],[619]],0x540510130320342452512), ([[0],[244],[250],[258],[429],[609]],0x310341421350543423452504), ([[0],[56],[244],[250],[320],[609]],0x321351501140), ([[0],[158],[393],[438],[444],[611]],0x542512241431351501130321302432352502210), ([[0],[10],[158],[255],[430],[438],[444],[611]],0x731341453573703320352502270752562612601170751), ([[0],[10],[254],[260],[361],[619]],0x210240430432453514413150530), ([[0],[158],[289],[430],[438],[444],[611]],0x530523542360623342462602402210), ([[0],[33],[158],[438],[444],[611]],0x431301351501120), ([[0],[158],[333],[438],[444],[611]],0x542512241431351501130321432302352502210), ([[0],[158],[303],[430],[438],[611]],0x430453503320210), ([[0],[158],[430],[438],[525],[611]],0x432413401421201230352502240), ([[0],[158],[430],[438],[555],[611]],0x431403401420230352502240), ([[0],[55],[150],[260],[316],[619]],0x532312341542514501530), ([[0],[155],[321],[436]],0x320210), ([[0],[160],[262],[381],[627]],0x320210130340413), ([[0],[3],[7],[267],[321],[323]],0x320210241401150430), ([[0],[4],[86],[154],[264],[318],[320]],0x531543403410120241461624320260), ([[0],[3],[7],[157],[267],[323],[626]],0x642632643342413421201240452504301150), ([[0],[4],[86],[154],[264],[320],[623]],0x641631643341403410120241451524320250), ([[0],[6],[243],[260],[266],[342],[625]],0x530543564625612), ([[0],[6],[260],[266],[342],[513],[625]],0x420432463654635513), ([[0],[177],[262],[286],[428],[625]],0x430423412251451), ([[0],[211],[260],[342],[426],[625]],0x320342412451251), ([[0],[151],[260],[342],[426],[625]],0x320342412451251), ([[0],[260],[266],[342],[426],[555],[625]],0x540410430453451564635623312431301), ([[0],[260],[266],[342],[426],[615],[625]],0x310321362352542), ([[0],[260],[266],[342],[426],[625],[682]],0x310321352563625642), ([[0],[166],[260],[266],[342],[426]],0x520542402540514401512510531), ([[0],[260],[266],[342],[426],[609]],0x310341451524501), ([[0],[222],[262],[286],[422],[428],[625]],0x520210230512312261631643453532503), ([[0],[260],[266],[342],[426],[625],[676]],0x321352513541461431301361601)]

def co6 : List (List (List ℕ) × ℕ) := [([[0],[260],[266],[342],[426],[537],[625]],0x321362613641451431301351501), ([[0],[162],[262],[286],[422],[428],[625]],0x632352503513541642643413421), ([[0],[173],[425],[433],[447],[628]],0x321342403450524452504), ([[0],[153],[176],[428],[434],[436]],0x432413401450130321), ([[0],[213],[434],[436],[601]],0x410120230240410), ([[0],[175],[252],[254],[619]],0x410130320340410), ([[0],[51],[176],[428],[434],[436]],0x530523512541421), ([[30],[151],[439],[441]],0x310120), ([[150],[359],[432],[440]],0x320310312301), ([[0],[9],[155],[443],[445]],0x420230410), ([[150],[208],[432],[438],[440]],0x421401130), ([[0],[176],[229],[428],[436]],0x432412402), ([[0],[176],[428],[434],[436],[626]],0x321352503340520512), ([[0],[176],[428],[436],[560],[601]],0x542432402312302), ([[0],[176],[428],[436],[601],[752]],0x540520542532312), ([[0],[176],[428],[436],[601],[663]],0x540520542532312420), ([[0],[176],[428],[434],[436],[548]],0x321352503340520542412), ([[0],[7],[176],[428],[436]],0x430423412231), ([[30],[169],[421],[429],[443]],0x430423312301120420), ([[0],[5],[151],[433],[439],[441]],0x531523502240), ([[0],[64],[252],[254],[260],[302]],0x420452512531), ([[0],[176],[428],[436],[445]],0x320312341), ([[0],[176],[246],[428],[436]],0x430413421), ([[0],[67],[176],[428],[436]],0x430423412), ([[0],[176],[384],[428],[434],[436]],0x421251532531503), ([[30],[246],[260],[268],[310]],0x310321342402430), ([[60],[246],[260],[268],[310]],0x210231342402430130), ([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,38,67,98,128,187,277,367],[26,85],[156,216,336,396,455,527,545,569,629,635,666,707,725,737,755],[162,222,342,402,461,533,551,563,605,641,672,713,731,743],[168,228,348,408,467,647],[174,234,318,473,504,557,617,678,684],[196,226,286,316,376,406],[202,232,292,322,472,478,496,502,508,531,561,562,591,621,640,652,658,670,676,682,688,730,742,753],[546,564,744,750]],0x9629525a2a02a606306838969359839a89a6a399039a0a69a49843a32a896a2a868463a0a35a83a488a4a08a40460a50a18a515315636706434a3a54a65a64a76), ([[150],[246],[311],[438]],0x310120231230), ([[0],[164],[235],[254],[619]],0x420230310340420), ([[0],[164],[175],[254],[619]],0x420230310340420), ([[0],[151],[241],[439]],0x310120), ([[150],[251],[438],[605]],0x321201), ([[0],[164],[243],[421],[601]],0x420210241432403), ([[0],[69],[260],[300],[446],[619]],0x530320352513341), ([[150],[263],[431],[628]],0x320210), ([[0],[151],[432],[629]],0x310120231), ([[0,30,89,120],[8,128],[18,47,77,107,347,407],[44,104,164,193,224,283,344,404,463,643,733],[48,138,197,348,377,438,598,647],[174,228,318,473,557,617],[194,284,314,523,553,583,613],[202,232,292,322,382,412,531,561,591,621,711,741],[209,239,389,419,520,538,550,568,580,610,659,677,689,718,748,754],[264,294,343,433,593,642,714,744],[276,306,492,575,605],[450,456,462,468,474,480,486,498,504,540,546,552,558,564,630,636,648,654,660,666,672,678,684,720,726,732,738,750,755]],0x5434034101303717637967535035a03a0a204a3a42a74ab7b979a79b77b5b87361a93ba7a87ab8b48a24b989489a4a14451521241741a673606106a1a96936a91420421ba9824), ([[0],[8],[152],[258],[515]],0x420230340410), ([[0],[152],[177],[258],[621]],0x420230312), ([[0],[263],[622],[684]],0x321302), ([[150],[379],[446],[564]],0x320210231130), ([[60],[257],[263],[319],[423],[622],[684]],0x641654504430634431301350563560625), ([[30],[425],[543],[628]],0x321302), ([[60],[264],[623],[685]],0x321302), ([[150],[446],[564],[600]],0x210130321), ([[150],[431],[543],[628]],0x210130), ([[240],[281],[605],[667]],0x210130), ([[240],[251],[605],[667]],0x210130), ([[60],[245],[307],[441],[610],[672]],0x431403423421452504), ([[150],[337],[446],[564]],0x320210231), ([[30],[251],[610],[672]],0x321302), ([[30],[438],[556],[611]],0x321302), ([[150],[157],[446],[564]],0x320210231), ([[0],[10],[172],[248],[438],[444],[556],[611]],0x510531563643603170731743623670746), ([[150],[216],[256],[446],[564]],0x431301340320210), ([[30],[173],[439],[557]],0x321201230), ([[150],[186],[446],[564]],0x320210231), ([[0],[155],[421],[569]],0x321201130), ([[150],[256],[371],[446],[564]],0x431421401402201)]

def co7 : List (List (List ℕ) × ℕ) := [([[150],[256],[281],[446],[564]],0x210241431401), ([[60],[268],[689]],0x210), ([[150],[191],[256],[446],[564]],0x210241432402), ([[0,30,89,90,120,209,299,389],[7,37,66,96,127,186,216,366,396],[21,80],[110,289,410,739],[155,454,568,628],[167,466,550,610],[175,235,450,456,474,480,504,516,540,546,558,564,618,636,654,685,696,726,738,744,750],[254,284,333,393,423,524,554,583,632,704,722,734],[355,415,445,515,575,684],[452,458,464,470,476,482,488,494,500,506,542,548,560,566,638,644,650,656,662,668,674,680,686,728,740,746,751,752]],0x954924902970720742240482734934483854815432864861930403360423320683623), ([[0],[151],[162],[629]],0x310120231), ([[180],[420],[432],[440]],0x320310312), ([[0],[12],[150],[157],[422]],0x431301320), ([[0],[12],[150],[422],[600]],0x431401420), ([[0],[12],[187],[260],[422]],0x320312241), ([[0],[12],[150],[260],[422],[516],[619]],0x620230632352513541630), ([[0],[12],[150],[260],[415],[422],[619]],0x620230632342413451630), ([[0],[12],[46],[310],[440],[613]],0x543513341423402541), ([[0],[12],[55],[150],[260],[619]],0x543503340423412540), ([[150],[384],[532]],0x210), ([[0],[162],[366],[539]],0x210230310321), ([[0],[155],[316],[382]],0x320310120231), ([[0],[69],[260],[316],[382],[619]],0x430420410210150520), ([[0],[162],[266],[293],[366],[428],[601]],0x652632302250542532352504543503540340410430310), ([[150],[384],[671]],0x210), ([[150],[305],[371]],0x210), ([[0],[176],[428],[601],[626]],0x320340413), ([[0],[156],[175],[254],[260],[268],[286]],0x310120261652351523502240462602), ([[240],[254],[272],[517]],0x320310321), ([[60],[168],[242],[250],[298],[601]],0x310321302250340), ([[150],[157],[336],[432],[438]],0x430413321421), ([[150],[336],[379],[432],[605]],0x432302240412), ([[0],[69],[260],[268],[296],[619]],0x420430410150520432413451), ([[150],[336],[424],[432],[438],[600]],0x421452512231352543403413351532503), ([[240],[250],[448],[551],[617]],0x421401130), ([[240],[250],[617],[689]],0x310320), ([[150],[241],[439],[449]],0x310120), ([[240],[250],[299],[448]],0x321201), ([[240],[438],[755]],0x210), ([[240],[250],[448],[521],[617]],0x421401130), ([[180],[242],[420],[440],[605]],0x431423302), ([[30],[241],[439],[449]],0x320210), ([[0],[84],[150],[440]],0x321302), ([[0],[7],[162],[323]],0x310120), ([[0],[252],[427],[569]],0x210230), ([[0],[5],[241],[265],[624]],0x431401420), ([[60],[156],[248],[446]],0x320310), ([[0],[31],[420],[440]],0x321301), ([[180],[252],[420],[440]],0x321301320), ([[150],[427],[439],[624]],0x321302), ([[30],[431],[443],[628]],0x321302), ([[60],[246],[258],[623]],0x321301), ([[210],[251],[263],[628]],0x321301), ([[150],[431],[443],[628]],0x321302), ([[0],[213],[427],[434],[446],[601]],0x420230310150430350510), ([[0],[68],[427],[434],[446],[601]],0x420230350520230523432312251542430310351534), ([[0],[9],[240],[251],[263],[628]],0x421451521241231524342402250532341401450543), ([[0],[175],[242],[254],[261],[619]],0x420430310150230350510), ([[240],[252],[293],[617]],0x321201), ([[0],[51],[242],[254],[261],[619]],0x430420230310140430413421452532), ([[150],[251],[263],[628]],0x321301), ([[240],[247],[258],[605],[674]],0x310321120241), ([[240],[245],[252],[263],[610]],0x432302310413), ([[150],[437],[449],[604]],0x321302), ([[0],[155],[242],[254],[261],[619]],0x542412231301320240532410), ([[240],[252],[299],[617]],0x320310)]

def co8 : List (List (List ℕ) × ℕ) := [([[0],[5],[242],[254],[261],[619]],0x420410120230350513210521321), ([[30],[245],[263],[610]],0x321302), ([[60],[426],[437],[444],[611]],0x210140431), ([[240],[252],[617],[689]],0x320210), ([[240],[252],[617],[622]],0x320210), ([[150],[252],[258],[419],[617]],0x320210231342301403), ([[150],[252],[258],[359],[448]],0x321302342301), ([[150],[252],[258],[389]],0x320312201230301), ([[150],[252],[258],[520],[617]],0x321201230342301), ([[150],[191],[252],[258],[617]],0x321302310341201), ([[150],[252],[258],[371],[617]],0x320210231342301), ([[0],[245],[252],[439],[610]],0x421432302310120231), ([[0],[245],[252],[539]],0x321201130), ([[240],[250],[427],[624]],0x320210), ([[150],[155],[436],[438],[603]],0x320210241140), ([[150],[215],[436],[438],[603]],0x320210241140), ([[150],[257],[259],[305],[624]],0x321302240340), ([[30],[151],[177],[431],[437],[439]],0x532502240432413321241401150), ([[30],[250],[252],[258],[302],[328]],0x431401420432352543524502510), ([[0],[171],[421],[427],[429],[443],[624]],0x654534563603605640614320520), ([[150],[154],[341],[434],[442],[607]],0x542532312351302240430412), ([[150],[438],[666]],0x210), ([[30],[151],[155],[441],[443]],0x310120241401420), ([[150],[154],[359],[434],[442]],0x430420412), ([[150],[154],[371],[434],[442]],0x421402430), ([[60],[246],[260],[262],[268],[627]],0x521502530340310321201140), ([[30],[247],[259],[295],[629]],0x432403412), ([[0],[246],[258],[294],[628]],0x210140431423412), ([[240],[252],[288],[332],[622]],0x432403412401310), ([[150],[359],[425],[437],[617]],0x421432401), ([[150],[246],[258],[294],[628]],0x432413401302210140), ([[240],[252],[288],[533]],0x320310), ([[180],[246],[258],[294],[628]],0x432413401302210130), ([[30],[245],[257],[293],[627]],0x432413412401130), ([[210],[246],[258],[294],[628]],0x432413401302210), ([[240],[252],[288],[294],[622]],0x432403420412401), ([[150],[336],[432],[444],[624]],0x421432431403), ([[240],[252],[288],[546],[622]],0x430423412401), ([[150],[342],[420],[438],[600]],0x431423401), ([[60],[352],[430],[448],[610]],0x431423421402), ([[240],[252],[288],[370],[622]],0x421402401430), ([[240],[252],[288],[362],[622]],0x432403412401310), ([[0],[241],[259],[277],[611]],0x431423421402), ([[60],[242],[260],[278],[612]],0x431423421402), ([[240],[243],[261],[279],[613]],0x431423421402), ([[180],[344],[422],[440],[602]],0x420410431423230), ([[180],[342],[420],[438],[600]],0x431423401120), ([[210],[240],[252],[288],[622]],0x432403412), ([[30],[341],[437],[449],[629]],0x421432401130), ([[210],[245],[263],[281],[615]],0x420430413421), ([[240],[242],[262],[449]],0x321302), ([[150],[162],[245],[443]],0x320210), ([[0],[31],[282],[600]],0x320310), ([[0],[282],[539],[600]],0x320310), ([[0],[174],[346],[442],[620],[689]],0x532542514504503340), ([[150],[352],[444],[537]],0x310120230312231), ([[0],[9],[153],[355],[447]],0x420230310), ([[30],[155],[439],[449]],0x321302), ([[0],[153],[175],[686]],0x310320), ([[150],[245],[443],[665]],0x310120)]

def co9 : List (List (List ℕ) × ℕ) := [([[30],[251],[270],[449]],0x321201), ([[0],[241],[439],[661]],0x310320312210), ([[0],[58],[249],[447]],0x310120230), ([[240],[282],[337]],0x210), ([[30],[263],[275],[439]],0x321301320210), ([[180],[264],[276],[440]],0x321301320210), ([[240],[282],[446],[515]],0x210230312301), ([[240],[282],[684]],0x210), ([[150],[241],[432],[439]],0x310120231302), ([[150],[241],[252],[439]],0x321302), ([[150],[158],[241],[439]],0x320310120321), ([[30],[169],[293],[295],[629]],0x321302342403), ([[150],[254],[274],[276],[431]],0x420430413301140421120241), ([[150],[254],[274],[276],[444],[610]],0x521201130150531341521241), ([[60],[323],[347],[349],[429],[605]],0x542534403532312402302), ([[150],[263],[557]],0x210), ([[0],[159],[252],[443]],0x321201), ([[150],[243],[434],[441]],0x310120), ([[240],[247],[445],[667]],0x210230312), ([[0],[155],[250],[439]],0x321201301120), ([[0],[256],[358],[513]],0x321201230), ([[150],[252],[301],[356]],0x310320312201), ([[150],[252],[356],[600]],0x210230312301), ([[0],[174],[422],[438],[442],[520],[620]],0x542532502210140431423312231341451403504460), ([[0],[174],[422],[438],[442],[620],[689]],0x642632612231341461403604450), ([[30],[439],[449],[617]],0x310120), ([[180],[420],[440],[618]],0x320210), ([[240],[250],[521],[604]],0x321201), ([[0],[174],[422],[438],[442],[618],[620]],0x321352542504530513351460), ([[0],[9],[153],[421],[431],[447],[629]],0x542502564615601510130361630), ([[240],[250],[299],[604]],0x321201), ([[240],[250],[569],[604]],0x210231), ([[240],[250],[604],[684]],0x321301120230), ([[240],[250],[604],[755]],0x310321), ([[240],[250],[551],[604]],0x321201), ([[240],[250],[604],[672]],0x320210130321), ([[210],[258],[268],[622]],0x310321201230), ([[0],[174],[265],[422],[442],[620]],0x532503543423412401130340310320321342450), ([[0],[150],[252],[600]],0x320310), ([[240],[252],[515],[606]],0x321201), ([[180],[246],[264],[600]],0x310120), ([[30],[245],[263],[629]],0x310120), ([[0],[249],[267],[603]],0x310120), ([[0],[159],[252],[603]],0x321201), ([[150],[243],[441],[624]],0x310120), ([[0],[177],[436],[519]],0x310120), ([[150],[241],[439],[624]],0x321302), ([[150],[256],[311],[605]],0x321201230), ([[0],[150],[276],[564],[600]],0x320340240410), ([[0],[174],[352],[620],[663],[689]],0x532503513341421251502230), ([[0],[9],[250],[276],[564],[600]],0x540520512531341401430350), ([[0],[7],[247],[526],[605]],0x420432312410130341), ([[0],[7],[247],[605],[677]],0x432412231302340431), ([[0],[7],[247],[605],[754]],0x432412231302340431), ([[0],[7],[247],[605],[665]],0x421432231302340431), ([[0],[7],[247],[544],[605]],0x432312241402430341), ([[0],[7],[210],[448],[622]],0x432302340413421240), ([[0],[7],[16],[439],[605]],0x421231432302413), ([[0],[7],[605],[622]],0x310321302210), ([[0],[7],[545],[622]],0x210230)]

def co10 : List (List (List ℕ) × ℕ) := [([[0],[7],[16],[240],[605]],0x431423412231302341), ([[0],[7],[360],[605]],0x320310120231), ([[0],[7],[275],[622]],0x210230), ([[0],[7],[185],[622]],0x210230), ([[0],[5],[245],[263],[520]],0x420210130321241), ([[0],[5],[63],[430],[448]],0x420430310120210), ([[0],[5],[245],[263],[624],[665]],0x530340410451501130351504530523), ([[0],[5],[153],[430],[448],[601]],0x420430310120250), ([[0],[5],[245],[263],[550],[624]],0x540514501520240420230210130321241431423), ([[0],[5],[183],[430],[448]],0x321301320342), ([[0],[5],[210],[245],[263],[624]],0x321341401120251), ([[0],[5],[245],[263],[526],[624]],0x430350510541504430423), ([[0],[5],[245],[263],[360]],0x430310341403320423), ([[0],[249],[256],[603]],0x321201130), ([[150],[184],[298],[604]],0x210230310), ([[30],[175],[293],[629]],0x210231301), ([[150],[214],[298],[604]],0x210230310), ([[150],[298],[513],[604]],0x210130320), ([[150],[298],[543],[604]],0x210130320), ([[60],[156],[610]],0x210), ([[0],[5],[158],[612]],0x321201), ([[150],[154],[166],[604]],0x210130320312), ([[150],[154],[286],[604]],0x210130320312), ([[150],[281],[568]],0x210), ([[150],[191],[568]],0x210), ([[150],[371],[568]],0x210), ([[150],[203],[291],[615]],0x310320210231), ([[30],[201],[289],[331],[613]],0x432302210241), ([[0],[201],[289],[331],[431],[613]],0x543524514431351301503320352210251), ([[180],[298],[337],[622]],0x321302310120), ([[30],[298],[340],[398],[608]],0x421201230342), ([[180],[298],[427],[622]],0x320312201130), ([[180],[298],[617],[622]],0x321302), ([[180],[294],[298],[440],[622]],0x432413401301), ([[60],[201],[289],[331],[613]],0x430420210241), ([[180],[298],[440],[533],[622]],0x421432302), ([[180],[186],[274],[446],[628]],0x432403410310), ([[240],[280],[352],[551],[620]],0x420210241130), ([[240],[280],[299],[352],[620]],0x430310341120), ([[240],[280],[297],[352],[620]],0x430320210240), ([[180],[298],[340],[433],[440],[622]],0x320240410150540524532342412401452532543514403251150), ([[180],[264],[298],[340],[440],[622]],0x310340420250540534513341423402453513541524352501401250), ([[150],[277],[349],[449],[601]],0x431321241302), ([[150],[267],[349],[407],[617]],0x321201130342), ([[150],[263],[282],[431]],0x321302310), ([[60],[437],[444],[689]],0x321301), ([[180],[252],[332],[440]],0x320210), ([[0],[5],[33],[446],[624]],0x421201240432), ([[0],[5],[63],[446],[624]],0x431301401120420210), ([[0],[5],[12],[446],[603],[624]],0x540514531301410120241), ([[0],[5],[88],[171],[247],[601]],0x540410120251501520542432), ([[0],[5],[171],[208],[247],[601]],0x432453503540410120230), ([[0],[5],[171],[247],[388],[601]],0x530310140451501540534423), ([[0],[5],[12],[446],[624],[670]],0x321352543514431301201120251), ([[0],[5],[12],[446],[531],[624]],0x321342453514531301201120241), ([[0],[5],[171],[247],[267],[601]],0x410451501540534423), ([[0],[5],[171],[247],[537],[601]],0x420210130350540534423), ([[0],[5],[171],[247],[601],[676]],0x520210130340450534523), ([[0],[5],[171],[247],[601],[609]],0x510541401450534523), ([[0],[5],[16],[171],[247],[601]],0x420410120250251501520542432)]

def co11 : List (List (List ℕ) × ℕ) := [([[0],[171],[247],[436],[601]],0x430423312), ([[0],[5],[171],[247],[406],[601]],0x420210130350540534423), ([[0],[171],[247],[346],[601]],0x430423312), ([[0],[5],[12],[167],[446],[624]],0x421432453513541401201120231), ([[0],[5],[171],[226],[247],[601]],0x320210140450530543423), ([[0],[166],[171],[247],[601]],0x410431321), ([[0],[5],[78],[312],[446],[624]],0x421401120250510521251542432), ([[0],[5],[48],[312],[446],[624]],0x321301140451521542432), ([[0],[5],[46],[171],[247],[601]],0x420410120251501520250542432), ([[0],[155],[316],[603]],0x321201130), ([[0],[52],[153],[436],[601],[677]],0x541534513501301120240504420), ([[0],[52],[213],[436],[601],[677]],0x541534513501301120240504420), ([[0],[52],[303],[436],[601],[677]],0x541534513501301120240504420), ([[150],[241],[428],[439]],0x321201130), ([[150],[252],[263],[431]],0x310320), ([[240],[272],[517],[606]],0x320310120), ([[0],[10],[259],[602]],0x310320210231), ([[60],[156],[262],[437]],0x210230312301), ([[240],[289],[624],[686]],0x310120), ([[0],[173],[293],[628]],0x320210130), ([[30],[173],[293],[628]],0x310120), ([[270],[281],[605],[667]],0x310120), ([[150],[341],[543],[628]],0x210130), ([[60],[306],[336],[623]],0x320210130), ([[360],[527],[689]],0x210), ([[0],[261],[341],[568]],0x310321), ([[240],[250],[563],[628]],0x320310120), ([[0],[9],[156],[168],[432]],0x431401130321), ([[0],[158],[303],[430],[627]],0x431321421201), ([[150],[312],[550],[600]],0x320312301), ([[0],[178],[250],[628]],0x321302), ([[150],[282],[420],[600]],0x321301), ([[0],[180],[440],[515]],0x310120), ([[0],[180],[245],[622]],0x320210231302130), ([[0],[180],[600],[622]],0x310120), ([[0],[157],[180],[622]],0x320210), ([[240],[251],[293],[438]],0x321302), ([[180],[294],[356],[600]],0x321302201), ([[30],[293],[355],[629]],0x321302201), ([[210],[274],[336],[622]],0x321301201), ([[270],[332],[515],[606]],0x321301120), ([[270],[332],[545],[606]],0x321301120), ([[0,89],[10,69,130,369],[28,87,148,387],[158,218,457,541,547,601,668,751],[170,469,553,613],[190,220,280,310,370,400,496,519,531,549,561,579,591,609,621,640,658,670,676,688,699,729,730,753],[252,282,702,732],[253,283,422,582],[346,406,436,501,536,596,645,675,735]],0x421452504574560765615671471741701140481685470760864806730360640470430876874867836630673743), ([[150],[282],[356],[600]],0x210230312301), ([[0],[160],[178],[628]],0x310321), ([[30],[247],[325],[629]],0x321302), ([[60],[172],[430],[610]],0x321302), ([[150],[368],[438],[618]],0x321302), ([[0],[171],[429],[609]],0x321302), ([[60],[260],[308],[612]],0x321301), ([[150],[429],[438],[618]],0x321302), ([[150],[198],[438],[618]],0x310320), ([[150],[228],[438],[618]],0x320310), ([[30],[161],[449],[629]],0x321301), ([[150],[432],[557]],0x210), ([[0],[33],[250],[322],[602]],0x320340423410), ([[0],[156],[234],[438],[618]],0x310140431430423), ([[0],[68],[156],[438],[618]],0x320240432430413), ([[0],[156],[368],[438],[618]],0x310140431430423), ([[0],[9],[156],[438],[618]],0x320240432430413)]

def co12 : List (List (List ℕ) × ℕ) := [([[0],[80],[250],[322],[602]],0x320340423420412), ([[0],[156],[429],[438],[618]],0x310140431430423), ([[150],[275],[432]],0x210), ([[150],[432],[612],[617]],0x321301), ([[0],[154],[250],[322],[602]],0x320340423420412), ([[60],[177],[437],[621]],0x310120), ([[0],[156],[174],[434],[517],[618]],0x410130321342450452), ([[0],[156],[174],[434],[618],[686]],0x510130321352540542), ([[0],[156],[174],[434],[618],[662]],0x510130531321352542), ([[0],[156],[174],[434],[547],[618]],0x410130431321342452), ([[0],[156],[174],[434],[618],[751]],0x510130531321352542), ([[0],[156],[174],[434],[523],[618]],0x410130431321342452), ([[0],[156],[174],[434],[553],[618]],0x410130430310321342452), ([[150],[162],[359],[440]],0x320310321302), ([[0],[248],[250],[260],[628]],0x432402413401130320), ([[240],[242],[252],[446],[553]],0x320310120321241), ([[240],[242],[252],[446],[523]],0x320310321120241), ([[180],[246],[420],[422],[440]],0x310321342241402140420), ([[0],[6],[172],[290],[624],[662]],0x420412431430453351), ([[0],[6],[172],[212],[290],[624]],0x431451521502540534), ([[0],[177],[436],[621]],0x310120), ([[0],[56],[69],[320]],0x310120), ([[0],[156],[335],[378],[386],[618]],0x520510521542532130320210), ([[0],[156],[227],[378],[386],[434],[618]],0x532563643423452512501120231), ([[0],[155],[248],[378]],0x321201), ([[150],[246],[444],[628]],0x321301), ([[0],[519],[689]],0x210), ([[0],[8],[153],[266],[284],[618]],0x532502210241431), ([[0],[33],[344],[422],[602]],0x210240412231410), ([[0],[258],[276],[539]],0x320310210130), ([[0],[8],[213],[266],[284],[618]],0x431421201250532542), ([[0],[8],[266],[284],[542],[618]],0x543524504410431321), ([[0],[250],[330],[388],[628]],0x432312302), ([[150],[291],[431],[615]],0x320210310130312), ([[240],[281],[350],[618]],0x210130321320), ([[240],[251],[350],[618]],0x210130321320), ([[240],[350],[521],[618]],0x321201), ([[240],[350],[618],[660]],0x321301), ([[30],[275],[445],[629]],0x210130), ([[0],[245],[439],[622]],0x310120230), ([[0],[4],[248],[271],[602]],0x431301320342), ([[0],[31],[444],[622]],0x321201130), ([[0],[4],[11],[248],[602]],0x310120230321241), ([[0],[244],[519],[628]],0x310120230), ([[240],[276],[434],[662],[675]],0x430420412431320210231), ([[240],[276],[434],[675],[751]],0x430320210241431342), ([[240],[338],[568],[684]],0x321201230), ([[150],[258],[446],[672]],0x320210231130), ([[150],[258],[434],[446],[533]],0x421231301140320), ([[150],[204],[258],[434],[446]],0x410420210412431), ([[0],[33],[248],[602]],0x320310), ([[0],[168],[286],[440],[618]],0x430420412), ([[0],[220],[248],[342],[602]],0x420430413), ([[150],[263],[431],[615]],0x310320312210), ([[0],[541],[564],[602]],0x210130), ([[0],[564],[602],[751]],0x320310), ([[0],[12],[166],[559],[564]],0x321302340), ([[0],[31],[252],[301]],0x320310), ([[150],[246],[256],[396]],0x321201), ([[240],[551],[558]],0x210)]

def co13 : List (List (List ℕ) × ℕ) := [([[240],[521],[558]],0x210), ([[0],[68],[312],[350],[618],[661]],0x210251502530510541), ([[0],[166],[278],[380],[566],[602]],0x310341401420430453), ([[0],[9],[175],[287],[545],[611]],0x431421401402450210), ([[0],[80],[166],[278],[566],[602]],0x541421402450530510201), ([[150],[184],[568],[604]],0x320310), ([[0],[12],[80],[324],[332],[600]],0x321302310351541521), ([[0],[12],[166],[278],[380],[602]],0x420412201250540530), ([[0],[9],[18],[154],[296],[620]],0x542502530310321), ([[0],[12],[80],[166],[278],[602]],0x540510531321302), ([[150],[252],[446],[600]],0x210230312301), ([[150],[256],[312],[604]],0x210231301320), ([[0],[156],[286],[434],[517],[618]],0x431451531321301352302350540543), ([[0],[156],[286],[434],[618],[686]],0x531541431321301342302340450453), ([[0],[156],[198],[286],[434],[618]],0x543413403420401120230352450524421452), ([[0],[220],[254],[342],[602]],0x321301302120240430413412241), ([[0],[31],[440],[600]],0x310120), ([[150],[416],[434],[618]],0x210130320312), ([[150],[252],[326],[600]],0x210230312301), ([[0],[156],[304],[386],[434],[618],[677]],0x654635623643614401120261), ([[0],[156],[228],[286],[618]],0x432302210140431430423), ([[0],[8],[153],[254],[266],[618]],0x542502210231341), ([[0],[33],[422],[434],[602]],0x431403310410321), ([[0],[246],[258],[539]],0x320310120230), ([[240],[252],[569],[604]],0x321201), ([[0],[8],[213],[254],[266],[618]],0x542532502210231341), ([[0],[8],[254],[266],[542],[618]],0x543524504410421231), ([[0],[252],[539],[600]],0x320310), ([[0],[33],[158],[602]],0x320310), ([[0],[5],[156],[320],[434],[618]],0x420412201401430150530), ([[150],[246],[557],[624]],0x310120), ([[150],[246],[275],[624]],0x310120), ([[150],[246],[527],[624]],0x310120230), ([[0],[68],[320],[434],[618]],0x431301320140420), ([[0],[158],[254],[380],[602]],0x432302210340410), ([[150],[246],[604],[624]],0x321201130302), ([[0],[175],[241],[619]],0x310120), ([[150],[246],[305],[624]],0x310120), ([[0],[158],[289],[602]],0x310320210), ([[0],[9],[167],[263],[611]],0x430310321140421), ([[0],[80],[158],[254],[602]],0x431301320140420), ([[0],[158],[259],[602]],0x310320210), ([[0],[156],[360],[568]],0x321302), ([[150],[252],[439],[604]],0x321301201), ([[150],[154],[256],[305]],0x210130320312), ([[150],[154],[256],[604]],0x210130320312), ([[150],[154],[161],[256]],0x310120230312), ([[150],[154],[256],[341]],0x210130320312), ([[0],[151],[241],[569]],0x321302310), ([[0],[153],[511],[602]],0x320310120), ([[0],[153],[541],[602]],0x320310120), ([[150],[244],[292],[354],[356],[624]],0x532513541501312), ([[150],[244],[292],[356],[624],[671]],0x431421452504), ([[150],[356],[379],[624]],0x310120231230), ([[150],[271],[356],[624]],0x320210231130), ([[30],[275],[301],[629]],0x321201130230), ([[150],[356],[600],[624]],0x310120231), ([[150],[275],[301],[629]],0x321201130), ([[150],[337],[356],[624]],0x320210231), ([[150],[157],[356],[624]],0x320210231)]

def co14 : List (List (List ℕ) × ℕ) := [([[0],[243],[296],[620]],0x321301), ([[210],[250],[298],[332],[600]],0x431421402), ([[240],[288],[352],[559],[620]],0x431401421231341), ([[0],[241],[428],[439]],0x321201130), ([[0],[31],[252],[271]],0x320310), ([[0],[155],[301],[439]],0x321201130320), ([[30],[171],[247],[295],[627]],0x432413403310), ([[60],[324],[350],[428],[610]],0x421402432403), ([[0],[155],[261],[279],[611]],0x431403423402210), ([[0],[158],[241],[439]],0x310321320), ([[150],[252],[318],[350],[389]],0x431301340423402), ([[0],[202],[438],[622]],0x321201130), ([[150],[152],[250],[298],[600]],0x421432403), ([[150],[238],[248],[296],[628]],0x420432413), ([[150],[248],[296],[567],[628]],0x410421432), ([[150],[248],[296],[315],[628]],0x410421432), ([[150],[248],[285],[296],[628]],0x410431423), ([[150],[248],[255],[296],[628]],0x410431423), ([[150],[276],[305]],0x210), ([[30],[151],[259],[293],[625]],0x432413403302410), ([[0],[175],[241],[439]],0x321201230), ([[0],[177],[249],[297]],0x320210310), ([[0],[259],[346],[427]],0x321201), ([[0],[155],[257],[447]],0x321301)]

def co : List (List (List ℕ) × ℕ) := co0 ++ (co1 ++ (co2 ++ (co3 ++ (co4 ++ (co5 ++ (co6 ++ (co7 ++ (co8 ++ (co9 ++ (co10 ++ (co11 ++ (co12 ++ (co13 ++ (co14))))))))))))))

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

set_option maxRecDepth 20000 in
lemma co13_ok : co13.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co14_ok : co14.all cutOk = true := by decide +kernel

lemma co_ok : ∀ r ∈ co, cutOk r = true := by
  intro r h
  simp only [co, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · exact List.all_eq_true.mp co13_ok r h
  · exact List.all_eq_true.mp co14_ok r h

def qo0 : List (List ℕ × List ℕ) := [([2,32,122,151,325,624],[600]), ([8,67,97,163,307,606],[600]), ([74,104,170,224,253,283,314,553,613],[265]), ([2,32,62,92,122,241,511],[600]), ([67,97,163,246,276,307,606],[600]), ([258,288,345,435],[29,426]), ([68,98,152,188,218,247,277,332,368,398,517,547],[265,600]), ([195,254,255,285,423,424,524],[296]), ([279,309,334,424,524,549,663],[436]), ([2,32,122,151,331,624],[600]), ([98,218,277,307,332,398,422,547],[265,600]), ([152,193,223,283,313,332,373,403,624],[265,600]), ([295,325,332,422,565,624],[600]), ([32,122,151,325,332,422,624],[600]), ([55,145,174,234,318,355,445,617,684],[433]), ([2,32,122,151,325],[600]), ([165,258,345],[29,426]), ([58,117,118,148,237,327,358,417,418,448],[436]), ([9,10,39,98,99,129,398],[427,600]), ([41,131,160,220,304,341,431,603,670],[449]), ([20,50,79,80,109,110,140],[600]), ([65,244,256,286,335,365,425],[161]), ([152,163,193,223,307,332],[265,600]), ([160,262,304,341,431,603],[676]), ([246,276,343,433,672],[265,600]), ([6,36,96,126,185,215,275,305,545],[427,433]), ([154,249,279,334,519,549,663],[267]), ([8,67,97,163,307],[600]), ([8,37,67,97,127,427,527],[600]), ([100,279,309,348,438,538,677],[250,304]), ([49,139,168,198,228,312,378,611,672,678,755],[600]), ([173,203,233,262,317,532,616,683],[676]), ([79,258,435],[29,175]), ([98,218,277,307,332,398,422,547],[434,600]), ([57,58,117,148,177,237,357,358,417,448],[436]), ([151,152,331,623,624,660],[1,600]), ([32,62,92,122,241,332,362,392,422,511],[600]), ([53,143,172,202,232,316,353,382,443,615,682],[161]), ([124,243,273,352,363,424,442],[327]), ([1,2,120,121],[29,600]), ([32,122,151,325,332,422],[600]), ([117,147,247,386,416,417,446,447,517],[29,267]), ([6,36,66,96,126,185,245,275,515,545],[427,433]), ([152,163,193,223,332,343,373,403,624],[265,600]), ([98,152,218,277,307,332,398,547],[265,600]), ([81,242,260,272,351,381,441],[177]), ([242,260,272,429],[177,449]), ([13,42,72,102,132,342,402,432,532,671],[250,304]), ([8,67,68,247,248,447],[600,662]), ([152,332,511,529,559,619,668,680,686,751],[265,600]), ([85,115,151,235,264,294,325,564,624],[246]), ([261,262,340,430,431],[676]), ([20,49,50,79,109,139,140],[600]), ([174,228,318,323,557,617],[294]), ([153,255,327,334,424,626],[669]), ([155,215,317,335,395,526,616,628,665,683],[676]), ([293,323,348,438,538,563,677],[420]), ([179,244,274,514,544],[262]), ([31,32,150,151,152,180,210,332],[252,600]), ([2,32,151,325,624],[600])]

def qo1 : List (List ℕ × List ℕ) := [([80,110,176,230,320,380,410,559,565,619,751],[600]), ([295,325,332,422,565],[600]), ([48,138,167,227,311,348,438,610,677],[426]), ([4,63,124,273,303,363,393,602],[327]), ([74,104,170,253,283,314,613],[265]), ([76,106,172,226,255,285,316,376,406,555,615],[327]), ([65,244,256,286,335,425],[161]), ([81,111,177,231,260,290,321,560,620],[242]), ([13,16],[163,265]), ([55,145,174,204,234,318,355,384,445,617,684],[163]), ([22,52,81,142,171,201,351,381,614],[177]), ([309,426],[20,265]), ([265,295,332,422,565],[433,600]), ([43,163,192,193,222,223,343,605,672],[427,600]), ([154,519,543,549,567,621,627,688,753],[29]), ([68,188,247,248,278,417,447,517,518],[29,267]), ([11,70,156],[1,600]), ([152,332,343,373,403,433,624],[265,600]), ([163,258,288,343,672],[265,426]), ([67,97,163,246,276,307],[600]), ([165,260,290,345,530,560,674],[248]), ([218,332,392,422,523,547,553,668,751],[600]), ([90,120,156,299,329,389,390],[29,600]), ([15,135,228,318],[293,426]), ([55,145,234,318,355,445,617,684],[433]), ([152,193,223,307,332],[265,600]), ([2,31,121,331,421,521,623,660],[329,600]), ([256,286,343,433],[265,424]), ([170,253,283,350,553,613],[265]), ([180,186,210,246,276,539,569],[294,600]), ([193,252,253,283,421,422],[294]), ([209,268,269,299,437,438,538],[280]), ([80,200,260,290,380,429,529,668],[600]), ([253,295,325,332,422,624],[170]), ([154,513,543,567,621,627,682,688,753],[29]), ([193,223,283,294,313,403,564,672],[265,600]), ([2,32,122,151,331,624,660],[293,600]), ([263,293,350,440],[4,11]), ([163,258,288,343,672],[426,445]), ([173,203,233,317,532,604,616,671,683],[676]), ([83,244,262,274,353,383,443],[179]), ([41,131,160,190,220,304,341,370,431,603,670],[179]), ([36,126,155,215,329,336,426,628,665],[444]), ([173,256,286,353,425,556,616],[298]), ([44,134,163,223,307,344,434,606,673],[332]), ([98,152,218,277,307,332,398,547],[434,600]), ([152,236,295,325,326,565,624,625],[277]), ([193,253,283,332,373,422,434],[277]), ([179,244,274,359,514,544,688],[262]), ([226,286,316,555,556,615,616,676,682,753],[262]), ([179,359,514,544,556,568,616,683,688,754],[262]), ([173,227,256,286,317,425,556,616],[298]), ([315,560,614,619,686],[265,327]), ([13,170,314,613],[163,265]), ([65,155,185,244,335,365,514,568,628],[161]), ([55,145,174,204,234,318,355,445,617,684],[163]), ([57,147,247,447,517],[265]), ([9,39,68,69,99,188,248,278,518],[29,267]), ([159,160,189,219,303,518,548],[291]), ([190,250,262,280,341,371,401,431],[291])]

def qo2 : List (List ℕ × List ℕ) := [([57,147,236,320,357,447,619,686],[435]), ([253,283,350,440],[242,265]), ([13,170,350],[163,265]), ([292,322,347,437,537,562,676],[449]), ([167,292,322,347,562,676],[449]), ([6,36,65,126,155,185,335,628],[161]), ([154,334,513,543,561,621,682,688,753],[267]), ([53,143,172,232,316,353,443,615,682],[161]), ([65,155,244,335,365,568,628],[161]), ([55,145,318,355,445],[433]), ([244,256,286,443],[161,433]), ([247,417,446,447,517,518],[29,267]), ([27,86,116,117,147,386,416,446],[29,267]), ([77,107,173,227,256,286,317,556,616],[298]), ([45,74,75,105,194,253,254,284],[265]), ([156,249,299,329,448],[1,426,600]), ([54,114,293,323,354,414,563,623],[175]), ([54,114,144,145,354,414,444,445],[433]), ([17,76,168],[175,427]), ([171,225,315,320,554,614],[291]), ([170,295,325,350,565],[253]), ([179,274,304,359,544,688],[431]), ([274,304,359,519,544,688],[431]), ([0,30,60,89,90,209,269,299,539],[20,600]), ([40,100,130,260,430,530],[248]), ([165,290,320,345,560,674],[248]), ([42,72,102,132,262,432,532],[250]), ([13,42,72,102,162,222,342,402,671],[250,304]), ([80,110,176,230,320,380,410,559,565,751],[600]), ([163,246,276,343,606],[600]), ([70,156,249,299,329],[1,426,600]), ([37,67,97,127,186,246,276,366,427,527],[600]), ([177,242,357,512,619,686],[260,265]), ([177,357,512,542,554,566,614,681,686,752],[260]), ([163,246,276,343,672],[600]), ([50,80,110,170,200,230,350,380,410,529,553,559,668,751],[600]), ([170,253,283,350,553,613],[325]), ([27,174,318,617],[325,433]), ([55,145,174,318,355,445,617],[433]), ([177,260,290,357,560,620,686],[242]), ([74,104,170,224,253,283,314,553],[265]), ([251,281,348,420,438,551],[293,426]), ([27,86,116,146,147,246,446],[600,662]), ([67,147,246,247,446,447],[600,662]), ([48,138,167,227,311,348,438,610],[426]), ([295,325,356,416,565,625],[177]), ([22,81,142,171,201,351,381,614],[177]), ([185,234,245,275,414,515,545,563],[173]), ([166,279,309,549,567,609],[177]), ([49,109,139,228,318,408,539,569,678,684,755],[600]), ([81,171,201,260,351,381,530,554,614],[177]), ([159,567,602,627,663],[177,449]), ([185,215,275,305,545,563,665,689],[173]), ([288,318,435],[29,426]), ([175,294,324,564,623],[354]), ([133,252,282,331,372,421,433],[306]), ([42,132,262,432,532],[250]), ([151,253,332,422,624],[282]), ([260,429,568],[0,250,304]), ([9,68,154],[29,256])]

def qo3 : List (List ℕ × List ℕ) := [([154,214,249,279,334,394,663],[256,676]), ([244,262,274,341,431],[256,676]), ([65,95,161,215,244,274,305,604],[256]), ([161,244,274,341,604],[256]), ([11,41,70,100,131,160,304],[256,676]), ([279,309,334,394,424,608,663],[256,676]), ([165,195,225,309,334,394,524,608,663],[256,676]), ([100,258,279,309],[250,426]), ([152,193,223,332,343,373,403,624],[265,600]), ([31,151,152,331,623,660],[329,600]), ([251,281,348,438,521,551],[329,426]), ([48,138,167,227,311,348,438],[426]), ([57,87,117,147,247,447,517],[265]), ([297,327,442,512,567,627],[29,424]), ([159,189,219,518,542,548,549,602,669,687,752],[424]), ([46,136,165,225,309,346,436,608,675],[424]), ([156,269,299,336,438,569],[311]), ([152,188,218,332,368,398,517,529,547,559,619,668,686,751],[265,600]), ([68,247,297,327],[29,424]), ([293,323,330,420,563,622,689],[438]), ([165,194,224,225,284,314,523,553,554,613],[296]), ([171,225,284,314,315,554,613,614],[296]), ([161,341,520,550,562,568,622,689,754],[244]), ([165,524,542,554,602,663,669,752],[248]), ([325,332,422,423,523],[296,600]), ([165,530,542,554,560,602,669,752],[248]), ([139,269,348,378,408,438,539,569],[600]), ([120,269,299,348,389,420,438],[323]), ([174,228,318,533,551,563,672,678,755],[426]), ([58,88,118,148,248,448,518],[266]), ([249,267,279,436],[154,426]), ([166,196,226,255,346,376,406,525,537,609,676],[669]), ([2,121,251,421],[449,600]), ([159,189,219,339,369,399,430,518,530,548],[543]), ([244,262,353,383,413,443,514],[676]), ([261,262,430,431],[676]), ([317,335,395,425,526,616,683],[676]), ([12,41,42,71,101,132,191,281,341,371,401],[526]), ([322,513,543,567,621,627,682,688,753],[29]), ([347,418,448,628],[250,304]), ([151,246,276,325,624],[600,662]), ([116,246,325],[600,662]), ([9,39,129,218,302],[447,600]), ([290,320,345,435,535,560,674],[447]), ([153,266,333,435,566,626],[308]), ([248,565,625],[600,669]), ([178,310,358,621],[669]), ([49,139,168,228,312,611,672,678,755],[600]), ([192,251,252,282,420,421,521],[293]), ([209,269,299,348,389,420,438,538],[293]), ([13,72,102,133,168,222,312],[293,426]), ([228,264,318,433,672],[293,426]), ([139,209,269,348,408,438,538,539,569],[29,293,600]), ([159,189,219,261,340,430,602,669],[290]), ([165,219,248,278,309,447,548,608],[290]), ([162,222,342,396,402,527,533,557,605,672],[390]), ([218,332,398,422,529,547,559],[284,434,600]), ([46,106,136,266,436,536],[284]), ([13,43,73,103,133,252,422],[434,600]), ([194,254,255,333,423,424,523,662],[434,669])]

def qo4 : List (List ℕ × List ℕ) := [([124,194,254,345,375,424],[434,669]), ([45,75,194,254,255,345,375,424],[434,669]), ([165,225,260,290,309,399,530,560,608],[543,676]), ([13,43,133,162,222,306],[421,600]), ([11,70,156,216,551],[421,426,600]), ([254,255,333,423,424],[669]), ([163,175,318,606],[384]), ([295,678,755],[151,163,175]), ([277,547,678,755],[151,163,175]), ([74,104,170,253,283,350],[295,662]), ([248,290,320,357,447,619],[662]), ([248,260,290,339,369,399,429,530],[662]), ([159,189,219,248,303,518,602,669],[662]), ([171,195,225,231,315,375,405,536,614,675,681],[662]), ([49,139,168,198,228,348,378,408,539,569,611,678,755],[600]), ([152,188,212,218,517,547,662,686,751],[600]), ([152,212,218,332,392,523,547,553,662,751],[600]), ([178,232,322,327,621],[298]), ([178,327,358,621],[298]), ([249,310,358,448],[669]), ([167,196,226,227,286,316,525,556,615],[298]), ([167,197,227,269,348,438,610,677],[298]), ([252,253,421,422],[564]), ([72,102,162,192,216,222,251,281,306,372,402,521,551],[564,600]), ([298,328,445],[9,436]), ([268,298,445],[9,436]), ([97,218,276,306,308,398,529,559,668,674,751],[446,600]), ([97,98,218,276,306,307,308,398],[446,600]), ([8,97,163,307,606],[600]), ([299,329,514,544,569,604,671,683,689,754],[426]), ([56,176,205,235,325,356,415],[600]), ([176,230,236,380,410,511,559,565,619,680,686,751],[600]), ([177,512,542,560,566,614,620,681,752],[22]), ([262,274,304,341,431,603,670],[179]), ([163,246,276,343,606,672],[600]), ([96,162,275,305,342,396,605],[390]), ([180,210,276,539,569,660,684,755],[446,600]), ([41,131,160,304,341,431,603],[676]), ([164,165,194,224,225,523,553,554],[296]), ([17,162,222],[446,600]), ([171,225,254,284,315,423,554,614],[296]), ([19,20,49,50,79,109,139],[320,600]), ([176,230,320,325,559,619],[296]), ([176,325,356,559,619],[296]), ([59,149,178,208,238,322,359,388,449,621,688],[167]), ([12,42,71,132,161,191,341,371,604],[167]), ([321,512,542,620,626,681,687,752],[28]), ([293,323,514,544,568,628,665,683,754],[420]), ([42,132,161,221,305,342,432,604,671],[420]), ([49,139,168,198,228,312,378,672,678,755],[600]), ([24,54,83,144,173,203,353,383,616],[179]), ([2,31,121,122,331,421,521],[12,276]), ([10,100,129,130,398,429,529],[250,548,600]), ([32,122,332,422,689,754],[250,262,306,438,600]), ([172,184,244,274,443,513,555,615],[562]), ([268,269,299,437,438,539],[562,600]), ([57,117,147,148,357,417,447,448],[436]), ([518,530,548,560,602,608,620,687,752],[10]), ([32,150,152,180,210,332,563,678,755],[252,600]), ([293,323,538,563,568,628,665,677,683,754],[420])]

def qo5 : List (List ℕ × List ℕ) := [([168,293,323,348,563,677],[420]), ([239,268,298,329,437,568,628],[348]), ([20,21,50,80,109,110,140],[348,600]), ([32,150,151,180,330,332],[156,252,600]), ([32,150,180,330,332,539,678],[156,252,600]), ([35,65,95,125,244,274,514,544,604],[426]), ([107,226,227,286,316,407,556,616],[262]), ([80,110,200,230,290,320,380,410,529,559,619,668,751],[600]), ([260,261,400,429,430,531],[250,687]), ([80,110,176,230,320,380,410,619],[600]), ([246,247,445,446],[673]), ([17,222,312],[600,673]), ([89,209,268,269,299,438,538,539],[20,600]), ([28,87,179,239,568],[156,250,348]), ([58,148,177,237,321,358,448,620,687],[346]), ([237,266,296,327,417,435,566,626],[346]), ([78,168,198,222,257,312,378,527,551,611],[174,600]), ([172,232,352,555,561,614,615,681,682,753],[436]), ([58,148,177,237,321,358,448,620],[436]), ([179,184,244,274,413,514,544,622],[442,561]), ([80,110,176,200,230,320,380,410,619],[164,600]), ([212,248,302,447,686],[277,600]), ([149,159,302,339],[242,277,600]), ([206,266,434,435,535],[277]), ([36,126,155,185,215,329,336,365,426,628,665],[174]), ([257,299,329,336,426,628,665],[174]), ([160,220,304,525,549,555,664,676,753],[262]), ([156,299,329,336,628,665,677],[318]), ([166,167,196,226,310,525,555],[298]), ([167,197,227,269,438,677],[298]), ([69,248,260,290,339,369,429],[165]), ([186,216,276,306,366,396,515,527,545,557,569,617,684,755],[600]), ([152,193,223,283,313,332,553],[265,600]), ([243,244,352,412,442,443,513],[341]), ([172,232,244,316,353,443,615,682],[341]), ([244,256,286,335,365,395,425,526],[341]), ([102,281,311,402,526,665],[341])]

def qo : List (List ℕ × List ℕ) := qo0 ++ (qo1 ++ (qo2 ++ (qo3 ++ (qo4 ++ (qo5)))))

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

lemma qo_ok : ∀ r ∈ qo, condOk r = true := by
  intro r h
  simp only [qo, List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact List.all_eq_true.mp qo0_ok r h
  · exact List.all_eq_true.mp qo1_ok r h
  · exact List.all_eq_true.mp qo2_ok r h
  · exact List.all_eq_true.mp qo3_ok r h
  · exact List.all_eq_true.mp qo4_ok r h
  · exact List.all_eq_true.mp qo5_ok r h

def X0 : List ℕ := [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749]

def O1 : List ℕ := [600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629]

def X1 : List ℕ := O1 ++ X0

/-- The check of one leaf with the lists of this file. -/
def K (F X : List ℕ) (D q ws j m cs m' cq : ℕ) : Prop := leafOk st F X co qo D q ws j m cs m' cq = true

instance (F X : List ℕ) (D q ws j m cs m' cq : ℕ) : Decidable (K F X D q ws j m cs m' cq) :=
  inferInstanceAs (Decidable (leafOk st F X co qo D q ws j m cs m' cq = true))

lemma E {F X : List ℕ} {D q ws j m cs m' cq : ℕ} (h : K F X D q ws j m cs m' cq) : Claim F X :=
  leaf st_ok co_ok qo_ok h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g0 : (K [19,177,449,433,427,29,600] X0 28 29 0x3c97361736421f5754d1a9b47b01f971fa4a0248b4a5a5cd68e4ce2a931fb7aab6640228fdd64e8bf3e3f320f22129c4031652ba808e5e7f4179b0e36d7f0f766b0a034e32a469e281911ab267212894b5bdebaf0c967d4643602caa4f6cd347277f782d7837cf6d0bac46edf5a4468efa14854f14eeb3a6cc48267efe494d29c4c027402191027d673493c261e4bd2089b342bd9f80eb771986d486c015377ed2c6b82c92953605b6232456ed2c4f8873eb2e459a9fc10611d4ffa02a8a91f40839c6a7db56defa7b5ad279452e3fc8463224dc89818f278d31932a8e9aa9ebc4db2590b893026c 4 46 0x5012005a801002cc008019200001470000057800005c402006360040081000007d8000035c088012655007132a6038995201c4ca880e26540071329e039a94e01c4ca680e26530072b296039594a01cd4a480e6a520071328e038994601c4ca280e265100713286038994201c4ca080e6a500073527e039a93e01cd49e80e6a4f00713276038993a01c4c9c80e264e0071326e038993601cac9a80e6a4d00713266038107001c 0 0 ∧
    K [435,173,177,449,433,427,29,600] (19 :: X0) 360 361 0x40aa4ac26e78bf751a166bf30080eeedcfa36a28d21a4ed7409b837db6878f33b72ab46b8fa59afde31f8465f1885daa1ee93210fc204986907bcc47656b20eca68f4605f74af5ca7d9d3fbd85c20bd2ee9798956fc5528302d0154717a2da939ce30b01a1775f49cbc22ef6a229dae14a2eb2b9df5c03f742866e08312777f3bd4e5c56b71556756c4faeeea3d88e324c5ee23dd21cde9dce00b93b29661dc1047fc714d740c32a282472692f2fd25a62a38a620389c4441a06bd0be2303723bfe2fc719a7f57a1ad745430a35764ffa17eb7e6296f959219d35911a8ec1bf77b86020da7a1c9697e6cbe76d1a03ee7a567f6006aec01020edd858167e5403e703c6b0008a68a766c8b4fe5cd6d24c20ff9c15f1af312ee80692be6ae62b1f9f2c92f0bf3eee1f4405c9b92641139b5595a3689017977756d737e6fd7e933402fa68ef9a01d8ce3a0d15d702889a420e5eb80c2c38a75c1b1d12cbbb0abf8 4 45 0x381100d4001018ba18014b5002041e80a001380100bce004105b0260c1980101b9400810ae0000fcd002042480001b1c00020aa000040701204c000b05f4005804ae050104a0e803e2008001040b8012e040105502801ea809031d40381f9204400920100403810018f4fc8b42e7e05a173ee2d0b1f61686c418b4367d45a173e82d031f3168483a0b4361d85a333e42d0d1f1168e8f80b4367bc5a1b3dc2d01070168 10 0x540620a90360a80100a702701302f01205a0a604702e01902d0360a5039 ∧
    K [173,177,449,433,427,29,600] (435 :: 19 :: X0) 360 361 0x1428936bdb1812d913f50f8564cde499e757e9b3e584fa747576b206ddbe6542edab17da670d76a327049e5b8f489eae154a36db25e2c59f95b8d0a9edce79eebd432b83fd370e8b91d326e2fd2a181c316544622725e3916c85cc894f645c33a420ced431e77412f024afb75b903b89776a7cf9956fe8a210c3a5a29f49a7205def301cf3d178103e977e11b458d75de1cb80a217768cff24e00b587f7c1be1716d1cf4ec3d5ff4192f085e68aad4959424aacf5cc9ce27aff2ef5f10dbc7c8cca9d6ccf7d4e48b68190235b3a7b02fd8c50e2882f11dd1e89e8968741422d9b07468d7ae859888d6ad4d772622691bb7e4cba6215ce251c81ab373de0254515b6f8e8329f563b7456594c37232c5f2926be781a0c0fc3b1d94a94e41930f48045614ae1fb0a05a7875c78c20697238acfc4edfec16a007518e69f108631d112de46074c40e4830eb9df3426f3798727e4547219eb6c13673c6e722daaffb6092d227cfaef54aa723a5a606a6de4cff8 4 25 0x2809037d4008142a044044e00406338010306c0984de6004192500205d9002019340080e0e0001b4c010016d801038040201bda0240315000052000b02c2c0081c08018023500e0763810034e85f0b43a0305a1d01c2d01070168 8 0x5401e0ac01a0ab01401305802a0120aa01302e02f02d027 ∧
    K [241,177,449,433,427,29,600] (173 :: 19 :: X0) 720 721 0x5b38a2692a7f69e82f493be691bd78fd829130b7707754116a2cdd58818bf8ff836b2ce4b08ffd29db98046444d2d910b594fa17462fde80a4d042a7a7b6536a4ffcf91df3376d7bb2744156e2e03185cbefe092a6fc154f7d691e04c99a9d08f353491dba1424e547189165895f97d844aeeca55c65dd1689fa65d5f3e40b3425a6319ed952bccafafb3e4504b3771772db9636549c61798e58e5abc40fb8a71e669a18d8889ff1d2e649372b6455f96af7ff4afd278d83d58347b80612e729ae04b3b24f35b14747a138cbf67ea863957e569079d483d6545b0135b3fcafcaa955d9eac5ba557ec851cc26bf7b3ad1d07e0825c085a74aa6a7fffbbfd3c728ffcc448a9bb4c775dbd8b2b6d4b07f416c6ae7f8165c56889455b9de647cecf0825da7616d6cc257e3f245d9fd99560491532e05bc506c5baca927e8847d4c8be4d8492b2c153222140c386b82b8a25bbfa6b8730010663153e3f1af784e046cf9a4886f18ada3e61ffe8b31544277a2574721dcd9aa8132ee03172ae60faae4e273e78aaea2854914e0 4 17 0x1b8010138422809ea004060e004021380102c640003a9e00400d7000007900202d3400820920000a870000ead801018b40001816174060702036fa98a2d0 8 0x1400700e06a07c0ca07b02301302e01916b02a0a904609d ∧
    K [177,449,433,427,29,600] (241 :: 173 :: 19 :: X0) 1000 1001 0x50212c33c4061fb217c8e7466534a37eebade98919443b0f77606620651c5d35720617bd874e2c2f037161d1a1c8c14fe3a009e8d535e277cbc92be6a01ba8d6bb02ba76b13ad409a85aa957bbf331dd3e8d6e42650e89ec4a4e43d21391069645b6940cb5184bc0cae34c1ce74ef94487ccaed551678e434dd2dcd34e523fa4d457371e6b6d5aa89e445e70ac6457f0660a1c035c92c30249c5edc15ada40dfc41c8f5aba03ba878e99b9767f9dd0d6cc45538e8f65489414ac5ac4eec482504d34d5873eeff6b0765b5a252e3638550bffd19fe29c4389d49df356ac6b203ffeffdaff6122ed06b0232cce5a361f71a46c524cff8ca4afdf04c563f99840552f9f59185f41dfebe1935c8722f73ce73620a48def4a44302b07bcb32ba3b26ff0ea605c33d82cbb67cd8cd6ef2122359c807b2aea815fe627b3f0e7acb3116cd670304cd8e5447a7e7df5a142aece86f362d62c0b9ccbf9a2d1beac0e8b97aa768432a8354af7342279abbfd1f206e255921594a08268babd09013098bae5600066b3ffec 0 12 0x3801078ce004474700023b285303e54000138e0242c47006086b811027e85f1f43a030fa1d01c7d010703e8 7 0x1307101907102a0f90120f504602702e1b602d03e ∧
    K [435,175,449,433,427,29,600] (177 :: X0) 480 481 0x1dcca7cdb14d86892e609e146a43b30e6f8fd10028193136ac238e197b94268437db66483ccd34c327194c38539f68ed80549efab15ba7385246dcda0c933efcee78ea1a180404713c309a709bdd66b0488c9b1212dd82520c72ae6de540a93cd59ec602f5c171630edf2f2b5390c6ae38881781e5eabe5d0eee2680c0591cc626c343362850c662ac6526950ef23b2f9c4f191ce4da233a09c135b209113cf2e318a281758ca8cb40e301c95caf71cd3ca6d2a0af2263562ac5e119c0d1e3a4ec983c42e90ed185b091df0ef66ac35056ca28b95ca9f148b349d9c88845bfa570445bbd9ab1ce6c5a3c7deb2d631d256f2e9141c749828cf437bec2862a488f5f67fe4789127dfd12f1c9f712ff62ffa472bdb8ac78dc88a6906dc7652b48b19f1a238f9816baa47b8f47e41f57d2e89428c9d1a69c31527acc83db35eb3fc176a7708a1238c92f9a429a94804dddd4b4004bcdd731cda7c255f00752bf6834ea 0 36 0x9400823e20101c8b30600fa805032080580aae04411cd0020bb8845067cc00813fa608783d3023c0e9801e074bf8f03a5f8781d2fa3c1a97c1e060bd8f00c5e8781d2f23c0e9781e074bb8f03a5d8781d2ea3c0e9741e064410f03a5cc78192e43c0e8601e050b88f0325c078182de3c0e96e1e0d4b68f03a5b0781d2d63c0116a1e0 1 0x780e0 ∧
    K [331,175,449,433,427,29,600] (435 :: 177 :: X0) 2000 2001 0x21f9c17b9f8921f986d6dcc7a8de1258425e0291a44ff053c015a2a8d3ae2cac716a514308933542437f4595da1c13aa32e0d8b4d6fab7a81f398425f3d0f18b7241577ee2495879ede8d94037317f594e9846d6e05e7273eebf3ac692b876cfdeab6b6575e1ce4307aa24f8443f6864cabd4185de0f76eb59a80841448cba7acd12679b86b788f64619fc8e81dcad2e50c8f1944f6e60a0aae6b4e632f7f459b09000122f3dba5ccf364bc017a5e1ae181fcca1578debf67ea10a9bce0f4f7be2a5644ff43e82656ceb2b034900611e4248724d2b90a5675adeefac4ca095acf99fa447c29b9bc1664136694d3d866c1d74f45ac68ead4220053f86b6f3652fe826b79d954749ecff79ba86c934ec06b375c791f211599fac4f0f92e61ebc8046020a36b9b5179eba4992b2f2c6df481db455ccbc8ec245f4c182dcbaaa6f4b8b854d3ff9cf2253e78da482be98f9d0769843650c14862f994b854b1f32fdb7dfe6c00634deb33faebd1da8c593b704773ecf36c632e9c4c925e55533379d0099c75c9f1be0946e06dfbba81b27561ff4290ffb0f46ef9763299be481503e4d4734084d9a242d654be0ba411f2b 0 27 0x1a04c116500217a0002156e40185b4605c077200432f70c20843c030240e000da710081b408041735003065b2004558400c426800b0b6480790f560002d9937efa0c8827d0d4df3e8321d9f41937afa0c8c17d064603e86a035f41d018fa0c9bc7d0 1 0x19025 ∧
    K [175,449,433,427,29,600] (331 :: 435 :: 177 :: X0) 360 361 0x103845120f2a260c24591e87dac62fa9ef50ed27044241d3015879568fd4dcaae9e9ad574fb14b2146a5217766795f6d3cf6170de41492b81e817037040986d87d448196a49964c1c12d83a0d8b898145aa5070ca3f386631a196373c48ce6f1fd7198cf0272218cddf2200721ab943c437ee6cdc51826fe75218b1c82caea59e68d90da44f1f07c31ab265b89e56bc80d236cf3b6bb9d3c776f32968feeb99072c89edabcf758e05a9c36a55475afe44fcbc953fd41c26d1d347db79be188776ef958aa461961ead43716c9e56f78432e0a56440510ef9223e64dc9ce5b6871e4885ad70f5438e505a2ba77ca8598beb6e868da32ac9de215aa57ae03c05ed2b99c51c9b7a82d95192a184fbf229f263618a89e64d2c6743cdea72c8dfc55c086998453de07d2824e7b3a00234e9eb35cb678d1e3842d15bd6fbcdc7f52be22afd89e784a56f3df8d45a24ab17eb8fc4143c92df798b97079 0 22 0x2700002268130703801008e60040e5900006e000201db861024380200a4f00c05438000976c00806b20041b8001606ce9b816864410b4321d85a191822d0c8c0168d4068b43a0305a1d01c2d1c05e168 5 0x8a03908902701909608807e028061 ∧
    K [341,321,449,433,427,29,600] (175 :: 177 :: X0) 14 15 0x8557009a621b3109337b8996f6ef0c3b997763e02843eb1d55897a4fab110f8e61e0feb6df099c54ce39f30b29f594cfb8189590830d81e2f3866ff4113a9a24e039f9a92022de1c478fc322de25cf920003db6b8d4485afa3dec1432ec991d11207aab285f27b51b2957e4687985c4938aee3b7b8da59e906c749427a1cb84eb0008e32cc0927ee702e8fcc4bd0d897059095d31d1752c6e79bb436147359f56640d9d96c4f4201ef280eb1d9f046b4a664b1fb7e01775b45638b4d261773c9615e57c51c22783630819b0d791fdbd14c95a9bf4b3f 1 17 0xd8010019c0a000ea2bc004700e014a83c002141e00246080038a05e01d19bb00e9cdd0076e0ac03ac15001da9b900ebc538075e29803b703e01dc0a500e 0 0 ∧
    K [321,449,433,427,29,600] (341 :: 175 :: 177 :: X0) 9 10 0x4db4b13ffca41cfe25a4bc32b29650bf84e80adb71f4bccf793a0032e120757feb481a5032ef478f60e7535562a615e4a1051518d2c847912f02e26d51909285dddd1b848ac8ba3ad43d30e97a712adbb769b0402b5a50067b9d0d2de252f9cc9d3d7fca94e7d48178726d8a411ed5480f534e2b834728a73d6562fe8448e6dbbe80b6ef22754ff1634f0c21ed219cd06844366b884967f719f4642f2b1528cb9c7 0 10 0x2700e0087804002bc96004d82a0027a25601378a7009bc53004944a80263252013c0a5009 1 0xe009 ∧
    K [449,433,427,29,600] (321 :: 175 :: 177 :: X0) 12 13 0x4fca6d3a2dc9e0adb701efad159481ab30d336ce5b36b4dac25ca00a4ebc49dd39dda54cf33974b4a22a36f2853ce484723b2a044a05602785cf1c8c10c32c4e99263544042958aeee081cfbea374b6b7b59acd9a504122b2b2f3d8da28e1408ced84d40755e7956ce0ca1520b62d2910723d5829121fb18af15e18677b47431ac05345e0f0ae784be247cad1430a1d5ca8677d244c086467d4dcf31515f77b430bc7f36559f62de8c228f6c5a7d76af9e49ecc 4 6 0x31008004380000274070066a03403380bc018e80c00c 3 0xe00c013007012001 ∧
    K [5,291,267,433,427,29,600] (449 :: X0) 1000 1001 0x16fd67730d7fde26887542e766110dfa71fb967fc4482070736cf5ee27f7566ab01c5f9db76270f281b475ee68eea9e6cf1098e926e9e8e8d755003c90e3c70a4cfa6a22b20b31e7d438f0e399061622628c3f5fa3878e4e3c2b975d6c64ed94a74d34837e84162a7cd237fa47be29504d85cd9cb0116f4b6d366d02492c91729daa373fe86314fe10608c8c0de538bc654990b91eda250be9fa315d1911d61b5014d0947b842c964889407ec42a2d3556587df697ef9227eb50f5ac3fc6ee6be3a3c1baf2716b46ea3e4a84c00d649d7bdede92846acf1fa37de2e2e6a60ad4555091d0153641cc81d8092bfbe066fcff52c6576f9b236f0d375f27a4f29bdd89c06ab32779c670209a99cb69d9eb29ff195810410fa7bce9134a026123f28aefa8cd4a83f1295ad4899d153adddc0ebb3c042e3312849404a9fc4353a627e9a6add3ab827bc1c6514441151bd5c234b40d9ab575a80ce4a256b82e2664df6796671701aa791a4979851b6b4941800cf9f31f312511ad215fea99983 1 31 0xe04429c5022066a81100f9c00807e6004442302e221100202ce40883c0a000720b00206678041b9ec0481d8a00c1b9500601ee81703b4c04807e201442052d27d1d9683e8ecb39f40a598fa3b2ca7d1d9643e8ecb19f476588fa3b2c27d1d9603e8ecaf9f40a578fa3b2ba7d1d95c3e8 6 0x77058076108075157029076028040027004) ∧
  (K [291,267,433,427,29,600] (5 :: 449 :: X0) 720 721 0x844483e4203dc95ee33ebd6284eeb65592afad09bfc3a7fcd142695fbffcaa1d94657f540a00fe1fa0c443b7eda195533751d2134fd21542c122227e1ab369ddb8af23b067c8aa6369eea17a0addbbd793d18a652caf1b142b916bc5c08841d50a158f4d7d01c16102530248e406daacbe2e69705f67d8e69c2893fb6655a4424fc21243b3fc257ac2ce2c5a2d3f29fc002d10b0e61b3837dda434122d2165c5eeafeead995a73b253fa3f52c9fcd9d504b463d91b2c6fc19482e4d627f36953897d0e4079c5f16b2a19c3180460c7f676bfa5b21e064e399866e2a255bd1d28945e60e0c104f603cbf06a139b5fbd38f17e5bec5316d26cbf8d8322bd142b0db1b947aeb369a9662c3995abde0ff44e2a218acbbd5af0d6d7b9e13cc4d657dbf66f788dbeb3ff23b19169a3124b630bc89f445fde5dba2b8dd36726ce09c6cbfb2261ff9caddebb218b7e9e8943f2c525171946caa5d96b16c435c9fe13f483456fe847c30d735672b6fb169492ad6c5cab52ef1ee5c03f5c6e540a8d5f8b1ff4faee0 5 20 0xe40000d1c008196700224ed8130439c16062ca0041132004155100202314000103a01809af008096a8000652c008219e0102a49002140a80303b4c048046a034b41d0185a0e80e2d0 4 0xe03608b10304803c0280a0 ∧
    K [545,161,267,433,427,29,600] (291 :: 449 :: X0) 1000 1001 0x3741d275f00a991cd07b862ac7763beafa7885baa5f5dd87ef077f36e333282e8ffd43f95d98d7a922b27357c87ec5ee13e7716b8d3564d95a6d6816e6031ee53412eb9678016da8ffc5350c15b4ceca56438d414fae12045d33ef808965386d7e50f30adcd42ac0871f419986ffe21cc294c49da314b58d69e8f8e46d81a5a8f8359ed508bb4c691b726d7c61b997562c9577927540b6a1865ac7be5d1006c78c24a74349a7724ce06b9e23caf2c02bfdf226af3db4c06ffde392b46839c566180179d32746b5167991d35c89f4cdd67dac8f38dc310de3814b909f8a20119fc49a363666a30f2829d9a3bd792087af591b2c03ab4455307f8eedc8585fb39934f397b694c17acb7a6e5559f2573a62882f1ceacb7a027e762005fa2e98069116a3ebac11e0f5a5287e5dbe38fd41a4ca93eb808fa8d5d381755d6e6fbf59736e8ea4442df80ab677220f63ca6cad2319626c3a72cda3a042fd9ceffc1510155cbc27b9eabbc3b89cba525ebda6479a8a1991a15646b5cfccd5c1782b7f98934b5ee86a0ad432acb3a18b95 1 34 0x25002186d8010c304020c3b20041b670021879801131e44403716004830f00818659a63e8f4d29f416690fa0b3467d031a23e82cd09f424680fa0b33e7d0999e3e82cce9f426670fa2c3367d0599a3e8b0cc9f44e660fa2732e7d1a80d3e874061f404658fa0b32a7d1c9943e808c99f470648fa0b3227d1c1903e8 6 0x8109c01514908013107f0db07e0c3012028 ∧
    K [161,267,433,427,29,600] (545 :: 291 :: 449 :: X0) 360 361 0x76534545296fb39e6b4f69880311a3ead1d937823c84e0b109c4326a24c0879f96cb663d946728423a11c8a36b411b1ee72db3c26f6010a48d43b23c068c8e604522074d565033e1bda69cebead53aa6af1d26d8580d15c7f2b770ffbd58a767166053570ae5b2e35f0633166b95741de0e28f94724aba06cb6ed242462321b48f0bf5009f9ab1e26366c5145135a30687506426d82b0263c683bec88bbb09911fc8479be96541f4dd96b7a82e65dcad457fb50d7af65b71a8e170e95b9415b9307efe896d5874dcd05b43461532aa405c062a79b2221cc25e0ab9d906de7f0106777baee30cbf5bfc5dc8b538a71503998134deb30ba607a12db2dae83c5fc70f4fd0c765fd6d90b6f7ae93f65753e0e971d479c49156ff67aa2627c6af8ab81632a5d40366089beee6c379d0f66f88c47e90fc741f2f522f9ecd973013301fa6c87c0ac1973f98a266dbc8e5501e157dcd4 0 9 0xd80100e6400839e60041ccf0080cbd80904b3402822ea0345a1d0182d0e80e168 1 0x8204b ∧
    K [325,267,433,427,29,600] (161 :: 291 :: 449 :: X0) 17 18 0x5f8863aa6bb240f90bccb43fe047d46f50cee938c1d8ec4d8465a18a1b8209e9fb0fd88f86cbf188bdf7ffda17a80b1a4e26a7f759f7cbb1800cd8596c11be376441d76ba9cc7fe21825f0718a3b6ff9762d27bcb46b26eb92a0806acbff3bf917729685aaca9b33f96ecddc47963d9644e7fb57c67305af00a5dfffc757ec8b840e17513b04a81520bc970df55d87cb3c2052a7e3a5a4d97292bdb517aacfba9eb97b68e55a10c378e06e21620e20311634c3d370715206d9d9018c6fd9560d69e6fefd53a9fe1e97c15df5a2ae68c631 5 25 0x1c8000079c000011c00800b3002009c803002a408801360040097054004c80100248030011e010013302c0239822011ccf5008e67a404733d0023a80d0117406008e679c04733cc02399e5011e417008e60780473046023c012011 5 0x9e00201a00409d00204b00209c004 ∧
    K [267,433,427,29,600] (325 :: 161 :: 291 :: 449 :: X0) 480 481 0xb4b51db71eb4ed897da644c3a5d23c04ea4865c012c8577e23240e44a36e9392260945933c1203d7603e817350f47549333c2463dc0662b9e2cd2b0cab82889ac0bb68abb98a31dc1251613a9b9f3093a30b4d336745aa8e129a2f7558180bef3eb7c571464fc3d7aa71d450a33c3b94ee4a4d8b3c4c7823055841bb4bf6df090608ef010ff49310b82b9212e2f25ca39a5b53a1e52c0c20da12962508227b23c9face003aa8382068c7c446964f2cd298a4bdb0ba62188590b401fc12bdac255686855de9470cc06f0a9ec4da9555f6c6ac8c728a7cc291ae3f5796e06446049bca11fdcb504b07f694f58382fd0515d60dc2629b2b4940017733252d94a7dea33148fba3bec59fb386dfba4bcd0254c9b495a46ad2df994d26eeb53e09b0e2934ba9c0534f55d009c60f81235924c0618328100dadfd3158359c3fe51f52 0 12 0x6c00824ae0a8125d00c14b180100f9c00024ea00412490000b070020493c020663a038781d0183c1a80d1e0 5 0xe09201a00c029049048010024023 ∧
    K [313,265,433,427,29,600] (267 :: 449 :: X0) 32 33 0x1aa3a50913ca62779848fb308d9e9aa0ad725a96bbe56399f5ca0b5778774dc204f55c7940fa7302f1e2250f6b5ad07c8616b5d872485d554e614eca8d41f37c1bd245cdea47a5deaccfcb68787dfed6d5345b91b1c210a0c70af4eee6207bcacc05d3d1babc1aa345c3aa1641d8cb6dee2cb912cec15978bfb1858eb0c4ba2a362d8e4268decd5a15bac0827fba3bc09eb8763c1d47aeac263003404b75541d0dcfaaadc8023e3dd6511ec03d248f48569c03b6207c53bce4ea8e7a5c03fc6c005cb5cd46583d8661754d847d3db528857a5e82a1564d37e18526ba681fa4866ea8c09baa789fc1d0f651ca508402704d818155add6a5f1d5ae661cb92317f821aa241c23fc 0 18 0x29000005c80000f38010024e004021b02600d980100494008012e21000a200400ed80100174030016a01c00a731004141870209c418106a618083530a0413984020 1 0xf002 ∧
    K [265,433,427,29,600] (313 :: 267 :: 449 :: X0) 72 73 0x3efc65c382ee064e58062edb720aae0dcbfd80a0aa71cde18af7a55f69709c06eeb8e053c843a53c4c6f7b85c6ba7874b4dab2524ff64ebd6b47ed365221d48fd3da391d8f501f7942c4d23b4b7870ecf6af1756d8d4f04f4090b4d67281a846f54789a136c475f119ddc8ef45a44661219b22c77ff4a46b87b1c60eb214d6ed53031d97e03989d448674f52eb45620904adf52cfadb073bdc598cd31225719f3a0921ff2b59e52001af0bfc93f4561664dfc81e50813d2c20dd616a9f07b7d0dc40b4303d3c5dad6d85f682f2c810325846225bd3803c3f6ddc34f7bef6245cc377356d7af3b0f9fb463c2eedc23b98d3a892bb3e111e2f1dd63f447c9a7966fb8de23d0ef6e064296c064a103b0d1e2fc0b4fcfc204c8f935a4927db 0 12 0xe4000121c008046500201510020033c020082403c01f100a00e10ac048d4068244e2ac121d018091385f048 2 0x202000f00f ∧
    K [151,433,427,29,600] (265 :: 267 :: 449 :: X0) 240 241 0xda2ba49834d5ada63d6f6c4d95f7ba99c5ce5261663c523d5bba0b1617207da0f7fc63dac2a2f1e7bd6bdfac0b8ff38bdab33a387279123122500769c6aa21bb457ec428d75d48e8f6b1248687c7f1d11c33a12cab09d0a469b3dcd801f91c55c20641b940599ceb445f0632b667e28a84c7a6d4f6ba03b4ac02624fba8f98bda1a2412acda1bf4b1db879419b1c88df4f881a163240bc28a743b31d80483a46bd812b8ad58dbf75eb33be216400db7ca2e125a9d0d4610f170739afaf045b85acdc9462a64845ab5d19cfd632d35c0d64c6a2a6d5eb6df29f1e8e4c0c9ec387d7e5a5aed1f60a745f0a7dd1d0117f66d467e843f88f7ae7856769bf9c7ffe29e77a101b7d691f41229f394593df4e696d290aa461d760e89a92c74b45e33c72e4d3444ef33a7d3d0c35661f139160fe012b22eb37ae4c2af430d22bb3da8710bf98fefce55d9f 0 9 0x1980101f64000273200c055d00c092100b01f1c0480fde0280d1d0181e1a80d0f0 1 0xe02a ∧
    K [433,427,29,600] (151 :: 265 :: 267 :: 449 :: X0) 40 41 0x57964d6d9e8ff405853e78c8d8dcd391c28665aeab191eb7f3f9a5d96ab9c537840e81353cbc6de7c54b19bba26db15cc2c6da93fb3dddcc85b5093b4b1456eba8a85e51e06ad9f91b98549be25c6bf1a79065c44b49bb6c7f27d6ad1d282549c183f4b50c4cefcbe897752835bcaff04856a40401ce042041d98d9a6b4b891c3261916fe88dca56299b4aef2bd6d38596841ecf46926324d8e39f5005af54d7c7b27afe5514ce3800241396761c024cf51ac462b5ffe5202d1f60ed0620e603f333ecf4ba389746f6d7c7fb6a76c7739414583f5ea88a70cb15a11fca71c465bed930c26db45d23783db931544907bbd8887ee016ca25e781a77c11fbc369d216dbcb6b276b956ec7a6950c80cc54 0 10 0xe00401138010019400802ae4a0004d002004d8010015400001ea0340a1d018050e80e028 1 0x3d005 ∧
    K [163,3,327,161,265,427,29,600] (433 :: X0) 84 85 0x9869c0b73133ef89118bc3b27fe6310d070938f33d1b05b29e2b5d117fa95806deb7dba39de4f48b46408af259f1150adb09186188d2df779303e9e3a6222348df95f647429cfaf7382238f15089f36eda887e05f722657f78c557070b23847981f5ed686321e91671fbe720420dce4a2161caf0153e96a0cf642d019487949b35707630f133f5f89820071f31a9e137c12e2a2645feaf432394a9fd6d32722b9b11e122c400b3f935f14805b65940b2621cd79ca48de808e954084d4cb6cab4cac982e4ab424bf00497f2726325b7f086a116557b2814f479959b727c61c683c1414af9ab040bb9068c9c2d41f17da6fc5ed589ab3855edd2e05aaf626c0a44bc895a74d216c34675c40c24fba7a216af46ea188753f0919db43931435832a027e2b9dcea402d132fc0a2a2a3bbf7e89de8c 2 31 0x72000053500200a70020039c0080566004080d00a005c803003c8010079a00404b001600b100200ea40a00136004014301400ac80101f2c00803f6024038900200a280300d5401804ba05c036b00000e9809002e4ac82a061c4150d0460a9e158054340f02a722a8150d0440a81957054 7 0x7302204100101500102501107200c04002d02600e ∧
    K [3,327,161,265,427,29,600] (163 :: 433 :: X0) 480 481 0x9b43723504f955d0b1b39f4c93e08be5371779ed2a39fc7c2768f85c5bb6c706ede30bd9277415a2040c99034d8fa9ee414951efcf8a2d59564dccdb5fddf5733f0bbb6f978c64ec5ea10f931ffbe63577a50e43f45c5c4303f9ef446720863401fbbc97b105afd70b4eedcd68f1d159a8bcdc4be84f31b996ed4c82ac5a6206d612fc80cd6d2cbe1a79b05c5961b44f743cc3e06191120239c56dd474e6fccea73a17b585b382b8913372c50725a7a768747586597a62a1c583b1be6f9b74d4bf2bd2658321d1600735b80584a1e4f330db38a7ee05f632513e31713a1d8d8d5f284edadedc987183556d40a9e364923a6594f58a9faae342f4687ee579228ad96b454326575b6aa1c50c8198fb2a2816d124240bf34b11163a0ce09a8606198c0a11e46620a9aa39ed674b90a891fe7bcbb82b3a7f8dfd8febbb4fc11d552b3d8c140550e588a9690a4d40cc4c2583ed93d2c3873d11f6e84cae1e9c8 0 20 0x6c0b835d200014b9000065b80009acc0083ce40081bb0004007800b0448801043d20500c8301407ec80107a2c0083c9e01003fb01201dc809032e4ad8f0061c478391543c1e15a1e0 4 0x15074025059026088074007 ∧
    K [327,161,265,427,29,600] (3 :: 433 :: X0) 4000 4001 0x7ca1fc926948fd2e974908a8528a34408c5e98c020ce050facf12a28d2b280c38334c8d300946e6bc9d894684e264a084696e952350d86cbe446e8d94d27fb8f6ca0d6474e6ee3cef88a06925cdb3db541c6e0856815b063c1a2fe65e4158917676535e5f3969ef591e23d21fe31a2be2fc3d1e5b3b877a1763353fbad160fd56311adfa6c17f5388d2595402a8270a67bc65ad8a133bf7df4116a4a13ad00f8eba97dd89408be5bc1c9aa9f0aad1d6eaebf2180d0bd870feccacbd7cb84adedd9f1a0353dc40a8744cc7473dad42e55d3c8c127dc69a958b7ae0612128b43123b42ad7b0cba1bd34c47a6970e0fb462b0efff7579ee3b45297a33f5b0cc450557efe8cd5e2e643013682898aef31d10bf33195172ffec63eb292fa45436f21a17a5c98606e7a61e715aecd249d31f08c295a8fb2c7a930394b894f8da63dbb5e08928737d30674d5e697c25c7f6e8446dde5c66b16983e5282decf72f800b0b70e060827cd9d933258ba22abfbdd0b6528797762a73d9e6a7419901801a2fae588bdfa7b46bd4fc4653e53c0d316da11e6917ff8e54c683119d7b2fdc3c95d1e12c13447c610f30bb631bbd69c0f9812226d6d77401b09025f267810d19526bfd58cbefe4d8c9df00bbccdaf81c208e6882db15469a67f26 0 27 0x52000f5e50ba1453800039cc00a4a5200c2dfa2ac11b2801165c4008c364008e96300290710022dfe02228e360040e4500007220291a3540005132005251705833c58011653c02033920044b39012145e8a912cd406fd06a557e81d019f40e80efa0 6 0x151b30254cf00a05803f0790241a000030e) ∧
  (K [365,161,265,427,29,600] (327 :: 433 :: X0) 240 241 0x133aac046e8827f184d6792c0b7097242eb81481d4c2304a8d2fff8ab5f5d4b43cef410313f3c02a4612ad39320c0332f0056f94f2d97cf53176a5bfd898b288a0ceed17519542bfcceed754d9d52937669639dd107b32f7f7b0f24a97248a181088e7c50a17948ba0a21dd6664ce74fb75e167b22413a0c37f2c73f965ae98bef2f3ea9b51221a921b9b3d098f3d94a7bcef832c63411a9b317be9c2618a9bc36b57cbcc78eb10c3728fcc920a4e28867bccf31d1c27bebe3fcc467f509887a2f0b8e3b477dca05805eacfc53e00ef6d49a88b2f674fad956230fbc90fffce8f091598d46a514141a325a72080446f74f165aa1db52ccebeb59028ff8cdd259d8aef63eef7d7d6f029dc9cf6af12b4434fa42d9df1feda6cab42bf7bf166c43e51ba608ace057e7f1f62c611dd5f7d12031bc78678d4d98bd8cf63a68a9aa30 5 21 0x14800073e4000029c00802b70000459801005d0040014a004014d00200b800b00f3c02032546dc3c0b17e1e059b60f074da8786a6d03c353661e0e9b20f0d4068783a0303c1d01c1e059b10f0 3 0x200504901400005b ∧
    K [315,161,265,427,29,600] (365 :: 327 :: 433 :: X0) 2000 2001 0x8ac590f1be61517b2cf436433f1744bcee60cc6bed5879cbe68877d4ce4a723ff94aa7a56363debd37860dd3e39b55442a5d3027660ee2f0feef87dae28242a3a2f3c14c05da6ad4292a22789f25101812edb535f9465ba773c6118ef56c31bbd1921ac75579326de9f66d5c1be8b361b544c46afd817e84f6e2f3bcd94d78ae4253f7675b18c31bb0a8f0a30cbd6d21f6c6f88be20728f22d1c7a9977066e4c008c59f3859f9a9a742eeaad4a21db85857cef71ec7239d50bceafc29dc5fff4619dfe83eaa60c419a7ee0e6895c0f4e430682dc5b432f35d9a9c06900f96dffcbb9fd4928697c7e6c9a6ed1fcf9b1b1169fd0bba91cca2f65e1ece634cfa399d9d12c6b01b1ba226a5d9352d755af1a25c00af9e2901826a5e2863b5c6059f2203b87ad1898e37cbe71a5f883b205f58dbba3537ca04157705434d39da65751a2f7910301c564ee4ded3872546e423800f863c26c3e8e89c2c552de4921f34f6472d5657c51e5c4c1027cab2da2373534c25fbc8350c15eafb8d7177b4fda2c1d2986293eec20c6b2a4b54ee5c0f8c0a34f32996e8b9cae25afb75b52dfd1c45ab0 5 16 0xa4001f4720000b670000a1780700304228116e0001dcd00205aa85400388059bf3600404f731a040900b0053c020086a035f41d018fa0e80e7d0 5 0x7d25204202a04a01204904f000058 ∧
    K [161,265,427,29,600] (315 :: 365 :: 327 :: 433 :: X0) 180 181 0x1f531c00e8c392974fcb1499aca0843e93b6ae7a09b01db82072bb3408dd9b04470bf0d0b7c805ef8930ceb49602da2b16e1dec690f7c924bd3a9d678aa86234dd04dcd0eb12f4eff6b7b2801a5996aefe9dd1c20536b9f12d6b7e2af8be3d5646e07bcc15bd3ede11e9d0f1fef39689f829db91346dce465b74737085f2f4b3dfab84a27533e3f6eeebb6db2a057ec400896bb21968691ac27d2b037a7daa613a4c41cdbc0c61270650cffea3bfd57a395f891b355484c28dac2008f0c095c9ed315357e40ed7303cefb832f02dbdae7edd1e6e1ea49a4b3d0d67dfdd499ec54174952c4ce73aa0fc3a5022373d27cd4e541dbeb1b8bda110b6e9dfb7118012c850f2ff39ca108f84f42ce9cb4d705eb260361c9e4234463ce406a65e54231191f48db6eaee205cc13ef1b31b0604 5 16 0xa4000207200002270000219801008a40180ee200405320040191801008e02203232004020f008054200600824008073a0382d1d018169a80d0b4 2 0x4203b000047 ∧
    K [17,327,265,427,29,600] (161 :: 433 :: X0) 1000 1001 0x5e49d69f42f0b6b27a1d65ea398daeaedd31b0c50684370b6383cc10c67da8cd8b2f718b9284d6637f5f6d123b4e7401328d7d4fdc2406fa0fa6dccfb4c5453f6cf45212b7933d644b826261f7853a4999001a207b1f9c10d8032c5735d9b0532f2f28814615549d28943e5561825f442d5cf92873e2a14ca599d5d7c1a504744fa64986fe55fac2e280c6bfd38aa3cc7ebe7bafa22c7de3ecbdd641bb8eda1ddca2197586a4b142cd7003112a31f9c2c337d446d5becfc6cb9fc23c94ada990e073c7cbb31a3fe741114c2b5d6798fdddcd97cc0ba12960225b4c5c33f54dda385aa713d7d96c2c2765434b1b6ce721350f21e5d9849e97b70db6ff9211333da80b6cb2121a727d728142dc396c852a97d07ee530d8327c302f352fc8ddb04d2a89fa979e42b6f0e620ba66d848f0ff42b5250b7cd244c6d98c7fed908e3c34e1782d42f29cbc3a48cf0a7998829c829ca6d9f953c2fbfd8d392286bc122310974786df0b07139acdc7b729c890a54c0f3489c4ff0a623926c91a4b7cd51132289746d7a3de50ad9d38813c 0 28 0xa4000517200028a70001d1b800049cc00836640200db200428948140a26c008363a01828830140b8c8010363c0209df60240eae004288880a0a63402017d20240c7501a7d1a9b03e874061f4226bcfa3535c7d1a9ad3e8d4d61f43a038fa353567d1a9aa3e8 5 0x860520020ce03f02e000036027075 ∧
    K [327,265,427,29,600] (17 :: 161 :: 433 :: X0) 720 721 0x22fd154ac4e9d4390b7331b9a4541d154d4eeadd7c6dfbc3885b034cc352f39d8c35753767cfe1dbe69f2f858611bba41aa0e5d52fbde95b7ba062778ce3786cf43778671b850a9970b6cfd4d2bd1dd47f1236fe167ee88b2fdba1f89779deba6fa917b61b79ce46055b002fa5b66f96f20bf441eb7aa938a38543c4b70569197d7d760676574285be525324120b4babb1b9396c4b9b5588e3a6a4784b4929006535e5fb7badb3ca5781d0c42ad30e459b81ac578a259a7bdf2e86f520a395b3fcf262a6c757faa48d74d75f3049e1ad34533ba98b479848175c09bba7597acad2b1c29a3cf47263154c5a6ca6abb71eb84f2cfe6036e0f73074b98e7e57b3e9df067e5145be4732ad27389e0c212482386ccb970ad7509863157f7ac17dda252f99dfb0bc185a9ea2b15321242b14633b2a3e9f11e156abdf40ed4d512d280c284a4a54268c15244f64ce28b3fa69dee08e85de6f0a990a5033486d0ca270d52039df560e405dc014fcfceba984cc1fc135de9e27b6ceba3cf6e0689044e33b72cec1f7df93c907de5e84c9d24821bab36dd39976d6 3 23 0x520000fb900010538000bfdc0001a6200410f20041ab1801039c00102ec400826db00203ee806058640082eae0b00d1200c0f0580101f3c0200f920040d230c006918cc06cd4150d4ba038b41d0185a1a80d2d0 2 0xa03500005d ∧
    K [3,265,427,29,600] (327 :: 161 :: 433 :: X0) 720 721 0x7c04b11d2353a749ef64179a983d123e73ed6c8fe93d3131e4c97e3cf83c4f4ea5a8deb494d4bad246c1e59dd5829f8ab14f391393842636ea575d7d65feabc4aab743492c285de58db4a6fc70731216225be9b8e7fba19aea4c7f32d5997bc0850bd35aac0a84d23775d9eb5601a59b301b5149d62154a86a326b4376626686210e43d240e0ca2a8898ca9f46533e0acdf28b5fe67b06920ecdaf01e0a5944966c3bdec0a005af575ffd6946708ac0d42428cd03f0a8a28b30d07a779cd7a4338c0406a4df9a886f3d05187540d72d6ea2129035dcb52274cb4548375a4da0c0b86cc093e830af49639439f51f9d9bcb91bfa79e32dea6f6526b33bf6b14f6664e063763606841c420dc6fb9605dfea2efec2af39ea3b0c28b8c975d4069c477f7fe73fe0bbf75a5b9a1874be10e5dbcd47813f3be4d2c05df62e1b71c9cc6ccc6569ecf4aeffd3b9548226cec663 0 8 0xe4000ae6e00057d900005e18470abf42380912014026902003020060bd 0 0 ∧
    K [265,427,29,600] (3 :: 327 :: 161 :: 433 :: X0) 360 361 0x2c77e5c07fd2293823505096ba236b383d739638e54a4396717b9c530905099aa19c4338bfb6d1d6c2362a35cf723a3877a833afe68b4f0f6cf3cc93a430413c988731bf96335ed0c36731a07bd6163a8af38dedaf4591948604e89cbc95a2823c1dce16b62cbfe7a859061752789a8aa86736ad1d2298ab46bddfcb4503c035c3fac249d381d1f8e0ac25bb6d0eb5e992dbdef1586b83c65d02430e5e7e3e11e277f6c26301549bc2a1c1acfe3b22c777b0a0052aa36f69ff3cb50e86947e14b9c48295ffdc0965eea189b979840372917d548b7f2c255792772600e26451f0d13e3cac95a0444df14986b8e3681e20734d5b7fd17b1dda62283e4443fb0620e246aabd83745755206fc28387e8a8b62c3c608478102ac42080cbb4a5b2b8519371e513626232190c75fef7091c9b97f33288a050bda1f3cfa98055eae4dcab3f357cc604c3f68f38893bc7a 0 17 0x148000091023004f200008e700007a485200ec400804b802000e10e4133b803009740303cb2004024f0080f3a80307110030666a0345a1d0182d0e80e168 3 0x20760030c2000019 ∧
    K [263,253,449,431,427,29,600] (265 :: 433 :: X0) 480 481 0x4f0eb1f54e0651249f32ce02c061ff879fbc719b6cd56b779b31037c3b7acb420a04ab2e96a1dd4ab58930bc6ffb4097ea00940e1893be8caa2f2d2d1c9eda15c47daf346a2d8e1013c1aebdc5d9f0bd84323498a2ed0d9c19e04ef0f2454f7db66494f7331bedb3af899c5c5c42bc0e0ada9002a38a469ef40edd22f3d507da267946d6c0f858a99ea2d2eced289c82fd7358240f9245c896e0e623b4fca4888c35024b523d7b124a3922b11eb09c75c1da375e6a807d963c309d3e57bf49a484bc2142c0ea98859d2d4bcb1a944a121a5aabcb718bca33060e7ff21569e34fa87a65a3989b0061e1518c77d8e4eb9df1edbc5b9144059b233925dcb8892b0f00a83a9f9f9dcf759ea33b48793ce999a3786b2f41d060080402d7c4711aa817cfcc320c1154fa64746adb62bc53996cd0b3f207b2e8a270e623b9cb2e047aa0e6d62fd9fca9a8ee302eba5244bcf3502b31500e49e79c894de1fa0124b3768a74906708ff347670cd38d11122300f47beb249cc2b03af0 4 48 0x3c63027ba1800f1000409f380003cd40081e9a04c0cbd014047087503ddc00022ce00408990000af281703d940081e62004069700019a68010169c15001360040aac01e078580101e6408001aa024048702803f39c805b9c3b821c605478171883c050181e08c0c8f07806878170be3c131c71e09ce30f01a714781718a3c0b9c41e094628f01a70c78263843c0688e1e034e08f01a700783501a3c0e80c1e074070f04a31078250be3c1c05e1e0 1 0x8c027 ∧
    K [253,449,431,427,29,600] (263 :: 265 :: 433 :: X0) 120 121 0x29148e5f120dba3bff40f15a4ed81daf18ef6e46f4127e2e70f31a7e0ad22b7811bad89509e5f606cacbc84a6be3160e949bcebc7c960acfca8689663c103430147e6f16a42bded8238eb3573418d81e6cda7ea33bd596ddc3bcac8b2bf816b20136e3d585dddf069eafe662befc218352d45203d90024ae8501b242fece5457ff387e8e2b5d6ebc1cf8e5228ce703b64118e6e15e95665d9c9c19fcdb256bd032888c40b6c70ac7299f906326f490b8026bfa006db6baae2a65583a741c1bc3e099fe868d7adbb407e38c7247f139a8d1030f44996129837fbf2a00ace75f49a8ab22743f5b6ebf846f61a8998f98b2092d09a5a597ac310bdc4dda1bb26deaa73855d3605dcd976c8560f4fc71356e71995bdec84029e979e996064ae8308b293d7569d2ede41264c1a4f8 4 36 0x3c630062000805b5002027b800002cc0080132000032502e01928010115c0000a241d00107000026482a004c402001b6004009700605248030020005808b204000970280081002002941303c460541e2504a0f12824078940e03c1a2381e3501a0f0e80c078740703c140601e230320f1e01a078941383c4a0741e250360f1c05e078 0 0 ∧
    K [449,431,427,29,600] (253 :: 265 :: 433 :: X0) 1000 1001 0x21faaf21c0825842646d53b665dc70b3c48c0506b0b8a69f65368abf97e283a3bbde56e7169d7a86df8050bb9833f22731e34eb0e5ee42fb4855cfb662e51a3175f03bc88b961e59508215b07b531a0b2dc1e6e21a0f03ba0b619da5972ededaac109d2f1f3c97d0c6264568d79cc271630da1e1d58b2f44e9dc8067ac15bac4c373d17935c9ea7009418c6e82dc56eed8c43836aac052dad9243f26d1e43937f5388a54444c4b5bb22707efcd4463a283ffa2673044607b8e61ded60088899097eb0234f887d7fee618aa2a1aa49fdd1c18a1953c7035bc740c268708d193c19173ed4771d124f390c1634480e5f3c039adda63786a12cc7bf985970c73fbb80416922663ddfb9b341cfdd9d0435b497062a74a51f8fbf524701cee7af6232b6ff6c433f27dfd6893df328ac7154fdf6aae061dca96e5832a3a564a6e39f50143b4cd63210bbf239fb31114ee56483dab6d4258b95acd434064d1fddd6d2056d362fd201b7705353a3fa00ed456333e2dea1760a17c68636246656348a89a5cc8728d4178 4 23 0x7a0280677000033980104c240005a920a82a120160b5b8070b1c4050e7ba038fa0a0307d118193e8f00d1f44a09cfa2504c7d1a80d3e894129f446054fa2503a7d128243e8940e1f44a06cfa380bc7d0e80c3e8 0 0 ∧
    K [435,5,431,427,29,600] (449 :: 265 :: 433 :: X0) 720 721 0x7ee5e8f19903c8621582d850ce53d7f86c78e402c76b5a18a1d9cdc9447b029aba2e7b9abcddc73ca9a634338bec22622f70e643ad45fb06c0babb744f6fa74d92ffd34d6eb455959ed253467cbe91d6e900e8ff172d6c494fc31b71d2bbc43763f2c546a1880c45521959de59fad3e2436626060b65018d10dd90e9028259e1fb14d94d0b47d2dbf6ed29e3045a5365065ce97640199c80c3a1457b820b9214c2871d1432a498efdebc3fb413142948108be9b6863196acac01f4081ab24fcb0cbf801acacf1d2fe30a083d16851ee6683b60b1e14b08a967ae4762a393694c60f90f92b284b108ff3719352943d845375e30ebb6f3601588a23ff78acabb13301a3afc7f5da6ca6787feb59c7f9f37579c218e47ae27243a6ff1fcb9c7df450aea1ac054462c32e5b457faefe7c84f0b0a8a92f3b65a99e67054dd0f87bd1b4da0540984267a7073c233f4cfe0cab413a70d5a525a8d08e41bbf0bec4ac24e5bf4f001fbce51a438c20e03c9d66155cc54b93912bb7b688b9d701e5c9864d65ce9ff1d7f86e 0 18 0x29000260e860057d40081fee00009b30020e0c80005734008136000811490000e1580a026bc00018860280b9900207e58010455c0a01fea034b41d0185a0e80e2d0 1 0xe3012 ∧
    K [5,431,427,29,600] (435 :: 449 :: 265 :: 433 :: X0) 360 361 0x3e992516a98e650a7bdc195be507a8e53cb3a1d1e837632149565ff00e07bc322bc8687591198159b664adf8193379a9aadf95dc37f8d065a4552744f79e5bc5a6cdcb979ae4b96381dca301633e575b0bae3d2c48aa8f7aa0113e2cebda17943b899139c48a925aacf3a2e4f05e7b0da16bee76f0d9e97aa666aa7be4520fcb01a374c2b8fec5a9bbb0f90fade43e8a39f008ce7f1d66f28640a590cce4711c9f54db230ce1f5db90461b6124d4f9d5e9d02f7fb6c306ae6dae70b468b04e1dd385dd5340bf7dd9ad6131c2b92d6d2519db4533670e8670a562f418a37b7bca9f3c576bdcab52862935c8a700b48387a5659fa48350dcea75488b67a74ba23d464f6e9256417abf73ad790ff202638fa6e9433573d65d7c22e618579d44abc32845f2654fb7d835dd3ad48d5d68859848115c74f700468b0412fe9cd6c6a6453ae8e3f78686747f96ffe44dcfe729a4822757b2241b663ec3aad3182e8 5 14 0x2900012fc8000c49c00003e6004043000401d100201ee02200716004038f00800e28030072c39803ba0385a1d0182d1a80d168 4 0xc0c4003005000004027007) ∧
  (K [421,431,427,29,600] (5 :: 449 :: 265 :: 433 :: X0) 480 481 0x24313f114d21c33c8e48a91214bf357646a967296fd5cd4a614313afcf69bf4f30269f6f6fc3d2de719123056a8b7ffecc1c1f2685f6b9924462fc4d1f81e5276e9f78dfbedb54603e5cc3a7f8f267339b4227093ec7b2179ccbb9c44f9ec4da9c9503e0e4754cd29759d6f742c7bfdd71e437af8aaeb9166270635a217b65394ca9b5bccc933ff89f5318aa1f2c849faf11e538fc6faa68fbb35feb62bc3819957eb65f44eadf40a581185fab70bd7b023ca5a75241c3a806ab80ca5ae711fbf08ae840efdd20038f3758bd57e2b014de07f6513d06edda5c4edd8f6fdba941d9016f142c7c0a3d7be4f62dc9b2c37050bf227ae30926627ce64ac3340d9c0a58b2f9c9fe363a2a09c27c7bccbd22f5eae41ce94f52284e4590d9cdb5992256ae3f1d422681bb1273ed9f5f9ecda965272b27a35844a0690238e293cd6a4f4165c834ac010a85a40688f84a228cb9836ee89e465074faa0a722041c9834666802ad810e16a9a5103bce1c537355a6ae8f4960354 0 15 0x52000347500208859ce04c2ce680e3200007ad398049800204f24000102e0f0098701204c588400974070f06a034783a3963c0e80c1e0 0 0 ∧
    K [431,427,29,600] (421 :: 5 :: 449 :: 265 :: 433 :: X0) 720 721 0xbbc465d71475689db8d2a28064753ca62f577f41669004e26ff91d62c026845a251120f8e3b5569a464a81bf0098e97a9136fa45c87aecb0b395f6660b14a565e03ce3cd458832413f226e5e689cd6adcef935628485de447dde0971c331419522b03ea5a6d6957dc4a4e924e8e8ccd349198a0e6e5c29644a579e5f8f179a115e534bf5c62302f651cf08700c764b317374ad731c58cc88d1605e2b25c4dab355d4dd9d76b06b96995ade9132a95d5a7f6132f493eeb133408eb8b3f3911dc08ac86546847db36a46be914a0833cf6db5270a8cc1277dde9cfdcbf82dab557780828348f297318c188fc8fa12942b22ee7581ea9ddc59d730e5454786f383c1a8c8b576ef7888299b369e47c93ad14dfe4b9b4268a56a67da84911e3e6920ff57c9ff7acde335911e9722cdfa4b9195632818b5df798f99acb4ad6ad521c3ff4410432a71d455ddcbaefaac223ad3b2b31501682e162fd355733b35b5b2b210d3db36e16b89aae32305de571c16b056f0f183334dd0647cd8e6e0430 5 11 0x520004ab500206f1813054c40083de00080df808828658010229c3b844ea034b41d0185a0e80e2d0 2 0x8e05508d02c ∧
    K [307,267,343,427,29,600] (431 :: 265 :: 433 :: X0) 480 481 0x103e041bcfc3952ea40df6f410cd50f1b9607ff1a3468638334fcd130001dfd1ebadada996065fd8dababe0992cb2bb323cf45d5485c227d9cfce612777cb869c3c4a1cb76305a03e4ad5143bdfaaa8663e7b20e76e5a91007638dc822d89f60bf471ce1f0ee7663fb59d0df860f88c3cf573ec4d57407d14fde4f853fd7127d28f8a68865503ad403ee55d351f956aa15a60df9a32a2d159cf317ad18b1527996738ab3e6287f80ee70861a761c72ecaa9927e40099c101c6349875b6dc1ac37a046ae23b6eaedab0c93ac4c0418191509148da511b8b709f695ded8cfac127bd8180b3ee1ddbd2397b0ea912b8d49a93eac9bee039c7ece352d335ba522d5aa5e2f2f2d07c9e25b99865ede7ff58e08526b6b3ab3aa3ee7318abab65a7da5d9c7495c13ca96fe11160168ec36420af97377cd4c92cec117c1304cd3fe0fbf2977f008fceb375687ca97a71bdeb738128b43707626dabbbd6ce94053f52dc142e2f01814485c6cee36520047235300056a 4 12 0xa4000052000802a70000abb8000bfe8d38051a0040160004198580100ad4018026a22c78351143c0e8891e0 4 0x1a13d04b02a08303b02907d ∧
    K [267,343,427,29,600] (307 :: 431 :: 265 :: 433 :: X0) 60 61 0x27820ec25b737de6e72d016ebf88ea633272f39d1af19f1b9365b0908c3fcab714d908d62ae27553e449f32063de3580d719ae47b3f08c3c19b8332472ec56edcb7e8d0424a8b1205d76e746774e8316fb3d0af17f7f61a0d9a9c18f5decb9ab890ccc07d7d670988213a6d297198eeb7a61b037c877c056aa6c24054a3d23621a72d1781e4083164148667ec6d406a99a14787b73231dbcc23394b67375126b55572e14704a137940a38ed74e648df7a4e985f46b495aff3eb73b2cdbbaa9fa7c36aaf717b5aa8dfdba932ae503b9200a4b12018c29ce3ed38ed4a1e68cacd0bb8a4bdfe2f95401ebe58b4dc556dd2fa35d6e4edaf062a4d3a15f793da46aa98f1c0a23f94c3297656ca2e28aafa32b78ec5a8822df42b1bc1 4 21 0x148000021c46001ee00001e700200798010029400800ae00001f90a800408b0001c001001a41d001c9000004d80100324038012a000005900200258010043c020066a0340f1d018078e80e03c 4 0x1a00201200308400403d008 ∧
    K [343,427,29,600] (267 :: 431 :: 265 :: 433 :: X0) 720 721 0x42b51f013adcaed01153ac706f0d3d927650023f75f636e98ca2adc9e2d4d82634577e28dcf14db85e58b3f23dd965164ea54124798bf7dd74ce33e8ac48a1bdf195185adbb92f493f33c037a82b1b3cc9f5f803126632598976730f891612ceb11952815b63ab5ae87d512eb85eab87bb4afdb8612614b3e68e0703ebea6d0dc5c58e8cf5cc1c7188ccba765a306ca5381422fb590de313ce114eae7e4350cb52e3ae4739c780b706ede268cf437faa6ff414860f39a313989ec65ddcfd494118994e7913ec3629a5c05589eea5a0fea2617be53d8e508c2c0a5dfa655d59bf71f3caf388d245ae3bcf4710164f1fa4f06cdbac6e8755e48cc89ca7ca9b747993657eef6c15bc235528ab25d5ce56f30288f62d855d484c140828444b4c6b30b1d5fc2b19cf6e9b2a552c1c175a9ff92d6f0bf3c9d2034dc99667eb1c650 5 7 0x4e0001e7700020ac8000d09c018463a038b41d0185a1a80d2d0 2 0x311400f061 ∧
    K [279,445,427,29,600] (343 :: 431 :: 265 :: 433 :: X0) 144 145 0xed431cb18793ca3797253b09271714d689b072780eba4b9197e1b28e1f298675eb0451b5a17ab14cee8675d8266e28b525a26e243e37b483fad4bc7cb6a831c07026cd8f588ccf32b75efab0392e52cbc19f179da959872ea86462ffcc125529b17b9f96c1c4926ac6e8df090806b4628e9a9825b22a36eb6e75cdf62baf8cb5d29728fc8cc5b2c2b52f57b41efba107c3a1c81b5c9335637ee760da8a3847d8aee4fddedaa52bed8df3fa9ef3606e9066b812a085234fba5a8e4aee53c880fb1fc8d3faca6c70592d33ee20778d78463dc5253badede363d7bdc403ebb6dd7042973723e36815e24b91508a26fe46a0ac14ca24b083388cedf57f852495e9d68220bb0f7a36d04be74a39e18e393f2fc0 5 29 0xb80003f1c460171200c039935201c78060356400009a002c016117a12108bc090845d848502e82421172121081c090845c0486a034243d032120e80c090085b848421d4242116c121c8b5090f40a848782d0242c16612010b2090180c048701102421036120d0b1090 0 0 ∧
    K [445,427,29,600] (279 :: 343 :: 431 :: 265 :: 433 :: X0) 180 181 0x5613a5c654e7422cc35a5c51c53df56d9042dfe1dd1ffad240232ed374d842704b496e8547c37b42de7f7ef83843f5c6a643eb86d455158b1facb3f8e5759b2f5237a51b57b1e91e78c5b22d3a21910ea4957de7ee3288faed783e063c64fc623dc7dbb95182950207c217819c77adfc59ce9e5f3194b7ce6a479daa2a9b24bb01b8d1bc7f5eedf9464a5143aa49180363772eda3e5810aa06b65b067453504916f8151dca2a007b6284d295271c9c4b94ba1c4ada1234f2979f84350d14449f98fafd00f3930879f162c27b56f6fcc03b734bafb2ed93dff9c7685174487254fecbd505ca32484d7c03703ac8b4539d9fff9fb493afe56438079a3ac58da107c628a7e73c5d4844 5 25 0x1480004b3447012ce0000a7d032169e8150b4180c05a422f02d2117616940ba0b4845c05a782d02d2103816908750b4845b05a582cc2d21036168d0b10b4845e85a422e42d3501a168e80c0b4085b85a722d42d02164169c0440b4 0 0 ∧
    K [307,427,29,600] (445 :: 343 :: 431 :: 265 :: 433 :: X0) 20 21 0x168502c844644baeff713286914f325a1d2b00751235bb52b74de81f3e189f4a87133f461c29afd6fe3f76911204632f4e138d8baf6a3c8e255b8e89a0ed2dddd1a55a1b3b7d72e6ea3bc1892d4e55b0364839aaa9907eede69bda13cc468aa72e7b907c7b82b4868ffd9a3951ee3f2ab08bc7c5f4f7df7e68032f9a9ca0a9fa54e5bd5ca2a6ac35ccc6ce52bcc0d13454c4e34b71b75a7d9e9954f1d06d82841cc66fc3ed6ea4c20e03d64fc5ca1aac1a9f615bd8ee1426dd1ad5b70b9ba658674d04 5 5 0x13800002dc000016a22c0535114028e889014 0 0 ∧
    K [427,29,600] (307 :: 445 :: 343 :: 431 :: 265 :: 433 :: X0) 360 361 0x6705f304a2f04e68c0580713a78cdbba6ad09f5942ad5180dd3669cd25c1959c1d44f55c6a17f490a0d3116b9c333f9fb51caab6597fa78f0bfd0f3f2379611e81a0138049434333a9e81cf03d7d851a0af078dd005da536a3b7057610a7d8bafd8aeb1626894e0987d37e12e92f7da8c2c58b168da9278bceff44944fb697032cb557d5649a6d8d0453495bea84b0a4fd165f25d96b4b88b4b9480e6b2fbfd6fe690fc547d5ec92a61a0d046ec05d7e85f67819a4d59c36f951685f0c7c5439dbe29010f7a943134d660f1f365a1ca26d37037665902c4d3306db43c8fe90df08d09b2b2ff6abfb7cafd0de4d9b15334a70a1279bde1feb4095ded240c578e09e21342b71c914bac7e6c871de6a575d23d46b2d50e0bca252015d46661e06786a02a573454119d638935554ae8db4ba5d237df3900b3078 5 6 0x3515e02e70020176c00805ea0345a1d0182d0e80e168 0 0 ∧
    K [163,426,265,29,600] (427 :: X0) 72 73 0x1dc0a2801b6cd862642e7564621e64fe929ac933bd17fee66f99174347ae412eb34102834685e1fc6e4848e2a03b2644365abd63edf804877f1775604349b85dbb5a79780bd60ca29cf1af62e9ec2e25d96467392e4feeb01b8f11d83b22d9c68ddb1e054e23dc988d472867370229e7016026f64609557bc262f4f8847489a8914f6d83f9849999063cf40edd0a9ab2fd4ebb41e43b7981654f6f1ec3b1d0b3d4c813bbdde29347efeb473844984b9913a8834c0a9b2e9663daee8ccc87d7043047dbe0b9ea5bae172f1dca463f466948e60b2bb05bf10652b1b681e8aae63f6dfd33ce80ee662c097d3065d26832664a808a6ffc7e1e2c3f82598ac5b7a0e201d98724c4b338afc16477d00009d43ddeb75e901c5616bbbd3e9547da753d1742ee079 2 35 0x2810c0390004007c80000ad4008031c00802250020139002008cc098051a0040224004010a03200174008048e000045b00200a08040021014804a64c805fc052010213100aac000061a078120d260090692f04834970241a4b4120d084090682304834188241a088121d07209040120481c170243a104120d02c0901051048 3 0x3e009014023071002 ∧
    K [329,426,265,29,600] (163 :: 427 :: X0) 240 241 0x2d84dc21dac51082b799bd4556e2d242e51a1955bc88547b29780f3415b69fff10ff9f9fa57b8ee50e3053c31161578920a1414240ba971207896d3f0d96f5981a2808727d44287476e2c63232db364cbe2c139b6db28eec251b3314782d293518bbde1e491ab9f6d3803059bb45bd7b15fd21b71a3958d9d192d72ad6fec8825fad60f2e9574aa403d44fbd652df6019b73b2aa39633bd5f091a3e59aab4781a056496e7af950b07c8d9570481d045108d5a9990d1a2d28987664f0418a078432bf9730f2d47ba472d4103af52e5c1150573b811334cebabd8512c519de571b45d1bb98dbe170a5b958434f7d834d80587b4208cb4cede5af44efb383c544cbfe5cdc32f1a6b0fa0cf5fe65282ba0552eb2624ea1706834270eb3450126f59f7c02286f501b0439d5024ab37b8576727bdcc8620aaa83852af9c79 1 15 0x4a37c00540860052801002c801001120b001f0016002080400364008029600400770541d1ba2b0f0dc0b0786e0683c371bc1e1b8940f0 8 0x100ee0bf02f01800700204600b0020be0c00bd003056046 ∧
    K [426,265,29,600] (329 :: 163 :: 427 :: X0) 480 481 0x292f44e97f0f1549de67d1c87384e1ceff33802529c25db1e23065eda0d1ec2955d287ae50aca96b0812dcce723b2e63480db8703ccd8567a1a3fb1cf78b76d2a444b8d99d02c5a410c356d04a2dc6209b3fb9c2ef204eb5075d36bd455c3a82c1d82d8ee08d7e0903f9c9d50ccce9e2a653207854ae3c8bd70775e7a29d0f85335fe690745447efda0820fcc1cfc80c7ba064f52a198f40e2077d7d353672bfa89a581e386225bbdc03d984ad8ae2acc1ccb1ff237531b50bc9051a1af9a5bbbad9210bde1743275b6a936cf1f68b0e009cff0fb7c52bab448c333b56229f834ed9115a6f6719dc271e7e93f27db8bf9bdc13d61b4574bec3c45dd632ba73732eac5af4f5e1b2bdbdd57c71dd385e2ed891679b47bd3989846e8d73e5c81528ad92a080779ffa47ef6504b80e553326e3252590 5 8 0x8d1684bd88b0071b0a6152585204bdc018130c0181c4400c0d1287816f 6 0x1003801e0aa01804b00207a0c004100b071) ∧
  (K [242,163,265,29,600] (426 :: 427 :: X0) 16 17 0x20940a1f205a865e04efe3e13f126637e65760abe82c8db75ebb932b2c90b04c7868173b3044db1712b48b611a9707634d74cd6f0454f4a6c827f7f5b74a8edb4ed5555fdf6fcdaf3fe9f00f3ae7afaf4be15544b4203349a6c8e73bbeb67d09ebbfe04f168740fc2fdb58b8f55d4fac714c1e34ee255a6b7527d97bdadca4298e84eea0de0bbac93857650174fc80cc29c38ff0816ad15a308f7f4a4289de43a338f708d85a998fc1cee36d02e73bea43f35f11530eb9660a2d4911759de3ec97efcd61b8cd745f73c2153c78a1b1 0 27 0x200080079000007a8010019c30804b214800a500200590020027001002b600400c4052002a8000042c008012002c0089002002681e01074568081a108040d046020683101034110083a0e40408024020382e01074208081a05804020a2020e989010 6 0x4500404400204300307a00807900400f004 ∧
    K [161,17,163,265,29,600] (242 :: 426 :: 427 :: X0) 15 16 0xf0f0f0f0f0f311146555f45024701052745014917bff11220f121554303042ff7c102421f1f0fe4230f0f2f0f0f0f2c59a30c54113132170223820f010f1f1f3625040602034f1201072114623f02170f130f0f18133711010b23a50753521203130242260551023511351412511c3f1f0313370f10ff0f0f0f0a2b18543212221596e707250a01321281080621910f010f1f1f371f2f1f0f3f0f0f066f2f1fa33b01020b20f13804d0f0f36335bf0f1f0f783f0f0f0f8f0f2f0f20f8452f0f0c3f1f32686803c5070f1223 0 27 0x7200000f500200270020059c00801ca004007200400a680100790010010e00000d600c006d80100164008011a08c03e919201e681e00f443c807a232003cd08401e88c700f34188079a08803dd07201e401200f1c17007ba10403cd02c01e105100f 2 0x4500900f002 ∧
    K [17,163,265,29,600] (161 :: 242 :: 426 :: 427 :: X0) 19 20 0x2ac70bb61f1dc4b4e2cef337c5c29bafe687cb7eae5d4e2dcadabdb077338165356298e79f46aa613ca724e5269e6627fd2737f499b66e70c361db2b44bf4edf22d22b8059c889b4477ca5ac5fa670ade35fc453c1f268924e69079f4bcff7e85d1d65d3c87292ec9d0a78e18679006f3ed1e2a71e7e12bf250b12d3a7a5597897f5b84e41e9831ee4b4ba0ac016f9b6bb3d82417478ca27a30c9514b1e99400d99cd3176b63704993c0db71e03efc5f057b2ff0d07150f3227bf170196dd9cbee72d68d5234d 1 22 0x3900000b900200234008010e000015b002002e80600348030011a07804d10f202688c801334210099a08c04e919202688c701334188099a08804dd07202640120131c17009ba10404cd02c0261051013 1 0xf002 ∧
    K [23,163,265,29,600] (17 :: 242 :: 426 :: 427 :: X0) 23 24 0x56d6e98be6a23d4e460f3a39fd854e304cdaa9bdbcfd383985e37e02e0dfe016f8fab2f4a3b266823a6f3929d122979850f986aa17f012dfaab1cd185592c271c2bb1e480f1b5c94cb2e14461a7bb7dccb9f4dc77f4e2555a58de987613bf9b3be71d48786a2264e231b6c6fc050636a1834bbec2cf2851ca4579b08a62ce867c1def2ec643345cd4148f1eaeb277ad6df5d7aaa76cee9f16b10c8da4e2c9532c67de80269eefe1e5fbedc5e1743c59d043dcde283bda583f4ccb3ac1fea901532b5f0cc4fc4e4d52f367ed8c1b83b2126e5510f4d5cbf6888c5798231c350db7a4da70eb2db3e8be 0 22 0x29000005c800002d4008014e004012500200590020051c0000236004009500000ac8010022c008011a10805cd04602e681e017341880b9a08805dd07202e40120171c1700bba10405cd02c02e1051017 0 0 ∧
    K [163,265,29,600] (23 :: 17 :: 242 :: 426 :: 427 :: X0) 26 27 0x17c335930b21ec6d0793978dc2953f941aa0e52b107a6f8a3e6d4f73a6a28de4603623207e4fd2aafb5a629be8b802794cdd0888f09abf3153173ea3f191c8eb5a0a8ca488fe0e7fbefea5974955ab4bd5bd9e3796ec2e7b6c7e524fefec031d78b06780568a98a3bf6dbee3ebb99a8c56b0241c37722c44d3273aade4b0523860f6a2993852c5456a914fa2a36535d73a6e468a30fa1b7a1705d285f8f36bf3804e01f3cbbf3f7ac6e980a432d73c625ee923bcb9acfcab00e47e4d20c7309d5ca362eff5172bbbaeab9ce15271150f0616a09a2369a6967361dc2c9d8f40674ed2f2cae792dc9e442370a305a520cbb9b2a9325505a0e0e2 4 22 0x39000007a8010029c00800880c8027200401268010021c00001b600400b1186005e02900b342980504144068d084034682301a340f00d1a0c4068d044034e83901a200900d0e0b8069d082034681601a 0 0 ∧
    K [311,424,265,29,600] (163 :: 426 :: 427 :: X0) 22 23 0x2537a2cb102511f358cd9dbfe216d74592c83e5a9e6853a5608b8d2f756a31a0b7dc348a622a8a49889c1abc37f33f66abcc38dfbe7110b6cda41669eac7179b6fb9ffe640a1064dc0d8e9adb2e2b22b9b8b6d0bd91c3c200b202993c052208415334f560874f9559a3c0803331533f3a4d09210dc5334aa1cd0fe6430c84ccd3e3899af2a20a9e0d628394f14afb3e6d046ae6eb8d8641e9639d77be5d73a6de34f92b0aaf825abd695a87fb7726056d13672cf249afdf839fb8b17e58fd 0 8 0x9424005880c801cf15c0139002001dc0180520254009945c00e2029001 9 0xc40010c30020c200100200705700b0c100700b00a00d009000008 ∧
    K [424,265,29,600] (311 :: 163 :: 426 :: 427 :: X0) 1000 1001 0xa942bb2362287a47039e7e02ac4ffa4faa408c0d7e941c790c96de66e1b3f2a36b3c623e9fe861f74669185678d5643ac47a3de3e3efb973024c4c67214239abd524c0ad6e99d42843dc4a3dea3c86d61b6dde6c50d2f09c1635a5074444e604561f6c4eaa11e3c796d019a5e83a601082643f9c7d8388f92ca0314b6db695a6d4ea4aedbb6dd4deb1ed5e36166bb880769bb1d58b65778f8e83fb2b539e532ad7fdbb792bcda23dab967c465bea4f44757e1d6f0892d75d88465b92a4ac7d71d79a9da2160a880d945a220f07a24189f0bba260ad3211c6694fa66440134ec1a8dd4e866075edc078d7f69ca516192c06594e5681d737061e6f7c9eba6f001d1e3fd65a0886abc8466bd63b963705b1dfd73aacd20fd6772ab2ef8a1ff5c0c8dcfffb1757d60aa1d586cb38cc5402ccb789e2a2c542cfeed637f15664336f8160c77ddad6b99b87b0b622a61de1e576ea4ab5e138f1ec8 5 10 0x330860c25853003e807830ca120a7840641787a2f0935c160c41e01011c400c1cc204307b 8 0x570e90180610020930c608805803c00a0750c506100b1ec ∧
    K [323,343,161,265,29,600] (424 :: 163 :: 426 :: 427 :: X0) 21 22 0x183f08c9cd597a7dfc46d8d8c54870b1cda832a4d0dfa6f6803fa7ee6ea76f5282231e1005888feffd06a460138a9b6e8924d7d8d089d0fcd1c6d54da6de97bc1a595e021439e6c1bcf109ebfa54bed7668812de8a81ea89888b27063701777f014b93c2b259dd8fdafdc937203ce5f6609426716d96c34ebf27a4d5ca61b53f65010397f89a2a46c5f7b35c69efd86d04cd3cc1607c17cb9c4c6ee5e4091aeff692f0c58f44ee6b9f04ffae27ab089f4913b7f7479ec3a7adb9cd7a3361151716ef047cd579f1bf1c79ac4b2bd0ae96b1702d01e724435 5 15 0x52000007900000db8000038c098046400800b700601b80020019c018033200401b11c402bd0e5015647200a8c0d405421c602a58e2015 2 0x150020cf005 ∧
    K [343,161,265,29,600] (323 :: 424 :: 163 :: 426 :: 427 :: X0) 19 20 0x1ffc73602497faa66c242eaea0e05ae6e98e2a7b1954d35ec2aebcda2cb3dec0042e613fc93e4f1e3412ed1c2fc10fec829e1526e045ca1a6db6cb40c313b637d669f265ece22418add54be50880f949fff71962a5864f2e9f03c2f2acbb541bae717fafacd036f3fd1cb6ff4eb78ea76a24c9dec391d8b8107a6435d82735b310e0733f81afa1367aa6eb942f2485e8c461e419e3c28693ab2d8470baf67ebb7030259ad8af2da3d69769c8f171f30d44b487164d268bd352653b1fb4a046a4554847535409711c7dd0d93469620a0afade9c67da 3 6 0x3200400cc801004e872809b239004c606a02610e3013 0 0 ∧
    K [255,161,265,29,600] (343 :: 424 :: 163 :: 426 :: 427 :: X0) 84 85 0x283e5c11541e9f95cb915e5bc4dfdfce3d3a00a5c84bc021d1fba0ae8bf49fbc28ee060c8aee1a38b78e4122e17ce84db6a957337c207b6f0a13a553c15096b598b6e10f56262ddc754f9017c1917860ae0ed1bbe6d3db67400639da83b76f94e0d273ac216ec38b7bc3cd6f38d42ebe817b36eaf1df296d8825ff7cb466014c4c319c6064f2c3ccd0f338768d125fea68630bd91789d070a0d5765f6f88cca37a9c1e50502fc5afe46d19962231a89adb39a1475557d4789016d9a2d62015c51d8856c45685478f8f0865f15582355f8bf7afaf074c60fe3f009c003434217df7fa8aed57d537e150321c8d360d7e00fe9fbaea07395739eb074fcdc58693bd7a1e3ca20895 0 15 0x6a004006b0060020002003e401802c605c007200400440cd00134008008c33801d9058008d8010010402000b200401c600c00cca4b001 2 0x5800405f005 ∧
    K [161,265,29,600] (255 :: 343 :: 424 :: 163 :: 426 :: 427 :: X0) 8 9 0x589d35744682eb1a347bf0aae10a89179ad0529149137bdfb91dc95414718473843fac4dfa23cf4cd6758586fdbe654b95baba4612a110b96a1b51423a78c268732c3decf330582f00e15f9320ce4ff1c3fa8d53c459ba7ac46dd5e9919d5d424508c6ee430487044634b2cb831cae7ad018eafc47096b60f12dde1c16aee17068b7bc458babd2c1a6e4fbb3afba 0 1 0x488d001 1 0x5f003 ∧
    K [241,341,265,29,600] (161 :: 424 :: 163 :: 426 :: 427 :: X0) 36 37 0xc97fa3aebe182d12e23ba112e5f5686a5757615f40fcb33f87c61fd2293e5380a8532cb5eaa5ceff22e208411395a96ca3b5b0ae6da90e170c9a1c294ad03be0a7db46f7dea3e17efe9a286cd50123606ddf5d574c4be34fbe27cea455e9979e07c42be472b22a540eb18c28cabc1c6be081605a2ab56b23a20f91210675f09cec04b40d6e3399974bfadd33d908933307be8cba93fd107e2f12efd233da1b8aad4b9a37c479f65e29210f0efc8bfd49ade0e6c4b098779fee396a326d9e34b09bcd3972392bd6509bc3e28c5d3800ae7f74607e2836e5455ddb37c1a53c4041695ac1753afdb84e75012b6712867f76 0 6 0x39000025900200834008024e00c020d4600052878002 0 0) ∧
  (K [341,265,29,600] (241 :: 161 :: 424 :: 163 :: 426 :: 427 :: X0) 72 73 0xa177b0c3b2ad2cbb208c5891801708bfb3ee12f9af4688e97ddb0bf24237c4728ab1479c7aa6cbcd5ac5f8f76015f93c8240d04c8ce4acf7ef84117fca8dc17a50bdd66b0ffcfe8cfd1ca87a3152b61f2829d43926fd9692e93f274dc282a8567a1cfc1c9f0b398fc8e14657fd0a475f83d2a1a72926609712f99294774839726db682e89c1b43fd4d9fa563f5b4145af8bee5c8a6a401043f934f71206cd6fac4a63dd39a68f73d8ef04f31c3f68a30934b964882fa8233b3fbf156dfc1c622202c7a202d16f5439f9384af29246526d0b9b9403471ca8299f3e68023328838de905ca86e7322c66c3c6fbbf3a693dd608bd5edaa90394ef9f17842b2af66b85dd04a3d0e7e9838 5 7 0x2e0b00b65090059a803011b031001f2000026c074003900200f 9 0x15000614f00214e00301800914d00314c006055001031008000009 ∧
    K [321,265,29,600] (341 :: 161 :: 424 :: 163 :: 426 :: 427 :: X0) 29 30 0x3868441f610d10b77d8cb02e7ba2e4e1c928876a46e4bf8c764259db369ad6fcd44a20b7ac77a035058a1d336bffb5ac3846a47c56b0a4900f548a62e77472b58c762d5f702b0857aa7df963f1abda8b7b09ce0fcd3b2a2e03ef90c90809ce89308698d753f96510c5d8c8c515c4986bdefab12609f527a9d2f89bdc1643d2cb1fa3476f1fbfb0e3ddbb64d961f86ff69ad4f8204ec983819716b8ba617e96ab3f100355a3a4be3edaee31fc49380dc0755bf35994c83be78cf10091855dc7e352b694253fdcf27279527eedc18485452fbd 5 9 0x148000078c09800de898016f44a003b88c001dc01800de89000f702000b4809006 1 0x55006 ∧
    K [265,29,600] (321 :: 341 :: 161 :: 424 :: 163 :: 426 :: 427 :: X0) 48 49 0x5c43fa015a6e3b638804b48dcc50248803855d0fc465c520779cce91a717f6e613640bbb7cb93b4d06884a50d3a09ac0a422177b31a097e96696dcb5ec4d9146fc504780b38f096d670c0a54f04e23a311931f2d0879608900c0e29cdf17f104ad5af02e17b08a08f6fb171e51be3ccc133fd1c613fd9bdfe7f5ce63d660a8c3fff93d755549dc1a82a0e8968aeda03181622c37b101a9a68c3323122d1a5ef5d334426659c4e6d27d1afa12fb7194ee4e65895a4465b911426a38361fb10359d233d3b085992c626ebbac0 5 8 0xe4000014a12003f2004003b803006c001000a4018008400c0032878004 5 0x1800100200f00b0070bc003000002 ∧
    K [662,293,426,29,600] (265 :: 427 :: X0) 25 26 0x8134c64183e89e7b4e5fc9117cc050a541c56bf38a0059cf46802bfbc5f7a8a501f813424e5e97ae0893ab026e90064b9098473ae75ec82a041e7e44a00ba60e5d1ecc926d7a8bb969c7b6891a9283fefb6692e25fd79a06a9f8b95b2684ab5a45e9e19ddd02448a3accbb9dc7a4cfb8fb8de989e732944f14623bb2b458694dd31dbe6fb0bbd2cd86005a15651a3d78a9fc9f3b43c77e0139570fb34880780f63823b502621c42135203b97794b9cafd9753bea3cf3f26b249bd63b8935761e034bdee158a932ee48fdfef3a67e35692e6317d475f2ed608bf9be44b28b99f3cd86178519 5 13 0x8002005d4008009c0080127002002b80000334008008e000009b002002b8030091c04801780a40087006004a03a002 8 0xa400205300700501503000d0a30010a20010a1002052004 ∧
    K [442,293,426,29,600] (662 :: 265 :: 427 :: X0) 23 24 0x13d6804ceda54907fa2862935ae307a7b7a479a5474032baf2da672f1cf26b8c8a0871a725e5b4064c9cfaea78f500818581be3e8fc0ffa3602ddb6fe4ab2addf87161edbd1768cec06bd47ebbea9f61dfd6abe0a0f52361ab86b465b36048c5a58cf8ea5d72a12186d73e2ff98adf95c9acec084ad0ab012175f4d343901982111a58d316c30284e400464f606528a1d9ff7c5baed7224d60fa2e78ad5b9e0c01c1ef07b0b74dccfe69da60f6cef5edfe7298434eee213b2645026c5537e384583d08e1f0b761df8982e7fc85ad54fe0a629daa24b8d50401f907c6d397 5 6 0x27002004680100224000010e00000b012a02a5a84002 2 0x10003005014 ∧
    K [293,426,29,600] (442 :: 662 :: 265 :: 427 :: X0) 360 361 0x2da1de46c3ab828dbfa6ed7e4f89aa15681bd8f7c1420d08f53cc6d6e89593689cc26fea202b48c779fa60830f09a1c901f4d64cf8cc0afa02189f0e860be2f9543f0ad2d2b0119c193836efff966a77423e47bdb49c2e8d1886aacc97a85ef8d57e68b531a380ffd5ca6ed5d770459e114da24338b08ba7d38a1a77195335100d9aa4d569ca7e9ac9bd7e051e664bbbc62c8914edde82d638475ef08e6d031880fb1778fb58895f53cf4c5196a0a8a9ad42b4d6dcd9c890cf49caf32fb9d4af3c128de5880dbfec3f5bf129ccd8791ee4981d3bf2e64520093ba3e53357964f44978aa20ca5f93cb03fb2fa54fa01da070740d2108e9e3060a037cb7e5c39147d238f39cfaeedc2a843b295d12c2fa5937cb457212ec96912ce7282850808b61cb4c0ba8222195b8 5 5 0x70020924d428058000811a50500a8b80308a 13 0x1000e0140110e802c0530920050d600104c0e70410e608205c03e0e502f0e40820600140520b1 ∧
    K [433,445,426,29,600] (293 :: 265 :: 427 :: X0) 25 26 0x1630cb856855d9cffc25ed7b0a7fac52554eb779ec538e9721542157c1a61a799caca45da8f650b6b8c3cbb93c88a933c998a93a8f75f2576451386abf72ca28534ddef9774f04e0d43ffa0ca586991f451e336f19022b8e3560df99dbbf69b830b8674a29faa8e9d47ef0a37700725d0e447032dc6d166eb7c24fcf1774569fb338958693dc2d3a4068b054bf71aeaa9b10fc34fcb2486323edbdafb890f0f794b42828ce439e7cfb52cc2246d327d6962d7cb677d25784b4e9185665d2aed967fb0657324e6600cf8e904d3538b4c7206fe17f2913772eb0cb98415dd25a111c 0 39 0x1c00801a700200268010046c008008221400b7054005981d019ccf200ce678c066719e03299e2019cc1380cd87840671032033a9e0019b00d00cb006006733be033a9de01968ee80cd877006673b60330090019e86700ce606c06603b4033a9d9019ccec00cea75c06603ac032e9d501974ea00c8474c06603a4033c9d1019c40a80c84740064639e033c0cd019 1 0x9b003 ∧
    K [421,445,426,29,600] (433 :: 293 :: 265 :: 427 :: X0) 27 28 0x1a3a7c54153ad0b49e23f979533f69cb4966cc7c7a54af26117da7058dcd1a352b408e18e6019a45e7a358ea68f3f9928ee56beee716057385f47ca660e8ed8c39f0d73abb9959ed36056cf19ec4277b5d62fbd1a07125a2b452d805124ebc34c6aa32253e556e582e0e401938abfee05a2739f04145f6dcf6be7cff996157cadef4d14bb46a7668e9b006f3a4ff4b55f618904a3d2811dfa56a65ffd8845a6a769848f7ae3ed374c1c5e83eb41b4ac215a1ec4cf308bb23759bc4eccedce6159bec63e9e9f846d7cecb02e11b2d9b709104b6cd0fa984bf92c863a20d7547f63c8 0 4 0x24000024e0a800c2004007009001b 5 0x1e00200500b0f40070f3006062010 ∧
    K [445,426,29,600] (421 :: 433 :: 293 :: 265 :: 427 :: X0) 20 21 0xfb846207ffd11b0a013ec70761814786ae5b89165d4018c981497fed1c76c778832367e0b234b1eeaeec4bb535c64ab5d3a085a4dcf36c7ec5ea27d82c4b9b25a299f42ec52e3ae723254ace7f5a7a25774e132c9ceaa0d2b33cd2ed5187fa0156d39ecc0966c5b133b3b0a78be32422e716e97051708b6d9fc0205b4b601e30cf0f876da829e09f7ab867a4f766d9cc4f99992122a98c3458418383281be31b48df548e190321f3a8cc2afbe2230162c3f6e0cf78990309b3575a5286352a8b4 5 5 0xa0430022c2900632004009354a0030090014 1 0x62007 ∧
    K [10,154,426,29,600] (445 :: 293 :: 265 :: 427 :: X0) 96 97 0x168e328f33aecb8b8d41f79ed4ecf1b10c5c5224617b1b43254ae388ad6756a050e3ead79fa0246aa652412c770776a83d154bdfbb3c8ef823f30812dd079dce65e4987149a7a7edd3c4279784c498d4ef68112d791203820326913fb7e38c4ec047ee301f29f993363fb6c0fff59d4f7813363e17e51cbd6fbb5b030338acd92e913fbd03b3fa2a3295206bf40d6d1fc68e3c76bcddf6f66bbed3b95dd4c0736300909a45d13199cc76aa01a59eb703aa83a6849219030801058b6d1b42144ba144e177005d4005462fd110264bc31394e74b894a68cb633db4aec7d60eb672900f874939189adf76f62e33fe63c021edf2aaf37cfcc2656ec477a4f0a25e0573a0c3a256ddcb6ba5cacfc5308006ffaa461835a46f040 5 5 0x12003001b039802cc024006400000ae812060 3 0xad00400505b00400f ∧
    K [154,426,29,600] (10 :: 445 :: 293 :: 265 :: 427 :: X0) 60 61 0x477abc750a1e8adad2c7302795971fca4a1346aee8a086985acfca0bc73964cb7321b90c69534713750c812cdf0272c470de21fbf3384b1291128b13a67517c97aa04826af8c0c502078ab760d107cf755f305ce2912bd74745d98efc5a015992fc7c607cddefd49cde6d5afad9ba420c808e5426a13506049dbb396a51fbbdd4539fafbe67c43fc44c7d4614d0338e2c61dd454852030d3e20038adab5116c18bda9b4138c26dc628a8c974ef717f6cf38d195b7e71bf6648af476ad909102ab049fb7bf0749d1bbb9fe91929d70339b96d0be99956f98ef7202abca67c441ac4945ac8092c861eb505ccbb49a4481a5a3601a48bec8e7b88556f50f835e5e2d3cb3faa411d7bbcefe98455285c2332250c 5 1 0xe81203c 2 0x50290d200a ∧
    K [15,8,426,29,600] (154 :: 445 :: 293 :: 265 :: 427 :: X0) 7 8 0x86840e1448128053a7221c3817204087d82c505145c882487049d32a3d870a28d034e1c8810328b80f68c10a1ed407f1e3dc8336253a2639c78f1e3c3870e1c6532608521064520424046014408a09020aa4a04458a40624d9f66b15e8f8f40ab040452a644c47904f69dc2491fefaebd59c161450a085c3e9a71b58912e57623e1c38f0e4d39f0e1c3c70e5c38bb6b138f0e10f8f2783f8f 5 18 0x802400e425b007212d003c03a401e74b200f3a58007212b8039095801c806c00f3a55007212a003ce94c01e74a400f3a510079d28003ce93c01e01d000ee8e7007 2 0x10001005005) ∧
  (K [8,426,29,600] (15 :: 154 :: 445 :: 293 :: 265 :: 427 :: X0) 96 97 0x202496ecfc1af13664b2edfc2b926235d01283e4a4da49348a149e03b9216c446bc17910eba4d98959b95e9b556063a8690318952e621c537b9f9a20da3ed51e818c3d7e6cdf183782059290360e3fcb8fd0878d3a9cd9bd3b8123e135f35ddf98fb1e064385d1476f173019103e41f06de42bdc1c3b7f031d5f7457f089d7f6e395b559d1e80b9b881a5438b10952462f40598b2008686029f437cf43b12b9f4ec4576e069ad52e8868775e28fdb57cb7769e2de50584a8d7a78e8bed0c18896e584b8d4372aa21aac674c39e92623cc28c9e6cd01e62d387f2facd7ecda0041b199f31ce90a76367354776ca3f467281839d8b756e07a14686048b742f239506055fe3d2646d730bf8eb4c46146b6d09757afa8c2c2ec5b5a7d29c1d40 5 5 0x40120608074830100d818201d00c0e8e7060 4 0x1001f03e0040050230da003 ∧
    K [151,426,29,600] (8 :: 154 :: 445 :: 293 :: 265 :: 427 :: X0) 60 61 0xbce1e9c2bf7e2ef43ec78843f9561f23fb69368af46b42cd9a78a4933b8fd6a0680bc4d78e778880b8f3fe015d9e4d1cd36bf99ef1a43f20df38d8e0d59cf3bf7b1bffa306f888643d77986324e4c8c5e69768e36ab46243af160ed28d2d4804a08967edcdc2f6ef8406a86c8f24fd28929d77acc3b4f56a5721769b3de5f8a558f14ed106f97fae2b965b84af994d3d4e92595e5fe3aed50aab9ace881fb39e9f7674209efa1b24b1a5be88340194ea67cfd14142c38352401b4c1e7626bba780d48a90c377623fabbf41ef79013fb7f1ed96abf2cd8bd7c43567fafb9b61cfc9ec9c1af818dad890354e6252f2faea5205861d83ee2ddba644377fc900ba79bf7ad3d661d5b0600395a9eb2d7e449fcbef3cac80c 5 0 0 2 0x5021004003 ∧
    K [426,29,600] (151 :: 8 :: 154 :: 445 :: 293 :: 265 :: 427 :: X0) 4000 4001 0xe8780467f460aecfdb9521ec8fc3d77c70878d6f5a31a5a4783266744a3421a0e760e38d26a23a54455abe6591bf094b1a48a30112799c04f023b33002eec0447d20e2fa4884113b0da898502a8af7894b8d300e414169f73cb52d5fba97d81ab4859cffdf644cb0676643875f2392d3fe79d48f788670293a412d96d1da0bd0cd13d74dbf024623b8f3fc2bc3a0a1b1d2255b99f14ccbe3fe4cc6074e90fb4591d540982aaa6b36a5695a95056d45737ff5fa13b91565bb7bb1ea2a7b97214cb02d283992a86b38009d8867764ace33c4a7c1d6e64de9f916622c54d31fb7851c9b40f62efe3ee58f3a9258851b3a1b820d704a8da03401868785ca8f0d23c893c1e63bf34e2de189b0632185de2d444dbd1d4c5aae3845379a97af182a897ee5ab0ddf294fe783750fb809611cd4a10c1af4fed0b17f1033b28c336ac1a9637527647797f99e83be20b7b0d620eb148d13813538ecf4e90def21832b1c07cd6331750dd04c074bc2472f0fc9d67b6b6cc088b53af40f019898cc05d044076054844106779e846bd9782bb60221d949299749409111a4abd71facee2fb17890ded6e722b0016e8f407c08c0805bc33a44bad08ea1ee307942881cef31208f50868a19fabc505e100 5 0 0 5 0xd04b001441f005a240043c405c29d ∧
    K [256,676,29,600] (426 :: 265 :: 427 :: X0) 4000 4001 0x16e831d701ab126657e0f2e8957eb9269aece86284651340c86b96fedbc5ff8c413bc74a52480aabd88e2dbe34b73915fcd54b525733b9733602fb06259f637614bd861907a64eb7b4ea7ddeac14c995b504c2cbbe3b7f8b5a9fa062296bca995be6c8595d17d146740cb66f6ee49a2d4e88fd6ba97a418abbe05ee53326d1e354c5f1607e52696eb9f37e6ac6285fb740038f518095278aa57b5db96b1f301a082d7577232f02201516eb6149cc50225140c993f0d89d7f9f8c8412fad057032a8e630360ebc249fa9e3ab882ad26e2ecf4acc324d7c06df7cb74a8ff91972ef1872ac5050f32e7e2b60b2f8a6d90ae0e325f3ad0dbf7ff6f850bbc9c56268e1bab04876d216721acf450ac292bf98e307553a73e93d47f7eca5d898e07d10ec25227d3f82fca0dd8db2341b51716e791c47d06db08e1e86cc26a32abce897c63d78a6c4b84ed2290ff35930c3ec0385ebcd5fe2b285101550abb70ee46f8fc1ee8d74566e423d393135f8ef0dcfc138be5ab52e386c6c53b00e2028e8c030a6f02e0b6b08f4f9a6f70aee41243e56d17ff75aea1b54b9eb4a1c01797e9adbc13f4ad7f643f1ab0b5fdd85ed579394fee213329fefdc5e781 5 12 0x5d0f0d29e8768fb500212caa1c0592d0d89b800085d5401eac578040966c031dea88696b101bbf4080dcfa0 13 0x340d50ba0960b942b0b814e01702a033d720b708e0b60610b50b60b409600131d0b34c000ca3e ∧
    K [151,449,543,676,29,600] (256 :: 426 :: 265 :: 427 :: X0) 24 25 0xe8a4891a74e457bb1873f73de12faed17a8520d46bca8f71c6caa93b76582d6bf816ebd2866204dc8aee23975fbab390b0b8b361f5a2c9cd58d66446951f59e1d88cbb478ec9398ccb6235c3236f02074ae42a74a430e0e846bc4a26123c723457e512bdbbabfa3f5f4e7bf3a67b34f3694291afa1246408c1f70d600689f857a460e5e2e392893969250a290bdef715a5487cbb4fae1135bd042562e926465a12fce0cdec9c59c012b792916b9335dc8e175dfa84b76ff9e1e7ef4a528736a291e8bb4741e5d00918087b21a54c1ee88b2ff3fedb6c298 4 7 0x821802e7002002a00f00a24000058e02400d00160084811006 0 0 ∧
    K [449,543,676,29,600] (151 :: 256 :: 426 :: 265 :: 427 :: X0) 60 61 0x31f010c3a89b872696692321cb98085586e29ee5daff66003b386f8e1610aeb9b80b4232db8895f826b1215d9cc8fde07c06eb9f84efc728c8bb09fca63bea8cdb2161fac9dafc70b7884922abd09427379c43cbaab9ccb1281690b41039cb8b837b0cb3964f28d1d9503251595ac82447530a72b736af7f02e793ac05c283995464a355333e3ad62483c78a6ef51f9d4037a60e7c8fc7078bc8b387cc48bcd51300f33214ec3f3beddc2e6985280b54c8e64c1b98809504252349aa4bd0d44530e05c6969d78cec4039e2bc439cf240e82bb69a834ccc9eaf570ef4b06aec7d818609643b27d3c6a0bc8f83ed187d769b1afd60c184d4d5bdd42f809db7bbdc992440d52daf6ba762b09d01e6c2ac02800f3264c28f4ca558c 4 11 0x6a00405e700201b28010030001001a803c04ba49000c487700674098029600400d00160352a47011 7 0xd800601f00d0d70040d60050010020d50030d400d ∧
    K [543,676,29,600] (449 :: 256 :: 426 :: 265 :: 427 :: X0) 480 481 0x1210ac8d77a022782d92b8f7fe22fef4c7c83b5beadbbbd33a61654e91b05f5ab17cca5e484eea100788e719674f9fd9ae0b8cb3287bdfd4e868629138378d6207446c5c6479266e3bf8061ce5a243c7280fa87f7025e6a2178824101b7313a9756d52e38e58709dc1c4535269e3e3fe77cdab2098ea53f111e0ee8073d4115ae08605795ea7b34ed236259147da94e306d2727ca8f467c8e7890cfee0cff848461bf8766161dfc985c6998a272dfa27da6c393776f1ea61308b59c9abc33e9a6070c3f336190f86adeb1ab12bed15395940495454164b627ea8f54bef1b38f5da1f8b141f5c1a6160691bbecf9d1aa878303964747ecde02f1c931cc856c26802fda421411903cb935bc6a5d90132594285a0b673ecc28eb05ba1228b7561b07b4151c5d60d48d10b382ac3adfc8e76db85e3d9da5b49f16b88f8e0a8f2db3fe49f4bcd6fc74c13bfe1580fdb66c93b4ba8f9ace041ec96e7ec53b572bd6e3eb98550 5 11 0x6a00411250020578002038c00580ac400806ee01617cc8030157409816160041d8f00802308f00a2 4 0x1f11a0370660f201a000015 ∧
    K [241,435,676,29,600] (543 :: 256 :: 426 :: 265 :: 427 :: X0) 144 145 0x34d20a75feb12f1726a372ffadce3451ebb687f7e4d635e01579a0b6f714637be6c0d48d66acec6dea2260a5e14d93d6b293c634c7b66ff4702dd47f7e4d806f1072c93c2dcd7cd201b1146c0d30270fcfc4f0b4b182025a2bd69473f8215b09a90cb074f4c82f6b7530c99a4513c86c6b16aa869ffc2ffc3b289f2df292ad9a275c4889952b82aedc76b569e5b11a349758cae682302162af99822272dc65c3afa85a4c6157c553b47bc4881ec22c3156581d9a571ae6c682611581e04e23ccef99eeebae53ca2edca37bd1629c55602ed53bc4e279a03b798fa827ed74df07e7ba148d863e5a4b5af36dda4423f2a8bfc91a9e5a85f4fad7d9053c57cbbd6e6c262c4255be73e6100c82205c9f693399695f31e6fface87dee71694424e291f8fb27ee568db891e803590ca4f39dd289b65cdc40344bd1d0558da762446c896f8859997b668c893da 1 4 0x5c000139a00402a700204a800b00b 6 0x6303101f00803703301702c03301c00101b ∧
    K [51,435,676,29,600] (241 :: 543 :: 256 :: 426 :: 265 :: 427 :: X0) 28 29 0x9d13fbbccc7b5d2a398024f6985bd6d73ab6d2b0d16132b472e4d0d565d1ba3b48777880259e6b6e3f222c0e9e58d7aa28630577672c9a7905f3d708643a2d464cad266776a9dcdb5773a3f37b561ecf20a88de5e047ffdac65af1bb67555213f1cf782374e8c8b7c7a1d1fb71c22b37767af671bbcc040094118b7a520e1e880f0308b032d01ff2f4cc9175de3e062eeca5dc5c2ad4cfd54f77c54f2c0e7b694dff1e007bb6714854eb054b9389da4c66994d78771ccf18733f9ba6809d00c283f031f23bf1f28046c4f6ba8f867dcd771cc7a270db389d298119943363109e43cc19686baf8b64b3bfdb121385c 5 12 0x9c00802cea88005401e0280aa100194298011a018009b002006a80000274098043aa80071d53e038ea9e01c 1 0x1700c ∧
    K [435,676,29,600] (51 :: 241 :: 543 :: 256 :: 426 :: 265 :: 427 :: X0) 144 145 0x2db1897a9c2e529d22a04ab6f53cddae45a9f20bfd2e875cce45ac43468618884f444ea8a2922c17e45c6d5de4380ef6e3f60c40fc108da44360434c5aa31446b515585a22388fbff83bcdacba2318877bdae6e94644f91662c99c020b4b8290fe25f958ec9e36dc68a58609f2fdc3cb944bd35a3a123b43a3f620cd8e976f9259b42d102db1b35b389b2936f5293b0c2079cad4190331dac549956cf03dd0a144296ff0d1cc7d6be2a1c153e91b1321f42f9381fc56e9ce50f0334bb3ad86f50034333a2d037ebb6665fbbd0558c6a992c0c61517d32d84eab8d4eca44cad63ab1aa96f59f2a4a87da7a9ac332d775dd784edb6843dee0227c2bc37a2c40854a6d0e6255a61162775f42df9da904b8de4d2e2269fc1a99ea1c7ce0 5 2 0x190ee036a00f054 3 0x1f014017043001017 ∧
    K [295,676,29,600] (435 :: 543 :: 256 :: 426 :: 265 :: 427 :: X0) 24 25 0x19e11cf8867497fd1ac71f128f7861cd847139dd3d723108ba025adf6e7badc5328241c7ed6f23a07f191a864aea6fc9e9474555a08783359bab25c6c5202b793e697f51fd5ad020d869559ea9d4ac241e449fe14a555fde216e96bd7f18e8c1a6ca2d59c1bd76c5d3c4dab80e034f01803e9fa27153e406809401610fddffae32eb9a4cec5ac350259bd7513a4d9c9ca6fe32f32ca9dabeb3993753b89b000d1ef997526ff3e2add18b4a28eb543846209017475acd5ee2a787bcb00f638318763b956505412a8acb03fc1bfc07cd1bc3248e128bfe5f056384f09f8488d926147d21bc166a5fd12b8927fb9339b 3 7 0x52000028410c00848000046c0080304ae001cb002005d035018 0 0 ∧
    K [676,29,600] (295 :: 435 :: 543 :: 256 :: 426 :: 265 :: 427 :: X0) 4000 4001 0x10073c165a1c769305c2db9cd234ae9a3ae99d9c9601c3f183568dc852d89ac6b5312d044d4259ddb18c483a3ccf7f3286ccc3fc7392d9b8d4388ab6ef2dde5e1353a8db8a0785254e1bd4325b58c8be8beda8552155024bdd107447cc31eaefc4f547a3cf62784aca4b516f5229d3b9dbaa65de3e396f832f9f854859ec08e3ce3752aae61d0068746f8f526a6b8ae07cd577ea71391920bd291058f3fc1de53f32c470ac6b1f996f174d123489de08cdcec3fcce789c9b51cde2a8e5c2a61118ccd03b1f6b5f6b88d191401891bfb598d047f622fba78615ab5e06c04eb012f629dea8ee8a819608d1cb5aab8aa94e7f7c5886430d5f71e13832f95c8df43d6c7a4d627a6ff1f7a9206fb2d5cbbd61e822ab876b058bdd7c2b8466eaaf4276569d17ab4285bfc6e90391a61b917e5d85d29744f3acda021aaae8dc85db1c24212e4e8ff5ea1d8a2aeca9a5260f7d9a4b2ba109eaffda2fc03af9ba776535cc4eb22b86c9f219ecdc07759d9d44e577ea2f28b6943101dce1313fd7e63251cd7685ba7af05e63abf9337db46b69c1162d565983a8a96e47f091fa6efb9ea0e7fb76dde0784773ad229a135715276801b397e93afecf74470f94ce5ac251440fa4fac7c38bc1a980f2c82d6a5f6fa8 2 6 0x320042f3800b08b340329e240185a0b00287478044b1 7 0x632670370f111513c01736903340900107c000349) ∧
  (K [246,22,170,4,29,600] (676 :: 426 :: 265 :: 427 :: X0) 4 5 0x6fd20c824b912dbb48fa094c4fb68913a41107f7374ebeab39fdfa5b2e5593ea69867b4e46a0ce184b502874a3ccd58ef963d99805e33cc1ec3742f413bfd9c8911275a2c480b79eb6e03006acbf796f6c2ebad919b1f3774cda0d39629afb9df9cbda6f2caf082e1d71d82c974d0b33398084 5 35 0x6a03c00dd5380086816004e94d80274a68011d532008ea98004181a80274a5c011d52c008ea95004754a0023aa4c011d524008ea9100484268023aa40011d51e009d28e004e9468023aa30011d516008ea8a004182d8020c1680108098008e80f004e9448020c19c01060cc0083065004182c8020012c013a510009d287004 0 0 ∧
    K [22,170,4,29,600] (246 :: 676 :: 426 :: 265 :: 427 :: X0) 24 25 0x866dc36398128b28eed66f178236969629740d9589e7c4c3d75f6be04902ee138567391aba72eb24eef4f02ae4fab8c1aaae33f35f0d07a4d9afb09a49ecc69f13bdf8d1a15b36935ea0bcb4bf7572e03676af6d4acab0c69a3bd9d7996fef77f0e61a9eb85f0de1d46a5188663e4480e0db9a8a8892f7f225fefd6fb20194448c8a742f7cf716b658e7f40a6a06b2cd5ae57ddce37fe1cfa6e774b4f7761212c9f6a03349e579b824d5c73b8189234cbdb7d70c789e6915c94fddae9432f221a108 5 3 0x3a0cc00f501e006c8e600b 2 0x5e00705d004 ∧
    K [170,4,29,600] (22 :: 676 :: 426 :: 265 :: 427 :: X0) 28 29 0x109e0fc1fde24370e9f8dd21593ee4b48f895af2758408573462c31ff0e906a4d511eeac087d6747f4e4dea5deab7158ecb9cbc5d8003ad1d22080a3057698488d81a5a26d55b3cfcf184c130d75d7ece46d9df8e655f413771ccb9455b37caa33b6277457c74fa872a63ff3775703a4a39e8c0a4cee13e51f9bc44318709c1d91af9f962aed7c2fc2fc3c1cdc0110ad1c086b80ccd41695312204c04350718dac117c0c2fdf954c3892a76f975db648899cba9685c021ffdcd5c79b0ecbcd6408e5436a7a282fd3b31ece4f75cb0e47547e0160c 5 2 0x191cc025a80f004 3 0x4a00705e00105d004 ∧
    K [429,447,4,29,600] (170 :: 676 :: 426 :: 265 :: 427 :: X0) 10 11 0x24d24aa9118a81788bc62f3f7a3b69b467bb277d0e604a813484e8cb5fd77de17080574d2e2d52d774deb6bb0b8c4de1cfb749b8c21d94b68cd2ed639cc4d4cdac915c7f18fecd1e030df1fa22fa66b854f9fa239babe757dbf09f1268a9ac54897f9b21a1f6a50ec2d677b9fc87bc926529253d0fbe011de6ca7a8be72f85be12e618ddfe1036bcc18fad377bd2b03403f672ce25930566be371c5d31ba8a 5 26 0x4074005d063002b019000c224400840c400ae8130051007802ca99400fa4c8015182600a8c0e0054205402ba034015d26300a8c1380574988029d4c2015182400ae9300053a97c02ba4bc015d04400a752e8054609402ba4b8015181d00a 0 0 ∧
    K [447,4,29,600] (429 :: 170 :: 676 :: 426 :: 265 :: 427 :: X0) 96 97 0x62229db0388e07ed8ccac3fcdcda3efc95cede68217f6a9b7b6a776b71f81d2ac155819ebf1cd535e6ed09daf64da9a966238462618ca0ac74a58f145ae525361d66a85eaf21b5520445b2c0bfdc73c9eb0936b08c3aa4b4e08cd5699419a2767e18a3e811142702895789840ba9d8145b522ecf84163a58d277ced3a9cb5e86aa8f0a8b05ae804677e4a2d5431f11b7fbacc4c47fff9e2b620e724bcf7191561ebda4f6770526b01d71724ac8eb99997bfc806bf134c4e4cb59359f9e3e8bcb5120db30969156f216f260596868ad2b115b2f61cdaf4648a2a082a36445f065acfb06f6c36f4260e4235e7872d5f0e17c6556baccb481c76d96c8d5147fa2bd97e99a647a062f2607b688c09d9c8ea06cd52654f1132859b9fb3c01f767cc60c0ef81b8fcfc057ff760398fb2aa40 5 8 0x3801005f418c072c086039d0c303e3403009ba04c02db06603d1887010 4 0xdf01e0de00700c02300000b ∧
    K [11,4,29,600] (447 :: 170 :: 676 :: 426 :: 265 :: 427 :: X0) 15 16 0x2280548072f025f570708a610fe5158f146318816910e8f4d08f5824f3e183d2f37210f0f1182356286383718374d871f1f1f1f3805031f25323758525f0f0f6f2226062e835d323a222222f6055f624d320c13286ce240f37d02510d2be44db0f7144d41029527346b670361141f0f0f0817171412af0f630944b1349e32573804114f713f0f1f0f0f32174f0f0f0f8f0f2f0fc121af0f1d2f1f22dd12c20d0f 5 0 0 1 0x61008 ∧
    K [4,29,600] (11 :: 447 :: 170 :: 676 :: 426 :: 265 :: 427 :: X0) 60 61 0x65d37ebd5b7eb75ddd8665c9f493da2e7680a262b317cd50e09f4ba0a7a41a0289020c1d57ea11ef3115bed7e74bd96a7f960f5d9c29350fc4c710b38af6f88d2c5c5b29f01ef30e93779d753f1d5b54c3e8892284b61286af55807de2b93fb7e23f4f73fdb20366aa2444e62b4fa7abc14dfad3ac84c2f13400cf8ca67a164eb9ecb9d57bef19af515f56052878c308e19e6fdcbb8dcec69b9e9d40c7afc68e4f579257d2751221454702d186d365ea2b4cd10b32709ae871f0693eb2e4e0fc7812118cf1930693890b7b0820309fcce20c6a1a842af3c 5 1 0x1d03d002 2 0x1022004009 ∧
    K [295,662,175,29,600] (4 :: 676 :: 426 :: 265 :: 427 :: X0) 720 721 0xfc00a1c3b15ebafcc2b92c116b131d28a5a64c8ae54045718c406897a964cbb455aa36d67847860d7d37428ba37be51dd3ec295f3e0e4be8ac4c4d06bedec4902dd88b78e202bd8937a91ffcd789ec49b336671e078d283cc3d74f587f210cb24efb204ddb563c03983dfc7f6c4fc85285926ce95bf48e5b07b3d9fc952217c34326616fd627602fd2c096cfb9504395ad791d62cf72dbfd519d073f62a163744baf89e7340904b9dc4cdd69f59a68a5801cef9e696bfd16ea98c2a7d82a859ef2050ae993d8d7a1d7b2ee44bd688f750d1bc641a3289334c726b94a155b311924c534f74636558852ef517a65ca07fe84ce4b2923a2f0afaf9161440c95fca0d7bce1486e4ba27181b90b63b3084db1ec04c7f3a261b8666da9342f4a4c88a59319919d7ade306e0bafe7be7b499c0f53050389d49d3d7bb346b6cb1c62f88033e7c95a5b82fba8901419ff75539536ef6900885cce6a521a728f08d51503a37d1a03c21706700529b0db1f108d4fbb540f0fcc39a9cd3bc1512311617840a2a06ae474d31c60a1f1520af5d1dcda 0 22 0x3900004ba8010519c008561a0042b3000403848000daec088288e0002899006144d80104774030300402c04190020323809009e81a9683a3b0b4395565a102aa2d0655496804aa0b40254e5a032a62d0 9 0xfe04b0200c70fd00201b0a40fc0510fb00a0300ab0fa0510f9173 ∧
    K [662,175,29,600] (295 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 4000 4001 0x2f28e55336c2b1e32cbb289cbf7d87d4680b16e228da07ff6db836cab521bc13b70af370688411ca0901e09d812b984119eb952cddaa66802be31bcc1a986918941cd6547e6c65c0a413ba66b5af9210763c810f53764d13178f1eb21bca03c9341561fb74663e550f881386cf9bb545fac3c0b7de1c265e221a0331f704337e0438a07a9d12f1bc42d42b7e91fc6fafd339f0861fcebc01cac2f0159dbf05f30df8397d21d6448ac07c07bf2364ed98e64b8df3cf8ca87fbe904ad58de1bf7cab5b2bb47129f9681dbbb787d96c8b55b17059112205e78e0247319bc0ec5d32619ff7796c1d04c58cfbd84c34c7b797cde1581e372221088485c36c5738f7d01050230a59a560aca68481e17423d781c62d32641f547f92dfc52cc972f98114b32e78a5ed99e008b9833c19116b7ece1157168f6dcaed05bd4a8b7ebd3eb69648e13a39becc092dd2817d5dc27e2f280088bcbe77b94cfed481d5eeef34931952acd9a9e73bc3f3c00535c72d640aa32891acd63dee2bfd058539264f4f7876bab620fa2d6fd7494a23ba021c8964139d3fd68f6753bef4c1bcff8363a36ee2f7a5125fa9c08f5364b89f805ced54b5c2b05bbde2675cc14ff27c4ee17c02653df5c245fb06c8b0f0ca4445900d47567 0 11 0x6e00439350021c758030e338010891a00439070003b6d8010e36400c3f2e2200e070062e2e8ecfa0 5 0x1e0d40201db0308420dd0e30dc883 ∧
    K [163,151,175,29,600] (662 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 48 49 0x226b54b4853cb1ed036bd0990984ab659809a9b3e9b1feb08e4ace8ad3b7306d6e5d5fd5ff2d71129323aa359aa9dee46f63fe46972b59817b718aae7259849919dddcbc7407adfa972c118a9103a172c2f38a6f00fdcc3126fbf09040d578259fb8ffa34fc07f27480553ccb9892e49280bc9bcbcbf6a706fd7a231c7bb6e3ae6cf9997588cfdc2a93e3f75b9cb35b87a3dcfe439d5651245f8f6a07b7fe12c5fd8c5c235422dee8300dc528378f3fb9b95dfbc72b59a923ecd60a77065f59ca8f4a1aba9adc3bf29603e693db7b782bbdf970aaabf9ebf5475efa53f82a08b4ae9462afd10b8c42e1a50a9ccdc80 5 11 0xe02409591e4060c86a030043e8181a3c40c1d072060687d03020090180e0b80c1d0820606816030 2 0xf80090f700b ∧
    K [151,175,29,600] (163 :: 662 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 19 20 0x2d1ea86dfe03d6c70e6b644c48b74a48e48e34b77ba45de688d53ec467bc3ab8c7aa796d4d1e91a6170cfa37ad3358be610f80b06c09330a7c89f488396f0315e20fdeb8e7054cd4b0c31530c0eb8ca402aa51842d361e1933de5ec3b0b6e1b2c60488c5e92ba72e8d86808f278491194f121277028b010a9e7bf7beb3118dccf0cc9e998c6bb40e3fb9b54383d5e3777d3109afe03037fc83412d12e67e610f211f7d369f7b8c38a50f941acd723 0 3 0x1200001991e4026c86a013 0 0 ∧
    K [347,175,29,600] (151 :: 662 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 8 9 0x1dfbfd619d36cbb3fca63a0866a9027b54c0df54fef9a8b83b8404738293d0df87116f44deedf3fe17600329ca78375208e426e4a6df4a9a9972b63d99f7840a678ccba46b2f66b5e907ef06f280a12c38ad90e5b4aec17f0988631bbdc613623eb3138852e177783fdd4e1b2cf5ce1d5db06ac7c5f81b1b500ab634b1cfe77e40b9803406a5a2177443971c5adcc9557176a486709c048bd96f1d16a5614d0986d462a6623d565fd4ec8127962ca9576d3eca 5 4 0x38010027600c00bb000006c86a008 0 0) ∧
  (K [329,175,29,600] (347 :: 151 :: 662 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 240 241 0x2c1ffa0521e4d076527958cbda00e612bec0d00ac8899e0a273c288185517893163770bb9815e53ee1c93a485e3c6b4ad00a3ed74e1a958ce23df825a3a6c8af4b143c23d434c2442454a7caa9d3fe75854144f92fec6d00104e7d11adcadcd788dbbb4d2a2afee8c024e9eab008b0614827c9fdf6c5db985776e0fc6159c53aa8f982aedeba27a71cdc54ee648e96f71cbaa283d29f1de9e3d7e11dfd6b6270f8abb5e880c124773e7e397bb8117332a69f22ff1a5bfb66bcbb780665813659d77ff22e86295096d3b16b51b40fe1fb0c022628ced37dbf89bd881b916c12fafda9bda04f2413b4e2e5c5a0030d13420885fb6058bcfddf0e9316693710c9dcc90340fc71080b124d710df46b1c5fc75f1c6c0628711e09ffd1d5cd643c5947f12ea6474ed0bbc92afd0c497b7981793a020fe2c38231cc33e80a78de2213624494d85e7d5e0620220fba6493f395c6d5e9ddb7de1332d14 0 8 0x3400804ca004032700200670020134803003caa7403c7000006c86a0f0 3 0x2001004f009056006 ∧
    K [175,29,600] (329 :: 347 :: 151 :: 662 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 8 9 0x47ae2a2da1102e0580c872f8934a2e97224ab997ed65a01036ca9218219fc3e49e0c9c6355695c77dd121c8b5eceb0d55d9383c4162e8c01ea910f801418746b214b6e0ba5c9a3eea22af1317b2e85381e5b26444d2e555f997affa553a7b87a59424b9759eee669d9652896f7b204a43b5eb94f97b3803107bbe96b78a690cde2d9c33b3706794cad5e83fc1ffaca3e16961a2b4d653e16b28 5 1 0xc86a008 1 0x20002 ∧
    K [526,29,600] (175 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 144 145 0x7a02d49f8efa504ea52b4e734404eee5bce6842690e8920d6e3db0d9ee179097a04eac36774de263f414b9416fd838a95456d6db528a3014b9d674f667f0926ec126eca7c90df5ad1b0c5d79434c27d3f807fde55e361bd8651c2098a83830391c45fe458efa245dbb10111688d6182b74aed56986e42535ddd86bb98142193dd6e7ef844fcae8d05fb310868a20b4d9d43eaa20ba8bcac43fb6e6cc49b05eefa152fda48fd7829526561c950029d99026b218467db227d84b2e0f62fa1dae666aeae54767766b4d13c6d76f198326637182866cf2563d613f250107630d4d0cbe6cdcd343fd1d2ac251052a53e20348adde42e837e5fb88c2bee4325ae03f503382d485ebac3f85ae1c7cb7b8e19afca5e4b7ed927633f2eeb19140a925ce6cfd392bc436de329bcf0a5cc4f5f4b7821b7519f5c55125204e9ebdef3a41 5 7 0x1a018069d066034e806025e925007f837c00a94920447806018 1 0xd9014 ∧
    K [321,255,29,600] (526 :: 175 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 16 17 0xd9e22faa150fddfac46e4f4f2d20d15aa0e7a22c3b169bdfb27e5ba2b917a27f1b5a368064de4ae2e6f429a2b2877c8d03be307701ac2406514331a5c77d9f4a51d0bd4075a624a96eb6907cf550ba10b351e0b0f69594d237799916989d0e31a69b7abb22ad797f7d64e1a34bad66a750e68457580b6f01aa7fbc8d85a3c0242c6d9761daa7950548259db9b98c97657972fdf2c32519fb2d91759ef47f5216f17adfda75b314fb1280d41aa13f86f944d1468dcf820 5 1 0x6801002 0 0 ∧
    K [179,255,29,600] (321 :: 526 :: 175 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 4000 4001 0xeb38fcca89ed8245cbb40b6e8802a0b2fb4cc70d79e2af734bcd329f6de11fd54e428d826dfe297d25b06c2dc5158ea44f81240a71f272909b32d4d064bfbf675699195c5962e654b067f27d1fc97f616af3b86964b0c1998c7f589b235af96da95099e26b5501208c0dca06821e13c7ae6b4ab48620c86a5ac85e7d1739111014b5e8fcb3411a3ef0b888562aeb8d99b78664834ec16f5703c4aa363c556dfcec7a996448b6b13716632ca421f7e510af965b4fc39904bd7aca59d92417ecd72b53ed847050ab0ba16c382a149b845c6bcbd645b666b5cfc59d572e9b408ac3568ce400950a0e9527154fa96cf0ba107c468df748fc63ceba0462871e77e56ea15cabcb4b70cb0c5862059a9a2b8e2ca50b9aaa69925de5bd3446728e1b85fb6fd1b35304818ecd055dcaca93ebefbdc2405c3f89f3b58f3c69112793166f642edb1c5e7c148ee3b816bf394b889c694c25c9fc1132e4ba29045c3da8a8c5b67f651c0f6c16453dbc53bb89afa2239fe73eb9f9ada5d2d21ae459d80481ded95c92e6b10987a75fbbdd4d75ac16377181f0f6b0242ee98647cabedf6e517694f78495f62f80a00df1990a162fb9e4468a838455480ea228715a45d2e63eca9e33660e87bbf1a8e95b37d6d732ddfe5de3951 3 11 0x6a00401e70020e478010505c000581e01aa5870000e4e839036240481f1e3640cdb00c00e3803072 4 0x1220980650eb064227001824 ∧
    K [255,29,600] (179 :: 321 :: 526 :: 175 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 240 241 0x5b17206eddce1c68a7fa71935e72f21b2baf04ae3733abc33a288d2e65262f34bd9547090164f795ad44137b604fcc8c0d9fc217c648c97504e38a36925dddf94993ca58a674392103d11d97c6b86eb3c82bbfa5db6cbe9d77e5dbef7d0a9ae698258be6bb4f2876913b39d827f32badfaf36505c4f0377bf8d77632bcdf23e55fe2cf599d98a60d616a0273da7827c4755fa1949577ce4f7eec9a6f5b7e437029a9163deeb25db47779919cfa00d92195c8651e9a2f833004d9daf3979c46304ae1cc92d29756f94bd817cad771391ad83d3f1b7db95896e92976a7732727e58985f39b3de04c6d28cbbe08d09a6f9023cab77763896dcc26662f37ac74f364389c0a4c11057a57ecd808a501e95fdd2f554f010d86d4dfd1def7a9a324377bd79da60f46184a293b1e66eec082b488304669282de08c3716de581f1e39c2ce5439d1814f48eb 1 2 0x375c80200891008 0 0 ∧
    K [165,29,600] (255 :: 526 :: 175 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 96 97 0x2f51d0d09e8af7de99d0691eac1cbd1922f57de9405cfe00f0add83b677379257394413e7d94f9911675fcf73bf92ca6f0141c77cc2be7431be99066f3d0bdab0bda83003493a72735bcd3eb316e5c9223b5c72c2cf1d856dedf87269c43cad1d06d79bfcdf73c004ab46f09b30b2a74a5fd6b4d4acd4b58967de9b8865757d68e264994ed050cf973ca875bded3e2ef025e79a56f62e81f95acb7da9ade2d77066a7c41641e7b04d1f03b2e0886372c5c5a450dc6891ef684683055cf8d440dd83b104f650228d7710cbcd4233b205276efba82c910d032ac545d9f207ab25c36e9e723758a22fb0183d165d04d29f049ba4c8b1599d0b2339d4a21be662d319524aea4fa8d49d5edb378e03387 0 1 0xa00f005 0 0 ∧
    K [29,600] (165 :: 255 :: 526 :: 175 :: 4 :: 676 :: 426 :: 265 :: 427 :: X0) 84 85 0x2092625263735c05bde65b9bc7d72adc26511f923d77cda583667c3a1afe9b4acd56122063955f5eaf609b004253158cfba7be1cddcf3176f6f63c84674ae626c56abce32388302fb9f7abb821553de6bc052aaa9e6f867eeddc3b0c42ef859c31170eecbe807b46df2917c8c00d0183059677a28a177098359ccff021a90c57298e286b32175a8c502aa9979c237164265e54c35238299ee9cfa8c55933f6ca7264e44b969b32e016678e3ff62cb49fce4b91687a610e5f79346dea69e2f16920f7cd46937736c216b085798d1692cf8d615836fda8172319f48a393f08b5f5964968b9412cdfb804ab92f8bbee7a47c9ffe36410300397b243244aa0d5091e89b32cf4 5 1 0x1d03d006 1 4112 ∧
    K [163,327,23,1,265,600] (29 :: X0) 72 73 0x23a4d6d4ac798e7c5a0752e5f9902f2bff2944a133b5e52b8f17afe3f77c2717ae580fd5675c22bc4c7886cf2083544fcf61a659661fc686c6f196073fd679979774a760bd0d53c076666344d22bbd9c09fbfed835568978f7c14667d29d1310ab11ad1d0899715ecc547ea43b4141d1f399f96269e0247b0fa064719087c884a4afe79cca95ee05911b2a77b684c1041d6cac50692bc9f3ee84895ec0aaca36524ed455de5ac1756cbae719b9a9c791d01ab4a917d71fc021ee15848185b3766a44cf8eb6e54250083fcca7eab03d20c314f4520a274e9f7e59c4cba16fc24273eb7b5c80cb7373d66b6434c037ed93faea578423944986fbac2928fe9e1cf1e3eb5fbbe0ddc8c36c0888e9c1c81b3642835 0 19 0x1c008077300202d28010075c00003e400807e200400ed80100704020074201003ab000004681e04834210241a08c120d062090682204820090240e0b8120d02c09009a8048 2 0x4401704000b ∧
    K [431,327,23,1,265,600] (163 :: 29 :: X0) 1000 1001 0x2452f1dfb509bb16b4993e369e02a6631d06c803a4f9551f7c1b1c8898fe5352eadd04cff9b16ba723a401225979d8f15ca327ca8cbfd4ba679a1754773a4e61b92c1f2e25024ed357612d1348bed8dfd7f0f06bcd2def8874571d20fc8bcb6290955d0e369883765c279cd54623a819b61190ba9973dfd76274545e18f37253870dde70e927bfcbe89a29d3e66fbbae34a38a3a09d26630f32a5cc131963252b6e5ff06625782de3761c5d45dc60f5124b2007657b417af9e2e4285851629f87a6b359780285d8c24521ef1a29dcc8f23b14f451d20dbe740e649cc0c1912229f9051ec0fe7ba66a003d7804374a1078db4f942de3ab430b59f34560176e27a4531585b9358302dc1073100be7013c43b04e559f2fcf4ad6018e515e6b19c340f71e057c28d61231fbdacdd6d7cfe0dd186d46eaa694bd5cea8d401478e95579966b4d225da318e3c1e1607d52f242fec880aeaa1416b52e52ed623411cdb4947e74874eaad088b2613cf782fcad2fb03619e05e041ed9a833756c8eae80ea5aee5fb431860da93 0 11 0x6e00078b30021edc803040c801064c40080b990021ed600f0175c1600b9200405f731e7d1b98e3e8 3 0x20bc02c01400d02d ∧
    K [327,23,1,265,600] (431 :: 163 :: 29 :: X0) 720 721 0xada1ec91f54f5019cecbc29fda687beadb0f4f7f56dabf8e5177efc7cfb4fc295314f547dece6b113ff2068f04ab1009828c509a9366816320f66b9f12a594bc945713e7cc5f597acf6cdfd7a655284e0003f6d24549f90e16c9ece4e6bbace07d3f4dac3c6dcce38e6f378128e8df56fc39acd7ad15f2e2863933bbf14cbd09cc3d5a77821dbe4008f8d2094db51563faa76d9b75613fc5bf5d1fb11047571711189fba6e03da6d359c539953896b92bf94cef2898ad15efeb5a4026b51d201752d73f899cb7d32b8f2f8dcedeeecc639b68344b239fd79e4c58a83432f42383ee565524372a3e310497ed798880c14553194e363c5e6a688647c541a6b3c123892ea26727eb12f9417e902c2784a7485ac65b17f7a4ff8724ae5913a885a758cdab882a3417339a8c4bfc6cb3aa39ec6b88f214c90e7c06eea95b9d3ad1e7c2172b056c7d0b42fdfc70dac61cbeac9f05e8f93ff87401d637b8d4d07aa61cf4db8822105031296904015c44de5897419bd62f1b9ca3e09d26eea02 0 13 0x1285d027cc0081d6e00c02b3148015380311e800581ff2044075b00203b381401d640080e9200402b9012102080a083 5 0x202e07010100602500d0c80230ce ∧
    K [241,23,1,265,600] (327 :: 29 :: X0) 720 721 0x5a1ecabbce9bf5d4485350670da58cfd6736c4731b936586e2bea630353bf25de0b1e29795cc57b25ea2d0be4983a72d51c8ea828ef31affa746cf4a1c70ef6b8a9e8033e974d399304d19c963c999ab583dbb1361160d1eca35bb9ac6c531444f53ab569d64fca5e82f9757e6e0e5c59036f6b36f512e9497a745c46a63e846b887532e26f34b19908d0f996fd67769583d0d6f796befbfdfd21d4069c35922a77f14a125b20009fd4fe6ac36712d235e78fe3d10adbc7810cfb9c647da24f9428b665e3cf18b0d65d75fb8d92dc6ec02def6a8895ab417ef696c81b82dbd8ff8602ddeac7094d0074e86d06a30efc3815aa0b0af3d4840fea7026a655037ba588a80e099d5947137ed1d0aad6ffdb3e02714672459df4d9b93e23c81dc50d0c836af267bcf511ca55309a7494b7eff5ddb7b70a2ee2df72338959924375cc09836182241c33170ff18bae468bafa2eeba4ff47f6afa25f51c010536e33aa668ead65becc9db89958d260a3e97b75561bfd7d630a430fe71c75a23680818c1576e81a2 0 11 0x6e0005af300200e68050050c238264a0040124010002c80700b2c03803e20100e45000006780400b 2 0x4c203002005) ∧
  (K [23,1,265,600] (241 :: 327 :: 29 :: X0) 144 145 0x1558334cd3dde296d674e09c1b1bad19ba7c6873854ec1897b952941d6464b7a9b724ad419eb579fd8f55e39c5f8b28afd1d0f3e9fda88e904fc282be90e000f413de65dcf2404c762a87641dc9d3ab7c40f69a82b2181eb4c0936b9e8838f4d110b4dc85d440c23f7324b8d2cab90c9dafa290cf3bfef55d6e20abcec6a85911974967837c20f3090209560af0ebb3ca8d0a60c34c66226486e28d584e841e6e8952755bf58ae879d37391f7bb5d0dca1ca9695275c49fbc9a16a4a8750a0d1375f8fa2e3fb89505e42283c3c8879c8e0fa22990304b2424093dbf48bdb1a0a3de51db1ee976fbe672053aa465d8862c7738e7db4bf59b80ea959fe65cb6a5a451928f850b57f89b465f0e64d635e7c00b558c9cafc94ca2936c93e47f2 0 3 0x36004009900200578ae009 0 0 ∧
    K [426,260,1,265,600] (23 :: 29 :: X0) 3 4 0x460830961552cf0c1847c96de68b939d18a26514b13cfce16b1c786b45e54997b34114524505324e181055099351161b4504d35535d3cf3a34621c30c30c91cf066ac303f0c3944f813c71c704905a070f870c204614b1ccf3e13cf930512430c31c32630c30c66c30c70c31751951c34c7f4e0cb0db0d7 0 1 0x7887001 3 0x8700104e003002001 ∧
    K [260,1,265,600] (426 :: 23 :: 29 :: X0) 8 9 0x146f693062c77388da3e1b4c6a0f6e8afaca1c775ed88870d091d50fe6bf0a1736842b3abd71e3bdbb0e57523d7de5b0eb05771636fc9e804abe90e91e116c0f1448f0c53da5c32e59bd19f56ae43d0a319ffb8bf0dd524506db4049284b691e229ced7934d4cfb6cb73c316428bdeae230c26d75fd14fc8dfa0acda9d82d299ec5e237febc0e21b8f039197e59555bf65713eccefaf24268455d9f83ab373ea 0 1 0xc801001 5 0x9a001002003099002098002023001 ∧
    K [433,20,1,265,600] (260 :: 23 :: 29 :: X0) 480 481 0xae82fdbda00904792e8478aee0f27c2de56103589427bfef44bb0f1aa38d738194acd40e8b9ce9fa77cb6979a1308ee29a4dcd255446f688e712d04bf4b05c7d04c3ec2c9b492f52827fdd5864f762ed968b4ffbfd49cf29aeb0465e62339456a47f2c8f7483113ad59a86197cfa3b75d838a061b71b35a4767266bc7aacd1aa7fc68e0950f0480f9e81b2fb6bdd74a0e9d38cdb5dd8683f6469869dbc3d9863e2c114fc159a0c1d4f474907122deb9436997e4792e1232563932ba54d2d02b1fb99c82fd60f447178ab4b6e2f6a2813b3a8b12b79d815d771a3e14ae709ade4460bcf7b2069bff4da444ed6adbce53dabe7dbead792afff9e821bd0a5ca12c8c80dfc341e9151a322fa56ab880bbd78f8281a0d65fc194ed2b8c6f414caa1ce7dc306218f1bc55206181e5999ba8525114cee843f2254207800bf881c8efd52a3cd1dd4174cf4bb10d146dd7f09988249a74accd247cb42f9eca44b165aa8872 0 14 0x3c0740e4700205acc0082d6400822b110a072a0320011014822780a430c13183c0c85f1e09c558f04062c78010e43c1385f1e0 1 8210 ∧
    K [20,1,265,600] (433 :: 260 :: 23 :: 29 :: X0) 144 145 0x645d581f8d22481d0b5d0d3b21d40fb5aa5847228a2277d9ec32271a772fbac857049c2334dcee866fa9f1c7444089d7352daff408bf09dae9ad66d005dd0a83153723e85f81c519815629ead73ac035b1d2ecf7272877f6a28bb3544669ea257d65e3d152f92c9904b351262718f8ee2851f35b437073c31c61c1a15e9ab26b21786ce33fdd604a1b17a66935b75541f4aa0f4658112ace64bc87a8cea76026347f5f24c7fe6cee3bb8040acb56c885a09ddbc1d4395c8bc1283664454c255241fe06602162a4d8ff2fc8fa013bfd9da4d9b2e74e1a4f3b41acd148ff72568d0935d4f6b5571f2f2c63eee29a4cef22e66095db544e64c9a2ab26338fc83a25b26b491600ac921f59b9e4c7d0a311438885155fc1e93bb32022831762a28d55a944ab6f9ac2c098121397121fa85aed265 0 7 0x280cc06ec0c4049603a04418230135803c0cfc10c01c6853001 4 0x4702700201200600e02b019 ∧
    K [22,1,265,600] (20 :: 260 :: 23 :: 29 :: X0) 480 481 0x1412b781507908b10e6dc113dad9a8f792b040aab163af9929e64eb5eeaf8d978973c1e3549cd420e4ecd87cc804a746d8223470cc64274ebf8352fd766d94742eaef252e737e0e24d04ebc83d6bb2de1d016937126c4d550cdf549500e0248a64e9c9745d071f4e7ed0cb1ca91d5d99dc6f23c05a5d40c0845d868688c7357700c3c758c8398976b017cc15fddc341a5770afe96fbbceb89fb04d4e4c2df3d7547f641e97af8a5fd4a27e9431769acf0b3abda78ee0df4a5962398c72fd7db8baaf7c6f14715d0ad43e27126e3f3a235e53bc05f3940bfab2e245896cc82848f40ec4baf1dd35c52bc0b7ea138e456ba4b7c7b844015fd6e799cb39295cd5896b50f116a0fb5a44587785536692458d6bd3c25e0f23a9dbb447de5a7e3d1c2843739bfd71d1fa3ada29e8b57234caf76974e4653530ecc05071910e28e627b6676f9cb8cdbdc6ee43b84092a0762a0dce6363ff1b6512027382b2401982ab02e751e1ed766ec40ca40cd37abe0a017caac87502 0 9 0xb04603394098186600407b900602d700f092c43983e1e21c1ac60660230885063 3 0x204102c02b023016 ∧
    K [426,1,265,600] (22 :: 20 :: 260 :: 23 :: 29 :: X0) 23 24 0x139139a68efbbd70b16d56075742e0f34cf06a2363cb3a21ce782aa05917c27ddefefa8ebb7ee8e83c7036b60fd3e71e2ee24641b74c684fbbe30b8d8aa960ee7a745289e2a0e6db30176505150ba60713bec34ff339281cd3a77ffac48556d07992d779a0ec2a57732a25ec7f74dfe0100bad82405c0ae81efa4f2223d91d156a35b503dd058fa41e869e62585dd171300b3b458a06be8f1a919d1e4d6ca75d0e5e338b89ca996d62a7ae8e15fb274cf92b4e701654c8f5c34f3c895ebb2f1a70d61b02523e5eee5719ac715f5bf38e3b76bcbe782db8986925230801efc506206f1fcd4236df5bde144c7 0 7 0x6e18401cb0a40139002002181980332004007c0520055800001 2 0x9600504e001 ∧
    K [1,265,600] (426 :: 22 :: 20 :: 260 :: 23 :: 29 :: X0) 144 145 0x7acc63d7906e3ded242f908abc95a9033dd9067c820b23f781608795cc5c4c8cb7848f85fdcfadb4ebc3ea20b7d8a6e126c95010fa6692c48d8a58a6bd727c6b9f53cd0218ddb2c088b4f303e7e848b61f99bcd70d8f6699dc58c2611fdacec5c2e23ba04f4e255cffe4a15ba77144403783a52ae6fb534e372203f83054c22cb45ae20f9c12b81c6a83edf1a40b67371769c55f21967da608064ec2ab0f367a5707b0fd4f5ff86fbd30dc524e290a81a7501bfcec84511b84c6a298a16427d97582d94adc1a69593b3cec6812d44454bc2475d99954ce9183c9f343e81c04859e965c0a278ff00b60c31694262738340d9c40a7cf3970fb5d66f4aeecdc963a914fdea3b5da546908df449245bcaea9f0ae1c5acec343d90851ed2d74ea51ad42f26753dd126be3ed265 0 4 0x94098056400805d900200a880a006 6 0x1c04f09700604c00200201700b01702b00b ∧
    K [298,20,265,600] (1 :: 29 :: X0) 72 73 0x3fd92926745b569e281e95a88e1750ce452421748a52e0f9aa956ca9eba2fa9d913bc5ee1ebfcbef71bc700c8b2ad7ccee8c2af1e965487969bf21358df01e22a014584b70f0334c05c29bb9b50752678839b466fd849150bced049053de4387b8b1eecfec01fcff29997ca17e546e962c99b8e3cbf9e2d7f3e2b24381cb45a14079051fda9c19cd03c534ea45ee31d301495191ddd994171479f35657bad7814673180d3ded1c930fa2465cc71e273d2214fa749b12729b441d8bffbcad6cb27fb9186fd019ac1c0dfe63acaa02f95331133ac3f2ae9a200cfd14c651aa4d30b266097ae1385ab9dc1ff9c0c32c51e2e9031ab967b7b98f 1 6 0x3a002004802a001e01d816ec010019c006028102a001 7 0x8500101b00500201400a00f00600604d01c00001e ∧
    K [175,13,20,265,600] (298 :: 1 :: 29 :: X0) 240 241 0x2a54f52641fcd3cb649581467131de5a6ce998ad95c718a010e8b981ad26ab7e254363bfa5eced49b877bb39af51854b009bdcc6355fa9ac8f27ff30558722fe9b77ffe488088a27850a4d96436829e095e28a33d81ae2ca112e32e3c835a1c43793ad2427b6ad65164ef9d4d5ff6328be17ce6e6a4e58240d802aeb411334d5e968ea915aa8734f9c80b7059284553b9997877801bef34a553b5ea6f30e0f1e8e050903ff1f47b9bf0f93a6d7a7e9f39a87d2db0e011ff76aaab694189f1372e45c2112f5cab7158c5d13c064e86344dc5780617dd2fff7b02755cdc581b9eee2f962ff48c0589e2e0a39af88dbf72847570efdff471fe22bc02cf238f4103d04381fc8d3e34bad7c45d25acf2f9869c11377b44f838707df5a166157d5ba4f2c2498f48871fd93cd404d7a16f8fe84be64a6a9cdf4729d8b130636cd8d40b07c1266d4333 1 13 0xa043033e8e5001280cc0765002006203201cb01d067000080aa200400cd8010065031800d803c018d3921e128480f0 8 0x4700601b00304f00300206002c01a00600600006708f033 ∧
    K [13,20,265,600] (175 :: 298 :: 1 :: 29 :: X0) 120 121 0x5a778f314b65edfebc84111b73429b8d52e0d24c6783b588b93153410ab7f6f0b5472bc2bf59ccbe28883f9bc17e71a411f8529f9c40fc1568eb19ada3e78019f9acb35f30cd6a462bc76fff1df4c19d67f5fbf1fbb4c6532761536036101acb4a92bdafa44125f4e85c6aa6d2d457d2d1cbcb1a2708138693b17672656b58bbcd033250da29c3274ca1d0c76358a86473ee0fb8510a37e51e99d4a2c93d76ff5a86d9df7bb856b02b48ac4c268839f2b151abf93ab4cdd2aeb060aa67b6f9fea98c44362af73ce887ef07bccd8ec0fa8b3910fb1b890d039393fa6af105fdf7242be9ee5d79b46e474d0ad12cdb053f4af9c4f48f0bf9ee85fcad42c5a42fe4a096c5dc28c1b1ef36bf40075422fef81b96e90acb5dbf00301ecc3373983f94be9c2718e1b61efca05375cc8ec5c427fcc7d7432d3139a6ac81920a887 1 9 0xa033025b031010080c80a2c07408868060155031800a401801250900f12878078 4 0x1b01f002044016007006018 ∧
    K [242,20,265,600] (13 :: 298 :: 1 :: 29 :: X0) 9 10 0xf552b28b865bc5ad84345f2ccabfd03cf016ec0ea08e54f4bff2b928ba6285da1c681f953dc1cd17abd7d31a7b722dd4d2285215b3837dab069e99e939ce5d1e660e8c54fd8d7948e354711b62082347337976bedd6d2995194f9c7f339f8120960c7183e85d0c30388143c5607a11750435fbbd2ad5f5263a94e4352039ab970b9db5fd9d3c0ed47647d40fe47e3bdd3798176d4266e7b3065f55c9d3fdb14280235a3cb5978bc070c6d11b62f2a15924f62fc84c72588185669566d507303 3 8 0xb816000ec2a4005b08c003603a00950f6004a818c02543d6012a091009 5 0xa000109f002016002006002000003) ∧
  (K [20,265,600] (242 :: 13 :: 298 :: 1 :: 29 :: X0) 360 361 0x620a4ade581ca28093af2bb974d38f9d2857dba451cb5f9f5425d436a6b6df6f10f95ede19e4e909817310cc4c1dacfef0c326a5d0ddbedb1a754dc5fe0a9f971b2c94c8b89f5222725b35e0e04d6ccdc9a83ba939de5e99a6af3cb65d3e3ed963fcf33078ffe9db52d9f0e542d9a13575b2d45db4dea752632d2eecf3bc9ac8faf380f772f1b4b95eb1a3c961ab349aa68afe10c1ccf1f03002e9b15fe860cc419c233a428358efab8f1a682db91677e9a8295e46d228e165e004b3e9a104930516bc65300ce824e3f736cb9e1dd2a67d385945baad85b994e2cb15cc8c7aea98660135dbe1cd851cbf6243ff7993397383eb781f78f4691adca91d1e8119867f64c7b55e20bb61372db1713afd47ceef56b828e0c07144b851bcfd39c04586968efd4cdb4dead15de0813e99ca56170c84f647970950040ce8ca3b96c5b9435ffe16f1d9407d61ce30c23d25ef124da169e2442391aba450263769ee58f030bf705b7824d3768eed96ed3ac9521 1 2 0x3a3da050a03305c 3 0x1603c00603c00005a ∧
    K [18,676,265,600] (20 :: 1 :: 29 :: X0) 16 17 0x7808aeff283ade7cd602f13b4601436e871893ca55e3f56817af4d1883ea052b1eb4a79033933125d3488eb06759e06bfd68b0d939c23ca319269b739191d04d4cb9f9bf32201735649e566f1f053a6b8bb09655ad0f5577f337cc4e65a3afd5a07adb9d8f8a311a62da3423a86760fe9c81472cb6bcb9813da7c0434072d1c4ce930846044baebc6420279e6195d5427be2df0f407aada11eaf78a756d64ce3c9cf45cdd9f6f486ae428c8d3 3 4 0x9c30801b214800b2004012488d003 1 0xa009 ∧
    K [676,265,600] (18 :: 20 :: 1 :: 29 :: X0) 144 145 0xdefd66818cc27a8668ab4e88f53bb43bb0c4c2097926568eb39dcd2f62957e609c6acae53e343b129019f91e31252bc8edb58b942ba56b9811b4b7848c9e162e0495e84c70e3e1d7cdcf086f2991a8f1b32cd519f1ce27efbd25961aa505aee55abeb315776549263cc2684860ce65e753d6151f571d123dc2b1b4d8822a0b374ea08071b1ad14fa5d3e6f1711f30280c7879f7af77a9a268edd4502f47be0d2381f45f4273ba1cdad48ad61d70e76fb9982bd59b99dcc2e1debf7e3e8641809469811c7f90373f9cfe7c2b015b9382934ea2f40277fd1609abf145e2930b0c1ea4db00145152469b88d17deb7d03eab0a8fbb2bc5aa24543080c0239bf44c96f21d01b383a4300d774a3fc6e5ad01d1c0fd94f7372adbe3f65042b5f8ed 3 10 0x2700000f380100494008018000800f200400d1002002800580236004009200c008b801001 1 0xa013 ∧
    K [325,438,265,600] (676 :: 20 :: 1 :: 29 :: X0) 7 8 0x731e448911fc3870e4c79b680ca4a6630d0b24286d13e1c3874e24ba90c24f8e2cc68a6365cd9bf2a4503acc5b891304590ff1ab940868784467f4b911f48a7d42c51a2434a0118bc88a1225b870e1c393168821cda8450b925d50a022de29267438f1e3c301326408631e6d81220458a1963c7a8e1d3870e1c0af0e96f871e1c30902182af0e1c3c70e5c3975e3c4af14bc3a71f0410b49f4a92 0 4 0xcd098016605801f905c00fc012007 0 0 ∧
    K [438,265,600] (325 :: 676 :: 20 :: 1 :: 29 :: X0) 72 73 0xf6b21ed789e44cc2217c12b322fc291bfc4d1637055beabd79a2c1ff4317421135a6de73cdcd359372c7a0c654bc9bd256a23450bca320f3dd4a52ffa66de8c523d0714d0a945f0caa330618ed51f81265efb041296b2febc26a835a1af395a75f3cdb35d565285a75e288a2cad07994be8c909b18273cccfc75f3e73032a5e784e3654137bc265cfdd02755d4d279490535d16d5881a7d8731c6da06df70c848b0a72307a2c90ce25aeb64cd2d71751a0ac86dbbf54c485fb56f91a7c738618543a5e26e1dbaab13905ceda92fec72316b4e90683241e3d5f3846c68943e1454c401c63f13c0f74b34f92cd0120114f4cf34d6e191d46dc038a03092beb4e8ea060d306887ed21496a87de0680cfc6c155a12e06aa1804b93 0 4 0xcc19003421c8076319802d2848002 10 0x1c01701600500600503100400b00902b00c04d0100c700d00301000900a ∧
    K [17,265,600] (438 :: 676 :: 20 :: 1 :: 29 :: X0) 32 33 0x295a2d7c01affa78a86c283320344915828804f548d767df26107e9519d6c91a28ef6985f3c7751dba35ca5e8625106702f2364ded6475e56214a5e21d39c70d0224e67d347b5ccec1caeedeb74f151421d2b1559b8b3cc45dadad7d224999431e618975477ec429e8a58851917d5269c899932fc287cd9d122e10bb4cb3468ea60afd84e4f903f9385bcff2942647bca004afb31beb2d569bdfe8808e3cdd002b4c0660b6c62a4180cd381e58fd7b9f0b586c29704e12aa93325e59d8ca2f78f514f5453238dbe04f5b3ff7dd55e00e9ba1fa13712f4fb1c240e120e017bb7c203f698d037a0cdc9fe3c26bdd12225 1 4 0x1c08800d6044006b028003385d003 0 0 ∧
    K [265,600] (17 :: 438 :: 676 :: 20 :: 1 :: 29 :: X0) 480 481 0x22878c121c1d24fdd60fc8aeeb82bfdfa8ea554c606a7889e4908731980a78a5f8158c2d2242987f76d5a51173ecaafb6c311edfbf06fce29cee4175cb9f51373411bbad41cde94425f6a6223980472be5f540f0357e4b398d03b9c8dc29e332b736a1a6325fb607f60649867528375a0f4cd108f0eb9b084935adb6646178689e6b2d1d22c9b15e560478f731be696c5301ea37da7bf4a9c0129090ff043fe600c23ff02ad0e08039d76a9206cd08d48df4aa65a47c341b7804d10ae3f255b827c91a1ce95912c888e5296e4c9fc366a926bf98c7b3a2426feab53ac23d98834e021eeb3a68498f649e24ea5d7d822b77b0efaad0817a90afe3c4b4e3478f9cc4aac9761f0d2b5ffc6d5bc0719ba2b1d4d4450b05d257b8360f4eb6003e5d0e632fcc0fe970f826dec3853531ed6d9fb523f50bff9041e1413df60729adc0a25aba99e12736bb0a096087dbe61c82893e39c89be7b22dcfc121b8698cf5f6934b8459d0d98 1 0 0 6 0xa0350160150060160310140030230000c6 ∧
    K [164,306,354,304,250,600] (265 :: 29 :: X0) 120 121 0x6f74893272a27f1370e5f9032ca896fa647d4e9e989ab454355b03c445dd72c46e57ac70d136aaed8390e287fb46904688b03ebe2838d419a3971945c3f5947bc71df415c05a24fd0f7f96b3cf90faeda0e32f469883c83af223882aaba4bfe2c6921b16e533789fecc1c1809167b3e4a59c8e081eb464612828970e1c75948b10f5d529635a7c4f8b5bc7de112118c0cfc0e157f94cdc8791b5b0f6f13d7eec9a029f2f2a6851fb0ff7ad678af631a79cce53d214c716947c5cafc47f0482a4cfb2e8f8131c67c905ca6c75cb18a7dbd4d57c41b1535541f2c84c838a72fab43a79d0df76971e5825bd087426d54ca810cb38b6679293d4ce7a0e40e1791b1743492482709149712f84f452e689f5f680e93be83717676c6c02d36bea5e592a6616 0 20 0x2002803ac01c0224006033d00000790080123800001e40000583000015946b83c401601e2005a0f100d6078306a83c4a3501e200ae0f100d3078802b03c6e3481e201a20f100d0078 1 0x9004 ∧
    K [306,354,304,250,600] (164 :: 265 :: 29 :: X0) 144 145 0x12c436579e19991629f63be0c53619f129a09fb1bee48059402d3c52b5e2a1a44bc059b7a7386daec0291f197d7cc1b8ed4a7bcbb561051ae8aa5339bde88552047ded8664f066c67367dfa91171ca8a1f4e6c9471755f3b21da7de8127ca30ea14da582f7c2076903219fa0826d27010144d03ff275f8d9ad75b1643988f019ccb7c85c770d94aa54e51c1934b9c5c0660b8b1b3b2a1c132096d491e71d9af960c1b8132d952559e4769db5e2311ea2f49f7900d81d13da8ee1cf7cda9b840ac0f603d3634b27e75fb01501add8083776390bdcf1e7993f0e3bdc9d11caf127a459d777282e5b035c8c635aa8dc7db46d9b558876924f3fca800f0dcefe9c2f39cee6d0e0e4 4 22 0x3400600720030459808006b4010029c014006921200a9804841c800012251ae1210864090802504840160242005a12100d6090306a8484a35024200ae12100d3090802b0486e34824201a212100d0090 5 0xb000300c00a0af0900ae033000033 ∧
    K [248,354,304,250,600] (306 :: 265 :: 29 :: X0) 180 181 0xb3b1b0b328108d1be856629dcb92a0d8a7f2b6929e098d4bf77d143f9d2783996d0def36411489e987b0d9242baf5c62fe74f08c7ae1d533746c4db7ba49f85072027bf1e66b154efd94cd2a27be7d42f6f19f556d4e0d79d757e307a63986e4a6fa43cfe4169dcb4fa68404b45cb12052625774015ab8067632f3667a82fe454600b52a17389ecaf165bf2f2cdf857b67e66c03c41097a95f30c04a4b074ea8136fb9320f7a9ea81f654d0040a39bfc96076bb41045366d5baf1c2da55fe9344f19ef8bf6b4e88cee2579cbe07b860399f973772a4182ef1611d8c20d05df5fb2bc94dc95e11e4003204a0c470013de68ffd45a1b2b01efa82bd5bda4fbe1d7d658eb64c3b8010571ad2000117d3560b9d6938325be1c88b79a2fe1da4bf15f30f78b43b6e824ea7a02f1803883da0890dc0b27c6b7e3d3e85eff99edeaacf7c7b8e55f167778615 0 13 0x10808009500382d0c0040122108008b001004e82a80174124008e00000830340028865802380000108194011200005a 9 0x5009700103509504f00401c05100509404c09304e02f00409205a ∧
    K [426,354,304,250,600] (248 :: 306 :: 265 :: 29 :: X0) 240 241 0x290cf874b5b212bc0db10a6157c7a57981d1a225627096236bb99d6c33bd068adbb291af5c5921a2a2dcfe43c9f9919d2be78b3de5d9922d06049871b50e280ca4f68d0ba2143a525f3d9af8e051fcd5df3ddf0cc3ab803b9010ae83426babf1079b7a977cf2edcf5556ceb44fc23ef8e5f59dc71e0ffa5b7d915c95b5613016e7be933a40143a096fabb8da8c6c31f271ba86161644ca167f8b804d6177c7562e045633f0d249e5ec9920626326fcbd949e609547c202dc7141c39b2523cb8d5ca4081a91e452a947a7d84284dc1e0873a7d1d9fe1b44925f0377cada29606994d88e3367366fcad5a00312124b71dc2a63df038d3fe29db75fdf0c9dcdf57255d4617a9f67d97d2506ed183f491b189dc8a059689f158c2eea8d2b68f0bd2caaedfff5284a32a251b1ac8b5fa37850b6ecd59be4d9b486614a63473e6f61ca643bf6e531b8f152a 0 14 0x20a800ca01400c500383c74000024c00000ce00000390000392000401a04461e102220f0e1108786e8803c371bc1e1021f0f0 3 0xbb07202f05d009003 ∧
    K [178,354,304,250,600] (426 :: 248 :: 306 :: 265 :: 29 :: X0) 25 26 0x5a448e546cd2044f8e386bbb129f07a3c470356c71f9833679e7da15bbd53857f1d71f3a7a401c09b30099912483b90421fd232f7b00992c9358ead138b0b092fc1fc6b685eaf21d8f015cfcfd4cd08031326e0c949d656cb25497eadf2014740a3c0cc3f6aeace9041c60fb3e1a0188575cf78aa75a9fa1da92a1c570e41c6d9af25435632944c89e40d7972f9750a6f6ac74fd487b5d0699ec6122508997920d918255028812979907909d2a028c95ce14d3db214b214ee6d26e7e16e4cfdcb56cb34b9d9ee460e832aab7da846169aae6723 0 12 0x50038048811400e61c200ce00000390000083808c065c062032e022019704b00cb88c8065c03c032e231019 0 0) ∧
  (K [354,304,250,600] (178 :: 426 :: 248 :: 306 :: 265 :: 29 :: X0) 25 26 0x89c395ec5426b59f8e87697f6063294469fc148a8ebb0f3de34e05ca9f10629594cfc7d5ce966b1ac82c5d13a2fccfff974a551a53d9bb47c8166b4705f25e2cdb0883c3be4c189bcc8da4ce130e6a8911e0b79ce77ea91957cbaa79a9608435e5cff009c6c394407c90f9005f53fe85e3e7d29f4ca27b78819b0953f95dc7722cef808440926ede542008aa3642f0969708faeeb8b6a88cda4ffc2a3284620a3fa76628666821d508af7dbb6ab99405a7f0e29cbb1c445f072e6e881bab269f20cf8994214e023df340f3bd65215a45ca9c5 0 3 0x1a0005400e007200000a 0 0 ∧
    K [266,246,0,304,250,600] (354 :: 265 :: 29 :: X0) 720 721 0xa3172de57c8390f8fd497217a895f8f233caf2a1db09b5156c859e810c8cd5773b4463fda700227d835b0a988c38241ff6fa047d2a935f0ef95b69137010ddacce6df122cb8b11890f5519bbbf51cfd25206befee8dbcabb0c752a260f37cc7abeac5b9d31e8ff0a2de448eba0d1616f1f8e289d83f220399e0257f545148aa3c7ea7c895a490204f5a1d799c58db460b8f53ce7ae8b839524c3070006d5ae5df20dfe04cdec84f5f06abc03f5f937073a3dbd3966623e6af84dbfc1c9e30d6ad8471c3bc3b3bba72f5aed7d6e433af0f03ee7b7db8d857b64ef6d431864c73d32d9425c56a7394c50a168a6d0dc18559671d0d08986247eafeb2b3a3adeb92c761608d1cca68980181381cb5d77b6fd5ddedc7f8ef6ad12da531cd1403b5fe18dc2f5e837b7f129a551dbffe9aa6af07c1bea8d00f4b943308fd0 0 41 0x10808095884b802ac01c0eca008011d00013138050d3b8000024048401120001641800021dc248124d02c5a030352d0d92096842134b4084805a0d23f2d0691f168348f4b41a4785a0d23b2d0691d168428e4b4060b65a1b2382d0182d16810130b41a46e5a1a2362d0003d968668d4b4364685a1b2332d018339680c198b4060ca5a030592d0006d9680012cb4001b45a000932d0 3 0xd10b9032129000131 ∧
    K [282,246,0,304,250,600] (266 :: 354 :: 265 :: 29 :: X0) 96 97 0x4b97b56817588203db5ad90cae3a6c13a8afe87f31b1bcae31e59e5f725804fd144ae6bd6e574eb9e0ab5886ee149210dd26bfedf0d929dda9fc53edf0bf729fe64a0804c26323fe8f06e15342507d0bcba5093a75210d13dccfa25b3274f72a0eb2919ec7f6b4541c0bbb1da7b03a9d2553e9195e70e4fec65a11c2c9837dcd09fce12f39becd992f2bee1e59899054da7745528653508371284177ad72bac9fcf7c9ebc444130923cfa507d11b6d941324fe282227e50584324fd92907324d681e8d92b82daff0390e2edb7a5f8c9b556d9a03c3073620fe329fb913d72dcec19246b143418bce03f1ca87506a79052b24f54b420f17afd0c320127f1b0ccac59f0a660 0 27 0x38040054800a00bc00501684040205401c012401402a50040160005000c6864058e014004e00000bf06c80dc8000062e12403f084d060850c0307885c18060b40c0404c060003d8306c85818060b20c0021506000258300085018001b00c0007a060 2 0xb101003201a ∧
    K [246,0,304,250,600] (282 :: 266 :: 354 :: 265 :: 29 :: X0) 480 481 0xb80002c0dc6068b40562b3bf34aab8998a689cbbb9c054a99c2fd1bdc0724a6980f34a33b7e93c226821a3c89947ca0545ae220dc27f77a3d4b1ab270aa32ec46b874bd50de731d8a7d57bc80071acfa9734b05896a536742d97f096b68e5f49d2329db07cec1e7208776e5f621020dce2b98a6f5c5eae3709c63d71eb699406043fa6141db3ebed1a8f0a2c09cebb9de23560bcabd23aeaeb6e459bb64a331d4194c8aa50c090feae8722d4befe400ec8104bfd887b46c1b38b8b4ee7855fb5ddefd7a4143d48d6e972af33cb40212c6d7173d8740341b3dbc3efa087d753a38d6a8933ae3272cf6790198b477764d937d5d69d369fd81a2dabde95b3b0d2b983fc634070bf4ba328e49f4b8b9a5d8c6c8d631b290450843df29355a2dcbeae5674bca0c0eb960a62bfc5704dcd9dd6b74224e9148603fe0 0 21 0xc00503ee81e80ab800007e600002a103001f90000391a058780606a3c1084d1e0182d8f00c16878080983c0007b1e018338f00c19878060ca3c030591e0006d8f00012c78001b43c000931e0 3 0x1d02a0b215903216e ∧
    K [564,276,0,304,250,600] (246 :: 354 :: 265 :: 29 :: X0) 30 31 0x156c1bbe3b4d08980fdd1f614d77815bcb132329e1f7561d455b453bfd474c0516b6babb222aee7b12a9a2316910a69508bd73e36f44c3e37d465d91241dd8a60b31149046431b027dc7e8d0c76f61adaabb42aae5cecf5dedbdab17b272f9e612bf9d127b98df21b5e87961a3c7b4d8cb3774a44fd48b8e93e95eabfab66ec3d194a8fe14b1f3bcd2e69b839d18ae0dc7f2cff6859f3fa031a5fd59e60a5493254a762ff74eef71cdcb67c43076b3f4786559e6330781428cc0cb307f11467a9c6d86b0b6ce1ec2b1b55e025b971ead8b4d603031392131d2763a0b623d1aa5fdf1a8e50f83e 0 18 0x14000027c09b002e8000059c000009c0000172000004b849000c20e0078049c03cc02d01ed87500f6c934078606e03c009a01e001080f0026407800d203c024c01e 0 0 ∧
    K [276,0,304,250,600] (564 :: 246 :: 354 :: 265 :: 29 :: X0) 27 28 0x4104518361f22c18aa4d8d771cd3a0a08e3fd0984d5089e3615966a5023caebc489bc42372a7ad8b5853a380902900658b4db679753c7b1bbd84eab1593f81f45d01868a4eabe6bd00bc01176a4f34670433b1bf2cc85545f558456f8609144e5bf3ef507cca2e5b9f718978180266bf8781e3dcd2af68a492b0e3fd9e717c16c4cd7f2cd8fb00ccb8606677db47681be7c19761c707f2f73c10c96261195d960ec8f8be0885e871f1e0eb68d7a12db9de98252f92c20f1d919c129cf0d9baa7715e2fe88d75352df50495fa9ea79dfdc322de0eb49454f14dbcd00adb7eac30c06df5b 0 13 0x190000016802800a8000030e000003d0000017000001420e006f61d4036303701b004d00d8008406c0132036006901b 3 0x1d001000001009011 ∧
    K [424,382,0,304,250,600] (276 :: 246 :: 354 :: 265 :: 29 :: X0) 360 361 0x7f92ff30283795d24fba2a016438d92c6297063dd5f9e20729546322158cc818147f6660fbb96722b5fff87762a18a931ed0fa3fe1f2b12172d31094ccca372f003dd034c803daa423d982db7ae94656371e125065495a404fbbc9e9afd1076ec2f15f2963c15f49b00d72b070ff0abae654e778ef752f153c848b7ab14268719ebaaf59bb8a09946edda362c4bddcaafdb521d04cff9eb0d8687153d7ad7ad951f86b275d6281782b4a724c69bc66126ebaf282d1f5f7d20082f4d315d875459edb5afcd05fb09296326a92337f69ea97acb62bd1642320e28972439a628619dfa38f79bd7b37faf4230daedcd34ec568259746bc577cd70c3c9a7d84f9972f2f518f839db093711053c22b9816c9d768ca3e3fe99e94fb7f173890eb772af54aefa4bdc52af3ace01e41ec419b21a51dfd399655951803ae2b13bddc6f69a3779d3eba25164b1439a1a546a14931114e40214509baa23e8 0 10 0x1a012078a0000210023833543ac0857158043d00003c70000433203c0be400005e300005e 4 0x1d0220db08600105e000002 ∧
    K [382,0,304,250,600] (424 :: 276 :: 246 :: 354 :: 265 :: 29 :: X0) 240 241 0xdf2d7d28b7891498163db70d862b310741ae13b25ccf2c0cdaaa963b9db44d22d6903401579ecee652429619dc5dc0e04b8aefc061e085da1b3666c344c7348acf4b49981031c696e20eaac8cca9a74e06d7117ae33ba2e1657a452ada6ffb9daf77897e1874645e826a1f5527c6c95697c093b702e33f58103fa5234b938c34cc723594106353d55febe4629a1113470aa5b987b4e7b4b114ab9a18f7e7297328de7bfe8cfc7b659628816b6145fd0501975e946961f2f49ece8d405b0303f22260ee8d295410dbb6bca7c1cb9e19520a2fcfeda8834a23917dd5291fe1f11ee319b46e16b11f87b93f9b720406f857633593118cb61e8dd6dc6ded69a5da2b1cacac0e06e0cadcedf0b088f3a09dc1b865f1960ba42908a7a1264bd45c43d7640ac79841205bfc5f825fe17b8b48a109126dc445018ccedbf12df011b57f282e9cc553da19b412ec345eb7ccd00ff0 0 7 0x10028077c00003bd000036f001807880100786000096100400f 0 0 ∧
    K [316,24,0,304,250,600] (382 :: 276 :: 246 :: 354 :: 265 :: 29 :: X0) 6 7 0x1f60f4aad415b3c3bfd3bf0604982e18472529f69a26502639e002e43d8982ccdef309af7af94eb9f8bfea4b34595e298e11c9f2666037cffcbf87b0346ccc49306b824abefead74c28de9a6bb3a2a4d3662f9fe7f80ef3baeff60f26f8bf48afb9c0dc79bd09c36cfc1bb0e62f22c9e982e74005e683dbfaf9a48c18913de1e1f3deebae677c8a6 0 7 0x14008c00000382af006a878803543e801aa0fa00db0f9006 0 0 ∧
    K [24,0,304,250,600] (316 :: 382 :: 276 :: 246 :: 354 :: 265 :: 29 :: X0) 96 97 0x8b6d8454bd55974d82e67877c89365925918de9311804365e31ca16a6727e7da9230339b0ff76a72fef8fc9b010d2b95dd84f99fd7b99cbe376ffb59a37c6a4dd59a699d57fdadeb623b8c9853713c1efaa897312e166b4acad8b9e8246c4bae9ea2c21251e73be39e79af7dca063ca94e42d1f392c3d9e9c14755b2476c071cbc4beb8b3365a38403f78541ab503c6531040e95bdce568d5ce8efdc036d4abb57c291569d1500f551b6d5daaeb3780209035ebd71c02914e49d6b7736b0045f859a170eb28c1585eebf976ad7ed7e5cad1cea29778b6dc68acb2b3fc4f6f538fb9ea6944e158274cb200a660 0 4 0x900000780014015c00000bb0f9060 0 0 ∧
    K [324,0,304,250,600] (24 :: 382 :: 276 :: 246 :: 354 :: 265 :: 29 :: X0) 9 10 0x4ae0f11b67ff786df29344b3609b9651fdb450a84671d9301b958fcb566860c0c971313d360577bb118bc93a75e8a948b2f901aa80dd172d9ea381806febcb6885f09c03bab09fb6db518aac5157e0e5ecb5029cbe68ae831151edbf367421e96bf8b384f1a87ab453380c550428be39ab6f563d8ccb3de78d7d9232bb8df24960c5134b8333b184e7dae11d4cc77c227265e21ea611486e23b757ff4401c4131900d787b3057d1ff3353c609a9 0 6 0xd000550eb0041022800f4000005c000006e2e5002 0 0 ∧
    K [0,304,250,600] (324 :: 24 :: 382 :: 276 :: 246 :: 354 :: 265 :: 29 :: X0) 24 25 0xdaad6f50b1772fdb46b0838e67cce09a5843e66ad38cdea970280a2bb4176fc17f2b5890a4f85c9be8fd990cbf054829d01f7841e408d58997cc7bea9404251a35be576794c92fe9213ff3d6b93a625bf731295ec087e51fcb03297a89292b92709e17a8e3d5a56e3d24b91be321c709f4fc7102d39b7c903412a29bffe191101eb1e5bc9a5fd7ca7fde0bbb50448923f10bf3c24a3bf4b5523898ac08c2b29b71276bdb0e7ed61772d718d005b10536fd150408c27414257c6b8248d714a7bc7717db51800142254b7cd9b66b23ff83458145c9cdd403d98 0 8 0x23800c2020013c000003c028007987080258050005a000002b806001 2 0x1d006000007) ∧
  (K [248,304,250,600] (0 :: 354 :: 265 :: 29 :: X0) 32 33 0x10f641e334b8a3247e0c7bf46a203b2a7c4af5f8e2100103130ccf5d2895800ee2114007ed41533ecc4fef8f439b7381d2fa6bf7a638fba5017fc4353e3fe0fff458125a840beb66e43b60b27139fd9eac9ca463dc69fc6c019e63d42d2cc94001b4ee408324569519c5b456831d1da913647bd3cf6462e20a360d99de4f57ed65e983925d514e70e2f220d8050d68e464ab4f51059a7a3bfc0dabb93ac46ae7696999d75ee7b079933732a8f6d918655c9c3bd4463ff1d0a7ba1c77336a5b2c166bda949eaed7c3a9299337c4dd539c 7 4 0xd0018010201807f40000033000001 4 0x5001b091004090001001008 ∧
    K [304,250,600] (248 :: 0 :: 354 :: 265 :: 29 :: X0) 60 61 0x2db04e0bd4343954e69a6d490a5020025aeb9d98a821037d4249405d6c639bdeeabaa6e7e53d36fb34e3b13c3fb656893cd41eb9300e8cea1c7ed6bac427fa59b0ee58c44c8ed87871629d68a1e9fc06a91bf126d2e893162c2c6358b454802eb01b8d888632416252f3c1cf4e1c05cbc8ad5f604667d9f6de585b6c60bee27b4295c30c8e129ccff65501be0a9e97af60a5e6f7d5175d63b2a60c81381bfc29c5e2c04e39fff047e1f8c345d97db6b12de1b1f99b32f07eca9f32014f7f7a30a312621bb4468a0adeac9e46151fc78e2ec906bb09d059ecc1d2b48 7 2 0x2911e00b2000007 1 0x2f001 ∧
    K [332,290,390,250,600] (304 :: 265 :: 29 :: X0) 14 15 0x1d07a1d47bcc5cba304ee0e16921a5c94fba368bb937188d0b9bf87932479302cd684bba0e196813d6c1c2d7846856f60e7f5630980a1c6a4da989380022cd962d9ac8cb3fe71c7620f974feb1c34628d3867a2d909d205e1d13054c6e17d3fc413987f47270b2724bd0e30959b20a8c1416558c8d72bdf29846722e0206f707bab8628495d6d2f005d4d9d1b595b3d5673ff8612d9417eadf1c8cc2d265f5b09b6b26a2e22354aae308774eb3512fd0e86aadaebaeb707b9ba302ed5983d437b37 4 26 0x2c00000ea000001a8000036401c018d50601d1a8200e844e0074408403b850201dc28000e293f807149f8038a4fa01d027c00ee13d8075e9e803b84f201d004f00ee13c007709dc03941da01cb27600ee13a8075e9d003af4e601d8a7200e 0 0 ∧
    K [290,390,250,600] (332 :: 304 :: 265 :: 29 :: X0) 180 181 0x11a2e4d39834e9147c469c86e63d89781d1a264f7d3f2716ce8f39d55b022096bb5dfcb55ac6221bfca269a80c7584266dbf04dc1a6a92fd0376b6584be0eb6486464e2d769a027251b69a6d6051afdbc4c5def68e64d8e579745b9a39b036e6e25cde582b0fda782eaf72d79d0fa8ae1d7a720c80ac4c3946fa3452da9ad9055cda5595bad63579753c5c6c94d3488779ce0793053908631f5f5b6229dc0bbd716a1045d94bc1a4002fd37b509f5149ea54bd81bf954a3354d5867b17fc26e942790d4bba57623dfd8b852d85d4cd135eaebf79b1e6de9e65fbc99d7fdeacd18650bc5153777bc10e8353018af5b40889844388e8edd80b4d656ff65d43d43b336aaca7fee4f87f2bf2b5199f0c204fe059b7a52571158d116f125dbb8d62cd4ac53e4278d847fed163a5fa73255080a3730d19cefe8dfa95139df659102d10 3 11 0x280000a3813602bc0ef02edc04003c03b8047200e098e0000096800004f0a1808d3016021004f0b4 3 0xeb0210ea04d0e905a ∧
    K [320,22,390,250,600] (290 :: 304 :: 265 :: 29 :: X0) 6 7 0x16d7236fd1babdeefa02c751974d0b85aeb2d28487c142c7c55159f80ffdca7f8e32371ed4415c8971da6d8a0f6b09c0cb9d41111f648d0acf51746f4c0486fed66954ef107b29d3dcb61497e66746553190ea206a0206278d3610526585dc687ddcde9f18a825c3e2c17e56f828b99f224a66363381167a5ee87d7c5a14e1322fa030a7212d300d7291930b6f45b00138001104b51fa6ada69ffd67cb41 3 5 0xa000002e07e001403b800781f6009004f006 1 0x113001 ∧
    K [22,390,250,600] (320 :: 290 :: 304 :: 265 :: 29 :: X0) 48 49 0x3b9f512947a78fce7533f549c605a4ccaea77645c37ddacae9e0e3569784cc0fd67f288921275b6a356237a4b72322bb10a7ae11f3f5a92d93992644b1f3be48d89ef197a32c23463c7ad3dde907920156951d5259d48106435a4f1fb6e2c6ca8d972b1b42e5ce09701485ca3677886bb1525350a6c9e6f3ffab63de46dde7bf72c545cbce060435ae63f9d7d1156a3fb0458bc42760cfab5b261c32544fe3c9738fdabbf27ee9a6df71efbf8d43646538a24f10e37d7214a8acc8b1d2d0f329fee8d7a0aefa575cb98bf1f96e23c87d3b8fa53b808b99d15ae8dc489a58256b87a6f73a926ffd19eadae40915b290769260080e2ed286f7b45da5c35a 4 6 0x3813601c000500314058016602c00ea00a009004f030 3 0x102b11000410f003 ∧
    K [390,250,600] (22 :: 290 :: 304 :: 265 :: 29 :: X0) 120 121 0x584cb9775389e47cd603ea6739ce218c054baebe3c6d3c76087b91958a0d2730d3fb944de344ef5fafcf9879b41ffa35be3b72746f09c3f92256d78806787d515ca9cc776f58de54b1dcc7b5912044517b284143cf825cda41d8f350311992b2ccefbe8b786f4a851bfd8b4614953dc9511dae89c47bbf6d1dc9d5dc8230d5d8377b97ad18764131d926df2b5bc4865c5cfa8bc0addd0a71e2af3cb02edf76702985a078d7180493710fc1ac74b62033767cd97c4a0bb5ffdee47aaee5f2a06f3907e013a7ba52f694f8015b8caba19de515579948f0242549f17418e1281d1db483cbabb34de814f2a4d02819b3ec5d5dd69bde335cb0b92d2a311ea64ece81b972e0199b77113af280e86f712d729678474cdf3471955c4442a8fa15dfda369986d19f63b94c9e793e8ffea8120ec85f9415ce6f0a1006827 3 13 0xb88f002a800001740000276002005c0ef018e15b807423f802da000009c2b600ee15a801703ec00b8568005004f078 0 0 ∧
    K [446,426,262,250,600] (390 :: 304 :: 265 :: 29 :: X0) 14 15 0x2a2f439b7096054d1f1b6b99fcdb1f098936f540bc4d816ca1231432a36c3bb1ef5967593e3cd630570a3727cd001423747fb3ff837729c2f4119f8717cf62a47d913d18325fd46847b413b422703fcd594728a09f2e7f8df46272dae09cca3283db0b33c3a65454e1a0c75929788e710e090e02b3540301f08cdc003fb13f2dcc1c3a4925196fbb6aa555f42ad78ae3b3c2d6b54661518efa5d67a715894d11eb68caa5f599338124cd04e2b85c84aad7cfc8d507935e986c3 1 18 0x3200e0042000004943f807201b803910da01c506c00e440d0071409c038a04a01c502600e281200714074038c03201c601500e940c00740ab8038a03801c501b00e 4 0x10d00310c00210b00710a006 ∧
    K [252,426,262,250,600] (446 :: 390 :: 304 :: 265 :: 29 :: X0) 2 3 0x222df999f59032bc1ae6c27ca335f5c812a06f71d1dd326c9cf31b4032f4e64039dd6b376997170e4422235036a1270ee70bf3f2d45775961ccb614053644fd3713641efd9ec123f6318643a69c2e9901aa29cd08d38b4f1c245b9b2337888c3840ce28 4 19 0x24000005c014002806e0024436801141b000910340045027002281280114098008a048004501d002300a8014a06000a65c200452e0002296f80114070008a03600412de002 0 0 ∧
    K [673,324,426,262,250,600] (252 :: 446 :: 390 :: 304 :: 265 :: 29 :: X0) 27 28 0x3ad9cbef854e6a75d8f38cc2e589fa9b8ac5db00a07cc9bbdb479d0646b593d23eb38b260e32455a447e2f8a5222920c0364039242c51f04929c7c5a0d910b44352c824ab06a9107d160c0de71c198d2f02f6626ceaf7fc3a0b14f2b02f6088bfa95dce94740b021873b0155f4c0798a5360cd038b3b61996eb0ceafef20d7718624ca2c79dda117b4ae777d1f122899891179336788cfbf13dff49911b75aea05b770970aa650e42afdacc72f584467601e6f50d9f09231d9acd7ed74b9890341bb97acd19fc760982fb30e6f468d4e59558458 0 31 0x42020035200000b30030051800803f4138016666c00d3009005600b801e840400820d60042000005283600d9409806ca048036501d01b280e00d9406c06e50fe036806e01b443680da206806ca04e036502501b300c80d9805406e5030037911401bc88980dee44806f7222037911001b 0 0 ∧
    K [324,426,262,250,600] (673 :: 252 :: 446 :: 390 :: 304 :: 265 :: 29 :: X0) 29 30 0x5a9167179da0b8dac85907ac06f1169c21b6aa2d1ac62ba3f6c02fd4e96fac14496de66cc1b094be3d203d22875f5f1952e1f1c51a7691da50fddd56c8fe3d8f1db6e5fabe8e9ba1361cced92643edad899d8cf283262118352bfeefaabd2f1ae67d6c16160d12b26591f96065c5ebc65d0bed7654892a81def1759d769f0a75b62d22dbe20d7b3d0ef6b9a3a089e39da1adbc9acbf5cafa72ceca36827974c21a2f6e572859cdc2a5c3d76e983f1babf25833439b706adaaf68197cbc9fa21defc2d55f95432806649eb8e32 0 25 0x1c00500148000070c004029c01401d0017005943f80ea01b807510da03a506c01d440d00e9409c074a04a03a502601d281200e94074074c03203a601501d940c00ee4450077222603a501c01d280d80eee448077722203b911001d 3 0x132008131002004009 ∧
    K [426,262,250,600] (324 :: 252 :: 446 :: 390 :: 304 :: 265 :: 29 :: X0) 10 11 0x6b202ebb3319502b116b5c98784956ad829ea674ce65abbbec2888143cef6c174e84f7941e3494a57ec284c103ba1570271b54425fbd0fd233e77f6e111b55061f1ae8e2ab5448b70a134cb3106ed936349cda39c48fbc52bacb0151bbeb8ca1a3878f18bdab02aec93b7203cd088ce735f819b2f80724ad0c33af09285afb160faec80def3174d0c826bf9484877bf9589c1b2789ba6b92bace089f2d65 0 17 0x80600670000009806402a50fe014601500a940c005201b802910da014506c00a440d00514070028a036014502700a281280514098028a048014501d00a 3 0x39007001001004004) ∧
  (K [438,306,262,250,600] (426 :: 390 :: 304 :: 265 :: 29 :: X0) 360 361 0x35c44c9521dd0e29806d6d0849072e44bf7694b3968f9f375fd6c03e824a98f84bc1b29c6d7572b5d71eb46ab3b83128165d8c586d4b2a20d887a5d37dcf2a70ddac7428cc3a0b012162a368656559d40537876596d4a062c19c1de406ea02d98caa3d2dec2a445f1e3a3357eaf70f56cd05f1622c409792c0c69ea768a4bda5ddb8604a6dc94bd11fdf27aec906d3dafe1a8dff3b6f8840c8affe3d0853e161aa411bd00b1ca176801c855a9729d3f794025eb75f02da5fe2f0a0313ad78f2846f4135076b4ec18ea45c9884afc1bbc2bf2c20098f187335904984816d1f1ada313756a0e5f0344919eefc656da4804bb9a6e5b01c1887438c31b123ebdea9a34f591b3fee9bf82a90879615d913a5a830ddf88eabe5b255d3dc7bca260fb13328334ea412a9cfb18821beefed322ab67f8e3cc77046836ab38dda5a9a242fd654 0 29 0x90000568404003f40f40f1a12c015d04e042c80a00598000231600800f200005610000194a4285a210c82d1004a16828128b4140985a0a0482d0501d168802c0b4180645a0c02a2d1281816881808b440c005a201002d10057168817f8b4140705a0a0362d10056168 1 0x125042 ∧
    K [306,262,250,600] (438 :: 426 :: 390 :: 304 :: 265 :: 29 :: X0) 2000 2001 0x20db731bd41ff2596ee504c2b3b45aed1916b96fdb1b1eab3d928252d2eb0eaaabcdc630222a1345d3a7db9815481a3d25e46dc8e7bdd17e94ada4bff292287ea871f7774c853ae94d70e816e7322683772467ac60b1983aab952057c99eff3c280d0f3795379a330414ddaef69603e866c1a66c392833850be58d7ae0247067a056ae00566ed4eb775ea043d0239d11a5a19bf993e854395575f18c9eebe48105d1f83554fccb984de5ae1be7aaf034b36e803073dde28034afd823bf317f5a22af2df75018dc70a69ede1b045534d0e2a036cb41f87e212f7f37a248563626e65ce2b289aa8cb2e050a3f7941d448284d10a1b1bc3b795132de55dcb5d2594c6f183e54fb78653bc60b9e9c56706ef5d5b638aaa022f5f2bcdc64a400c8d6cccf59423d8314024330a798019c77ce0c3b0721a505c733b26b4a36ad8508749d8bc0d5e74abe1a4cbbd15a3a10fea22d37e0e6259597d82756ebf1f038e241259b06173d6f4b5b81a71ba657e17029ca31a672e1d68f659e2c3e110daec4024e4f5e31086979ab09551aa969c9b2387ef6c 0 27 0x30004cce10101834010017c80a0279e0182afa092746b0040aa900001718065f425214fa060157d0940c3e822069f4210c8fa1004a7d02813be814095f40a04cfa100807d028123e814075f4200aefa100587d0280e3e81406df420142fa100567d0 2 0x3960b00002e ∧
    K [262,250,600] (306 :: 426 :: 390 :: 304 :: 265 :: 29 :: X0) 48 49 0x53de72be3b3c4f2a80ece10f8837553014b057b4c71a3e74388de00a2ebdac3b769464740951dc736ee93a8e3db4f52f3bbc84afdfe2b37e49449bdb940ff7c37b04a94cbe249b5aa5689e4d1f607c9d4adb861f154da0cdc5438802ce0447e6c1ae46c5ac6c4f8dc46e7a91ed8e8b83fe170b26e74c46e8872e6541157822710cb2dcf39f21bddaca871d4886464eec3d3f06a4f8ce32406596a4dc6eef2a4e5e2049b53ffde9a16943f49f5bb18c79e3a81a4e070dc5738061ba39a2b871d716f60e9a041e5a4b828c0f0216c09615fb6060cefc61467ef1a07c9bb68c3823181b1894 0 15 0x417000b200e003d0550251000004940980c0a048060501d030280e0181406c0c1103406050270302812818180640c0c02a0612818030 3 0x3900d112002004026 ∧
    K [178,276,174,250,600] (262 :: 390 :: 304 :: 265 :: 29 :: X0) 7 8 0x529f5e89fb71e3febf1cddfa70e1c3870e1f78f1e3d3c206049520a3dc794e3db8f1e79f395e3c78951fc3870e5c3a4a8a4c8e2c78c7e4a4423f9c077af1e3c78f3e7d0a10a4409322177293e2c1a12c05d17f325c7e62158960f4408d38dfe81085848e180c8f1ee98c898fc3d8a1e1c7877e3c3870e1c38b6e1cb870e1c07f1ebc3843e3cdea0f94e92 0 23 0x28000019402000289060011800000b808c01e107000ee0310077011003b846c01d867600ec33a007619c803b807801d823400ec02d007608c803b014001d823000ec11700700108038245801d822a00ec338007 0 0 ∧
    K [276,174,250,600] (178 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 24 25 0x238780b458a2f46a882371adfd6c2b81ec1af7fbca766361b6e67eb76119165fc1391c806f3de9cade247196e9fe1724f10242e0647dae883dff509602cb38244e60dc3d7e747db38d32f9d87b7d7079c953ec96a9ad93043c47d6aec28d244c30f1bbbe65fd84fc7bce078138729482ffdcee806e3f1c5bb43247507dbcefc686acd9e14dc7e0a5707f56a797fad0f9aba133076dd3e650cf84c17c885b5176dea53023b9ca41b126089febf6e800a52247fa77d89972599dd39c148a2330614b1807e112c879442b6fa9d6ad 1 14 0x14000016900900de82a806c401c00d8232030c050018608c00c30468061805a0310838018608b80c00084060122c030c115018 0 0 ∧
    K [346,174,250,600] (276 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 60 61 0xb65df725528b4e4ee9fdad3fe4f6d4c97562fc0abaadf1f30769135fc764b958a13b80a5cb6f263272e84f81c907e58eb93b62dd0a130b672a14512a296dba5484a8f8d067685fd7ec8362cd643f515667dd31464147a53707c79f80b63670936e82507753e74f2270de9a6ebbeaf1b6df89eef1c12de3002f1a6911f3cf3cc7fe7d285603aebc34b78ead74ef8924a6e20b934c9253f3536ad9dfb7c906a3e4cf4e6d9d1735a07335b72bf9c0b17e3e4d5b8d6dc7279cef45deb8081ac3c1947d5591c044e1e18794af018a27e4787c6046144c118e740511ebb4f3042476 0 4 0xe80000f00014005c000003100701e 4 0x13c01213b01d13a001000002 ∧
    K [298,174,250,600] (346 :: 276 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 1000 1001 0x788247aecf53f0f9d68103204fb8e8ab0a363a7116954598cbebd2dd1c5cfaf748eb0d14171d12108313e7c1aaf56ad0f8262a4df8665a6353b7197e109a44d92ee11e72b05659fbadc918ea96e8357f4255596e8a3e92bd9f11446f1870ed85cd3db6e522138e4940695f9666bd692101e4ab96ae81d2d287cd7414bfafd2988519fae5098bacaa67197261a1a8ab77bf5e5489722f7d2de39b774a70789c8a6278b2edcc039a4618ac98120c378599b0530aa8014e0677e688eead726a047de4031645450213906df907538e65275604f28b666152de12a44bf0a05a85ada60d9cb2f77c7cf130269169b7ce0673f9d3ae8ddb471ee828e9114348447433ad273d073d3f0028b9c34b97bd28bc13c72f9c98f6d5c5ccc574c83cd0147d31f34b22582ff150d0ae23587ac785e18b4f758f6eca7a0681b1acff5c37a6b0449bdcfef09f1e95e480400ce87f826c285765eec9ebb52cdff2a453ab4da82ca3dfc17c5ebbab5785cd3e20c59a2f189e1bc224e0410292915e76ba278ebc4400299c054f 1 14 0xc0200786000121c803814b80000f1a00014b100715f202a017a6d40fa2c69e7d0501f3e80da71f46e0bcfa000407d0502b3e8 0 0 ∧
    K [152,174,250,600] (298 :: 346 :: 276 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 5 6 0x17662dbc0f21626f53834d24c02686583ebfd82672d3a47b23b6d22ba23fffe082feba9a714eb3fd1ece34c6b245a3e177cd7ac01542a22f88fcfcd55c48228e45aefeff04086a541dc7fddd555c213c59a5c84274a23159903ef58921fa85233fb9a69b241621eabe2c54442c53f0544e4b8cad52d9ce7a8abc00debc18750af846f567d1 4 13 0x11007001683e0018415c014210000a105800508250028413c016124e00a1056005085080284498014224a00a0864005 1 4098 ∧
    K [174,250,600] (152 :: 298 :: 346 :: 276 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 120 121 0x6bad049473c9ac39d82911a9ac122e18d254f7d5a7fdc115927f9a975f77a2329e215d6ca8f36e03712e7e91b8aeac981c3cbc411b4066b9b57f91582e54d1b55102a17026bc4ffd6ac6acb1a7f4ab420c43df289b23645b13e0b5a2a1143b3264e81c2e7b5aa9a1e3e81d436699043458186d9c6199ce2af2a5406aa353b30fb7fa9dea97e25d58f2e03fba56e5262cf2c37026e423adfed824b4fe70f4e19513c5407f65eb510d2da1aca223c7f2a85ad4f2bae60077353ee36d85b7b2eccb17154ab889ce2768eeb01a0f2d0cc83f97ebc6a5ede2b5910f5791603a91ec60e5b69e52b7508e2a358fb90f9a405ed2c27fb0c714b1f06760dddb8d1df7ffcdeac6ed5056c69d7e51c8fd6f76f2e9f5ec80b24a905663697677 0 2 0x2200e00b9007002 3 0x14501e144054001021 ∧
    K [346,156,348,250,600] (174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 72 73 0x26bb78902e526b42c3364c0c40f931f7d08290baa4ce809fc1940755d69c6daf73948ad06a3865ca74a9d5c51974721adec344f391802855133638692b6870500f8f3658feb6ca971dfaf4d5f714571427aca547d6d387a024b11aa20dce827dbf8842ae93fbd48706bb1a3f9a84c7e392d8c4cfd30005b80e69706ff8717cc9ab3a9206355e372d5a5d362cac3814f142b5fea4f7ca0956dc4f1a8697e795afc454903ed194b2cf05ba19caba27a7365030cc860fbc52750e856c32ee4b140270f5465949849e878f6a15c5f898c4df432e5dddeab15a49d93551c58ef44787645bfff5ed10943af09223f7d8cc31f05811a26ea5f17b6412bbdcdb2e1ff5e36ed1d48183ca40d 0 11 0x2800004fa020021d00000f0002805b801c025c00000e600701018200240c1bc120607e090303e048 1 0x13900f ∧
    K [673,156,348,250,600] (346 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 2000 2001 0x7afe57e288d4adb051bf7d0d9af7b39a9aff24b0ce55d983545a098ac510cfc1a9789c38f6e7d87c5b6ea36000ba111c6d1abfb74dccab0b9d154dbba31e0650b36f05a780d8c41a25ff434a079e8b2b1b168a49c772099845347ee274012f4cebbc01986dd1623b367c037872eae9accf3ef9621ef961af7d760128a6aaf4391cdd7439e7db8ded82bc2fd3dc6820943f84f26734fc01f78858f6f0bbbcf3a33d127fa4519ad060ac510387b8c6d32dd476f22334bed96dbdf3fcd7d49ef996803a83783ade197e7eba192d6375216f584beefe6c63009ac315c462b0950aba41b1b1620864198eb95a72386ce6b67ec7c4f75c2bdbc3774b60538253dd107e68581e35e95ae074da5b7fb722f6869c17c97e3a2e610074c82878f81bb04f74d4f606923377783fb8dd6f1d490e3512866992cc6c128b6a19cac5e0872800d925e341077110d17d7f6263f697f943c378d1cb9b42e4c569ae83437b1e1eea578d530abe0682b955b200b039596412984521dee832e741e70eee5586dc1ab9386301cfe18448aeb085ee954640e14dda7a80a4a282e90f026a8693b899ac749fa155a029a 0 8 0x9d9e08328000c4610102aa00051f6c8038730c0003b0400020c306f7d0 3 0x1371591364171350ec ∧
    K [164,156,348,250,600] (673 :: 346 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 15 16 0x906c612130870ff0f0f0f62b734ff5f0f2f2f0f0f1f1f1f4f0f0f0f0f0f651812044475021f22cf6f188f3f1f1f7f1f1f874f1f1f1f5860f205144f1f1b5f530622427125e41721011123031466441b651423196643311211048412120f021f020f340f0f0f123d1f2f1f3b1305021602250b2267073484c134628621041b53010714113a1bc9b0fb0239141b2424b322547368a318d134145f662f0f1f0f034314141f0f0f0f04135f0f081f0f20fb040f4f0f0f083f1f0f0f956f0f52582237 0 8 0x50000059c00001c024800c4b4d00818200078c1bc03c607e01e303e00f 0 0) ∧
  (K [170,156,348,250,600] (164 :: 673 :: 346 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 720 721 0x129057e18b3cdc55b7ad720c573d4a3f323b316e4a6fed349d2d99c78ec724ab5d5373ff2553df325f0adf9072b9d86ea70e1e61651dc4bc293931353bb1fe025ead097806b5896acff517ed420beba0779c997eedd2500f111df8eaeea000d60706af5c3c5d43473ac94fbf00c10c7e9d9c39ab350ab7b13980c3385ccab2b7be5ffcc9a6c6de090222c17eb0ff912f0dd82ca186404e53646de748c41a1f53e8c35e72f5ca5284de52f7fc67fc3d4eb5e5d0f40f7fce7cb4724167f213592ccbd87f72b85b1122b60357183db0325068c57db4b82f2f8da687f3d48249280bcf7b04f7cae75a3f3f4fd97f1e233eca5646db09a0ec2567bccbc54c64d6e4483c9beffa107cbccdb34e7a90a0f04b122718a6bf4c65b168f0fedad194bf20f4087474de129b67f6bdfe722f522081cc6b1e86ff8289210abb4f23a0d2c5c87867b03260e6d01c407be26302b7b53c0 0 8 0x5000067f8000433200e125801706b18201680c1bcb40607e5a0303e2d0 0 0 ∧
    K [156,348,250,600] (170 :: 164 :: 673 :: 346 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 480 481 0x10874efac3bc0a844ac3e3ce5a53468ee20d9a8030388d33a6daf47e9267f796682884fc6aeb067418ef97bf7b48b8acfab2f164396ef94d9c4fadf3ce2a3bca785612c0e89425ff097ef772491be3f53466f352efebf57494ba560d510703e1b0f94e6277b890663e7f99e8cb61a1f9d944ae6fc9b96307bfecbf9bdfc699da52718473d3cceb99a7e02d77f527fdfed37dfc4eeebc5eb3ecdbcb5294fac293ab78840daf06ed7b274cb314c0f01e4604f4b5bf0daf0d61cbaa3971c92262d8d21fce0871369ed6b0de75e8ade76406589df43a2eea691df711b4c23cee52e555a2f9e0500fa4f040125fbab974bbb5bcf34ae16b50b5cce3239c6eaa4a6cc07c8308a5e5987c651f44fc2f0f29ebf7d81b651240f6ae61a0bf9ab8288706eba8b7490b540f5750a2d11627be36431299639f7aa97ecfc19cf7c38ef5135f9fa24f5b9369ebbae4273b599c027197194d45d2061771c11551c016ba00f6308 0 9 0xa00000bf0000921c000088e00e07e200005d181f0f00c10078060de3c0303f1e0 0 0 ∧
    K [548,444,348,250,600] (156 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 30 31 0xedda285265f9532cda1c9c253a5a388bbc8bae087ead0f999a5d3dcd420e151a152def462f481b71d7cfe4fd134a4adcc9de5e3f027e341c214e91fff718df3361a8fc02fca375ed6be68440b01d536398b64d681389c9720eee8b916a8a0e463867bec7c480c8fc919e66b5ee519d5f548e5ad608bba95572dff320b30f2e22b0b14dac2c7d403a5fe90c2cfc9894f7101cba723c3182068515995b0e44b9038d220f24bbc8c4cc1d90c7f92390dd28d32d6cb978d01fd2bf5ac11ee2b300026d24108d247ab80d213e22dd88846b209602107b3f6ece2226b06aaaaffa27 2 6 0xa01d8005006802a00694bf807b25fa03d92fc01e 2 0x66012124004 ∧
    K [444,348,250,600] (548 :: 156 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 60 61 0x7bbcb904a2789e245d2518b45b5a756967df1520c23ccff4dea515b6ad4bb7f50849b8b2032c6a1f5b1b3e9495226639f099a4ffd52c6567307793a5dd098f1f47fe46a211266d0dcd9b345d79150731182e91239c2bf5684e6c477d6c5ed9aa73fc3e9533362a9f71449bf3a822e74d96262525f6cd20b77484a31541482d1497ae8360fa7e3fbba5b2d22da0167c1a567e9639f04e0139b60490ffb9a050ced90e00cc604a1c3ee27800a676fb02a75ce36b61bd0990e3b1284b02f145f69ea3c53b771dcdfe3443455f5c2a343dd500db169a0ae9ef49e6fe868b483d53dce9397df5df5e6643e506f86e6a698b4c46881f2982999a277f0793f413b1396df08790bf28827ce6e5 2 7 0x200f0013a0aa0102003014899380228040020000a0399007005 6 0x1400612e00d12d00806602000102303c00b ∧
    K [276,348,250,600] (444 :: 156 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 24 25 0x196df64fc4f5948835397bc6b0bab0dbe75e665fae4dda558f893be75105826308e0866210d6bb6c9e29e8decb8e262a42e4299617057b44a76a91779fe9961ee92420ebec1c5943fffea967ab28bda1d67df593129288d9737c40a7f35b5a31a093bd1750b95654a4e5b6aa7e638a449bb981c663484f28254e269ab2235d6dc3d076aca7e4fceaadfb851675c562ad76d58c1183805d8622ea96ec69925d6d829c2dd545522ee8eec19852710fdb55e8ecbcd1fced1ee3e049835bdda3be95f4153b7f5dff2c75878cb22b59c1 0 7 0x2800002c000a00b2007006900000180084062107003160ed018 1 0x3c001 ∧
    K [316,178,348,250,600] (276 :: 444 :: 156 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 36 37 0x2cc75a79a53ed7f173cc45d86020f3638df7c179ba2d38020764806e620b84daef7b36b2da4760ce042b09974ee18341d1ed3554116277b1bc4b26a666fefab06f8bc8e157133160b7218eb25d7fb7a6e93c634aa046b537bb6badbe0c3aad47254cfcabc31373e79601c61008065d7f4699a9fd8f2e920ccb10461eabf20d8a6867a06215f968139704ac286e43e2fbe7cd2a322d24f74898876d4c0b7bd8b9765b204aa66ca811a7741238337ecab0c0d657b21472401c00ff162757ef3e4f9b60535368f6815c38c45318e3326fae7484e5e545a324b8ac4ff527dd07af159698aa59d271ea42901 7 11 0x2800000bc0000035000001e800008423f802c000a0272000001701181238088091c6a4048e01e024 0 0 ∧
    K [178,348,250,600] (316 :: 276 :: 444 :: 156 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 31 32 0x81bc04a236939c1ff0f87c3f04bfc3dae084f0fc3e904f8fc7e9f1f87c3e1f5d9c01cc15803c1a011e00501f53f97dfe3f1fe29421f2f17c7e3f2aa03fe1f0f87cbe1f57f40420d108f8846f3780481e117b081c4f10ac5023e30aa84a7f1f8fc7e3e180fcfee11e1180e320f840b09d91215420e108881c2e1e139843e9788441e157484f80c01a100e220082882210187d4ccd41b03e02e11038602f170bf026137085c4cf4719147a819008e403050593c9f0f8fc3e0d480841c5f0f87c3e4d5f87cbe1fc0aa02a1f5f87c24032f8fc8406efe7cb424 2 6 0x3c000005d000001701180fb807807dc04403ee11b01f 0 0 ∧
    K [332,348,250,600] (178 :: 276 :: 444 :: 156 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 29 30 0x7cc452e4b0002625238be9293a7134fe55093e53bf18d4ed0a752b664913a7a0dc007e675a58060d9c81d07dc71ff42ff214f7c69b6229bb2aee5fffec9a74af15d798bc5e1c1d4a7147b395cfc232df43f61e4b5886d986710b5063a57c5db0c33dec0f71a4300ade7db174bbc4552e8ff713729b32d3db523b450709fec7f4944762d21f089b5f67e2952e7f571ba2acfa76326b2ab53c692622ecd5fe46975920fb719f4d300cae77bf101e162a0ed712f02a7c89a7883e2b3aa4bf1d7e6728814fbe23b193592a38c51a72dcd9c9cc87c5f44f006190e049c2aeca2f65187ccbe3737e661ee9 2 11 0x4202001ec00000fc353004e82480580014012113803b102101de81b80ede288074a14603a083801d 2 0x1004068003 ∧
    K [348,250,600] (332 :: 178 :: 276 :: 444 :: 156 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 144 145 0xa7d3bbc334e448b5d4ee1b376286705b1535d7592fb51cc7a587670d287ce2711d103f0cf0d1ba482b7130d319c89b5efca2b8d88f0cc8e4490fc37510d075d65dcd7a7cf8cea6fbe0d4fa16e77a953a9c6bd419c4ab44311f49e079430f8f58a30341f9f77c983780220c2480b8d2f638c2d9a22265f1ea42440fe67242da1fa6e389b45406db4d1e480aa06aad82d19710824f0a80ba16a53e9e1eb85ff779cabd080399fdc722f672b4d08cc630aca8990da8bafa92e177ed9592e56a59bad9d95b920b5bf8b5fb7282d89bf8b85f4f177341c6a262be0e48e1dbd41bcc3a285786bd387d5fb1fdaffbb10c00c3244bc015740e28c32742f78861c0a779cfbd73ac42f5fa4808a5138327cb712269d8c21e2bf494f6421f48bf6fde1be1f4a8a102962df0e2dd24f1730e6948a2388b3dfe226eff343966b4c4 0 3 0x6401c014a00c03b080801f 1 4119 ∧
    K [156,332,298,250,600] (348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 48 49 0x122a6fd67e291271d69a06d0819bae62e1165160e746b70dac2d2b0575a67ec0d59e1ce1258afc71186dba390fc56c086830bafec9cb5558cd5a7d98d52edbb96316d9fd3482bcd8bb71104f062922fc59c1b4e38666914951edc4f60e67627c5bfee67f1b87c93fc2619c2c882e4377a735316dc26366be410a0e38dfbefbdfe9d2286601f8845ec44b7dfe9fc59c665108fa6a4ed7d8572cef38d93aa32625939fff03fdb342e48f3d197e049f7a1b6f4f17e359bb33ec90c02bb8ca139e4db9f778b86c6b75fed198a026525d7e437e97c30320ef32851ee26b0be88a02efd13b5a45b746b993d6c0b04accf 0 30 0x14000023d000004700000fde204037669000e488100219a38180cd180c2168a060334403085a1818440840c3a06e06051230302891018564840c0a1460603342030280f818140ac0c06682060334003018200185e2880c0607e060303e030199f818020e00c002400600020030 0 0 ∧
    K [332,298,250,600] (156 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 40 41 0xce21bc3f086943cf5f31c41d16d6263fe439fcf4f11c669e4a0014ff93e8871221a96c6f07395969f11c35453044fc94e174e6bf1ed158d004ab13b27878b5976c5899289906e82acd4b6b2cafbe213c7d58737a3263ff093a3fb660a06e0270b7633fce8a65361044353d00478103232c0db13a0bcb54a4f1d96e9f3c4e49096754b3f6115dc999ad5c71fc1e04f9b78987657adc3ca964d2902dc6531221b2f1cf5cf58ca107e7a0b15a799bf2776f58986ea14de1b21c49fdec6deb4380bb6113e375e3060dc69932f095be4729ea3887947e3c8a8d922c493c6830169135cd4d48b9f1921c 0 21 0x1d0000133000007e401c00cc00e00d7881009844e014440840a3a06e050512302828910145e2880a2b24205050a3028280f814140ac0a0a6940500349028041c014004800a3705e0500020028 1 0x67001 ∧
    K [172,156,298,250,600] (332 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 28 29 0x1930d1bde663a7d373b0faf8f82f54f621c900e6ef98845de6c43270871b0aed6bd21d547b433406ff65b27935efae1db385f13545ab103bb0e8beada2cc5c08fe5aa309002900dee38ff6249666c85ae3bc589e7bf04219e6c624be5028ab9851f7b7a77fe6ed61923d8caa03a6057d26b260e2096f38670a1257d1100151e6302b1b6e57752b3cbf3d0cf101fc80ce6e556debada5b3bd50f4be9316fff053f831b316561cd89418721a92e85a2b1dbc5adb5ce6797fd55d141b4c4c5744043cb1511264acd8f55e1d5cd1fd0e1cc1107673a343d3b44a93abb689b5fda66bd50c02ed99cadd6ce96b3fe9c7450fe2460e393f1aa 0 12 0x50000071a02c01b200e006e00000790000010c000010a03e038304001c181f80e0c0f807166b4038002001c 0 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g1 : (K [264,156,298,250,600] (172 :: 332 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 24 25 0x2c9dcc3547bca8b563c2fca9f81349f4d26b85ac864c6b3a9497ee1851dfbe95bf6da3301ad67b14a2b87106783611b86b4d9c0dc560a4e99a0e506a8d59102146d5ba5db19c142be4c6f458ac9045c83ab5460a67225a20e26220c4d187da608a3c435788830a0d564bd9990b17b999f0dfa13c54a171906c23ff6737ea28f1a86cf663eb327cde53652a7db5b93bb9cb55716b4ac3df6b34df8fcb88a5329d5bd825b42f5bc17aeade4a6639390fa5c0ff4034e17bad51b1bbacb522cf38917eb3961d8b998661696fd8bb8d960e9e3150602fbbc 0 10 0x1400001050060059dae00298000019c0000082000008280f80c140ac06056b60300020018 0 0 ∧
    K [156,298,250,600] (264 :: 172 :: 332 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 96 97 0xf07ad0e65c22a757b28c12b1080506c6d0a34c2cccb1fc8404dcb60ab6556ed0b06ac160f99f93d7a5b59b10b59f087c06e111ca85725c59f3d176acde2678a05c8212c989b542319e6d93f1f88fd54045937666c662c50c7afbfca665be1bd9abc29bd6cd9a2d0d332b40008cc12ce3aab2ee502db32fac640fcee1229dc020ea162759ea324637a3b603148a008ecae99e8699f19d0c9aacb321b047e462a2cf2edcc0af93ef44d80c49193397026ec9a2589d83b9842abef68c05ea300f03b308d90ede4081b19eac1f3341cf0724360c47e7710aab59cb1fde7a9a5f3737ea9b56dc3c77c8aa6eb1f25dad19956d1cff70c226fb07d933493beaade07a460151f4d6d8d 0 11 0x280000b016ba010600003400920028c00000c607c0c03040060280f8300c0fc18000400c0502b060 1 0x14800d ∧
    K [152,298,250,600] (156 :: 332 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 84 85 0x9fc4a1986fea1b36fde0ffc21f3fe7eec60785390fa41da1f9aa105bc082b14e0837c0a89ded41268fe9cd787d7268c6dafaf3fa07ba686e5e2d7a1a4aa4b8b91ae5a57507a45e28d26aa8fb386ceadd790d02cf0cb7784834dce8f7b8deded4d327055230845c293d4cfd81273dee93bb40a2d988b238a056d3799ac6455d2e42c1f667dac56fdb553c0c0e0396b16477e6b53789b9ad2078bd2d9fbf0d3ca3885230bff656909994710dc5196c1d94e944b3d9b422f7eea10b79cd9cdcd4771c03ff7a9802300ae40158e2172c81f48f051fe718f186f9db17b4d0ae2e4d1b993398fa66619d6b8cf51555be361de1cef0c17e2223096f0b7c984125323d0fee1b9a9349e8 0 25 0xd00002a30000105401c025c0000041057054084002a04160152124e0a81056054085082a04d6415026b00a8112605409ab82a04494150a03e0a8502b054082502a0413c15026ac0a81355054043202a00d50153705e0a80020054 0 0 ∧
    K [264,298,250,600] (152 :: 156 :: 332 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 480 481 0xa116393631c6cafda267690a1bdaba52af08578f8df84f16f974610b2962ea389f9e467935e3f3122964fb62f61805278cdcde4205fde2f715dced7300168a957bec93faddcd98f4da20c0f228570f596d29ea649b77ec7c0ce7bb69c68ff63fb3e0c4fd152f27fcf8f5e36684ce504beaf93c93972bf4850ccb991eb07533bcfe373904a9adc13b2ec9aa10e3eca6f95af617627c92efcb46fdc109cabda2387f44551dc58a804ce1c16241da5b6fbe5db8ad09a1db294e1fcd98a82b54d919f30a8fb3bf898ba361e5e809f843082adb449737566a244ed10f4b8cbf31874c9c0338783916bf0c3274c6e03d1ed2817f9d71484f6f2bc85c8e69ecd2de321380c8fc008afa4cd2e65159fc173c93b81c89a55a5d5c1209921193fdb7d6253d7a36232f78cc7b4725da4d044226e5b24e425f002a0b9c5562bfa7c1555abb103b02b4773fc1fcd32441ff4f3643f903c938bddeb80b378315a77c266841f1a674ccdf84070d495972f10422d3d6a4cdbb19d36982290b448eddca41cbe97cc 0 9 0x1d0070bc30038179800017b200e00e2000097280f8f06e0bc78000403c0502b1e0 3 0x14906706f04306707e ∧
    K [298,250,600] (264 :: 152 :: 156 :: 332 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 720 721 0x3e1761228d7bb7bdfdee19eba1e1ff484c0314492f84f14d83a973ec18d540739fc53b0dde04e025eb9cb15030b285212d5e25e4ade953f3f025a2865bb183c304edecac02512755098038c4fedd6926d4696287ac449b863e00e574402d618e44256e3d9a38fc3445fe8c2a1f9584fa52f0009332469c195ad1738b5977d4705eab88130db49ea120d73122b3f9feea99eb3c385584a0a6c8011113e479c75dcb86e07ce78960245ea869648ebdf027210e5cbaee1fbd98aaaf3720d002d02d9c771eeb3e7142491314c2773a17c38ef061a34d3e750ac0bc775593188bd52bec70b21a98ee558e529186c154cf6854d04968c2ea48b4fdb819ce61621978bd1ed61a25886c28a76fb46fa0581e82745625f910054f4900943d5bc55ff7bc92ac447f92ca693be584fcb108e718bdb171c6773c4c85ccb766fe63423458916571e808d7b572f6c131e9cd89340e4ade3eee6b9cfe2c7e27f93f0301ac6fdad2d531e581a71da007ca32a47a0833b98c8336cfd6bdcc3328355d48171ea929021c8f5e6b34807a01875a4d8 0 12 0xe803899d801c05ba00002abb5f0013000000e401c055c006264d000035280f968140acb43705e5a000202d0 5 0x1e0d814b00106f1680010fd009020 ∧
    K [687,250,600] (298 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 180 181 0x1586afdcbfbcf0560d6a4f826ace2652704d4b90ae887efa0f873aed34eb2d75205059d0c0370c689bdc40ef6c7525be0e0a510aea9f55e6ba0d0809d573a5ffad428fc43891bc7f6b8b5c161410aab416f30db024fb43dfc448c1e5df35cf2783fdc5654626591b7ae84abb1f8a02aacbf2875c8facdd614add039c0478ca2a2885db934a735b5fce9f699fc0429e67bcabc6768c323a3562a2b1bab85d87b12faf2ef84be5b40f33adff38a62cfea39b8f6f9b6776e157a221bb522fa78f4056ef30682789745504318a948dc512694f31965b12eae7c04ea96b9aa7204ce493d37eaefe96d3d82f01a1a6046efc6156bfd5c123f9722a98d0f9af2da00198931b64f26a2444012472d4d0c1134ba372e7fd53805eb39db508c5c527661143ee48df9117757 0 6 0x140000089000004840402c3426016240000084028004 2 0x134094133004 ∧
    K [318,8,250,600] (687 :: 298 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 120 121 0x241b0dfbbe12a76000220bd5f0576e1a51f66237c5e59ae1d00f222306480fed5b6c4e9a2c79c58ab8656d02b90d04516c66f8446f79809fb587b377ae96afca5ec1bcb81e3adff85518e598673b1973cd7724844de90e9f019184a9ae2afe45d3e56b18b9d99aec3e122f1fbf50df4046dbd3d01623317c368488c1355c0a58f29a56d5b16652c423e6a8d1a994b66de26930df1e0516d2a81f774bddda351f3a8f00731fdab21f4fc9590d1e229f8d8b92f647e5533b58c3eac8e75da0be5a00c04e2e4fec25da3dc3cb03d075885f13f79eb67b7f9a92dd4a628a67b6d84e6cf086623db431ba13b7862bbf7d8f53650c2ab036623b485b120db7642d6d4c8a4aeb256 1 9 0x190000045000002781e4011110203190070089000002100a002080240f04036078 3 0x14703905100403c004 ∧
    K [8,250,600] (318 :: 687 :: 298 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 25 26 0x127bee231297ae49dd00db028414a23b04d499bdb7c88f443d963057d8283191d1b4e1cbb068b625890cad4c6d5866ff387b39dd4e9190f7787e3cbf318ba3040d2b4872770e00b123c2e208443f38d2b2cdd2d2540fccbac180f7b6f9401aadd3c51a4a5ca521e7d7fc5cc8b4be9f0988b107e186529c84bbcab6ed1f531666a146a752b2820a6c287e9ae7404066116ff22fc0c82dc7ed89175583c4f03ada0738c4afcea22afc48c8f22aa902aa611055117c0f3e6eeda655366274827a6858d763f5ee8a56de9089b7fdac68b1e0dd5 0 5 0xa00000a100000110048064806c032407e019 1 15 ∧
    K [26,250,600] (8 :: 687 :: 298 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 1000 1001 0x14d4d622d5b8787bf465a5a7ff8842310f965300fffa4054b76943321e65f35a7a280da075b6ef5f7307027e7aac50051ac54d5a637cdfabc41d70301354477a3a499b80106174443d72b8d23d0b1c958de64b553d247218accd824c93bf70a48de58936450573f0fa79b36cb34aaa620906efddb85b63efdf41701a62292453e04d6e0d8e1a0d7aa3195037c6f687339e53dae292512814c2d26efe889eaee5a6f1d29a452a29c92ca9682ae951a9792e47e4d1239336d42e960c9591279a3045ef51f7f9a79a78c6a6107ccfe8aaf3db7a0ec3180ab6a37aed9797f9e8d3644276a77cc2a035f1a1e48cf2acf3097d591ff6950ae80d54b5cb5a81c8419960806b323d999d844bb506382b6f286fad7f8fec1ddcaf8ce323a3c76273e11b4e747255776d24a3e7b605e07d34f49c9202adca541ce2c662a54db6bcd5564420f9b58fe14ce75a6198e3026afc99598f9b7c09ca7062f14016824b754302349095144e387afeaa345b3d015446f7ede80159e88c229aeadfd71b2feac38017ebc4c14f5057cfabd0ce9d4dc6dec378a362c395b9da89773dcf9fb94ce81128c94a34577a89605f752992f18ef6bbba9ce022fbf96d25778dae44f6 0 0 0 1 0x9058 ∧
    K [250,600] (26 :: 8 :: 687 :: 298 :: 348 :: 174 :: 262 :: 390 :: 304 :: 265 :: 29 :: X0) 2000 2001 0xc5fc5b1846dde1e0a342083e1f92df5bb02adeb10289109c1d91284e7f80c6dce08af0e0aed220c27e58e532c2e3353b83274a188c16d5e4ab0de1a0d4e15edfc4828188b2c5e690d6eb6718e924f210b09dcfcc98b47db9559a19fd5dc97a398e0324ce7c325467585841ce8bb3846950c1443d2b1de5850ba6f302bb1887758e06b50e1dc341d0d3f81d731a8a47094eac1d0bf79d6ad9b8bb3452287b02cd38093c96ea8910982115f6ebc4ec9756ea9cd242280903e555786d556c4b6678696063cb78f728a6928bbdedd339896c05da57444b8a01184afb7de0de39c0da8755e38fdcf70557f4a6dbf63e4bee199e39323483a7e2cddc2170e49aaa7ac4bc17d126970bfcd5f98ae980dd49721e22f9fe6e8e83be6192e413e7d792d438710af4f380e672fc2b375792859ce13518921ffe0f9f3967ff6f5e70af557dde70e807a090ccbe58a37519336029ea4ecaaad1a29a7acc8dec68e78749b920ea53fee838b112bfea49bb4bcf38612da1e01762da2134e6f259430e454a36d620fcf5d85cef797304390f39a9f125b14a3ab9d2847de310bad77485c4a7163edb7b28fe3a9ad8733003c25a60b38fd37e197535ac6b7a6a244e478a953f37ca9e3abf2ab0137f65cafa4c0f29995875fb003b709c86cbbf5c225cda08417511bbce07a4b84b0d6eb33cc8c4c1e0c8e1 0 0 0 1 69 ∧
    K [260,248,296,600] (250 :: 265 :: 29 :: X0) 3 4 0x114604ea88f51646291a4b9e6e4906b7452532a94c25c72cb33d966584fa343e0a70c30c327129e43d0c70d11459c32631c71c34c32d393f3c329f1c73870c57560c30c71c4fc30c30c34c313cf3f0ca0461431c3b70ff77dd1955c31c3bc30c31db0c70c333f0570d31e8f49181089 2 32 0x3c0d0019e84400e1420006420f0038907001c606000e441a0068a0c0034905801a682800c803e006401d003280c8019082400c84100076207003d417801b808000e240c0064205003e9020019080c00c24040061a010030900001907fc00c23fc00799fd003280a801907f000c23f600609fa003 0 0 ∧
    K [280,248,296,600] (260 :: 250 :: 265 :: 29 :: X0) 240 241 0x288ce4924cfd57af27e44f3f53c9a8184b25c5c9b238f6a577c0a240bc492e0bce255c7802f0032c2a9c4de6c0e8ed6f55251c4b8667d1268aa9c6ef6d44fc25b69c681f5f327fcc265d9cc9d4133ae79b9261cd867be997cc4c5b740fd4c381127b229707712402e2665adb777e76859059af8ea4d1794650b51ad15051711388c69a1eeac494f219680717eeaff2931dbdc26f0a19103fccb7f03341c866539e08f31d16f0eb1dd81ad943a85f5bbed06e8c2a6eaee007fe6b7088d8b9fd2763022b53b54f92f140b340fa4e555044d31a73a4a98f16e2ab923184f31402d6fd17ff5cddd58035f52c73a11ab6c331db638c57b5cfcb98214719413fa5f40f44a58cf0e4d4b1b57ff04e50ac9eb94dc467604a62b07ba508f57b275adae5771e1cdbc6f7d2c1337962ff60394ba116d737f72c012f9 1 10 0x2800a01ec005002d802836341f01a9c00001e1030068d417878380803c0803e1e0402b0f0 3 0x1c05d05b0100cb046) ∧
  (K [248,296,600] (280 :: 260 :: 250 :: 265 :: 29 :: X0) 2000 2001 0x395a99a4cd3a155aab155281b6b84a9a85a06a64e9626aa2db2604b26649cb6223a48da8acca0bf9ed428f5ad4f58af72fdc8ef1517fe19f40b56a6c0c6dfa416534770ec66f749840cf451993ae287d23c46d519e0793f1882de252eb42799a364f631441d8a200df1c07b7496bd2448fa5e8bf0f67992eb45d87bf42d3faecbfcbcd7b3bc2733bfbcc5b90e77587f0e23bd9e70eac5692c4e89697f1a3d32befc1f35cc2eceb44f17041cacdb76f68eb25d2f571344092de92ecd4cd21242c105a8d80e492c05700717e44a9f21e71bc45a7ebcec18069e08f3cff12afcb745ecbe4b85b02e501e0f0ac91049c361c371545a9fbe8abf76957221b8d7295582b5503253dd8e32d897a31936632a8581549abd4ef0415a336d567b21792ffc80807724f337dc2f3bf37404a73fd008649f78228d8f802106c6cc67a22cc4abbea0e6fb83c07cb7b623459c95c02710449b53b8aecff9450ef233864cff4c5bf76a9fa45825970d327b573ea62cff15e4bced32568cda7b95c31f3d62ecd07889ba3844adf4283b0106db21cce3100cc2a9ea95819c57c076a0620f5baa56be7c0b8d43afd87079adbba759dee03ee55037602be75947169113d7c 0 12 0x84040ab341f0e6c101051c403c15670000da040c0434a00a27010680bcd417be838081f40803efa0402b7d0 5 0x340380ce0930cd2920cc08400003d ∧
    K [170,244,294,296,600] (248 :: 250 :: 265 :: 29 :: X0) 240 241 0x209e8050e9ea1bad8f80aefc22725bc1d0ba22ddcd877f1700c509790d155a2fc338233b05fbfb4e7f01f94709cb2197caed8b8542c6e9959d48e88304d3b3ec0556e5f8cacc5f88c1a2e5d3c9fd5b4cc4c1b120e3df204cd333ae5c57f2693efa7d9ee72c9a2e8122a42633c62e26641f48a23cec2bdf103b6b78d8e2fd2f1000f1efa9cd71e84fbefbac07d27042793b698e2aa7ededd8477707cdac7e94c3b4005e8419d423656ba3eb7570aa0d9f84cdc85afa88d59b5d88810aedc0174715c2c75e89dc912467225ab5d8a3e4df1acf4806cb55293a89d2efd21b8a1d2d1cd50174a4452d315fb55566460cefda176572c0a5d31380e478befd3d87ce624f69f2a26e423ecaa4c8d1ce93a57b2861ecaf5667f44e7612b0410f4f4577a463e9bd0b31dff983eb8efe69f11fcf947ab0010833f0aab449fe1b8431cdd9afaeb8fe2fc8f69701b8aca999eaeeb6966fc3e36bce1074f6704ec3d70105539f9dde 1 10 0x1400e008d01003d301a00218000011c0000f520000789d15078288a43c144501e00a270f0 0 0 ∧
    K [244,294,296,600] (170 :: 248 :: 250 :: 265 :: 29 :: X0) 360 361 0x150b8f021ecd491db3c20f0285073471051d81c945390d271c3fd541aaa0d0ca04ea670017cce7f9f7ea8ba235283f5aa6d76cc1c3b895d56e72f1a9d396a17abf4bd19d31ef7085a634cea3e3a8ce4cc3c1c047e2f18bd71c6fe9948f2b5241f1a45bab80eb2c13f35c0faa7a4ea0a2bec06f3e83a527cb63fb96a0888e7a0d9f5afc8d14061d4977afff24976612ad014a8b4626ebdbbb3e28928e9be729a511e096fa860b5d9f31a32d84b9861795a3e19b1742314170152058d5815e2e8446a179d580778032de41f0db63f25a5dca509091f66f5857f5b45d90b540994fde97a396117187eb5a897432914e8c18086071a0a8fa63eec53252f65256281128ed250c695797143209694037c8b30bad8dc360910e70ffeb85c584d41707b1ff2669f3291418968af57a58df413c28ee68c5d0ff0f13327188a8db3c8e0c0237d90703e3ca22ee46ff7309686b80bd16aa389274cfc3f3dd192907ac04e65d772f2476abb 0 14 0x2600a025b005006b800008b000c04bc0000b8400301268080344402803381c000d400500b20000118801004a4000144500301e 8 0x350840ca0280070a30c905c0c802600107a05a071059012 ∧
    K [176,294,296,600] (244 :: 248 :: 250 :: 265 :: 29 :: X0) 120 121 0x22e38bcb8c7089133949f00bb14f397ac968f355c57f1d3474c681f729058b233f79c73f5355bf0bbaa79b5c2a3b221822befbc83848d071d93ac70e752217e2e21d081389d76c966b0f061ce922d73cd7195f64067c714f0f6811a9ae248e50f60c75a1c4232023a2210cabf3c1a65375d384dc7072743786b5f021d49687004ce6dd84ead832b9568f328232c18bf4a67068e5ab1eaffaf7bdb6958d7208c861fbb40559d0f3d3436bca9558b62fbf6e40e9a666b9fb3915c9e5212448f01cb5effec36d78dae2662cecfe3099d9b507f7787f640c5168948b6084d1703c71212a91f5e217daf5f65b424a19e527f978d33a8ca6d837f3cdb401e24075e0a620645e19dbfec444d43dfb699d35986f30559d08d60d8532294bf4dadee1849e32fdcf87aba7c55811a745c53d796277 0 17 0xd0090319022800b49b8021a4da0e0e000008a0028029000006d8000002926c00d9002015b42fc1e144d60f0d26a078693483c349a01e014ce0f0d266078 4 0x3504200702600102105a02c ∧
    K [356,294,296,600] (176 :: 244 :: 248 :: 250 :: 265 :: 29 :: X0) 180 181 0x903011ed651e0e262633b30ab0f17868a7eae936429969018fddbee6211ca2a30e7955ee281c2f2c1a6d0c022613291148dd7299a616bc71dc2ee023c49ae1aa29b605ad41be6c1226096fcf9a3a3e027bf2d05cfba3407d0d6f2f6edf441476d43ec2eadbea6a470c9f848836024df89658164a08c61a1eb5d2d4368e6469502551b4cf5484cd7700ed68a58b518263cfbc4bb90e8dab557b3ab7870198bfb43a95fe4ad35e3111358f354b519416b9fee9eedc46a670ea4922461724dac453361b4e2ce627ccaf3c34cf26087869f2384cfe1537f34b24531beadf785727dcd8c5fdce25c8e2caaaa7de65b93db9d2dbc74ce1ee803a9d03ee6dfaca31f48cb5e292250f422c11bb133ccb6033961b2b3adeb6be148f4433da1265d0fc6772066727cf5a6538ef6499e23498ac15e50f7b557f6ec49ac6521f5e414cfad94e2067cedf649b3040d008cc4332d3e9e13ce527f1a7f58261c23f430d3362eca1f3854 0 13 0x303c01c680000500afc2448000030c00000b300000538af8015857a168c2bc0b4e15d85a02ae82d00572168d0ff0b4 0 0 ∧
    K [294,296,600] (356 :: 176 :: 244 :: 248 :: 250 :: 265 :: 29 :: X0) 1000 1001 0x1ac80701ac04e92d161720a4e58c4e0e9a0439104fa3c38ec14dd84c037eccd7ef803b3d62789ce280b8317847142cbb481353e6de73430ffe6c114eb16100e949f4865b61ae35acaf29a2955a02867c60751ce456ed32bcef09b6b505bdb48bcb92e6e82d4d4e3a7fcb26f39d6199c8832c82b9246a373c5999683b402a536f79dd5b878d0da332f98c83407a408f595ae6164e0927e13edc131a5306f203e24ea8d92b4d9d020f17c5e6ad0cd7ba9e4fa9725e941cb9611190b2d48dc2b4d4abb9225d2748c5c3da4b0ea3b522ba2336f607a4c103e34d2f973862723a82ceae75c31e9c8b9e9cc186373a80409e09bad7bbf00f54ad6f3ff33081f05f62b52c0862463756c02cc99292ba47f4a00164de66906c74a9d5d60cdf3248c1b4e0f69170924f6ed7f57755cac5069504da1a18acaafad7def9889b59e4a662972ecdfb459d23b2619e02781139eb1211f4c6aeea2fcd64b366352b416371b184ad7414ee04548889fe91f077f49acbc0363d981a9e14e62e5f3f6b5dc1108f8c865891fc00921817ea8024e17e054bd2bd0fa42bc484d0dd62df99d606276a3810778c26395beb50e4c04fac493edda162750cc 1 14 0x1002e04430490690960005b402427ba002035200a07aa800828cc3e008a8008108010004608030063400c44980000ec500304f 4 0x35035118005007020059051 ∧
    K [264,8,280,12,296,600] (294 :: 248 :: 250 :: 265 :: 29 :: X0) 84 85 0x41112c4cfe2116e178cb686d7419c0e0af7b29d2aa96ff0a482af53c1dd4996375549e0bab1367461d36dbbf38330ef5fad62aca93b321c75f1bede32333b8fdd3db226cd908de57761c82106081b5028d71162257c3f3d83ec5b6a8f12fc4bc549f8a3e89fae8e35df3c38f3afe28eeab78dff15877177554f4edd5fc4ac32c2c98f19ca15db7fb4a8b6585e96f3a3a96d3530d8567f403755251e774eab0120af1e34ee671b701fc0f9b761acfe9664a7b08ebf98cf71d0a66ec67541c40c8f583b4d3f3aac40d327eb8c6a551c4ea4c5841a4a3e0e4a3d88bc624fb7de78383e56ee6e1eacf126afcc6238e31185bebcacacedd4c5b6b6e11afb3ccc6742438d0727937b65f9e2867bcb 0 16 0x200280638a900232014050b00500f00340013800000a800a03b200002118000010800004880240a84036054207a02a103cc15080fc0a8c2a3054 2 0x5b03700700f ∧
    K [8,280,12,296,600] (264 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 720 721 0x3187f2c5529b607599f72f0a88ac1d6ddf3ef22206248e7c6ca0b4da2eac74b015fbbeb54b77fe8a4532842b85c258ff4155a3f57dcbe4fc18d6c2bf541fa7adf7ef56bbf7e3f2d7acdc1129cbf01bb1caa7264f73e4543d91d9fb4693363ac4b2964c07735eec973622d2c63f6c46de76116900026cd4a06ca45dceefdcff447f7a20db4e0efaa4a410c975b3f195ea59e743874adffa6f6ef288999079781d09fd89d8a6268fb5a3983314715a5bf2c80c64ffdd992dffd8c14ed81b046c5289f40054e84767f47d299143ad154b19b8b737c37d9e461e60352d793251a04f2dea597cb135986dfea4e7d7d79ba6ca9585c614cdef51ebab5f87bfa7f4788fd7f2fde8839b3505069c0676772e294dfe6a9573dfb9fe72d8abbf6ccfb6150cb3c4e0e33829dcc5350d7e914ee0b293b1e05594af92d47e0f87d5a01ab984bcf192d7e3c40b4fdc707784b54172ec26a4e3d18c717a8a74dfa882afa8c95106e61f0bed95d80760424ac551829cce7d61c6e9fdec5b1018105ddc61b6da3aa1dc459b7394973dfb33a1dda8593bf4ac7dcc8a5a 0 23 0x6400001f800a045300500d1824803ec01403b201400fd0010079005037ac0d000500b800e08082a73000003b800004da00000e280b00d900000db0000832a00a02a40122d0201b168103d0b4081e65a0407e2d0 1 0x11601a ∧
    K [420,280,12,296,600] (8 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 240 241 0x19d5b05f7a6110fb8ab636efaf33fc0fc04485af11f4bcf68900460d060c6b025939e91481a6fd8829c0d6a7b3e077224fadcf97a2283f8d6ebe9ecb9344b8c0fd1b5d817532fc57014b385a9f95a3a214bc8036f890ce83baa92c1b21c5b8f027a59b18e71720c36acc20b50c8fe3f659952d32f4b6be9ab349a917c63b6da80787b903a54a8ada3080a510affc245b94b9d47f603d9dbe7fd1ed9763f8bdbfa83470d9171e638f9569878210701df8d4d190bc0714089211bd780ffd87a438844ded622a30347fae4e498b5a51c4a838c211012941e2d2bcde5c0709e24e8f7414bdd9570b675c3ed68463efaecbc5e977c2ec0365f88965867a72d8dcb926dc20249de172ed098cad19d1ffae1c8b42f813b3541b8ba000ee79569bfbe3e5e3b9a0b7a443b57de1bdaeb56e8f171fa2 4 7 0x5001400e401409e304e04fa802003020200ada00009e5003055 3 0x3805500704f000009 ∧
    K [280,12,296,600] (420 :: 8 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 180 181 0x179a0b440cfccdf605750dbe6d54d986f22c3553ca3a5c35bfbf552fd14ccec8a1b9a609776fd08893da24eaf765072e96e46225224dfc9f3a4fb9abf813495b07b0e6a8c0412343f3d251122ebeb9b55bb8c9e4e31da52b68a35d743c200cbef69be52d605082904589f3eca7f539c2589588ec46382272b9f97eb862d9ae1f8ba9f22c1b5c9b0a45a4ba6c9676a3cbe56db504c6675a6ff080fd3d530cf431e44fcf45b190e0bcdef9d6ceccd2f8860665be3bc9a53a1b1c1643af5bb1b8d0928357f2c1e9d4223c739b51c53390d586c8367e2312f3113ca74bc6a59c76c4ede972665435e48749121b1d9d71caa01850ee0ea44409c1f6419c91d156492ea60fd076023f15619b23910f3ed47c58eee5f6688924995616f70136de21f7c58c1cbbe 0 3 0x48028039a00003ae00000e 0 0 ∧
    K [150,164,12,296,600] (280 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 14 15 0x1dc30b18e9af8ff8c24a4f034f7a7578714de1c7270f7d830d0445d89b00a10fab4b8e41b9e55c202af1f90970928f1f30fbd1cc002c8f669889c76ec277ab9437eb01198b34bb37482eb7ded5fa526402ee8e0e7a19e98dbe2f0d2fb84d2700b5fabdeb5deed3867ad121b8c374c85973ba674e2ba580c98d67d1009fa6f6bca1727e4c870113879612b223fa53618b7aa0134b9f6077fd63742a8f0bbfc962e5ebfdb9bedb7c27820494088eeea72e5063a14c3e4ac04429fdabce2 3 9 0x2b3006900500204ac800c00f4010080800e103c80080ac4010e0a001c702d00e 0 0 ∧
    K [276,164,12,296,600] (150 :: 280 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 480 481 0x19d562a45e3fc2dc7f2c0fa0209d955d5476ffa72d1c0c57592c83d29c78d011a6563798665fb6097da351d419aa40a6f848b59a5f0df55b831219c2be8e53629c5f6ba98fb88d96e56ec3a41809f8acd838216e506292ed1a6bfe4d71acf1ad73708c4bfb60334f48c456cfcb055eb41cac5fb351a9977bd8abd471426ffac9b441b169dd68631519d5937acf25d313e25f76f3fa9ee91204e0c63e7fe754caf66455ca4e12be05a2b430dc4c51526ed213dcef386543866b856a2c0b64a149526861a7aaa6a18b76c6653a87ebb92171ec46967dfd0bbf0a1c7ef5a955c8dec97cff97652824ed56f95e2dd99fddf4365553cbd9aa190ba919815d6c1a49332c3e1679231cc232477a9f5ce6e10dd4dae1d9ae49e11c02139f37c3502568a8727b0e531a6df617b61c6fda37a90c5bdbcaafe94843bcb68a53d84164b6cd71bf05a8d67db9dbaf5637761d26f195a9e4d311e143be3d55ab51bc7a3f6b77036484f98409d7f4c918c9326647a9 1 13 0x3049007c805005c80281e400d223e609e08d3800016b8000251a00609c300008638280f01c0b4780606e3c000211e0 2 0x710d123004) ∧
  (K [356,164,12,296,600] (276 :: 150 :: 280 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 144 145 0x1af02fbf7ebdd00ac73dbf986efdcb64eea8dc949229b8b4b057fbb2f1076f6e796be5aed78253163a24c615d8eb68ee8079edf1c19c00ba7558656a3b9f9f22f025038d0eb0591b49e8e7aca16ee0c21705f04763558bf4a743879e121fe691032cb5316f2e44e9fc62f3826ce924d924c9fa0c2cb0ab1580182c5b006967fcfda30969c45fd47b4a628f733b9d63034cc417d85b24345338037336f78f2ec0b79fe299923b4344b05ca137e479a2c28b97e87865b25a8820e61dc36964febc25c08713d8ef0d9635abf5916a2b139ab52c4811b5c3ded246e1212f7295ed66fd5c9a42b38ee48f3f2dac12dc3e9ad8c5b4ab357c81e17737aa5416c8e9f8fc1d68361b18bb4864ea1921876d514ff25ec5ca3afd4e97ad5174c05b20703b1dba0d525e62c942868b845c124d20b0d534e617e6b8ae7a6d4c1fc50884 1 9 0x4005025900501d82020241c000032200600490000109c140240e05a120d0ff090 0 0 ∧
    K [683,164,12,296,600] (356 :: 276 :: 150 :: 280 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 8 9 0x9dc6a393abe825fee03389d419f7dce2d9263f2559e4870c852e1ebefb6ba2c124ffdfdfff2b59c855a9d5559206a55558b7e6b49a2466b40ad2a024374e1d2f0a2be8cc9466b4dcaf064b8f5920f6a7440773e74e5f08148f78664d78afa6970bd91db589e4a6e7a6afe55ab81a719351f87f566db257da065a9001399ba58ab2e6f11bb4a6bea633ee4a43822d4aa2e96d926a68946477ff15f281915b179aa6073993b730853ffb045 0 6 0x2c00e003200a0016801803cc26000ce0a0010702d008 0 0 ∧
    K [164,12,296,600] (683 :: 356 :: 276 :: 150 :: 280 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 360 361 0x87ce94552f9514e6ca73cf16cf169f37e8f5306b9188f8fced27cd0ba5cfb26bf4e19c10d7a4e40794947202e8005e5e8e019766e8bcedc10d980a1169bb77657943c95c9681cb57b10ab08037c426c8e2ab475c54b64e9a2133a2c794d1f2c82d24f700e16750898ca6dec9dbaf89e46e93cb839a76bdad58f0050076e7f89558268a9849865b96e73929020c2b3ce154f5c288c291e3f42e994d2b79727e8b5d360a3c6012b53150762fafc57b42a3db992a4e91afdd17d9fd68cf69cf6b6c9f76be7f85ed1ed6522b3e4a8ccf6396718aebbe49646c7d63915ceb0556db757be7069f794b7e981f5589c3bf5751bda6bc08f00e597c4340d112dc3b493e7c2c23848187c212c07b3c4adf048e49787e73598e269bb76bd4139211dcdbb1dd72f9cb5dce8cd00a305dad7f4adeeabb0503c6c07e4129901a27be3067244be 4 8 0x9005056f00a014f81940c208080b448030070a02c038e05a2d07050168 3 0x707014006900900f ∧
    K [178,6,12,296,600] (164 :: 280 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 15 16 0x13e0e0e11063817a10735217273350f390647370137375788a703313436250137a1411127df0f0fc73871579816b0f85f0f0f0f2f0f48589807163f7f0f0f0f08170e570f0f0f382708a81f0f00ff7702160f1f1f1f5f3f4f1f070f1f47172f3f50f79f27889851d720f81f0f0f0f0f0f4f0f6f5363053560f807072806011e1e1128c0f7538f00f72817080f4607063f4f0f1f0f01412e2f0f0f0f0c7f0f2f0fe1981f0f02012f1f21d7338126053406 0 5 0x80800770000041800c00465c601e32e200f 0 0 ∧
    K [6,12,296,600] (178 :: 164 :: 280 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 36 37 0x3e896e99e1f68357197a5b5d39f6d9ebb61815f9e77ed8ce4f6d82504ef6ea4829a6664443a944ab71fb47b4ff0f84e7c6dd2dfb7ec994d9241e3330f2688b1f56e424c7e18b124ba960f696380c71e01f6d577d81e2ceaa8887a5f91caf3c3cc202a3c0b897c8b4878fdfec2bd8bf41b6c8b8e34bfb11274b7dbba4778f9aa16dfe9ac230fed2c5dd171b7c5edb2eee17278c03f74265144605beaea3d57b1043258a66e0d935ba0ee0bb5c6862248e9c1df2566558e60689536e25914db375246cd94dcec18cdb0e814bccc0bad3cc3dc972ff024ee44ac8618d1 0 4 0x40401038000006800a0081006004 5 0x700d00101c11b00411a00e000004 ∧
    K [12,296,600] (6 :: 164 :: 280 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 19 20 0x6b0f8b78d0b12ecfcd9dee24284ab5821e3022808a147ef401a39b952f69093d162e3589023c3fc58d5fdf07bacfb63ed8f29817d349d575f0bb1cecf94f08c1298d19ddae8ef19f24aedfc59ea9df91c93e667be6550be3bae8cab090c712f675c9e7f848923d0c063cc023d823f4636c3156ca887f2f123a2a39a41c6f27b1780a9176f73936758394b4311224f426c1f28aa458f3336ee2d12e7c7d0258b86355e21f3939f3af4bbd4ec74a77429bec 1 1 0x1200a007 3 0x7007001001004007 ∧
    K [9,436,564,296,600] (12 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 48 49 0x296f21f1193c8db66a6d296e1155c75e9cfd4c0d77d88c249121abe26d032a517d6bb9fc3b92339000f8a62bc66c9d80c137b468401e8f7a8e909a533bb9e3f0d37924a819dba6a931ecd6185c8d9d5e1b142aed0bf015df6290d0628d3ae037190442199e01d34923446b2e5c53ffc7a924d370405e188a6b38e050c822eb19e27fc4a309f26668c37b0b50c05c9183895a7c62edf3317bb3b0270fc1c7b378523b42d023f5f2aad61f35cb14cba7bda7f084e69edc193cd38b18bc8ba177d760057bd8183ec0a8b0655fdd5c04d1000027a2735ec914d921b85c2518f6c8ad0a4ccd641271ab210a7ecfbe9c9f8dff8d0b358469 0 6 0x1213a052d00000264078023400c004c1ea0070aad030 3 0x109002108004008001 ∧
    K [436,564,296,600] (9 :: 12 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 240 241 0x1e35e0dfb1272230bbe970fddf6078d49c79c3c43a4c77c6ad87ac9f113a5bfb688ec8536b72fcd71cc6d33196728d6b7646dd9af0c06e3150d157513ae9222769ebc3bad4e4b51122405d9daaa3d28980f945fa800c4f8ccf3475e64766debe2efc6241167ed0eaf66a9829a96fda00f11cb85faa404aed5422695295777e03ec9d87fb159b512ab32ab53fe7b6e5657aab177684430bbb97ddd593b2d49b2122fc99208560f9f1fbe363ddf3ac3eeeec3f1a048598c28be455c08f911c6a8ebd3b6daa17f27b2b1ced6740c35c93ab1f5321873aa3c127261356255d241a9e573e867bba0aa1cd6ea69923e464a9b2a1fb29b20a764d8e096f31d74840de11b52c180ba23ab18d1bee27ba0d06945212b8c1cdde11597eb7c177caed3653c04546ecc739d23136e23ab26cb21f904910c5b6752cf94a0f000efd5da36e80a8784383c9c70f 0 9 0x1400500e6804809a42740c4609c05fc02802f501e80b82020241c00008cd00002f 1 0x8013 ∧
    K [564,296,600] (436 :: 12 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 29 30 0xd115269a4eb57b4293337da1b13da281ddf69e21f41ba59dbf3e3c812d9fe1435a217c0fa521d4ed31c5d172d67efab1621e0cb7e450f100903ca2e3ab5287848105e5fd0bec210ac9e7e705c4a69e6b1edcbbec5fa6497d51e0373cd6fca37fb98077c709c086174373814e022baa68e292fea8bfd53626acff42bfe3f9cf1b20a00d03eb1cb75345a459cc71a1094dea3ac90d59111615c0a896c3c18771e8bb74f85d46167caed3b5d22cf7fe2603706d5a6df19890af75e8872090e514f2dbd41deef87dab35aa3d5739924300b2abe83a0f75418948409792bb4db4e1 0 2 0x281f0010e000004 0 0 ∧
    K [296,600] (564 :: 12 :: 294 :: 248 :: 250 :: 265 :: 29 :: X0) 1000 1001 0x2190996c3fc4ff2d85f4bc50c56be9ce208f492f88ae78b8afd3707f8abd39b488885aa0b79ed3c9fafa05c6c1f657fa94e712e24f9440fe4335444a65e131b1685010b3cf80e0d0523e91d0c8493dbd1ca4b4dc79f463d1ce2f02e7264c4fe5867f940b924ba3e6be02a52c823dca0ced5194bb0a13e4fc5cf40957e7a484ef81f64bc590ff61d542c79ac221cb27792b6868fd963799afa7bb68889f7185cbf066e412b558c5a61e51b06bb0a77acd69d8ac5543d3ce8692bc78f5d6a7dbcb53132ad3f1d8da9082479921b3d5d31378e6e333426c445634d13d9041e74896e2bbf704ca543b4ef576ba3462becef8b774495bc182ca8062f091c2a05088227f2f13e4c2fea09ea74fb8bed56e6981318afbf69800940f8f96c9e9fdd816f767beb8da56bcb1870f509a7bf6fa12c728d92974cf43c75e3f6f0f2d4d68a4ff0ae6a7a610b4a40bed63052d0d9a24ce07c43d340f6e1f33b31cf640dd494df4806ea4dcb2e84b2525d22bf2b5166fbab7f186417ce41e00a3e542d0a5365639af0922fe2989092bddb1 1 7 0x25c01801ec00dc028012003d00338000041a0000035005001 3 0x10e00100d130000156 ∧
    K [284,438,434,669,600] (296 :: 250 :: 265 :: 29 :: X0) 72 73 0x6b3c48bdf8ce81f0ae2017aa60a3d041a36015f21ae9c07cd16c7d769565c050da592a338260db261f4a878cf186901052720cca0cb7419a2a3b00496c4a846432ce0c73c0493ce3cbcc565588a86984f5d8421160448a6af9c987d6bc03cb46ee6f5be5c4e83a71ff728fb0786cd41209ce58b37f44c296e267ed7889129f4f37d301b2990e59cef1ef1d4e857fac58bc94e4ac93d56f9723d15b2a9b8fe41728204cdd8e52e8cd0632e989235976c95eab901f0a497a6d55b7ca4a293bb14cd746b732a18b6eb228dd94792d3eafbca42fd8ed81a24278fd46fcc49d299a03a3aaa728d6d5724cc5baab808584faab1138f19e6776a70602c9718ca460534d3650c195c67696729ae3fa7afeea1552218f2dc4947f5 0 11 0x3804403da012051006b0028018001d001007b807600a2001005d802002b8000092c1c0006e003018 5 0xed00f0360080210010ec002000003 ∧
    K [438,434,669,600] (284 :: 296 :: 250 :: 265 :: 29 :: X0) 360 361 0x9d5f33a3289bef8d4944d5423ec22131ae97d2297cb47f85964e9518bd1df967cb54024afd1073edceebd690ab62dc5004f8e68f868aacf814248965a08eae32d2e1db7a69f16b3e2ef596e67ea87d7dec34995813c099f7d48567faafbfa8f37ef49a751e7c4cb0fbe1cbd431fb8c6ec17a0ad0ea9f3ad7f1ba32fd800126bbc1cc579cdfc3f4f5583f0a1fe0c980340218e36578477a9d1bf2a3e743ff8ac667c62c8f6ce9f069f5a5bbc229f43726e1a92516639194c5ed0a653c803ad2cf7e1ca52b4d9640615e89c1409a6fedb2982371c7fa77ee88a27ff6df3c3b608d0cb224c69698577e427a82c2c311193edc26d32b70990d8392709456bfdbc39072da41de3e3045ee63f9c0aab8d274ae59a47b664b86f920775dcb91092921654feb7d0aad3f99251763b9c86f97acf9ad06c26363ba17240afa08ee1273503ebf88c524a54b 0 14 0x402e036b80204ab8000017800405600d60a4303d05d80180047005c24780760793004045d000009b40001085016005e05d015 5 0xf10300f003202101b0ef0d80ee015) ∧
  (K [422,434,669,600] (438 :: 296 :: 250 :: 265 :: 29 :: X0) 180 181 0x722e2ba92e971d368a2e8c66e261d2207d1781bbe107b82d4efb144d047cdec0b1268e1bba6f6998df4567eca14013603b59cfbc96773ef18611de5aa1d6d417286530386c86e58542ff448b4de70c1a77527328c30caa99e69c1c5c59646070488394887eb8f54a7d591bed1641af504591a8e37d94eca6a35f2ce8c939aa4fef9a797afd38c02758c5a6c1702b1f9372b57fa4fc63f75d3d6fda4608c7d8bb5d2b5adb6e18a7284cbc16bbd380be42ce508bb567395b2b41e93d516ddffece73d69f5613f20042774f70cce615e000d8240dccb5b2191979da97bcd6ec0b9f08c03441f857a1fe1912b5732541d14bf09c3deb6d621e8c8c2c8a0a5f7807394c6a50122f4b19c4d60e46b2fb0c35f6939db8a989dd4bcbc4d4979a102aea5d0611688819c80bba92c4081ff70a3d25c11 0 37 0xd009004b80000e74004074609c05d600101da00b80dc01700128008037a802011d4058076004404b00b8008b80b03a7000010c8000041000203bb0ad010952305a1a0602d2602a16930190b4840d05a429142d2209616912440b4a12185a5009c2d2804a169401d0b4a01205a500982d28036169401c0b4e82d85a660582d38098168084d0b4 1 0xd302a ∧
    K [434,669,600] (422 :: 438 :: 296 :: 250 :: 265 :: 29 :: X0) 72 73 0x12da3122f3f8619f9667c96ed20db3d1811c8c75f1ec45297b6f7901f5c91f225cf2adeb75ee6bf5a0601fe63feffab63f0a6e3d373007448f55c118110eccc65b1abcb7202e03aff0d8cd3bb20e85e7875ba8c700265a50e6a3c67c88d935b513dc8665a852a62e66b6bad8485d4e0cc22e8f2146c4a98602e699bd54667d1420de9876f2af8696570d2db1806663014a280e16dd9d830897834aa605044cdbddd379660683c22e5840025eb20c9d19f7545cf409df67fc8f251160dd4107d054a704a4439e81b0bf6fb601d9a99b92eea2c6db666092450987fe09b12f5b9a87f2cf84b00049486b3a6efa39b58a598c18505b6 0 5 0x304e00588440014c2601044068004b005007 0 0 ∧
    K [564,384,669,600] (434 :: 296 :: 250 :: 265 :: 29 :: X0) 240 241 0x1e5782f849266637ea472b2d241bc84de6cb45909b05b790037693dd36b2f6839de4009e03346b7a2b3530b55e7b1ccf29aae80bfeefed81dc6c9da91b9ca3b0c378f95d4fc0a9d1351377d64c656cc4c7c5e7174d43e6c856cb61568cf5b92ce4e84149ae96e88e6e17eb5bbaea90c624d1284fbc26845fff3b9826e3457e528c9b4b46bbab34d5e58feac82e94d39397e63713dff7788e6167d1121d5c7390e2675cc7cc16fb3ebb36434696a815129d30d80d84f120bffbe6092b518f6c8fa0dc4a4c4ae5b2d62256ef60d6f41d7d2fda6eece48e48666a1301f49f0462c7036a75a40a6cae2653ddc2834d48d46e2974f567d5b7c75ab9925690e33269ab73194830172a7ad8107be347a9fd17da0757bce7601d7fd3ac8b67dc7c140263f49c0b08d624549c43eeaf232e1d66e493db9d63c1046f547b19f24e1a6453b812d2b06db0f 4 11 0x3804409a4014072d00500418270161000014b800a027600700468050162c01414a00d613d92ac0f0 2 0x10704a10605f ∧
    K [384,669,600] (564 :: 434 :: 296 :: 250 :: 265 :: 29 :: X0) 2000 2001 0x4e5ad0748b01c79942e4589d4243499bef0faddeadcce7c9ccc51e15e2784016e5cfefdff2cffe115ca6c2d64336732530249982afe4af5c4223a25b31db62350748946715a8449535efedcb4e7d81801ada4502690a71ab139eb473fa5a1832ceb66f798d56cb17ee5e969d44a9773461d74c71fbd5fbcd51677bf736e320fee76a47f7d7f84db25d75bb3bb666ffb820f4119f959cad2f378f2941d7d7658c4b029b934728cbd3d1f862950ac797731e9685349ea2477f84fe6892fd8a6141499b0c1b60a953941f1eb7a878c438d8dc11e91740412a99f6e205918cdb4fbd99b57acfb7299ee8bad9053fa0a1d3f87cbbf330956dfa209c92afe04d1e9bc7a0d5499e7d771b763988a084f365a449f6bdb1ffc0cc4dffdd6ea1899d4e425df8b6887ffde103ce36b7b91340c1c8c377b79ea79649d60b1dd27bef731cca7628e010d172d0b34250b4bf035eb84d1de23fa53626524c9e2f5909a5c30e39fbf482ff430d53ebad2d10bf33ff7d376bf6391f21f1fa755fc0442cb7ce3c8ec06356a902826450285c8b2156c59269f68fec6fe4e010cda1d5f1309366ae871ed5d1a5ab73c18194fb7df96b6dff176 0 8 0x9005078c00c0618800000ad0100e490001f46c01012bc00210ae00014a 5 0xf63cc0f50f703603b0000a8009204 ∧
    K [308,298,669,600] (384 :: 434 :: 296 :: 250 :: 265 :: 29 :: X0) 1000 1001 0x29e2f7be44666792b4c576064831aa61b5e4f768a822472d9bd8a7b284557b5f698e9870c9cf11b30fb77d3146a4a82965a3ba426c90ecdbd10a111ed3ef53d2ad15ea6e59508e34df3ff00946bb74dc7f0ec940f69f57f595bdd56063c1839cfa3255e4b6d4a444f082a3a655add07a1c2e6732ce39578b29686d4791f65627e060f998efb6cbd09b1d5811be18450cfefa330a61e87220c34709207cc8dca7d6264fd26d6bfaf232706a472dab9f3934c082d592764ccddf705917a558aace8ac500becc99ddaa04b585aaf62da766d4fedf395702d8b0c3a1e72e10e86e7ba4ede058a970989bf275fa4f10958df292a0d43fb49cbde6beb96e95006d482b8a7d4efe19f613ef07edeaca402f2e48fae32089264ef36fb921414403036f87e9f298900a5a9377af2231c83b060c3b8bb83c4651b3e9af6596bfcf7149281e7c7c600ce0d457867150f3dc327dfb9c0f4a72a4f0611e5c3aec8d08f67b3f4c2f6f908fb44de1f566efce22840ccad0585227a7961eb8ecae2d5c221b38042f6f82ea3e9d6c5bea2fbbd22c0a69a813734760ba65954 0 9 0x17001124801805208004367c002024e0001eb004981ac49c4fa224e07d1126f3e8 3 0xe21590e10eb0e000e ∧
    K [298,669,600] (308 :: 384 :: 434 :: 296 :: 250 :: 265 :: 29 :: X0) 2000 2001 0x530de67283a0d72835ed351ddc771b9697d33783a906ddcc9f4b7934c926d7ab9542d923c2ef5073cbbf121424d368a47937df178eaeae9b113a9e22fbc2ebdaabddc0f32a8b5b90c9d7fa8e422890f0826dd66e90dc926cbec6bf2d8c8abb7bbc7f557be7e4684c93b4caa1ffcf8bdd5a355c00301893c84cbd3e067f8575fca4a2ba755521c3f9f8ee545737edca34336b09fe10e6ffda72921ebfe35913588ddcf2209abd0924e92db25002ce55f9ceb1c7c796a7b4b95dab0c37bd83f89be6477f80856a85f692ba1647ae06550215f4c39d5d789262c511011e7775e5a39945dffe2227635847c094422c9aa440fa3a0b8557c1ee5d0670fb0e50f8fca18fe59bdc678f02d32a0fe571ffcfca93f0e019f6a0292cd555bde5d941a887ed5b118a9443ccae67a2c7c225d2b7e3d6b802ad0f72b25fe21deea41c00b73410c7f8f119d4dde989e834d42560683b972a8a6ea145d363d667a4cda3b2c949d8d01d453ab0e35c2c60058407edcdc2ff52a278a92aabb01c2abf6039d2cd3516a327ac9e3f76134ed4b093d7d7d06315c635853e944afc922641fdc7677cbd936674032c9f38a6dad424411d847d64884f61ba693 0 9 0xe011046f00087a4425c9354002178200111370001314c0241c5c0061786003113 7 0x10523810410b1032c010221a1012121000e60ff167 ∧
    K [26,669,600] (298 :: 384 :: 434 :: 296 :: 250 :: 265 :: 29 :: X0) 120 121 0xdfece9726f351c46ac202a199a5a8b8cc71a1fbeae89ec8c9e15ce330bfe62f97071e202be0866b5245d4c2e270613d93f98a051cbd82637dc350529073097e5bb207d928b0bbe2f2c09d354195a6052a16dca3c1261bb1ed24de1f647d80df307387f30d85127d54050c85b0034287f969a8b655c1ee9e5ba592dfecc509b193dcc8b90945ad4f54607c8541c37097797e774d5fcb24e2021ef735e7bb01727965dc3b03e3856168bfc6e5846071e9387d3079b25ad707d61b6dbb3c4d6072f599be77fc806c1737d9c013a07657c2e14e72a2a7ae533210c957e576e2ed223a644b81bc1cdba43e089cd77ec125e92d35e9f7116b6e9cbbb6909df6f61a865dfe851dc2d5ca4aed27ec4688e1e0a64f2217f9c5d2e8190c9ee5a01ec9c877f9a0 3 1 0xc005007 0 0 ∧
    K [669,600] (26 :: 298 :: 384 :: 434 :: 296 :: 250 :: 265 :: 29 :: X0) 84 85 0xd5dd14ae9e2e155de701eaec4d021011ebba922cddf96f3b07ff346653b7b0ed18bffa30330a27e56c9a8bc10d91960917a37ed9c3ef1bbe31a15ee52dbbe8a66f2347473b21f6af87d32d7998c9c0421d58714f26c3a679a2a5c941f907ae5152eab2bb13810baf23df5baaeef983a92c720f22645213f01123db3ef0be4a66f31fc948778db397044850c0a5357f9afc6d52c6a9ff608ce8bcca44b218d5c62abd48078ab4f75e4c4250e3c75845fc9ce7538e537878769e2ae06354dc4032e6598f0f31e7c6ea3cbe8776cb9f53e62c7cc7c375158d6d028bf9f96996fd3488b1571a22c548b95c0327824fdeb9fd29a4a66286fb6461d93edfedfb35d917c2880439c3fdaae85ea74eb46e16bcec0afee36ad5b191fda895c491e0d579a22fb41a9058b43685fcd8d3cd89 0 1 0x2001009 1 0x36006 ∧
    K [368,360,252,320,28,600] (669 :: 296 :: 250 :: 265 :: 29 :: X0) 2000 2001 0x282a4fb62af404e8f2680cf92b27eed9a632c30ae35fed37440502585743f8901f5d505da5743d8096a936bdaffdfdeb6cc7923fe177c07946e989732ec4c3d5781907f953cc2167f1cb9d2e1385da7b7461534110c39d397968eba7b36d164b5fdb908357f0cf1a48165426f565476aa5430643340894aa73f44d4d150fd8d6f299e9cf200d871f1aa8ae03415e01023446daa73e9e88d573f816d987a51ca36ee62d081172b4287db2eb02b134244e3d1e77ffb8186cf203e60db7f779d670d28654cc7190c6519cbd788644525e33578ee03177ff78dfd8fcc668ccd9f4679980d4b4cf1261932524452958bacb57293aa943bf83d5f248e71e8690a90724cd415bb5dddb67713a5b63b77ecc4f8d1067c0bef3caf061cd65acb002bebe798a1f704ef6724cae2300149bf09db4344b3b759188c9f34f4a2430969409c873ad5442da72fdd2f4036aafb1ae355fcc2193825ace4d4b2fb0b6d3c14b4781a2b3623d2eb837563b1778e65f6737dc4d74c489c9fc3139d0f15801aa85444f831395d257ebce43d815216445acae47cc9c1a3c2b41aa12b01d 3 15 0x64000632c000093805405638001914c40c1ce40003c572e9032e80003198ba02bb40f8034b0050493c04039e827df4345cefa1a2e67d0 2 0x11904903b1ee ∧
    K [332,360,252,320,28,600] (368 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 8 9 0xcc7256bea585943ff2c4054cd81a09506401506e2a68061b16d5b19b95efc4cf03422fc5bb904fabd76f208c22fb14783230f973845eb068d2e4725731d5e64aeb297ba0e23b84b418f996bc0345f2d427278cdce7cf90667ae7f0a55878a9c9ea69c63bba157d6a9c2fa164660524b79b21caf6329f007473476ad10a31cd18c9eae369b7a026471ba874d50e3e15c7abc844fd8c3e42d4e4f9d2e7969c0cc59a5e7dfbe188168d8f6d6f9a4860ef8ee91 2 12 0xc81a0017400000621fa0050af6008881080444410020c5ea01062f4008317980418bc802315e201012f0008 0 0 ∧
    K [172,360,252,320,28,600] (332 :: 368 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 24 25 0x2322276f9c97fc063734b7af9c140c69d81310a82515e8b33592ca4b71e23780d8347ccfbbd5da01ccf7e0e1bb068a33a1c5c00ed0d33b3c4ab00d1b13adbd8cea7e9144aae00779405270ea7a8be4a1e779d3e07939261b330a9086b9af45ab9205cb59325b49e8d98721738bba224d8a4e2a5f0d74f3d475b2bbfcd2481690810ac340d2653b8428fce4dea165fee314f7f2d92af80f3d0d39d16c231828f9ca5a8b685ae9b297fbee2166d2a675d39904b66785d54cfa4e5cdb1170aa824a4d98efade6d7155928297080cb4d9e98b7e900e02443db1 4 6 0x60e600c700a00638000096800000b463e031a09f018 0 0 ∧
    K [360,252,320,28,600] (172 :: 332 :: 368 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 20 21 0x1a7f12903b12fc59359bdc2f833705e3d7a78661fc41f62345bbe25770f5b4ca9b01294534df454900471d777ec4c0d021119f44a9ad05cb5cf1ccedeb3123c426d985139880661310cd244b13e244898548fdf40b4a5cdcbbdf684aabde0c262e9b6f235f3ed1c9c9d7bb52169e1be1563b6198efee87d3afccdbcd8f2388d3e8a10e538879d2653baad29b5625143143f996e48b516a1cf5c31560b67661dad08270b271cc80637e793e1e2ed04e13d5f8e969ae3fc95a533d0276e3088ab53cf75588613450876563e95773a046732f894e1fe94fc9f12e7c26c5a3a44dbaa4c1fdc33dbaee345 3 6 0x2101000da00300118038009c02800e6206013a09f014 1 0x3b004) ∧
  (K [302,252,320,28,600] (360 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 6 7 0x3fa0ea86a00eecec2cf14c98895d5a670015d475d7e2d0241c75b17e8ee18b4d49112f2a37c20639fbfec02dc6046701567f06a90db6ed872a070d2e67b9a037555e49102df81e3bf32a5a64ed9c9851e1db650292405ca0a8e60d93e205d7744ff2b40988af3772d02d9a4707fa562fe8f10fc0dcacad4de6be5fc43d12c8797f07c7760c74997bfb2 0 13 0x12000001e96e803741f401ba1f400da2dc006d16d80368b6801b45b200da2d8006d08100368b5c01b45ac00dbad5006 1 0x3a006 ∧
    K [340,252,320,28,600] (302 :: 360 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 21 22 0xa970551e441e575fa9478a69a199546ff1be6a60732d3dc33e80214383b574981974293e66ba34421eeb2793dfd3e58155a3cfd1580347af906b27e0ddd4b3a8e97eccd6275932c1ef98abe4e9037ed8fc5e780461cc81f9031ffc7644f518429c26b050157ab34c5d6cf8993f86fb9c27fc780cf685e7f8ab2523baee2743f175fedad976d67d34cc4a9763a1714c727adc3c4ed35ae57250c5c6134e52257213abddcaa04f7b7ad715ff683ec214253c4e31b1fde319639a54de0b8545867435d20b4f7ffe74039676c65137b60404e0530ed7dc7252412f05a62891f58ccfb 1 13 0x31e005d18e8028c154018101000d0808006d00000344c70009600a004e31b015d18d00ae843c057463202ba318015 2 0x12a00203a002 ∧
    K [156,252,320,28,600] (340 :: 302 :: 360 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 21 22 0x2441f2d54e3cd466b8f7de9c4e7eec8ee4a5a28488e75bd463d51953bfc3d435d21b17ece506e75a1cb5cf4c512f2737276d8489ec3c1c4101bc43e6041b31ca19b07cbbee4c4433f44a03dd1d324faf58069955bff219e8253acd57764eca30978d64387140c8cc0d4bb4df4f96824be7c0ec417da8973feacd92beda3d24cba70d5852b0657c3817d529f774be093d97513316f9ca0d1267ce2b3027dd0688c0030cff0736fa8399c39a670ea5d28f5f44afcc152 1 18 0x1c66a02ae3340154d9980ab8cc8054666202a5b30015199780ab8cb8057465a02a3040015199600a8c0fc054665602a303e015199500ae8ca405460aa02ae328015 2 0x13000112f003 ∧
    K [252,320,28,600] (156 :: 340 :: 302 :: 360 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 720 721 0x14121b966fdf24e342adfa3ca744d47bde808409d06579b491fefec7a0ee34d946af0a90cdcccc3544cd121ada6275b635027b9717b421e3791f01ca599581f1ca4f3940513f2fce67245b97c9d7b49c584a47b4b983c9e6becb22c9c18199b91cfaea7352b044ce733bd0c7dfa3c15b92e8edbe2e501b05d839723c908814d91676686cee8b36a545f47a8922ffa92befdf37c75b97a92d10efe0a7e81709c026c2b2cbc80730c3a510f5bcc07c83db24094099da400488f40051b4ccec67ae32f317b4e9e60b613efb1f8b95649ed6c68abfadd915c9632a20489c4b06b6fa11c9288d87bb2f5bbc68c64f5a4db71f8f556fe2c3d83f9101ba82272c65cf9013446d1b6d56a3cd243cc7612416eead608aa9e1d32009333f8d752eb95e83d6c23ac911bdcd0dfeac85999294d6f0859d9dca5c640a6cc7ea2cb9d9351ed5d40696b6f0024ec1327289931b28c50eaa75d9441a3d1348a5048b70d7db 1 3 0x62c1403c10100770808034 2 0x3b05903a130 ∧
    K [326,248,320,28,600] (252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 6 7 0x363bcdee69b7382d53c4c1b0eb23ddb5044712c7b7f661b0deb42967d2cba4f48643452ec6e98745f23cbad35f6dfa94dd36f6f60b22698c12526b1c2a90d9e1bcd082fb1706d8e14aab1162db2ee7bcc3df2338c231ffec100ca79ea7399744840893543aba1073bf4a71c55731aca477e75991b499de9ee7f873a5df23018f2c782e82cb84da358afbd624bc99e6219bf1ca7cd6a766a7 0 19 0x4c04000dc0000027894006d041803683d401a159200da2c8006d16380368b18019258a00d5ac4006d03b00368b0c01ac58400d10cb006d04f0037412401b420200c0ac1006 0 0 ∧
    K [248,320,28,600] (326 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 180 181 0x35d9a9c9e3eca71728ef25d71c14ff275b845b69492393209e1b6bfedfbeb83ec534559bbe16f8795ff5b97710652e5bef562677bbdc2a0b98c3767177866d874256e86d9cf01db9fbbff611f508320145dc9fa349f2abf1af0af1c4a521c070dd817acc0502b55bcb6471798ec83b796295337648ade287b34b02c299fc28838108531b59ad18967633c7e48f1a5f770c8cc29d11b405e4143f0e8db7b06fea1de5b928386746321dd6923fa1d646afd01cc92959bca72110af4dcd05eada190844acd064796ad43e0c34341a93946ba458a0318f6347af824d5f848040303620559291f0aa7f443f3a7563d4435b67d15ccfbdab086ddfb804c238767ae82ae56480fba745facf380559c462fa3b513663a096c4e75967c8a5d3295df323c4730b29a0f4bcc1aacd823ad5015cd48d62d5f372cae77f7caf4e2fbc5b6c80b2b16a1fa52 0 20 0x83d81a0c0f4098600202fa047024d000025cc00005dc5a816972d30b43c4a05a5cb482d2e13a169a1020b4d16885a38b402d3459e169a2ce0b4d16685a68b302d1c59616972ca0b4 0 0 ∧
    K [342,420,20,320,28,600] (248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 27 28 0x147f44590d7eda3dd67d074b1c893eff00aee7daa0f91ae21c756e616ec8e2604c45568ec0edf3c36461bf0ef2ea7b24690602276896b38621fb925d6b501181680ace2805451453225c10a3d13e20951f6ed2c4f86f4b813a3531666bf58a7fa5a08d9ba7ad43484f63ea1ef1c01e05a4948d410794130f8ffba0f1177e3b38a6f338531ab9ff89af5749519f54d0c9738b926f475aec5fe76b6befe9b1a2c5a61514aabca8299ff1b6b7e5d9db67f7656dc2687c0d7ce5e432834963f2bda75342afea09045af9696c4904e8f07b4474639c11d741572faa945949267b71077 4 12 0x801800bc8000029c000009202001b2c1780de8bbc06f45dc037c02b01be00f80dd8bb406dc5d8037a2eb01b 0 0 ∧
    K [432,420,20,320,28,600] (342 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 120 121 0x1899dffd4f745635a88065360baaa1943e615718c2d4f84924ab709ab28201dd1a519b412a348689f76d162a59ab1c13515954140501d057225edf2886f842542d1c144bca2361f83865f810c1dac01d8207a1a994ebaa20f618d28bdd8dd1c144b186b33633b060414454d75efdec5528c3fed364cd66e939e4dd77edaa3b381bf0ff579a6f6f97207a212d5f9d3c0454c6fe34de5b28b5dca70f99e093cd12bf6ca035f7ff627b8e64448e67110479b7d23fb51523b6ee7ce7502ed39270461d320421b00f9974caa154aee40784745d0c2202df7b23549d578c2f063dfc5a51ee8cf234da101bd9e80529efed12c5940a041edb92ef46e3b0eda1fe0bf4adac53dc6cfbd5b950da1ee2269d0810051a05b62baafe21cd3b91ae2781 4 23 0x38040010600e009300403c9000002b80000d2402a0f05818078900c83c4c0981e3d0340f13027078d19303c68c941e260ea0f13324078981203c4c0941e260380f1301d078980d83c58c8c1e1c6440f1a321078 1 20 ∧
    K [420,20,320,28,600] (432 :: 342 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 480 481 0x16716dfd114c9bc10e8c1709d7c1476ee8fd0a50a121fb19fb45bcd47d2c2619037609b27770a2ca3d6140dd59db4abfd5d23fcc4de46e45c1a78df7d8ccdd6e322e2dc3c751d4ef33b024c0ea8bfad2127fe7985b0a9eb424f5598f7d51e76dbd47878330be5b7ad3c9fc0d157cc5d8cb58fb3635e28796cb299c4d838f5bc01039530e126d5dcd1eaa5f6cef3c121cfe68ed42341569ae14e8e2a024e14a6f99c239f902f025a9e3a77211669f79a174d480282bee591b3f5f32bf7af431a8ad8aa45ec4482ad5f75fa47ea522d68a4c2c9e1063e5fd5b46b15bb639c94ddbc05b67810f5a0657049005941ed30de0b5f03fe1d0322e3891c637972695aeeb1aec2f7ac791bd2eac85d0e7cc25f919305e2ba3a763b24ff989097b1862f6405cd590e41e4dcaa0a11950b8eacce288d78a6f454c9d70067ba9489db1bdadb95a9ff9628413536af385aa4aff03bf74d37f142e6dcf2612f80820a5061c480255c42980287ceb7 1 10 0x3a002025c00100ce0140155400402780762dc20010093000009380000a92148024d000012 4 0x12c03f12b006038006000078 ∧
    K [356,346,20,320,28,600] (420 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 13 14 0x8bf3320ae30342885bd046f13da776107ed4e3fc5674e061a3d3e0f43c8c1fa7e89a729477b8bcb5cc6b780e67091925b1e13fb825c72790eaf5756b3c73ad620a1bf779c081fb0342a22d710b561a49eb76867318a5bfab8dcb1baee219b3e936b5bcd6a34ca212d995999c3e3e3b0bb35766d5709d19d0f667c9631c9357b1bf3eeb39996e4b2e5c7841235d374c0bf8c9a02896e538a83f86259a1e43111e6a3b734ce112a720136fa8d85d773ab4c4cf3620108e54a6223e 0 3 0x340f001ba000006d045007 0 0 ∧
    K [346,20,320,28,600] (356 :: 420 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 360 361 0x4509d85e0444c0c7849f476fba1b1880e6ea416690f87851821edabdd0372905fbe03dcc3045e7fb656e0f389eae6a1c88361f75f337eb1144c92b5f520832709b19f394257f9f466c1e213844f0c683d3ab01624d77b15db2c1a9a750fe4858fe4b6b0843908297fb915c14fe9daf00b8758735499a94971871388a9d8ffdd769bea879f767b2bf221f377e8bf875b3dc1da4b6d93a693ed2ccff31d6186a9259ce573d09bf13eb5418e48bf505e4b1818fff9398d712ad388a97d0d86b99317f0df60ece2e377f28010c79f82b4c6611cb864371d9f87ccb3fbe362fcb17e5e970fda3b71abc15026ba0ce01ac05e3dddde0654ff5d7ed8201fca12f12bf22df43c4199209390afd839c0527f3aa6348e01ad23c6b020f5ac39d5ee5f8743e39c181334dcf21ca480da850f89e8ede626204c55c28f39e1b5709887d94c5d3ec601699a16d317adc634dfa9b71 0 6 0x1a078041d000064a00200cb8000089c0060cb2000048 1 0x13806a ∧
    K [246,340,20,320,28,600] (346 :: 420 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 27 28 0x7134232deefddadf014e1a0d142d72b3445077af3d1d4913388eccc5b9a9b4be16e5fea84e563c9e5c3d2ba53ab7ca3a88a1f0eeffeca566ca77ecad7fa8f7e83ae8708815fb55d5623fd01d2fcb2c7ac7f49add3c50c9335bf02d37d63687da48d403e6a7ba400c1b01bd34f4ee0d282e0576a336dc4cf2cd4f38c7bc647b18e308bfd0c405f54b8f57646068bd5fecca2e4907fc01ac4a26898dd2f6bc68406ade98b40904637ae1ec31f8b7001a1eef70e12e0f59b67bc74035296582329be9825e380d90cf22ca23c9ff9801d0f11d4f5cf2e2 0 18 0x2400001ae000003340b00d8c0d406e109a036e30401b708480db842006c60b6036305a01b202600de8c0c06c60ce036306601b183280d8c16406c0096036e30201b 0 0) ∧
  (K [340,20,320,28,600] (246 :: 346 :: 420 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 19 20 0x9296d0ddb0de46171cb86a05a6b988101427cc95a67d66bf4024c1b4afe311230599cd532e83fb83ae75956f68969aabfd725a92f2c45249a3b42ab59365bb7dcd4b388c812504dc2b4ea7f03d67136466ce6de9bd6a6847eb4947b7564cf718cb8e5f74d9845bc3049ef75c7151bd02c4cda97d8d86a350b89cda18cab1f36455d178371bfa42ddf25f3e3bf2b6ab294b65ca8b7a680d558c25ea07fd0f7529ff8f7aa121acbabec9326328e7a1dbbd03e0b22ab5b14c6a40f6213a65915315916b390129c616f20a2abcc5b25000708 0 5 0x3007005900000238000017421e027a320013 0 0 ∧
    K [151,20,320,28,600] (340 :: 346 :: 420 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 2 3 0x1abc26344ce5d999d4d2e558fca3b30f95975fb2b73c55732df62f69213ab52ba539cc9272bb757b5e581fa6b68c1c348513fa5875f1f59c4d6edaceb77ea3e3a7b3a4257fce60a95e9a5db968fef7cd27b019da521b70ce7019df63c399f0e0cccea8 4 2 0x1c67c004e33d002 0 0 ∧
    K [318,20,320,28,600] (151 :: 340 :: 346 :: 420 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 9 10 0x23603a0bb39af02de1eb5bb00d6b3f298c9263787ab2f832351ce14681c5ba66458638e4b11ac81e58d35ee07f9722c67baa6307c65bbf71b93b23274828286adaaa53f184d0799783fcf0a67d9a5ca83c39e6cc2f1f82717f03cc1473782296cc8760d60f50829ae8670bbd2b69a5871a915d11225bbce0f62b45641290d6258a528d29d20b2d52fe91f0bc6fb11ea5d7ef69ac5f7a6abe723 0 1 0xe000002 0 0 ∧
    K [20,320,28,600] (318 :: 151 :: 340 :: 346 :: 420 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 8 9 0xdb0e31bef6d5aaf12a4f06c5afdc2ae387c14c5904839aaf60fab4f060519ad2b8e55da7d3281ce2a6d4ad4e0a883775727275cafd92f978ed250227c9566f53c916baf0b46db29f0dda1a7e908929ccf6b12f1fe611ce8e0fa2932c7df9aa7fc0af7d9f0ece80d154152c009340017a9caa68aacda576a335d09d608c5fbe0cbce0c673ac89d4721f47e22734 0 0 0 0 0 ∧
    K [246,2,320,28,600] (20 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 72 73 0x118d4cdaf48b9f2f192c02299d33f148433909dd3744d11806f96f1839a8481c859b8b58240889848bec29a8829f4237f42368f65e69cd420c461ad6f320dfe2c5b5053c866f59900ee81b8945166f81b76b005765cc033a28f89ecb595fa7956c93bccf896e06e89f16fd66bb664d4f9ee2c9501d771c4e6a0064b494eb353d95cf37f8ccc6d7e036e4e6454406c88e1c8b9b971eb4f81482885b780a5a1f79d67158c323867378d544b9c5d37dcd890fd23ccd594d2595ebbe5b3fed93ace117684a93284134ad7110edd19afcbf6a2e94c7fdae2f5a352392f811b979f19291aa963969e05c23aea0104c9b1e6aca7c511fe6c5c3ad35b1401f9930f34b681081c90e571f7f2cdb6bf8940f6a3de9b 0 25 0x14004004801800090014013800a02b3004001340b0240c0d412060ce0901036048842682438424121c210091c012048097d82438be812060b60903066048182d0240c1941208098091c0fc048182c8240012c12385f2090e2f8048 0 0 ∧
    K [2,320,28,600] (246 :: 20 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 240 241 0x44588c4fc0c29a5cc9c8d377cdbb4dd929be67059c18f7fd50f967acf40b22abb340ba988dc056d884e89c9a154ad6d4b9fafb6f59ecf2d82eeec164665fad06be51654379d6791a4fa70ec016b3e652ac47dcf65be914aa0a4a85247fdd1b52f38755f6f483b13204b11349085678cdaa1f18c8960cbbc0a59448af0ba2f8dbc622ba656a083202e509484ff98e51b64e5cfb5cf58bb59c3d2cab4bfac727f5ef604fe74792918077397c6413a06a1e1c0235adbfd651f69ac4516854ee2ce7f86b76ff07ff5204d8bbde5292ca39ffd54ebf38744bcb9f681d5505657650b1ee9616e7eac8d31a4d1fb87679a60ddbd03fdbc0779510622ca4bfbf74064cbf27952e4d83dd33e5888c5193ee0c820173c6d6f3d38cdd658fb29c094aafc216291aeb92fa97f0004e0e0d13e7b9c9bc33 1 6 0x2e61400f300406c70018039800c05c206c1e1c0120f0 0 0 ∧
    K [249,320,28,600] (2 :: 20 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 2 3 0x473ab2d6dc27a78273bece5a2abc56661a512ac0ca48ca4d7c3356c3294c0877754a91ff7c59ec0dc864bf6cea9f305e393bdd60cb516bc586a3c14732e707ef859c4727b15fb3bcdfb2c721092d35d4e6ab61e58736888 4 0 0 0 0 ∧
    K [320,28,600] (249 :: 2 :: 20 :: 248 :: 252 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 9 10 0x10c596010c8f300e9c0df6bbeff113f968a234a5ffb41f76f79267bfbaf3ad28a73e4f7dfaae6a0f8b0739ea2216cec0f9d832325ea572a7a53931644f17ddf5845c88f701377fbbc28e0788054a64bdf479f392f2369e46ecb33a3e51f6306bcbe3661a0700dd25a1b9266a20a5f38e369a35577e215df6e80959577a642774eb46f13a0dc7b82e6eb45f3a2285686d89af1ca68189c09135865b263d 4 1 0x1808002 0 0 ∧
    K [564,276,164,10,28,600] (320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 720 721 0x11b74d1ba4384281e920804e820a0559a3ad3731cd4a95c14e8f5b8a87936109f44861150c1dec9a21da123d53abb6331d2f8d59d799695c04622e3c1b9a93b5be54e9935b50ea2751651113bbf0a56e82be4c61c6dc57ecdd3dbcae39c0ff7c93937e0498955255f434541202d45b81cb922d887a91cdef46e66ee0e2bbb2c39518a3a8946760459a9e9eae7340b1fdcf288627d084fe9b8c193bf09d327fc90542677cbd3d1e10ed90717f785dcade081d56a8d3f80c8d4e0cc26c12f4a67b139f79921f032ac86b98c5407f1e98f27fd904d52b060dd8da7c6c6dd072e51222ce808d02a4c0a6d2c648f61e49e61e8292f703741271b8b5e51098be86120ac43aee115dcdcde38eb659b65a912d00773e34011af125c7bbb5882ebcb6eaf568158763570e72ed0a17a941993826722dc810db3b2315892c8d5c21593e0f4ba3a0c8a7fe159abe93b4b68ca4e01d5a40242b2a03958ca199b4984a1e74423eae1e965dddca694134660761a66347d23ae3db619b9feed0556e38a497b194a6afacd96ccbc8e2 0 21 0x888f00c1858043b4c4433f200a01a080814970000434801c124021c19e400003d90000988c000249c21a5a0e3102d04d8796838430b41805a5a0e30e2d0d1869680c0dcb4000425a0e10b2d0 1 0x12903d ∧
    K [276,164,10,28,600] (564 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 48 49 0x7c4e001aceb6ab537a8b665e31dc15ba244ee2da9545760ce10a3e265d01dc7cfcddeaa0e1d67303869d3d8ffe44288af2790e4edb705350eb1dc1633a2d0c815ef1bf099b9800d48c58608af6071b0d9772c23c42d5e7a63a7930169f2e649a02d1769d0ade8d6d04d833c2e7829110c044361900e100a42de0a3b2cea93c40ba33c154d016d3d8be98ff5f130f7fdad08be47d3abe14cbf89131f424ae09eaac7dacbc22dab3fc77634af78d5ca9252e62e962fb9560904728360f78555430a2585da7a47f476919adaa19af8032ee46af3c61e02037744995be45a4baf44dcc441b600c9c5b5c833871 0 16 0x34804ccc5c00b200a02ae000003008700d80410054062c002e10d030718a81814c500c1c218060e31303089890180c0dc0c00042060e10b030 1 12 ∧
    K [562,164,10,28,600] (276 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 1000 1001 0x40650c02d102995db689901209fed563833d9d83211ccd60301305f43c9a5b170617d0208e4f983a7231cb3a28f88459317e01eca095ad6eaacd3dbebd15e2aed0b5f438774018096b587f30cea0e149cafcabf0a6cdd503d97a0ef504f770dde1b6ecb42bf9ed79eb85bc9d6a8a4b89bd358369fcedeeff20f40359f31e0a2b493208e922a8a455892c670ec7ad1cf864b10d0d04398641ff001ee0a50a45ac05f716e46656d3b2d426ced9fb12a7150c9aa675ec73da33b4550e960edc99addb5fb291badc43aabc52f8dc5a2cc39934a53a80ca8daec33acb322745d518c1ccd6c5f8196bc8ed169c92738ab373f4c34aec9661b0f533a5d9a14ee424c24b0499ad8cf3ed1050fefbc2cf7ef5e04f5b176bf08e0675e11996d3aa466485bda2f6d74f81ef2828ab7f7d18e21bea37aabcdf9a36a5f6a2f78b89a3556e8dde5a2004315e62da39748455bfffcecc676c58429047ae7bb5069acde611ea336858b2345473424b51b85d6d6e0eecf274110d2980ba249d 1 10 0x280081fa505c118381a007180500a3c0b83c008080fd900287838c20fa1c60e7d0e3063e8 2 0x12700e12608b ∧
    K [164,10,28,600] (562 :: 276 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 180 181 0x7d365d09fcfafec6447db87805632be6bfe4be832ed29fb5b18dce5696aeb631b4dfebd3341003394e93ae7597e0cc3d505949d080ab34cc2ffd5af535ba5d83571795de7fdead2d628053be1bb02d4eadcde438260dc66c6a8b1cd0f429f4862d5efcbcab09f85bab6f19cd8fabf9a3ace9dddcdf28cc145ee8b92f1e7a24918858c5408ab90b331cead8aeedeff36c3569c729a97324d572b1824d65afb88c5d97687a8c54a68837a0220f641c6dfebad6c600aded03e074041747f3b87e1d0576667b531eaaa4ec44fbf993d0bff7242967b8bd9c4c3dc65fbddb1a9fd2bc1b726f8adb0304102b092a30f193463553df059c0abc9971ecbf42ae9a5c909b4ccbad506338b694d7ccf1b45553a383d5cdd6a059f2102cf45f0ab5633ac9858164fd7d2cbec36eeae43b78c4622f00ef0 0 7 0x1c0d00080068005600000e400280102020009c000018d000002 1 14) ∧
  (K [264,290,10,28,600] (164 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 7 8 0x2044c983049d10c540b192860891908244a9350618a8cd0192346853a5e70479062c5932743fbf96ebdbf0e3407b042c6276e4c6243870b87486dc826730d8cd27878f1e3c4931808ba7a71c3870eee25f0e244e70e10ddf0e1c3d9367048315b73870e1db97060860b4e0d07f1e3c78c5f43f8f1e3c19a963c38f0e0ab870e1cd1a0e1c6870f03d0f0e14f8f01fcd4a1628192 0 5 0x11005003888f803c447801e223a00f111c007 0 0 ∧
    K [290,10,28,600] (264 :: 164 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 36 37 0x104e030aa025021f77e30754035ad42155f5fcfb6d78eab97b0a5b28a00420dd0bbd6d2c6cf6b87cbb92385f0ee54f9bdb52e186a7040fde35ed7574f67b25389ade37261d88e43cdec2ab205a163be7762fc9e51ab4dc1bc8363c7e3f0478d6177121447002f86181447faab1200f6b699e8193f425315f5a9bf2516606343edeb470fd059ee6856c6386709526de2e93c453d3a8935ec21d6eed807608f479f0962be12c75e1111d092da067358ffff3bfcc6d8fb2aa5241c0936f81c9bef84b153b3b908805 3 7 0x2005c013a0000080808004888e0124447c092223c049111d024 1 5 ∧
    K [332,10,28,600] (290 :: 164 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 720 721 0x1905657dde33df084c84ce34cd880915f5bae447f546d6537e41047fafbfbc151e5b25956f0c017dbace8cdc13d2ec35b0e10d9cf66ef16dc0714a5f74dab9bf5f173697194aac81f68c8cda19b192ce51e49aa2b2fc2f37a63b745f82e7107b14f8e8a80298db6dec32ef7095b947dcace0ea2c8a37d8d66a28057b3e0c05a9fa14ca3c08c300601db71959244a31aab01ce52cfcd54de53d63b1eff3024af16c55885bcc88ee8139e3d28949e7f588a5a660ee224b8707fd0763059dda0e1151aab1b8c622674283518922784c5b966611608bc25f8f4ed240979fe71482207fdeb98f9e8c01d7bea3a80e9cd26f51de75104383e32b0130e507a2f6ef518fe78277c5f627d00065a72204c0149c0b764feafd0fb4443520bbd325273820a436fb7e3c9572150089adeddfbb42da01d40bae5106409236ed9108f6c297b3db43c8844f1e18772a73320ace5a4ebfd744d935a981abe5e93d00bf184590cc8f225a63bd770d1cada5b72cfeecda908693c8ff554c79c9b1dda7caff25 0 13 0x160000663800018820201c6400016d11001247000018ac0140ea21325a110212d08834968740dcb4221345a008382d0 2 0x10bb0681e0 ∧
    K [264,10,28,600] (332 :: 290 :: 164 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 72 73 0x8b0649a7ebc96d2337b6e873fc6ea0b475ae3ff651faeb8f76a0d33642ee73dbea10bf824840ae72fe3186fe0d970180f90fbf7e72327c27a492a0bda978c7ddd8ee42fa180a3fcf5f6a5617ab583302da095cf167051c7136e8638e2da2f51feb7eaf61b5aa06fd5330ec802ae5e5c4a897853bd777be456c662d2c3d5e64e5e1a5a673227ae4e47600401d1b6bdd12eae79f6af5bbb80375ee85bde8b820270bbb497a0fd9e4fbd8c47a7c699f4c606fe1ae2bc95778091ca6539f5f32cba282318a8d30fd7b51ace4666166c8c7c1464da1b64a064da6b628946390bab93eef7a1552d46b9b792fb3efb6097c8bffe35a009f1d52ccb1529a573ba54bcddc0ca0698ef84ac68b49b64613f638b4d7ccea669d383a2cbea0 0 4 0x9000001e8000005c00000fa014001 1 4137 ∧
    K [10,28,600] (264 :: 332 :: 290 :: 164 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 23 24 0xa815379c4d4c38f5a92071d746e716ef08e19a17431a73a6f44cc91810735994eca0c6518f0a417d4e6e7287eead58f0978558261b48f90766985dd72fdb89f8d6f00f3e4537e876d21df56993dc0d75e71fc9b26a6d1e6626a31f3f2e0b045c9947e5ccadc2c0d983003859495f23a8f7859ad0ac955f742413bb7375c6e47a5c7a91aa81358529d86180bd595546f3d4b684b06e06cedd709184e05d61d3b53a94bce6888afc5b76b39db9129eb658dad8d9816d1dd3bc64acaeeddba42ad61bff77e9d3504b05 0 3 0x3800000a208e0021068001 1 4116 ∧
    K [24,446,28,600] (10 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 36 37 0x21ef9522cae7a427ddc3314a2e0464413c9ff1a5d5aece48303567e908f0a3614654771984cb5a3ae3fa29dfdab3bf1ea42c4193758bb07c636d8a96a3fc6f263fed3a27b97723a00f3ce660b43e846e6cc9dd077612974131e0b614d7440515c7b84697cfc3e9b7773dd1bea8fef22693df3707ddd2a5ee1b240f1317a09a03ff602c8dd5b4b6de94efae68d73061d2c831348b78d5d3878493ca0c07407758be75d80d9933ea04000ec922e9b8108a2903fd3c2450cff131d6b15f34b34d100cc53baa34494ccf814413196970ed8e34da903814f664fa275f0d7e8e32081dfc8e96024c4adfbf72abf3ab2c0de82f0bc1b31d08800541abb7dd0f09005b0f5 0 7 0x3402400401fa0047034001c8028010202007cc13c0062005002 1 0x114002 ∧
    K [446,28,600] (24 :: 10 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 480 481 0xa118c15038a3f673c5fe9f36966d9274b68e0a67d8893dfb8ace43e15aa262a72131078fa92fa6b0e181e86b1cc245659c7a0ce78c37ac6b30a7e48b0dd265201ec244753f6c8ff1f24a81d96bd1baa7a74f86669122c08b08023bc37290d24688276b2020043c6d056d4a6e49193189fd6b81ef593a8643a7be69d875f5d9f30d81ea9e5b4fef2c2c1de69a0374cfc3d1740c5508493903116eb371f5db6b71cd3d1a8fa5656e5eb162c1c2157cecb0826611b45a898bb0760833605e5ba9a3451d4c895af9255474f3a1e322f5636b08d5c1af2206dbaa710585698c178adef31813432420be46ec72a2ebd960bbb15c35612eea09c94f98b1b0b839d26efb57de4b4fffb5a4d487fb77e2673d1429741ff52e8b4cf572a7fc8fadd428751f7f8bb88423f7ec694fd428217c46cfd9f2d76213a3746b92afead2751354bd2619b3e793d985b08d232135b7350e786f71f8606b2611f13c5 1 3 0x5800008f600201e08080c9 1 0x117048 ∧
    K [566,28,600] (446 :: 10 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 1000 1001 0x47cafd8d05b26fda8ae85689c2fcbea4f5b3fa0feba09c9f5bc1ef930fbd441f59c13279de3c3c03a74cf07e19b849e5be5c21fbcced2190f2b78a5a0182e8debaa582cd5c555022ae87100e00c85874971e7bb3da3480c2154fd8373cc0d8e3e5c8ba677ee5a13abde9e12aab8bf5ad21576f47ad869a940c128dc7bec197c45fe883476a1a4403dc1ea19d7d3f635d61ae7c7425e16cabbaa7f9dd1033c883ef28fd0af8fcbd3b9683cf6aca2479f773ef60fc330b0c96c986a5ee8c31dabb84925c651c455ea6684624dfb9e5a9a3c6ebef601ff70c0ca3a97860e3cd1bb2e2f30d26b5ae3d0ea626056f593e80cb9dd3fb4fdd250213dd0d9582c82c6a94359ea50f552b92e3a3ee5fa2169a7543e33a4850fa188716a780a2649331e00411c649fc915c9a178cfbf994b3df4b2310d67ac01173ca28648c7a7b9c226e64596a55b6b776c80b00daf2e2910cb44974bdd5819008d7e51a5d6d988f6af75eae2ec64921df6adb52fa222ecc079767f0fb07acebd094ec8ed91b889333142dd9c84eeabdeded0de9bd148216c3588395bcbb93eb449824da4abe620412eb183f 0 5 0x16007003e014106f00ec715c00003fa2ea3e8 0 0 ∧
    K [26,420,28,600] (566 :: 446 :: 10 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 180 181 0x318571834fbceffba0d895c4e7b6d6f4c0a8874e02e8501707f56dedc72edc5f798cf2c66d47344ea175bfac6973807ff05d4952a01dc96ea36bcaf5467f1d55ee5a88a7b5565991539615cda6e5122cadbfbcf52102ab2247a93425b489c986c3cedd37e308e8905b7d3cfdc92b2083daaaecd020e00d5381ec072a135bfcc2052666fd543001aee63b37ad7df2fe6aa7543a0103e488317012c5a2e912b796b3092d3ce1250a6ac22cc8233c3e554c22dc2d61af0bed599b0a976e7268ef2d7b034254d7721dd3f2e1b9949d084d0e2abbbe5bd4df3e1a2bf894df42f5a7224b109bb43ae7d5914db5b1aabf007492f2df293c133ada9477f4a22df714820ae49d8a9e7c41ce04fecb777d0f46cc495ff499fd88a5124c92a5eb84b8b1cba61709a26632 4 3 0x4625401fa00000fc105002 0 0 ∧
    K [420,28,600] (26 :: 566 :: 446 :: 10 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 240 241 0x2119c5abda7b6d31f90495344be933fd0bcac70214c94d0ad0a2c25ce92ac86edc4b2913f8a01d40e580b37aa3459416e4e962cce281de8cef401af37128221aced8ae3d12ecc79643f876d66d9989460b7d348d00638757a1c944cc78febf3649587b458df238b7f24959dbb0fc3507eda60aa62dc9c3df9e3f99ff60db0104f07fc210f0cb07726f8ea81533ae3e7234fe634bc9698c412bb4b0bc2d17cdb5340b5808dc6cf551b1207426780f605c2495b4bf969e198467a1bafe857ac3b04f24df3acab49c6add24e586e177ba8a677ad5bbec88f1b69cc1c4bff42d8171581eb6ae9b6890cc819de8edd8eba3fce980de83e046d1283179764608fd9296e027fa206519da2327c0b8d90beea5da0b7bc847e601742a7c23c503bc5ef3d853ab0e81e32924f1e35f24171ff1 4 7 0x32118073820a019a10705908030064202008af20c018702a007 8 0x12104803805812001c11f01411e00500d04e003034000047 ∧
    K [247,28,600] (420 :: 566 :: 446 :: 10 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 22 23 0x57430990d16f3c86d05560fc6dd3567f8ac2ace10f8eb4011533365afd23b8a297ffa32b74e13cfc4be1a3283906c6a412934dac8f5ed39ff0858969368575adaa0545ed03f75cff5136db7b81548d49fd5ea1e8a2e6e13e293f9a9d34ebd54f9f49eb5e809e96f5083b4c7a05903eb6fcc63a972ddbbd7ccf98e18bf6b8fd32effd25faca0a370ba13056bcba441080ec10e9dd40e66ce908ffce7bc649116f383518672f6f430dc33b8253da22af968e85e4ce67cd31cc6cfd297ad947bac0598ce5fadbea13db07236f9f0242ede8b5bae1540b7889c863adb374 0 1 0x1a107016 0 0 ∧
    K [28,600] (247 :: 420 :: 566 :: 446 :: 10 :: 320 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 120 121 0xd8da7d09bf4e11ebbd3e70b5efdc1d849c0cb6691c4d78157c2bdd98686c1937313a3769f7faeb78ebc88406a37dae12309efe5c8618a655e23671b0bb2ce0dff1b048030ca290ed9544a8b2141c07f017188b3649f01d1654a73c4b7e97198cbefbd01e350d271432235a9cce0276c1ca642af98796f94f727e6f991969a3acfef866aed143efc3d49724a7d98f8c3ddcb3eed05fcc07f376b75f414785884a6f25584eca64e1dd078f92c08e1744c7968c2ec2158e560cd6d56001ac7de86d46b7afdb3fedf27e25078d86c84d4eae6400a4b6bbe1ea1aa9f1c8d02718074d1a8dedaa817f02742f629660a6fc04625db89f2ae2affd1a6b5d6a110b1682281641069349699c90e8f9ed626c631b78bf03eb87313b9c64a411692c0933a250d6183190a5e499d93516673bcc1f2850585d819843c3e99eb21b4e653e514a144efd079969c61f3417f849e7addfa077b54cabea1762 0 0 0 0 0) ∧
  (K [447,327,161,3,600] (28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 120 121 0x117f0e76f6a67ea57332676902adffd4da270d5127307ef2b35b47946e02212e5ecae57b0e872fe24d19ce7b6020dfde53694a5576323e9189f9e851ed28ca51c65490708e8f8c438e6efa25e0765efc955196884026d3240118c96f3c6fce657e19b03a26b4a6c7ae8d94b331ac801e1e935ec4467e5586bfb5308771cf5db646d577ec0677c0969800a20b6c6dc2c1b96c41e079131d91cb686e8995e12c13e69dc332ee5b5eaa7b1d3d7529a95699d24d8e013895c99ac770f2ee0376bb09436cdaac5867c04e0064ad494c649e9c7a3681cc7e41354a52bf46049f88a9f68da7472aab9fdf2215d3338b5ade97d153206e766faef822de15ef04f298fd26241819eca03524f94e3e74300e4ad0395d6b80c25d21114847a64d5c8f6ccc5ab7fd8 0 11 0x1c0080227002024000200e5c0000b1a004048900001442f701cc4020143200402870060241871078 2 0x4100e02600e ∧
    K [327,161,3,600] (447 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 32 33 0x36dc51c9023cbd9021746862e66ece3eb45331a136843fb17778ad61e863608527ed57f23da5bed502ae17d36db1647739143e18ff0fc71cc089c020bb53ac2d50fee72aee751802e88a3e765613a1d14185e9cc7ef33a20ea0491c6a352f9d1ae2f8f7672c4c4f47078807a3e2846a1b10a2834ae2b84b9863e641baf6b5e4a3d4577bf35beecc9777ba000dece317e3adf0e120f816cb1306f1ff207f6fe78b91401928b7cbd2198353b0f50dd08eda8751298668129104f1706d72291dbc9d47b10cb55dd34a9a924da447e7a869f2639fa8e2316aa7b034dc036fdd073bab824778a43 1 4 0x340080292000015900200a1871020 0 0 ∧
    K [433,161,3,600] (327 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 23 24 0x354fe9b016fa4ed043bcf3964ed7bf4724eb838c8bda392799972b1b43eee485e0e2641ecf66fc604a851fe473ef5c8ffa97c53e799f8d118222e168322500a452b57729bfd724345684ccb4fffabe5439b9f865294c8147757572abd20772971b38633beb870ad61ebbf6415c693d6dfeca58fe2f0e48f156b3d538730554791b2cadae6c886f226cc85e8f8a32ae825d6d1dbc14d3d75e1f0f9ca45f4120e9a81a1df288bbfa8e6b7ac6eb59756fe937020f3a45bf8365db003cd8751d985b4c7e6a469786cf48f52951c0e0c 0 6 0x10e4008700200824000036201002570120061ab0017 0 0 ∧
    K [161,3,600] (433 :: 327 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 16 17 0x9ceb965982713e3d8a1f54b40212fb574165e92f388a53836cf77bd76d6de1b533f633fdb805bed17792faf1c102797c8334335b56fb2bcd543b2f3d923fd058a7ad94710c81036d780a84eed80d0325653c03704eb8871caa6048accf6901e21577f4dd7e0f3f0a1cbc68768e312e22dc28bfaa477070ff1331f929adcc3b59cd2550cd23639ac0ab53aaa069287d5ca762f28fb521 4 1 0x4800002 0 0 ∧
    K [179,3,600] (161 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 144 145 0x5c15452e0bab239379850a0a6d840a16b574c02ca296ebf799f9208f2059b8b391ccf1c0d71faba5093d120b987881e583c68d270737782e5c0f994bc31a23abe95aa88aae0587f8cd2abf997c48ec31f431cd4d75f55e3469000d6fbd1556f81c61c7211b7d144af4c1da83eaf1eb75cb221f3992742bd0ec45f686727610b916bd76dde5adebfb8b7f5020e4cf4d0ca60caef371e9013f689a71c4da8a109d0143e8a4345fe57a58027380e0a92269eb77db59ad694fed49649008a1e55c5f6052522095cf1042e47f1d87e7570eafd5f0503d03a48a57b650a802280dfab7692396720030fda756dd3d8e38dcec50b5f4a25ef4f9ac9cbeef7d148ce01338eb0e933dd5f76c8adf24417f16596b8b44d56d3 3 5 0x188040012400000ae00000890060027806059 6 0x1c02e06503a111052064026001042004017 ∧
    K [151,11,3,600] (179 :: 161 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 36 37 0x401ff355ec644643afc5bfb7bacdf8a91ef27eaf12e1d209bbb0fe9984051a800a9484695b461de8884f3585c2cc8d0e81aa6a10c64b5df883128d10dba545274e2d589a6ecc1053775f173dbcbf024431675fe27a3d55427148170b3b48b77d7094f2cc1480c0f8791cc6108bf4597570f57e1ec9e31b7c348208440e60cd1db796af792803051175ff7b0abd654e93829141301642027353bc41e78d156d70c00dc6c2e2058e25972c4e5007b20904b07d46ce61e39f4c9e1f6e2f0f9fb155b2d1c494b6464e8d22a490787663ba3fd58f9614934d9afe0d9cd2134f4030df6dca51700696e9ee2cc26c3d57560831a265379bf44edd9149c422b30543426bb52ecf421fb7743cef186 0 8 0x9c0180152050006700000348070042400004c6224090b114048588b024 0 0 ∧
    K [11,3,600] (151 :: 179 :: 161 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 480 481 0x20b8ab877ec9e2706f58e9bfe18a8122822233428f1f1b3621bae33c9d8d65b30baa3ce3551546e0de248ff314a77cc8bae82a05b82c77dcf9c454129bfda06b3b5620841a0963b9e8470cc82e6346746ce4b44503e6aa235ee1e19d56b99f67871bbca599986a0eca1582f470b366430f3ced0a288e310673f83c9f0ffa59fe4a55f1b75f339f54b4852006b0df1a3770f57f77ed6653f1e615c8c042d92e014036884f1b5cae4afe1d4e3bcb0e49a50e76cca668b38edefd0522d6a358c64145f3892c7bb1599f379b1f7b72e1d9966eb71d5bf18fc8a4671d583693466ce7703331e028f70f861133cffc77ff6eaddd1cdf6e4438c46238c97fa77cf81e92201e0868c7160ae3a41bdf259ffe7d5a651f646d0dacdd57aec63fbd716d87444eab47c0c6cf98b3590f1519f0c784f243aaa8ebc99545577c4e863176c6de984edf8b61842fafb3d37783622146372b93ab42ae 1 2 0x11e00f6680100f 0 0 ∧
    K [3,600] (11 :: 179 :: 161 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 2000 2001 0x2e292447116c1e7fe900df13851853760f5981f135bc8313186778cabeb94c0f95abc5012a33655cb1d8afff1c4cd05efe42af55fcbe28e5e807c1a90430750150453ceae596d481a69a43750c886ee7a0ec2237d5185badab3a53d71d0eec28e6edb25a4ebdb0c59c59d880cab529c5a15de7010a01357fd596911b9036eb15720caf301c1bac3cef4e899550890879199e7745152f89d9f5af145c79f57beb02753bf4b384aeace17f0ab337490872b4e155d89a262bae49c2b97138b1fb0466e92d0076ce31d729d4502eb5026e39e68982ba75ef7fb3f2a11e601fdebb72c841f003ffddbb2d80ffbb610a3cf54c18f92151bf09437071878c0afa87b33524843a141a2b666425269b7c727a30ab28661f522296c1de9a705a1fd2d99ef938a5c4fb9727c50171e0281a8dc4d0b713b152210887e51714395e937bba07cc8e237a5092d1c0d259bdf94404d574bacf247732edeb8dbee25360b37508072efe26984a9d4bf4bb6f53b0859678af0aa89964a98d28f5747cbe54f30b87c18aee1dafccfeaa3a0172c12db1c0cffa53fc6242fac3880a7d3fa3a53555cbc897a968824caab37e0f73900732b7d2532ff70b510fe6c08a8b47624d9d7248dcb9869ec6d4dec2db3bcdf2c08c8ec 1 3 0x611831f91ee19208060b7 0 0 ∧
    K [8,282,436,600] (3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 720 721 0x4e1ea14ea1686e5159e0b40eb32183292764a7a5f832d5ea4f3f4826917e045ea3d22de76ac01a815d4ed10826d1b3227c957d7ba33c23e0b667c4e8f098bd25902b28efbc9b72a25df1b8b2149c6e506c8c32472c90451ff16c3f11f81ca483088c646ced79a70529edb50154a24dfcd08bd722ceb74d03342294d58747b9f33e5308715079df398db19351fa24f9043f0eecbc0bcbe8875b196aa6ce1c25bb026793ed3b2f1514c0b443f49b185fa95f0fb324954ce55f5535b51482a04fee89c8a1a8c3e77709d746441cf7f7e4d9d820b6d867d61efa5e85cc4b61e01a56e874cfdd63b58027f9574ee78499b8f9909e7dfdb12c2f3de2049edbd147f5c0baf5aa719390a91ddb643921abaecc058c753ab58f32bbf9b145c0c78024598806f618f509e402821327023e84698e16b5b3dfa05e51d1d89c05f8117097302dfb42fcea82eeb4517e87c0f7 3 11 0x2e28005f800a2bb0808275006c02d7800417801ec0b4007a05a980202408004178806c5a0407e2d0 6 0x80d801102912807a02214a00d0a10000cd ∧
    K [282,436,600] (8 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 13 14 0x8232fc6b2c6932dadf2a760328f045850e61697e1fd70f0d317bfc824f900732b82291bf2fe1b4a5394b0cf823abad4ea8866be582dc3b257071dd5530db90d1c106701eb5aaf2911d576fc9c2553ed19a3e9e53a8fcb5026ac9af990ca0b02275bed7b1abab6dbc646bcadde6318a8f54778bca61d023628d8228a317ca16d9289a98c600893bd509e9d484b2e29a945c3d93725f069f37572dd71c6c095fe7988a9f6e1ae12b848bbfb96c2553b0a18321 3 4 0x5c50002c202001f8050010e000001 2 0x1100a022002 ∧
    K [687,436,600] (282 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 360 361 0x258808e07a9caeb8c37d9d030981df7b5806a02df7e8cdef22eac46cbb2f130f631f2a2cf8770be9c57df01c4d85789a452adcb32b50bb41951b64982ef867e0d377bb063a67c05f2feed67931cc04bd535f530a94724323c0b48124a9a2cc1446235322f40a61c1009a3ea2d1a4f210c294dfc57f35d79f226f3f6a1bcace756fe8106cff5705aed5f5a227d7494b17480195bc8af7a551b7d6ba80a7a38bbbdcc3b3a219d3f08b6f18dc5dc4aee5a118257c4df312ebbd5863ffdacef673937d2f4544392d24d855da645cb39b179c62b016f90ac53b01097f2004cdc7a7443e7e423d7ccdb9dc19ffda736b292ad63cb78d14581223a063de8eebe1beb81cf7a15f2eb1b67eeeb1197d2c05165a249990c65724b8d67143653f4f52b9ddeb177e03bd9a9ba3426dcb33845d20145632a94e451cc8e61765bae537f5f076cfabb0a5f137be7bcedcff2ed6ae8984c230a9dff7c52989f9582cbe597925309bb27861df10 0 8 0xf00081008004134206003b20000540835848d4c305a2a6162d1b01e168 0 0 ∧
    K [438,164,436,600] (687 :: 282 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 96 97 0x15d3761dcd5e009b8ebf96547c28da28f7eca6dc9e0a0ed59e441df2734a226e7b95415f69830e1f6fea239c73ee080cc7022d41e486d5995a9671550396841d46ad6a1034bed8fcc1b1fcee64f9ab480d5584e161db41c9b64bd526166624a731a222abcf56880e89069adc6e29fa7f37b59d62a508fb19ce9db918272c7918d133e501ff8fc454886777648d8e55d84615008466432671d24d57940f55fe8339b77aad15989b8ed02ff029706e79c2d14c66ebce8aebe4d07b48b2897e944992050f012721fa15fc3f49ea5f7d77e95ed468650424d0c01b4f25e27a69b1649123b89dbea061ecc687a289084c3436af3c015ae6b561e4c41c1f83bd 0 6 0x2e058008d009003c805001500100078076022080800d 2 0x8003011001) ∧
  (K [164,436,600] (438 :: 687 :: 282 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 23 24 0x409158b468cccb7191f66da77c3348ee7a425d06305a08fb87de84e0966909a9ace0a901c6197dbc57890769d370843fee1b6e25534cd32ddfdde392683ee46bdb71c1a4e1f835e1fcf97ef6ab2b2ceb367836307a8ade6363e3d272a466aded12a236213d8841c9ae71f309aa14665502ee6472dcaddf715203f58201060f7f3fb0d4be02a223bb16c6a3e3784c35a34e07f52672023e8ba8d2553f30bf5e793d96e6f1688ce136f707b224678a9016d4f2ab08eec3c6c0a9c91ffb169328ee2d6cccd28bce76352d3a61a04 0 3 0x4ccdc00e612c007980b003 3 0x8003011003000007 ∧
    K [260,434,436,600] (164 :: 687 :: 282 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 72 73 0x2f5d83f4ed458e5f04eea6e10780bc32fb237ad5e6c8bc16789462ee4243220d0df15a2b367e2ef235b67935279021dfaebda0e782a855ceaa0d3ae61203f6498c8ff7d21dc3d65dbfc17526a897f04ae2d7139594683a1b2c304ec5d158ef6c6d3bb878037d512152327e86f4e131b3dbab725079c13bc8bae735546fec010d7b5e6c77ea91458182070f8d872bc7017667724c498070780766577c70e976ae0c8ca6f856fa2a47e7738e3632cca481e6417b761f9e67ddabca48be2bde8ff00a64588a77cb75dbe22e36004974436d0a870d788da91826559fb583aabed5692d94a252b53dae2174b7273574fcde449ff5fec8c05d08e9a1b1c5f9 1 3 0x700a0038400201db34b006 7 0x802913d01001100902200502100e06900d000033 ∧
    K [434,436,600] (260 :: 164 :: 687 :: 282 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 2000 2001 0x5631bb15a1a8ec0729abcedaff61c5a9f17e82e640d8459d8e1fa7f1f55cb15eb75ed593bf483dd87b7a30d8f0d0c20bd33c39ac2b8d6eb956b20c10785fdc89104ae9f34674b3482c841c093cb04a67f89cc6a5759fe234f5a8983a998a6634a0e55f501011c9d34cdf1881716d8d404f80e703763bb3a96d42b78232e49e02f84777abe0195ac31f52afb86cd4fd9af8e1482cee203297331290553f850393b356508ee877e8d7898cb26e557ba4ac8b0879b148e5a41443d7ced4808e19874e480c9b2b7246bb0fd7156f45675d34702ce5abf6665cff44a91bde8c83e297860aab987e8e0b29d214460304ea888cbc5289659a2b49c19c6c5e5a8683084b3ee6a8c172050f5f9631fbcba7617f4948b3299376ec329319140c24117c229fcbce05385269a0c6c62fb315744534db2c576233229a7600210d720290029338c7ecc8117735b0a2bafa08a0095ca0496be036e8d5677c3829fadaac3bad888f567ab799127a2f771f8ba45f109fed7c7b75ecb74dc81cd2a5df2852614715772e143dc73cbed20dcbed22b3e84a1f8e90773d86a40ad28287f482153ac531f7c5beb1ae8b83f 0 5 0x5846122e01d8200202044380502109006040 6 0x82b913e0ca0111100211100691f0000315 ∧
    K [24,436,600] (434 :: 164 :: 687 :: 282 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 360 361 0x58fdd76ed7f4ac5bf500b6c6810453a36fe6ee04c4e473ed18ca9073cb09bd1ca1925862e76fbab394be1b7d56a98306f932a5d1149c7b488dc28de3605a41831cff673077fa23dc4d76c9fc2363564cb91cf7ec38306022abd1b0b8ebad50dfe045c018518ad9cbd1938528dee5ac80d8be862884486c815516d65a17b294c0c953ad5db5ca17187f69046c6285da506c0a6d8c83afc699d40372415aaba2c05250cce60f4537d91363b2a1a0816302e5f4bc847f9b43cc1eb190fc89a614c6618ccab52b5a2e65a422c3fc300bce93d73a8615e18fd2c8de3b937b4acf7d9e1e90f83d5d346a49801926cc5a33a829fa01ae24c3d958d4192cb7a43f3c4e4c889958c29090cedc5693ca165245befc9a0039dec4cd61610e3521d2ea6b969a774f918d092a4b34b935f48fa85813007e9af7212810065151b6c1f9de1ecc815549b5a9ce2ada38db80cd1e95876ebb4eee2826fbf073e7d5915a8833b84b55f2d154c9a222788cff862c3 0 4 0xb405802cc04003d40020262001013 5 0x80bb0220ad0010a700401300c05c ∧
    K [436,600] (24 :: 434 :: 164 :: 687 :: 282 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 60 61 0x2aea3fd1de008148190eb0c02aee9e44e720656bf945f0ab52e2860e89db89f0ef37a06b4e1e7aa79c3101238ab9ad8e2d8e57cb81968f43adad235bebe54fb9bcbaffd59c5d8ac794dc5558c8e878b65ecf35752f6dd14da62dd54b41bc3550478cb5a3b58dc695f26fc3af884f58c7693202df8cb988cd9c09c1d5930bae359d1d8dd64382d4ce512dd5d3c2a154250ae5acb7afa13b68d5a9152872d753b43168d99746ee29c8eb7899f77afe00be34593ead8586d0c7de441f558d984c03e057a3e97ea4a878ffaa8e85d225926ec5d00e760b3c16bb2b90a4f5fbdf760eda1f42318c6aa874e58e62e23ca4c0afb26eb458096272ed066cc37dd44e540fa30935afdaf997287e1616a5315f90bbde5885c66fae1a8c78371573f8cd3c41f058fa63ce2658899 0 0 0 4 0x801000c00f024001003018 ∧
    K [20,167,600] (436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 720 721 0x50d43eec448253364b1cb7af9dc30dafa7ed19af03117640b30bd174c463e4ae1b083c6e538792497661f36b5345547cf15b86d2c19e0954b7296152c49229b79259f3b4bb628516498bab798016f21bfaee0ae805b5aa985aae00dfd970316e885eee517bc26aa584a5551555a297deb377530e80ee6704427bb8c705ef1b876cc1f91f80d83f15813d4df880c051506fd97e7df39a26a5af648c46d2eecac36e1f0ec319978547950293baa88979d6756a98b97c5525f1b4b357416c3ce4b06ef9573739cdcdfe765e429e0647e950edc3dc706b3af48b5c087fe21e5c8aa11cd140dede6564e006b36a76ad8ce4583e6c087a144d7c6fc2a2bb209fa8ed942051f854504e10525cf6bbd4b87dfbf19234421541868ed74fa8db041b485755472b967938853e38d6a359025f5ff3af793bd468d1e1fe986229542216b01 4 4 0x507b822d8c24514100c070a062153 0 0 ∧
    K [167,600] (20 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 19 20 0xfefbff2f5e26404ca4a0af3fb468734b7789f5aa4df2e2f40a934e1be96c2df8567c8afe00e142b1c0080f0c44db20b02fa948a46aa88c34e7288321ca7cb5d53ed87969aa6fba28cbc8b50746f7a9f527ba341166061ff47c01f932f6f4ea5ec51fdfc386125b803f3504b60a84af8f38a8fe2f748529f9ae4df8cd9178d28c316b6507859c13e65eb8314709c43410c88599ad2f0a1287017a95263560a8ab283072424a79fcc61f2cd9405f1d0287a0bdb18ed16650abfeeeaf1b08fc35630689b34ab434fb99140b58e18ac97 1 1 0x100b003 2 0x11d00311c001 ∧
    K [242,277,600] (167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 4000 4001 0x1245499bbd313b6d7544f7866580f061ae06d286ee89fd4b4740a368bef9ac6a7a1f8674a2d38048b63069baf77911f108674fc9f6c520f880d2861d676200dbf15feedc9d6db60fb44eb93ffd5b4b461c2815ae5c10f56392db75c82960a4f3685473999cb294b6ca396b1143d36097ba366277f4194610ed99dc2a9427b95a014f81167c6afb3fbe8f7b866cf7b1b09284ecf99c925bc59cfedcab5345bc8336bd56d48b5e09230ec631a145da62cc5da19bd483bd7ccc22ce54d2a9885da542620488fb0de514920337a47c1d79b7af5e3be7abea2fab508b8d91de3b287e48ca70d2ce5fdc9bbcb1ab5e7dd09423d2e67ffe1ee6718696d998be7e32bd82b4b7c58782e7249037699f78e37243a98fe1a3f11744abcb8cf339c65d9b1fa9e8aceb8b30a4a26866ed4da6a539492095f179a345d20b1fe4438beac34649a65f069a5513e93ac3724c0e972673e6a883757af540258896b0e7aa7b9de49b7dcfc02704988aed3ebda671779bc0713c35bd68dd331bf05b52f3a838c512c0ad2b94100c8fb74a4c61651061b7fd0a950b0a08165091e4657a75f8043661982363a5fdd9e750e8f9b0e8a7 0 8 0xd4679259a04d02b705800448613b2f0149268e00cf5a711a3b5004afa0 5 0x4321c06b9f114240d1411a306a275 ∧
    K [277,600] (242 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 2000 2001 0xa8b117e7c8ae1bd2073d26ee7835ef5c8854792f3a9a506947ddf2513c960310b9211d8bbf23c7141d6077e6b1ffb31039412fdb46f31ebe135914f5cd29c1772238daf6584e89e857ebef9ee14ad7819d66dc1cafa6ec817d146515c85f02efd3e3eb8a7bc2359af98439ff665d3160c4038b9401afc9133a5ffab203d96428fbc5cde717ef2b66b4dfb22ea6429132d31f778a0160d46ab5fe17a9b5977a2f8fdb3bc9d711cbe0dfa43983c4efad932a41da4bf8911861a6f2534df807e20ef5d59fa172f38e074469580f9100df4a4591cacf06c8d10b47219ed1e628611a75cefb987f81cc8003b30c6ab6b212f00a491eb4de9ff66feed425204760ad5e830c6cd1912087e176a812f68e0aeb8e914b8599c5ae52ae683067b162002433722443170c081f42ecea154b1900cadab576bb8b55cf3644df52384f6d8943de6b7948b9d340777ed7c7b1fa18da2336c7d9b814473e7aecac8983d605d0360c05873d40116af883e39b56edc441694798af88dabfee3f942b8ff4f4dfbc0b4b48290685f2432fea03176dbb4b519c522829c54458793d1f1d4e6ed16deebc2a8bebd40fb96a42ca944f 0 5 0x70020cac402085f80a4efc70064a3004a7d0 4 0x14311606b3a706a0df003725 ∧
    K [442,561,600] (277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 5 6 0x7b73a6052ba13c1a02f70d2294cea85d84a3c824ac132db27abe561cf4145c81c4e6b41c418ca212680bc293dad3d249cdad3d472a6b3bde7b84201af0d5cb0becf9ba4753b93b364af96e171b58b4ecc2aab9e130760791a52c4ff16d0f1b93459d43dbd7fab 4 3 0x58d3000b01b800b80dd005 2 0x13f005003004 ∧
    K [447,561,600] (442 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 60 61 0x4934656e4c86692e2c8e85132bbc8cf76370d0e6653aeb63f186fecf9f456f99eed8264666d066df95b9b2a6402cd4fcd6194d2b28cdc13850ea74e014d8f7d34b1905d62aae43b654f3c9a28c6a200e6911206ca0efd6ea61ac902daad27f8effaf33deb4f7b76ccfc31940bc99a95e9d3e2b96e2416fb6dbf621d1cbdbb0c3e023681d9c0d589709c44c59f653283e56e65391f44d7e14eaa6f2d6e294bd2add6fc962596099bd7a32a4f77bf081b780f2e3cf8163a146bb2e17f202c223612553044b5fe042948e1e39512f78c06b064ae222b26a1283dcc85bb15053042eba9020caad9794d279cd5efd8c24882fa9666206e32ec42f6e30491963019aabb3418c1239a8d552effcb4a3d1589f7 0 2 0x170000044861001 1 4121 ∧
    K [561,600] (447 :: 442 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 9 10 0xae63892e7111507d59a573a18ad051f1e6b98e753653a1c8c514cc47130124b88e9e3b4e37b65406184191187c260647fe6277cd81b470eda8c32dfc2ba74c9daa875196d78ec6fc1ff5ba1af6973d4e88546e56d1d8477a257f4d5cbd6574d80af6fa4470b9bf03b5b643dcae47d2da01a5f619b4f5beca17083d13610b764fc4352f4bf5de418583bb6ccabae6215417016ff3fdd88724a3357c666d4423c6a55ef06495c6755133a20da93fa190166de20eaf9a582 0 1 0xb51001 1 4097) ∧
  (K [248,12,262,600] (561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 720 721 0xbbfd051c2fa1645adca93a5e4dd8e99451f8debbba43f4ea74feae26ec292b1b7253e5a0217f7c8865f537ae41d973f8df480c4debe2cd03f207f371e0ecb3a8a8a922d34e6b2b7e8da4ebe59c197f621d6475a9744e4391427c3f86724bfc4f9edc995ab88a9ef0dfc1890913f94096f1964252f9f0e22944538838537cbdf53f5b5e56d03d3279e3a11fc2caa4e0635eb4a913877de4f2c7446551c30d115c837ff46e132f734d47871add56133eae21e74fbc1195efe97ac3197df922368623c674f6664cfad08e6dcc1e07378ea4aa6852366aeebc90494041191f3dc888c198c144f7cbc786ce87cf9b6ad9dcf8c8491e0fde0c0e2180393f4dfa91a3c226ed0564b13ccdf2c02058511eab6347d3399f59fc6facdfad3ffd4ac10662d39d02744b8ca0dfb2d073650fd0ea3b90eedd861fd4a41b3b2dfad5f8300b479761cde2963c02b70ba733066c8665467ba2842a6fd4797a68671d01305e5f6c13c79d188a624def9137b603976995fd72ed9d0859872f2745bd75106b681ae36b646bc1 4 6 0x2701e05fd03d032201d8158202009660000652000149 1 0x6e03f ∧
    K [12,262,600] (248 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 13 14 0x1141df848dee610d4b2f9e80765fc8d143cc99d8396da92c88efcff5644e5e688dac9ed34d0d0142a9a2c537a93381a0e32ce04e9d59a5aa7cf48e1f97a264a8167c2b97eabb5a0313635f7028f5a19252121320bd4494f1a52c196cb0119878e649160d0fd124722f02124bd1ece9da2fcb58d0e30910f9f02c8eda5ebd346a0d2e4ec776af030f7278f8e189439ebe6e3d524378bdc79bae5d4a7cb64460af4baa3a1137e1e87157b9607613acddb 4 1 0x12000006 0 0 ∧
    K [356,262,600] (12 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 180 181 0x11e0ffd2f8d949ea54c6e569170d12027f74b5d7f99dfd1c29a1f4e77b90980f5daa430b1b28e6c053e73fde857f20edcdca53076e10610fbb55a79d022646afcc443b95af25968162e181bf9bc653fbfb76408fbdc652afbfe2e976a3e5602950d1568e382e0525eb80d23ae0c0de447a950ea5a8d997b93f6632f55266ac7553298e0159450975ca1d02c8b9580453e0fff072e3192ba9c8797d4134933d90abd9d2d30e53489a68ccbc78dadb4765d4607fc541c01c99bba84a1a4d4f57dd82d9bb0a050cdca037bcf089bdc6e043819bcd7b47f8843ce5a67d74b7211bf9c648680809861ccf3eb1de27672a3c36a17fbd70d398940c686e3b1b3f2891e72514e96c0b7af1069689c1d37519e8b04c3aae10a18cd9fdce2fcd361f9 4 4 0x900180c900a0042601201348a0003 3 0x6e00706c00906d013 ∧
    K [262,600] (356 :: 12 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 96 97 0x1ba2462bd6f4043688e3bde574ac8008eb1041794ee7403c2fb547c7fb6837744add83b200417e417cb1ffc02c73a6d7745eb6445951ac0f50ea2145df3eb49eada45c3c8c38f3d1d3ec1cc0e549d89c7527af1db46d3d2eef959e993a432c6eee1e1eca60bc1bd542ce7d876d62dafae8502df932b24058a132afe931140193eac646491f56e55eed5b9fac8f8af2cd5b3709e0377999432c8d6c139fc3a09e9ab650f3d8e50e34e9830ec19f3b0b54d094318036e516a08addb4d77046721e6d7405f1a6a50b0c77d6b0f41658dceb80b4cf27dd6397bb1019882b4c6c76f1abfc4e05ee5781a5b607c3ac413700316d860ec298a992f52856ce624204c0487ebdf43bdfeb85f80944612f2c43 0 2 0x2b0100260806011 6 0x6d00e14600606c011001005003040000005 ∧
    K [293,165,11,600] (262 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 17 18 0x2ad8a9ef990c09c91ce4d8623784c787e7e0c21bed632b5b079e7b4d350d7a3304a25fd1c5ca7097df82c94216e651d892642c185624117fa34c75ab0d639c6858fa7aae90900fa606bad62e7f6e997d352215f503852178f5a847ddb55557293c3a88c7b2c2a7ff5fecb58c735efc9ef38d4e61dd757871b93a73f0391da3c8dcd8693b81daf8f3b21f569cc17d49a17a4a706781b2b012229bc4da79ae321f69bbb1df4a2a97ae5ca68868023ada1d8b3a2d94e278b 0 2 0x400b1b5e005 2 0x14a008060005 ∧
    K [165,11,600] (293 :: 262 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 24 25 0x11aaecc550c354a6d422df96cfe728d0d5d249a3d89975fe8b346cd02b78f8e39996b033ea9d3b4b5412bc9f0967d25eb0d07abcd46217905d0cea053ae1b6bb8925fd20f0c7d6ee1d89a31dd7b41754664e0965b2342ba0bf492fec9564310d9b3cf331d29e65536a989f59eb9f1b6d3952a9bde1cc80627cb99992fe163fa733b6652473f3341fcd91f86dd62b3387a0a57844d92f030244ac4bb4ec665cccf0a516464e49616e9928e235989afa7395f6ad29ca88b53df8b6ba443d60fbdbbc9e510 0 2 0x270020030002002 1 0xc001 ∧
    K [4,11,600] (165 :: 262 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 60 61 0xee3a0e4d8c29f553aaedf8b8116af2aa373e53e0f710abf5434c92df660f8c4326f2a64bfc95d3ab1f262ec0dafbbd58bcbef307403cfaad3ea732962db428b74b5c101779166338a2f4a5cddadbb481603f3b904f47acf988aecd37de0529cf89af7390212a267b3445180e0df346745fc07477fe94fb2f5b4819ca803cd85f00acb39c2a2a348522fa95f9b731cae3bda6bc10ecb98cd2b413ce753074f2d1c7bc5df16b39df54ac8940a50c8b0a897604d774d3132112d3504d390ea1deca5605d97c712df3071e1a1f85635afc6df0331e0373a5e15cd4c53578c39e1cbaa0912f6583b10202dd7af0d6e389aefb98b4006253c368406f054a7 0 0 0 3 0x34019001019061023 ∧
    K [11,600] (4 :: 165 :: 262 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 240 241 0x51b81d36c36385a14d5fab51aa395ecced2992695e2675ba0930611d888a0bf7433914de63077c893c3b83f459b2195715614321fa994e7c134389c8943c10e0f5456af0a61eaa57a9a9d2146d38068921de829540227518820e4f1d1abb33bbf2e443aa085ebff0041216e941c7b3456458dfb478c62d25e406d64f10204827330d98bf6783ff0a95e876a4afdbf3eb928f5e1a383f1680133ba94b75ea02c133579913a6eb5cce77c0e4a0978296c55ac7b4af2a27fb28bbb33b007d5233ca92e3e9b2aa5351bf930d616178edab919848c3cc4e52c61fb958072e5cf9ccf51c6076347c895f672e5121408c0115f9d91cf88c37d95820e37005208c9a29fbfaac0966caf3b49be0750e16fc62f72aa3ffef6fff22b8b6f204f82b75165ca1ca31f3d13c 0 1 0x10002008 2 0x1059003097 ∧
    K [24,600] (11 :: 262 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 1000 1001 0x469633d56153ef2346824a2ded9069bb4d872ca465186e97738575610fedcc3ab93bfab26401bca559db03940acd334f9b10fd10d1cb4dfe3939a66be67dd5dc1f811cc23206acce0145ded5300348f9b1322d75802647a510a537018089403da1628452b6dec8b8423e465475077ccc630ce44ab079ddea7f8599fc00692615443aa2a60b03719dcf1f887eadd52e739cef1289cc94f9a14a1cdf2a164ce399be1cff3db30a0e251b7786e984750fa4ac06760379f4a84652ca8fb2e628a90d468fd4540e3a69422412cca0fdf055611ffe5d6e60d474d352ffae6e4efbe75feab5313f61ece5dba7a7594547b9ff72711d0cdfecd57066ad233348d568567fbf652b637dd7c566e4931f7d9c400e2496345327ba732f11761feb11633da0d3d91a139a2a1075e77c07c4ee909ca8617247510797829f95d8e09d5e7b65ea4d1d4850d26da0c7da17601ef9a4122752897225960c85ec9fac9cba3b484853d92d7caa0a254bcb 0 3 0x4401401810101892000006 3 0x11f2003262000006 ∧
    K [22,600] (24 :: 11 :: 262 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 720 721 0x1d0c8c455b1a25f4e1f6e38b9b1a70f879231896c7076f02c0eb1c5d46521d9ba4f3da90efa77804615f011443ed6b9e79d6c58317345fb0cd1616f734eecd06b9471d84ac29f70f1ab0bb0b79369d6b339eb84da9835a9790161224289c42b043a2578c891f05fe65313c11fca9fdc45b40600d39fc8b2fe118a73a8e2f026a053da40e47016f4b6ba310db96612f3766a020465fa66f0710116a4fcd544688d7e2bebb7fb4b7b70fc4ffc769700d2c7d37fadc54317e8a8269b0497a37e58b834d662a90afaaae77aa7a94f3f867bd437552592aa912099cfc58192399cb451a814fcf62531d017d19d86bfa28710e12ae2852fde730e6161186c7c72c42044096da230c3f3e1d06dabb5df66205e82cb74cbdad122d246e6987a56948646b400dc47dcdbd42fb84e906a650b7e906fc37fa9e4e7b17d91bc1e99476fe31691a2e017b23d53cb4e18afee5382fc1c72f3c69f9fb43cadcf0c29 0 0 0 0 0 ∧
    K [600] (22 :: 24 :: 11 :: 262 :: 561 :: 277 :: 167 :: 436 :: 3 :: 28 :: 669 :: 296 :: 250 :: 265 :: 29 :: X0) 360 361 0x3905ff5953414eff801e3b590984551cfa39ba7e3481db590cb4bad646e372e846c0cb10651e6f7a83b80763959f38ea4815b2b72c2bc2800e9cd0e50dfd339323fe2808ddbc077538b99452b336b5d27f80d384d870953a583292befa025831d79e861a7553ac2c7cfedbffa7400b9a16a95fb73156dc1c53ae54efb139de8c872e8a82767ae89be9e2a9e4904510541419ff49417c6c7978434cffda8f3a4e88f8dffb4368a91c012c3bc0f2d5494c8ae89d51df5f77626617e1b5a80e3a2a7b50f9dd660b9de0b167027180d1ee92b1c775bcefedcc043a969b72bf95fc9c7675fb9fe5f1674bd191807bbc7525626bcc734a59612aa95d56740d63a3c3451e1dd87ae354db3f38a817babca64ff183b097c66a4308738435e566f09bd88bbe9c9d1881617b7fef62152eb2588e2e3a27602d607849cacb599f0497c22a0fe8d7a0b6459de64d4b4fbebca9993c99d097dde8ed0a93ea3259ada55aef66088be759647c6d17878e78df68a29b0bca9fc52e1df1cac9020188fb 0 0 0 2 0x4046003121) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem root1 : Claim [600] X0 :=
  (branch 29 (branch 427 (branch 433 (branch 449 (branch 177 (branch 19 (E g0.1.1)
 (branch 173 (branch 435 (E g0.1.2.1)
 (E g0.1.2.2.1))
 (branch 241 (E g0.1.2.2.2.1)
 (E g0.1.2.2.2.2.1))))
 (branch 175 (branch 435 (E g0.1.2.2.2.2.2.1)
 (branch 331 (E g0.1.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.1)))
 (branch 321 (branch 341 (E g0.1.2.2.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.2.2.1))
 (E g0.1.2.2.2.2.2.2.2.2.2.2.1))))
 (branch 267 (branch 291 (branch 5 (E g0.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.1.1))
 (branch 161 (branch 545 (E g0.2.1.2.1)
 (E g0.2.1.2.2.1))
 (branch 325 (E g0.2.1.2.2.2.1)
 (E g0.2.1.2.2.2.2.1))))
 (branch 265 (branch 313 (E g0.2.1.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.1))
 (branch 151 (E g0.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.2.1)))))
 (branch 265 (branch 161 (branch 327 (branch 3 (branch 163 (E g0.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 365 (E g0.2.2.1.1)
 (branch 315 (E g0.2.2.1.2.1)
 (E g0.2.2.1.2.2.1))))
 (branch 327 (branch 17 (E g0.2.2.1.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.1))
 (branch 3 (E g0.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.1))))
 (branch 431 (branch 449 (branch 253 (branch 263 (E g0.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 5 (branch 435 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 421 (E g0.2.2.2.1.1)
 (E g0.2.2.2.1.2.1))))
 (branch 343 (branch 267 (branch 307 (E g0.2.2.2.1.2.2.1)
 (E g0.2.2.2.1.2.2.2.1))
 (E g0.2.2.2.1.2.2.2.2.1))
 (branch 445 (branch 279 (E g0.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.1))
 (branch 307 (E g0.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.1)))))))
 (branch 265 (branch 426 (branch 163 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 329 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 163 (branch 242 (E g0.2.2.2.2.1.1)
 (branch 17 (branch 161 (E g0.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.1.2.2.1))
 (branch 23 (E g0.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.1))))
 (branch 424 (branch 311 (E g0.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 161 (branch 343 (branch 323 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 255 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 341 (branch 241 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.1.1))
 (branch 321 (E g0.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.1.2.2.1)))))))
 (branch 426 (branch 293 (branch 662 (E g0.2.2.2.2.2.1.2.2.2.1)
 (branch 442 (E g0.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.1)))
 (branch 445 (branch 433 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 421 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (branch 154 (branch 10 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 8 (branch 15 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.1.1))
 (branch 151 (E g0.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.1))))))
 (branch 676 (branch 256 (E g0.2.2.2.2.2.2.1.2.2.2.1)
 (branch 543 (branch 449 (branch 151 (E g0.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 435 (branch 241 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 51 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))
 (branch 295 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))))
 (branch 4 (branch 170 (branch 22 (branch 246 (E g0.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.1.2.1))
 (E g0.2.2.2.2.2.2.2.1.2.2.1))
 (branch 447 (branch 429 (E g0.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 11 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))
 (branch 175 (branch 662 (branch 295 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 151 (branch 163 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 347 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 329 (E g0.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.1)))))
 (branch 526 (E g0.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 255 (branch 321 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 179 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
 (branch 165 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))))))))
 (branch 265 (branch 1 (branch 23 (branch 327 (branch 163 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 431 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 241 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.1.1)))
 (branch 260 (branch 426 (E g0.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.1))
 (branch 20 (branch 433 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 22 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 426 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))))
 (branch 20 (branch 298 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 13 (branch 175 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 242 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.1))))
 (branch 676 (branch 18 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.1))
 (branch 438 (branch 325 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 17 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))))
 (branch 250 (branch 304 (branch 354 (branch 306 (branch 164 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 248 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 426 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 178 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.1)))))
 (branch 0 (branch 246 (branch 266 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 282 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
 (branch 276 (branch 564 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 382 (branch 424 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 24 (branch 316 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 324 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))))
 (branch 248 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1))))
 (branch 390 (branch 290 (branch 332 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
 (branch 22 (branch 320 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
 (branch 262 (branch 426 (branch 446 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 252 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 324 (branch 673 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 306 (branch 438 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)))
 (branch 174 (branch 276 (branch 178 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 346 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 298 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 152 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))))
 (branch 348 (branch 156 (branch 346 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 673 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 164 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 170 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 444 (branch 548 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 276 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 178 (branch 316 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 332 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))))
 (branch 298 (branch 332 (branch 156 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 156 (branch 172 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
 (branch 264 (E g1.1.1)
 (E g1.1.2.1)))
 (branch 152 (E g1.1.2.2.1)
 (branch 264 (E g1.1.2.2.2.1)
 (E g1.1.2.2.2.2.1)))))
 (branch 687 (E g1.1.2.2.2.2.2.1)
 (branch 8 (branch 318 (E g1.1.2.2.2.2.2.2.1)
 (E g1.1.2.2.2.2.2.2.2.1))
 (branch 26 (E g1.1.2.2.2.2.2.2.2.2.1)
 (E g1.1.2.2.2.2.2.2.2.2.2.1))))))))))
 (branch 296 (branch 248 (branch 260 (E g1.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 280 (E g1.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.1.1)))
 (branch 294 (branch 244 (branch 170 (E g1.2.1.2.1)
 (E g1.2.1.2.2.1))
 (branch 176 (E g1.2.1.2.2.2.1)
 (branch 356 (E g1.2.1.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.1))))
 (branch 12 (branch 280 (branch 8 (branch 264 (E g1.2.1.2.2.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.2.2.1))
 (branch 420 (E g1.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.2.2.2.2.1)))
 (branch 164 (branch 150 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 276 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 356 (E g1.2.2.1.1)
 (branch 683 (E g1.2.2.1.2.1)
 (E g1.2.2.1.2.2.1)))))
 (branch 6 (branch 178 (E g1.2.2.1.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.1))
 (E g1.2.2.1.2.2.2.2.2.1))))
 (branch 564 (branch 436 (branch 9 (E g1.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.1))
 (E g1.2.2.1.2.2.2.2.2.2.2.2.1))
 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.1)))))
 (branch 669 (branch 434 (branch 438 (branch 284 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 422 (E g1.2.2.2.1.1)
 (E g1.2.2.2.1.2.1)))
 (branch 384 (branch 564 (E g1.2.2.2.1.2.2.1)
 (E g1.2.2.2.1.2.2.2.1))
 (branch 298 (branch 308 (E g1.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.1))
 (branch 26 (E g1.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.2.1)))))
 (branch 28 (branch 320 (branch 252 (branch 360 (branch 368 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 332 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 172 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 302 (E g1.2.2.2.2.1.1)
 (branch 340 (E g1.2.2.2.2.1.2.1)
 (branch 156 (E g1.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.1)))))
 (branch 248 (branch 326 (E g1.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.1))
 (branch 20 (branch 420 (branch 342 (E g1.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 432 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (branch 346 (branch 356 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 340 (branch 246 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.1.1))
 (branch 151 (E g1.2.2.2.2.2.1.2.1)
 (branch 318 (E g1.2.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.1))))))
 (branch 2 (branch 246 (E g1.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 249 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))))
 (branch 10 (branch 164 (branch 276 (branch 564 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 562 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 290 (branch 264 (E g1.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.1.2.1))
 (branch 332 (E g1.2.2.2.2.2.2.1.2.2.1)
 (branch 264 (E g1.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.1)))))
 (branch 446 (branch 24 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 566 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 420 (branch 26 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 247 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))))))
 (branch 3 (branch 161 (branch 327 (branch 447 (E g1.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.1.2.1))
 (branch 433 (E g1.2.2.2.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.1)))
 (branch 179 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 11 (branch 151 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))
 (branch 436 (branch 282 (branch 8 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 687 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 164 (branch 438 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.2.1.1))
 (branch 434 (branch 260 (E g1.2.2.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.1))
 (branch 24 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.1))))))
 (branch 167 (branch 20 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 277 (branch 242 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 561 (branch 442 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 447 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 262 (branch 12 (branch 248 (E g1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 356 (E g1.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 11 (branch 165 (branch 293 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 4 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 24 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 22 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))))))))))))))

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H3

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H3 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1.H3 := by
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
    avoid h hc (C := [17053923, 17184993, 18364551, 25704519, 25442403, 25966659]) (by decide +kernel) av
  have key : N < LIM := by
    by_cases o1 : ∃ x, c.ix x ∈ O1
    · exact norm (by decide +kernel) (by decide +kernel) root1 c o1 av0
    have av1 : ∀ v ∈ X1, ∀ x, c.ix x ≠ v := by
      intro v hv x e
      rcases List.mem_append.mp hv with hv | hv
      · exact o1 ⟨x, by rw [e]; exact hv⟩
      · exact av0 v hv x e
    exfalso
    obtain ⟨x, hx⟩ := occurs h hc (O := O1) (C := [18626691]) (by decide +kernel) ex
    exact o1 ⟨x, hx⟩
  rw [show LIM = 58 by decide +kernel] at key
  omega
