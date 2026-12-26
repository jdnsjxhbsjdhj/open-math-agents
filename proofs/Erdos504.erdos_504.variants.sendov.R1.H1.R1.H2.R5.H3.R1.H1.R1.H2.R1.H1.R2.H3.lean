import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-!
# At most 57 points of grade 5 in the case `n = 8`: one group of word patterns

A branch and bound proof with linear programming duality, checked by the kernel.

* A point has a sign word with period 30, sign change after 15 steps, and five sign changes in a half-turn. There are
  756 such words (`W`). Their numbers are chosen such that a rotation (`rho`) and the reflection (`sg`) are arithmetic.
* `Oc c F` says that the words of `F` occur together, up to rotation and reflection. `normP` moves such a pattern to
  the fixed words of a root of the tree.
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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H3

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

set_option maxRecDepth 20000 in
lemma R_spec : ∀ a < 30, ∀ b < 30, ∀ c < 30, T a b c → (R a b).testBit c = true := by
  decide +kernel

set_option maxRecDepth 20000 in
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

set_option maxRecDepth 20000 in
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
  | n + 1, cs => (cs % 4096) * img co (cs / 4096 % 4096) (cs / 16777216 % 32) (cs / 536870912 % 2) +
      covC co n (cs / 1073741824)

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

/-! ### Joint rotation of several words -/

set_option maxRecDepth 20000 in
lemma rho_lt {v : ℕ} (h : v < NW) (t : ℕ) : rho t v < NW := by
  have e : NW = 756 := by decide +kernel
  rw [e] at h ⊢
  unfold rho
  by_cases h1 : v < 750
  · rw [show Nat.blt v 750 = true from Nat.ble_eq_true_of_le h1, cond_true]; omega
  · rw [show Nat.blt v 750 = false by
      rw [Bool.eq_false_iff]; exact fun h' => h1 (Nat.le_of_ble_eq_true h'), cond_false]; omega

lemma rho_add (a b v : ℕ) : rho a (rho b v) = rho (b + a) v := by
  induction a with
  | zero =>
    unfold rho
    by_cases h : v < 750
    · have e : Nat.blt v 750 = true := Nat.ble_eq_true_of_le h
      have h' : 30 * (v / 30) + (v % 30 + b) % 30 < 750 := by omega
      have e' : Nat.blt (30 * (v / 30) + (v % 30 + b) % 30) 750 = true := Nat.ble_eq_true_of_le h'
      rw [e, cond_true, e', cond_true, Nat.add_zero, cond_true]; omega
    · have e : Nat.blt v 750 = false := by
        rw [Bool.eq_false_iff]; exact fun h' => h (Nat.le_of_ble_eq_true h')
      have e' : Nat.blt (750 + (v - 750 + b) % 6) 750 = false := by
        rw [Bool.eq_false_iff]; intro h'; have := Nat.le_of_ble_eq_true h'; omega
      rw [e, cond_false, e', cond_false, Nat.add_zero, cond_false]; omega
  | succ a ih => rw [← rho_succ, ih, rho_succ]; rfl

set_option maxRecDepth 20000 in
lemma rho_mod (t v : ℕ) (h : v < NW) : rho (t + 30) v = rho t v := by
  have e : NW = 756 := by decide +kernel
  rw [e] at h
  unfold rho
  cases Nat.blt v 750 with
  | true => rw [cond_true, cond_true]; omega
  | false => rw [cond_false, cond_false]; omega

lemma rho_30 {t v : ℕ} (h : v < NW) (ht : t < 30) : rho t (rho ((30 - t) % 30) v) = v := by
  rw [rho_add]
  have h0 := (rho_ok v h).2.2.2.1
  by_cases h1 : t = 0
  · subst h1; exact h0
  · rw [show (30 - t) % 30 + t = 0 + 30 by omega, rho_mod _ _ h, h0]

set_option maxRecDepth 20000 in
lemma W_rho1 : ∀ v < NW, ∀ d < 30, (W (rho 1 v)).testBit ((d + 1) % 30) = (W v).testBit d := by
  decide +kernel

lemma W_rhos {v : ℕ} (hv : v < NW) {d : ℕ} (hd : d < 30) :
    ∀ s, (W (rho s v)).testBit ((d + s) % 30) = (W v).testBit d := by
  intro s
  induction s with
  | zero => rw [(rho_ok v hv).2.2.2.1, Nat.add_zero, Nat.mod_eq_of_lt hd]
  | succ s ih =>
    rw [← rho_succ, ← ih, ← W_rho1 _ (rho_lt hv s) _ (Nat.mod_lt _ (by norm_num))]
    congr 1; omega

lemma W_lt (v : ℕ) : W v < 2 ^ 30 := by
  have h : W v < 1073741824 := by rw [W]; exact Nat.mod_lt _ (by norm_num)
  exact lt_of_lt_of_eq h (by norm_num)

lemma W_bits {u v : ℕ} (h : ∀ t < 30, (W u).testBit t = (W v).testBit t) : W u = W v := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  by_cases ht : t < 30
  · exact h t ht
  · have p : 2 ^ 30 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow ((W_lt u).trans_le p), Nat.testBit_lt_two_pow ((W_lt v).trans_le p)]

set_option maxRecDepth 20000 in
lemma W_base : ∀ o < 26, ∀ v < NW, W v = W (30 * o) → v = 30 * o := by decide +kernel

set_option maxRecDepth 20000 in
lemma W_inj {u v : ℕ} (hu : u < NW) (hv : v < NW) (h : W u = W v) : u = v := by
  have e : NW = 756 := by decide +kernel
  have hu' := hu
  rw [e] at hu'
  obtain ⟨s, hs⟩ : ∃ s, s = (30 - u % 30) % 30 := ⟨_, rfl⟩
  have h1 : rho s u = 30 * (u / 30) := by
    unfold rho
    by_cases h : u < 750
    · rw [show Nat.blt u 750 = true from Nat.ble_eq_true_of_le h, cond_true]; omega
    · rw [show Nat.blt u 750 = false by
        rw [Bool.eq_false_iff]; exact fun h' => h (Nat.le_of_ble_eq_true h'), cond_false]; omega
  have h2 : W (rho s v) = W (rho s u) := by
    refine W_bits fun t ht => ?_
    have hd : (t + (30 - s)) % 30 < 30 := Nat.mod_lt _ (by norm_num)
    have a1 := W_rhos hv hd s
    have a2 := W_rhos hu hd s
    rw [show ((t + (30 - s)) % 30 + s) % 30 = t by omega] at a1 a2
    rw [a1, a2, h]
  rw [h1] at h2
  have h3 := W_base (u / 30) (by omega) _ (rho_lt hv s) h2
  have b1 := rho_30 (t := (30 - s) % 30) hu (Nat.mod_lt _ (by norm_num))
  have b2 := rho_30 (t := (30 - s) % 30) hv (Nat.mod_lt _ (by norm_num))
  rw [show (30 - (30 - s) % 30) % 30 = s by omega] at b1 b2
  rw [← b1, ← b2, h1, h3]

lemma W_ext {u v : ℕ} (hu : u < NW) (hv : v < NW) (h : ∀ t < 30, (W u).testBit t = (W v).testBit t) : u = v := by
  exact W_inj hu hv (W_bits h)

lemma same_iff {u v r : ℕ} (hu : u < NW) (hv : v < NW) (hr : r < 30) :
    same v (W u) r = true ↔ rho ((30 - r) % 30) v = u := by
  rw [same, List.all_eq_true]
  constructor
  · intro h
    refine W_ext (rho_lt hv _) hu fun t ht => ?_
    have h1 := beq_iff_eq.mp (h t (List.mem_range.mpr ht))
    rw [← h1, ← W_rhos hv (Nat.mod_lt _ (by norm_num)) ((30 - r) % 30)]
    congr 1; omega
  · rintro rfl t ht
    have ht := List.mem_range.mp ht
    rw [beq_iff_eq, ← W_rhos hv (Nat.mod_lt (r + t) (by norm_num)) ((30 - r) % 30)]
    congr 1; omega

/-- The words of a list occur together, up to a common rotation. -/
def Occ {N : ℕ} (c : Conf N) (F : List ℕ) : Prop := ∃ t < 30, ∀ f ∈ F, ∃ x, rho t (c.ix x) = f

/-- The same property for sets of directions of sign words. -/
def Pat {N : ℕ} (b : Fin N → ℕ → Bool) (L : List ℕ) : Prop :=
  ∃ r < 30, ∀ k ∈ L, ∃ x, ∀ t < 30, (b x (r + t) && b x (r + t + 1)) = k.testBit t

lemma pat_occ {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) {c : Conf N}
    (hc : ∀ x, W (c.ix x) = msk (b x)) {F : List ℕ} (hF : ∀ f ∈ F, f < NW) :
    Pat b (F.map W) ↔ Occ c F := by
  constructor
  · rintro ⟨r, hr, h1⟩
    refine ⟨(30 - r) % 30, Nat.mod_lt _ (by norm_num), fun f hf => ?_⟩
    obtain ⟨x, hx⟩ := h1 (W f) (List.mem_map_of_mem hf)
    exact ⟨x, (same_iff (hF f hf) (c.ixlt x) hr).mp ((same_has (h.anti x) (hc x) hr _).mpr hx)⟩
  · rintro ⟨t, ht, h1⟩
    have hr : (30 - t) % 30 < 30 := Nat.mod_lt _ (by norm_num)
    refine ⟨(30 - t) % 30, hr, fun k hk => ?_⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
    obtain ⟨x, hx⟩ := h1 f hf
    refine ⟨x, (same_has (h.anti x) (hc x) hr _).mp ((same_iff (hF f hf) (c.ixlt x) hr).mpr ?_)⟩
    rw [show (30 - (30 - t) % 30) % 30 = t by omega]
    exact hx

/-- The words of `F` occur together, up to rotation and reflection. -/
def Oc {N : ℕ} (c : Conf N) (F : List ℕ) : Prop := Occ c F ∨ Occ c (F.map sg)

def small (F : List ℕ) : Bool := F.all (fun v => Nat.blt v NW)

lemma small_spec {F : List ℕ} (h : small F = true) : (∀ f ∈ F, f < NW) ∧ ∀ f ∈ F.map sg, f < NW := by
  rw [small, List.all_eq_true] at h
  have h1 : ∀ f ∈ F, f < NW := fun f hf => Nat.le_of_ble_eq_true (h f hf)
  refine ⟨h1, fun f hf => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hf
  exact (rho_ok u (h1 u hu)).2.2.2.2.1

lemma noc {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) {c : Conf N}
    (hc : ∀ x, W (c.ix x) = msk (b x)) {M : List (List ℕ)} (av : ∀ L ∈ M, ¬ Pat b L) (F : List ℕ)
    (hs : small F = true) (h1 : F.map W ∈ M) (h2 : (F.map sg).map W ∈ M) : ¬ Oc c F := by
  rintro (o | o)
  · exact av _ h1 ((pat_occ h hc (small_spec hs).1).mpr o)
  · exact av _ h2 ((pat_occ h hc (small_spec hs).2).mpr o)

lemma oc_of {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) {c : Conf N}
    (hc : ∀ x, W (c.ix x) = msk (b x)) {M : List (List ℕ)} (ex : ∃ L ∈ M, Pat b L) (Fs : List (List ℕ))
    (hs : ∀ F ∈ Fs, small F = true) (h1 : ∀ L ∈ M, ∃ F ∈ Fs, L = F.map W ∨ L = (F.map sg).map W) :
    ∃ F ∈ Fs, Oc c F := by
  obtain ⟨L, hL, p⟩ := ex
  obtain ⟨F, hF, e | e⟩ := h1 L hL
  · rw [e] at p; exact ⟨F, hF, Or.inl ((pat_occ h hc (small_spec (hs F hF)).1).mp p)⟩
  · rw [e] at p; exact ⟨F, hF, Or.inr ((pat_occ h hc (small_spec (hs F hF)).2).mp p)⟩

/-- A word that does not occur up to rotation and reflection. -/
lemma orb {N : ℕ} {c : Conf N} {w : ℕ} (h : ¬ Oc c [w]) {X : List ℕ}
    (hX : ∀ v ∈ X, ∃ t < 30, rho t v = w ∨ rho t v = sg w) : ∀ v ∈ X, ∀ x, c.ix x ≠ v := by
  rintro v hv x rfl
  obtain ⟨t, ht, e | e⟩ := hX _ hv
  · exact h (Or.inl ⟨t, ht, fun f hf => ⟨x, by rw [List.mem_singleton.mp hf]; exact e⟩⟩)
  · exact h (Or.inr ⟨t, ht, fun f hf => ⟨x, by rw [List.map_singleton, List.mem_singleton] at hf; rw [hf]; exact e⟩⟩)

lemma turnc {N : ℕ} (c : Conf N) (t : ℕ) : ∃ c' : Conf N, ∀ x, c'.ix x = rho t (c.ix x) := by
  have key : ∀ k, ∃ c' : Conf N, ∀ x, c'.ix x = rho (29 * k) (c.ix x) := by
    intro k
    induction k with
    | zero => exact ⟨c, fun x => ((rho_ok _ (c.ixlt x)).2.2.2.1).symm⟩
    | succ k ih =>
      obtain ⟨c', h⟩ := ih
      refine ⟨rotC c', fun x => ?_⟩
      show rho 29 (c'.ix x) = _
      rw [h, rho_add]; rfl
  obtain ⟨c', h⟩ := key (29 * t)
  refine ⟨c', fun x => ?_⟩
  rw [h]
  have m : ∀ j, rho (t + 30 * j) (c.ix x) = rho t (c.ix x) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [show t + 30 * (j + 1) = t + 30 * j + 30 by ring, rho_mod _ _ (c.ixlt x), ih]
  rw [show 29 * (29 * t) = t + 30 * (28 * t) by ring, m]

lemma normP {E F Y X : List ℕ} (h : Claim E (Y ++ X)) (hE : E ⊆ F) (hX : closed X = true) (hs : small F = true)
    {N : ℕ} (c : Conf N) (o : Oc c F) (hv : ∀ v ∈ X, ∀ x, c.ix x ≠ v)
    (hY : ∀ y ∈ Y, ∃ G : List ℕ, G ⊆ y :: F ∧ ¬ Oc c G) : N < LIM := by
  rw [closed, List.all_eq_true] at hX
  have cl : ∀ u ∈ X, rho 1 u ∈ X ∧ sg u ∈ X ∧ u < NW := by
    intro u hu
    have := hX u hu
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    exact ⟨this.1.1, this.1.2, Nat.le_of_ble_eq_true this.2⟩
  have clr : ∀ t, ∀ u ∈ X, rho t u ∈ X := by
    intro t
    induction t with
    | zero => intro u hu; rw [(rho_ok u (cl u hu).2.2).2.2.2.1]; exact hu
    | succ t ih => intro u hu; rw [← rho_succ]; exact (cl _ (ih u hu)).1
  have back : ∀ t < 30, ∀ x, rho t (c.ix x) ∉ X := by
    intro t ht x hx
    refine hv _ (clr ((30 - t) % 30) _ hx) x ?_
    have := rho_30 (t := (30 - t) % 30) (c.ixlt x) (Nat.mod_lt _ (by norm_num))
    rw [show (30 - (30 - t) % 30) % 30 = t by omega] at this
    exact this.symm
  have sF := small_spec hs
  rcases o with ⟨t, ht, o⟩ | ⟨t, ht, o⟩
  · obtain ⟨c', e⟩ := turnc c t
    have hF : ∀ f ∈ F, ∃ x, c'.ix x = f := fun f hf => by
      obtain ⟨x, hx⟩ := o f hf; exact ⟨x, (e x).trans hx⟩
    refine h N c' (fun f hf => hF f (hE hf)) fun v hv' x ex => ?_
    rcases List.mem_append.mp hv' with hv' | hv'
    · obtain ⟨G, g1, g2⟩ := hY v hv'
      refine g2 (Or.inl ⟨t, ht, fun f hf => ?_⟩)
      rcases List.mem_cons.mp (g1 hf) with rfl | hf
      · exact ⟨x, (e x).symm.trans ex⟩
      · exact o f hf
    · exact back t ht x (by rw [← e, ex]; exact hv')
  · obtain ⟨c', e⟩ := turnc c t
    have hF : ∀ f ∈ F, ∃ x, (refC c').ix x = f := fun f hf => by
      obtain ⟨x, hx⟩ := o (sg f) (List.mem_map_of_mem hf)
      refine ⟨x, ?_⟩
      show sg (c'.ix x) = f
      rw [e, hx, (rho_ok f (sF.1 f hf)).2.2.2.2.2]
    refine h N (refC c') (fun f hf => hF f (hE hf)) fun v hv' x ex => ?_
    have ex : sg (c'.ix x) = v := ex
    have ex' : rho t (c.ix x) = sg v := by rw [← e, ← ex, (rho_ok _ (c'.ixlt x)).2.2.2.2.2]
    rcases List.mem_append.mp hv' with hv' | hv'
    · obtain ⟨G, g1, g2⟩ := hY v hv'
      refine g2 (Or.inr ⟨t, ht, fun f hf => ?_⟩)
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hf
      rcases List.mem_cons.mp (g1 hu) with rfl | hu
      · exact ⟨x, ex'⟩
      · exact o _ (List.mem_map_of_mem hu)
    · exact back t ht x (by rw [ex']; exact (cl v hv').2.1)


/-- The images of a list under rotation by `0, .., p.2 - 1`. -/
def orbs (p : List ℕ × ℕ) : List (List ℕ) := (List.range p.2).map (fun t => p.1.map (rho t))

def st0 : List (List ℕ) := [([0,1,30,60,90,120],30), ([0,30,60,89,90,120,209,269,299,389],30), ([0,30,89,90,119,120,209,239,299,329,389,419],30), ([0,30,59,89,119,120,179,209,239,359,389,419],30), ([0,59,89,119,120,149,359,389,419,449],30), ([30,60,90,120,209,269,299,330,360,389,390,420,580,659,719,749],30), ([30,60,90,150,180,209,210,269,299,330,360,390,479,539,569,659,719,749],30)].flatMap orbs

set_option maxRecDepth 20000 in
lemma st0_ok : st0.all cliqueOk = true := by decide +kernel

def st1 : List (List ℕ) := [([30,90,120,209,239,299,329,330,389,390,419,420,485,520,580,659,689,749],30), ([30,90,150,209,210,239,299,329,330,390,455,479,485,509,569,659,689,749],30), ([30,120,179,209,239,330,359,389,419,420,520,580,622,659,689,700],30), ([30,150,179,209,239,323,330,479,509,622,659,689],30), ([60,90,180,210,269,270,299,300,360,390,539,569,599,629,719,749],30), ([60,180,240,269,270,360,439,539,599,719],30), ([90,156,210,299,300,329,390,455,485,569,629,749],30)].flatMap orbs

set_option maxRecDepth 20000 in
lemma st1_ok : st1.all cliqueOk = true := by decide +kernel

def st2 : List (List ℕ) := [([120,250,359,389,419,420,449,520,580,700],30), ([150,180,210,330,360,390,479,521,539,551,563,569,581,611,623,630,659,660,678,701,719,731,749,755],30), ([150,180,210,234,324,450,479,480,504,539,563,569,623,630,660,678,684,755],30), ([150,210,330,390,455,461,479,485,509,521,545,551,563,569,623,641,659,660,689,701,731,743,749,755],30), ([150,210,234,324,414,455,479,480,509,515,545,563,569,623,660,684,743,755],30), ([150,293,323,330,479,509,563,592,622,623,641,659,689,701,731,743],30), ([180,210,270,300,360,390,486,521,539,551,569,581,599,611,629,630,648,660,666,678,719,720,749,755],30)].flatMap orbs

set_option maxRecDepth 20000 in
lemma st2_ok : st2.all cliqueOk = true := by decide +kernel

def st3 : List (List ℕ) := [([180,210,270,300,450,456,480,486,504,539,540,569,599,629,630,636,648,660,666,678,684,720,738,755],30), ([180,240,270,349,360,439,539,581,599,611,630,648,678,690,719,720],30), ([180,240,270,349,409,439,450,504,510,539,540,599,630,648,678,690,720,738],30), ([240,270,349,379,409,439,510,540,570,599,600,648,690,708,720,738],30), ([450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750,755],6)].flatMap orbs

set_option maxRecDepth 20000 in
lemma st3_ok : st3.all cliqueOk = true := by decide +kernel

def st : List (List ℕ) := st0 ++ (st1 ++ (st2 ++ (st3)))

lemma st_ok : ∀ r ∈ st, cliqueOk r = true := by
  intro r h
  simp only [st, List.mem_append] at h
  rcases h with h | h | h | h
  · exact List.all_eq_true.mp st0_ok r h
  · exact List.all_eq_true.mp st1_ok r h
  · exact List.all_eq_true.mp st2_ok r h
  · exact List.all_eq_true.mp st3_ok r h

def co0 : List (List (List ℕ) × ℕ) := [([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,128],[18,77,138,377],[47,107,137,196,286,376],[158,338,457,487,637,667],[200,260,290,429,529,589]],0x520540534564634624614514431), ([[0,89],[38,128,187,217,338,367,397,428,528,588,637,667],[150,210,234,324,414,455,479,480,509,515,545,563,569,623,660,684,743,755],[162,222,342,402,533,605,672,713],[185,215,365,395,514,526,544,556,586,616,635,665,683,694,724,754],[256,706],[258,337,427,708]],0x320340460260650615635632634613341461451501453), ([[30],[250],[268]],0x210), ([[60],[250],[268]],0x210), ([[30],[421],[439]],0x210), ([[0,30,60,90,120],[2,61],[14,73,103,134,373,403],[18,77,107,138,377,407],[20,49,79,109,349,379,409],[24,83,144,383],[26,56,85,115,146,205,235,385,415],[32,62,92,122,181,241,271,332,361,362,392,422,582,631,691,721],[50,140,169,199,229,350,440,510,570,612,649,679,690],[168,228,348,408,467,473,497,503,557,647,677,737],[192,252,331,421,581,630,702,732],[222,282,312,372,402,498,521,533,551,563,593,611,623,642,660,672,678,701,731,755]],0xa80a78a07790a909606808b0b688368038707a0a60790950843b484936939a6a96a799759479b4b244525727828424a27627959b5b255a2a12a71a677969377139b7947482321b94a14a48ab7ab69b6b265125717853922a19b0936b92ab19b3ba9847), ([[150,330,479,509,563,623,641,659,689,701,731],[263,293,342,432,592,713],[275,305,461,491,545,574,604,653,671,725,743]],0x210), ([[150],[245],[263]],0x210), ([[240],[252],[456]],0x210), ([[180],[546],[570]],0x210), ([[30],[545],[599]],0x210), ([[240],[252],[337]],0x210), ([[0,89,120,389],[150,180,210,330,360,390,479,521,539,551,563,569,611,623,630,659,678,701,719,731,749,755],[240,349,439,690],[241,350,380,410,440,511,571,691],[252,282,331,421,581,702,732],[324,450,480,660]],0x310321352513150140351421452251542), ([[180],[661],[708]],0x210), ([[210],[568],[592]],0x210), ([[240],[252],[636]],0x210), ([[240],[252],[480]],0x210), ([[240],[252],[684]],0x210), ([[240],[252],[563]],0x210), ([[240],[252],[666]],0x210), ([[240],[252],[755]],0x210), ([[0],[5],[247],[445]],0x320210130320), ([[30,179,209,239,330,659],[173],[203,233,293,323,383,413,509,514,544,562,574,592,604,622,641,653,671,683,689,743,754],[262,292,341,401,431,532,591,640,712,742],[454,460,466,472,478,484,490,496,502,508,550,556,568,634,646,652,658,664,670,676,682,688,724,730,736,748,753]],0x432412402210312410), ([[510],[547],[571]],0x210), ([[240],[252],[610],[743]],0x321301), ([[0,30,89,90,120,209,299,389],[36,155,156,185,215,329,455,485,628,665],[60,180,269,270,360,599,719],[77,107,256,286,377,407,706,736],[178,208,238,322,478,508,621,658,688],[197,257,287,336,426,526,586,635,707,737],[348,408,438,539,569,598,647,749]],0x432462634423362352302412463453251653513561625), ([[240],[252],[293],[610]],0x321201), ([[0],[11],[166],[588]],0x321302), ([[240],[252],[545],[610]],0x321201), ([[150,210,330,390,479,521,623,659,701],[156,216,569,629,755],[168,228,611],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750],[455,461,467,473,485,491,497,503,509,545,551,557,563,635,641,647,653,665,671,677,683,689,725,731,737,743,749,754]],0x430423413), ([[0],[150],[440],[700]],0x321201), ([[0],[49],[166],[588]],0x321302), ([[0],[9,39,68,98,99,129,188,218,278,308,368,398],[14,43,73,103],[69,248,369,698],[164,277,307,344,463,493,547,576,606,607,643,673,715],[176,236,356,416,475,517,559,565,655,697,727,745],[230,320,476,500,506,619,656,674,680,686,751]],0x650630613341401420450530350543452651560564), ([[0],[7],[259],[436]],0x321302), ([[0],[154],[250],[710]],0x320310), ([[0],[155],[622]],0x210), ([[150],[349],[438]],0x210), ([[150],[155],[700]],0x210), ([[30,179,209,239,330,622,689],[161,221,341,401,532,604,640,671,712,730],[173,233,616],[203,293,323,473,479,497,503,509,562,563,592,641,653,659,677,683,731,743],[454,460,466,472,478,484,490,496,502,508,544,550,556,568,634,646,652,658,664,670,676,682,688,724,736,742,748,753,754]],0x432413403320), ([[0],[568],[719]],0x210), ([[150],[281],[438]],0x210), ([[150],[305],[575]],0x210), ([[150],[628],[700]],0x210), ([[0],[155],[700]],0x210), ([[0],[519],[689]],0x210), ([[0,30,89,90,120,209,299],[119,239,268,298,329,389,419,538,568,628,718,748],[156,455,569,629],[174,234,473,563,755],[198,228,288,318,468,474,492,498,504,527,557,558,587,617,636,648,654,666,672,678,684,726,738],[269,438,598]],0x431421201250451534523), ([[150],[252],[456]],0x210), ([[0],[579],[622]],0x210), ([[0],[360],[568],[592]],0x321201), ([[0],[180],[568],[592]],0x321201), ([[0,89,120,389],[31,121,150,180,210,330,360,390],[50,140,350,440],[151,324,331,450,480,623,630,660],[158,301,338,457,487,600,637,667],[240,690]],0x321201251541431524130), ([[150],[215],[700]],0x210), ([[150],[665],[700]],0x210), ([[0],[152],[588],[710]],0x321302), ([[0],[152],[588],[740]],0x210130), ([[240],[252],[281]],0x210), ([[240],[252],[551]],0x210), ([[240],[252],[731]],0x210), ([[0,30,89,90,120,209,299,389],[4,33,63,93,124,333,363,393],[6,126],[22,142],[34,183,334,633],[172,285,315,352,471,501,555,584,614,615,651,681,693,723,735],[194,224,314,464,470,488,494,500,553,583,613,644,650,668,674,680,751],[241,350,440,691],[254,284,423,523,524,554,632,662,704,722,734]],0x650530360650580870740764640674847714724732342683452412840450645684786845864543514), ([[0],[244],[256],[519]],0x210130320312)]

def co1 : List (List (List ℕ) × ℕ) := [([[240],[252],[515],[610]],0x321201), ([[30,60,90,120,209,269,299,360,389,390,420,580,719,749],[81,111,260,290,381,411,710,740],[150,330,479,623,659,701],[166,226,465,555],[168,467,551,611],[201,231,291,321,507,530,560,590,620,639,651,669,681,687,741,752],[263,293,342,402,432,533,563,592,641,713,731,743],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750,755]],0x754735713721261651645605520524703320532302360643763724762702640620746624260), ([[150],[647],[700]],0x210), ([[150],[598],[700]],0x210), ([[0],[9],[19],[312]],0x321301), ([[0],[3],[252],[479]],0x310120), ([[150],[432],[491]],0x210), ([[0],[8],[264],[454],[545]],0x421401430), ([[0,30,90,120],[2,31,61,91],[14,73,134,373],[34,94,154,214,334,394,543,633],[142,381,442],[152,451],[183,213,273,303,453,459,483,489,507,512,542,572,602,639,651,663,669,681,687,723,741,752],[338,428,528,588,600,637,667,708]],0x730723762756320240753642452625352542543514421632342462563645634), ([[0],[9],[259],[719]],0x321302210130), ([[0],[155],[160],[496]],0x321201130), ([[60],[251],[455]],0x210), ([[0],[7],[166],[259]],0x321302), ([[0],[175],[241],[429]],0x310120), ([[60],[311],[455]],0x210), ([[150],[252],[666]],0x210), ([[150],[252],[636]],0x210), ([[0,30,89,119,120,209,239,389,419],[8,67],[12,42,71,132,191,371],[18,47,77,107,347,407],[48,138,197,348,377,438,598,647],[49,109,198,228,288,318,349,409,504,648,678,738],[128,258,337,367,397,427,428,528,588,708],[150,210,234,324,480,563,569,623,660,684,755],[169,229,468,552,558,612,679,750],[174,354,414,473,479,503,509,653,683,743],[241,271,350,440,570,649,691,721],[253,283,332,392,422,523,553,582,631,703,733]],0x8428148212414a2a646044808348036808908606505a0a101606505a0590540461654826652695625a565a2a959859a8a19a848a0615534582a828b2ba2a828a24818b1a81430a898948924319589788a7ba1b8ab58a58), ([[0],[80],[250],[710]],0x320310), ([[0],[250],[259],[710]],0x310321201230), ([[0],[214],[250],[710]],0x320310), ([[0],[3],[252],[439]],0x310120), ([[0],[10],[155],[439]],0x321201), ([[30],[263],[311],[460]],0x321301), ([[240],[521],[564]],0x210), ([[150],[438],[738]],0x210), ([[150],[438],[648]],0x210), ([[150],[438],[636]],0x210), ([[0],[3],[150],[487]],0x310120), ([[0],[158],[259],[303]],0x320310), ([[0],[3],[150],[252]],0x310120), ([[240],[474],[497]],0x210), ([[0],[159],[252],[443]],0x321201), ([[0],[155],[323],[472]],0x310120), ([[150],[252],[281]],0x210), ([[150],[262],[312],[582]],0x310120231321), ([[60],[158],[661],[708]],0x310320210), ([[60],[428],[673],[690]],0x321301), ([[240],[429],[564],[588]],0x320310), ([[240],[517],[564],[588]],0x320310), ([[240],[564],[588],[686]],0x320210), ([[0],[261],[555],[579]],0x321301), ([[0],[70],[262],[312],[710]],0x321341403), ([[0],[70],[166],[426],[588]],0x432413421402312), ([[0],[166],[249],[426],[588]],0x432412413401321), ([[0],[155],[261],[436]],0x320210), ([[150],[384],[438],[486]],0x210231302), ([[60],[246],[324],[473]],0x210130321), ([[0],[151],[439],[487]],0x320210310), ([[150],[367],[438],[486]],0x321302), ([[150],[438],[486],[696]],0x320310), ([[150],[355],[438],[486]],0x310120), ([[150],[402],[438],[486]],0x321302), ([[150],[438],[486],[533]],0x321201), ([[150],[204],[438],[486]],0x210231302), ([[30],[155],[443],[491]],0x321302210), ([[150],[438],[486],[588]],0x321201), ([[150],[438],[486],[618]],0x320310), ([[150],[155],[443],[491]],0x310120), ([[150],[161],[449],[497]],0x321302)]

def co2 : List (List (List ℕ) × ℕ) := [([[150],[438],[666]],0x210), ([[240],[427],[474]],0x210), ([[150],[263],[617]],0x210), ([[150],[491],[575]],0x210), ([[150],[474],[491]],0x210), ([[60],[281],[455]],0x210), ([[150],[252],[540]],0x210), ([[150],[252],[648]],0x210), ([[150],[252],[738]],0x210), ([[0],[258],[478],[569]],0x320310), ([[0],[2],[8],[487],[515]],0x410130340420), ([[30],[421],[629]],0x210), ([[60],[268],[622]],0x210), ([[0],[151],[301],[439]],0x320310), ([[60],[486],[520]],0x210), ([[150],[162],[540]],0x210), ([[150],[245],[558],[582]],0x320310120), ([[240],[551],[564]],0x210), ([[0],[250],[543],[710]],0x320310), ([[0,30,89,90,120,209,389],[2,61,122,361],[8,67,128,367],[10,69,130,369],[20,79,140,379],[60,299,330,360,390,420,580,659,749],[119,268,298,419,718,748],[131,340,370,400,430],[164,194,224,344,374,404],[170,200,230,350,380,410],[269,348,438,719],[284,314,470,500,554,734]],0xb92ba2a122616426146313919a1a71a67a47651531b499a4a64a566355939a5ab9a69b5a9b6a84a688365a3a376a3ab3b6ab868068a0a18a57876b939637366939434634535044606a4b06b50ba5b1ab81a38926602250603350605a535a3), ([[0],[87],[166],[438],[588]],0x430413421402), ([[150],[312],[636]],0x210), ([[150],[312],[653]],0x210), ([[0],[11],[166],[428]],0x320312), ([[60],[173],[431],[509]],0x321302), ([[150],[246],[438],[486]],0x321302), ([[150],[438],[445],[486]],0x320210), ([[150],[342],[438],[486]],0x321302), ([[150],[438],[486],[713]],0x321201), ([[150],[432],[438],[486]],0x210231302), ([[150],[263],[438],[486]],0x210231302), ([[60],[156],[444],[492]],0x210230312), ([[0],[155],[443],[491]],0x320210312), ([[150,330,479,509,623,659,689,701,731],[263,293,342,402,432,533,592,713,743],[461,467,473,491,497,545,551,557,563,641,653,671,725,755]],0x210), ([[0],[2],[12],[258],[300],[479]],0x421432302350), ([[0],[2],[12],[300],[427],[479]],0x321342402450), ([[0],[2],[12],[127],[300],[479]],0x421432302350), ([[0],[2],[7],[12],[300],[479]],0x431423302250), ([[240],[467],[474]],0x210), ([[150],[155],[359]],0x210), ([[0],[3],[479],[487]],0x310120), ([[0],[175],[429],[691]],0x310120), ([[0],[170],[175],[429]],0x320210), ([[0],[155],[491],[603]],0x321302310), ([[0],[155],[491],[573]],0x321302310), ([[0],[155],[173],[693]],0x320210130321), ([[150],[312],[456]],0x210), ([[150],[474],[695]],0x210), ([[60],[455],[718]],0x210), ([[0],[155],[256],[443]],0x310320312), ([[150],[252],[349]],0x210), ([[150],[211],[252]],0x210), ([[150],[432],[725]],0x210), ([[150],[432],[467]],0x210), ([[150],[432],[557]],0x210), ([[0],[5],[11],[265],[267],[457]],0x321302250512241451401510130340251501), ([[0],[599],[628]],0x210), ([[0],[519],[622]],0x210), ([[240],[337],[624]],0x210), ([[240],[624],[636]],0x210)]

def co3 : List (List (List ℕ) × ℕ) := [([[240],[624],[666]],0x210), ([[0],[598],[622]],0x210), ([[60],[486],[689]],0x210), ([[60],[486],[509]],0x210), ([[150],[305],[558],[582]],0x320310120), ([[150],[275],[558],[582]],0x320310120), ([[150],[558],[725]],0x210), ([[150],[558],[695]],0x210), ([[0],[160],[225],[568],[592]],0x432312241402431), ([[0],[160],[195],[568],[592]],0x432312241402431), ([[0],[158],[259],[710]],0x210230), ([[150],[258],[312],[580]],0x310120231), ([[240],[564],[731]],0x210), ([[240],[564],[701]],0x210), ([[150],[312],[540]],0x210), ([[0,30,89,90,120,209,299,389],[2,32,92,122],[18,48,108,138,197,287],[37,127,156,186,216,336,337,366,396,427,527,587,629,636,666,707],[77,107,256,286,377,407,706],[155,215,335,395,454,460,466,484,490,526,544,550,556,568,628,634,646,664,665,724,736,748,754],[172,232,412,453,471,477,501,507,513,543,555,561,567,615,651,681,682,735,741,753],[183,243,273,352,442,512,572,633,693,723],[257,426,586],[540,552,600,667,720,750]],0x975937753785837743714761945984413491954904461481421231674764624381935983543845524843342483), ([[0,30,89,120,209,389],[39,69,99,188,248,278,339,369,638,698],[138,377,407,438,538,598],[154,214,453,543,567,627,664,753],[176,206,236,475,535,559,565,619,656,674,686,751],[189,219,399,518,530,548,560,590,620,639,669,687,728,752],[290,320,506,589,740]],0x432312251241452502510160560640650453530563513564514645), ([[0],[266],[588],[710]],0x321302), ([[0],[12],[166],[313],[588]],0x321342402), ([[240],[337],[457]],0x210), ([[240],[457],[636]],0x210), ([[240],[457],[480]],0x210), ([[240],[457],[684]],0x210), ([[60],[268],[455]],0x210), ([[0],[9],[162],[426]],0x321201), ([[0],[177],[436],[484]],0x310120), ([[0],[9],[162],[257]],0x321201), ([[0],[3],[158],[439]],0x310120), ([[0],[177],[249],[447]],0x210230), ([[150],[263],[467]],0x210), ([[0],[3],[252],[509]],0x310120), ([[0],[5],[158],[422]],0x321201), ([[0],[84],[243],[441]],0x320210130320), ([[0],[3],[457],[479]],0x310120), ([[0],[3],[158],[479]],0x310120), ([[0],[9],[162],[167]],0x321201), ([[0],[175],[429],[506]],0x310120), ([[0],[175],[429],[511]],0x310120), ([[0],[175],[410],[429]],0x310120), ([[0],[39],[259],[303]],0x320310), ([[0],[175],[429],[680]],0x310120), ([[0],[175],[230],[429]],0x310120), ([[0],[175],[429],[440]],0x310120), ([[0],[69],[259],[303]],0x320310), ([[0],[175],[350],[429]],0x310120), ([[0],[50],[175],[429]],0x320210), ([[0],[175],[429],[613]],0x310120), ([[0],[155],[676],[693]],0x321301120), ([[0],[155],[321],[436]],0x320210), ([[150],[276],[491]],0x210), ([[150],[491],[726]],0x210), ([[150],[186],[491]],0x210), ([[150],[491],[654]],0x210), ([[150],[204],[491]],0x210), ([[150],[384],[491]],0x210), ([[150],[468],[491]],0x210), ([[150],[491],[558]],0x210), ([[150],[491],[498]],0x210), ([[150],[263],[491]],0x210), ([[60],[156],[497]],0x210)]

def co4 : List (List (List ℕ) × ℕ) := [([[0],[250],[454],[539]],0x320210), ([[0],[250],[454],[719]],0x320210), ([[0,30,89,90,120,209,299,389],[14,43,73,103],[158,338,457,487,541,601,637,649,667,709,721,739],[170,200,230,469,529,553,559,613,650,668,680,751],[172,232,471,477,501,561,567,615,682,735,753],[196,226,286,316,525,555,585],[255,285,424,584]],0x621652251542462532502651641560540652632561654), ([[0],[9],[175],[241]],0x320210), ([[60],[455],[610]],0x210), ([[0],[88],[175],[429]],0x320210), ([[0],[2],[8],[487],[521]],0x321241402431), ([[0],[180],[440],[600]],0x310120), ([[0],[64],[248],[483]],0x320310), ([[0],[155],[439],[496]],0x321302210130), ([[0],[622],[628]],0x210), ([[240],[624],[684]],0x210), ([[210],[246],[600]],0x210), ([[240],[624],[755]],0x210), ([[240],[563],[624]],0x210), ([[0],[180],[420],[440]],0x321301), ([[0],[245],[432],[439]],0x210130320312), ([[0],[244],[568],[581],[592]],0x432312302), ([[0],[244],[568],[592],[630]],0x432412402), ([[0],[244],[375],[568],[592]],0x321241402431), ([[0],[244],[568],[592],[596]],0x431403421423412), ([[0],[244],[297],[568],[592]],0x431401120240412231), ([[0],[31],[444],[689]],0x321201130), ([[0],[195],[244],[568],[592]],0x321241401432), ([[0],[244],[568],[592],[645]],0x421431403321), ([[0],[244],[549],[568],[592]],0x420412431), ([[0],[244],[568],[592],[747]],0x421431403321), ([[0],[180],[444],[689]],0x320210231130), ([[240],[281],[564],[588]],0x320310120), ([[240],[251],[564],[588]],0x320310120), ([[0,89],[6,65,126,365],[158,212,218,302,488,541,601,662,668,751],[187,217,277,307,457,463,481,487,493,516,546,547,606,637,643,655,661,667,673,685,727,745,750],[188,278,517,577],[192,252,282,462,522,552,642,702,732],[247,446,576]],0x641431321241451504530360361534563543463423362642), ([[30,60,90,209,269,299,330,360,390,659,719],[62,92,241,271,362,392,691,721],[150,210,479,521,551,563,569,623,660,701,731,749,755],[159,219,339,399,458,530,548,602,638,669,710,728],[167,197,221,227,311,466,467,497,526,550,556,610,647,677],[171,351,411,470,512,542,554,614,650,681,692,722,740],[177,231,237,321,476,507,560,566,620,687,752],[185,215,275,305,491,514,544,574,604,635,653,665,683,725,754],[203,233,293,323,509,532,562,592,622,641,671,689,743],[249,279,358,418,448,519,549,578,657,699,729,747],[252,282,331,421,581,630,702,732],[347,437,597,646]],0xb64b54b65b266525929656a26725245a25725325025b24b2ba2b929829a2ab9b2ab02b3aa53a15561a218727a2a02), ([[150],[162],[440],[700]],0x321201230), ([[0],[165],[172],[312],[710]],0x321341403), ([[0],[12],[166],[429],[588]],0x210140431231301430340), ([[150],[298],[440],[700]],0x321201230), ([[150],[157],[312],[700]],0x320312201), ([[150],[312],[582],[604]],0x321302210310), ([[150],[312],[570],[700]],0x320312301201230), ([[150],[203],[312],[700]],0x320312201), ([[0],[169],[588],[710]],0x321302), ([[0],[155],[261],[478]],0x320210), ([[30],[155],[261],[478]],0x320210), ([[60],[324],[428],[486]],0x320210), ([[150],[155],[261],[478]],0x320210), ([[150],[256],[355],[473]],0x321201), ([[150],[256],[445],[473]],0x321201), ([[0],[241],[252],[439]],0x321302310), ([[150],[438],[527],[588]],0x310320), ([[240],[521],[667]],0x210), ([[240],[521],[624]],0x210), ([[0],[360],[461],[628]],0x320210), ([[0],[64],[248],[459]],0x320310), ([[0],[2],[152],[177],[268],[316],[479]],0x532302240452512503340432463653603), ([[0],[37],[162],[420],[484]],0x410431301120), ([[0],[7],[162],[479]],0x310120), ([[0],[9],[175],[440]],0x320210), ([[0],[9],[222],[257]],0x321201), ([[240],[337],[474]],0x210), ([[0],[153],[319],[517]],0x310120)]

def co5 : List (List (List ℕ) × ℕ) := [([[0],[153],[248],[319]],0x310120), ([[0],[153],[158],[319]],0x310120), ([[0],[153],[319],[577]],0x310120), ([[0],[153],[278],[319]],0x310120), ([[0],[153],[308],[319]],0x310120), ([[150],[263],[305]],0x210), ([[150],[276],[305]],0x210), ([[150],[305],[371]],0x210), ([[60],[156],[311]],0x210), ([[150],[161],[316],[445]],0x320312), ([[150],[186],[305]],0x210), ([[240],[438],[563]],0x210), ([[240],[438],[636]],0x210), ([[240],[281],[438]],0x210), ([[240],[438],[551]],0x210), ([[0],[162],[261],[429],[498]],0x410430423), ([[0],[153],[178],[261],[484]],0x321301340), ([[0],[82],[153],[178],[484]],0x321201140), ([[150],[186],[628]],0x210), ([[150],[216],[628]],0x210), ([[150],[371],[628]],0x210), ([[150],[281],[628]],0x210), ([[150],[191],[628]],0x210), ([[0],[151],[487],[629]],0x210230310), ([[0],[3],[151],[487],[569]],0x410130420), ([[0],[151],[487],[599]],0x210230310), ([[0],[3],[151],[487],[539]],0x410130420), ([[0],[3],[88],[300],[479]],0x421402431), ([[0],[151],[169],[719]],0x321301), ([[0],[153],[158],[494]],0x321201), ([[0],[9],[167],[312]],0x321301), ([[150],[256],[263],[431]],0x321301320), ([[0],[10],[80],[303]],0x320310), ([[0],[52],[155],[491],[670]],0x430410420), ([[0],[52],[155],[676]],0x310120231), ([[0],[52],[155],[537]],0x310120231), ([[0],[52],[155],[472]],0x310120231), ([[0],[52],[155],[491],[652]],0x430410420), ([[0],[52],[155],[502]],0x310120231), ([[0],[52],[155],[353],[491]],0x310340320), ([[150],[263],[557]],0x210), ([[0],[155],[537],[693]],0x321301120), ([[0],[155],[472],[693]],0x321301120), ([[0],[155],[502],[693]],0x321301120), ([[0],[7],[162],[323]],0x310120), ([[150],[491],[636]],0x210), ([[150],[389],[491]],0x210), ([[150],[491],[648]],0x210), ([[150],[491],[599]],0x210), ([[150],[491],[738]],0x210), ([[150],[371],[491]],0x210), ([[150],[354],[474]],0x210), ([[150],[474],[653]],0x210), ([[150],[444],[474],[481]],0x321301320120), ([[150],[474],[481],[574]],0x321302210310), ([[150],[474],[725]],0x210), ([[150],[245],[474],[481]],0x320310120), ([[150],[275],[474],[481]],0x320310120), ([[60],[421],[455],[492]],0x321201), ([[150],[474],[671]],0x210)]

def co6 : List (List (List ℕ) × ℕ) := [([[150],[474],[481],[604]],0x321302210310), ([[150],[305],[459],[496]],0x321201130), ([[0],[175],[469],[506]],0x321301), ([[150],[162],[456]],0x210), ([[0],[10],[454],[719]],0x210231301120230), ([[0],[153],[248],[441]],0x310120), ([[0],[9],[175],[691]],0x320210), ([[150],[445],[738]],0x210), ([[150],[445],[540]],0x210), ([[240],[447],[542],[699]],0x310120320210), ([[240],[447],[598],[636]],0x310120231301), ([[240],[290],[447],[699]],0x321302210), ([[30],[251],[300],[449]],0x321201), ([[30],[240],[431],[449]],0x310120231), ([[0],[252],[261],[429]],0x321301), ([[0],[155],[256],[453]],0x321302310), ([[0],[156],[445],[600]],0x321302), ([[0],[3],[61],[487]],0x310120), ([[0],[9],[88],[445]],0x320310), ([[0],[155],[261],[496]],0x320210), ([[0],[250],[454],[569]],0x320210), ([[0],[250],[454],[659]],0x320210), ([[0],[250],[454],[749]],0x320210), ([[150],[431],[449],[502]],0x310120), ([[0],[260],[588],[690]],0x321201), ([[0],[158],[440],[450]],0x320310), ([[0],[5],[249],[265],[267],[457]],0x430320312251241451501), ([[0],[2],[6],[262],[303],[306],[454]],0x650540534524412), ([[0],[2],[6],[213],[246],[262],[454]],0x543423523312361643403460624), ([[0],[3],[9],[265],[457]],0x310320240140), ([[0],[174],[426],[428],[521]],0x431403421), ([[0],[2],[166],[426],[428],[452],[481]],0x210251542412140451531523543504560), ([[0],[2],[8],[262],[264],[314],[454],[747]],0x750735503370740734723312271742704450560761754615671), ([[0],[2],[8],[250],[432],[434],[491]],0x632352503562615631602640), ([[0],[248],[430],[519]],0x320310), ([[0],[2],[8],[250],[432],[434],[467]],0x530523562615362602640), ([[0],[8],[250],[432],[434],[557]],0x521241402451501530), ([[150],[419],[491]],0x210), ([[0],[168],[509],[748]],0x320210), ([[150],[491],[700]],0x210), ([[150],[359],[491]],0x210), ([[450],[509],[587]],0x210), ([[0],[241],[259],[594],[629]],0x310340423412401), ([[240],[252],[427],[575]],0x320210), ([[240],[252],[587],[622]],0x321301302), ([[180],[252],[264],[587],[622]],0x430413421402), ([[30],[251],[263],[471],[586],[621]],0x432402450453514521502302), ([[210],[252],[264],[587],[622]],0x430413421402), ([[240],[252],[383],[575],[610]],0x432403410421), ([[180],[247],[259],[582],[617]],0x430413421402), ([[0],[84],[241],[479]],0x321302), ([[60],[181],[247],[265],[605]],0x210240412231), ([[60],[211],[247],[265],[605]],0x210240412231), ([[240],[252],[342],[527]],0x210230310), ([[30],[263],[353],[471],[621]],0x310321201240), ([[210],[276],[600]],0x210), ([[60],[167],[381],[605]],0x320312201), ([[0],[67],[256],[396]],0x210231), ([[0],[241],[479],[700]],0x321201), ([[210],[474],[695]],0x210)]

def co7 : List (List (List ℕ) × ℕ) := [([[240],[371],[478],[699]],0x310120230), ([[180],[259],[467],[718]],0x310120231), ([[0],[244],[519],[628]],0x310120230), ([[0],[180],[444],[622]],0x320210231130), ([[0],[31],[444],[622]],0x321201130), ([[150],[204],[434],[444]],0x321302), ([[150],[222],[456]],0x210), ([[0],[177],[249],[267]],0x310120), ([[60],[122],[156],[481]],0x310120), ([[0],[56],[447],[626]],0x320310120), ([[0],[33],[241],[624]],0x320310120), ([[0],[63],[241],[624]],0x320310120), ([[0],[241],[439],[624]],0x310320312), ([[0],[155],[248],[439]],0x321201), ([[0],[9],[167],[222]],0x321301), ([[30,179,209,239,323,479,509,622,659],[150,210,330,390,455,461,485,521,545,551,563,569,623,641,660,689,701,731,743,749,755],[156,629],[355,445,515,575,617,654,684,695]],0x310320312301120), ([[0],[244],[519],[568]],0x310120230), ([[150],[349],[562],[586]],0x321301120), ([[150],[409],[562],[586]],0x321301120231), ([[150],[439],[562],[586]],0x321301120), ([[0],[10],[259],[710]],0x210230231), ([[150],[204],[252],[444]],0x320310), ([[0,30,89,90,120,209,299,389],[4,34,63,94,124,183,273,363],[8,67,128,367],[31,61,91,180,240,270,331,361,391,630,690,720],[48,138,167,197,227,347,348,377,407,438,538,598,610,647,677,718],[159,219,339,399,458,464,470,488,494,530,542,548,554,560,602,638,668,669,722,728,752],[184,214,274,304,513,543,573,603,652,664,670,682,724,753],[200,260,290,650,710,740],[256,286,335,425,585,706,736],[450,540,564,750],[454,460,466,484,490,544,550,556,568,634,646,748,754]],0x9549159149614216313818434536535735839844524828548258a55a16a5a255929a55a4a75a878738278928123912919819689a6a79937893918a27a17752a92a89938908a678178a1a618404a18648a6a64), ([[0],[158],[259],[542]],0x310320210), ([[0],[166],[387],[550],[588]],0x321342413412401), ([[0],[87],[166],[550],[588]],0x321341423421402), ([[0],[166],[550],[581],[588]],0x430423412401), ([[0],[166],[267],[550],[588]],0x421432413401), ([[0],[166],[297],[550],[588]],0x432413412401), ([[0],[152],[590],[697]],0x321302), ([[0],[87],[166],[318],[588]],0x431421402), ([[0],[177],[249],[599]],0x321301320210), ([[30],[177],[249],[599]],0x321301), ([[0],[154],[256],[447],[576]],0x210240430432130320342), ([[150],[252],[371],[572]],0x320310312201), ([[60],[169],[241],[591]],0x321301320210), ([[0],[154],[256],[301],[576]],0x310341421), ([[60],[250],[324],[690]],0x321301), ([[30],[331],[599]],0x210), ([[0],[278],[289],[710]],0x321201230), ([[0],[259],[278],[710]],0x321201130), ([[270],[702],[731]],0x210), ([[270],[563],[702]],0x210), ([[210],[276],[708]],0x210), ([[0],[152],[265],[442],[588]],0x320340413321), ([[0],[86],[152],[442],[588]],0x310340423312), ([[0],[3],[155],[427],[445],[591]],0x430320240420412401251), ([[0],[152],[252],[424],[442],[588]],0x432402302310140450514341421), ([[0],[152],[424],[442],[588],[702]],0x320340413250530532513351), ([[0],[152],[421],[424],[442],[588]],0x420450514432302421), ([[0],[152],[331],[424],[442]],0x420230342412), ([[150],[666],[702]],0x210), ([[150],[636],[702]],0x210), ([[150],[648],[702]],0x210), ([[150],[702],[738]],0x210), ([[150],[349],[702]],0x210), ([[150],[409],[702]],0x210), ([[0],[250],[268],[590]],0x310321), ([[0],[246],[258],[598]],0x210130321), ([[150],[275],[312],[582]],0x320310120)]

def co8 : List (List (List ℕ) × ℕ) := [([[150],[312],[574],[582]],0x321302310210), ([[0],[80],[160],[322],[710]],0x430320240410), ([[0],[156],[318],[429],[588]],0x410120240430), ([[0],[9],[156],[318],[588]],0x420230340410), ([[150],[245],[312],[582]],0x321201130320), ([[0],[156],[318],[588],[701]],0x430423412), ([[0],[156],[318],[588],[623]],0x310120230340423), ([[0],[154],[160],[322],[710]],0x430320240410), ([[0],[156],[318],[588],[630]],0x320310210140430423), ([[0],[169],[637],[710]],0x321302), ([[0],[153],[447],[505]],0x310120), ([[0],[172],[430],[519]],0x320310120230), ([[60],[173],[431],[520]],0x210130321), ([[150],[191],[438],[527]],0x321201), ([[240],[521],[528]],0x210), ([[150],[419],[438],[527]],0x310321), ([[30],[250],[328],[531]],0x320210310), ([[150],[246],[438],[527]],0x210130320), ([[150],[438],[445],[527]],0x320210), ([[30],[168],[426],[504],[515]],0x430310120240410421), ([[150],[342],[438],[527]],0x320310), ([[150],[438],[527],[713]],0x320210), ([[150],[384],[438],[527]],0x320310), ([[60],[169],[427],[516]],0x210230), ([[150],[250],[438],[527]],0x210231), ([[150],[438],[449],[527]],0x321302310), ([[60],[250],[328],[531]],0x310320210312), ([[0],[151],[439],[528]],0x210230310120), ([[150],[371],[438],[527]],0x321201), ([[150],[438],[527],[700]],0x321302210), ([[150],[359],[438],[527]],0x321301320), ([[30],[151],[439],[528]],0x310120320210), ([[60],[246],[324],[527]],0x321302210), ([[0],[168],[426],[504],[515]],0x430310120240410421), ([[60],[263],[311],[460],[514]],0x310140420412321), ([[150],[432],[438],[527]],0x320310), ([[150],[263],[438],[527]],0x320310), ([[60],[156],[444],[533]],0x321301), ([[0],[155],[443],[532]],0x321301120), ([[60],[259],[307],[510]],0x210230310), ([[150],[367],[438],[527]],0x210130), ([[150],[438],[527],[696]],0x320310), ([[150],[355],[438],[527]],0x310120), ([[150],[402],[438],[527]],0x320310), ([[150],[438],[527],[533]],0x320210), ([[150],[204],[438],[527]],0x320310), ([[30],[155],[443],[532]],0x321301120), ([[150],[438],[527],[618]],0x320310), ([[150],[155],[443],[532]],0x310120), ([[150],[259],[438],[527]],0x321301120320), ([[150],[199],[438],[527]],0x321201130320), ([[150],[161],[449],[538]],0x321301120), ([[150],[229],[438],[527]],0x321201130320), ([[150],[379],[438],[527]],0x210231), ([[150],[409],[438],[527]],0x321201), ([[240],[521],[750]],0x210), ([[240],[487],[521]],0x210), ([[240],[521],[661]],0x210), ([[0],[88],[155],[443]],0x320210), ([[0],[61],[432],[480]],0x321201130)]

def co9 : List (List (List ℕ) × ℕ) := [([[0],[240],[432],[480]],0x321201130), ([[0],[249],[256],[453]],0x321201130), ([[0],[256],[292],[453]],0x321201230), ([[0],[256],[453],[591]],0x321301320), ([[0],[5],[367],[481]],0x320310), ([[0],[2],[5],[152],[158]],0x421402231), ([[0],[150],[205],[266],[314],[477],[512]],0x421231341401301140350460650520562542432), ([[0],[5],[155],[319],[517]],0x432402230312310341401430), ([[0],[2],[152],[177],[316],[479],[514]],0x642632643342412453503564), ([[30],[155],[443],[537]],0x310120), ([[150],[204],[532]],0x210), ([[0],[155],[443],[537]],0x310120), ([[60],[156],[538]],0x210), ([[30],[151],[439],[533]],0x310120), ([[60],[246],[324],[522]],0x320210), ([[150],[384],[532]],0x210), ([[150],[359],[532]],0x210), ([[30],[250],[328],[526]],0x320210), ([[150],[419],[532]],0x210), ([[0],[2],[152],[268],[316],[357],[479],[489]],0x542502230342412504530352563645605570), ([[0],[7],[162],[420],[474],[484]],0x510531341301140120), ([[0],[82],[268],[316],[479],[489]],0x410421251201150130), ([[0],[3],[158],[480]],0x320310120), ([[0],[2],[7],[12],[300],[696]],0x431423302240452), ([[0],[5],[158],[582]],0x321201), ([[0],[10],[160],[243],[441]],0x210240430432), ([[0],[10],[64],[160],[441]],0x310340420423), ([[0],[2],[7],[12],[259],[300]],0x543524502230352513423), ([[0],[241],[432],[439]],0x310120231302310), ([[0],[4],[12],[442],[479],[712]],0x530320310540312251140451531), ([[0],[2],[4],[12],[305],[442],[479]],0x540530520240452514460523342463431), ([[0],[12],[160],[248],[442],[496]],0x320240410451), ([[0],[12],[160],[243],[248],[496]],0x420230310351), ([[0],[12],[64],[160],[248],[496]],0x430320210251), ([[0],[5],[12],[160],[248],[496]],0x430310120251), ([[0],[7],[479],[526]],0x310120), ([[0],[2],[9],[312],[451]],0x421231302), ([[0],[2],[9],[282],[451]],0x421231302), ([[0],[9],[88],[451],[479]],0x320312241401120241402420), ([[0],[157],[440],[539]],0x320310), ([[0],[157],[180],[440]],0x320210), ([[0],[31],[157],[440]],0x310120), ([[0],[9],[88],[257],[479]],0x421231401120241402420), ([[60],[156],[421],[492]],0x321201), ([[0],[245],[267],[479]],0x310120), ([[0],[150],[155],[445],[486]],0x321302210231341), ([[240],[474],[731]],0x210), ([[240],[474],[701]],0x210), ([[0],[150],[445],[454],[486]],0x321302310321241), ([[0],[2],[9],[245],[457],[479]],0x310350140421), ([[0],[88],[266],[321]],0x321301), ([[240],[474],[551]],0x210), ([[240],[474],[521]],0x210), ([[150],[445],[486],[628]],0x310120), ([[150],[445],[486],[568]],0x320312), ([[150],[445],[478],[486]],0x310120), ([[30],[156],[421],[492]],0x321201), ([[150],[445],[486],[598]],0x310120), ([[150],[445],[486],[538]],0x320312), ([[0],[5],[150],[445],[486]],0x432312301120231)]

def co10 : List (List (List ℕ) × ℕ) := [([[0],[64],[150],[445],[486]],0x432312301120231), ([[0],[150],[243],[445],[486]],0x410420230432312341), ([[0],[88],[245],[479]],0x210230), ([[0],[3],[150],[158]],0x310120), ([[0],[88],[155],[479]],0x320210), ([[0],[2],[11],[88],[459]],0x410130321241421), ([[0],[11],[88],[150],[543]],0x432403420432320312341302), ([[0],[11],[88],[150],[513]],0x432403420432312341302), ([[0],[2],[11],[88],[189]],0x410130321241421), ([[0],[2],[11],[88],[639]],0x410130321241421), ([[0],[11],[88],[150],[741]],0x432403420432320312341423302), ([[0],[2],[11],[69],[88]],0x310140421231321), ([[0],[2],[11],[88],[369]],0x410130321241421), ([[0],[2],[11],[88],[590]],0x321201301140421240430), ([[0],[11],[88],[150],[291]],0x432403320312341423402), ([[0],[3],[31],[301]],0x320210130), ([[60],[156],[268]],0x210), ([[0],[153],[188],[319]],0x310120), ([[0],[39],[153],[243],[300],[319]],0x431423402250), ([[0],[153],[319],[547]],0x310120), ([[0],[153],[218],[319]],0x310120), ([[150],[161],[327],[706]],0x320210130), ([[150],[161],[327],[736]],0x320210130), ([[150],[161],[327],[502]],0x320210130), ([[0],[153],[243],[300],[319],[373]],0x532312301140), ([[0],[153],[193],[243],[300],[319]],0x432413401150), ([[0],[73],[153],[243],[300],[319]],0x431423402250), ([[0],[153],[319],[447]],0x310120), ([[0],[69],[153],[243],[300],[319]],0x431423402250), ([[0],[153],[319],[457]],0x310120), ([[0],[10],[153],[243],[300],[319]],0x431423402250), ([[150],[161],[327],[628]],0x320210130), ([[150],[161],[327],[568]],0x320210130), ([[0],[50],[159],[178],[325],[445]],0x531543403420), ([[150],[161],[327],[478]],0x320210130), ([[0],[153],[319],[607]],0x310120), ([[0],[153],[243],[300],[319],[702]],0x532312301140), ([[0],[153],[243],[300],[319],[522]],0x532312301140), ([[150],[161],[256],[327]],0x320310120231302310), ([[150],[161],[286],[327]],0x320312201130320310), ([[150],[161],[316],[327]],0x320312201130320310), ([[0],[75],[159],[178],[325],[445]],0x531543403420), ([[0],[44],[153],[243],[300],[319]],0x431423402250), ([[0],[14],[153],[243],[300],[319]],0x431423402250), ([[0],[88],[153],[243],[300],[319],[479]],0x431461601301320250), ([[0],[31],[271],[439]],0x320310120210), ([[150],[161],[214],[316]],0x210130321), ([[150],[154],[161],[316]],0x310120230312), ([[150],[161],[184],[316]],0x210130321), ([[0],[159],[314],[457]],0x321201130), ([[150],[161],[316],[483]],0x320310120231), ([[150],[161],[316],[543]],0x310120231), ([[150],[161],[316],[453]],0x320310120231), ([[150],[161],[316],[513]],0x310120231), ([[0],[159],[314],[637]],0x321201130), ([[150],[161],[316],[687]],0x320310120231), ([[150],[161],[316],[741]],0x320310120231), ([[150],[161],[316],[507]],0x320310120231), ([[150],[161],[316],[412]],0x320310120231), ([[0],[159],[314],[445],[547]],0x430310341410120241)]

def co11 : List (List (List ℕ) × ℕ) := [([[0],[159],[314],[445],[745]],0x431301340420120241), ([[0],[159],[295],[314],[445]],0x421401420120230), ([[150],[161],[316],[713]],0x321201130), ([[150],[161],[316],[384]],0x320312201130), ([[60],[158],[313],[324]],0x310120), ([[0],[159],[314],[445],[727]],0x431301340410120241421), ([[0],[159],[314],[445],[655]],0x420430310341421), ([[150],[161],[263],[316]],0x321301120), ([[60],[156],[167],[322]],0x310320312201), ([[0],[155],[166],[321]],0x320310), ([[150],[161],[316],[355]],0x320312), ([[30],[175],[300],[311]],0x320312201), ([[150],[161],[316],[402]],0x310120231), ([[150],[161],[316],[533]],0x310120231), ([[150],[161],[204],[316]],0x320312301120), ([[30],[155],[166],[321]],0x320310), ([[150],[161],[316],[447],[609]],0x320310341120241), ([[150],[161],[316],[447],[717]],0x320310341120241), ([[150],[161],[267],[316],[447]],0x321302301210140421420230), ([[150],[155],[166],[321]],0x320310), ([[60],[160],[171],[326]],0x310320), ([[0],[159],[314],[445],[720]],0x410430413321342241431421), ([[0],[164],[243],[300],[687]],0x432403320312240420), ([[0],[164],[243],[300],[483]],0x432403320312240420), ([[0],[33],[164],[243],[300],[319]],0x531503310510140431423), ([[0],[164],[243],[300],[639]],0x432403320312240420), ([[0],[164],[243],[300],[459]],0x432403320312240420), ([[0],[86],[159],[178],[314],[445]],0x532342402450520512210130351543), ([[150],[161],[316],[447],[467]],0x321201130341342403320), ([[0],[159],[314],[445],[645]],0x430320423312341241), ([[0],[33],[159],[314]],0x320210312), ([[0],[9],[88],[175]],0x320310), ([[0],[243],[358],[441],[479]],0x431403423412231), ([[0],[178],[247],[360],[445],[484]],0x431351523542502403420), ([[0],[156],[247],[445],[484]],0x420412431231321), ([[0],[243],[441],[479],[621]],0x431423302312421), ([[0],[243],[441],[479],[658]],0x321302342), ([[0],[243],[441],[479],[699]],0x320342413312421), ([[0],[243],[441],[479],[579]],0x321302342), ([[0],[159],[178],[247],[445],[626]],0x542412451524402430251), ([[0],[6],[247],[445],[484]],0x431401120231321), ([[240],[438],[755]],0x210), ([[0],[159],[178],[247],[445],[704]],0x542412451524402430251), ([[150],[249],[447],[486],[598]],0x321342403), ([[0],[159],[178],[247],[254],[445]],0x542512501241140431453524502530), ([[150],[249],[377],[447],[486]],0x431423402), ([[60],[163],[262],[430],[499]],0x410430423), ([[60],[260],[317],[428],[466]],0x431401420), ([[0],[58],[243],[319],[441]],0x321301201140120240420), ([[0],[88],[243],[319],[441]],0x431403401420310), ([[0],[178],[243],[441],[479]],0x432403413421231), ([[0],[211],[247],[445]],0x320210130320), ([[0],[153],[159],[178],[447]],0x431401420210140), ([[0],[153],[159],[457]],0x310120230), ([[0],[153],[159],[541]],0x320210130310), ([[0],[153],[159],[511]],0x320210130), ([[0],[153],[158],[294]],0x310120321), ([[0],[2],[5],[451],[603]],0x410120230342403413320421231), ([[0],[177],[436],[621]],0x310120), ([[0],[153],[300],[479],[601],[658]],0x321201341453403140410)]

def co12 : List (List (List ℕ) × ℕ) := [([[0],[153],[300],[479],[579],[601]],0x321201130351543503510), ([[0],[153],[442],[601]],0x310120230310), ([[150],[599],[628]],0x210), ([[30],[151],[629]],0x210), ([[0],[153],[288],[479],[601]],0x321241402230410), ([[0],[153],[258],[479],[601]],0x420230410), ([[150],[327],[526],[621]],0x310120231), ([[150],[327],[591],[628]],0x310120230), ([[150],[327],[556],[621]],0x310120231), ([[150],[327],[621],[736]],0x210130321), ([[0],[153],[447],[601]],0x310120), ([[0],[153],[248],[601]],0x310120), ([[0],[153],[412],[601]],0x320210130310), ([[150],[628],[738]],0x210), ([[150],[628],[636]],0x210), ([[0],[153],[588],[601]],0x320310), ([[0],[69],[153],[601]],0x320210231), ([[0],[153],[428],[601]],0x320310), ([[0],[84],[153],[300],[601]],0x321302210201140420), ([[150],[327],[561],[628]],0x210230), ([[150],[327],[621],[628]],0x320210), ([[0],[153],[577],[601]],0x310120), ([[150],[359],[628]],0x210), ([[150],[327],[555],[628]],0x321301), ([[150],[327],[621],[754]],0x310321), ([[150],[327],[568],[621]],0x210231), ([[0],[153],[278],[601]],0x310120), ([[0],[153],[352],[601]],0x310120230310), ([[150],[628],[648]],0x210), ([[150],[628],[666]],0x210), ([[0],[153],[528],[601]],0x320310), ([[0],[50],[325],[619]],0x320210130320), ([[0],[153],[601],[607]],0x310120), ([[0],[153],[308],[601]],0x310120), ([[150],[256],[327],[621]],0x320210231), ([[150],[286],[327],[621]],0x320210231), ([[0],[153],[164],[601]],0x310120230310), ([[150],[241],[439],[624]],0x321302), ([[0],[50],[175],[619]],0x320210), ([[0],[164],[303],[601]],0x320210231), ([[0],[153],[175],[686]],0x310320), ([[0],[158],[303],[494]],0x321201), ([[0],[158],[213],[494]],0x321201), ([[0],[5],[153],[178],[248]],0x432402410120240), ([[0],[5],[153],[178],[447]],0x432402410120240), ([[0],[5],[153],[161],[178],[430]],0x531501520542), ([[0],[5],[153],[178],[261]],0x432402410), ([[0],[5],[82],[153],[178]],0x210230342), ([[0],[3],[8],[303],[308],[325]],0x510531503510120231302340), ([[0],[5],[67],[153],[161],[178]],0x421431423412201130320352), ([[0],[5],[153],[178],[246]],0x430423402210140420), ([[0],[5],[153],[445],[484]],0x320210130340413), ([[0],[5],[69],[300],[305]],0x421201130321432), ([[0],[153],[178],[430],[484]],0x321301340), ([[0],[153],[158],[259]],0x310120), ([[0],[175],[178],[429],[476]],0x421201401130), ([[0],[175],[178],[429],[500]],0x421201401130), ([[0],[73],[259],[300],[303]],0x431403401420), ([[0],[164],[259],[300],[303]],0x431403401420), ([[0],[14],[159],[162],[443]],0x321302210241)]

def co13 : List (List (List ℕ) × ℕ) := [([[0],[88],[259],[300],[303],[479]],0x410431351501420), ([[0],[9],[162],[616]],0x321201), ([[0],[80],[436],[499]],0x321201), ([[0],[52],[155],[168],[173]],0x410120241430), ([[0],[155],[168],[323]],0x320310), ([[0],[52],[155],[173],[491]],0x310120231340), ([[210],[258],[481],[498]],0x310120), ([[240],[282],[480]],0x210), ([[180],[258],[481],[498]],0x310120), ([[30],[431],[453],[466]],0x310120), ([[60],[258],[481],[498]],0x310120), ([[180],[432],[454],[467]],0x210130), ([[240],[372],[480],[493]],0x310120), ([[150],[215],[263],[486]],0x321201), ([[150],[263],[275]],0x210), ([[150],[185],[263],[486]],0x321201), ([[150],[263],[486],[665]],0x321301), ([[150],[263],[486],[628]],0x310321302), ([[150],[263],[725]],0x210), ([[150],[263],[486],[635]],0x321301), ([[150],[263],[695]],0x210), ([[150],[263],[486],[647]],0x321301), ([[150],[263],[486],[598]],0x310321302), ([[150],[263],[486],[737]],0x321301), ([[150],[162],[245],[498]],0x320210), ([[150],[263],[348],[486]],0x210231), ([[150],[228],[263],[486]],0x321201), ([[150],[263],[408],[486]],0x210231), ([[150],[263],[318],[486]],0x321201), ([[60],[163],[246],[324]],0x321301320), ([[30],[155],[316],[443]],0x321201130), ([[0],[155],[316],[443]],0x321201130), ([[150],[263],[425],[431]],0x321302210310), ([[150],[161],[263],[425]],0x320310321120), ([[0],[2],[157],[263],[695]],0x310120140431321), ([[0],[2],[157],[293],[695]],0x310120140431321), ([[0],[2],[157],[323],[575]],0x310120140421), ([[0],[2],[84],[157],[695]],0x310120140421231), ([[0],[2],[37],[323],[575]],0x310120140420230), ([[0],[2],[7],[323],[472],[575]],0x420210130150520230), ([[0],[82],[155],[316]],0x310120), ([[0],[155],[436],[603]],0x310120231), ([[0],[155],[436],[543]],0x321201130), ([[0],[155],[436],[453]],0x310120231), ([[0],[155],[436],[573]],0x310120231302310), ([[0],[155],[436],[513]],0x310120231302310), ([[0],[32],[252],[323]],0x210130320312), ([[0],[155],[436],[711]],0x320310120231), ([[0],[155],[436],[741]],0x320310120231), ([[0],[155],[436],[507]],0x320310120231), ([[0],[62],[252],[323]],0x210130), ([[0],[57],[155],[436]],0x310120), ([[0],[155],[291],[436]],0x320210), ([[0],[48],[162],[429],[498]],0x420430413), ([[0],[78],[162],[429],[498]],0x420430413), ([[0],[51],[259],[316],[465]],0x421402430), ([[0],[7],[169],[436],[505]],0x421431403), ([[0],[82],[162],[429],[498]],0x420430413), ([[0],[81],[259],[316],[465]],0x421402430), ([[0],[38],[162],[429],[498]],0x431403420)]

def co14 : List (List (List ℕ) × ℕ) := [([[0],[11],[173],[440],[509]],0x421431403), ([[0],[41],[259],[316],[465]],0x430420412), ([[150],[155],[246],[491]],0x310120230), ([[150],[155],[491],[696]],0x310120320), ([[150],[155],[445],[491]],0x320210130), ([[150],[155],[355],[491]],0x320210130), ([[60],[151],[156],[492]],0x321201), ([[30],[155],[160],[496]],0x321201130), ([[60],[319],[324],[468]],0x321201230), ([[150],[155],[422],[491],[708]],0x410130421), ([[150],[155],[422],[491],[588]],0x431403410421130), ([[150],[155],[491],[618]],0x310120320), ([[150],[155],[160],[496]],0x321201130), ([[150],[155],[491],[603]],0x310120), ([[150],[155],[491],[543]],0x321302), ([[150],[155],[453],[491]],0x310120), ([[30],[151],[156],[492]],0x321201), ([[150],[155],[491],[573]],0x310120), ([[150],[155],[491],[513]],0x321302), ([[60],[321],[326],[470]],0x321201), ([[60],[268],[509]],0x210), ([[0],[157],[438],[509]],0x310120231), ([[0],[250],[291],[454]],0x320210), ([[0],[250],[261],[454]],0x210230), ([[240],[337],[481]],0x210), ([[0],[250],[454],[491],[599]],0x320210340), ([[0],[249],[438],[472],[509]],0x421401231420), ([[150],[474],[497]],0x210), ([[150],[467],[474]],0x210), ([[0],[7],[162],[509]],0x310120), ([[60],[211],[455],[492]],0x321201), ([[60],[331],[455],[492]],0x321201), ([[60],[391],[455],[492]],0x321201), ([[60],[191],[455],[492]],0x310120), ([[60],[221],[455],[492]],0x310120), ([[270],[485],[587]],0x210), ([[450],[659],[713]],0x210), ([[180],[485],[587]],0x210), ([[450],[713],[749]],0x210), ([[450],[503],[575]],0x210), ([[450],[713],[737]],0x210), ([[450],[707],[713]],0x210), ([[450],[677],[713]],0x210), ([[450],[647],[713]],0x210), ([[450],[587],[713]],0x210), ([[450],[527],[713]],0x210), ([[360],[455],[718]],0x210), ([[0],[9],[162],[526]],0x321201), ([[150],[261],[316],[508]],0x210130), ([[150],[261],[316],[454]],0x210130), ([[150],[155],[261],[316]],0x320210), ([[150],[261],[316],[742]],0x210130), ([[150],[261],[316],[544]],0x210130), ([[150],[215],[261],[316]],0x320210), ([[150],[261],[316],[712]],0x210130), ([[150],[261],[316],[604]],0x210130), ([[0],[247],[335],[424],[509],[575]],0x420210140451531321241231), ([[150],[246],[438],[497]],0x321301120), ([[240],[242],[262],[449]],0x321302), ([[240],[242],[449],[517]],0x210130)]

def co15 : List (List (List ℕ) × ℕ) := [([[240],[242],[449],[686]],0x320312), ([[30],[240],[251],[449]],0x321201130), ([[240],[249],[438],[447]],0x320310), ([[0],[155],[250],[496]],0x320310), ([[0],[159],[252],[261]],0x321201), ([[60],[178],[437],[485]],0x310120231302), ([[150],[245],[439],[487]],0x321302210130321301), ([[150],[275],[439],[487]],0x321302210130321301), ([[150],[256],[305],[453]],0x321301201230310320), ([[150],[439],[444],[624]],0x321302301), ([[0],[240],[622],[695]],0x310120321), ([[150],[252],[439],[604]],0x321301201), ([[0],[177],[249],[436]],0x310120), ([[150],[245],[252],[439]],0x210231302), ([[150],[261],[305],[472]],0x310120), ([[150],[261],[275],[472]],0x310120231), ([[150],[215],[261],[472]],0x320210), ([[150],[185],[261],[472]],0x320210231), ([[150],[155],[261],[472]],0x320210), ([[0],[73],[159],[443],[498]],0x410120231), ([[0],[159],[432],[434],[443],[498]],0x431301350120241520), ([[0],[159],[342],[434],[443],[498]],0x431301350520120241), ([[0],[159],[434],[443],[498],[532]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[671]],0x540420210231140451531), ([[0],[159],[434],[443],[491],[498]],0x321201250512531501540), ([[0],[159],[434],[443],[498],[592]],0x321201240150531541401450), ([[0],[159],[434],[443],[498],[641]],0x321201240452512541401450531), ([[0],[159],[421],[443],[498]],0x420410421120231), ([[0],[159],[348],[434],[443],[498]],0x431301350513541501520), ([[0],[159],[434],[443],[498],[677]],0x321201240450140451531), ([[0],[159],[434],[443],[498],[647]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[562]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[754]],0x321201240450140451531), ([[0],[159],[434],[443],[498],[665]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[719]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[659]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[749]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[622]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[689]],0x321201240412431401450), ([[0],[159],[434],[443],[485],[498]],0x321201250512531501540), ([[0],[159],[360],[434],[443],[498]],0x532312251541201), ([[0],[159],[330],[434],[443],[498]],0x431301320352513541501520), ([[0],[159],[390],[434],[443],[498]],0x431301320352513541501520), ([[0],[88],[245],[319],[465]],0x410430423310), ([[0],[8],[167],[421],[442],[506]],0x432412451524532512501), ([[0],[67],[245],[254],[319],[465]],0x432403310450524510351501), ([[0],[159],[434],[438],[443],[498]],0x421201250512541501530), ([[0],[159],[434],[443],[498],[538]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[598]],0x321201240412431401450), ([[0],[159],[434],[443],[478],[498]],0x321201250512531501540), ([[0],[159],[434],[443],[498],[568]],0x321201240412431401450), ([[0],[159],[434],[443],[498],[628]],0x321201240412431401450), ([[0],[159],[170],[434],[443],[498]],0x431301350513541501520), ([[0],[159],[434],[443],[498],[613]],0x321201230140431450350513), ([[0],[50],[159],[434],[443],[498]],0x432302350523542502510), ([[0],[159],[350],[434],[443],[498]],0x431301350513541501520), ([[0],[159],[434],[443],[498],[691]],0x210240412231401450), ([[0],[10],[169],[423],[444],[508]],0x432412451524532512501), ([[0],[69],[245],[254],[319],[465]],0x432403350543524504510), ([[0],[159],[241],[434],[443],[498]],0x431301320150541520)]

def co16 : List (List (List ℕ) × ℕ) := [([[0],[159],[434],[498],[500]],0x421231301340413140), ([[0],[159],[230],[434],[443],[498]],0x431301350513541501520), ([[0],[159],[434],[498],[680]],0x430310321241140), ([[0],[39],[245],[254],[319],[465]],0x432403350543524504510), ([[0],[159],[410],[434],[443],[498]],0x431301350513541501520), ([[0],[159],[434],[498],[511]],0x421231301340140), ([[0],[159],[443],[476],[498]],0x431403410421130), ([[0],[158],[245],[254],[319],[465]],0x432403350543524504510), ([[0],[159],[443],[498],[506]],0x430310321140), ([[0],[159],[177],[443],[498]],0x421402410431120), ([[0],[88],[159],[434],[443],[498]],0x432302350523542502510), ([[0],[14],[243],[252],[490]],0x320312241), ([[0],[14],[175],[420],[429],[541]],0x431403450520), ([[0],[14],[243],[252],[724]],0x320312241), ([[0],[14],[175],[420],[429],[739]],0x431403450520), ([[0],[14],[243],[252],[694]],0x320312241), ([[0],[14],[175],[289],[420],[429]],0x541504530320), ([[0],[14],[175],[333],[420],[429]],0x541504510130320250), ([[0],[14],[175],[420],[429],[662]],0x431403410150520240), ([[0],[14],[175],[420],[429],[632]],0x431403410150520240), ([[0],[14],[175],[420],[429],[547]],0x431403410150520240), ([[0],[14],[175],[420],[429],[751]],0x431403410150520240), ([[0],[14],[175],[277],[420],[429]],0x541504510130320250), ([[0],[14],[175],[420],[429],[447],[484]],0x431403450520562642605), ([[0],[14],[175],[420],[429],[727]],0x431403410150520240), ([[0],[14],[175],[420],[429],[559]],0x431403410150520240), ([[0],[14],[175],[420],[429],[484],[704]],0x650625502602610140430413240), ([[0],[14],[175],[420],[429],[484],[607]],0x651625502560640430413605620240), ([[0],[14],[175],[420],[429],[517]],0x431403450520), ([[0],[14],[175],[420],[429],[686]],0x431403450520), ([[0],[14],[175],[420],[429],[697]],0x431403450520), ([[0],[14],[175],[420],[429],[619]],0x431403450520), ([[0],[14],[175],[420],[429],[487]],0x431403450520240), ([[0],[14],[175],[420],[429],[721]],0x431403450520240), ([[0],[14],[175],[420],[429],[667]],0x431403450520240), ([[0],[14],[175],[420],[429],[649]],0x431403450520240), ([[0],[14],[175],[420],[429],[484],[577]],0x652602502630613653605240), ([[0],[14],[175],[420],[429],[528]],0x431403450520240), ([[0],[14],[175],[199],[420],[429]],0x541504530320250), ([[0],[14],[175],[423],[429]],0x310320240), ([[0],[14],[175],[429],[523]],0x410420230), ([[0],[14],[175],[429],[583]],0x410420230), ([[0],[14],[175],[429],[463]],0x410420230), ([[0],[14],[175],[429],[553]],0x410420230), ([[0],[14],[155],[243],[317]],0x210241431), ([[0],[14],[175],[429],[493]],0x410420230), ([[0],[14],[175],[429],[469]],0x410420230), ([[0],[14],[175],[254],[429],[484]],0x530523502302310240), ([[0],[14],[164],[175],[429],[484]],0x520532503302210340), ([[0],[11],[261],[465],[754]],0x421401130321340420432), ([[0],[11],[261],[465],[562]],0x430310140420412431321), ([[0],[11],[226],[426],[438],[509]],0x431421321251502241432402250540), ([[0],[11],[261],[579]],0x321302), ([[0],[261],[465],[748]],0x310321), ([[0],[261],[465],[658]],0x321301), ([[0],[261],[465],[628]],0x321301120230), ([[0],[261],[465],[568]],0x310321), ([[0],[261],[465],[478]],0x321301), ([[0],[11],[243],[261],[388]],0x432413403), ([[0],[261],[298],[465]],0x210231)]

def co17 : List (List (List ℕ) × ℕ) := [([[0],[208],[261],[465]],0x210231), ([[0],[11],[243],[245],[261],[465],[719]],0x632603302310160641240604450510160541), ([[0],[11],[261],[465],[689]],0x430310140431321), ([[0],[11],[261],[465],[622]],0x430310321140), ([[0],[155],[427],[443],[445]],0x432302310413240410130), ([[0],[88],[155],[261]],0x310320), ([[0],[3],[6],[159],[487]],0x431403310321140), ([[0],[3],[8],[487],[660]],0x432402410130), ([[0],[3],[8],[210],[487]],0x432302210231310301140), ([[0],[3],[8],[480],[487]],0x410130320), ([[0],[3],[240],[487]],0x310120), ([[0],[3],[8],[487],[515]],0x410130420), ([[0],[3],[8],[487],[684]],0x410130420), ([[0],[3],[262],[509]],0x320210130231), ([[0],[2],[5],[8],[27],[262],[264]],0x641601631321302120240412241451564), ([[0],[3],[6],[70],[432],[434],[487]],0x421402210231352543463624432632613160), ([[0],[2],[5],[8],[264],[447]],0x543504523302250520512), ([[0],[3],[6],[61],[452]],0x430420410413210241130), ([[0],[260],[271],[588]],0x321301), ([[0],[2],[262],[264],[333],[590]],0x543423523352503340420452504250512), ([[0],[260],[361],[588]],0x321301), ([[0],[2],[262],[264],[423],[590]],0x420430350543423352452504503523250512), ([[0],[2],[153],[426],[428],[710]],0x432312241412451504), ([[0],[2],[262],[264],[590],[626]],0x543523342403350520502240412), ([[0],[260],[588],[631]],0x320310321), ([[0],[260],[588],[721]],0x321201), ([[0],[2],[262],[264],[590],[704]],0x543523342403350520423240412), ([[0],[260],[582],[588]],0x321301), ([[0],[2],[254],[262],[264],[590]],0x320240450524432453504534302350513), ([[0],[2],[182],[428],[710]],0x421231301140421), ([[0],[5],[265],[267],[457],[593]],0x310341453503523514512401), ([[0],[2],[262],[519],[590]],0x430320210140430), ([[0],[2],[86],[262],[264],[454],[590]],0x410460614421621150520512521231342463604634613), ([[0],[260],[588],[733]],0x321201), ([[0],[2],[8],[262],[264],[360],[454],[590]],0x764734754705524502562605670706710150713), ([[0],[260],[553],[588]],0x321301), ([[0],[260],[283],[588]],0x321301), ([[0],[2],[8],[262],[581],[590]],0x320342413403402350513), ([[0],[2],[262],[539],[590]],0x420230312), ([[0],[2],[262],[590],[719]],0x421402230), ([[0],[2],[262],[590],[678]],0x421402230312), ([[0],[2],[262],[590],[611]],0x421402230312), ([[0],[260],[588],[612]],0x321201), ([[0],[165],[428],[710]],0x321302), ([[0],[260],[349],[588]],0x321301), ([[0],[169],[260],[588]],0x321302), ([[0],[49],[260],[588]],0x321302), ([[0],[11],[241],[599]],0x321302), ([[0],[181],[260],[588]],0x321302), ([[0],[246],[450],[588]],0x320210130), ([[0],[250],[388],[590]],0x310321302), ([[0],[4],[151],[440]],0x320210), ([[0],[2],[153],[426],[428],[436],[444]],0x652615531321362642654504), ([[0],[2],[246],[254],[262],[264],[483]],0x432302350560625642432413), ([[0],[6],[246],[254],[262],[264],[459]],0x621241462652605530320342412), ([[0],[2],[33],[426],[428],[436],[444]],0x532312261362642654504), ([[0],[2],[182],[426],[428],[436],[444]],0x652615531321352362642654504), ([[0],[6],[246],[254],[262],[264],[519]],0x621241462652635605530320342412), ([[0],[2],[246],[254],[262],[264],[297]],0x320350560635625642342432413), ([[0],[2],[246],[254],[262],[264],[747]],0x320350560625642635342432413)]

def co18 : List (List (List ℕ) × ℕ) := [([[0],[6],[246],[254],[262],[264],[549]],0x621241462652605530635320342412), ([[30],[242],[250],[252],[324]],0x421401130), ([[0],[2],[213],[426],[428],[436],[444]],0x621231352362642654504), ([[0],[2],[246],[254],[262],[264],[687]],0x320350560625642635342432413), ([[0],[6],[246],[254],[262],[264],[639]],0x621241462652605530635320342412), ([[0],[2],[58],[246],[254],[262],[264]],0x320240460620642632352543514), ([[0],[2],[246],[254],[262],[264],[358]],0x320350560625642342432413635), ([[0],[6],[246],[254],[262],[264],[699]],0x621241462652605530320342412635), ([[60],[242],[250],[252],[324]],0x421401130), ([[0],[2],[207],[246],[254],[262],[264]],0x430460620632352642453543514), ([[0],[2],[246],[254],[262],[264],[657]],0x642652605530320342432413635), ([[0],[6],[246],[254],[262],[264],[729]],0x621241462652605530320342412635), ([[0],[2],[177],[246],[254],[262],[264]],0x642602632352634453543514), ([[0],[2],[246],[254],[262],[264],[620]],0x653625642605530320523342432413), ([[30],[155],[437],[439],[447]],0x420410431), ([[0],[5],[249],[257],[265],[267]],0x540420432413), ([[0],[2],[6],[254],[262],[306],[539]],0x632603342403350543643460614), ([[0],[2],[6],[254],[262],[306],[719]],0x632603342403350543643413460614), ([[0],[4],[9],[252],[304]],0x432412231302), ([[150],[432],[434],[442],[670]],0x320310341), ([[150],[432],[434],[442],[652]],0x320310341), ([[150],[353],[432],[434],[442]],0x430420412), ([[150],[432],[434],[442],[531]],0x320310341), ([[150],[202],[432],[434],[442]],0x430420412), ([[30],[157],[439],[441],[449]],0x431421402), ([[150],[432],[434],[442],[496]],0x320310341), ([[150],[432],[434],[442],[472]],0x320310341), ([[150],[157],[439],[441],[449]],0x431421402), ([[0],[4],[211],[244],[252],[260],[262]],0x531543423362602210241), ([[0],[2],[8],[264],[266],[308],[456],[485]],0x421201271751501471754735723762702160670620), ([[0],[2],[8],[264],[266],[308],[456],[461]],0x521241271751561541471754735723702), ([[0],[2],[8],[264],[308],[390],[456]],0x543514431301120524251562502160650620), ([[0],[2],[8],[264],[308],[456],[521]],0x643614623431361621251602), ([[0],[2],[8],[264],[266],[308],[456],[749]],0x751701120241501471754735271725762702160670620), ([[0],[2],[8],[264],[266],[308],[456],[551]],0x751701120241501471754735160670620271724723702), ([[0],[2],[8],[264],[308],[360],[456]],0x410451504534523562502160650620), ([[0],[248],[264],[266],[511]],0x421402210241431), ([[0],[2],[8],[264],[308],[456],[581]],0x410461604634623602150560520), ([[0],[2],[6],[262],[264],[306],[327],[454]],0x650640654635613671726), ([[0],[2],[5],[24],[174],[428],[481]],0x530523362643624602250512360261620), ([[0],[244],[260],[262],[537]],0x421402431), ([[0],[2],[166],[286],[426],[428],[506]],0x321301120341241461634653605), ([[0],[2],[8],[264],[344],[521]],0x541534513341321251502), ([[0],[2],[8],[264],[344],[581]],0x541534523502), ([[0],[6],[260],[262],[342],[452],[543]],0x651601130340350560620), ([[0],[2],[8],[262],[264],[344],[551]],0x531523362613651645624602), ([[0],[6],[260],[262],[342],[459]],0x530340310150520), ([[0],[2],[8],[262],[264],[344],[719]],0x654624602230635342453513563360613), ([[0],[2],[8],[262],[264],[344],[611]],0x620642654635513613), ([[0],[2],[166],[426],[428],[481],[506]],0x621642412461631321251643502560604), ([[0],[2],[8],[262],[264],[314],[719]],0x650645624602230342453635513503360613), ([[0],[2],[6],[250],[254],[273],[434]],0x431403460650453513615521542), ([[0],[2],[6],[159],[250],[254],[434]],0x610650150540534423412513521231352), ([[0],[2],[6],[250],[254],[434],[602]],0x643403450560623312614421261625642), ([[0],[2],[6],[250],[254],[434],[572]],0x632312261631653503625642), ([[0],[2],[6],[250],[254],[396],[434]],0x610640140430413453524514), ([[0],[2],[6],[250],[254],[366],[434]],0x610640140430413453524514), ([[0],[2],[8],[250],[254],[432],[434],[725]],0x763603623726642612271241472714702750), ([[0],[2],[6],[250],[254],[434],[527]],0x531341453503563625), ([[0],[2],[6],[250],[254],[434],[587]],0x531341453503563625)]

def co19 : List (List (List ℕ) × ℕ) := [([[0],[2],[6],[94],[250],[254],[434]],0x650610150540514534423352), ([[0],[2],[8],[11],[254],[432],[434]],0x640620230350632653342450534413), ([[0],[180],[246],[600]],0x310120230), ([[0],[2],[6],[250],[273],[434],[487]],0x543503413514421462604), ([[0],[2],[6],[159],[250],[434],[487]],0x543504423412231523362613), ([[0],[2],[6],[250],[434],[487],[602]],0x643403623312261624652605), ([[0],[2],[6],[250],[434],[487],[572]],0x632312261631643403624652605), ([[0],[2],[8],[262],[264],[446],[539]],0x532503360620642563632613), ([[0],[2],[6],[250],[434],[487],[587]],0x543513341403463624), ([[0],[2],[6],[94],[250],[434],[487]],0x540534503510340160640634423362603), ([[0],[156],[180],[600]],0x320210130), ([[0],[6],[252],[260],[262],[452],[543]],0x651601140420460630), ([[0],[2],[8],[254],[262],[264],[551]],0x642432362653613602), ([[0],[6],[252],[260],[262],[459]],0x540420410150530), ([[0],[2],[8],[254],[264],[521]],0x543513523502), ([[0],[40],[252],[260],[262]],0x320312241), ([[150],[246],[438],[491]],0x210130), ([[150],[438],[445],[491]],0x320210), ([[0],[8],[176],[487],[660]],0x320340240410431), ([[0],[8],[176],[480],[487]],0x420430230310), ([[30],[250],[328],[472]],0x320210), ([[60],[246],[324],[468]],0x320210), ([[0],[8],[176],[487],[515]],0x420230340410), ([[0],[168],[509],[688]],0x320210), ([[0],[168],[509],[658]],0x320210), ([[0],[8],[176],[487],[755]],0x320340240410431321), ([[0],[8],[176],[487],[684]],0x320340240410), ([[30],[151],[439],[492]],0x310120), ([[0],[155],[443],[496]],0x310120), ([[0],[168],[509],[519]],0x320210), ([[0],[168],[509],[579]],0x320210), ([[0],[8],[176],[432],[434],[557]],0x421451501530), ([[0],[8],[159],[176],[432],[434],[487]],0x630350650510521542520240412261631), ([[150],[438],[491],[696]],0x320310), ([[150],[355],[438],[491]],0x310120), ([[30],[155],[443],[496]],0x310120), ([[150],[438],[491],[618]],0x320310), ([[150],[155],[443],[496]],0x310120), ([[150],[161],[449],[502]],0x310120), ([[0],[8],[159],[432],[434],[446],[487]],0x650640540410421432420230312261651), ([[0],[8],[250],[454],[545]],0x321341241401430), ([[0],[8],[250],[454],[461]],0x421231341401), ([[0],[8],[250],[454],[521]],0x421231341401), ([[0],[8],[250],[454],[755]],0x321341241401430320), ([[0],[8],[250],[454],[551]],0x421231341401), ([[0],[8],[250],[262],[264],[678]],0x320350510541), ([[0],[8],[66],[264],[327]],0x430410413421), ([[0],[8],[66],[454],[461]],0x321341401), ([[0],[8],[66],[454],[521]],0x321341401), ([[0],[8],[66],[454],[749]],0x431401120230340), ([[0],[8],[66],[454],[551]],0x321341401), ([[0],[8],[264],[596],[620]],0x310320342240432312), ([[0],[8],[262],[264],[539],[620]],0x530523512231342), ([[0],[8],[262],[264],[620],[678]],0x430423412231352), ([[0],[88],[424],[426],[509],[600]],0x542532512501513541514401), ([[0],[8],[188],[432],[487],[642]],0x530520512541), ([[0],[8],[188],[434],[487],[636]],0x530520510523542512), ([[0],[88],[322],[509]],0x321301), ([[0],[86],[319],[463]],0x320210231), ([[450],[509],[527]],0x210)]

def co20 : List (List (List ℕ) × ℕ) := [([[0],[249],[267],[457],[572],[607]],0x430453524512501120), ([[0],[579],[659]],0x210), ([[0],[244],[256],[509],[579]],0x431301401120340), ([[0],[155],[432],[444],[719]],0x431301403320140), ([[0],[244],[297],[579]],0x321301120230), ([[0],[31],[444],[719]],0x321302210130), ([[0],[11],[244],[256],[579]],0x421402230), ([[0],[41],[244],[256],[579]],0x421402230), ([[0],[78],[432],[444],[719]],0x431403320), ([[60],[328],[337],[455]],0x310120231), ([[60],[337],[455],[484]],0x321301320120), ([[60],[337],[460],[605]],0x321201230130312), ([[60],[161],[337],[455]],0x321201230130), ([[30],[149],[291],[508]],0x320210), ([[60],[337],[419],[455]],0x321201130), ([[0],[62],[339],[457]],0x310120231230), ([[60],[337],[520],[605]],0x310120), ([[60],[191],[337],[455]],0x310120230), ([[60],[298],[337],[455]],0x321201130), ([[60],[337],[455],[748]],0x321301320120), ([[60],[337],[550],[605]],0x320210130312), ([[60],[221],[337],[455]],0x320210130), ([[0],[69],[244],[256],[614],[697]],0x541534423452512502532503510), ([[60],[337],[605],[610]],0x321302), ([[0],[69],[244],[256],[418]],0x320240412401410), ([[60],[247],[265],[337],[391],[605]],0x541501140421432302340), ([[60],[193],[265],[337],[605]],0x420432230312341), ([[0],[43],[69],[256],[346],[464]],0x532513541421201), ([[0],[46],[140],[282],[432],[499]],0x542514531321201352), ([[0],[241],[331],[479]],0x321301), ([[180],[252],[264],[354],[622]],0x321301340), ([[0],[249],[267],[339],[457],[607]],0x510530340120), ([[0],[66],[485],[539]],0x210130320), ([[150],[435],[447],[491],[502]],0x321302240), ([[240],[252],[443],[460],[471]],0x310321320210241), ([[0],[244],[256],[297],[475]],0x421431403320321), ([[240],[338],[628],[684]],0x321201230), ([[0],[175],[244],[256],[354]],0x320240410130341), ([[0],[244],[256],[354],[539]],0x210130340), ([[0],[249],[267],[457],[708]],0x431401120), ([[240],[478],[628],[699],[743]],0x420430310413), ([[240],[478],[628],[641],[699]],0x410130320), ([[0],[15],[241],[259],[463],[613],[629]],0x641651605645634623602), ([[0],[7],[244],[256],[478],[614],[628]],0x651605540645524532513321), ([[0],[244],[249],[478],[628]],0x310120231240), ([[0],[244],[478],[519]],0x210130320), ([[0],[244],[478],[699]],0x210130321320), ([[0],[240],[444],[485],[622]],0x320210231140), ([[0],[180],[444],[485]],0x320210231130), ([[0],[244],[358],[478]],0x310120231230), ([[0],[31],[444],[485]],0x321201130), ([[0],[244],[256],[279],[478],[614],[628]],0x652605540645514521532), ([[240],[252],[474],[610],[725]],0x431301320342), ([[0],[244],[256],[478],[578],[614],[628]],0x652615542605530), ([[240],[252],[474],[610],[653]],0x431301320342), ([[0],[249],[485],[622]],0x210130), ([[0],[244],[256],[387],[478],[614],[628]],0x652605540645514521532), ([[180],[247],[259],[451],[617]],0x430413421402), ([[0],[5],[245],[263],[603],[617]],0x543514504403320240410130341), ([[0],[84],[425],[443],[603],[617]],0x542514504502230350510120251231)]

def co21 : List (List (List ℕ) × ℕ) := [([[0],[155],[263],[603],[617]],0x431423302210241431403310), ([[0],[11],[244],[388],[628]],0x432312302240), ([[0],[263],[425],[603],[617]],0x432413403402410120210241231), ([[0],[11],[88],[244],[628]],0x432312302), ([[0],[67],[425],[443],[603],[617]],0x520230350523542504514421510), ([[0],[11],[603],[628]],0x321302), ([[0],[11],[244],[256],[618],[628]],0x310120230240450514431321251541504521421452), ([[0],[245],[263],[603],[628]],0x420412431403), ([[0],[8],[241],[253],[611],[625]],0x421231341423452514401504520), ([[0],[245],[256],[263],[603]],0x432412312231302), ([[0],[5],[249],[267],[457],[607]],0x431301321251541401), ([[0],[35],[430],[448],[622]],0x430413401120240), ([[30],[84],[425],[443],[617]],0x421231201140430413), ([[30],[263],[425],[443],[617]],0x421231201), ([[30],[425],[443],[628]],0x321302), ([[30],[425],[443],[665]],0x321302), ([[30],[425],[432],[443],[617]],0x432412231312201), ([[0],[12],[241],[259],[479]],0x431321241423402), ([[0],[71],[429],[441],[496]],0x321301320210241), ([[0],[247],[259],[438]],0x310120230321), ([[0],[247],[259],[467],[617],[732]],0x310120230321352542), ([[0],[247],[259],[467],[617],[630]],0x310120230321352542), ([[0],[180],[247],[259],[467],[617]],0x310341423402120210251532513231), ([[0],[5],[10],[247],[259],[467]],0x430310140450514421201230432), ([[0],[5],[63],[434],[446]],0x320312341401120210), ([[0],[155],[496],[603]],0x310120), ([[180],[241],[420],[432]],0x310120321), ([[240],[252],[431],[533]],0x321302310210), ([[240],[252],[431],[443]],0x321301320210), ([[150],[252],[431],[443]],0x210230), ([[240],[252],[293],[431]],0x321201), ([[240],[247],[259],[438]],0x210130321), ([[60],[251],[430],[442]],0x320310210321), ([[30],[250],[262],[441]],0x310321), ([[240],[252],[431],[639]],0x320210), ([[240],[252],[431],[590]],0x320210), ([[240],[252],[707],[743]],0x321301), ([[240],[252],[293],[707]],0x321201), ([[0],[244],[249],[267]],0x310120231230), ([[180],[241],[246],[264]],0x321301120231230), ([[240],[245],[263],[538]],0x210230310120321), ([[30],[240],[245],[263]],0x321301120231230), ([[0],[245],[432],[707]],0x321302310120), ([[150],[243],[434],[441]],0x310120), ([[0],[5],[242],[254],[577],[612]],0x531503340310321), ([[30],[431],[443],[605],[718]],0x430413421402), ([[0],[245],[263],[598],[603]],0x430413321302), ([[30],[245],[263],[598],[603]],0x430413321302), ([[60],[426],[444],[618],[701]],0x430423412401), ([[0],[241],[259],[457],[479]],0x431423412401), ([[0],[5],[242],[254],[470],[612]],0x420210130430350513310231321), ([[240],[252],[468],[610],[725]],0x321301320342), ([[240],[252],[468],[610],[695]],0x321301320342), ([[240],[252],[460],[468],[610],[653]],0x321302210251531503540410421231352), ([[180],[432],[444],[491],[606]],0x431421432403310120), ([[240],[252],[354],[460],[468],[610]],0x431403310321241402250510531341423), ([[240],[282],[456]],0x210), ([[210],[246],[258],[474]],0x320210), ([[180],[247],[259],[467],[475],[617]],0x432413321302240410150521502), ([[0],[63],[434],[446],[493],[501],[608]],0x210251532543260612524512241)]

def co22 : List (List (List ℕ) × ℕ) := [([[30],[431],[443],[490],[605]],0x431421432403310120), ([[30],[246],[258],[466],[474],[616]],0x432413321302240410150521532342403), ([[0],[159],[182],[434],[446],[608]],0x321301320120240432352342), ([[0],[159],[212],[434],[446]],0x321301320120240342432), ([[0],[33],[159],[434],[446]],0x321302310210341), ([[150],[157],[222],[610]],0x321201), ([[0],[169],[211],[241],[479]],0x432412431403), ([[150],[222],[337],[610]],0x321201), ([[0],[5],[152],[224],[254],[612]],0x320310120240450514340410421), ([[150],[186],[222]],0x210), ([[150],[222],[636]],0x210), ([[150],[222],[252],[275]],0x320310), ([[150],[222],[252],[574]],0x320310), ([[150],[222],[252],[383],[610]],0x431301320), ([[180],[229],[617]],0x210), ([[30],[173],[215],[603]],0x320210), ([[150],[252],[275],[460],[711]],0x431321201), ([[150],[252],[460],[711],[725]],0x321241401), ([[150],[252],[460],[574],[711]],0x421231301), ([[150],[252],[460],[653],[711]],0x421231301), ([[0],[152],[254],[339],[612],[713]],0x541501540524430310120240432423312), ([[150],[245],[432],[612]],0x321301201120), ([[60],[248],[326],[441]],0x210230), ([[0],[155],[250],[443]],0x310120), ([[60],[156],[251]],0x210), ([[0],[58],[159],[447],[484]],0x431421432403), ([[30],[161],[185],[449],[486]],0x430410431423302), ([[30],[61],[161],[449],[486]],0x431321201130), ([[30],[161],[336],[449]],0x321201230), ([[30],[161],[449],[486],[635]],0x320310321342402), ([[30],[161],[449],[707]],0x320310321), ([[30],[161],[449],[486],[737]],0x320310321342402), ([[30],[161],[378],[449],[486]],0x430410431423302210231), ([[30],[161],[408],[449],[486]],0x430410431423302), ([[30],[161],[439],[449]],0x321201230), ([[0],[64],[130],[422],[489]],0x431321201240), ([[0],[79],[266],[445],[474]],0x321301140), ([[0],[79],[410],[474]],0x210130), ([[0],[79],[474],[511]],0x310120), ([[0],[79],[182],[266],[474],[624]],0x532513501520210140), ([[0],[33],[79],[266],[474],[624]],0x531523502510120240), ([[60],[247],[455],[605],[720]],0x431421201), ([[0],[79],[266],[474],[541],[624]],0x542512501540130), ([[0],[79],[212],[266],[474],[624]],0x532513501520140), ([[60],[247],[455],[605],[648]],0x431421201), ([[0],[79],[266],[457],[474],[624]],0x532512501530140), ([[0],[79],[266],[367],[474],[624]],0x532512501530310140), ([[60],[198],[247],[455],[605]],0x421231302), ([[0],[79],[266],[441],[474]],0x431423412312301140), ([[0],[79],[242],[254],[474],[624]],0x321201250510531523140), ([[0],[63],[79],[254],[266],[474],[624]],0x640430360610120231350523250), ([[0],[13],[62],[249],[457],[607]],0x530513301341423403320342210241), ([[0],[4],[79],[266],[474],[624]],0x321201150520230340450341453523352502510240), ([[0],[79],[380],[474]],0x210130), ([[0],[79],[474],[571]],0x310120), ([[0],[79],[266],[272],[474],[624]],0x410120250450530310140), ([[0],[56],[130],[422],[489],[626]],0x420230350450510120240), ([[0],[79],[266],[474],[624],[709]],0x310120240430350510130), ([[0],[79],[266],[474],[601],[624]],0x310120250350540410130), ([[0],[79],[266],[302],[474],[624]],0x410120250450530310140)]

def co23 : List (List (List ℕ) × ℕ) := [([[60],[247],[265],[409],[605]],0x430410130320312341), ([[0],[79],[266],[338],[474],[624]],0x410120250530430310140), ([[0],[79],[266],[308],[474],[624]],0x410120250450530310321241140), ([[0],[79],[218],[266],[474],[624]],0x510130520340210231450453513351501520140), ([[0],[79],[158],[266],[474],[624]],0x410130350450520210140), ([[0],[79],[128],[266],[474],[624]],0x410130350520420210140), ([[0],[51],[130],[422],[489],[626]],0x420230410340120231453523352502510410240), ([[0],[38],[79],[266],[474],[624]],0x420230350510410120240), ([[0],[79],[266],[317],[474],[624]],0x521501520532240432412312341140), ([[0],[79],[266],[474],[503],[624]],0x521501520532230342412231130431), ([[0],[79],[266],[474],[479],[624]],0x520210510140431), ([[60],[161],[247],[455],[605]],0x421201240410130), ([[0],[41],[130],[422],[489],[626]],0x532502530513340423413240321), ([[0],[79],[266],[408],[474],[624]],0x521501520532240432312241140), ([[0],[79],[266],[539],[624]],0x420210410130), ([[60],[191],[247],[455],[605]],0x421201240410130), ([[0],[79],[266],[287],[474],[624]],0x521501520532240432412140312341), ([[0],[79],[266],[474],[624],[737]],0x421401420432230352512231130531), ([[0],[79],[266],[474],[569],[624]],0x520210510140431), ([[60],[221],[247],[455],[605]],0x421201240410130), ([[150],[241],[439],[474]],0x310120321), ([[450],[527],[743]],0x210), ([[450],[587],[743]],0x210), ([[450],[707],[743]],0x210), ([[0],[5],[160],[430],[518]],0x410120230310341421), ([[0],[5],[160],[578],[622]],0x431423402210130321), ([[0],[5],[160],[213],[430],[622]],0x532513503501140450), ([[0],[5],[160],[183],[430],[622]],0x540410130320210231), ([[0],[5],[263],[480],[603]],0x432413403410120241), ([[0],[5],[263],[603],[660]],0x432413403310120231), ([[0],[5],[263],[521],[603]],0x432403410120241), ([[0],[5],[263],[603],[744]],0x431423302210241431403310120231), ([[0],[5],[263],[603],[642]],0x432302210241431403310120231413), ([[0],[5],[192],[263],[603]],0x320310321241402410130341), ([[0],[5],[263],[603],[714]],0x431423302210241431403310120231), ([[0],[5],[263],[343],[603]],0x431423402210231341403410120241), ([[0],[5],[43],[263],[603]],0x320310321241402410130341), ([[0],[5],[160],[430],[548],[622]],0x542504514410120230310341421), ([[0],[5],[160],[608],[622]],0x432403310120240432413321), ([[0],[5],[63],[430],[622]],0x430310120), ([[0],[5],[242],[430],[622]],0x421401130340), ([[0],[5],[252],[263],[603]],0x431301140420412201), ([[0],[5],[73],[263],[603]],0x421201402410130341), ([[0],[5],[14],[263],[603]],0x421201402410130341), ([[0],[155],[250],[321]],0x321201302310), ([[0],[155],[250],[261]],0x320310), ([[0],[83],[603],[628]],0x321302), ([[0],[5],[63],[487],[624]],0x432412402302210), ([[0],[5],[16],[118],[321],[451]],0x520532503510340), ([[0],[5],[16],[238],[321],[451]],0x320250510340), ([[0],[5],[16],[321],[328],[451]],0x543524504420250510), ([[0],[5],[16],[321],[418],[451]],0x420250510430), ([[0],[5],[16],[321],[451],[508]],0x420452504410530), ([[0],[5],[16],[321],[451],[454]],0x543524532504302520240410350), ([[0],[5],[16],[155],[321],[451],[601]],0x643623352543653523503502510), ([[0],[5],[16],[321],[451],[688]],0x420452504410530), ([[0],[5],[16],[321],[451],[484]],0x532542534504302520240410350), ([[0],[5],[16],[321],[451],[519]],0x520240410530), ([[0],[5],[16],[261],[451],[514]],0x531543514524402410), ([[0],[5],[16],[261],[451],[601],[742]],0x520512261601130360602630620240410)]

def co24 : List (List (List ℕ) × ℕ) := [([[0],[5],[16],[261],[451],[544],[601]],0x530510130320352521542534261602504402240410), ([[0],[5],[16],[261],[451],[601],[640]],0x520512261601130360602630620240410), ([[0],[5],[16],[261],[451],[460],[601]],0x530510130320352542534561645504524402410), ([[0],[5],[16],[190],[261],[451],[601]],0x621201651521231301302340140430320502250510), ([[0],[5],[16],[261],[321],[444],[451]],0x541531534563605640654514625602610), ([[0],[5],[16],[245],[261],[321],[451]],0x531563341463623602610), ([[0],[5],[16],[261],[451],[574]],0x531543504510541524402410), ([[0],[5],[261],[451],[601],[622]],0x543504514501120250503310), ([[0],[5],[451],[708]],0x210230), ([[0],[5],[451],[588]],0x320210), ([[0],[5],[451],[528]],0x320210), ([[0],[159],[175],[511]],0x320210231302310), ([[0],[9],[175],[511]],0x320210), ([[0],[81],[476],[717]],0x321301), ([[0],[81],[316],[412],[476]],0x430320310), ([[0],[81],[316],[476],[741]],0x430420410), ([[0],[81],[316],[476],[639]],0x430420410), ([[0],[81],[316],[369],[476],[626]],0x530510130340320), ([[0],[81],[189],[476],[626]],0x310120340420230), ([[150],[246],[251],[628]],0x321302301), ([[0],[67],[123],[487],[684]],0x320240410), ([[0],[67],[123],[487],[515]],0x320240410), ([[0],[67],[123],[234],[487],[624]],0x531501530320240130), ([[0],[9],[65],[121],[325],[605]],0x530510521231342402230413301410), ([[0],[9],[170],[175]],0x320310), ([[0],[5],[158],[612]],0x321201), ([[0],[155],[261],[316]],0x320210), ([[0],[151],[252],[439]],0x310320312), ([[0],[88],[249],[327]],0x320210), ([[0],[151],[432],[439]],0x310320312201130), ([[0],[245],[439],[622]],0x310120230), ([[60],[244],[246],[424],[466],[557]],0x530523302310120250540), ([[0],[5],[86],[240],[242],[462]],0x521532302513310341501120240412), ([[0],[64],[86],[240],[242],[462]],0x521532302513310341321501120240412), ([[60],[246],[440],[623]],0x310120230), ([[0],[88],[244],[621]],0x210230312310), ([[150],[246],[254],[491]],0x320312201130), ([[0],[172],[483],[506]],0x320210130), ([[240],[551],[624]],0x210), ([[240],[624],[701]],0x210), ([[240],[624],[731]],0x210), ([[0],[10],[243],[459]],0x320310), ([[0],[10],[64],[459]],0x320310), ([[0],[10],[153],[459]],0x320310), ([[0],[156],[450],[457]],0x310120230320), ([[0],[9],[162],[586]],0x321201), ([[0],[5],[158],[522]],0x321201), ([[0],[88],[156],[484]],0x321302210), ([[30],[88],[156],[484]],0x321201), ([[60],[158],[181],[486]],0x320210), ([[60],[158],[324],[486]],0x310120), ([[60],[158],[486],[510]],0x320310), ([[60],[158],[414],[486]],0x321201130), ([[60],[158],[234],[486]],0x310120), ([[60],[158],[379],[486]],0x310120), ([[60],[158],[409],[486]],0x310120), ([[60],[158],[332],[486]],0x321301), ([[60],[158],[486],[631]],0x321201), ([[60],[158],[486],[679]],0x321201), ([[60],[158],[486],[703]],0x321201)]

def co25 : List (List (List ℕ) × ℕ) := [([[0],[72],[170],[309],[498],[607]],0x420430423412352), ([[60],[158],[486],[643]],0x321201), ([[60],[158],[486],[594]],0x321201), ([[60],[158],[486],[733]],0x321201), ([[60],[158],[486],[606]],0x321201), ([[60],[158],[486],[714]],0x321201), ([[0],[72],[170],[246],[309],[498]],0x432452514431453504520523352512), ([[60],[158],[486],[673]],0x321201), ([[60],[158],[486],[534]],0x321201), ([[60],[158],[486],[499]],0x321201), ([[60],[520],[623]],0x210), ([[60],[250],[486],[623]],0x310120), ([[60],[623],[700]],0x210), ([[0],[72],[309],[472],[498],[737]],0x532502530210231341453), ([[0],[155],[323],[467]],0x320210), ([[0],[14],[63],[479],[482],[624]],0x310140420350540524), ([[0],[14],[187],[479],[482],[624]],0x310140450350540524), ([[0],[14],[242],[479],[482],[624]],0x310140450350540524), ([[0],[14],[465],[498],[610],[724]],0x310150520541341421452), ([[0],[14],[261],[465],[498],[610]],0x410130351451531523), ([[0],[14],[38],[479],[482],[624]],0x310140450350540524), ([[0],[14],[465],[498],[610],[652]],0x510520230352513341541421452), ([[0],[14],[274],[465],[498],[610]],0x410130321451531523), ([[0],[14],[465],[498],[573],[610]],0x310120251351521542), ([[0],[14],[86],[257],[465],[498],[610]],0x654534504410563615501140431423462632), ([[0],[14],[78],[86],[465],[498],[610]],0x654524504410562615501140421432463623), ([[0],[5],[16],[451],[484],[626]],0x431453403451504420230310), ([[0],[14],[244],[465],[498],[610]],0x543423452403310514401130321), ([[0],[14],[465],[498],[586],[610]],0x532342302210453513301120241452), ([[0],[14],[287],[465],[498],[610]],0x543423403310452514401130321352), ([[0],[14],[55],[479],[482],[624]],0x432453403352503310140420452), ([[0],[14],[465],[498],[610],[694]],0x432352302543210413301120251), ([[0],[14],[465],[498],[610],[616]],0x432352302210543413301120251), ([[0],[14],[175],[479],[482],[624]],0x432453403352503310140420), ([[0],[14],[86],[353],[465],[498],[610]],0x654534563615541524462632534504410431), ([[0],[14],[86],[173],[465],[498],[610]],0x654534563615541524462632534504410431), ([[0],[14],[363],[479],[482],[624]],0x310140450350540524), ([[0],[14],[465],[498],[590],[610]],0x532302310240450514351521542), ([[0],[14],[291],[465],[498],[610]],0x543403410320250512451531523), ([[0],[14],[35],[465],[498],[610]],0x410130351451531523), ([[0],[14],[184],[465],[498],[610]],0x410130351451531523), ([[0],[14],[465],[498],[513],[610]],0x310120251351521542), ([[0],[14],[465],[498],[610],[698]],0x310120241341421452), ([[0],[14],[277],[479],[482],[624]],0x530310120250540524), ([[0],[14],[465],[498],[610],[620]],0x310120241341421452), ([[0],[14],[465],[498],[610],[634]],0x431301150541421452), ([[0],[14],[171],[479],[482],[624]],0x310140450350540524), ([[0],[14],[465],[498],[610],[682]],0x431301150541421452), ([[0],[14],[265],[479],[482],[624]],0x310140450350540524), ([[0],[3],[14],[479],[482],[624]],0x320240450350510130), ([[0],[14],[41],[465],[498],[610]],0x410130351451521241452), ([[0],[14],[271],[479],[482],[624]],0x310140450350520230352), ([[0],[14],[157],[479],[482],[624]],0x310140450350520230), ([[0],[14],[465],[498],[604],[610]],0x310120251351541431), ([[0],[14],[465],[498],[610],[712]],0x310120241341451531543), ([[0],[14],[275],[465],[498],[610]],0x410130351451521241), ([[0],[14],[465],[498],[610],[725]],0x310120251542341541431453), ([[0],[14],[465],[498],[574],[610]],0x310120251351541431), ([[0],[14],[465],[498],[610],[653]],0x310320352512241341541431453), ([[0],[14],[203],[465],[498],[610]],0x410130351451541524)]

def co26 : List (List (List ℕ) × ℕ) := [([[0],[14],[245],[479],[482],[624]],0x310140450350530523), ([[0],[14],[258],[465],[498],[610]],0x410130351451541524), ([[0],[14],[79],[465],[498],[610]],0x531301150540420210241541524), ([[0],[14],[465],[498],[610],[695]],0x310320352512241541341431453), ([[0],[14],[86],[444],[498],[610]],0x532302250542402512430530513531310341), ([[0],[14],[288],[479],[482],[624]],0x410431423420452402250230), ([[0],[14],[54],[465],[498],[610]],0x410130351451541524), ([[0],[14],[465],[498],[545],[610]],0x210241452140451531543), ([[0],[14],[465],[498],[610],[743]],0x421201150541431453), ([[0],[14],[293],[465],[498],[610]],0x210230352513251541524), ([[0],[14],[275],[479],[482],[624]],0x310140450350530523), ([[0],[14],[465],[498],[610],[708]],0x421201140430350510531341431453), ([[0],[14],[379],[465],[498],[610]],0x531301150540420210241451541524), ([[0],[14],[465],[498],[515],[610]],0x421201452140431451), ([[0],[14],[198],[479],[482],[624]],0x542412201402230250), ([[0],[14],[49],[479],[482],[624]],0x310140450350530523), ([[0],[14],[86],[443],[465],[498],[610]],0x654534563615541524462632534504410431), ([[0],[267],[484],[626]],0x321302210), ([[0],[14],[157],[498],[610]],0x310340420210412231341423), ([[0],[14],[479],[604],[624]],0x210241431301403320240432), ([[0],[14],[479],[624],[712]],0x210231341401403420230342), ([[0],[88],[509],[621]],0x321302210), ([[0],[3],[14],[150],[482],[624]],0x430420432453504510130), ([[0],[267],[509],[621]],0x321201230312), ([[0],[3],[14],[482],[509],[624]],0x320342403350450510140), ([[0],[3],[14],[323],[482],[624]],0x320240450350510130), ([[0],[3],[14],[439],[482],[624]],0x420432403450350510130), ([[0],[3],[14],[244],[482],[624]],0x542504420432413), ([[0],[3],[14],[443],[482],[624]],0x542504420432413), ([[0],[3],[14],[143],[482],[624]],0x542504420432413), ([[0],[3],[10],[19],[454],[629]],0x542514431423402), ([[0],[3],[14],[482],[624],[694]],0x432403320352513), ([[0],[2],[86],[325],[465],[517]],0x540514421251531530), ([[0],[2],[86],[325],[465],[482]],0x510120140530421251531), ([[0],[2],[86],[325],[465],[686]],0x420412451531504250530), ([[0],[2],[155],[592]],0x321302), ([[0],[2],[14],[86],[247],[325],[465]],0x640614421631341451450), ([[0],[2],[86],[325],[465],[697]],0x510140421251531), ([[0],[2],[86],[325],[465],[619]],0x540514421251531530), ([[0],[2],[11],[447],[465]],0x410130431321), ([[0],[2],[11],[86],[417],[465]],0x430410150130341541421), ([[0],[2],[11],[86],[357],[465]],0x510140430541421), ([[0],[2],[11],[86],[327],[465]],0x510140130341541421), ([[0],[2],[11],[86],[237],[465]],0x430410310150130341541421), ([[0],[2],[11],[86],[177],[465]],0x430310150341541421), ([[0],[2],[11],[86],[387],[465]],0x510140130531341421430), ([[0],[3],[12],[61],[482]],0x320310342412431201130), ([[0],[2],[11],[432],[465]],0x431421231341423432403), ([[0],[2],[11],[14],[86],[428],[465]],0x410130360160460650625), ([[0],[2],[11],[14],[86],[259],[465]],0x410130360160460650625), ([[0],[2],[11],[14],[80],[86],[465]],0x510130360160560640624), ([[0],[2],[11],[14],[21],[86],[465]],0x510130360160560640624), ([[0],[2],[11],[86],[465],[588]],0x530510130140340450524), ([[150],[192],[456]],0x210), ([[150],[282],[456]],0x210), ([[0],[14],[153],[167],[169],[465]],0x310320342413401402210150531351), ([[0],[14],[153],[169],[465],[724]],0x521502540231302210140451), ([[0],[14],[153],[169],[465],[556]],0x432413403320301302210140451), ([[0],[14],[153],[169],[227],[465]],0x532513503320301302210150541), ([[0],[14],[153],[169],[465],[652]],0x320210231352513341453521502540532543403410451)]

def co27 : List (List (List ℕ) × ℕ) := [([[0],[14],[153],[169],[465],[472]],0x320210231352513521341453532543403450502540), ([[0],[14],[153],[169],[202],[465]],0x421231342413351543421432453503402450510541), ([[0],[5],[16],[155],[169],[451]],0x210241431423402250510), ([[0],[14],[153],[169],[465],[694]],0x540520512231302210140451), ([[0],[14],[153],[169],[465],[616]],0x432413403320301302210140451), ([[0],[14],[153],[169],[317],[465]],0x532513503320301302210150541), ([[0],[14],[63],[309],[323],[482]],0x320312251340413301150520), ([[0],[14],[153],[169],[430],[465]],0x432453513501120312201230342402450), ([[0],[14],[153],[169],[274],[465]],0x421402450231302210150541), ([[0],[14],[153],[169],[465],[573]],0x532302250502540410451), ([[0],[14],[153],[169],[382],[465]],0x540420432453503510541), ([[0],[14],[153],[169],[244],[465]],0x540420412231302210150541), ([[0],[14],[153],[169],[443],[465]],0x432302210241402450510541), ([[0],[14],[80],[309],[323],[482]],0x432413301320312251501520), ([[0],[7],[16],[240],[451],[629]],0x320352542514412431351), ([[0],[7],[16],[240],[451],[749]],0x541524532302412431351501), ([[0],[7],[16],[240],[451],[684]],0x532302312251542534), ([[0],[7],[16],[240],[451],[636]],0x320352542412451534), ([[0],[7],[16],[240],[337],[451]],0x320342452512541534), ([[0],[7],[16],[240],[451],[755]],0x532302312251542534), ([[0],[7],[16],[240],[451],[666]],0x543524512231302352), ([[0],[7],[16],[240],[451],[551]],0x320352542412431351), ([[0],[7],[16],[240],[355],[451]],0x320312241452512531341), ([[0],[7],[16],[240],[696]],0x431321302241), ([[0],[7],[16],[240],[367]],0x431321302241), ([[0],[7],[16],[128],[240]],0x431421402231), ([[0],[7],[16],[240],[451],[654]],0x320312251542412431351), ([[0],[7],[16],[240],[726]],0x431321302241), ([[0],[7],[16],[240],[397]],0x431321302241), ([[0],[7],[16],[240],[451],[672]],0x320312251542412431351), ([[0],[7],[16],[240],[492]],0x431321302241), ([[0],[7],[16],[240],[445]],0x431423412231302341), ([[0],[7],[16],[240],[575]],0x431423412231302341), ([[0],[7],[16],[240],[605]],0x431423412231302341), ([[0],[88],[240],[684]],0x321201230), ([[0],[88],[240],[515]],0x321201230), ([[0],[3],[61],[252]],0x310120), ([[0],[9],[261],[263],[628]],0x430413401130321340), ([[0],[9],[261],[263],[485]],0x430310321140), ([[0],[9],[259],[434],[436]],0x321302210130340321), ([[0],[9],[67],[434],[436]],0x321301340120), ([[0],[9],[261],[263],[360]],0x430310321140), ([[0],[9],[261],[263],[719]],0x430310321140), ([[0],[9],[261],[263],[598]],0x430413401130321340), ([[0],[9],[187],[434],[436]],0x321301340120), ([[0],[9],[261],[263],[749]],0x430310321140), ([[0],[3],[451],[708]],0x210230), ([[30],[504],[683]],0x210), ([[270],[461],[546]],0x210), ([[450],[565],[588]],0x210), ([[30],[460],[545]],0x210), ([[180],[461],[546]],0x210), ([[450],[528],[565]],0x210), ([[240],[487],[666]],0x210), ([[0],[3],[7],[445],[465],[595]],0x520210130510530340423452251532), ([[0],[3],[7],[296],[445],[465]],0x320210231301310340140450524532342), ([[0],[3],[7],[117],[445],[465]],0x320210231301340310140450524532), ([[0],[160],[272],[291],[568],[592]],0x542412251532503543), ([[0],[157],[318],[356],[689],[706]],0x532342453513501541), ([[0],[37],[318],[356],[689],[706]],0x532342453503310351501541401)]

def co28 : List (List (List ℕ) × ℕ) := [([[0],[67],[356],[706]],0x321302210), ([[0],[160],[232],[272],[568],[592]],0x531321352503320352240542), ([[0],[156],[318],[356],[689],[706]],0x532312351503310351140), ([[0],[76],[318],[356],[689],[706]],0x432453513312351503251542), ([[0],[160],[272],[433],[568],[592]],0x421452532231352502351541), ([[0],[13],[160],[272],[568],[592]],0x432453513312351503251542), ([[0],[160],[272],[568],[590],[592]],0x321352251542534504), ([[0],[160],[272],[568],[592],[620]],0x321342241452534504), ([[0],[160],[272],[568],[592],[675]],0x542504534513), ([[0],[160],[272],[568],[592],[657]],0x421231342402250542504534530513), ([[0],[160],[272],[358],[568],[592]],0x421452251532503), ([[0],[46],[318],[356],[689],[706]],0x543423352503340413451401), ([[0],[160],[272],[403],[568],[592]],0x542412251502240432453403), ([[0],[160],[272],[282],[568],[592]],0x542412251502240432453403), ([[0],[160],[272],[568],[592],[732]],0x432312241402230352543503), ([[0],[160],[272],[568],[581],[592]],0x532312251502230342453403), ([[0],[160],[272],[568],[592],[630]],0x432312241402230352543503), ([[0],[160],[272],[568],[592],[645]],0x542504534513), ([[0],[160],[272],[568],[592],[747]],0x421231342452504534), ([[0],[160],[272],[418],[568],[592]],0x421452251532503), ([[0],[160],[272],[369],[568],[592]],0x421452251532543503310), ([[0],[43],[160],[272],[568],[592]],0x543423352543413351503), ([[0],[160],[272],[343],[568],[592]],0x542412251542432352502), ([[0],[160],[192],[272],[568],[592]],0x432413351352503340423452), ([[0],[160],[272],[568],[592],[642]],0x432312241402230352543), ([[0],[160],[272],[521],[568],[592]],0x432412231302240432341453), ([[0],[160],[272],[568],[592],[660]],0x432312241402230352543), ([[0],[160],[272],[398],[568],[592]],0x542412251502240432453403), ([[0],[160],[272],[338],[568],[592]],0x542412251502240432453403), ([[0],[160],[218],[272],[568],[592]],0x531341453503320), ([[0],[39],[160],[272],[568],[592]],0x532342453503310), ([[0],[160],[188],[272],[568],[592]],0x531341453503320), ([[0],[158],[160],[272],[568],[592]],0x532342453503310), ([[0],[51],[318],[356],[689],[706]],0x543423352503340413451), ([[0],[38],[160],[272],[568],[592]],0x543423352503340413451), ([[0],[160],[177],[272],[568],[592]],0x431453351523542502), ([[0],[160],[272],[405],[568],[592]],0x421452251532503513541), ([[0],[160],[272],[536],[568],[592]],0x530513523542541432413), ([[0],[160],[207],[272],[568],[592]],0x431453351523512502541), ([[0],[58],[160],[272],[568],[592]],0x432453352513501), ([[0],[160],[272],[375],[568],[592]],0x421452251532503513541), ([[0],[160],[272],[568],[592],[596]],0x540514524432312251431), ([[0],[160],[272],[297],[568],[592]],0x421452251532513503541), ([[0],[31],[318],[356],[689],[706]],0x432453352513501), ([[0],[160],[272],[568],[592],[727]],0x432312241402230352543503), ([[0],[160],[272],[568],[592],[667]],0x432312241402230352543503), ([[0],[160],[272],[568],[592],[637]],0x432312241402230352543503), ([[0],[160],[272],[568],[592],[600]],0x432312241402230352543503), ([[0],[160],[272],[547],[568],[592]],0x521241452502230), ([[0],[160],[272],[517],[568],[592]],0x521241452502230), ([[0],[160],[272],[301],[568],[592]],0x521241452502230), ([[0],[160],[272],[307],[568],[592]],0x542412251502240432453403), ([[0],[160],[272],[277],[568],[592]],0x542412251502240432453403), ([[0],[160],[217],[272],[568],[592]],0x543413351503340423452402), ([[0],[160],[187],[272],[568],[592]],0x543413351503340423452402), ([[0],[157],[160],[272],[568],[592]],0x543423352503340413451401), ([[0],[244],[286],[519]],0x210130320312), ([[0],[82],[260],[568],[592]],0x410431301120), ([[0],[7],[267],[545],[599]],0x421402430310), ([[0,30,89,90,120,209,299,389],[4,63],[14,134,373],[73,103,193,223,252,282,283,313,403,522,552,582,612,702,732],[168,348,467,497,551,611,647,659,677,719,731,749],[243,273,352,442,572,651,693,723],[245,275,354,444,574,653,695,725],[247,277,356,446,576,655,697,727],[257,287,336,426,586,635,707,737],[263,293,342,432,592,641,713,743],[296,326,482,595,625,644,662,746],[481,661,685,750]],0xb52b35513361623b626126012011606b0b16b71b51230690721251b866836913b05b2b05b809868368b3b788979a7a29937923840927ba5623a32732ab9a73b7a7b3)]

def co29 : List (List (List ℕ) × ℕ) := [([[0],[84],[150],[440]],0x321302), ([[0],[156],[360],[568]],0x321302), ([[0],[156],[180],[568]],0x321302), ([[150],[155],[676],[693]],0x321301120), ([[30],[155],[676],[693]],0x321301120), ([[150],[204],[671]],0x210), ([[150],[355],[671],[718]],0x320310120), ([[150],[654],[671]],0x210), ([[60],[156],[677]],0x210), ([[0],[151],[672],[719]],0x321301), ([[60],[169],[660],[707]],0x321301), ([[60],[324],[552],[576]],0x321301120), ([[150],[384],[671]],0x210), ([[150],[445],[671],[718]],0x320310120), ([[150],[575],[671]],0x210), ([[150],[258],[260],[314],[671],[718],[739]],0x653625532503310361362540), ([[150],[258],[260],[314],[541],[671],[718]],0x643624632603310341342650), ([[0],[177],[249],[443]],0x321301320210), ([[150],[355],[434],[444]],0x321302), ([[0],[161],[425],[445],[553],[577]],0x320250540430320312), ([[60],[162],[426],[446],[554],[578]],0x320250540430320312), ([[150],[257],[434],[444],[596]],0x321302241431321), ([[60],[259],[660],[707]],0x321301201), ([[150],[434],[444],[654]],0x321201), ([[150],[434],[444],[533]],0x321201), ([[150],[434],[444],[672]],0x321201), ([[30],[155],[439],[449]],0x321302), ([[150],[155],[439],[449]],0x321302), ([[150],[252],[440],[700]],0x321302201230), ([[0],[166],[312],[550],[574]],0x210231342), ([[0,89,120,389],[33,63,93,182,242,272,333,363,393,632,692,722],[55,85,115,204,264,294],[166,226,346,406,465,537,549,555,567,609,645,676,717,735,747,753],[183,213,512,542,633,663,681,752],[190,250,280,359,370,449,519,579,591,658,699,700,730],[192,222,282,312,372,402],[200,230,290,320,506,529,559,589,619,638,650,668,680,686,740,751],[202,232,292,322,508,531,561,621,640,652,670,682,688,742],[243,273,352,412,442,513,543,572,651,693,723,741]],0x963653645504503580840460614691986946846624472432514604836603340794843814891941413), ([[150],[252],[661],[708]],0x321301), ([[0,30,89,120,209,389],[156,216,300,486,629,666],[168,228,348,408,467,539,551,557,569,611,647,678,719,737,749,755],[194,254,284,333,423,523,583,632,644,662,704,734],[196,226,286,316,502,525,555,585,615,634,646,664,676,682,736,753],[198,258,288,337,427,527,587,636,648,708,738],[263,293,342,402,432,533,563,592,641,713,731,743],[497,671,677,754],[516,546,558,618,685,696,726,750]],0x873713381803310381371763743701180840874871867847827852764724), ([[0,30,89,90,120,209,299,389],[2,61],[154,214,453,543,567,627,664],[172,232,471,555,561,615,682,753],[198,258,288,648,708,738],[208,238,298,328,454,478,484,508,568,658,688,748],[241,271,350,440,570,649,691,721],[459,483,489,507,633,639,651,663,669,681,687,723,741,752]],0x741704460650615571731530750520735725523), ([[0,30,89,120,209,389],[22,142],[46,76,106,166,195,226,255,285,346,376,406,465,525,645,705],[151,211,331,391,450,522,540,552,564,624,630,661,702,720,732,750],[160,214,220,304,459,490,543,549,603,664,670,753],[186,216,276,306,456,462,480,486,492,515,545,546,575,605,636,642,654,660,666,672,684,726,744,755],[196,286,316,585,615],[240,690],[334,394,555,633,723,735]],0x865635583683873847835803843473784817370821827762603680310613371), ([[240],[288],[350],[428]],0x321201), ([[240],[289],[553],[577]],0x321301120), ([[0],[166],[168],[286],[426],[588]],0x321241451524251501), ([[0],[166],[228],[286],[426],[588]],0x321251241451524501), ([[0],[160],[262],[312],[342],[710]],0x532312351503512341), ([[0],[166],[286],[348],[426],[588]],0x542514431351532321501342), ([[0],[166],[286],[408],[426],[588]],0x542514431351532501321342), ([[0],[166],[286],[426],[438],[588]],0x532513341451542421501432), ([[0],[166],[286],[426],[534],[588]],0x543423412451431351543501), ([[0],[166],[286],[426],[588],[714]],0x410431351541521543453), ([[0],[2],[11],[312],[710]],0x431421432403), ([[0],[2],[168],[347],[428],[590]],0x540524512432), ([[0],[2],[71],[262],[312],[710]],0x542432412512413541231341451504), ([[0],[2],[168],[428],[437],[590]],0x530523512342), ([[0],[2],[168],[428],[590],[718]],0x430423412352), ([[0],[2],[160],[262],[312],[710]],0x542412432413451504251), ([[0],[2],[168],[268],[428],[590]],0x540524512432), ([[0],[2],[168],[428],[440],[590]],0x542402432302430320250512), ([[0],[2],[78],[312],[710]],0x421432403), ([[0],[2],[168],[428],[590],[701]],0x532302503240412), ([[0],[260],[541],[708]],0x310321), ([[0],[2],[168],[428],[525],[590]],0x432403452450520512), ([[0],[2],[168],[428],[590],[705]],0x532503540420542412), ([[0],[2],[152],[312],[710]],0x431403421), ([[0],[2],[168],[394],[428],[590]],0x530340423352520512)]

def co30 : List (List (List ℕ) × ℕ) := [([[0],[2],[168],[334],[428],[590]],0x530340423352520512), ([[0],[2],[57],[262],[312],[710]],0x542432312251541504), ([[0],[2],[34],[168],[428],[590]],0x432402250530352513), ([[0],[2],[48],[312],[710]],0x421432403), ([[0],[2],[168],[428],[581],[590]],0x521532342513341403), ([[0],[2],[262],[513],[710]],0x432412402230), ([[0],[2],[168],[428],[555],[590]],0x540520430423452512), ([[0],[2],[168],[428],[590],[735]],0x540420530523542412), ([[0],[2],[43],[168],[590]],0x420432413), ([[0],[2],[168],[428],[521],[590]],0x521532342513341403), ([[0],[2],[168],[519],[590]],0x421402430), ([[0],[2],[168],[590],[688]],0x321302340), ([[0],[2],[168],[418],[590]],0x421402430), ([[0],[2],[168],[238],[590]],0x421402430), ([[0],[2],[168],[428],[590],[723]],0x540530523542420412), ([[0],[2],[168],[428],[590],[633]],0x540530523420542412), ([[0],[2],[168],[273],[428],[590]],0x432403350520352512), ([[0],[2],[168],[183],[428],[590]],0x432403350520352512), ([[0],[166],[426],[534],[588],[713]],0x531341321241432401), ([[0],[166],[168],[426],[588],[713]],0x432413321251241401), ([[0],[166],[228],[426],[588],[713]],0x432413321251241401), ([[0],[160],[262],[312],[585],[710]],0x431351321352503512), ([[0],[166],[348],[426],[588],[713]],0x432413321251241541401), ([[0],[166],[408],[426],[588],[713]],0x521241231341423541401), ([[0],[166],[426],[438],[588],[713]],0x541531341321241432401), ([[0],[46],[262],[312],[585],[710]],0x521532312351531341503), ([[0],[166],[403],[426],[588],[713]],0x432413321251241352401), ([[0],[48],[166],[426],[550],[588]],0x521241231352513541524502), ([[0],[11],[177],[561],[599]],0x320340423420412), ([[0],[41],[262],[312],[677],[710]],0x531341321352512541534503), ([[0],[71],[262],[312],[677],[710]],0x531341321352512541534503), ([[0],[166],[168],[426],[550],[588]],0x521241231351523501), ([[0],[166],[345],[426],[550],[588]],0x542514501432413321312), ([[0],[166],[228],[426],[550],[588]],0x521241231351523501), ([[0],[166],[426],[435],[550],[588]],0x542514512501412231), ([[0],[166],[426],[550],[588],[716]],0x432413412401312251), ([[0],[160],[262],[312],[677],[710]],0x531341321352503512), ([[0],[166],[348],[426],[550],[588]],0x521241231351523501), ([[0],[166],[266],[426],[550],[588]],0x543514513501413321), ([[0],[166],[408],[426],[550],[588]],0x521241231351523501), ([[0],[166],[426],[438],[550],[588]],0x531341321251532501), ([[0],[166],[426],[550],[611]],0x410431421432), ([[0],[166],[426],[550],[588],[678]],0x531521231342403450501534413401), ([[0],[166],[426],[550],[588],[755]],0x432413412401312251531), ([[0],[166],[426],[550],[588],[684]],0x432413312251403450531), ([[0],[166],[426],[550],[719]],0x431401421432), ([[0],[166],[426],[539],[550],[588]],0x542412512231341301514501), ([[0],[166],[426],[550],[569],[588]],0x532513512501312241431), ([[0],[166],[521],[550],[588]],0x420432413401), ([[0],[166],[426],[545],[550],[588]],0x542514512501412231341), ([[0],[166],[426],[515],[550],[588]],0x542514512501412231341), ([[0],[78],[266],[312],[710]],0x421431403), ([[0],[166],[370],[422],[426],[588]],0x531341423352512501), ([[0],[166],[422],[426],[588],[699]],0x421231352542514401), ([[0],[166],[422],[426],[534],[588]],0x543413451421351543501), ([[0],[41],[166],[422],[588]],0x431421402), ([[0],[166],[422],[426],[588],[714]],0x421401231352543), ([[0],[166],[190],[422],[426],[588]],0x531341423352512501), ([[0],[166],[422],[426],[519],[588]],0x521231342452514501), ([[0],[166],[422],[588],[740]],0x431321301342403)]

def co31 : List (List (List ℕ) × ℕ) := [([[0],[33],[266],[312],[710]],0x432312341423403412401), ([[0],[166],[291],[438],[566],[588]],0x530543504420423302210), ([[150],[252],[402],[712]],0x320310), ([[30],[311],[449],[599]],0x321301), ([[150],[252],[533],[712]],0x320310), ([[60],[158],[260],[690]],0x321301), ([[150],[252],[261],[712]],0x320310), ([[0],[157],[259],[719]],0x321301), ([[0],[178],[250],[597],[710]],0x431403421420), ([[0],[178],[250],[627],[710]],0x431421403420), ([[150],[252],[580],[712]],0x320310), ([[150],[204],[252],[712]],0x320310), ([[60],[156],[718]],0x210), ([[150],[384],[712]],0x210), ([[0],[178],[250],[706]],0x320312), ([[0],[178],[250],[335]],0x320312), ([[0],[35],[178],[250],[710]],0x421401430), ([[0],[178],[250],[628]],0x321302), ([[0],[155],[178],[250]],0x321301), ([[0],[178],[184],[250],[710]],0x430420230312), ([[0],[12],[35],[160],[262],[324],[692]],0x410420250562615432362643), ([[0],[5],[12],[160],[262],[692]],0x420410120231431351), ([[0],[12],[66],[300],[438],[588]],0x410421201240230432352), ([[150],[252],[513],[712]],0x320310), ([[150],[252],[543],[712]],0x310321201230), ([[150],[184],[252],[712]],0x320310), ([[150],[214],[252],[712]],0x320312201130), ([[150],[252],[389],[712]],0x310321201), ([[150],[359],[712]],0x210), ([[150],[419],[712]],0x210), ([[0],[12],[180],[570]],0x310320), ([[0],[11],[37],[177],[317],[599]],0x320342412451201130453513250), ([[0],[56],[306],[377],[588]],0x321201240342403410130321241), ([[0],[56],[166],[169],[588]],0x321342402), ([[0],[56],[166],[306],[402],[588]],0x432412231341352502), ([[0],[56],[166],[306],[533],[588]],0x432412231341352502), ([[0],[56],[166],[204],[306],[588]],0x432312241431452502), ([[0],[56],[166],[349],[588]],0x321342402341), ([[0],[56],[166],[306],[588],[731]],0x540514521532502531342402), ([[0],[56],[166],[234],[306],[588]],0x432312241402301340410401150450530), ([[0],[56],[166],[313],[588]],0x432412231342402), ([[0],[12],[56],[133],[166],[306],[588]],0x543423413452532564604), ([[0],[12],[56],[166],[306],[433],[588]],0x543513523342452463603), ([[0],[12],[56],[166],[264],[306],[588]],0x543413423352542563603), ([[0],[56],[166],[306],[429],[588]],0x542512231302301350510140450), ([[0],[12],[56],[166],[306],[372],[588]],0x543503513321201342452463603), ([[0],[12],[56],[166],[306],[588],[593]],0x643613623342462453503), ([[0],[12],[56],[166],[294],[306],[588]],0x543413423352542563603), ([[0],[56],[166],[588],[612]],0x432312241432302), ([[0],[12],[56],[166],[306],[588],[701]],0x643613623342462652605453503), ([[0],[12],[56],[166],[306],[324],[588]],0x543513523342403502540420402260460650), ([[0],[56],[166],[588],[690]],0x432312241432302), ([[0],[56],[306],[588],[706]],0x421201230432403310140421231), ([[0],[56],[166],[283],[588]],0x432412231342402413), ([[30],[592],[647]],0x210), ([[30],[592],[737]],0x210), ([[0],[56],[166],[306],[335],[588]],0x431301350453504510140431351420), ([[0],[56],[166],[582],[588]],0x432312241432402413), ([[30],[592],[665]],0x210), ([[30],[592],[635]],0x210)]

def co32 : List (List (List ℕ) × ℕ) := [([[0],[12],[56],[166],[306],[588],[624]],0x540460630653623312201241452564625), ([[0],[56],[166],[361],[588]],0x432412231342402413), ([[30],[215],[592]],0x210), ([[30],[185],[592]],0x210), ([[0],[56],[151],[306],[588]],0x420230340412), ([[0],[56],[166],[435],[588]],0x320340413), ([[0],[56],[166],[266],[588]],0x320340413), ([[0],[56],[166],[387],[588]],0x320310341), ([[0],[56],[87],[166],[588]],0x421432403), ([[150],[162],[600],[700]],0x321301201), ([[150],[162],[720]],0x210), ([[150],[162],[570],[700]],0x321201230301), ([[150],[162],[690],[700]],0x321302210), ([[150],[162],[186]],0x210), ([[150],[162],[636]],0x210), ([[0],[12],[81],[154],[172],[692]],0x541401420430320210251541421), ([[150],[162],[700],[708]],0x321201301), ([[150],[162],[648]],0x210), ([[150],[162],[738]],0x210), ([[0],[12],[154],[172],[324],[410],[692]],0x631301340463423462654614), ([[0],[12],[51],[166],[306],[318],[588]],0x650510531563543463623603), ([[150],[162],[383],[700]],0x321301), ([[0],[80],[160],[172],[710]],0x430320240410), ([[0],[160],[172],[259],[710]],0x420210140430), ([[0],[12],[154],[172],[324],[440],[692]],0x631301340463423462654614615), ([[0],[12],[81],[166],[306],[318],[588]],0x651501541461631623602560603), ([[60],[157],[169],[707]],0x321302), ([[0],[12],[154],[172],[324],[350],[692]],0x631301340463423462654614), ([[0],[12],[50],[154],[172],[324],[692]],0x641401450564534563625615), ([[150],[162],[203],[700]],0x321301), ([[0],[160],[172],[597],[710]],0x430413321), ([[0],[160],[172],[627],[710]],0x420210140430413), ([[0],[154],[160],[172],[710]],0x430320240410), ([[0],[160],[172],[710],[747]],0x320240430413), ([[0],[12],[154],[172],[260],[692]],0x543403310320240410451351531341), ([[0],[12],[154],[172],[324],[692],[694]],0x310340453463654625351635514), ([[0],[12],[65],[172],[324],[692]],0x531301340453423452532514), ([[0],[12],[154],[172],[324],[365],[692]],0x310340453564625463635361614), ([[0],[12],[154],[172],[324],[570],[692]],0x631301340463423462654614615), ([[0],[12],[154],[172],[324],[379],[692]],0x631301360320260640654615614), ([[0],[12],[154],[172],[324],[649],[692]],0x631301340463423462654614615), ([[0],[12],[154],[172],[199],[324],[692]],0x630310320260650645614361615), ([[30],[178],[250],[665]],0x310120), ([[150],[152],[252],[572],[667]],0x321301140320), ([[0],[154],[256],[539],[576],[671]],0x320342453514521502530), ([[150],[252],[572],[625],[667]],0x321302340210), ([[0],[154],[256],[576],[599],[671]],0x420432453513321), ([[150],[282],[440],[700]],0x321302201230), ([[0],[155],[439],[579]],0x321302), ([[0],[166],[198],[438],[550],[588]],0x421251501432), ([[240],[660],[667]],0x210), ([[0],[250],[603],[677],[710]],0x410431423), ([[0],[174],[438],[550],[588]],0x420432413), ([[0],[166],[550],[588],[611]],0x430423312301), ([[0],[166],[438],[550],[588],[648]],0x531541401523), ([[0],[166],[349],[438],[550],[588]],0x421251501432), ([[0],[166],[438],[550],[588],[678]],0x531541401504520), ([[240],[551],[667]],0x210), ([[240],[667],[755]],0x210), ([[240],[667],[684]],0x210)]

def co33 : List (List (List ℕ) × ℕ) := [([[0],[250],[437],[677],[710]],0x410421231), ([[0],[250],[537],[677],[710]],0x410421432413231), ([[0],[250],[597],[677],[710]],0x410421402231), ([[240],[557],[667],[700]],0x321302310120), ([[240],[617],[667],[700]],0x321302310120), ([[0],[166],[438],[550],[588],[720]],0x541501531523520542), ([[0],[166],[438],[550],[588],[690]],0x531541401523542), ([[0],[166],[438],[550],[588],[630]],0x531541401523542504420), ([[0],[166],[438],[550],[586],[588]],0x543523514513501431), ([[0],[166],[438],[550],[588],[616]],0x541534423413401), ([[0],[166],[396],[438],[550],[588]],0x531341321251501342), ([[0],[166],[438],[550],[588],[725]],0x543423452514401531), ([[0],[166],[438],[550],[588],[653]],0x543423413401), ([[0],[82],[250],[312],[677],[710]],0x532342312351503241), ([[0],[166],[366],[438],[550],[588]],0x531341321342251501), ([[0],[166],[438],[550],[588],[695]],0x543423413401), ([[0],[166],[354],[438],[550],[588]],0x543524514501), ([[0],[166],[438],[545],[550],[588]],0x530513501520341), ([[0],[166],[438],[550],[588],[743]],0x543423413401), ([[0],[166],[438],[515],[550],[588]],0x531501503520341), ([[0],[166],[414],[438],[550],[588]],0x541501524502530), ([[0],[83],[250],[312],[677],[710]],0x532342312351521503), ([[0],[166],[365],[438],[550],[588]],0x543524523512501241), ([[0],[166],[438],[550],[588],[694]],0x543423514413401), ([[0],[53],[250],[312],[677],[710]],0x532342312241351503), ([[0],[166],[275],[438],[550],[588]],0x543524523512501241), ([[0],[166],[438],[550],[574],[588]],0x543523513501), ([[0],[7],[166],[438],[550],[588]],0x532342312341251502), ([[0],[66],[166],[438],[550],[588]],0x532342312341251502), ([[0],[166],[245],[438],[550],[588]],0x543524514501), ([[0],[166],[438],[444],[550],[588]],0x543524514501), ([[0],[166],[173],[438],[550],[588]],0x543524523512501342), ([[0],[166],[203],[438],[550],[588]],0x543524514501), ([[0],[54],[166],[438],[550],[588]],0x543514524502), ([[0],[166],[293],[438],[550],[588]],0x521501502530241), ([[0],[35],[250],[312],[677],[710]],0x543503514501520), ([[0],[166],[353],[438],[550],[588]],0x521542534514501), ([[0],[166],[383],[438],[550],[588]],0x543524514501), ([[0],[65],[250],[312],[677],[710]],0x542514534503), ([[0],[166],[198],[438],[588],[683]],0x541401524532), ([[0],[166],[588],[611],[683]],0x320312341201), ([[0],[166],[438],[588],[648],[683]],0x531301543524), ([[0],[166],[349],[438],[588],[683]],0x541401524532), ([[0],[166],[438],[588],[678],[683]],0x531301543403420), ([[240],[337],[564]],0x210), ([[240],[427],[564],[700]],0x321302310120), ([[0],[250],[537],[544],[710]],0x420432413), ([[0],[250],[544],[597],[710]],0x421432403), ([[0],[250],[544],[567],[710]],0x431403321410), ([[0],[250],[544],[627],[710]],0x421432403410), ([[0],[166],[581],[588],[683]],0x320342413301), ([[0],[166],[438],[588],[683],[720]],0x531501541524520532), ([[0],[166],[438],[588],[683],[690]],0x431301453524), ([[0],[166],[438],[588],[630],[683]],0x531301543403320), ([[0],[166],[221],[438],[588],[683]],0x432412401352), ([[0],[166],[396],[438],[588],[683]],0x531341321241401352), ([[0],[166],[366],[438],[588],[683]],0x531341321241401352), ([[0],[166],[401],[438],[588],[683]],0x421401432352), ([[0],[83],[250],[312],[544],[710]],0x532342312351521503), ([[0],[166],[341],[438],[588],[683]],0x432412401352)]

def co34 : List (List (List ℕ) × ℕ) := [([[0],[161],[166],[438],[588],[683]],0x431421402351), ([[0],[53],[250],[312],[544],[710]],0x532342312351503241), ([[0],[66],[166],[438],[588],[683]],0x532342312241402351), ([[0],[166],[221],[306],[438],[588]],0x542432453524512501), ([[0],[166],[306],[311],[438],[588]],0x432452534513501), ([[0],[161],[166],[306],[438],[588]],0x431453514451521502), ([[0],[166],[221],[235],[350],[588]],0x542432532312301340), ([[0],[166],[235],[311],[350],[588]],0x432453503320312201240), ([[0],[213],[278],[664],[710]],0x432403410120), ([[0],[39],[235],[350]],0x320210), ([[0],[213],[278],[289]],0x310120), ([[0],[80],[213],[278]],0x320210), ([[0],[213],[259],[278]],0x310120), ([[0],[9],[222],[287]],0x321201), ([[0],[188],[235],[350]],0x320210), ([[0],[213],[278],[739]],0x310120), ([[0],[161],[166],[235],[350],[588]],0x541431531321302340), ([[0],[213],[278],[511]],0x310120), ([[0],[213],[278],[541]],0x310120), ([[0],[213],[278],[627],[710]],0x432403410120), ([[0],[158],[283],[312],[710]],0x320240412), ([[0],[158],[253],[312],[710]],0x320240412), ([[0],[158],[167],[213],[312],[710]],0x321251502230342403310), ([[0],[158],[312],[582],[710]],0x320340413), ([[0],[158],[312],[422],[710]],0x320340413), ([[0],[158],[213],[304],[710]],0x431321201), ([[0],[158],[213],[309],[312]],0x431423402210), ([[0],[158],[312],[361],[710]],0x431423402), ([[0],[87],[166],[320],[588]],0x431421402), ([[0],[158],[213],[312],[525]],0x431421201423302210), ([[0],[158],[213],[279],[312]],0x321341423402210), ([[0],[158],[213],[312],[664]],0x431421201423302210), ([[0],[158],[165],[312],[710]],0x432413321342403), ([[0],[158],[213],[255],[312],[710]],0x543513514431321201423402210), ([[0],[80],[158],[213]],0x320310), ([[0],[158],[213],[259]],0x320210), ([[0],[158],[213],[312],[705],[710]],0x543514513341421201423302210), ([[0],[158],[312],[608],[710]],0x432412231342402), ([[0],[158],[213],[312],[627],[710]],0x531341543451504520423302210), ([[0],[158],[312],[578],[710]],0x432412231342402), ([[0],[158],[213],[227],[312],[710]],0x321351523342402210), ([[0],[158],[213],[312],[556],[710]],0x541421201504420432302210), ([[0],[158],[213],[312],[710],[724]],0x540514521201520532302210), ([[0],[158],[213],[274],[312],[710]],0x531321342201402210), ([[0],[158],[312],[345],[710]],0x432412231342402413), ([[0],[158],[213],[674]],0x321201), ([[0],[39],[235],[320]],0x320210), ([[0],[158],[213],[289]],0x320210), ([[0],[158],[213],[312],[317],[710]],0x541421524432302210), ([[0],[158],[213],[312],[616],[710]],0x541421201504420432302210), ([[0],[158],[213],[410]],0x320210), ([[0],[158],[213],[312],[694],[710]],0x541421201504420432302210), ([[0],[158],[213],[511]],0x320210), ([[0],[158],[213],[244],[312],[710]],0x321201351342402210), ([[0],[158],[312],[710],[716]],0x432412231342302413), ([[0],[158],[213],[656]],0x321201), ([[0],[158],[312],[387],[710]],0x432412231342402413), ([[0],[158],[213],[357]],0x321201), ([[0],[166],[221],[312],[588]],0x432412401), ([[0],[166],[312],[556],[710]],0x310340410431423402)]

def co35 : List (List (List ℕ) × ℕ) := [([[0],[166],[312],[588],[653]],0x210241431301), ([[0],[161],[166],[312],[588]],0x431421402), ([[0],[166],[312],[588],[604]],0x420430320342413301), ([[0],[166],[312],[574],[588]],0x320340420432413401), ([[60],[288],[428],[690]],0x321302), ([[0],[261],[341],[579]],0x321301), ([[0],[14],[152],[424],[442],[588],[611]],0x431401301340450524564605), ([[0],[14],[152],[424],[442],[588],[678]],0x320210241431301360643624250), ([[0],[14],[83],[248],[260],[310],[694]],0x310351503543340450510521561), ([[0],[14],[64],[248],[260],[310],[694]],0x510540430310120261561621), ([[0],[14],[243],[248],[260],[694]],0x430420310210120251), ([[0],[14],[152],[235],[424],[442],[588]],0x540530340463460614451561625605624631621452523), ([[0],[14],[152],[424],[442],[581],[588]],0x421402210241431351503523342260), ([[0],[14],[152],[424],[442],[720]],0x310350543513341451524), ([[0],[14],[248],[260],[592],[694]],0x432402230340453412451), ([[0],[14],[152],[424],[442],[630]],0x531301350543524), ([[0],[14],[152],[424],[440],[442],[588]],0x310320312352351521201240260), ([[0],[14],[152],[442],[588],[715]],0x530320352513240), ([[0],[14],[260],[537],[694]],0x321241432302), ([[0],[14],[152],[442],[588],[668]],0x310340413321302250240150510421451531), ([[0],[14],[152],[442],[588],[650]],0x320340413421321451302250240524), ([[0],[14],[39],[152],[424],[442],[588]],0x510560635513541401120260), ([[0],[14],[248],[260],[273],[694]],0x430320410210140451), ([[0],[14],[152],[188],[424],[442],[588]],0x510560625512541401130360), ([[0],[14],[248],[260],[694],[723]],0x510530320210150541), ([[0],[14],[152],[391],[424],[442]],0x410430413453451531523), ([[0],[14],[152],[361],[424],[442],[588]],0x542432413451521231403320260), ([[0],[14],[45],[424],[442],[588]],0x420210230340450524532543412312231), ([[0],[14],[58],[248],[260],[310],[694]],0x641624402431321201260261632643652230), ([[0],[14],[88],[248],[260],[694]],0x541524402431321201251532543302), ([[0],[14],[165],[424],[442],[588]],0x310340450524341421412231), ([[0],[14],[152],[225],[424],[442],[588]],0x410450530513451531361360643654623341), ([[0],[14],[248],[260],[297],[694]],0x320310210231351543403420), ([[0],[14],[152],[405],[424],[442],[588]],0x541501401450530513361341360643654623), ([[0],[14],[248],[260],[267],[694]],0x320310210231351543403), ([[0],[14],[153],[248],[260],[694]],0x321251532351543503520302340420230), ([[0],[14],[248],[260],[626],[694]],0x410451524532120402230340420), ([[0],[14],[152],[424],[442],[588],[675]],0x431401301420260360650635543625250), ([[0],[14],[152],[424],[442],[588],[716]],0x650630635613350513341451524504523342561631), ([[0],[14],[152],[424],[442],[536],[588]],0x431401301420250350560635643625), ([[0],[14],[152],[266],[424],[442],[588]],0x431403360643460614451561625605624452631), ([[0],[168],[428],[440],[517],[574]],0x532543504514401420423), ([[0],[168],[188],[428],[440],[574]],0x543524502512201230432), ([[0],[39],[168],[428],[440],[574]],0x543514501521201130431), ([[0],[14],[152],[424],[442],[588],[729]],0x610631301140460650625642635523342643), ([[0],[14],[152],[424],[442],[588],[657]],0x431401301140460650635625642523342), ([[0],[14],[194],[424],[442],[588]],0x543523542504420230210412312231), ([[0],[14],[152],[284],[424],[442],[588]],0x510560615521120251502240430310360631643623624452432341260), ([[0],[14],[248],[260],[388],[694]],0x532542534513341421401403402), ([[0],[168],[428],[440],[540]],0x421401201240430420), ([[0],[14],[248],[260],[694],[747]],0x320310210150531341453503520), ([[0],[14],[248],[260],[694],[717]],0x320310210150531341453503), ([[0],[14],[213],[248],[260],[694]],0x543523512201130302340420230), ([[0],[14],[152],[424],[442],[588],[669]],0x431401301140460650625635523342), ([[0],[14],[248],[260],[663],[694]],0x532542514401120402230340420), ([[0],[14],[152],[424],[442],[588],[752]],0x431401301140460650635625523342), ([[0],[14],[152],[424],[442],[566],[588]],0x431401301140450560635625623342), ([[0],[14],[152],[424],[442],[588],[639]],0x610631301320260650625642635523342250643), ([[0],[14],[152],[424],[442],[588],[687]],0x431401301420320260650635523342625642250), ([[0],[168],[428],[440],[738]],0x430420410)]

def co36 : List (List (List ℕ) × ℕ) := [([[0],[14],[159],[424],[442],[588]],0x310320250312341421231), ([[0],[14],[152],[424],[588],[602]],0x531301501350520240), ([[0],[14],[152],[424],[442],[542],[588]],0x431401301420320260250352), ([[0],[14],[71],[248],[260],[310],[694]],0x521231301302352543340450520561), ([[0],[14],[49],[248],[260],[310],[694]],0x310351503543340450510561521), ([[0],[14],[152],[341],[424],[442],[588]],0x410420250532342412451561625605452631351341260453543), ([[0],[168],[428],[440],[698]],0x431301321320210140431421423432), ([[0],[168],[369],[428],[440]],0x421401431301430310120231342), ([[0],[14],[79],[248],[260],[310],[694]],0x431461624632361603340460654614643650620240230432), ([[0],[14],[152],[424],[442],[551],[588]],0x431401301340460624654605), ([[0],[14],[152],[424],[442],[588],[755]],0x320210241431301360643624652250), ([[0],[14],[152],[424],[442],[588],[684]],0x431401301340420260250650), ([[0],[14],[152],[234],[424],[442],[588]],0x654604614451521201601260630), ([[0],[168],[428],[440],[574],[700]],0x432412402230340453413450410321), ([[0],[168],[250],[428],[440],[574]],0x543513503340450524514520510431), ([[0],[168],[371],[428],[440],[574]],0x540524432302510130340450524514520510431312251), ([[0],[71],[168],[428],[440],[574]],0x543523503340450524514520510432), ([[0],[5],[14],[248],[260],[310],[694]],0x630613301650540430310120261), ([[0],[77],[248],[260],[310],[694]],0x520512231301540430320250532512540510341451), ([[0],[12],[168],[428],[440],[574]],0x543523503340450524514520510432), ([[0],[88],[168],[428],[440],[574]],0x543514401504430320250530543523513341401510), ([[0],[168],[208],[428],[440],[574]],0x543513523512231342402), ([[0],[168],[388],[428],[440],[574]],0x410421231430310351543431523251342402), ([[0],[168],[428],[440],[574],[658]],0x543503423403320210140450), ([[0],[168],[428],[440],[574],[579]],0x543503423403320210140450), ([[0],[168],[428],[440],[574],[730]],0x432412402230340453413450410321), ([[0],[168],[280],[428],[440],[574]],0x543513503340450524514520510431), ([[0],[168],[401],[428],[440],[574]],0x540524432302510130340450524514520510431312251), ([[0],[48],[248],[260],[310],[694]],0x543523503320250532512540510), ([[0],[168],[267],[428],[440],[574]],0x410421231301430310150530543513523342402431251520), ([[0],[168],[428],[440],[537],[574]],0x532512502540514401120230340413451321), ([[0],[168],[428],[440],[574],[717]],0x310351521320210241432452541532503321), ([[0],[168],[428],[440],[574],[676]],0x530543423403320210140450), ([[0],[168],[428],[440],[574],[609]],0x530543423403320210140450), ([[0],[168],[248],[260],[310],[694]],0x520512231301341403540430320250532512540510451), ([[0],[73],[152],[424],[442],[588]],0x431401301120240450524412), ([[0],[152],[373],[424],[442],[588]],0x320210140450514342412421), ([[0],[56],[248],[320]],0x310120), ([[0],[152],[308],[588],[602]],0x420430413), ([[0],[152],[308],[542],[588]],0x320310140), ([[0],[152],[188],[358],[588]],0x430320342413321), ([[0],[270],[710],[739]],0x321301120231), ([[0,30,60,89,90,120,209,269,299,389],[5,64,94,125,364,394],[13,72],[17,76,137,376],[21,80,141,380],[27,86,147,386],[138,268,347,377,407,437,438,538,598,718],[157,337],[185,245,275,444,514,574],[250,359,449,700],[333]],0x9809a8a688568757355a3a65a05a909a0a406a5a10a699767a6a46a16a21a72a70a767a3a97a29a36a47947), ([[0],[12],[241],[250],[692]],0x320312241), ([[0],[270],[515],[588]],0x320310210120), ([[150],[252],[306],[574]],0x321301), ([[150],[216],[444],[702]],0x321302), ([[150],[156],[444],[702]],0x321302), ([[150],[276],[444],[702]],0x321302), ([[150],[186],[444],[702]],0x321302), ([[150],[246],[444],[702]],0x321302), ([[150],[162],[444],[702]],0x321302), ([[0],[158],[199],[422],[710]],0x210230340413), ([[0],[158],[422],[528],[710]],0x430423412), ([[0],[158],[397],[422],[710]],0x432413402312), ([[150],[342],[444],[702]],0x321302), ([[0],[158],[379],[422],[710]],0x210230340310120), ([[0],[158],[422],[708],[710]],0x320240210130), ([[0],[158],[337],[422],[710]],0x320340310120), ([[150],[432],[444],[702]],0x321302)]

def co37 : List (List (List ℕ) × ℕ) := [([[150],[444],[629],[702]],0x321201130), ([[150],[444],[702],[726]],0x321301120), ([[150],[444],[696],[702]],0x321201130), ([[150],[222],[444],[702]],0x321201230), ([[150],[444],[672],[702]],0x310120), ([[150],[444],[654],[702]],0x310120), ([[150],[355],[444],[702]],0x320210), ([[0],[158],[289],[710]],0x210230), ([[0],[158],[367],[422],[710]],0x420432312), ([[150],[402],[444],[702]],0x321201230), ([[150],[444],[533],[702]],0x310120), ([[150],[204],[444],[702]],0x320210), ([[30],[155],[449],[707]],0x321201), ([[150],[444],[599],[702]],0x321201130), ([[150],[444],[558],[702]],0x321201130), ([[150],[444],[618],[702]],0x321201130), ([[150],[155],[449],[707]],0x321201), ([[150],[161],[425],[713]],0x320210231130), ([[150],[439],[444],[702]],0x321302301), ([[150],[229],[444],[702]],0x321201230130), ([[150],[265],[319],[587]],0x310120231230310321), ([[0],[46],[266],[320],[588]],0x210240432), ([[0],[43],[158],[422],[710]],0x432403310321342), ([[0],[158],[222],[422],[710]],0x321302340413341), ([[0],[158],[282],[422],[710]],0x431403320), ([[0],[158],[192],[422],[710]],0x431403320312341), ([[0],[158],[422],[611],[710]],0x320240412), ([[0],[158],[422],[551],[710]],0x321302240412241), ([[0],[158],[422],[581],[710]],0x432413301), ([[0],[158],[422],[521],[710]],0x421231301), ([[0],[158],[422],[710],[719]],0x420230312), ([[0],[158],[360],[422],[710]],0x320340413), ([[60],[268],[322],[590]],0x321301), ([[0],[76],[266],[320],[588]],0x431321201240432), ([[0],[158],[402],[422],[710]],0x321302340413341), ([[0],[158],[422],[432],[710]],0x320240412), ([[0],[158],[372],[422],[710]],0x321302340413341), ([[0],[158],[422],[710],[731]],0x421402230312231), ([[0],[158],[422],[592],[710]],0x320240412), ([[0],[158],[422],[701],[710]],0x321302240412241), ([[0],[158],[422],[622],[710]],0x320240412), ([[0],[158],[243],[422],[710]],0x320340413), ([[0],[64],[158],[422],[710]],0x210231301340423), ([[0],[4],[240],[592],[710]],0x321241201230), ([[0],[4],[240],[592],[613]],0x321241201230), ([[0],[4],[240],[592],[691]],0x210241231230), ([[0],[240],[579],[592]],0x321302301320), ([[0],[4],[240],[592],[594]],0x210241231230), ([[0],[4],[240],[592],[624]],0x210241231230), ([[0],[240],[592],[617]],0x210130321), ([[0],[240],[592],[598]],0x210130321), ([[0],[240],[592],[654]],0x210130321), ([[0],[240],[592],[684]],0x210130), ([[0],[240],[592],[744]],0x210130321), ([[0],[240],[592],[695]],0x321301120), ([[0],[240],[592],[628]],0x321302201230), ([[0],[240],[575],[592]],0x321201130), ([[0],[240],[515],[592]],0x310120), ([[0],[240],[245],[592]],0x320210231130), ([[150],[252],[558],[574]],0x321302310)]

def co38 : List (List (List ℕ) × ℕ) := [([[150],[348],[420],[708]],0x321301), ([[240],[282],[294],[592]],0x320310), ([[0],[246],[598],[708]],0x210130), ([[0],[266],[588],[740]],0x321302), ([[0],[33],[422],[710]],0x321301), ([[30],[162],[240],[592]],0x321201230), ([[150],[162],[432],[690]],0x320310), ([[0],[160],[250],[609],[710]],0x430423412402), ([[0],[160],[250],[710],[717]],0x430423312302), ([[0],[160],[250],[710],[747]],0x431403320), ([[0],[160],[250],[347],[710]],0x430423412402420), ([[0],[160],[250],[676],[710]],0x430423412402), ([[0],[160],[250],[646],[710]],0x432412402403420), ([[0],[160],[250],[437],[710]],0x430423412402420), ([[0],[160],[250],[537],[710]],0x430423412402), ([[0],[160],[250],[597],[710]],0x432412402403420), ([[0],[160],[250],[567],[710]],0x431403420), ([[0],[160],[250],[627],[710]],0x430420413), ([[60],[306],[324],[576]],0x310120230312), ([[150],[263],[438],[690]],0x321302301), ([[150],[162],[245],[702]],0x321302), ([[0],[151],[439],[691]],0x310120), ([[60],[170],[338],[690]],0x321302), ([[150],[249],[348],[700]],0x321302), ([[150],[348],[531],[700]],0x321201230), ([[150],[348],[561],[700]],0x321201230), ([[150],[202],[348],[700]],0x321201130), ([[150],[232],[348],[700]],0x321201130), ([[150],[337],[348],[700]],0x321302201), ([[150],[348],[636]],0x210), ([[150],[348],[700],[708]],0x320312301201), ([[150],[348],[738]],0x210), ([[0],[169],[337],[719]],0x321302), ([[150],[348],[427],[700]],0x320210231301), ([[0],[160],[358],[597],[710]],0x430413321), ([[0],[160],[358],[627],[710]],0x420210140430413), ([[0],[154],[160],[358],[710]],0x430320240410), ([[0],[156],[270],[318],[354],[588]],0x540524420432412), ([[0],[156],[270],[318],[588],[748]],0x430410310120250532543512), ([[0],[156],[270],[298],[318],[588]],0x540510410130321302342453), ([[0],[160],[184],[358],[710]],0x320210140420432312), ([[0],[150],[241],[700]],0x321201), ([[60],[178],[250],[698]],0x310120230312), ([[150],[241],[252],[700]],0x310321302201130), ([[0],[155],[301],[439]],0x321201130320), ([[0],[164],[259],[710]],0x321201230), ([[0],[169],[428],[691],[710]],0x321302310140421402), ([[0],[169],[618],[691],[710]],0x421402230), ([[0],[169],[175],[691],[710]],0x421402230), ([[0],[169],[235],[691],[710]],0x421402230), ([[0],[159],[177],[588]],0x310120), ([[0],[598],[700]],0x210), ([[0],[10],[251],[438],[588]],0x432413403421402430), ([[0],[10],[260],[517],[690]],0x430420432413412), ([[0],[10],[260],[577],[690]],0x432412402430413421), ([[0],[10],[260],[547],[690]],0x432412402430413421), ([[0],[10],[260],[607],[690]],0x432412402430413421), ([[0],[10],[260],[690],[697]],0x432302340413312), ([[0],[260],[637],[690]],0x321201), ([[0],[10],[260],[690],[727]],0x432312302340413321)]

def co : List (List (List ℕ) × ℕ) := co0 ++ (co1 ++ (co2 ++ (co3 ++ (co4 ++ (co5 ++ (co6 ++ (co7 ++ (co8 ++ (co9 ++ (co10 ++ (co11 ++ (co12 ++ (co13 ++ (co14 ++ (co15 ++ (co16 ++ (co17 ++ (co18 ++ (co19 ++ (co20 ++ (co21 ++ (co22 ++ (co23 ++ (co24 ++ (co25 ++ (co26 ++ (co27 ++ (co28 ++ (co29 ++ (co30 ++ (co31 ++ (co32 ++ (co33 ++ (co34 ++ (co35 ++ (co36 ++ (co37 ++ (co38))))))))))))))))))))))))))))))))))))))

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

set_option maxRecDepth 20000 in
lemma co15_ok : co15.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co16_ok : co16.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co17_ok : co17.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co18_ok : co18.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co19_ok : co19.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co20_ok : co20.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co21_ok : co21.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co22_ok : co22.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co23_ok : co23.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co24_ok : co24.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co25_ok : co25.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co26_ok : co26.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co27_ok : co27.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co28_ok : co28.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co29_ok : co29.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co30_ok : co30.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co31_ok : co31.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co32_ok : co32.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co33_ok : co33.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co34_ok : co34.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co35_ok : co35.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co36_ok : co36.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co37_ok : co37.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co38_ok : co38.all cutOk = true := by decide +kernel

lemma co_ok : ∀ r ∈ co, cutOk r = true := by
  intro r h
  simp only [co, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · exact List.all_eq_true.mp co15_ok r h
  · exact List.all_eq_true.mp co16_ok r h
  · exact List.all_eq_true.mp co17_ok r h
  · exact List.all_eq_true.mp co18_ok r h
  · exact List.all_eq_true.mp co19_ok r h
  · exact List.all_eq_true.mp co20_ok r h
  · exact List.all_eq_true.mp co21_ok r h
  · exact List.all_eq_true.mp co22_ok r h
  · exact List.all_eq_true.mp co23_ok r h
  · exact List.all_eq_true.mp co24_ok r h
  · exact List.all_eq_true.mp co25_ok r h
  · exact List.all_eq_true.mp co26_ok r h
  · exact List.all_eq_true.mp co27_ok r h
  · exact List.all_eq_true.mp co28_ok r h
  · exact List.all_eq_true.mp co29_ok r h
  · exact List.all_eq_true.mp co30_ok r h
  · exact List.all_eq_true.mp co31_ok r h
  · exact List.all_eq_true.mp co32_ok r h
  · exact List.all_eq_true.mp co33_ok r h
  · exact List.all_eq_true.mp co34_ok r h
  · exact List.all_eq_true.mp co35_ok r h
  · exact List.all_eq_true.mp co36_ok r h
  · exact List.all_eq_true.mp co37_ok r h
  · exact List.all_eq_true.mp co38_ok r h

def qo0 : List (List ℕ × List ℕ) := [([246,264,276,343,433,445,575,714],[450]), ([174,186,246,276,445,473,503,515,557,575,617,695,737],[450]), ([246,264,276,343,433,575,714],[450]), ([85,246,264,276,385,445,575,714],[450]), ([264,276,306,343,433,575,605,714],[450]), ([246,264,276,343,373,433,445,575,594,714],[15,450]), ([20,49,50,79,109,139,140,199,289,379],[450]), ([174,186,216,276,306,473,503,515,545,557,575,605,617,695,725,737],[450]), ([9,38,39,68,98,128,129,188,368],[570]), ([43,133,162,192,222,306,343,372,402,433,605],[450]), ([69,99,165,219,248,278,309,464,548,608],[260]), ([163,187,193,217,223,307,457,463,493,606,637,643,667,673],[450]), ([151,235,300,325,564,624,629,636,666],[570]), ([147,266,296,345,386,435,447,577,595,644,716,746],[320]), ([85,146,246,385,445],[450]), ([8,67,97,128,163,307,367,397,606],[301,450]), ([49,79,109,139,198,199,258,288,289,378,379,528,588,708],[450]), ([145,264,343,384,433,445,575,714],[450]), ([128,247,277,356,367,416,428,446,576,588,655,697,727,745],[301,450]), ([156,174,186,216,455,473,503,515,545,557,617,635,695,725,737],[450]), ([13,43,72,102,133,162,192,222,306,372,402],[450,600]), ([156,198,258,288,427,527,569,587,629,707],[546]), ([163,246,276,343,445,575,606,714],[450]), ([85,264,276,306,385,575,605,714],[450]), ([156,210,300,390,421,521,569,581,629],[546]), ([34,124,153,213,327,334,424,483,626,663],[442]), ([174,186,246,276,445,473,515,557,575,617,695],[450]), ([264,276,306,343,373,433,575,594,605,714],[15,450]), ([165,248,278,345,447,464,548,577,608,644,716,746],[320]), ([27,86,116,147,296,326,386,416,595,625],[320]), ([246,264,276,343,373,433,445,575,594,714],[15,435,450]), ([43,73,133,192,306,343,372,373,433,605],[15,450]), ([151,300,331,564,624,629,630,636,660,666,702,732],[570]), ([2,32,122,151,325,624],[570]), ([186,246,276,366,445,515,527,557,575,587,617,695,707,737],[450]), ([188,248,278,357,447,458,464,482,488,517,548,577,656,686,746],[260]), ([198,258,288,337,367,378,397,427,527,528,587,588,707,708],[450]), ([259,289,356,416,428,446,576,588,655,697,727,745],[301,450]), ([128,236,356,367,416,428,559,565,588,619,655,697,727,745],[301,450]), ([247,259,289,356,416,428,446,588,697],[450,487]), ([38,158,163,187,193,217,223,307,338,457,463,493,637,667],[421,450]), ([43,133,162,192,222,306,343,372,373,402,433,605],[15,450]), ([265,283,313,344,404,434,553,715,733],[546]), ([156,198,258,288,569,587,629,707],[546]), ([252,253,283,421,422],[546]), ([55,145,174,204,234,318,384,414,617],[546]), ([175,235,300,564,629,636,684],[570]), ([49,139,168,198,228,312,378,611,678],[570]), ([174,186,216,276,306,473,515,545,557,575,605,617,695,725],[450]), ([168,348,467,527,551,557,605,611,647,659,707,713,719,731,737,749],[13,450]), ([174,186,216,276,473,503,515,545,557,575,605,617,695,725,737],[450]), ([198,199,258,288,289,378,379,527,528,587,588,707,708],[450]), ([246,276,343,433,445,575,714],[450]), ([186,246,276,445,473,503,515,557,575,617,695,737],[450]), ([145,174,354,384,414,445,473,503,515,557,575,617,695,737],[450]), ([236,259,289,356,416,428,588,619,697],[450,487]), ([174,186,246,276,473,503,515,557,575,617,695,737],[450]), ([85,246,264,276,295,385,445,575,594,714],[435,450]), ([156,174,186,216,455,473,515,545,557,617,635,695,725],[450]), ([39,69,99,159,188,219,248,278,458,464,488,548],[260])]

def qo1 : List (List ℕ × List ℕ) := [([177,242,272,357,452,476,506,512,542,656,686,692,722],[260]), ([78,108,174,228,257,287,318,473,557,617],[269]), ([165,248,278,345,464,548,577,608,644,656,674,716,746],[260]), ([248,278,447,464,548,577,608,716,746],[260]), ([8,67,97,163,307,606],[600]), ([199,289,379,527,528,557,587,588,617,707,708,737],[19,450]), ([85,246,264,276,385,445,575,594,714],[15,450]), ([54,84,114,174,203,293,354,384,414,473,503,653,713,743],[450]), ([156,198,258,288,527,569,587,629,707],[546]), ([1,60,90,121,210,300,360,390,629],[570]), ([253,265,283,344,374,404,434,523,553,703,715,733],[546]), ([247,265,356,386,416,446,517,697,715],[546]), ([156,198,258,288,427,569,587,629,707],[546]), ([38,68,98,128,188,247,368,517,697],[570]), ([291,321,346,436,536,561,596,645,675,741],[448]), ([151,235,300,325,564,624,636,666],[570]), ([151,300,331,564,624,629,630,636,660,702,732],[570]), ([151,235,300,564,624,629,636],[570]), ([82,172,202,261,352,382,531,555,615,651,693,711,723],[178]), ([2,32,122,151,331,624,702],[570]), ([9,38,39,68,98,128,129,188,218,368,398],[570]), ([175,235,300,564,629,636,666,684],[570]), ([300,331,421,521,581,629,630,660,666,702,732],[570]), ([9,38,39,68,128,129,188,368],[570]), ([148,267,297,346,387,436,448,578,596,645,717,747],[321]), ([145,445,515,527,557,575,587,617,695,707,737],[450]), ([162,245,275,342,444,461,545,574,605,641,713,743],[317]), ([41,71,131,190,340,341,370,371,431,591,640,711],[13,260]), ([171,296,326,351,452,470,476,482,500,506,566,650,680,746],[423]), ([143,183,243,352,412,442,512,513,693],[3,423]), ([513,525,543,555,573,585,603,615,627,634,664,682,693,705,723,753],[5]), ([50,170,199,283,289,313,350,469,499,733],[450]), ([163,193,223,307,367,397,493,528,588,606,643,673],[450]), ([67,97,163,246,276,307,367,397,606],[450]), ([165,464,470,494,530,548,554,560,602,608,669,710,728,752],[10]), ([244,443,452,513],[3,124]), ([39,69,99,159,188,219,248,278,339,369,399,458,464,488,548],[320]), ([4,34,124,153,327,626],[602]), ([8,67,97,128,163,307,367,397,606],[301,318]), ([128,236,356,367,416,428,559,565,588,619,655,697,727,745],[260,301,450]), ([177,357,452,458,464,476,482,488,506,542,548,554,566,656,686,722,746,752],[260]), ([163,193,199,223,289,428,493,528,588,606,643,673],[301,450]), ([236,259,289,356,416,428,559,565,588,619,655,697,727,745],[301,450]), ([259,289,356,416,428,446,588,655,697,727,745],[301,450]), ([259,289,356,416,428,446,588,655,697,727,745],[105,301,450]), ([15,45,135,170,314],[428,463]), ([83,113,179,233,262,292,323,478,562,622],[244]), ([80,110,230,259,289,320,380,410,559,565,619],[301,450]), ([50,170,199,259,283,289,313,350,469,499,733],[301,450]), ([128,163,193,223,307,367,397,428,493,528,588,606,643,673],[301,450]), ([37,67,97,127,186,246,276,337,366,367,397,427,527,587,707],[450]), ([4,333,423,523,625,662,703],[62,301]), ([4,153,213,333,393,488,662],[62,301]), ([230,236,259,289,320,380,410,559,565,619],[301,450]), ([147,356,384,414,416],[26,246,450,487]), ([147,356,384,386,416],[26,246,450]), ([247,308,356,416,446,464,494,517,577,607,644,674,697],[487]), ([186,246,264,276,343,433,575,714],[450,487,611]), ([174,186,246,276,515,575,617,695],[450]), ([174,287,317,354,384,575,617,653,695,725],[26,611])]

def qo2 : List (List ℕ × List ℕ) := [([174,257,287,354,384,575,617,653,695,725],[26,611]), ([19,78,108,288,587,617],[611]), ([200,230,236,259,289,320,380,410,619],[450,487]), ([186,246,264,276,343,433,575,714],[450,487]), ([49,139,198,228,312,378,408],[450]), ([13,72,102,168,312,611],[713]), ([15,44,74,103,104,134,403],[487,713]), ([236,308,326,416,482,517,577,607,644,656,674,686,746],[487]), ([236,308,326,416,464,482,494,517,577,607,644,656,674,686,746],[487]), ([165,248,278,345,464,548,577,608,644,716,746],[260]), ([83,244,262,274,353,383,443,573,652,694,712,724],[179]), ([262,274,304,341,431,490,573,603,652,670,712,724],[179]), ([41,131,160,190,220,304,341,370,431,490,603,670],[179]), ([59,149,178,238,322,359,449,508,621,688],[437]), ([264,276,306,343,433,575,594,605,714],[435,450]), ([12,41,101,131,132,341,401,431,531],[260,442]), ([178,208,232,238,322,388,418,477,537,561,567,621,717,747],[466]), ([131,250,359,370,431,449,591,700],[466]), ([12,131,132,431,531],[260,442]), ([121,306,421,521,581,605,701],[13,450]), ([156,251,281,336,455,461,485,521,551,635,665,701,731],[269]), ([244,274,341,371,544,592,604,640,712,742],[13,442]), ([161,274,304,341,371,460,544,592,604,640,712,742],[13,442]), ([168,467,473,497,551,557,605,611,713,731],[13]), ([156,281,311,336,455,461,467,485,491,497,551,635,665,731],[269]), ([262,292,359,431,478,562,591,622,658,700,730],[304]), ([4,34,124,153,327,626],[572]), ([198,258,288,337,367,397,427,527,528,587,588,708],[450]), ([147,356,384,386,416,447,577],[15,26,246,450]), ([246,264,276,343,433,714],[450]), ([69,99,165,248,278,464,548,608],[260]), ([262,292,466,472,490,496,532,562,646,652,664,670,676,712,742,753],[250]), ([264,276,343,433,714],[450]), ([264,276,343,433,575,605,714],[450]), ([17,222,312],[26,258]), ([120,348,389,420,438,580,719],[509]), ([384,575,576,605,606,655,713,714,715,745],[26,450]), ([152,182,332,452,506,511,565,625,632,680,703,733],[158]), ([248,278,458,464,482,488,548,577,644,746],[260]), ([254,284,458,464,482,488,524,554,644,704,734],[242]), ([44,134,163,223,307,344,434,493,606,673],[332]), ([524,536,554,566,584,596,608,614,626,645,663,675,704,716,734,752],[16]), ([2,25,84,114,122],[450,521]), ([54,114,144,203,233,293,323,354,383,384,413,414,444,514,574,653,683],[521]), ([27,57,86,116,147,152,206,236,326,386,416],[493,600]), ([134,253,373,422,434,594,703],[493]), ([49,168,198,228,312,378,408,611],[450]), ([467,473,491,497,503,545,551,557,605,641,647,653,659,671,677,713,725,731,737,743,749],[450]), ([188,248,278,458,482,488,517,548,577,644,662,746],[260]), ([168,348,467,497,551,605,610,611,647,659,677,713,719,731,749],[13,18,450,600]), ([247,248,517,576,577,655],[18,600]), ([24,144,453,507,633,681],[242,267]), ([154,249,279,334,453,459,483,519,549,633,663,699,729],[267]), ([188,248,278,447,458,464,482,488,517,548,577,746],[260]), ([27,86,147,296,326,386,625],[320]), ([188,248,278,447,464,482,488,517,548,577,644,662,746],[320]), ([84,145,264,384,433],[450]), ([13,43,72,102,133,306],[450,600]), ([246,264,276,343,433,445,714],[450]), ([68,152,188,218,247,368,517,547,697],[27,600])]

def qo3 : List (List ℕ × List ℕ) := [([188,248,278,447,458,464,482,488,517,548,577,644,662,746],[320]), ([156,216,251,281,330,390,420,461,485,521,551,580,659,701,731,749],[450,600]), ([24,83,113,293,323,592,622,659,731],[421,616]), ([43,73,133,192,306,343,372,373,433,605],[15,450,600]), ([43,133,162,192,222,306,343,372,373,402,433,605],[15,450,600]), ([85,246,264,276,385,445,575,594,714],[15,450,600]), ([27,86,147,266,296,386,595],[320]), ([43,133,162,222,306,343,402,433,605],[450]), ([2,25,32,84,114,122],[157,450]), ([248,278,357,447,464,548,577,608,656,716,746],[260]), ([135,320,374,404,435,476,500,506,535,595,680],[27,308]), ([153,266,296,333,435,452,566,595,626,632,704,734],[308]), ([13,43,72,102,133,162,192,222,306,372,402],[258,450]), ([534,547,576,606,607,655,673,714,715,745],[74]), ([216,251,281,306,330,390,420,461,521,551,580,659,701,731,749],[258,450]), ([216,306,330,390,461,521,545,551,605,659,701,731,749],[450]), ([199,289,379,527,528,557,587,588,617,707,708,737,739],[19,29,450]), ([37,97,127,186,216,276,306,337,366,367,396,397,427,527,587,707],[450]), ([246,264,276,343,373,433,445,575,594,714],[15,450,600]), ([246,264,276,343,373,433,445,575],[15,450,655]), ([264,276,306,343,373,433,575,605],[15,450,655]), ([170,469,499,535,553,559,565,607,613,674,715,733,751],[15]), ([264,276,306,343,373,433,575,605,714],[15,450]), ([246,264,276,343,373,433,575,594,714],[15,26,450]), ([167,292,322,466,472,478,496,502,508,562,621,658,676,688,742],[71]), ([168,222,228,312,402,408,467,473,497,503,551,557,611,731,737],[450]), ([246,264,276,343,373,433,575,594,714],[15,450]), ([174,186,216,276,306,515,545,575,605,617,695,725],[450]), ([154,453,459,483,519,543,549,567,621,627,688,699,747,753],[29]), ([258,288,345,435],[6,29]), ([174,186,246,276,445,473,515,557,575,617],[450]), ([198,199,258,259,289,379,428,527,528,588,708],[269,450]), ([49,78,79,109,198,257,258,288],[269]), ([110,230,289,320,410,559,565,619,739],[450]), ([198,199,258,259,289,379,527,528,587,588,708],[29,269,450]), ([49,79,198,199,258,259,289,379,428,528,588,708],[269,450]), ([128,198,258,337,367,397,427,428,527,528,588,708],[269,450]), ([49,78,108,109,198,228,257,287,288,318],[269]), ([158,193,253,283,392,457,463,523,541,553,601,721],[421,450]), ([264,276,306,343,373,433,575,594,605,714],[15,435,450]), ([160,253,283,340],[15,24,421]), ([158,193,223,283,313,338,457,463,469,493,541,553,601,637,649,667,709,721,739],[421,450]), ([158,193,253,283,338,457,463,541,553,601,637,649,667,709,721,739],[421,450]), ([292,322,490,508,513,543,573,603,652,664,670,682,742,753],[449]), ([292,322,347,437,478,502,508,537,562,597,646,676,742],[449]), ([41,101,131,220,310,341,401,431,466,490,496,670],[449]), ([163,187,193,217,276,306,307,463,606,643],[15,435,450]), ([125,195,255,334,394,424,425,524,525,705],[15,435]), ([153,278,308,333,452,458,464,482,488,494,548,632,662,728],[435]), ([46,76,195,196,255,256,376,425,525,705],[15,435]), ([139,209,348,408,438,538,659,719],[29,449,450]), ([139,209,348,378,408,438,659,719],[29,449,450]), ([17,46,47,76,137,196,256,376],[15,435]), ([160,161,305,460,490,491],[2,15]), ([244,274,421],[15,22]), ([43,73,163,192,193,306,343,372,373,605],[15,450]), ([315,471,495,501,530,560,590,614,620,651,669,675,681,752],[22]), ([162,216,222,306,402,461,467,473,491,497,503,545,551,557,605,725,731,737],[450]), ([163,193,246,276,343,373,445,575,594,606,643,714],[15,450]), ([193,199,223,259,283,289,313,338,428,469,493,528,588,637,649,667,709,739],[421,450])]

def qo4 : List (List ℕ × List ℕ) := [([43,73,133,306,343,373,433,605],[15,450]), ([163,187,217,306,307,457,606],[11,450]), ([304,460,484,490,519,549,579,603,609,640,664,670,688,753],[11]), ([174,186,246,276,445,473,503,515,575],[450]), ([150,323,330,421,521,581,701],[294]), ([253,283,421,422],[546]), ([174,204,228,234,318,384,414,617],[546]), ([49,139,198,228,312,378,611],[570]), ([174,204,228,234,318,384,414,533,557,563,617,713,743],[546]), ([264,265,433,434],[546]), ([43,73,103,133,192,252,282,372,433,533,593,713],[546]), ([57,87,117,147,266,436,536,716],[448]), ([215,256,286,365,395,526,544,556,586,616,694,706,724,736],[154]), ([59,89,119,268,438,538,598,718],[420]), ([59,89,119,268,298,538,568,598,628,718,748],[420]), ([293,323,348,438,538,563,598,647,677,743],[420]), ([168,222,228,312,402,533,557,563,713,743],[546]), ([156,198,258,288,427,527,587],[546]), ([29,212,302],[546,570]), ([4,7,124],[154,162]), ([9,550,665,754],[154,162]), ([164,194,224,253,283,344,374,404,523,553,607,703,715,733],[546]), ([247,265,356,386,416,446,517,697],[546]), ([156,210,300,390,521,551,569,581,611,629,749],[546]), ([26,55,56,85,115,145,146],[546]), ([267,279,309,346,436,578,608,657,675,717,729],[154]), ([46,136,165,195,225,309,346,375,436,608,675],[154]), ([174,228,318,323,557,617],[294]), ([168,198,222,228,312,378,527,551,557,611],[570]), ([49,139,168,198,228,312,378,611],[570]), ([5,64,125,244,274,364,573],[328]), ([21,51,141,170,200,230,613,650,680],[570]), ([192,222,282,312,372,402,433,521,533,551,581,593,611,713],[546]), ([175,235,300,564,636,666,684],[570]), ([190,239,250,280,419,520,550,568,640,700,730,748],[178]), ([10,129,130,398,429,529],[548,570]), ([9,10,129,398],[548,570]), ([57,147,176,206,236,320,386,416,619],[548]), ([78,108,174,198,228,378,408,617],[665]), ([151,235,300,564,624],[570]), ([261,273,303,340,430,572,602,651,669,711,723],[178]), ([40,130,159,189,219,303,340,369,430,602,669],[178]), ([53,82,143,172,202,352,382,615,693],[178]), ([49,139,168,198,228,312,378,408,611],[324,570]), ([9,38,39,68,98,128,129,188,368,398],[570]), ([163,223,265,307,344,434,606,673,715],[332]), ([58,148,177,237,321,358,448,620,687],[436]), ([291,321,358,448,590,620,639,687,699,741],[436]), ([154,279,309,334,549,633,663,729],[436]), ([231,232,321,322,412,513,681,682],[340]), ([151,235,300,325,564,624,629,636],[570]), ([32,122,151,325,332,422,624],[570]), ([295,325,332,422,594,624],[570]), ([193,223,373,403,516,534,564,594,624,643,673,696,702,714,726,732,744],[570]), ([218,332,362,392,422,547,553,668,751],[570]), ([165,290,320,345,560,644,674,740],[248]), ([40,70,100,130,340,430,530,590,639,669,710],[248]), ([70,100,166,220,310,400,549,609,729],[248]), ([38,128,187,217,277,307,367,397,547,643,655,673,727,745],[570]), ([38,128,187,217,218,277,307,367,397,398,547,727],[570])]

def qo5 : List (List ℕ × List ℕ) := [([165,260,290,345,530,560,644,674,710,740],[248]), ([128,198,258,288,337,367,378,397,427],[570]), ([38,128,187,193,217,223,307,367,397,643,673],[570]), ([75,105,171,225,254,284,315,375,405,554,614],[326])]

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

def X0 : List ℕ := []

def X1 : List ℕ := [450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509]

/-- The check of one leaf with the lists of this file. -/
def K (F X : List ℕ) (D q ws j m cs m' cq : ℕ) : Prop := leafOk st F X co qo D q ws j m cs m' cq = true

instance (F X : List ℕ) (D q ws j m cs m' cq : ℕ) : Decidable (K F X D q ws j m cs m' cq) :=
  inferInstanceAs (Decidable (leafOk st F X co qo D q ws j m cs m' cq = true))

lemma E {F X : List ℕ} {D q ws j m cs m' cq : ℕ} (h : K F X D q ws j m cs m' cq) : Claim F X :=
  leaf st_ok co_ok qo_ok h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g0 : (K [22,157,263,450] (9 :: 475 :: 14 :: 176 :: X0) 9 10 0x58c99e148be724df77b6db451435b3d8999c24e7f241addc9ae2cd8e3e3a567960f79d38d8d79454227c58f20f213286bf054319f04293e96a26423a7691fdaaba79c0c3da7116506d0b7514f32a750309e7350724119ed8b986d3100e0bc2071860870510ae2e1c655fd6a5ba3ff0f37ef2d862a8c04c5a37737ac9089c75bb0bdae8e697eaae5c011ae1814901c7c4d860a21f9586c98e60451d6cd8fe4c59a670907d547a753e22 0 14 0x581440106040004b87a802590cb0095c32802570c90091c478024711d00908470027911b0090846802570c80095c31c0242119009 0 0 ∧
    K [157,263,450] (22 :: 9 :: 475 :: 14 :: 176 :: X0) 7 8 0x70248b894344882465dca4031c29c1ef35a11e63c9f71e5ea522240be1e44b8d3e25f291ebd7afbebc49242954971c503872263faf76191012e34d0546047171204e9e1c7c68d2e2429f0e04e110e30a871c2c8b73a44088f2843210264f8702487d156bf388febc4e959df11f421c4931fa40892284619323108a28051957234e010804b9d0a25e9304a6081525c08f040c09116ed681023d489041490d3410493 0 12 0x9c00000590cb0075c32801d70c90071c47801c711d0070847001f911b0070846801d70c80075c31c01c2119007 1 0x55001 ∧
    K [245,263,450] (157 :: 9 :: 475 :: 14 :: 176 :: X0) 29 30 0xe517a04caf0f9abd71ee7f95e8d276671ca89d72493977ea9d7c982c1ffe34bb2bc1d6d9e49ea5e72929dfee4642bbe470d4eb5552a1d919359bfbbb33417ade616b594d7ea6e32e820fd2fad7ee67f7867625445493891f58bf52b7a66714e6f646239fee5fc8d0574e2755fb139139153e94e984ef3b80d9c9ba08f3555a28593873151590813a62d241115ae5c952b2c5039d506faa60fc5b63fb928333351445b4c1a1448292f1cf116e014f3e23b9c8d0b11a0c98bf7045d35c03e129ac91cf8dc6a5bca985f1016c82ca31aedd0f12620dd48f40dea15d91317937377d8a16a527245997bf6aa0c210b131d42e 0 12 0x9c000011701201d5c0e4075900301d5c0e0075701401d5c044075701001d5c0dc075701301d5c03c075700b01d 0 0 ∧
    K [263,450] (245 :: 157 :: 9 :: 475 :: 14 :: 176 :: X0) 240 241 0x4b2819aad65aee17b90e37ab8c376b63c9b5d6b4d109a6fa169156752c26f0d77851f34a94249005e19ef682319a3efffc2037617a3e584aaf875573d6a0cd5b97f2d14e62e3112ae0ee7e1e9e5f176d33426e22dc061884c1b0fb6c301f02a8cbde17dc4a86832c5abaec5aed30ad49b98bf096f07c486698ff40af9f0abca4ec0b6b513e40763d680c0110bd6eecb299f461086a0eea2e06503c3ebb5401b644b6dd11577185e3fd7e99ca703b76594d87b7dd0bc09dde33224558f009174d81ad1fc2c495e2a73b9a44cc088acf311605450be272b75f037efdad4f4b92b1d15e1f7b7afb2b312b90ef 0 9 0x1611f0068c1a400a3052002b823c00990cb0f05c3203c170ca0f05c31c3c170c90f0 2 0x604b02209d ∧
    K [534,253,301,450] (263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x27195e528d6709db94b5318859f0a6f78eda3385375ad6bba433194a3385296df6588c652bd31085635942758d75c96a93a460f93ecf841fbb6b907fef2a5b9e873b69533083ef2a5e3 0 54 0x34488004d21900134860004d0540013485c004d121001e48580079024001e485400792140019884c0079212001e48440060210001e483c006020e001e40a00079120001e4834007920c001e482c0054053001e48280079209001e48200058207001808180061205001e4810007920300150808006d2010011c800007a1ff001e47f800791fd001e47f0007a1fb0010c7e800791f9001e47e0006e1f7001e47d800791f5001e47d0006d1f3001e47c800791f10010c7c000791ef001347b800791ed001c87b000711eb001 0 0 ∧
    K [377,253,301,450] (534 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 16 17 0xd7e61301e46a3e8843245a65c063893fa06612acf71ad1c441c12b8b977ce62445d9fda094e82c1ce8cdf82b36f45d198b29bfd067a42fc7c225938aa0abeb3397c130bb5392a7d27a1ebd9734b40dff0fd26b41e7691d193719905b4cce39d45d577a482d042711cb7d1c31f903702cc7fe823306ad23df7225d5fd4d482e0db459da3e9cb7a9bac990b4977cf7bfa9caf4fc4f8185e263940cfd62cf1ec6a2014bfe394edd99ca642d4bc215d6958ff5c428035477d 0 28 0x4c48c00bd000002e40900426077010801d80439075010e40a00439074010801cc0439072010e41c404390700105014c043906f010e41b8043906d010802600421097010e4258043a06c010e4254040706b010e41a80439094010e424c0439092010e42440432090010 0 0 ∧
    K [304,253,301,450] (377 :: 534 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x2c626b525a778ca3d69d3da3eeef35392c3a459ea4da3113328d8289b117ec29e04b79d78e80f46a48d197035ce5d8242cae88792901cc3572a5c2b4ab2f3748bf61a6ccdf3d61bf61ceb3654405301d034ee31650b5a2e52aa812d9a6e4d4ff7b0588ddc4 11 27 0x16040001e409000a6077002801d800b9075002e40a000b9074002801cc00b9072002e41c400b90700025014c00b906f002e41b800b906d0028026000a1097002e425800ba06c002e4254008706b002e41a800b9094002e424c00b9092002e424400b2090002 0 0 ∧
    K [129,253,301,450] (304 :: 377 :: 534 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x24ea5bd7acd9818b2e010ae2f1e9b1f959df34867e3b883ace38e4d3216440b52e7cc27cfdf46b349e80dff5db3b4504306a9df1667092588a482bcb00860aad0f8972b23d87965ac37e1acc370d68f7444a8d50bb5a5112ff90a16b6ef033c6cf7009e6f3eb1749f34d6a539946f841f571fc807cf09b7590a9d88ac5b9bf321b16f263d516fc92cd26c1f4264c1de7ca07fb241a7d89c0d0df4132cf4f6dfa7db72447b46499bf51bfcd5bd69ee23443 0 24 0x5c00000f902400a981dc02a007600ae41d402b902800ae41d002a007300ae41c802b907100ae41c0029405300ae41bc02b906e00ae41b402a021a00ae81b0028706b00ae41a802b909400ae424c02b909200ae424402b209000a 0 0 ∧
    K [27,253,301,450] (129 :: 304 :: 377 :: 534 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 13 14 0x5d50cc31ff4485b88f25db6f33ec5320b3fda5dfabf73406c700c926e7c96d64c7e53cf9b92df4619b054fa46b20d370bf7c59ec4d1474f843d0166fd1c2b358fe7a2a86ec1ec76d8e5f2395c6828061bbfd95a35476477b87bc9d71de6408530fb476cc4d20b2d40fade6a2faa4ad836940144263d89fa264a6e3d2f4f3ec9b956ddf78038b7b86ae06a4c0aa161e6ec8004859ebf1004de18d6a8e21bc208a09accc6c16152078fdfa29317f65deaaef1078668edea6c4f4f9f10a93 0 29 0x180060045c0000095124001e4090036607700d801d8037907500de40a0037907400d801cc037907200de41c4037907000d5014c037906f00de41b8037906d00d80260036109700de4258037a06c00de4254034706b00de41a8035b21f00d6c878035b21d00dcc870037321b00d 0 0 ∧
    K [253,301,450] (27 :: 129 :: 304 :: 377 :: 534 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 17 18 0x887622d449a8aa043702321959de9e4deffccf5d7adc89e2e14cde6008945d0d976451791fc24a7a9ecf4d6a872b62fb226fabe7656d309f45763217ad642fc0dc8cb1d40b69c5fa7b21577257c12801055310a362a9a8ca724986ea58864e5fc4f95a28f08ebf4201e978501ee2033b12a09f0b9ffd05414731a4aeaa828b437ecde14009aa552f330ec4c6afd91f7c31f35ed78e94cbc80f148ab865832d3ff06003f78d7f0839d4a9b2d7767a1cf082fce189d5b160e192ca733f900b260c5b10a7c7b921c15aa78e245cffc981ed1cdd51 0 29 0x18006002d0880006f000001e40900466077011801d80479075011e40a00479074011801cc0479072011e41c404790700115014c047906f011e41b8047906d011802600461097011e4258047a06c011e4254044706b011e41a80479094011e424c0479092011e42440472090011 0 0 ∧
    K [159,269,153,3,1,301,450] (253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0xed9349bdb14701b6f838d74525f3f2e14210eac97ac422596149ec9d249002eb1da865de91c364d505b1884e655ac5415b796f8912faf8f39e4e058083495a07e5974a29179366e00505a7a6699f9256935c0544081e73991137dad50e9ec5588d46126753c4bfaa8997e256ab68ea02874a122b4b356559be07bd2454caa6facb9b79678bc178eb79482e7e73aee8d8a6 0 1 0x1221006 1 3 ∧
    K [515,317,269,153,3,1,301,450] (159 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x85eaf97e70a43318d1f6d5215b7edfa46b1e4a7185214fc6928f6108c6177ca32b4691f463484a51ac211f6a519da93b4233cc673846f5e62de842b6c5a19f4a309d1f4e62518e9f08f3d086eb2b46108c651a4e928421 0 18 0xac8b8005322d001ac8b0006b22b0015c8a8006c229001c48a00070227001ac1e0006b057001ac8980070225001ac158006b05500104890005c223001ac0900043222001 0 0) ∧
  (K [490,317,269,153,3,1,301,450] (515 :: 159 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0xcf0de13f3ca9ff0f743f34b0d75cb0f3a872dbccb4c71ca0c7bc30c73c75d77d71c77c54c22472cf1c3a3f1ca1521c70461af1c31c93c32c72412cb0c764b4c7345093bc38892430c63c67860cb1c70c72518452538db0d75c70c379384f2d5484fc70ce1c9a678e91c33c7a3f0c7cfb0c31ff29b1c32c72cb2c33db0c30c3 0 8 0x48c400f7230003dc49800c122f0030449400c3058003ac0a000eb024003 1 1 ∧
    K [317,269,153,3,1,301,450] (490 :: 515 :: 159 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 11 12 0x12510c89b42de98c7402bd9fe8d5e4cacb497758d62933e490bdfd28cfead1971a7e48d916c20ca01c0397a1e7526e9f97250dfb98bceac8e07307b75d43a4c75c63e87d67ae8054cb10ae8afebad1b1d6a4a98d56872654b12e1922eab453e6e8f225394da19afc48f2de7fff719a1995a577f2d460ea02670139b8df6b969a1090bc740955085ed30c89f43bf35ec3a73a6c6594fdeece3f537e7e99e614d203d2926acbbb057f1e4f3bea4079cf8ab1586dca384b 0 10 0xcc8c8009c0060020449402eb02400bac1e002eb05700bac0a002f712600bac15802eb05500b 3 0x5600200f004000005 ∧
    K [269,153,3,1,301,450] (317 :: 159 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x30674ab43fa1594fed6f7c0f7cbfdce1835563e5f9f75cf676570f7b0b4831ea16640484960991f1e62b3ab021c99864b8843dfa5cabd4feb186183df0f645692e7aae41c7c680837b51a9e899fb525e539cefa7d40e7f001741691bbefc63d8ba65e74736dd4300ded416520579176269b305282e01c35f1144fba9bd27120c205be00c8faaf9bcf9371ee1fd81133b8e353e0266477a12107d714e06290e992c88 0 0 0 2 0x30002000002 ∧
    K [153,3,1,301,450] (269 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 120 121 0x46fb2d21f34f3b07f2d210cd64c803c39ae5c9951665026796357021624eeba8e7e45055d543b4dc73cc9fe00629c7b7ef2fd5dbd4cceda294a40544cc4829a2b9ec87323f032a37015a0f0673fc1ba7afcd720a6fa1bbe8d82c248c84961db8b5bfeb8c91ecbe97c77cfa78a3ed16872d930b46e9b1c74e0739b2e82129e8092e45b79604c8a2de7c3730d783a9023771e7314aa556b598d3412c55f127e582a29fdf73ab99936501f1ff927cc91f5023d60cd0af0b284cc793e45f3fbbdfd90bc0f7d3ab67cbbec2869cb51f7c34dc2c267e26c2f82a4c9d6f4f58418bc0ab223e10761593f5f633ba23179727e44b260b255d22f68dd23f8 0 0 0 3 0x1002007009000006 ∧
    K [697,13,3,1,301,450] (153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 15 16 0x41f059f05254900f44774061f6f69542a5f0f23741f7351542f0f50ff6f4f35111b9f111a2f15042f642123132f5f320f0f133f719f1ada125f22110f0f3fe22f6f57012e390d1f26474f5f2b330a041e7c031b0f0f020a05014306131404020471071b113154256403522f62164a041d341f1c033f290f172441566401541f3720ff0f11d1cf7224a21f213f78114155050f02c348212f2a1115091f1f01414815221f098f1f19040658175f11531f0f0f4f24241213091f123c13020f1f1402092e1b04032807041f0f15332f0f0f0f 0 3 0x232340079411803c123300f 0 0 ∧
    K [260,13,3,1,301,450] (697 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 360 361 0x11770b429e0abc22714d44a9638a5ad9908bb0cafb614bac78c6fbe58e320a28afccda0ad5a15a1884c3a6e5b669f44b7e2ed306d6bd1a5fbf978b69164aee8240533f196b503ab67faaeb500abf275bc46aea681a7dfa49561edccc9125daec1d4dabd3079ddf554c2b1783a80cfc8f4c0ee681e056b125a6ab13ce2fa550d7c8bbc5ac1eb71ce8bfb727550d781af2f69c3a2f7c9a270e7977ddfadcad5b143576993041c624f65c3f73c43f0d9dbb3752a37c415be7f9346338d28fc0009791c512ce8c3dae56c5c296a52e1b7964e3f2bf073a74aabee61a86903549f6e395e4018e9a224601ae1bd0ea941fc9b74fdb67e8f549d196137f99bb47c433dcd6052d6d6c77c6a996d2f69933cea4c8ddc2c732a0381d3e1434dd2b5a89643b359f79958790e0968de39e4d3492e6eb309533de293a02babd904cbd0582004c7837cd24c88e43e8 0 10 0x7426403c3238033041640cc3041066740180ce305206a941185a01237168948d85a25235168 6 0x100a803102305700f00a03300008c023033 ∧
    K [443,5,13,3,1,301,450] (260 :: 697 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 120 121 0xa0d056b5052a86993fe5c06087238545fe9f06667835698c90a771c01131dc15be14d3b79640b6a08a084b0448047dfe29f9d6b9a172ccbf5769097963abd789d2cca9b4fd45a64f39d6f95b47e3f53bfe91abed444aa449b7df272842eb4d226d43d0620db77b15949c44222fafc892166b3bfdbc429d49ed02d8f3297d1e7939514303978caf141bc6539507706205feae2024a2da61b45eda1b29c7ece69046531b259f48acdad03e4efa8fb2520ec4b3e212c0d3c1baf72bd496860d49c82aca817f92949c29cb1c569733ae427b6f6aa3fa9f718501557bcc052433ddec5fa99d0f431e0c51fec197bfecedd8ccde5d637222f9bda7df4d16fa5d04df890b7e474a0b4fc7624f2a50aa2cd568cb88781aa70b8c792dc48650fd6c7a3969d87e31f764f4a08109f95ea57b2a3cd44e1ef3efff90ffe03f8 0 9 0x1512401a44330030300500c048e81e01239078042741e0109c0780426c1e0109a078 1 6 ∧
    K [116,5,13,3,1,301,450] (443 :: 260 :: 697 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x44b976611a034e1c1681ca1c69ea2fa32eda94b9ff13831794c875268bfe716ac112543914e23ba74c64e1cd72eb45aa12c86c09a95486600a2f071fdfee33864a0b381a2dffeeb991d67300c96f0bcc98410e9bfd18103b258d77c6e73bec12497464a177cdb1c79fc48953489d0539b22b87aedbf98bb85d759e37ff8c7332068493acc23304481afdb4f4fdd3e6d1e67059690e740c3c8491a04e9f63b08f773f130cbeaa850ebfda75e015cb24a42af60ad147bb3f3aeaa3844b391d0f17be9b0ea0ea 0 5 0x2504600a04274028109c00a0426c028109a00a 0 0 ∧
    K [423,5,13,3,1,301,450] (116 :: 443 :: 260 :: 697 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 30 31 0x145208d805029079ca49f322bd10f774567801da35dc818eae754506ea9f4e6c4c267008c6aab951766c61e5a1f03a92cf593643a54a21710506f8bce4f70bbda307fac8e8a2e8c05736ab06be953070b825df2eb05320103e50b97fe261a9c82fe1cd336b7d68695bcced12d26629e68053eed11d113bc30756173041633e536efb30392848ede42779a67b9b6454556d124f122dbdb4f080f2021298ecc535b4f541a8397c3b6058af62816da47fe7e25dfea67a0ca81cb6ae13bd3665afccfa031c7e49a0f446e745db077f0e675a590b14efeaede98107c08ff08d098234fdc8623b13634ecc40f83e 0 5 0x2504601e948f807a523d01e948f007a523b01e 7 0x3300a03200105a004000007011005059004058004 ∧
    K [5,13,3,1,301,450] (423 :: 116 :: 443 :: 260 :: 697 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2000 2001 0x362ee24855c4917bc939dd42444266142e46dc915a2ad2f2a63eb50563a3339c5622ab05855292104e8facbd79251c32ce8759059732ebc7ba853e60855b3b5eec031846f2b83f8acf06d86f1d2b89d543fac00df448021737778d9f1b6c3f7befa744b9afaa3ce60f256b7bd99b5ed6df90f38ef8d613db7c28760931ee991bf600d17f3355a7b71250845c3c74e363cc3789f21102cc8af7edc7076d61dca7dfad3205a6a8d341a808a60f07afdb41fb156ad8e9ab0c2cc08ee7fddfbc246e63d366ebeab54dee0b5e5799dc5a4bd819e7fe790d2bedf810078f225bcc9404632cd296b2805e28f1d19330df41fc6df13ef63ff8785f06acfd24e9f9c655a1e46783d55fb32835069d449b24acb50f5509fb8ea1b7a4a84534d2fd4b420edf1ce29e03d4d0451f9fc998da2ffaffabaf5533e24f69de0f2bdf62683e4ca98af560dddcad0d0d6bf31fd42d56727f491b819fc832ff4da06c49e2327c8147735c304e0c2230317ab9612d7c482744337198104f017825863b6957f0fdf25ac37b494abccd8cbd092c0278ab79f067106bb00512359d64573451c23b744f82f9e711a7ce5e5d079870250d5e92077512759a3d2cc41fdea23b8eb083144de4a755b67603e7746cd76577e4d0 0 10 0x740184f58006049940300c110050304c48c0c250467d004275f40109c7d00426df40109a7d0 9 0x3313e0060490011e803215503103005d10d05c03001129305b061 ∧
    K [13,3,1,301,450] (5 :: 260 :: 697 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 36 37 0xf01b81f3a55bb8ee52e1aee0db119f9ff0660684034423cdee89659f726081679a17c3ac53de047ec371e49f12b67130328933f9d25ba9b5a6f7519dfb2d733ddadce61e8d0112a333beedac1c6f93537f77543d4d456381f617ba80fe2a0fabcd48d351ea99c45221751a17f5c4ea09bd46de67a4daff8465ca6340c344e4762ca8c32de981813a7d817ef87f966a45e9925ce1818f1e73dee01664b0e9d6547473761b9020350adbec8c99ae6b9986df2201852b122560f8eb3e2904c09449e6e07f453063f44d2a5f1d25f1b3ffc35da72df04925263305f34b655501cb132fb2c4e1e11d8002df23764 0 5 0x2504602404274090109c0240426c090109a024 3 0x2401e001008011010 ∧
    K [452,10,3,1,301,450] (13 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0xf5018041b5b089a8438d1188e9b54cfb8b71184a2b81100635233ca8b56862b113489b16ec0ceee58725d54e65292ac442492a3fe155946740a894e1e4595bc4307bad3a9d1acdd4dfb32b5bbd9d497cdc3e8c81185aa4d63e829694e95dedf2a171407da2aeb2aa101d7734d3dd91b3a99df7b52abd002dc2063cac35ecea5ea7b1b3a99ffeccd4cb6e80909029a0bd780a89e17e51c5de8a6 0 8 0xe433400c30410034401800812420060c49c018124100604900018323f006 0 0) ∧
  (K [258,10,3,1,301,450] (452 :: 13 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 84 85 0x7156b22567394325bb1c064de91dfa5814797d44a12b6680cfbdffb9768f2267d535249b98a8a11c65aa3f0fbed38e062ec5aa05f241cfeec7339cd5015ed9eed3961545905de7058fcb9e9294cd20ee608c833bb8918c42e9587ee44d33d9a1939043bb2bd73441ef4334e310dea8d301c513e9c53e151781eee5131c027ef5d5354175b7705c418fedbcc016d7d5810b1c59a3722dad0342c249327dff1fa50eb9890ea2ca38fa40f3c8eab60233ae6cd555f21b910775d934794791a25992782bc28242cd8008494896d8efba7ff144898900653dacdb24129681765007ef136969ce83d471a98ca61186e0527fc7720993455bccc0eabc436545cb904fede94896578636e20da146d41c86a6cbd08d366991614bc5bcc294 0 12 0xf016806a90d0001dc054031111f003f033c0a81246054043381501129054884a01522245054889101522243054 1 0x3021 ∧
    K [246,10,3,1,301,450] (258 :: 452 :: 13 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x9fe76f5e52bd311dd9f0e3f1d8d233d5ab5ac5f2ccaf5871f48ca7face7a84a198cb10e3e71ccf129cdefb3e12ec7358f655bbf0f8d231a3e319463985ed084f7194a71ac6119d6158421 0 28 0x49680079259001e4960007925700134344004612a001181e40079256001e49540058008001849500079253001e494800792510016411c00462500011893c004609e00128938004124d001600b8007924c0011892c004624a0011816c0079249001049200061247001 0 0 ∧
    K [10,3,1,301,450] (246 :: 258 :: 452 :: 13 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1000 1001 0x27c13e04d315721885e5b5e1e032728f210979fa32944f5c14807f8c0a8304638081fe657ef9f5b63d42b4ebc534b31772f94d8690c1e01b27cb13801c7bbc6f04a7efcdc507d66d4b59d67b66736e8762e0464d87d1a49180e18df8df39ccaace4de0c2df9ec7d6dec24b2859d7c04787f7f47139c6b4ca8a6c2291cf530808b35547caab757b55e9523322290331e8af2bcbd673c55e54ac926298db53fe55e38da3e2b2971592b60a6c5b2e800056580154da2aa53473aa733a1a5e3156f36f4e5a530ee485f241885d4f5d8da9fa00f42d175943a76d27a0428d43b556878ffa0043e0db4de2ea423f8d957340d68dea46c1b64326e0a8897b61bc14156f897e57002bf478069355806a4d18e7c5e9b979557d8025eea618854b02dadd7332847d9fc46a8c78a4e251092485c034f76998c52ed45af75c6821d5f12ce34309b6f06aef14722c6ab386b4cd1d58879743ef656f7453a23e9c8d8d15cd0f4a0b384e68 0 3 0x125c009f096c091a048009 3 0xf06d05e012025049 ∧
    K [27,3,1,301,450] (10 :: 13 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 144 145 0xfbd0c2b8d2ce8ed32649ed1f2ac94b3e8ec68b3a371f972745ec72c0a71444c5c2fa6e9a515c20d2849ea641c912c1a46c84bf73d10cbb8c4a6f5a257a2f95dc3f87e4854941e20b9747520b75b79de21d2bd38d07b6556a129105bae17ee41773064adf117069b08d7a19d2eb2e6244118fc04173554157d0437d784f572ebdbd57464fc993bc85718245de85e876a9a73f7b2a0aa92871ed73a6c4f97af7af987b6c78538bd53368a6f286774e77351db7f289ab321be2233235261fa2401a9dd892b7ad4db8cad24ab86c8dc8d32c7ab33b7f0d6f945fdbf120605c117e4c2387af2b7243e54a01fd78dd45df2ede137a7b155c086d2cbb6738a34c7282f36f26e1219b933975ecf85f6fbb4e12d82ea4137833952cc73032fd2f71e55b3049f74d4f7cadf3490aca990 0 1 0x3041003 0 0 ∧
    K [124,22,3,1,301,450] (27 :: 10 :: 13 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x28472f64892bf407f4e36c02aec167cd1de758d25de67125bdc4c2023791d19187b08ac8c79ecd1c59f9b297a29fd2d3c70be7e4b3a798735e8bae39ef94466a222c81a8d0f57b7f3fe7819e824a6fcdc5135fd84d907e004b82c860c383081720bbd59360b1a470933cee0c18220182412ea131ec2b73da544 0 10 0xe49980139265004e49900139263004e49880139261004e4980013925f004e4978013925d004 4 0x100100700100300105f002 ∧
    K [22,3,1,301,450] (124 :: 27 :: 10 :: 13 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 22 23 0x291afc9dfeac75fe8e01e0bd6052ffac61115dd79f18efb99e7d407be550798e1ba0e7853674195f59eac928846e9ac45c8f4eac7371217456da3517bc6ce8e911295e8c26d32564d7f797313d2806a8b1308ed1e77aec792d458e5f93d055b30025098c087a624ebd6193295eff0c384c4e9deddd65708c6b75127f0436bc36e47b2fc2503de06eab88508e8af19b96d72027e6cc44f8f413975ba351a2bfa89fb76478b8154b09043abbb6f51285184ca0cada26fb4ea9c0ffc68f35b6 0 1 0x3267004 4 0x2200d001001000002012002 ∧
    K [429,3,1,301,450] (22 :: 27 :: 10 :: 13 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 29 30 0x6d3a42f4d8f3feb1bab9d690036ecd2f34edcb4ccfcd1e6d97ef3c3ffd01884efcdb35ce6eb27a340bc9c02e2b1adfa845eb1f3baa4c8e175d215f95194abe929ac2dfda3c6c688b1658682a8e02454951ebbadef57fd91ecd6863036693e3f56f9f17e06177eead2b71511d8978b9a73935175b7c2531e15c0d23c7f59162f21ef174821ae36562a782e355156624a943c9ffff1ab47f3ea97e1060a138500070a480f2e1125339f4676e8385b5d8f211a58e766ba3e979d83f36210020edc2f370991a96cc53c96a2472ce46d9f3b667398fff7aa1e55e348faa8e29a109a37c087faa7d 0 3 0x150d3002c834800a126801d 0 0 ∧
    K [3,1,301,450] (429 :: 22 :: 27 :: 10 :: 13 :: 153 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 84 85 0x12ae980c34155b82dc88483101be26068f472c1d70d2929fb043542025b3c250dab29a4931dbcea6d7d6bf4c4044c7879f2c415e78d4d01e71ea7ad4df7227023f6b715a00b281ddd7ed40fa6c11b7e3c6f597a6ffc7bc7238264766583a172c4412544c5f6a9731cdd54f7f212d972b1de97f3f847d8bff0df4d214fc026dc92f6806f940de41fafb1878c8c0ead8967a51393e27a4bf9d70d5710d58b2d23a37f1b07e7a9712ce0f587c8076b5b6fd922c7b626613a958b10f1368d67d8f1feebe8c9ffc23740677feedb3543ba1a5655364e97a778043dceba2d7c0f45004ba7be77860568e0c3176a94f3d2ca02ad7564e81d02f058f893ec37a2db294 0 0 0 4 0x2400a00102900700801200c ∧
    K [154,244,320,1,301,450] (3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 7 8 0xeec0b79e90333e63cf83142f1993f3cf90fe1e3071e03f9f46e579f2e08f871b0cd972e5d7824e50cbf2e9c9236604b890e5c39161fcb8a4ec4e8b2e3d9072e301870ebc6042630f8738244bf280cb01061c38fae1f487123cfcb342cb8c0e1cb8c329d589463d0971e0cb80fe3c3cf21fdc90fe1cb892789fbce23d797781d58c781cf838e7c23106bc39b1c0c1a7422d79f2e713b6480d387 0 36 0xdca14007701500704a1001c128300704a0801f728100710a0001f927f007e49f801c127d007044c001c127c007049ec01f927a007dc9e401f9278007044bc01f9277007044b801c112d007049d801c1275007049d001c112c007049cc01c1272007049c401c1270007e49bc01f926e007e49b401c126c007049ac01c126a007049a401c112b007 0 0 ∧
    K [165,244,320,1,301,450] (154 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x146be4514bfc066eb6e6060a67cadf0ac1523352faa133c5f8a6b0699286138ce6b0248d367f1aafb3f254e1aad84debed6072720b784aa154e9668f032191a6d39076045ba35aca197f025f15fe2049ca554fe7fb98585c5db5fd02f816a4a96341c659aac25f5a95a2 0 60 0x10acc0074134002dcac800b72b1002e4ac000b72af00204ab800812ad00204ab000812ab00204aa800b72a9002304c000a52a8002b84c800ae13600280a9c00b92a6002e4a9400b92a400280a8c00b92a2002e4a8400b92a000250a7c00b929e002b80a400a029d00284a7000b929b002dca6800b72990023c4d80087298002e4a5c00b9296002e44d400b7295002dca5000b72930023c4cc0089134002e4a4800ae133002e4a4400b92900023c0a400b928f002dca38008f1320023c4c400b928d002e4a3000b928b002e4a2800b7289002b84c400b9288002e4a1c00b9286002 0 0 ∧
    K [442,244,320,1,301,450] (165 :: 154 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x65f09c290be612a72f08da7e9c3327cf57b5211fd6b5f4a927d6147ca91a421dc4632842b184ab09da519ca50873d39d352b634f9c9f0c424fd3e7883ef386a56ac2f1e6610843908432f9cbf29521 0 31 0x372c7001dc05400412c600104b1400412c400138b0c00682c2001104e400792c1001dcb00004413a0019c4ec00792bf001c04e000772be001c04e800442bd001dcaf000772bb001104dc00410d4001c04e400412ba001104e000412b900104ae000412b7001c04dc00772b6001dcad400412b4001 2 0x1009001 ∧
    K [244,320,1,301,450] (442 :: 165 :: 154 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 18 19 0xa014c11474649b0dacd5a26c0a101ff8be0d04e47a891565008582d675413a8a4daf584102188bcf4591f7ad92cdbd2836fab0a17ed263de4a124cdf2e06f26e69db3757e89c473c84d373d6784c14089a81bd5cce1f359053961ec3037f29a134675193827c1d742512b19e2add57d8ce3a289c961cd6666f7ab54a03e26396beeb94a3682d60b39646b299c4632f9285851fd1b81b2a70b3bffed95880045a636fb5c773bb4e9752cd838bf9609b4142b7f2b7b8d36f2b984c9bc4af8722c976c89b2b2 0 3 0xf021005041640160048008 4 0xd002000005060008009002) ∧
  (K [326,320,1,301,450] (244 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x2a3240d6780481e901a1498fa26ee412715ace4f98e023a21ad22efed07239d5e2a1aedfa2c20c69da55094ad157f65f77fd667fdc8cc6611717efd18846759f32b270fc78a5a08562357c978479319bd2bfdd03e6b43565c221a527efe13d2f9bee60854a5de59fce03f094a4cbfcc5701469dff9b3bbd1c003356e4045301d4c8a8b3654ff4d1a8a9a26700783b06a6bed5658b897b2db1179d62b266b00b6eb2dc83a972b39597409c157b9bf4a7cdc61bfb99de340a 0 8 0xf0b3000b72cb00adcb2802b72c900adc4f402b713c00ae427c02b72c800a 1 5 ∧
    K [320,1,301,450] (326 :: 244 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x5453c516303915cf47d74d115cee8604de2aaac014892e23cbc8c8a1b2e1e227cb1dfb10621baac56a049a5da33fe3599c4e00e035586232cb5be353ba8cb0224be2adab3d7a5029943a56a88bb47ce2dab6427d982 0 0 0 1 1 ∧
    K [29,602,318,1,301,450] (320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x18999ffdf10e4b61158c216898e1b4771bcb46df8618d24c624ff1a207f92627c97c249bfdab49447180e2380ab04b1fa719161627ebd3af59544960435d804d5d1d59e0fac40b3fecaa160862d467581d55b1bec30057c69bd94bcc09f18378c05c039421d70ec6a31b47dd73f7da60641cabd0adeac18a0e6cd6065d8da071c56668013e9b99a5b740c25f5d87cae15bec66d57ffd2d943a896f6b9864a2fb89eb688720d22519b0d2a389592a 0 5 0x3c048006b0160006c05a003a4b3800dd2cd00a 0 0 ∧
    K [154,602,318,1,301,450] (29 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x13e1638ea055e2454be28eff668797b1f90e260c8b2f6fee929a41e71a6833387bf46af34713241c51bb2768c703673afa64fa9d8b36aafa415f7aaeeaaed29d0cf9324cbabfafd68a5cf9ae78a45310ed77fa5351b24ce8e8e675714106d2e2d156cdb2ae613f55ded683caa19e46abd7ff5b57f3c328264f9864f9c6053aa089f07809cf907f81d5cab065c9757e532a7090c48fbedf17062fdf65cce7eaeda339a8b67213f5842806744017e1cd5c8 0 44 0x4bd002041420081050402392f30081050002392f200804bc402012f0008dcbbc020413f00804bb802042ed00810bb002012eb00804ba802392e9008e4ba002042e700810b9802012e500810b9002042e300804b8802012e100804b80020413e00804b7c02042de00810b7402012dc00804b6c02012da008e4b6402392d8008100a802042d7008e4b5802012d500804b5002032d300810b4802012d100804b4002012cf008 1 2 ∧
    K [602,318,1,301,450] (154 :: 29 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1000 1001 0x150b5d3ce5bcdd2faeb08de14f3d6abfaab5dc0933c4690df86994d26bc199fd949398814a1366c28cc789903387c7a60338f36262b19f9ce9d0237407678f994a4a7558127e81d271398463f84ee0ee11104c6c1f9dcd06bbc7774a064732869b8a1c0bd1ed38286c1dbfdf91f02a3be0f663685723757c18d5dfd7f9b82a5bddb3bf2b454527acf696e5ea5ed87c139e8da9d22cf38184064ed13d51d3313d6d1981a603d3aa74432a26482e6136f3f1f7776fc1105218e71c98827877ccd800b3299a70a640f8c037d70cfa95c275834c29caf9e7f7da62e9d6141d27c3320de220f3db4b72eebae30297b5544d7b505d41ab5c5d2828617c5eaea265d33f5254b2d92ebe8dd33a9ae7c4e97ff46bdf6d9ac8b6d902d8ffda537a9e1d348cc9a8b8ae51dbc330db599a137a5b8f95396817f38a2b7f8017d8e160a442c86c80e5b2d1bd8509372044066cfd6d265577e7ebc51f85939c75055fb152c08b18eb150acb8cf92815bc609b87cf351b309abaaa2cefd39d8252a1f7f05021ac2bd5495d4f0c91e7eb61240cc83099caf7e5775cff98 0 5 0x12f7103dcbd817b70152740408417ac2f50de 3 0x5e0030b8061161 ∧
    K [4,318,1,301,450] (602 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 14 15 0x6900b5d51778355771fb102926fb938e96a6e22b84c00bff20e275c15efc935740b93a8096d02205c4398380f848730e985547ecdfe0a670b2965ce56d12fe7e6b0206b43a448239fa5095b90b652bf80ae026e6610d12f027bf99950cea9e785ff536483e641f469c30b59c1809095e27222644aed4d7a999e152cff077fb8a220f9dba0411fada73eca02235ebfb3e9d2ce026989e01ceb865e86b821bd103ca22cb051a93e 0 10 0xe852001b72f80020451c03ba14600ee851403810a000ee851003ba14300e0435803810d500e 2 0x62002000006 ∧
    K [11,318,1,301,450] (4 :: 602 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 120 121 0x466dcc8d377d0d716a96eee94215ce66807cc5faacbf72872124ed13e714e89c09a6d0a87b1532696f618f903fcfa0f0d15bfe1d4cb1b3da2e1865f5aaf9c61bafc944e492a4b3a2b7524472ff42405d294799a34655401b69ffe9f7eb1c9519fd56e5275111fff46e1cdc42e8ecaf3baf96cfb25889d9ff3beaf61a8dc34149de8f10b88bec7b835d220673c4a409bd6db2360023155b28ee4c26fc1af373340bf726d2d6dc363846110eabc8feed17658d9bdb9d179fcdd0fcef0a08d1579bf2b50cfb37b84167a8e07e4eddf8d05b6e27f114682e0019a3b1ca9fb00f4f68ee2603cd6a384b5b96ff2955ae58c4c0df1de647e4ac4157ecf1caa15a638102066da5db98cdb15df60538e32d11360b96763e2735ddb96a27ba81b08a68b4077faf5fcdedd670e4f8912928 0 9 0x3c04801d7426402f505c0107401805290cd0195810004231490788cbe81e232f9078 1 20 ∧
    K [26,326,318,1,301,450] (11 :: 4 :: 602 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0x3b723b174a5430d5a616c7387d4b0cf7c0fca1431c14a34c71cf0d5aca1c35d795f6e27d30c3c3f2853520c638f0521430c324b0cf18d14a0c37858959cd243d4b5ca54618f1cb1c955124a7d71d77552c33cd3e5447f958d933d7c516535b2477c0fc90c34476450410930c70472411932460414c74c308904f2d90812c3 0 12 0x68c1000f7303003dcc0800f73010035cc0000f909f003e409400f72ff003dcbf800f72fd003dcbf000f72fb003 1 8193 ∧
    K [326,318,1,301,450] (26 :: 11 :: 4 :: 602 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 24 25 0x175edf2ba8b49955d914782d4ba8ac5bb84a186ab9cc0975e5f1b8709fe2eedc85cff1804a3b61286c143d12f31d304d8d507f69764af0a9612c0aaf525ddb884e67dcf75d6deb38edeaecd37aa7f705a894b8c3e92940e7cbfdf4a9a36f288acbf9c940c2a1497d8b2cb6f373c49bba6d75898ef7fca9d13220afb7647425ded3dfb4e91a2cf7c50ef220adf8f498edc5f6ba53eeb2111a7f0391447c9a495ced7783e4230bbbafccd3079f87ccfd0a828374d880fc18fd5611dbd6f5840122662f52400a553a30f4adaf824c3ad0542c57287ab24fdc1869402e91088c24fa6516748d595e79acf403e14be36a6d1b6bcdee863921a6bc92ba4bb68a9da6b8 0 9 0x3c12d0039c35c047c30600474018013909f018e4094063713d018dc4f00637305018 0 0 ∧
    K [129,318,1,301,450] (326 :: 11 :: 4 :: 602 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 96 97 0x1f4745ed3aeb3249b7e081baaac3ba708f3bd038f5a31ff5ba0f7745e438466cd884dbe6a89cdf4e1bbefc6aafc4c2275960aea13965561fc7dd2f1085ce76027c74ad6e4268f61d2e22e98b392cdb8fa378c806e95ec4ac645ef825c517823fe789005af0c0727e0cc4d369a29d8101aab0c7c0591ae58a3800221cd21e44fda72b32312cefd83990d1c7362fd950d35c0b36872344600557b3c9302b82e0452c4110924417c63381cc4be6d89ff77ff00589f58c9ab96e6ad66a6b0f4de6bf1a7cabad85ed92cd3f5e764a40d87d3c5441fe6de3d1fc9d7a01e1fa41a9e8ae21548df2232d024eb00f4e564d96959fd09ccb59c94674fbbe48c63286d7c30f3b309a99754d69321c3d28e6b3fa55bb0a1ecb56f8d96620af54825fa17203c7b43fab17a9c8c399c74b39f728352070e15088f5fa180247b68c12aa57f11753d8e640d90 0 4 0xb0160036c05a01d5852806ee069014 2 0x1600b000004 ∧
    K [318,1,301,450] (129 :: 326 :: 11 :: 4 :: 602 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x115070d83266bc4aac9daadb26cda4ff91c35b73551b8cdc2e189808db54311b151061f92fe551c337f8456df845cd89687d2cbf778e3c797c12eceb063564ed43317f148085e745c20fcab7a6e51ad103a35e500ca82 0 0 0 1 1 ∧
    K [304,260,1,301,450] (318 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 16 17 0x1e6314f20e06c45e5c99f825589f241814215474f070ac9623afdbeee009922d9fb6602bf534e872ea48e6096044cf478e9788bb19df5ca214a4cb657bb4995cbe8f893c4474e4f3abf4164b704cac06b7f47b1aeee25c04c21188f1e113e57a84a495008ada00aaac01bd669080668e17daad6914de2bb63602d5b2bf47196d7ab49058d7365531aad0f8b86b0e5acb8823009243f70791f876a1ab45e9df292a7c41b6a95889f8d93f8ed7b5a92fa55df930dab36db7f4461a3c7463d03c5620713460 0 22 0x4c30042730b01004c2804370a2010dc38804370e1010dc38004370a10108c14804010df010dc378043704901004c240437308010dc37404370dc0100436c04370da010dc36404373070100416404370d8010 1 0x63002) ∧
  (K [29,260,1,301,450] (304 :: 318 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 480 481 0x86cad7241733d80b1d92b40820e0dd842a5581d1373b2dd0dbf0578d4bb1e3cb3207d4d2c40a9d03fef90d01c72549d2f438d1b906afd6021f0ba050a907e09147708dd2acd7ef02a9f1a05a5073b8f1f7375cd91733fcedca2764829a67d0aff8583415305324a8be6f44c56335fba928f2bb42ffc260be4018678b3de779831939adcaf8d8d4aeacdb87d7257c5ccb2217dd4c0354cb31107e150aadbb9469a12994b66ec2fa268a39c4eb41af5ce9f5d0c0f9a9d45447dce4a771688c894267f03cd535d1d6f93500a7d6a5163356f52598f384ef2c73f5c37958e6a5adbe2fa9ee0e0e413a9347b675edcdbc45395dfd50425c1ff8c3de364fd467573a8f6b077df683617171f55f2e5520b843074bb90ff2634eaef0c123a5c71a7121262cbf299963ce545fc5e6c79764a217a30dd4ee9c344236302a09b45f7310e92476bba2a849c9f5da2802f3e67e4d36f2a3500 0 3 0x2730d0a49c35c0df914b02a 5 0xf0540160500000c806405c012019 ∧
    K [260,1,301,450] (29 :: 304 :: 318 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2000 2001 0x3160cdd2d21459fe8e8f4cf6830cc3aa2d7071f4439363019cb663b19cc67af40a91ed0ebf5eb2be48be59a39d1be67464686b5f61249408117203185871b71193a3036778ec15125df16147f3d5a1c1aaf0593ff26cd9660e64e47e04199117e0d03230c9bcd99f6d71ef9e7bfa4e91b62b7be11d12903563ecc230a1053cd5457115f86b5ddf40e4d080c784920ab787a9872981497b34b57254e100dd6cfc02867a2d57203686eb1b0f1d4f80e7bb4f354138d47f1915a841630d8c83ca75f6fc563a3968b71c72dc7a187fed6e67b19502b1bbc1e0efb283c41861c2c38bed4a99997900dfbb67b1435747044a8363a81611dfec87c01f0f205bca17b9869bc8a75d13928fb8c70182d774b073fe3e08863ad7250c05fcab85677d2323ff1f57c0188fd423814e11562d1d46c05dd24d34efb2d992dd742b165fa068a53a70b27d009bda530a526175d7ce859a783deb6e9e91176a2e23ebe6c137928685b12bdcf54a2773560933d1c9c6694b3cd0d1a44336d146035f64251e33757b159facad465b5022d12ebfd8c9b1bfd240e2f60552a762ec427bc0c1d666391b1bee801f3a8bb854af76e5aba4499625f4e24966d08bd6859fb0e894fdace88df976db05d535df3a64777c52935d1e98910af9ef0 0 2 0x305300ac102119b 6 0x124300702a00f1490651060003200120e0 ∧
    K [4,1,301,450] (260 :: 318 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 18 19 0x4a8b236c8d3ab37da45cca85a3a258dd4f08dd009e84b29a5550c73f2ad3f1ed8ce71c19d9214b89eebfec2442d9212c56845388d65a70b6e0ef70a27ce50cfdc43b94cafac9a5ae97cbc7631ea97f1843cf09a0ab7947dd3bd2cae8f821078a476f8dc43837d1fc3bede2e26d16960797f03569637dae4740d55fcf06e4c6088387a63614ffb6d28de5301300276310de7dde80d70982b1a44fa5d881e55acae9548c7ab7ff7f661bce7e2c3002c5117bd1f884e36ae6c81a0e06dae1da9341cb66f29ba5bceb4eb58530beb2f9a9aedf75cd018be090901f97048c788494aee02 0 8 0x451c04ba146012e851404810a0012e851004ba1430120435804810d5012 4 0x1004007006000009025004 ∧
    K [124,1,301,450] (4 :: 260 :: 318 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 29 30 0xdb6f07a1da1d47e5287fadf4721578f2d39c3e05714956b7722c3be2b6f50a3bbb2efb7d06303702571a8bba8cd64cdc08b6a4aea489b8738081ce9ba27724bed1fe28e908d152914b768c7a33523be07193b5989f025bcaf86b1bb3ee2f088922848d264ab8d4dc8bcad9d1cb8001cda2aafab0467dd20d98c7d36bd2f35f284c8221ea80bb36cced7da06a12e6417790a3ad7b40d9b2a0a08326e73b30547025fdc0608b8514a0ba8fc68be21a192dcf0d294985c3c11893688abc71a5c0c2a27644d4956bd832ec2c9e65f2d4113cd7b858e848c74ca5c4989d4bf930edd7963a6b10bb15b964ce89a5d2c9ceb3039038567d 0 0 0 5 0x100600700600f00200000b025007 ∧
    K [442,1,301,450] (124 :: 4 :: 260 :: 318 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 21 22 0x28ae4cb3c282f82060e569f24852d97250b78baeb22d68c250d8a5bb29d1b8402c76ce8203b646b3cf8c751a300fb2b8bb37885bc51699d89a1dd954ee6f92c8cf81402571af19a6a4cf9881b98b6ef99152755b3e9f82d619983b9bba7a5f9faa4db581b50380dd1e22994b4be65576ae32c314cd98411148bf59b0eee5d2a393c34f153662beca7463b9efa89a3e58dc96e6355abfa62cee1a02220089420e88a10d9ef8f231c36b3640e16cd2d158bbc7598aef1ed4b7b1a60367b892fe9567fb8611958c3241217c611f0e09745ef0c1b95105cd6f77f5080e33850fd1f5 0 1 0x11051007 5 0x100a00700400000b012004026002 ∧
    K [20,1,301,450] (442 :: 124 :: 4 :: 260 :: 318 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 26 27 0x1dc1b5a7d3f7f94a3f99f567f35626ae0df0a88c1af973fa8709f3054128196bbd2c9e138770adf751c653d480568a1ed37a408155abd610180ed759fdd6b6f942a8a7165b2b8fcaa3a8973862ea9eb128d2f38a12ac73c0ee24c9982a6583ebf9478a415fa9013649dbb6c2071ef28c93f5ef8e8b75986973af9eb73afc48aa653914b789337cb6f242b6b9361ced07b7a8ee07aae5fb1131bd6609b9a6d74850f5b284e1ad8ee8d8c1fb8a549d5a2699235102e256e93c4a8c8159b214bda0bce2e7575a08f6ed760cd766eb0ebf6251aa 0 0 0 5 0x100500f00100000a012001026002 ∧
    K [1,301,450] (20 :: 442 :: 124 :: 4 :: 260 :: 318 :: 320 :: 3 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 16 17 0x4bfbba14c85c407779964337831bb57fb535b3db613a8962c4e755a5a65e6c3dfa41a13cf240d628471f250d73d23cb571d999dd772bd088dd44adcfa9a3decef054bcc0cfab27007cbdf4f32e3819352883fab1b5b571bdefddd19d0ee6b1fa4ed1f9635bca1dd8f8d6f5d87e7ac25a45ae134e2fb81d013bfaccff326417977503c9ac73952a552b1e456f50dd49e1a3f3e3db266635156ba4eddd631b4d0f3647eaae5e53f9d6aa8b3709064f70d68e97665cabfb6af80483e4ab73bb082c6a2a4d182f0b14033e25d30ae3cbe40 0 0 0 3 0x7002000008066001 ∧
    K [432,8,301,450] (1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 360 361 0xc18cf873c33ac58033d5abe391c054b96960c81444cf57aec5e278a1580ecc8eb62cc5fa71ca42e72443274aedb4e42392a2a605434ee83f0f4ab1a126df796b143141f590adaac783a85dcb07ad7dd7856d38905ffeb98174b050e3fbbc53f7b7968c40c63dc1896e31d893a542a074a21b0190390d51cecdeb1a0509bb887ef28e342feced7759afb1265c6be267a015482a1f085e88e3c2311ba79d78e6e43cd6b3f140d6593e7237cf372bd20cf26998eebcef2ad9fcec96a02cb4357649b7e958135de3ec2a81ad5e9d4f2ce297b52484371ed4cb1ddf25a1dda276446025311377cd1633c779cd4c0236649983c0691b6e75ad4e861288df382e375a73de81b00a7867bb962f1792643630803338e36bf5e86e88667761e25fab967e2cebf271900905cdba9d63f80ef298bbf702bf58f1dc2d3c0501587d2055d7cd375b403f19533bd46313c53c7fe5d4008ae7b98 0 9 0x1a30e010900000234000008201745a20023168802905a2002b1688028c5a2605b168 1 0x67010 ∧
    K [318,105,8,301,450] (432 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 180 181 0x7c33df0484f26c28786f823602898c009a6b0ff64ed55b6167efea5e8da713572ff5a655a0d937822ae17cdeca8229c72c74c6417fe94fb66d1e440de1c7f288b44f5413a9eb9bfe8c24122d3d2e71edacbc6cffe984b5db66c963b2c5c5326ccd76f3e1817047b285819be1d1eafd8e5a821b9e18b6ce4d3e4025486f36f2d236e01b11a716aec4bae31b73f4615a3813a0560ec18466a23c0eb7f3721c521738ea61998c1f03e06ce8e72ca24b0582c9640343d1ae05f7f1c139057fa589bd8397ebe75f7bc83a7e1e006ab1a1ea37e630a79d19542732211bc2c0784663e4f776b4ab59d3d32d59a8f2ee77d96bf0e381b666457de23ea5c03b39135a07001cfc7315f5d52bc06cb8d53da8202c9b32842b9929a745bbd924e14726dfa377d30f7ad90420c76324f4a858cdd4f6cb09457490c433fb7c47a76f3e97fb37e7a7cfc930762d95f12971335a0f06f26c 3 15 0x3400000c6001401203100b48054c2d2030f0b4805482d200230b4802902d201510b4805402d2014f0b4805382d2002b0b48028c2d2014d0b4 2 0x4060003048 ∧
    K [105,8,301,450] (318 :: 432 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 144 145 0x862932b5f66cc9e0d92811fcf06bc70aea54a081aa6e2250f25e5689a1050a067014107827a0a9deca94e2aa9dab20312dc9fb6db476a299ebdfda4070d2d84a79c6c3c00d7c82ce6c63f76ba52551cc1b9dfcb3ddb677aa0484e82ea93d6fd4d959c1e4774da34c6f3cab264c70c0918f6d6b1ffb727f60ffd60681dc98a9314c96c55afa2a0c32bfda5d63becc91ad849547a9b34c9cd8d691a176de1620c2e9e1153de6275effa6f5723e8824fa9e3c0d45af73a830fe4db85025c8d327f3e72da334822de93e8705439233ba52c7cb185f83afa3225b79ff77437af8a57312d324d1237d3eb0a334b19e6dde1cfdbdd89d80135d7936ebc965f9dd9ba254aba4f6db5adafd1d5807fcc15b0f978a3a2f8ac23ce6064f7d4aa4669170f458be57a9ed9fa1f8e9c40aac136de9113a73a50778e745d89933cfc5c5923caf01dfe97fc3b5f943930fd05454299e801df063d2f09038 3 14 0xd800003c805d0908054c242031109080548242002309080290242015109080540242014f09080538242002b0908028c242014d090 3 0x3500303d068041 ∧
    K [463,428,8,301,450] (105 :: 432 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0x17a929002fbb9f73b9bed8a3083c76d724eeef66545b55ad37347e8e984ce50692f93a6804548dee0eea14f82a88691e6a3713c8e596cb5b1a1efbf7e8cc21efebfe9199aac77ea8a2a93cb107b820c1aee87fe8daab8f7d9eb1c0fc6357dd50a78f942d24c993f50d688dc223b410b7b1727a7aa2f444e6cb6f2455a863f9f421411407939349d876ee0f1660d24b65a02218bfc75aaaaf9e651411f9add3ac4dd872054dc7163e2cd797bb148b8357544540681178 0 8 0x88c60019a317006d0c58019b3150068804001b431400688c4c01b4312006 1 0x69001 ∧
    K [428,8,301,450] (463 :: 105 :: 432 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 120 121 0xad31fe1c30a9f08cef5ebaa942ef12a0e2208c6f93b7be5c7530b989f0ff90d8bba9795e1b3e9a06928b3e820313ea1822e135c67cdf9a0edb15daf536cc04cd754f21a9aeae8eacded2d65cbb35da9ae22e1b9334fbcdfa8f8853145148a03d0672ec48515baa8c6f05507f322bbeb9776beeeb1cc8783a21c2a159e9f742588a974e6b0bc588b3e50e0a656745aaebb305ce6740f911a8954bc1cf729f3fe2f8994cead7db8ff597123d961505e6ffc3fbe11cc3d261b6dfe47859c4f98d345b8f1dd2c4173aab5d2cb030d72c9861bd166951720cc96ed5df0f33c131044e728e7210603dd6ad2ab0c858582afb995f3370ea5c1c756443f0e106a62843f269ac3f2e7d6afa6162936b0d96b41ae34a057675f782 4 26 0xe4cb401f932c0053ccac008f32a002a0ca400b914b00ce4ca01e39327078e4c981e393250789cc901e3907a078e4c8c1e39154078e4c881e39321078e43441e39320078e4c7c1e3931e078e4c741e3931c078e401c1e3931b078e4c681e39319078 2 0x7018000036) ∧
  (K [10,583,8,301,450] (428 :: 105 :: 432 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x301c7aed26a4c60b553857866cc9afec306dcbb3d9131dcf3f25571f53fe9898b13b60440178caa8b31cf1a76df87cf691b0548764b27a9c01df1cbfb6c2458dd19c094366cccc40777f6e84f73e7aee8fc9a068cf77ab52d18770f6f999dda5e9072559ab15e026c83301a8949b67f7795d2c1b496159c8021d1033849147740f0ef50bd6c24446adc0c5d45f682b1b2c5ddb67520b0e393bc75702daae0f27e888acd78e0e8291e8468ebe7ee342b07620d64db3d550fc7b5bda0f90e5 2 14 0x20ccc028833200a88cc4028833000a88cbc02a232e00a2017402a00a500a8055c02a002300a8055802a015500a8038c02a002b00a 2 0x4005000003 ∧
    K [583,8,301,450] (10 :: 428 :: 105 :: 432 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 480 481 0xb15b6e8043a88a3c3ea9b1762f9bcc8708e1fe50bce73460a1086cd67a732bc28f077bb9e4cbb9d7ab0a88bc99f17e3165f08da4309747db2349ff531c1757f8d85bd25569a511f57a538a057cd5838a052adab635ce05c2a78f2ba0e9e605f421c19b0386310e55422396c569d2f23e6d796f1b87d0bd141d3a79a4b6d88224629d5036d76072fe6af4f388d2f1d5a00692e36d1d64e4fde47eacfcdf40b15eb02658eeba8ad31358bfb59d3dfd6826a242548cf920bfab4e639c203673ded52b47032e71d89ae026d1597a1c863c47585653bb0600f5f585e121d7c05f8979bf198499cf275504ee3e89bcdd9bf1c1532af28c8903f701fa9daaa96e1fe4e9e91034a09d687b0382cdb68f2474dff558dee7199254ac992a58125d31c45e903cfadc2bfe9007065a37c4954303a1131dd10edcf21ab6830163a1db292dfda3d888f7e909419ec6373f6c677cfcf8eb72136668e4c2579e545c959e0b6cd14793f0cf24e84f3198802a78a0c8d0dceb584f2f90c03de4fc48130cb841e1845ae81ce43b7ed8b54f3cec70e0d1ffc38b4172c7 2 12 0x2056046a03340c68039002200690ce2017478200a51e08055c78200231e08055878201551e08038c782002b1e0 3 0x40080000be00300c ∧
    K [260,8,301,450] (583 :: 428 :: 105 :: 432 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 12 13 0x2e117c78add8f6efe23f853c35b37f90cdd9f7e83039677b0b98c1b90150b2145dcfc8a8ae03a87667da45468b3110f5aac072fd61ab76988e5b4b5c04b3750b41b9e35ad3ec97e827e36881e9b0bec1cbb6e5b15553ef8077dc012ce64ab6bb50d3f2195261c9429c6eeddd8d1e97d9095d0a1c9502470c23eabd96d1d32967f9489449e70e7770c5deb946c3be8dd437da18d292 4 18 0x80390032034000c801a4032033f00c8c33c030833e00c80cf4032033c00c80cec030833a00c20174032033900c8008c032033800c80cdc032033600c800ac032033500c 1 8 ∧
    K [8,301,450] (260 :: 583 :: 428 :: 105 :: 432 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 96 97 0x3e8b1ec2a5627e5fa0cc5765aebc19ae400f97e59c9dc7c346d9d50d9997626cb82662fdcdeb9eecc685decda087849fc9641853c23d0e00182fcbf2c732412f55c2560d435bbedeac42f5288cb324f5c9c58e0a5a4ee86a488f6eb06e446d13648fe5e325447eebd478f68c22aec5dc32deb142d15427e4539436ce7b615a36e5fed4371608ae27e64d2b3f84f85641214478a332a41c8bace8aeb23ed7a438f0601c458b93b38eed856d58cee67d0578fffca7d0f138b030dc04f8f0a567587ca3e721e5336663d5cbdca474f5fe8aed943b85599cd66f83092cfcc2e287eacb88503af674f3f542ef2414f31b1a5dbe7bc9607259aba63c4e0e6ec27bd1312606a294fe587b8a57e7f141ae9c0b4bead2b3d50736 0 5 0x805d0608008c18200a4060800ac18200a3060 1 40 ∧
    K [15,244,301,450] (8 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x1d1b4406c030064932365ea1437b9d5faa7b3d2c16420188287a336d3e859f3e7b75c83ca353aa3fb444024a604cf0ae9433f3914f9977212f9996f90cabeb882795c3b7fc8bd753a85515f2ce76faec59a26bd1fff3310fb0c8aaa7 3 10 0x3cd2400b23480029cd1c008f3460029c4ec00a7345002b8d10008f3430029cd0800a7341002 1 0x5001 ∧
    K [306,244,301,450] (15 :: 8 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x1ed4a38fce91d4a998be90bbe9d9d2328d6d38d2b5ac5f196a519561c7ce308eb5194a92b425084a178cb10dbe13c62969bdf17d2177d30f8cf2f93fd2d4a3597774c4b538525194af 10 44 0x8c524004a35b0019411800660ef001803b8006035a00180d64006004200184d6000603570018027c006035600180094006035500194d50006015e00164128006007c001803b400580a600180d4c006015d001803b0006015c0018056c00600eb00180d48006035100130d4000600ea00194d3c00600e900184d38006015a00180d34006034c001803a0006007b00180d2c006015900180d2800600e70018039800600e5001 0 0 ∧
    K [244,301,450] (306 :: 15 :: 8 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 84 85 0x223f57e896499ea510867b947f68862bf176e29302844884b2ba96edf48dfde11fbe53c1c91791769617f2511c6d3f9de2e9137fa62b4196ab6db00182c5fffd0a16cd3ba2991a0443b6c3937e8fc6564901924eb81f122ee339467933491d4e885389782f96f75c4c07ca134d9d68bfec2ea21b828c4abe3296ddc291daf1f4caf8e064ec2b0ef34c27b964543bf190d9231194dc542cfce8e02d9956dc45f9699e725fca746c7cf3023454318ea0cc77da0ef76edcfacb15df60cbf2ff3c86200eacb6793aca5bb3d0addb803ced57b8c3a6a1eaaa28758937cbde9daa079920ea4a3932b23499d8251da933c29e68ec303b5cef8eceb51114eedfa1d61540a7a816f65104d110 3 0 0 2 0x6a020000012 ∧
    K [20,25,301,450] (244 :: 8 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 360 361 0x2ec5b516c06f70d3efbf680a2884dc4c70854850f70c3f3fa551a12ac3928d83d396ffcb5c7a32510598d6ce401f558941db46f415462c973f68c6bdf3684d1f014c5e51837ffacb38250031a9b96404ea933954716a7727eda526a62bb3ea2efe9243f5e08cf6b275d8eeb872ea2ecbc69d253e49c5bc9ecbe85dc3bb83e699adf3776860810c03d0e23f32a5932d79d03fe9d250a0ed24c0ab22d2a83cd11b9ab9eb9a0a202f01980e99f6ee43f63cad09e271c8f7c01cd8055daef34be866894d6d8f76c5ec1a24d0632e8d619e600dac41c7a91e428bed71431df19bcf31872a9e3198ac47e005c487bd97d03964e1ae174c04064e8d9a2da4645faf5df65f8574b000b9d19155bbf3e6654afb7cde6ad067fb626d0814e670cfa8f1908a1bbcc4f0670dd63cddbd01b70769cc2255e68fb7159986d4b5b7ebc3a3a5ad30269e0b630d95c408dcdbcd158559cd5ec6843c751ffbb46d0a0abae83fac595de6ad3281447 2 0 0 2 0x3509a0340a4 ∧
    K [25,301,450] (20 :: 244 :: 8 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 480 481 0x48a3c803febc5ab9cf49b81870aedfa5a7c5ece79fe97106f20f61ac34699c99cad3f44f0a99eed5978a9e54bfe70ca293a7b0d753930e0f09d8cef6b1b5523bc6b69c52a3041ce24411e8f5b9f46bc31b868e889c4ab4369dc5bff23d6af556fe0fbd0f5593b55f3520d64dbb9f005d88f2a123482ae912aff5d2e1ef41739d286de5cc7198593b87bfc0c14dc6465e5e6d4b3fdcebecd53f05dd870324b1b25b359a7436a179b06642da055d7a220f14360fcf7f8b6ab0f3fa684196a3145ea12b7ef5e5386d5fc69c56b6573fd63d090788d45e095c3756d78912cd40dd82fd5b1430532a71042018e5d6d1726552dae902f2b244af843827272c55128e249b0b3292fa70c942fad323b1ac214dfba6da478031824209013396ed93353bbaaa67c5297e139188a7a7596c79f8f48758e1e4261aeb6b32271219853cfb3c48b0ef6719dfb9fd823d85d3b6966e4f469dbb75d3bdd1a2bd030dab2b1f513f00574bd0f081b08a9881996b7355d66a73aa3d0f183 3 0 0 7 0x1001906e02f03501206d01b0340e206c03e06b04e ∧
    K [12,301,450] (25 :: 244 :: 8 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 13 14 0x32faed35907e6b38eb0366104875786af651288991f78a2e2d65c1de36e0391307df832d0996a2e8567ad2d5720d567deb76168624601c91cd1955f32de4cf56347b56fc4ee92c0921b4afe904d74fb0082c210d499ee175d8e7024008d52f34c850fda3bc35a9d2843d3371429b6815af54780521f9986079261ceff92b3fa38a2659a921d3d8f9dad551f5a1802c201e618ed6b7a931bbdb 3 0 0 1 0x26001 ∧
    K [62,301,450] (12 :: 25 :: 244 :: 8 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 21 22 0x3cd68766693f1c00cfe09910b8df00fa690a952b9eb22f9c5f457d4b8f425a9b120705cd53c5808cf728cbf4caca183b2189a6d170a8cb2258a132e13efa6ea8e2e4c1b5c88561daede296a8d50e83db0b2d14fa0ea59867164a866d120fae1d2e227eab46f8db14890ed003beb85658fea36ad50df7f765b2f2de686aa99b3aeaf98223c42eb4907773dfa1e5d0ca373f49ca1dbcc1b90926affca215b9f34ac1cd9f83564f56b1bd2b9d2af29767e2b4fdd5dd47697bef6d4f1b7b5169610c3516ef8220cc6d6068de8ca806f6ab14ca7dfb0da9278d4e397dbe4b82f4147b67817f0821cec9bcd3661 2 0 0 4 0x700301100107000106f003 ∧
    K [301,450] (62 :: 12 :: 25 :: 244 :: 8 :: 1 :: 253 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 720 721 0x1a312b05d6f76b96a994e07fb06209cff72a14f93b07b7c79f4d1631ee649e5cfe4c60753ae28dc785e0a937125a5b8d485eb1db62f7cd4bc121c681976a7ac984a663c4ba4fbfdecafc2b65ead5379cfdd6f1a421d59418e79f4faf76eca1a1e4f84a133a9474e5536bdc87dbd1fca66976e1f04dbeafeb9ac1c22613c9cfe8e8c0a7f0724da7ac437e54ab79f79735b41f5ad6303d60b63b4fd60d2ad4b2f12a4c4d844b11f3f96d1a6db0261b7121e0e4c6438d8f8a54938587982dfed86dac194e79de77b55167053eccf4dc099346de352d525fab1bb484ae2d1e946ec5c0135021c984a16d4a89b293c104d5a5f449c63756a66e003c80bb6d2e75b351477360c2661640c187188364de77490d977447ac325a8373570447cb449f0c3acaac474e9b4c750e5b81cd50c1d913b9a76917534a7ab39a55ec82d9bf10240bba78f604d982af26c6c6f87a7338840057e63a5d218bb2e055d4f3c794e94f7f0605bb5f24e70b5697669ff52216da81140a00b2cf49837ba3bc1 3 0 0 2 0x36020071081) ∧
  (K [246,156,26,487,450] (301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 15 16 0xf0f3245a2012f6d2241521f213f02073f0155080152552fbfaf5f5f0fc0ff36330f498f1f291f24130ff40f0f0f4f5f143faf1f3f0f198f32091f0f19041f0f1a2f0f0222a28f4f4f162f11160956370b4915041f2b04374f111f460f1fae1862160f0f2f90ff30f3047f0f0f4f042721654a023f5f321f31318f1f042f0f2687142faf0f75291171022f0f4f1103022602d91f118fd9020633761f35325402011f0f227f1247057142014e061f1505086f1f01152f080161010f0f18021f181f52440c1f1f 0 29 0x240f2001c8d8803cb16a00f683c403da36100f683c003c636000f181e403d800800f68d7c03da35e00fc8d7403e516900f181f003c609e00f20d7003d802e00f185a003c616700f1816c03e116600f1859403c616400f1858c03c60a700f1858803c616100f1858003c615f00f 3 0x73004072001037001 ∧
    K [156,26,487,450] (246 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 144 145 0xb1510745452cb7bd4c0d0f156f0ff351df4c672fe6c967ff5dede46c21b5c4649545afb7c9b393c2b173469bf8136ef77f1918a79943bce7cd005230647d9f58da564bf941bd14a7a31514d93db09e16a5196b05dcfe1a196984dc12609458e09949425917285fa6029e3f195d9cc76e2a6a16414b06ba7246614946c065d9ca9102fa8a79090a5f6fb69541caaa2930e241a0fb19d55e900918b0856a293c70a7196c0c9952c903174bd20d69b4578666b83f632cb079f320e4b02fe065554c116f9f07cc2dd11331d90c6d15abb0a01a1b75065fcb6887d42295bbf3a76a5d115e49284d3d220c9793f430fda522a99398ca415db89fb09104b06e899e4fd1ecbf6fef418335e901cf44c20aee56496ff3d8805209864c64e8c232a1db7f88a1e8a0210b2255bd137d78d604cb153c77c7bb5f3148421d9844 0 22 0xdc12400e4005004c801403770f300a9000001740000042c5a82425169090181f02406364090605ac24061680901859c24063630901859424061640901858c24060a709018588240616109018580240615f090 1 0x4039 ∧
    K [60,318,26,487,450] (156 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 240 241 0x3e0d00bb5f0ddcb17d3769c8973ff8317bbfe081d0bf4a5b5e7ca6da7e33dcf5fc71937dfedbd18fc944e2e04a00c31a39df482e1b734aedcbda6dffaee55f0e65019ded9eff805e9c3a5cf72f2a58d29cb0c24ae343ecc67b2e4e15931de16c318429bc8905ad14c0f885af3a5639e927d4e5f273fb201128193c1b31359a721321fab030ea95d2d29ce33e7e98a8fcf7f76bbf5477f4677b74210b3bd3deffcdb38dabbfe77c87b81a27009ab95d517b95d63ab142085525a7efe9fd8317f654ccaae630dbc15b7d3b894be2ebf961ec37bb3ae058dda47b785378186be6abbd4c59258dc531fe0863f9beb9f25adf45340ca457f6e1fc10252d4816d55ec5016383b4edce5fb7a04bfdf9ec263237f68338a7b3b250ea5d29c0473cecf87c57ac0355d4daefa85c058cb91081d8dd21a8d4f925c5f0de076b89d4f27e06ffc65495b2c4d4448bb5fbfb127e26d24cac9d73cf6d99c3d82f3f5c77acb8c344bf25faa08601c96f5e89e5d0030f2847a3daab18e96d72241 0 2 0xd00000aa4000008 0 0 ∧
    K [318,26,487,450] (60 :: 156 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 360 361 0x2127e9fd9d986ac0fe3cb3c998cdb3f92f905110041ebde75ab282a5fb1b70f69e4c608b164d953b6b98296d624267833104eb478376af988dc539624da2b3a21b4e4290c45ba4628016a82c8998fbae7ca9b0ef8a79b112f96650c5796e2f9dc87c96d1346e71f896c38e6b5468f6d50d3a8b2d91d7a831ac04bab411940259b746d1b3531d2fb7be8ae823349911fbc08339147302d011f2b0a3684a193f688ed40e1b3ef70a8c989c15e182ca0cc8ff0ad9e58ad8d578d7e28e96fff57a65672a01f405644713741baaa2f3e325d473a232dc92ac81d4d82fb0534c3b33e7a1ff41b992d0367b516ac04e158912582327f575f5b70112536b62f88c26120b31ae5f41a4c5b731de8cba5efac691c8c34d4cf098855dc2a70104cf7377e431492185150ee82394deefdead6a350538f6d17ae1123d07cb5373a65ce8af92888b931293b0f0cdc809320833138c80dd1d94a70281b6088b34c76982e1671bebde557ecb 0 4 0x58014043704900b685b00437015005 1 0x74010 ∧
    K [611,26,487,450] (318 :: 156 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 720 721 0x252c6b1e7bea7cb554e5cb8334c1db087b2c5cb1319e900af0a8ecf20f310ba57eff3123abe0d796d9f1220b5fe60a21c7d674822a76cab9485310be1621c3eda8f1a7e0af391e6be49fd11b5ba03142b6c1d6cf59262523926e48a2140035f5cdeef092c77b588e9ea558ea507d75f672cf189b06fc910259fd7b578a2f8a70c1f7f2ffa2543c84adb366ff513f086f0d7df13ad817f5f9693df4df26c73fffafb9cd1c56404e651ec0e4866b41a4dea4e5e897663406cd3426f3cc6fc670b49e386a2bf1f3955e9770ac1fd868bd55a2e8c7e97d03116adbf2e772c3b5decc22bcb29427c23b65382aa07ff706ddfe0472cd8bdf540f2cdae076c9bc53d5f14081237a8b69af1b8f847b6cce0b0b92e30c715ec50afaf2eeb691bd966d559df58ea517cd31520c90ae6bdb15db153f30084e0589e454a4b53497beb74fd55d4737603ac10c7a607c525d3aca345352844a36c2f47debac28d2d8b2a76aa91e55754c4cc4b5b383f76e44735068ace0d50fc80681e937c7b6c260f711a97fd557268c2c54a81e63051c9ac059347e8845fc10fce238b883516ef44db3dc9b1f92d248625f1e1a0bedc8ee2f7903643956ff5020947c60f68d2799f4a5ee4c58142ab2b5d285e7d6d9dd1aab5edb8f3223d904bf377bced2ad3f8aea4fba03a783e70abba77713f888 0 0 0 7 0x7902c07804a07702c07607307500802713303705e ∧
    K [168,26,487,450] (611 :: 318 :: 156 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 28 29 0x1159504cdad999557aefdea064767f21ac975ff35df0d7c9f52994439745ed968efba2ef84964a1d505fbcaab39ab8524f3296127c4a3ee95d4111825aba9702ac17d07a94b7f448139f0b553bd53831fece41475ee313c56565601c1000903bddf96d0468ee31560289b482d309aa2cf5232b4399c7b18b86119402b6541dd33c4bfd5c850a6443dde943004f7053a4e08ea3dfce56e5bf4a85b81c42b094fd747cfc035a845d793280a04e995b02108f21dde2f74f723d449d3ece5925d3e48d1daef2ce41d4984c60f632df33f46aedf52c3a450a10cc89 0 0 0 1 0x2700e ∧
    K [26,487,450] (168 :: 611 :: 318 :: 156 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 180 181 0x15e7c19f55e17b9c1d4a853b3285edf156f8d0a9e83cdf286a9b82ba35361a19e9d0619017763796adba4bd0914a12ec23c083f6fb6f3213cd57bc49bf1a77787467217821d48ed715c18b040f18d76f77289863536675d740366377fd32bd6af039a973a03b76f3733cc105dec5788d3fe28909991ef59708d841b7868b861bb5bb8e7c3aaa56291f6d9d65c8aa65dbd490009f7f802d98337d5c7126aa141d2fab5fc07c8ea9fea86d8d1b35bbcea4bac5d2a135f3ee0c97b6b683ab7091c1d91b62f8fa6115cdd2f92cb19f34e6aea3ff9cb8e30c45664e9e98667336ba739f12acb2bd70f0243b67dc28ef7aeafaeb57044b326813be2ee733f740d26f654ab459caa36ae24b1b78af842e31e34833f099c585a3b96d182e8b98bbb5309230b42095ceeef60087f1b7b38f3798ca07bda05fa038869b9fbd2d6649cea541de5370ff4bc79628c5c438d0f4602d40d2267905a26eb6420ca401a5c39f9e0f7f6c81f99781933e66b2724aa5cd5 0 1 0x32365031 5 0x7c00c03802307b00202705307a015 ∧
    K [85,487,450] (26 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x4226d88af1e9cd7eec7386535170f945e42a2d1e34f17c63aaa735c58b8a957b451673514c3574062a593f743cd05ceb525a26f70e176db58d2fb9f484a1708918a6b7d9242b87cfb61aa4982d5f98586b1fc234e84dfd50dbc14a4bdee456d66f410d6403af3015d18e3ae11ad0f8e1643c037b6fb90e1c83439f19f7e732bf41fdc156f0f2fc1d5eaebff2d560b3c38a3ac5501 1 11 0x1904a008643d002190a8008641f4021904700864da8021936900864598021936800864d9c0219366008 0 0 ∧
    K [713,487,450] (85 :: 26 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 12 13 0x2c8d76a9b12b1f3317aaaa44c6af2bf82962b39681474365e7beef734db906aeffa2a6ec2531ff40a29ab1b9052e678b24311d63ad3b1533b930e042aacbdb04cc88ab7c90d7fd1fd21bd22467c6b89e52d4ffea19ed4ecd40bdeeb92983deeaf36d0a1a092c0e599701b3552904673f90ee78d40751a9204fc9dfd3b6918474473a5cd897d522729e37485ab31cb3d5776670d1ebd87e8e5edc34acef9874c61aa02d83353e3ca50d8d232359eb163454db3618e9275de17f51fd9 0 13 0xe00000164dd8030037500c00dd0030037300c00dc8030037100c00dc0032c36f00c00db8033836d00c00db0033836b00c 2 0x7e00107d004 ∧
    K [260,487,450] (713 :: 85 :: 26 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x2187f9c2f618d3ea1bb6c9fede3b26900eff1d2023ef6006d55cd46d12f72f91f10988f5679930d4548c532e82f285c6a36a917cf51490d89cdefd48ef88917e53d7aff8f1897018ce825bcf64d89b4d6ec7472c1b4e19dde2ac31243c95c930ef55df723b4faefb2234e3649cd03fb7b33d7d4a05d56db1e6e51c21a2a5c30702949ba6745a224d42c8901a30704b0ee32177f47e3169fce0a1 0 2 0xc01800d405b008 2 0x7f002009002 ∧
    K [487,450] (260 :: 713 :: 85 :: 26 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 360 361 0xddf7b94e5747d217cbcc15766b0b8bb00b6c783fa40b9b9eabc43bdbd3c389e6797f5453a55067ccc3bb117bca0e2488f974eea53a1412826ba38765bf24b4ed268d4b577526696c723255570b32c1f192b78447cae22d47d142904e5bad7ffa8e09d85a28d6c473f5a263e891423ac47a829fd443d7cfe14cf1f9477ff2b2ae312448ad5d04df3b92bf12b31a915893f9f953dca6b21b6e689739a7d28485ba39372f009d8d8b02eab90d7821c4f6ae8e28e8d123b93eb9ff65c9b029948e67349bd66716798011b277ce49573e427b6619151a11e879c478faadb104fa3ee473f458b0beddfb695a3bfae3bdeb5479777bc914f797d73cb9094bc3be9bed4c1b3c5242954b4efd448699ed80d346bc3813e043c4ae683de84f015624d302c8d221761163ab11ff4582a4431b61aa1d884286bb138f4e5f44a2da05b5db22390be835565e85d6603ff2b77d6ce2ecff1863cd260f60f16f5b3e3b00c3faa34966d10d7f8db2a4b0422cd7a7ca72d49e56a14cfdc6c38af750837f28c05cd41c0ad2bd2b9a10b8c7e8d39410804f2b536eeac607f6264814379eb5fe2f14d1aed035deaeb42d91685574893dbfd5580c70fd7346e2a400d74690664c2bcf8ed92087305b9 0 0 0 1 0x8006c ∧
    K [242,179,260,450] (487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 48 49 0x5d96d9209fcaedf72e72a0b8b0372b5a161bdb773226e51716a1217cf6e2b3d6d8aed82fb8b5cfa4bdba9e3b27caadbde24672cadf646aaebe9ca3ef7190ed6e49367fdc2041616d3a5d5fb36544923f6da1f77b7d35f3d8f34acae58fd2728e0e1e89b8f9b96b8ec26fbe50a126e954bdca4f30cacc3e0550b0a52267a670900081c23e08c75e9c5a40266f8fdfbbe48761f89aea3e230cfe94e5da940661a0b68e7a0021bbaa2d9a0b78dd21f39d91902427da4b795bd3b167bced3465e5a675e652b9407ac3cd344d3164c75416d27487 4 20 0x3412004f716e001685b40056377001900000094011030500400c160020305003c0c140080305800c0c2f0040305002c0c1b007030500480c140140305004c0c14039030500e00c14037030 5 0x8400e08302008200e00a00b081003) ∧
  (K [315,179,260,450] (242 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x5db93d754e3d3eaa9390ebf4cad483d3e2dbe7006eeea54af3b36f86306ef0499e2bd88886c0e1451745ceec564b88688ca9665e68255475d195a927293dfd0b9eef292891dbc68278b506766daf16cdf8a8c61f2c348209f7b78f2900b2c4c8df98cce27ffa308bc8c89d7fdbd1ffd37826ccaf6ed30b0af4715fe70a6ef94c4c0764cca647a1 0 11 0x29170008a45bc022913500874dfc021d37e00874df4021d37c00874dec021d37a00874de4021d378008 1 3 ∧
    K [179,260,450] (315 :: 242 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0x4399cc0d1fe44fb30fa18e05fc34b87fa7da109af9f6c362c8711a3d09e7aadf9f31b501c9d9aae0047ac843eff9a373066d535a3df1859add8a998b1513806e31967edcead1781a51e953062dd4c460c82cea569d89591931adcab228c824701ad1764d3da67cc1b5e3cec7f9a4aff649ae1a05e9325fdaed10cf9f1897d 2 0 0 1 2 ∧
    K [26,719,437,260,450] (179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 7 8 0x3870efcca73efc3895f263070e1dfa1d21d7e9567dd21a224f914c7c3196c5878d221d090febd78701fd2d7927c3ad5ef4ca70ead3870e1869f1e587161a5c9252ca86821e9d10f0e54c9d383cbb11e5555f16a5eaf247c08a8e043911b051011f8abba421c898f4087d28e1d90f3e6b38f1ed43af9ebcc7c121db912a0959d331c50b0e0938c343c1b72e1c18208bd7ae 4 6 0x98e040081021007505cc01eb172007505c401f2380007 0 0 ∧
    K [719,437,260,450] (26 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 17 18 0x1f8db6957c9b5f8750565c3ddbfe52afc3f1c97d3af2f4f2da30cb104131d37fae76a40eed675b32936adc1300584262e4d1a228e749a3c6ca571e4bd4c2c2347a2bf6b11f9d879632fa7f6268841cdba7569ebb3e43f51d862ce2272dccbee724fd0c32340c924ae95fec377d46c16e77b1fa4628faed38a7893b76d0db25fee8cd74cb010bb7aecff23b9820d2c341b9ec67b49ac99acb4cc697b20bb9fb946f54a1bb0514863aa2358ea559ecc 1 5 0xf021004040840194173011ac5c80454171011 0 0 ∧
    K [258,437,260,450] (719 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 9 10 0xe6724e8cec75696f5f49573ef5706749585c9dd3a9c43a127522ba5b43e27330c833ced864639d308cf198757bb60832c06dfdf5fc57021273a40baf9e739cd1badc047246064ee66f8cd3de161dd1dfc318db65844d647f832e8585e2d25af132a45b095849cc9cb8412952a3ba487c12285e661aac1aec4a8470a601d4d2ad4c891321929c5d27a12fb2e3364b8014d5f3df5c854b7587b1baa1d2c962c9ee2ad 0 7 0x121750013c0840092385002485d0009238400948e0c0252382009 2 0x4001000004 ∧
    K [437,260,450] (258 :: 719 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 240 241 0xea4bbe538c806d001ade147e84d0ebcd1550d99b2f2818eaf1cab45ac21f12e3dd1501f4f07895aae23e990dc354c2054efc3ecd06c0c7b0b4b9d77b834f3c28a2b2eef3915da07b63a432e9ff522569d9da66bfbdb63e40bd913700d9ff1cac5af6abc2be5d66f0d9b93667b7fe684eed09864550850be85b232dbb11c9b4ad1ce9c310b9f9eaa5cad12155391a72f020ff59178c70477dc5dadf785cbad8f87c9e7ce75a864224b37a8fba08a2bbbf8aafe6676fd697138e3369540e3541b489786841318b886c4793744ab23debcf1bbe4e44fe96fd47220d5282cdf052a698d3161b0ac8a825d1f0c8b331d40a3393b3226f6c316e1e5c0c376c8757a31e3ccf4adc05827b8c0ca8f83efb4ac88bf7a844af572c245c770417a98d73e9794bb9114e49dbe664bf5974db77e4bf4917cc11942e9905b5592bb961d0a0f272fbfad58db8a9433b3c6d7b06662bde0e9ac4473096559a0 2 8 0x3c084022538700d205d80ca705c02904084161601500d485d0075438601d 5 0x13031085029004002000066017024 ∧
    K [435,318,442,269,260,450] (437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 23 24 0x191e4bc54851089b7620c5cf089a9077fc467bfddcfdb3b562815bc21ca7121573ac58e5263cc52cfb474d9f76414c0c63b970e874084e10689dd35a67e48be7a9f3d0292575cf2141c70e266503946f90101fec75001784d12c7a1470d6e1cf5a3a21c2b2e7d89767f9bef419074be2df2b86c462c6a2a9fee1459d215303acae8a98cd7a41e43639bedf777975d339f0d8ec12275fb7217fd0f88c49eeed74d600e85ddd6b3c2d8948ddf9c7d5636f08c313055012ea8d93ea426b10154084 1 4 0xd4e2005e70490040435000b7015011 3 0x8700208600603900a ∧
    K [466,318,442,269,260,450] (435 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 24 25 0xad9408d96c6a2dc0bc117ce2438604b560084be1ca167ae606baa0806b4ea299316285a661ac7eb4dc948a9f2e32b718d22aae236d5935ae77c3c8be32be74ab41479f1eca8bbac1115999ddcd46acab2a4f76131994fc26fd4fe5a10929f993eb7ffdf917385fc8c84feec1e13634892c45eb2b6caa3830cb333a8a98b2db6cee0ce39371b3c6a8c7758573e3b32aa5a873d9d4448b80b129c361e2d5b5bb8e0f7f451db26da1bed7cf5ade9c84fc3af5d63354a5d0ac229ca78c980acce6bd3e43007b5652d61de6b9c8fe8e1e2b003587b2814b7 1 15 0x2c38f006b81200041041003dc05401b2178004345dc00560ce001c0e3800ac38d00e5810001cd38c018a4334062c38b018b0e28062a389018 5 0x8a002089005088001003007019003 ∧
    K [1,318,442,269,260,450] (466 :: 435 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 13 14 0x30ce218c3ec734df1f8313663d5d5c70da756f947fca7236d8623cd20012cdcc6513b95ca7704f7ab8808a33ddd9a692805baf0a18932c5d24a81654f5b6cc38a270fd7fa2bc5628356c6f5f00d28b5ebc0212db13697128fb8364b454cac07e5f7eb0b6a00af8988b2b73a55a5dfbebeef287b29ad1ca9ecf37e5c10d14d9ba579ecbd465bc8386f50ed516ce7f35de662a7862990bc9128c53a96c1db0d4a471a923cd69a5bf2aed0e72123ed 0 7 0x1041004b0e4401e9390006dc5e800b701500be85e400960ce004 4 0x2017003003002019004 ∧
    K [318,442,269,260,450] (1 :: 466 :: 435 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x16e6fac6f8d478b335c4500ff91397c1e1015ea2532641b1b8014283780c99bc1b255e8018a8ffd11ad9792778fc0ee8072838601e78fae84a1865cce104331e24cd71c1a8d9a4579f2df6411044941e934be6e36625e386850a47a366e9fbf993f935 2 0 0 1 1 ∧
    K [13,442,269,260,450] (318 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 32 33 0x7998a2c19a8d65512d86ffd6dfa092cc86b895a93596cd6dda706ba1a9f4385942465259e7c0854e746dcf02737ecb879d43b664afb7109480a7f4d0564e294dca06313f8b789bcf5eb5019e7ae8f8d4d320c0fa8130491be50b5b71570dbf930991e7c1cd87c450110ef63df5161d9da15075fd2aa6512cbedc6ce941979cbbae292601717ff478ab6644cc513fef6cdc9900fc87673f8098d3d1ae467d8600a0ff8d09ac4a697c990a25ad315c3fea8d2db049289e35c0f6c5807da49a71ddb44e58a40b9d51dc0aba7429bc861d87aca917eda0d0baf9a302e51e61b78e3eb38b3c3a 1 4 0x742a40291051004945ec0101041006 8 0x8f00203a00808e00a08d00a00001e01900e08c00408b004 ∧
    K [158,442,269,260,450] (13 :: 318 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x4517cec83f3c0f3fab3277bdbedd72f7aee8e26bf15e00589d096e8cf5b02091d4a057d94f28588e525e2eb897db8c22160a9f844593ed92f73a35cbd5f5d0475f783df133984337a6c3833ecc850fcf42da848302b93a8578dba22bd9697a3b06901970270ef7eec20de4fac5c1c9774460040f1db66eb880202bd2feb309351d28b7c277601bbdab46c402afaf096d05a321378093cc1677dda937f2b1140142a88113f368071e703d217aba20ea6dfbc7355a26b3fb199c328cbbef605 1 15 0x3701500520200028807f00a20e58028839500a20e50028839300a20e48028802e00a20130028804b00a202ac028805e00a201f802880aa00a 6 0x1a00303a002004002000003003004009001) ∧
  (K [442,269,260,450] (158 :: 13 :: 318 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 240 241 0x118c0187ab5914b6968c6fa26e329a4be41f2734d2dfd19407707d21a5e148a441400d0a0394f73354d1621d6c5332bd3cb7907ae601de0e7f8c24ea641d6dfaaf18af038cffaee54e760cf7abab01e5a2aeb2deb47d9d1b1e809e1f80be9c207ea2f6ddaad0e56d14b8e93e6b448e37351854be316db2438d3e3b15cdfbfd5210085461ab2dd6ea0478265ca947cb7acdf9fbc21c58950daba8d610ced29933c75ca07fc279e96530a196f1262f49cfcec84a9defe8d8eec1ad21e31c5c9e090e844ef27571831196133c0ecf6d6ddfa9a04aa177e90db160d888c10ae0814c5e71f148645d4f3c77f013c8acbc591623f0be3bc6c00b5f33dac6387a0bb4a3fdfc34bd048673c3662aaba38bc9d724884613e5be57eb81e0c1ac3c36d566923cb6227cce9d5b71495ec24788bb7cdeb4ad12a8be1670d72a6ff291a57fcf2d5881cc6169912a7e196b73999ce400a2733e1f8 1 2 0x441440cb7015078 7 0x1a03003004809001c00006300302401903200b038 ∧
    K [15,304,269,260,450] (442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x28b77d5c5edcfac0ea7ff0b12df05f5c16e45cad522900a20f82eb09721ad0c499aefea47b83fd7be478aceb9c1961d1c9b9c1ce0123ebfccc1eec602f0e713eb1ddfc8ebfff58a051cce85032960e95f268f5dc7a70f3e591c3ea64517e7be4ef8 1 55 0x27015001342a400673ca0029cf2400a73c80023cf1c00a73c60029cf1400a73c40023cf0c00a73c20029cf0400a73c00029cefc008f3be002c4ef400a73bc0029ceec00a73ba0029cee400a73b80029cedc00a73b60029ced400a73b40029cecc00a73b20023cec400af3b00023cebc00a73ae0029ceb400a73ac0029ceac00a73aa0029cea400a73a80029ce9c00a73a60029ce9400a73a40029ce8c00a73a20029ce8400a73a00029ce7c00a739e0029ce7400a739c0029ce6c00a739a0029c17000a73990029ce6000a7397002 3 0x1017001009001 ∧
    K [1,17,304,269,260,450] (15 :: 442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x218a7f127c21895a7b9be777c6cfb4a52f6233adb54fde10e3f73a7ab19565084e91842148ce548da0f9ea3594692ec9f093e727dbb5ec274a3eb48da348f792eee7984bf084632a4251a521 0 55 0x373f0001dcfbc00770a2001dcfb800773ed00144fb000770e2001dcfac00773ea001dcfa400773e8001dcf9c00770e1001dcf9800773e5001dcf9000770e0001dcf8c00773e2001dc28400773e1001dcf8000410590018c14800773df001dcf7800770d80010437c00773dd001dcf7000770de001dc12400773db001dcf6800770dd001dcf6400773d8001dcf5c00773d6001dc37000773d5001dcf5000773d3001dcf4800773d10010436c00773d0001dc3d400513cf001dc36800773ce00144f3400770d9001dcf3000513cb001 0 0 ∧
    K [17,304,269,260,450] (1 :: 15 :: 442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x480bc1994ddc69473dca2f14caf49888021d3e4a54cc71ccd670507a7553eba5c7cbacb1ee46d8fef43c54474e4bb532f02ec751e3e08b5258e67da37e0d92a5fa4557854493272a3ea1aeade54ab466efc175a6ba2bf1d395da24f2afea0455 2 0 0 1 1 ∧
    K [310,304,269,260,450] (17 :: 15 :: 442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 24 25 0x165bd277da172b8a0043fa91a8a1f84f764c9769d7c99403401b42bcc91298e704c6d398e39975b95823606610741f90001d0f27f5aecfa5007e531de8c37845295fdb590cea17abc38d087089e8d70def02fb10fd891e41391719fd7603dd185bcf4e1a5a9e93223867f7417110c465b23844ad6919b98dad5b607b524f29ec7946cc808c89e2fc5b40eb9a8db8026ccfea6881c22a2f6caf09be4e6ec1cc6c3aadaedf546e9bba7157eaa745fc4ad00e9224f7c2669cc948e8218b2c747f03aa232c7 1 4 0xe8160040603a0029000001010a0001 2 0x2300f000005 ∧
    K [28,304,269,260,450] (310 :: 17 :: 15 :: 442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 9 10 0x192a57d79bfc5921b4511f704cd5b04ae86f774ef5f3821e4a0f0db6c98a3128faa0962738c165d64f235a6a38808876a7da05452f6c29b77d8652c4eee56ac70e9b381d1ed94d027fc55237afedfea85c92ec6e6b49894d24a9e7e08c1f5907969c939df97fac71dc5b7d3b54ef6dca46507bc6f3f1a92ca3f06b352b6db2b1e5128858c994c4c07f88f087097f3740351a9a641b23 1 2 0xe816001b2178003 2 0x300103b006 ∧
    K [1,304,269,260,450] (28 :: 310 :: 17 :: 15 :: 442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 20 21 0x12581b4125e5c2264bc2e2f023a2603149e876fb168c74dbc3bba5a67d58bab113e1711ba8b53c0f94b3bedcd4fde446676ab87465a84e05631277afc2bf8894efec0fc43069b2f231897886dd9883ba2cca9f7f1ede2c9f978552d7014cc4f7465101ca40f6cb2598464255a8cb90ffd2c8563ad1d3f02d39bb177812d32efa2f50cb8f7db5ce80e2b720ee133f51dea6f6ec2e20c2637a61829b15d4e81cb351febd38d65969d41ed901a249b27a8fa2a8bb60581e4 0 17 0x370a2014dc38805370e1014dc38005370a10148c14805010df014dc3780537049014dc37405370dc0140436c05370da014dc3640501059014dc36005370f5014 3 0x91002004004000005 ∧
    K [304,269,260,450] (1 :: 28 :: 310 :: 17 :: 15 :: 442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x1952c85bed6df68682a23ca2737ef6c98471e02ee82d6350fd727667ac7bcc79f5960400f51822a201ea7d3cc8f7fcfdeade35e8b0a5240a121e31624b48f856ebfde16665342e72a35d5eaa6eed3bd4aba7567c4f26bdbaa9a7ea51 2 0 0 1 1 ∧
    K [572,269,260,450] (304 :: 442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 16 17 0x3c3590374597725d1aa97696157b8d1c2d0c22bfcc3d9a9aa35a4bec4d00ce9d0057e0a9928cb31539062213b86c9fa83822ba93dcaac1ad51b9c826d7498989b1835799ae41926b4fe624c889e9dd7388eed88b2af8f76e1f91e5fad348a4f967c43a0a346b8ee5d551fe43fe1e4256c5568e1863d37095d8f8ec63c9cd69fd340271af9ea5f6e31b9c14f35a6c77fef638af24f61d9a0fd012da752a10d9af3b4 1 0 0 2 0x6092010 ∧
    K [170,269,260,450] (572 :: 304 :: 442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 25 26 0xb779f642d1693533ba6f010cdc664c8e68b33073f69010b15202bea03c6667b4e358f543e81c4d3ca8ee0445d14e7ffe716854bb9e8ee047b4af7a58443583d77653a60d9919e1e46d2acae5a67379b9219004cf045f7a682cc2d89b01104a9d61b58e7f692419dea1cf267ef9ea3dcd91b09947c184be842dd3f4e2e7002294842667085814e00531318dff6148e95e98aebf1d27eb4dad44fc1e9f776bd13280a8af5e02e375315da58e5e166ad2769b330d 1 0 0 1 12 ∧
    K [269,260,450] (170 :: 572 :: 304 :: 442 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 360 361 0x35ab2cc67db8fe86e8e646cb9c0f33f399e855ddabd7de04a0d72595a5e2a22c6990695029e2ec324f99f88ab0e382f624900ecdaaa43dcdc603e0826f8b60232cc36154c9028d1db7a33f8e4455b9926fffa14b43eca3054b0c33b2a73fd08a23731b7c3a99cfce1872d99fd368923d410eed002e9ed1228d28067b9bab9288eef39e243815a6bab96f5dd5a79e9438ba740d084d8b8ee29407c010df20bb6f9caf648c2d6f50483dc482b4fb45512c28dcde2dd45acfcff2d5dfda52e8982dc149be56adc65338822e033116eea0eee3d911abf0534996a50c871fb6a4d6148615d7819654392362dd1a3d1217b0a570a675c6a0f7f3027e87a5387bcfdab489dcb6dbe1b966f9afec967ae805e1fed0f70a93776c37c0e5293 1 0 0 5 0x3d02909302801a01f0000d403c0f1 ∧
    K [246,15,258,26,260,450] (269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0x64175338d4ed0b9f5b5b509090a874e65672d88a7ce1719b0f5fb6c0c761bc0619b69533ed029fffef010daa84ff6662f70b3dd39089fa8791ee18d8d3e200bcd8280ade44b1e811da990688246b6595177e78b49535237d21cf1f5904845e49cd8923c4681b8865dc95f18a8220fa27ea72735e2ac674d8f8fe73a9c60c5bffb96b8c5d0dbcf3d2415a7c1da4a541f678cc 0 38 0x3d0040067015001900000046037006ac5fc018603800618278019802e006180e4018605b0069d000018f3ff0063cff8018f3fd006683c4019a0f00063401c018f3fc0063cfec018600b0063cfe801860790063cfe4018f3f80063cfdc018f3f60063cfd4018f3f40066002001a1004006c8fcc018f3f20063cfc4019a17e006685f4019a17c0062000c0188002006 1 0x94001) ∧
  (K [15,258,26,260,450] (246 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 22 23 0x284c059cc8a41fc30b57d8c5ccf2f76fa4b5938a52b10dbd49dc2cf21aed95fc63ae8a2c22f00d74bebeb865850279dc69f3c56842b3dd6830c0147fba7bc8d944f1a2a305c9a5a23fa6fcb302098c102e1aba80737a298075c54efd6db018e9b410bee11d46e339a3a70055e2502badb4e7b9b65e2e47798cf0a165e10dee700710ed87bb770e2e01181f95ba91268f76fa89779cc43bf3f940f1155e2673a9d4671309e71300e167b1bcbeaf707742570308446083c4499443229c958b46d028d1c1d8cac8 0 5 0xf0210059c054020f0400019c3cc0072000004 1 0x1b002 ∧
    K [1,28,4,258,26,260,450] (15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x17a5fa27087aee273f18dc8090ad0ba6bd6c0c50e43a13890f0b3d89e450e095c149a66f80b18faae938b666055c11401c1d3bec61ac3583f75a6393989105fe043d7ba7d4f165e70ad62a15abe187122035d13bb0e85a65754a3ad11026d7879ed77ce5fcc171a44b69c7a3e2a50f578a6d4 0 19 0x3701500471034011a40c004e902c011a40a00471024010104100404280013a4080040435801010d5004e901c013a406004e8160013a405004e9010013a403004e85e4013a402004 1 8194 ∧
    K [586,28,4,258,26,260,450] (1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 48 49 0x278828602af30dd2c4b42b745dfd27f87264e93b01367d3aa6c4cf7ad6e39436188ad314d8994cb34658a86cf13d8342df8ed4d590cba05d9c8110eb2980d39bf621f246af464caa3c900aa7d50686687c5d5d319de128820b5e12fdc1ba42a66e80ca44a49e7520acb9264cf09d515360e1352300253c49fc5ab425fbec0817bf5d773dba5130bb929bd70f960010477a115c74671b1e76102dcfc1b3c822771956e3653b2500974e9c02643ddbd745d55768b248c702e22e493efddeef09be69fe4cfbd9252ec4d6b76087c0d1de508d4c66e21d82d4cc435b2d326026829113774cf368be17e27c8ab9f7def392 0 39 0x34022004690b801b2000002710b4012400000bc8604019c42c030450ac0c1c42a030710a40c1c428030d109c0c1c426030706000c1a425030690900c1a423030690880c1a043030690840c1c4200307107c0c1a41e030710740c1a41c0306906c0c1741a030d10640c1a4180307105c0c1a416030710540c1c4140306904c0c34412030690440c1c4100306903c0c1c40e030 3 0xa008004006002003 ∧
    K [534,242,28,4,258,26,260,450] (586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x92306ea7461a49aabe0f9f69f1a0ec1b3e2e143682c5089dbc9b6160f0d3a0b8addf75a0c66dedc6c0d472e7988f0ec5865c7bfa87c1da5c576e2966a5fce3b40f05c8ab7a4c3de7b02caa06abe6c70d4e9d5bf73ef712e83ae39c8d6f68fc822c2e232b5306b5301b96454e044db88c730449f8ecf7d7a18b40c5d1b064 3 15 0x240000015003c0114008004500e401140120045800c01140370045c608011401100450040012f0040045004c0116002004500e00114014004 0 0 ∧
    K [250,2,302,242,28,4,258,26,260,450] (534 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 9 10 0x90e39a7497fb0091a1d153661102435b1805ca4cf33f6b808a0ec10f3665bf0044928a778cc8929c5d42de301018c436a66cccfcf3bd71a083d84230722c6dc20323f080c18cde6b75a40df7bb6cb78754de6a0e7644572caea3b77b07020119ba37f0075fe36b5cc4e7666eb0521648f232fe3a7b43eecad15f30ab3767a1f05d2c964b1a48caebc823ed903f7a9aa7e101e0145d1f1ae7482dad06fd27b87756ab3fa843c609a8 0 47 0x24000003c8000005c4540098d14c027a452009e91440263450009e913c027a44e009e9134027a44c009e912c025c44a009e82b8027a0ad00969124025a44800958008027a0ac009e810802560030095d11c026f00400985118025a44500969110025a44300969108025a44100921100025a43f009690f8025a43d009690f0025a43b009d10e80248439009690e0025a437009690d8025a435009d10d00274433009690c8025a431009d10c0027842f009 2 0x4001002001 ∧
    K [24,2,302,242,28,4,258,26,260,450] (250 :: 534 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 22 23 0x5560dc02ea672e57849325003d3564daf92a7639a02c4731f40926adf06c8974cb224edce95bafe3d5e605dc61cf9ba232980aa048128d479f68fead0c93ba8b095f182da1ed9c76d351a63589b4007a97fe245b1fb483970b7092896e070bcf4b791f8bc85eb71447eed973cf206c3e6fb4d04627ada8e726708fbb4ff8be9ef77801bd6899976a2fa9c34894a3fe7696fc8d2815a8453f66e1b0e5630ef83cb8317eaeb23116aae6e94d21f9bfb9f6f8e5bc8b5ae3ae0ab17fabf83c72b02e3340878eecb10f0a617e5e76a0bc4c330c696c415d2e4bcd38f09f16e2a6435b4 0 23 0x16005002c8000021403a0032001400a40000026861005ba0ae016e82b4059845d01661170059845b0165800805ba0ac016e8108059845a016611640596003016611600598457016bc010059845601661154059a183016 1 0x9500e ∧
    K [2,302,242,28,4,258,26,260,450] (24 :: 250 :: 534 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x77e633ef640136578dc7f3a05ca0535d3538d1fec369de0be70cc471ccdddcecb606c81f19d263fa00186a2efb3fe0dcdfe316273366baa3aa863e6a8622a0416c2b84573f23d8a45f899645b6e4b7fc7228471f0f05def0e811c37c8339d8f0250dd5bfb4c50b7262 0 12 0x6861000ba0ae002e82b400b41860025800800ba0ac002e810800960030025c61400af00400269178009a183002 1 8193 ∧
    K [302,242,28,4,258,26,260,450] (2 :: 534 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0xf1f46da673a9c1321ddd8a60af6a7449b55c5b5462f6076357746afe73a92ff22077e0078b3c4469ccd6e557f8100c2a8b5fcd0f401ce945ea7e09ad2ced32262a3b54e3bdcad72acbb603319aa3d4943cf66305d930930283e061b73545545162702a4222a97b861732ce7ae22e196f44a9f7eb704d7194069e3d3e7d6bccc206b21948c10434ddf9e1aa5e14824f2d0f0d8f87fb7a925bba6 3 10 0x9000000ba0ac006e81080196003006d117c01ba0ae006e82b401b4186006bc0100196002006 1 8197 ∧
    K [242,28,4,258,26,260,450] (302 :: 534 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x173650a21e5754023b6e6160f37ce69dfc9aaff85a457eee13808aa0b113393f52b209ae656ccae1f33f38ad63eb036b16fb9ee0ef1116c6a47bd08ea305e088f559b1d09ce33cf017b5819b5c9089696d9663a93f6b387f29c6bd7c50f6debed257f5f17da2be1ed69919bc5283b3d12658e986d06b4d776dfb27bd5966b9f1974c631f5dd676ae024960a6bc47897a559a 0 16 0x90000009401100850040021c46000858008021400f0085002002160030085c608022f0040085004802140140085004c0214039008500e00214037008 2 0x200103b006 ∧
    K [340,310,28,4,258,26,260,450] (242 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x90e7ff7aa19e703c5d7e38ca91d04bafdb7ccbc0abc1e2a6cac5e3c56197b04df06da5189a257f80879e75e3b26d26a5a4843cf9b4ca557efe52daa6e251e50f5c0f58ee5dcf4674057741313ccaf4dfb7983185bc11468f7a299f595b819b3199cb1bbf88e72f0b46b3308e748ec3e8780f6219ab9baeeb9d0abf65d3ee70f154092ad23dafab3afb7e2ef60644c4d598f8414131e88548684a894bf27d8d2bff65dfe1c53e7 2 15 0x603a0059000000b4000003d023c029a46800a6919c029c46600a69194029c46400a6918c029a18800a5c2bc029a46200ad118402b418700a 2 0x96003002006 ∧
    K [310,28,4,258,26,260,450] (340 :: 242 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0xc32d71d35c0fc78523d92c773fde733f3774df2d35db1c59cb28b5c4fc72e70f30c3c3f55f28f1cb4d324f0cb2c33b10830c30c37892e90c78d8fca1432db03d16b5f79dd2e333f1f53c748b1d0fc753f5c73871ee1d71fb0c204f5c73431cf1c32450471c71c30c30426e22c3 3 7 0x170af003691a800f408f0036862000f4469003d061c00da043003 1 8193 ∧
    K [442,438,2,28,4,258,26,260,450] (310 :: 242 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x3dacbc645901600ecb78b3aa4d835bb3728b35f8bc750ceb5e6cf099cf4009e8e532be28e2fc471d1d803bf8245d967f18c95c10b3eec159fde40ed7ed92e7326cfd82af7e5cfe11cfef64dec110f26d1fe5db47196dbf53b7b2c23a046c295025223eaa3efae62787262 0 17 0x34000001e91d000ba082002e863000ba18b002e91cc00ba4720020820400b818a002e91c400ba189002e91c000ba46f002e91b800ba46d002e91b000ba46b002 1 8194) ∧
  (K [172,438,2,28,4,258,26,260,450] (442 :: 310 :: 242 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x3dac3f4b2fa24313374c13cf22d6e1109685a22b1dfc2dfeb4bd4d6c22c17ce440247394d28e97d40d55a32a0b7641ae4d714507ff1957efc34ff96dccf6a29682f585fe83bfe77b958662dc253db5142d4fd4e68b45736e8224759876c0bc083df4bfe74b08945db7262 0 4 0xd0000007a0820020820400ba0f6002 1 8194 ∧
    K [438,2,28,4,258,26,260,450] (172 :: 442 :: 310 :: 242 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 14 15 0x8db6906233d443478b91c19ae00ee3c60304c4284d93c50ee1c621aa205a2b9515d61b0f0a675c795e03c48df21b184b9836c9d4e72696ea86336c237c36fceb5eb79d6db69a7d042bbb2be7e4dccca5d8e02534e5cc44f3bb445ae81ca8c6dc3b5f95d0622331926844fe06a51d86501c593f1e65c3cf05670da6feffb4992468458760bb875ff9e7c4b33271908033059b1a64a68daf05d82696641e455aa03291a7add6c7f5447fcbb59b8c3de617b2e 0 6 0x9000000f2476001e91d403ba08200e0820403ba0f600e 1 0xa00b ∧
    K [442,2,28,4,258,26,260,450] (438 :: 310 :: 242 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x219b281868a194098fe6911dc8be1b5ff042673a4086baea27516beda3b7158c64e81c6e70a7e98c8f44269f049cd5b2b818e0af9783eb82cd3be93cdc21100eb0b8b9fbd6cdb2c2c05d49135e7ab7bfd9b7383d77543d19449c27113291cf0a7b52c1ca189e11ff8f7e5e0473ae949108e0154f2802dfce115a8b8a544 0 16 0xd000000720f7001c91f8007a47d004e8624013a18c004e862c013a47c004691ec013a47a004e91e4013a082004e91e00102081004e91dc013818a004 1 8194 ∧
    K [2,28,4,258,26,260,450] (442 :: 438 :: 310 :: 242 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 48 49 0x277f98ab26ec1dda673383d00fd9974d1ad6fd9fdb13ba5c9198d343987bac1d315fe9936ce322756779f9a4adca70aa15381dd05903d5363741bfdea4d92d90281becdbb262cf70e1df8690d36388567be4827e2c897723180aad488d62e803934c4b76ab1192c854c033c12f4a272e682e2fb48fcffdedd7e1e292488108a6159f7526d76b16325e86779fc9fc12873e80a9e4369ea991a870dd914de1de08006aeea4afadb1cf496a1d563c29b2ef79ceb343ddaee939b2d4b8704311fcd99b3863313c0ac0f682585c390d21f822782f8b71a5a6ba4342c639a56ed6b95226f06659cce1841d0a2b1d3a10c330 1 6 0xe800002740000105c6140c3a082030082040c3a0f6030 2 0xa00d002018 ∧
    K [250,28,4,258,26,260,450] (2 :: 310 :: 242 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x750b13bafa6cdcf5627af5ac103038112db9ecf334c458866c93e91f090a24b3f24733197ef27ed64ead5a06781e1426cdae6123b5e138b5b27f179b363e78f4ed0d143f031d047c8139a8e36689c3ee6c87f33dfa8d861eecd0b24759a010d6d6e6a0e034710c24f4693f09dbe8bcc124462915fbf6ede9da87aac52d9830ddbcbdd302140ee81722e6bdbeeda0ad891342c9a 0 7 0x340000035c2bc021c48300869208021c48100869200021c47f008 2 0x97005002001 ∧
    K [28,4,258,26,260,450] (250 :: 2 :: 310 :: 242 :: 586 :: 1 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 18 19 0x73a4317f645772b9770d34bc1496e32b83a4146790cef945b0fc65680c18efb9cb2bcf08f53634afbc2349e21ea06d8bdb02f2de8222137652218ce949860cb7a02735ad78f01fff5c348dbdee0766d3edfe1ac9f999a37d9675d4d87783d45f2bc4f95c4d5795adeae9792a7131325ad8b491c3d4908fd561b3374f37a4321a5398c6e704d9187e0d8bca6e83ce9225138358de1bc3f074fdd3c2162cfa31025637bf7a3887da5877de2dddd154aca1af72 3 4 0x9000000740000025c2bc049a043012 0 0 ∧
    K [306,4,258,26,260,450] (28 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x452a02753ce483d375796821a77253cbb895e6b75308645edbc832c49e15cf93e3e045b2c66b43668cddccc039f3f81130fd2d99bf3539b74f3ffd2ac37e9736e6374b13bc1282a4805431bac4b0140e0b2ba4717ae3309d28abfe665f7247992fc93c8c92a8b14debe6651a555f5cda4f9 0 47 0x800500180090012b49a00495264012007c004803b401180a6004812600120055004803b00120056004803ac0125497004803a40120496004803a001204950048015c01200e6004e9250013a493004c924801324910049524001260ef004803b801200420048523c0120190004e9238013a48d0048063c013248c004c8638013248b004e9228010c489004803a8010848800480634013a487004e92180120485004801ec01204840048039c01200e5004 0 0 ∧
    K [246,4,258,26,260,450] (306 :: 28 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 5 6 0x529f964db1c341b912c720d5c48533b254664fa9c6c3288575274dc326bbf5673869ccf30545fb76f5cfe8ec7f3c4596c27880b9a5f989e3a951e4635f865f31447c90f828410e3cb5d422fe83bc649c16c8f6f5a7349b944a889c11cc6a5b07d71726258d0a8ed623759459591c54f4d00db6fafd3233d45f1 0 27 0xa0f800269284015a0f1005683c0014d0070051802c0146079005600200161004005180dc016b17f00569280015a49f005685f8015a17d005685f00146038005182780148003005600b8015a49e005180e4014605b00520008015a49d00569270017a49b005 1 0xa001 ∧
    K [62,4,258,26,260,450] (246 :: 306 :: 28 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0xaafadad2137218749759478a864c88faa6de337ecdc84f58f467afadebabcf9229ee3388cd6eff3c6e34e2c1a621c7531ff283096428107c17ada1eae191720941a0f9e8a3f43e225f4431c639c1d17d5f050ccdf4f9c354b745e75989175f1c07b8f40a2d71e9a2001f49435d4448f591b10da5867ee79f10065157d7a2fe667fe450d010cb3b58b36001e14c8ad 0 5 0x1a4a600669294019a4a40066928c019a4a2006 0 0 ∧
    K [616,4,258,26,260,450] (62 :: 246 :: 306 :: 28 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x107c562e3b684358c7d753669bf50ec2a80068c274db05ad472f3c46d49e8b61323e9038c20377896ec2d0030ac37727ab18d1a996b9439c27588a25b32a6e59ee3e5b125ed86703a089bc5e86580c73898545bbdf997dc15285be4efcccc3c1118bd84c2339dc0efde115c02f564f16284b7381ca549 0 7 0xa0f8001c83dc00724aa004692a4011a4a80046929c011a043004 0 0 ∧
    K [414,4,258,26,260,450] (616 :: 62 :: 246 :: 306 :: 28 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 7 8 0x39a5e3eb555e3c8a24e08f848e3ca235855bbcfebc4b1f20918372642821c9c5150f042c93e1c09f0e9e1c745340a28e1c1d8fe6488f263cb0f041c7921e3cb970ebcf8f1243f870e1c3b20ddcb8fc4f55be1e246a71e47490fe1c8793ebc390f9bc7e14f3c7a0fc3cc791ea478c029dc8a1c3df871a5eb8c2e3cb973e1c79f1f1df8712dd286265c397 0 4 0x9000000ba4ac0076810c01fa4ab007 2 0x3e001098001 ∧
    K [340,4,258,26,260,450] (414 :: 616 :: 62 :: 246 :: 306 :: 28 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0x38c31d224b1952d30c77a709f0c773f73f73dcc39470811531cf73f5d78e3ef70c3ed38f72c50c31c70c51cb2d31cf1c8f870c30e33c7bc743fdc63864ea8c3eccf4f7f32bf1c4fe71e3bc7ec93df5c754d3dffc33834cb14b1cf1e31970c11d74531c3047 0 2 0x90000005a043003 0 0) ∧
  (K [4,258,26,260,450] (340 :: 414 :: 616 :: 62 :: 246 :: 306 :: 28 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1000 1001 0x181cf661b059be7aae3cf9277e4e06e162472d5afd9d0ba76b9c324f407d6acdb048906db62496cd77327f88229023259e6eca6b00254ab2f94b8d5407e8929893fca750399eecddcb058bc556ac12daa11dbdcae282f48c0fda486828525e5162378e6840beab870cbb762b0bfb4cb42a9941622e0349bdaa8b45af17270135dda197c5edbfc28aa9d5aa5f290c5163ed3efc95764ffee08f77d0be687d7b07b93eb032d51e24245664d10ae5c815b1b49e66bef5d3a09bb27f7553963fef7a102e952fb26f2e3eb287e82c1141868045da0675aa053148edce80784dd9503f00941cc0872efd1ba494dcea91bfcac70764cc23346bc5bc9a04f7e0b740a243eb468cf68c7144e1fa669a8b8fe39e5e9da8bb5a1400fe5b6848ae196af702fbf3ee7f3066057d4d56818f9f46c5a09c238c9731c8ff3209f09eb7da28d02c3ab753cf0c7d64bdf7785105ba7a30b446dc6fc2375b5e63818b6db78e332fad73bf8c89346023a7b7b91c7266e3766bed0ff613d5d369d70ab8517ecf6cbb9ecd0aef45a8bfce1cb6700b1 0 6 0x283e015d702600ac92b402a4000033c8000029a0433e8 3 0x3e03109903d03c00a ∧
    K [719,258,26,260,450] (4 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x51b51d1a11cc372e6407d07de6e0f5b7da39c9dc0c44c5735d4cf5fdbe9ca63a47ea3db3b2cb1f4ae8e174b866ebed9be0bb86a92c49124dbe645a157fa3c0b6ba2413369790792b36b4f4ab168ad5ab6dd37d4dcb4a936cb2a830855ec7a237b008630b1573fa33879521771edc9ef03232b8295365d4de1f59697ea1d270d1786840917e39262692a35473df6bd24d87577a828beabccc0c3361abef9feae518 0 0 0 2 0x9a007002005 ∧
    K [258,26,260,450] (719 :: 4 :: 15 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x1dc9860b650318d4d63157f94a2cc4efa23cfdc6347a9e947f0aada2e72d6c07d253ab1e372f98a212befd558e126995db72eb0459d16c91b53c34636dcc5aa318386ca0ec10c24501a933c5dddcf4b9ba200b15a5 0 0 0 1 8193 ∧
    K [164,26,260,450] (258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 72 73 0x555a641bafc1ede035ef2c6ead3939a024725b3d23be88b09f52c146ce989e8679ddcb5a820e834c5423885cbd649f6ab71ad3365ccfee085814449842587c9e60141c0551cf6d2cf880b50be6a9e67f95b4e5cffc1347e521424c4ba4fb0f17af93e4c83a41ce3685d0f955cf01f2e6711ab9c0100d6af230ecc36e47be1fbe66f35e1268ba80ce0598e8b13b50cacbfb35d844bc35acf584f0739c270ccc53f8f63a1b1779f8d82867905e3f0d03148f8589f8ad522898bd7d8ae2dbf7fcaaf6ac23511950e225825893d26c73b03739aab7f3774ac286e87009495b4c3c414598344f3d6635199bf81a67c24fca7f76f495864dc6699fe2908fa34a91007ef78a6d05255e1a308e1a7e6b555c8d 0 2 0xd000002b7015004 1 0x3800e ∧
    K [158,310,26,260,450] (164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x120b3182b165a64d85e3b9c9eb97cf61b8970358231f653494803772f82b01c1b59c826b2e77ab582ab8d961a2a118bee3d63aac9906aa9f19e01301574bfb7dbccd9a2e7c8b869ead95ac6b4ba2c62bbf30f58c311903b09d254079e96c60f910f9a69106f1561f2de5b35b01d82b4a2c7127f3983d9 0 11 0x34019001c86380048080004201fc010802e00420130010804b004202ac010805e004201f801080aa004 3 0x13001004001002003 ∧
    K [310,26,260,450] (158 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x2708f00c16e9a9e5de5ca06d438a41d35ba7bc5c07e348c026f7a3460e616775659a9a73d7bc70a2d368ff54912f59d2cfd512eea39fcc3abcde8ca6cd4ff515ecede1f4de38b54459c2b6eee63a3c50469f0551b8b5dfd649cce825eb5aa4e3d9 0 0 0 1 8194 ∧
    K [600,26,260,450] (310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0xcf5e72db9c8fc30d91c3c6f63f0ebc938f70c34c92f14d75d7bd71cbadf5c3ae22d7dca1874c71cb2df2c73531e70cb78f1ef33f2ab2863d31c9d453f333f3de3e0fcba639d8fc71ffbf4fd7a896cb4d71cd16b0cb3c74c33871c7 0 0 0 1 8193 ∧
    K [90,26,260,450] (600 :: 310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 15 16 0xf250a5f35232a2f92055f958a0f761f29a829126f83ef763301a5d340ff15062f15a1af5f5f22ef142a325a0c6c550f0f51d3314f263103351829161f112a1c1f2f2f132523051f1f230318232f8f0f2173210e13931f2501dc2f19455329168a1f269536193e15158f00f32a3f0f9315a16f5e2f326c8f0f8f3200ff191f1bb33d332f4f1235157c116f4f67246921053f0f0f2f4f0724050f1f36631f260f0f01010f230505064c03210e1a030c1f 0 0 0 1 8198 ∧
    K [248,60,26,260,450] (90 :: 600 :: 310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x5366d04ce2a851ea9f58d143584d4467f605d37c4248185e476252d9ea8ea022f98e6facaed055e73882be50f4ca9279cc86f431007254538f5b795205e65bdb6cf930c196dfd94af4c3f66a94f6f2ad6e72f96d8b6e2e4bc4e026161eda811ad7322f45f1b69964cec20e92dfff6cb996b080e9f0d6af115368c2ebc7433771a790f23289470f829e278a1 0 17 0x250f900298000004f0070082002c02230040082800c02080080082003c0208013008280080208010008200440208014008200e00208037008200480208039008 3 0x4003002005009002 ∧
    K [60,26,260,450] (248 :: 90 :: 600 :: 310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0xbc0e30540208a908afb9d5c094cfa395e0529d2013bf83227dde49cafe5081091ba3e2c2242b6e3d147375d920a806116ad7354ec282eba799fdd2eab7838bf2f1686d55e924fdaa3ab01f21479bd3727923a2ffba90271351dda597d2834d67738a10ba0c7a1b10e33936469c0444175797b3997ab8b37e899903f5c6b3d93430413090af0bfa66304728c5023ea02795 0 0 0 1 8195 ∧
    K [3,26,260,450] (60 :: 90 :: 600 :: 310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 17 18 0x1fb1ce410d197e98630f2a248f807a84a9692a8e65ccd0c4d2f722a8fe7f211703e8f8b6797d88e60fc0f422aaf86e53e00e39efac45ea0619e2775877c28a9650b802ba608c057613bcf8f45ca02d45b3b34ae00c567f2ddf0fa90e9a60f4b4817d0c35397602234298ae07f4dad1f58bdbdacc71ac9dcc69f3a87e88f4820ed7f76b645cb9225f86f86017b0605309c2e57bf886ad565f386eebc0ce82d89a89ea7c8c815884d7a4f8033c55f3c 0 2 0xc14400d14ae007 1 8203 ∧
    K [509,26,260,450] (3 :: 60 :: 90 :: 600 :: 310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 11 12 0x12ba50ec4369a4f3f87feb7a4c396c31c97e5a00ca43c5eae01a03445a2220876f08320ea845134b5e10f50ceecb57bcafb06490ffb0a28ed79a8f3fec499e75b11735c54986f7337ad6807547794a7194a470cbbb75b3c3cefb80f219fc0438f884bae6fadd664565d8834d07d97ec5cc07a04cd8f4c2079383542ddad00283e6bb30b9b8e2602dad3e9a953eb945403bdcf5cc445350946118618aa59b286d5aedb54d17768e7b4ca2636107f819332d7ba687dfd5 0 5 0x34000002dc05400804af00b0064402f219100b 3 0x200509c00509b003) ∧
  (K [326,26,260,450] (509 :: 3 :: 60 :: 90 :: 600 :: 310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x1499e2c900f5d47b8963fa0dbedeb8c2ca44c2b858b95341b0e8d8fd47f2d1ef4bfa674af8c7e90e5f135d7c660a895b5794a7d27e5f51446d33fb3fd929d5517da9a09a28f895985e162e27477d4bf5a49b4375812abc9753d3510118208c5e15428c59ff0ca4449eaeb2e0ff123b26ff4e3 0 2 0xc83dc0051006001 1 8195 ∧
    K [158,4,26,260,450] (326 :: 509 :: 3 :: 60 :: 90 :: 600 :: 310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 31 32 0x1f3c1847ec211038b22b1086c864300a7e55140f8240401109087e84a0a253ec11b50cff821080882c5014a00622910fc489f5f8844209310844a7f6fafd7f5f6f8889d436f938841f0fab7743f2110c3e61018cc246e0106d043f1880c12191b0ecaa5f1c0084845110406c5b16808105f8a8fc3e0b150884a420e98445231f94418a1612cc16703200432212a97c3e481b0fc42213098d24222f80c1708008fd0862311fc927f21488d62461a114e5f808887e820107d049f816ec7e6901c6844482f88804212f884124a0080a3e252f988045f111d01a08210080a425fa6cbe630faf4708d0204c7e3d308083e1f0c00c26711fa14344e1587c3e53 0 20 0xf000400400000046803000970260020c01800a50f9002e803000910060040060401b701500ad0000004802e01f2013007c804b01f202ac07c807e01f2020007c807f01f202a807c805e01f 5 0x1300b00400700201800900209d002 ∧
    K [4,26,260,450] (158 :: 326 :: 509 :: 3 :: 60 :: 90 :: 600 :: 310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 11 12 0x2c77e0db48571dc6da2c14226e5829b06eaf28a03ab1f6b841af6766604080963c53734942b94c2c2ccc965566afd9296313034f551ae73b54eaaa3774182c63d6d16f1e513eca6bb277e66a7721bf27be3068b4596adad49cf8eea826a0339d26c5b2bdf5b828d2fa14e4992a90392c33f532b1d317961f45bc1027b0dc673bf26cc528bdcdf14603960dedcd93030f364f2906b30f863 0 3 0x24000002685b0011a04300b 1 8200 ∧
    K [26,260,450] (4 :: 326 :: 509 :: 3 :: 60 :: 90 :: 600 :: 310 :: 164 :: 258 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 20 21 0x595e3ddd4a27efc457f5065260c1d86d8065537db5eb21e0d90e2f387f9fa578bf29d186be873d78f4e17f79300823183c4b0eaa121226cb7e0c1dda7f68e63337e3034fd08bd9d250d864cf13b20bb26d7fbffced82f7b4373af3a93123e66863ea4cf56dd572cf52dbca8d7ee500e999fe841107b5df0317541634faa7f51d63f19c6d785e41d1e328fcdd8d5160f15709c5ef87a576f868453fa80dd99729c19a1a486d748aefac6c2fe598b0bc172a495e17dd32b8a16aa49183d58cb077c7f5c5e1dcafa4 0 2 0xc0180137015004 1 8208 ∧
    K [595,16,242,600,260,450] (26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x9c7ca06174350a50eecf51cb4277941b7f4df0381713d1f7e9e53c211ce1a0230b9c62cb581d2a406c2b87900da903c609359ed3e4139d6943c09399bacaf80f087e22a9a9645ebdea4dc9ca9758b6fe8997d7d721d2df083e8990d07c6da4b8dad8bfe1911109e4dd99158d3b89eff15cafca28429613f0db916185b9faf750ed3eb31efd4ebde09977249cef21fec505d3167fe2ff988dbfd875055d9c665a 1 25 0x24000001a12e002104b7008412d802284b50083466402104b40085066002284b3008412c8021002f008412c402280270082065c02160020082465802160030085d2c00208195008bc01002081940085064c021400b00804648021b007008 0 0 ∧
    K [85,332,16,242,600,260,450] (595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x85e648faaf8ba9630e72faf96c92918a467627f047ae7be02f9de16921e35b1c06e78641c1d3b6c2db50cd737f9bdd85d3c8044934f629a5b657e2cd72d4092dcc0e7004ede070b9444ee3efbf0eae0ce23a682a3991b70eaf806f2b32a27a124d4312362c60335bfc670b45041475a4191f8d99d3fab96b018d7fdbb4a6ae350e8790fc69688bd20102113f16bdfeb3d570b34553b42fdf33b703e0ffd5dfb456205618e4d8557e7e6aa0a2fe456f6579bb56b4b 0 41 0x271a0004a133002904cb00a8867c028919e00a65328029419d00a5004c02994c900a6467002904c800a6412802994c700a41318029401100a641f4029401000a400ec029600200a6411c029400f00a50020029919b00a6531402994c400a6530c02994c200a5800c02994c100a6530002974bf00a652f802b14bd00a652f002af00400a652ec02994ba00a652e4029400b00a04668029b00700a 0 0 ∧
    K [332,16,242,600,260,450] (85 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 96 97 0x6cdab022cbbd9bdcd01f97bc4b7a7626ebf8c3a7612d0d0ce679361b6197401858f94be2d8c7553e8d583c83708402988cee25935e678a5fcf89aa412be58ff328cf6bfd895820e19902f8185ab6e9a2807004bbf292342114496080be4438d9dc24ea1426bd55d90f675f012c4586f144bba65ff8818fcc28279798c9f04cc2650f39b84cbf57ca22e04132ecd61d7748d00ea8fc6ec67904acd318fc69585f374221ac7520ea8f31c05158d0a90ecabf7f903cfe0a292560cdd276bee05052a19781921ee99c296f3a96e5d3368a9fe586bcc00548764f53d0d2c00f0c9434f50a2435cf0925ab8404ccd3772b6e6b8b06dcc0513fa1c0f73943d70b53e72a1d7e62a782b003fe6e9958a3ac58269aab8f5fb80d50600e38b50b071860f6783 0 18 0xb0000031401106050040181003b06058008181400f0605002018160030605d33c182f0040605002c181b0070608867c180919e06021338181419d0605004c18014cd060 7 0xa100c0a000f00400300000f09f00f09e00c014003 ∧
    K [521,16,242,600,260,450] (332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x42d1019aee62244d3a698787fb5ebc1e6d994b32a855521ca251739f5e0f5d77fea2774dc8990ac4b88a67f55980ca9bbfe63602b34d7462db636f80795b65912fed591e58a2ba9e0bec335db65e657ae89dec8d9a212b96b1849b44ca666eeb1287646ccf1a28cb1e93e 0 18 0xe1340005d00600250068009401200250044009401800250040009003b0025800800940140025003c009401c002500200096003002bc01000940130025002c009b007002 2 0xa30010a2001 ∧
    K [461,16,242,600,260,450] (521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 12 13 0x204cd3079aae5de3a84267bb538759ef8d13ff5d6daf98add9126f8699bdea4cfb71564164dbe5a7daa9f3f0357fa181ce8c26071f9330329ca7a405b37fdfcce41230ff0dd30e5a59e7a8ed2fa85d81bf1452f8db09103b2ab8f87cdaa34d93212737383d2a8e6859f2dc263d547375d7b264819e7c8b4bac300d8814463db2ae08a77442cbbb2cca69e306b447d6caf6417a83c6dfa74a9909a23aea1a48d919405685054f460064054a5f53813c15d577b50cd10cee3eaf729239b8eb2dfb8e463cb6152a1e2f6e83 0 19 0x2e1a10024134c03144d200c50048031401100c50060031401000c400ec032b4d100c58008031401400c5003c031401c00c50020031600300cbc010031401300c5002c031b00700c 0 0 ∧
    K [340,16,242,600,260,450] (461 :: 521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 9 10 0x9059d5d1b401f90a39bdc06da5956839549f251949cdb54ca9861ab21c158489f8a24b3af0d981da739d96f608ecd3f738f0e301c54f650b450a8b377abd484c80be5e5a66efd278c042b21762a069270b07c3803e870c4da95e74fa2319d9f27cbf0b18aab0ad53ab3cb94a36a75cbe9012188a552204ea17872153226abb40e27eb240621c74a485775887a0c10a226bf5b4fc61f4d775fb966107fb7b5fe2fd322 0 20 0x500000064000002500680254012009413580254011009500600254010009400ec025600200950050025400f009500700254008009413540256003009bc01002424d40095002c025b007009 1 0x3003 ∧
    K [701,16,242,600,260,450] (340 :: 461 :: 521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x7f8944db2548702e5a0f6d5da09b4411ce302e73b263773d731b18a7d335529ae51d47ad20b35c385982dc4de8f2977ffb6de62fdf74aa89a845a650a98a7241f0699e057868fca7b827c2007244e42e3494b71f72dce15f51ff4b67796adeca16b0596accb454b4f69a584bd3ed383ffc015cb04254a68ebdb78c6cc5f7a5fb94ad6443cb61009bbee9fc6f1a61a93dbe601a8abcc2bfb5fb48f6f6376b876024815886af547ca11e81b1c19b4f1819dfedf9201 0 26 0x74018018d1a500a5006802821a400a801ec029401200a09364029401100a50060029401000a400ec029600200a5005002824d800a5003c029401c00a5002002861a300a5800c02974d700a1829c02af00400a5004c029400b00a04688029b00700a 0 0 ∧
    K [464,614,16,242,600,260,450] (701 :: 340 :: 461 :: 521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x7c035efa9cff365b4430fdfc88e97180e689c229ab957daf9ac261169c4f3f92ed0899a3f6ea64822b219934d1e60a1806e3bb3124cfb6bcc98ff8bafe741449970090149f1d3c19f6c8241a97aec5f05ee4dab9b4137129dc8c17ee5b3bcc946748b5fb9398deaa83cd6204741ea5eaa5165ba2b97319c421b2ed9b1f2cf12b85d6b3eaf6c4886c64a06e00a25e99ea53 0 29 0xd4e90045006801104e8004a02c401284e7004402c001144e600450060012802f0044139401144e40045007001104e3004a138801104e1004a138001284df0044137801104dd0044137001160840044136c0109047004bc20c0108008004501e4011412a00405368011b0d1004 0 0) ∧
  (K [493,614,16,242,600,260,450] (464 :: 701 :: 340 :: 461 :: 521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 13 14 0xc704d29c11b191e0f37c029ecc6ab12747207580e172959153e9ace5b86ba3c3aae5e1555381b85c4a4446fd7ea684e29730351c2e5ae3905db312f557ee1331816eb3e02b9e4027fb01817150db1a02aa7d161161084d655bdc7248f048f4cfb9a912ff217380e775b9580ba04b8f799325b267cbe1b0a00da7744504e64293bb4fd56e0c0cba6946db166b5f33293caed8bb0f5896a7bc59ec5b146664a62b5f589c3f22f6283bfdfd290661135870a16ead88b361bff2b9a63d967a347d6f2f40d90f79d5ca511975de9 0 12 0xa008c03680b100d402c003500fa00da00bc03680b500d502d003540b300d58210036f08300d502c8035b07a00d 2 0xa50030a4003 ∧
    K [27,614,16,242,600,260,450] (493 :: 464 :: 701 :: 340 :: 461 :: 521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x19aee39dd6378c3f0be3b0d4f71bc210ad610a4a3084bb5ace3bae7b5842f1a5a71c4a369d2b9cceb3846f38c21aada91c52f094f178539ebc2539de8f8be398beb4ad697d6ed68c7178c67495232ac25684f5 0 34 0x6d3d4005401a001a008c00540fe001a02c400500b0001403e80054018001a00bc00680b50014d3d000540fd0016d3cc005401c001413c800540b4001413c400734f0001413bc00681a80016d3b8004e0fc001413b400681a7001503ec00501a60016d3b000540b3001cd3ac0056084001bc20c005b4ea001502c8005b07a001 2 0xa70010a6001 ∧
    K [614,16,242,600,260,450] (27 :: 493 :: 464 :: 701 :: 340 :: 461 :: 521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 8 9 0x1d040165dc9a7b6df32b885da5bc6fd64644ba143a96f1201abe65016c52190d4f5372d21e103b54d88cfe27a442b2550c340ee1c58c52fbb588c10a9a4648d9f9f284bfda19ac22f3d3086d3594f53e8d46f91550a7c079fe39ccb670a2b572eaf4ea3cb8a2fdda8a75c45e641f3dce595cbd25c46cecb9e5c0537881b075f08b4f0c342329bd298b5bd009367900277f18ec3a6767b43086db54e50a38e2046749473e1c7616198d2dfd8f450ade5a252f488936d9d0e2e 0 22 0xa06a0020e0fc0085006802281a7008a008c02140fe008a02c402100b0008403e802140fb00850060022802f008a02d402101a6008503f402140b3008500700216084008bc20c02140b4008502c8021b07a008 2 0x20a8002 ∧
    K [129,16,242,600,260,450] (614 :: 701 :: 340 :: 461 :: 521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 72 73 0x2f5ac76cbd6a6dc80800a74936b289efbaea203ddd2d26365a46412c2975840a7a89b4fc800c887ac9658a561e4fe07b97cbd5404efdf2b2b11ffe13290c784178e5c8815c9ea50eec3a11758ce72eeac4cbfe66057d83d91ab796cb90150336d09bc0e10a66010842052a998249db90b4192c699b6f27bf4b99f8b7c6d25f1f3316228a8d8a6044c0e73e112475c51aa6cc63d466aea476957641ed5c9b0a65657d411da2f0d4a3a821a086794655ac2fcbf596a46a9003c858063ff6355d6729cea73547db7c4a089b64279a040cb08ed1cbee8dac22ca63b7da352903008fd205046d1ef8e5e4e49edaf8ecafeb73e81cf7411591c9d422b90718 0 18 0xe83fc00dc000006500441214010048400ec12160020485003c12140080485800c122f0040485002c121b007048500681214012048500601214014048500701214013048 2 0x901701400c ∧
    K [28,16,242,600,260,450] (129 :: 614 :: 701 :: 340 :: 461 :: 521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 15 16 0xf0211095f47338f1f36242f164235441f1f07572f0f07265a451f046f72ef0fafe22f30f42f0f044f130f2f82042414120f261f0f143f5f01af5f1629128b422f5f0f029fbf212f8f12021e223f32122c232f46180d2d193d1b4f126d0f0f120d2d024d1f2f0faf95224f1f552f1204010d22211d0f1b043f629d14022fcf40f12f12463962acaf94125f1f1d2f152f7b741f4f220d1f1902011f573b333f911f320702bf32343f02320434333f2d121f4f22147f4f0f720b1f0f2d122f2f290f 0 17 0x121a1002f06a4009401100f5004003d003b00f5800803d400f00f5002003d600300f5d3d803ef00400f5006803d401200f5006003d401400f5007003d401300f 0 0 ∧
    K [16,242,600,260,450] (28 :: 129 :: 614 :: 701 :: 340 :: 461 :: 521 :: 332 :: 595 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 30 31 0x1e4f0fe63aa7b74678a02a9cba7e50253aa912d316df613a2ce7272e309f38965bd9d4ceedcb2bc27c6a26a47afc5b56bb2dc5357d18c3746db4c92bd72ff4f99f25e013fa960c5d1fb0a5785b359349c9c343c08e89f979aa6bb4b7a5896cc350034cf6d150964796061f0e237aff5b603db5f9103b7015068101878fe2f0a79e9c53cc28c8c89b35ab4237e721cdc0261066e6f1e34fa0dc638a368aae383c0c99956999b7d5668cf80e1f8fc94878866e62ea9247a71313fac8fd0ef964722dc4dd8ae01dca21875e79904a9f6429c6bf900509c540b21cd8d2a22c4851d3a1e 0 17 0x1c00000250044079401001e400ec079600201e5003c079400801e5800c07af00401e5002c079b00701e50068079401201e50060079401401e50070079401301e 3 0x300600e00501400d ∧
    K [116,18,242,600,260,450] (16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x180995946d4277452fa922beb1b6819c6f08b7b787583a8069b54fa3d375bd4ad8f43b0aace89edbaa80c9860b074f100cfe117de80ea2af0ddf70b2fd2f1b53ef6bf6da2bf7a007f31d00acdb5df872f926f5059c13a8af7ab270b9e152035 4 20 0x50044009401000258008009400f002500200096003002bc010009400b0026c01c00b34fc002500680094012002500600094014002cd3ec0094013002cd3e800b34f9002cd3e000b84f7002 0 0 ∧
    K [56,18,242,600,260,450] (116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0x84665c25c701f207ed8cbffa3f07c82437c462793d1edd3277bf795a1617b1c165bcad6bb0530f9597423ae01ffd4b84e63de30bc6e06d37bb499c0f24c21fd64bf341224fd093012b69560f56984377a822e4754e3879f94c9fa510f4ac76089c96fff5f6c0b3d787234d13f637ff108fdba3b0000ffb0bcc7adf706a351b6355673406c1d619f04af081cd 4 14 0x50044019401000658008019400f006500200196003006bc010019400b0066c01c019401a006500480194018006500500194013006 1 3 ∧
    K [13,18,242,600,260,450] (56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 60 61 0x163d9d740947d83b24193d8d0947007f84c486543b3dd7b75c73c78a9de12c50d9a9e8b5708590679f4a884234ddcc9112cf068530f19ba02f0d972ad5f284c4b113a4e1ea60d8e74cfd67050ea5ddddb02719bcfa4b1fd71db9dbedca1668e0a9faf144563af93efdce8b255ccb70e689d626f7b3ed6bfd1c4538632f22471330977d69452886553f02413b050af1a690c646f64803f88b700e47e3d0e31809505364229a88eaa4aa7dbf3a64da89e93198dfa7bf193c869645c1a9fe9b3cbf4351e0e85d3fc5810feac5761e171130b819e276fa18fc0b273193b2d3e26050721bb86609f2530b4ecc359253ab816ded43 0 32 0x74400015d04800474350012310001374018090d021013d4054072550503ca94100f1401103c500400f1403c03c580080f1400f03c500200f1600303c3540c0f2f00403c5002c0f1b00703c354080f1401a03c500480f0d50103c500600f1401403c354000f1401c03c5004c0f0d4ff03c953f80f014fd03c 3 0xa901803f00400000f ∧
    K [421,18,242,600,260,450] (13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 5 6 0x390c7f3e56c94fbeb16cefd3e01a23bb49602bb6a65cf38e9f61669b8a6b4a301c0a503e4952771904c63ba6301d7759d45400dd846b57054aea1613315bb5c551efb0578ddeef687c3538061ae71e034fa835e2d79c19b8f43a4ad3c257b52557444e79ee837249d51d1c8e6398ac83fc836574649df5ec8c99807c984f6ae0bf47a5c32b80fbf82ed9ca6b4 0 26 0x5143c015450e005500440154010005500f001560020055003c0154008005294340156003005bc010015400b0056c01c016650c0053542c015450a0059d42401545080055141c0154012005500600154014005500700154013005e94180179175005 1 0x3002 ∧
    K [697,18,242,600,260,450] (421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x470ce84e28236ecb36e918cf042e589d0a1a24c53712b30b51bc13fa898acad3d6d7f78c76cc1ab99b75e07074da7b970f6f770f012979da677691606cf38f2ff972b24f8b08b9a7a7c546a99faede947eaabe10bcff4ff10a04a46e9b0b15570e06e011595c35 4 9 0x140080025144400940120025800c00945100025004000af00400258008009b007002 0 0 ∧
    K [267,18,242,600,260,450] (697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 48 49 0x72e6e9377cf4d0c24ff27ad23001c524332871dc4620c6389d2bd79dfc9ded7faaeb06b38c4fd778900ba705fb2e3de591d0431db374fb40f27fe34f3038e19b57483a6f7e7a43b39fbd9ca8ce13d303dacbfeeb07b92c6966bbacc3b1e4db5c557dec924a4b59454ef6fb03016c939ba858fc069906e3ea1bcfc12daca6ee7d0e8efff7627a753d3167cbda9bf4afd677f5a584b86498fb3bc784d0f24822ebe933fd39abdfb16846f1193564090969ad351d6a08ee2cc7153b131c834a9c01def224dfa38176f23c33e1314250172fab4ed3145cde05c85d2c2203a0e3493fa06ac07e6c11f353e0d3 4 23 0x2c51700c7401800c6176002e9458039b515030500680c14012030500440c14018030500400c1b514030580080c140140305003c0c1401c030500200c1a5130305800c0c17512030bc0100c140130305002c0c1b007030 5 0xac0130ab00500300e0aa005009003) ∧
  (K [595,18,242,600,260,450] (267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x84a14cde3394b568ce71852169d6367c276a731c842128ca517d6b5dd211d4a35ac354b5716a533496a1394690952d1842909c7548d692c4a7fb72efa6aef8be39a43788c63284e36adadccd73a97a7a86a3 4 19 0x3451c0016d46c005b51a0019d464004d1990015006800541980012065c0056002001246580056003001494600048195001bc01000481940015064c005400b00104648005b007001 0 0 ∧
    K [521,18,242,600,260,450] (595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 9 10 0x5260624b1d54cb7db0ebe7bdbea789688f96204cfd77f3dfd12182ac828dd2d7e523199409fac1d7708c360476c3341be5da3fcac9283074c991d8fcc8df1f508bdc20eca9418a3ef99c8300fefcd541ddc4d5e8a105b6edd4d67103b312b4009f0ba832ea287103eb5291cac7675762302d0b79fcea87ed3a986433fceddf29bbfdcbaf5828f1712788dc53dcfa72bf15bb1761665919b0bb007121721115a382df73dea8244d2be7cd460393392b908f0a9d7c 0 16 0x50068025401200950044025401800950040025403c0095800802540140095003c025401c009500200256003009bc01002540130095002c025b007009 2 0x30010ad001 ∧
    K [458,18,242,600,260,450] (521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x2048f8c45aef0c59e2e9cbd43876fd5e610ccff73c33341b4288edd5798f6360909039ab353ece0ebed174f63e82f76643b5da53c2e5fe3dc9082afa0036e43e68e707c0344cf5443b7a474ac7db7c6b351343521db3c0fe90750ceb6a0b2dd1d0c6e64189af9cb6c883741bfd6479d285f223 0 23 0xe5290029d4a000aa52700235498008e5250025006800820080020949000a80420025148c00a8522002500480094521002500600094520002500f000960020025147c009401c0025800c009251e002bc010008151d002 0 0 ∧
    K [307,18,242,600,260,450] (458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0xcc5f19d6d285a30aca1096a3783eb0d6eb785eb0ad210c46b5ad775f4ab19c35bace32dee5185e338423294a7095310d767183e90a466f9720fb6b707c5f1cc5fa8c612bd259ad24fcd71194ab59ca3585ab 4 19 0x2a52c001a94ac005401a001a94a8005401200150044005401800150040005403c0015800800540140015003c005401c001500200056003001bc01000540130015002c005b007001 0 0 ∧
    K [212,170,18,242,600,260,450] (307 :: 458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0x437f74e1dbcf8e0a0e9aeed1d444c6cf822a6a54555ce2817c031d5f08430ec3f38f5c999f3ee19e568e1629d0c08e6fea02d9e6b473da6e8cfef74bd98c52aa052abe0104c0eccbdf867e822fb362e046060c8fb0b130b8c7cc84f162d636276748c97af29e5482fdc3d984d5aced7a216b9d9c24b37a2c86156c13c8ace29f0c76374544742a379f81bdfd5c853d71d599af155f36b2a4ce43dbdbc5d6c6ed9e4f330b192d1 0 15 0x1b537006354d80194535006514d00194533006580080194532006506a801945310065800c0192530006bc010019452f006054b8019452d006 1 0x9001 ∧
    K [701,170,18,242,600,260,450] (212 :: 307 :: 458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 5 6 0x287282f4c5e9d459c05618a34dd6b32bd16f31b1e39cea54f8a37d13dfff4cd04fa777ea55d54f0c9f0f4d2ce5f6baef3c730386d318c269e3ea3e3ad48cc4aad0783952197c8508c9d1ea072f8900c746815b647a9f169e0540b901e2763533333e931f14e49b3bcb8a3a290fa9c5801d6b0ebfdb950a0f72894f7f82e76e2007dd20242f32a0e7f919967805f9e93fb273fb776a43035d52b9b56f92b2d89 4 19 0x1600200550130015402e0055800c01571ab005bc010015253c0056c01c014d1a500508690015453b005514e80154539005514e0015404b005801ec01461a30051829c01411a2005 2 0x3f002003001 ∧
    K [146,320,170,18,242,600,260,450] (701 :: 212 :: 307 :: 458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x49f191f2ec9deecc1d97c9cad5b6823f435e9fd46beba68bd19cdf75054840d11984d033ae0c10a637460cf331d43e5206f77a0fca6baa03e473dd81ed508786daf1eaeb544698c36e4e21f844d36c3287850755d09c5372ca7c8443d083cffa773e150c09425251f39367ef846f39e3c853756280d67fab88147caeed27c03f04ec74d9157668cf9d8722628860b157f5771715dd4ceef4e0 0 4 0x580080116003004bc214012f004004 0 0 ∧
    K [435,320,170,18,242,600,260,450] (146 :: 701 :: 212 :: 307 :: 458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x9d62f8ceb6d46129423086234bce4f846f08be7396a1094a328427995215a4375a5697ac330dd715852b3a4a10ac6b4a5212d461085670dd233a4215ac699adad59c319cd6ef84f91cd639bca318c2709fa537da5f95e55c6690cca7 0 10 0xd1500007353f001614f80056002001c45b40056003001bc214006f004001b94f4006e007001 0 0 ∧
    K [92,320,170,18,242,600,260,450] (435 :: 146 :: 701 :: 212 :: 307 :: 458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x4eb995239d5a3684610fde727c3308be7394730852308c213a46b5ad21bad2b3acab0cc375c4733d4e15bce119ce1d9427685f1084e9086ed9e72708be1983e3a8573084334e42d08ce7a8e65584272a5a58ac3529663096610cce1 2 14 0xe55280079549001e55200079547001e55180056002001e551400795440015800c006f085001e550c006f004001e55080077541001 2 0xaf0010ae001 ∧
    K [368,320,170,18,242,600,260,450] (92 :: 435 :: 146 :: 701 :: 212 :: 307 :: 458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x11ee73e98e0b986b61344a9408f35db8f0f340e2573a9d645cee14aa0ac7895b34ba5b9cb5946e05e6755b8e65dfb8db8b277c43ce97eef2d557c58e152aa0345abe0351854e211208f68ae5946a6e8e90509f2560f613193a173879406669713a89e98296b10ecaef7c781b7d93574efac5ca3ff30ddaf557b9abf7c3558eadd1c9c59cffe 4 4 0x580080116003004bc214012f004004 0 0 ∧
    K [320,170,18,242,600,260,450] (368 :: 92 :: 435 :: 146 :: 701 :: 212 :: 307 :: 458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 14 15 0x2ce0f8e42c5a1bb9d2ebfa79bb20cf626a69c58aafccd937e8501de60ff89405f9be89f91874ee997b6dfe7c1ee654ee4a14c4e958c1cde25700d60ad65e2b4f85fa46726ffdc60eb040fedf9e7033bde2f259fc8e9e66196de6974572d45ef57671841fa36dc7a516aa460a947e555fe5149604759f1aaf4f09d18025c1940fd3cf79f0c19cf0e4b476e7455d0897c0053d2e0370f61049312dc3c196dae513236f52de1d75ddad043b3bd0ec97c46d91e023857c9d7e60d8f76fa9820983e5595b2e2 0 4 0x5800c03af08500ebc010039600200e 2 0x1c003003006 ∧
    K [170,18,242,600,260,450] (320 :: 701 :: 212 :: 307 :: 458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x3ea60534bf1b24b09ffa86e30e8a509b9c61b17e5629cfe0fe1c96945ef18d146e90b936ba8d6eb4c9fa26b49a0a2b211a1b362328d2052d3f995cbe715dcfb5abe52863e9a45eddb056a750dc8f237d19d23238e782d7117afc3596e6976817737a635a048dda5aef23a3333e264312756852860897905eaf976f52b1b2068e99a18b258 4 9 0x1404c004500b801160030045c6ac012f0040045012c01160020045002c011b007004 0 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g1 : (K [18,242,600,260,450] (170 :: 307 :: 458 :: 521 :: 595 :: 267 :: 697 :: 421 :: 13 :: 56 :: 116 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0x39dbac73d79df1c13452c30c955b7d8fc3ac4fdf4a30c328b1cf0e37d30d75ef5fb8d70ebbd72979873dd2c91d514d1472c60550c34893451c30ce58388e18b1ca5e63c74c0f97ceacebc3fa9b1d218b7a75454c70c92438c99d57ff2b368f2c9bcf18f0cf0d63c7 5 16 0x5004400d4010003500f000d60020035003c00d40080035800c00ef0040035002c00db0070035006800d40120035006000d40140035007000d4013003 2 0x16001003001 ∧
    K [85,6,242,600,260,450] (18 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x206c13d3c9028e684aa8eb0ad7215967558b63cc90ee623abb169fbaefff8c947e6ad988fd8d97bf951b9a6b30d6df4483292e3ce124c6c71a9a9bf26e8e88a1500dbcabcb404ef6bdc962a25df439b5da565bdc93a5a23f46db6da398c424beec577f267eb477e52716427b6aeeaf884fb1d2089941d3d1a8cd66eef84 5 69 0x1904a004643d001190a8004641f40119047004655dc0106576004195d40106574004655cc0106572004195c4013c570004655bc010656e004195b4010656c004195ac013c56a004195a401065680041959c01065660041959401195640041958c010656200450044011401000419584011403c004f158001160020041957c010655e0045003c011400800419574011919b0041957001160030045d56c010655a004bc010010655900419560011400b0046c01c01195570045006801065560041955401140120046555001140180041954c01065520045005001195510045007001065500041953c010654e0045004c010654d00464670010654c004f152c010119a004 0 0 ∧
    K [6,242,600,260,450] (85 :: 18 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0xcf5d31cb7c79c6d871d21821c399b7d503f0eb13fca30c30d35c4fd75d7bd71cbad22c91c30ebbd724d1dd147b8b28e0cb58604f2db0cb4ce18b0e50c5a452c78d32576edae52f1aeb93d2e96c745313f5865c724a0c51d329e5865d8fdb3d93d78c70cf14f0c584e0c3 5 16 0x5004400d4010003500f000d60020035003c00d40080035800c00ef0040035002c00db0070035006800d40120035006000d40140035007000d4013003 1 1 ∧
    K [242,600,260,450] (6 :: 18 :: 16 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x4760ab77aa2ffa406f1632aad030fbb0f953f4da61bb4090f47291d07adee49311d6e56544c3153676f366014e1559f968efdca496ff71e7656b997f033f7ef3c27435999157aaed3d520d9717089f5ccc6c8213a237ea8678892771a444df17 4 16 0x500440094010002500f000960020025003c00940080025800c00af0040025002c009b007002500680094012002500600094014002500700094013002 1 1 ∧
    K [56,600,260,450] (242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 7 8 0x39c5f2549f3648bce04fc3865614787084d5a98e63c970f5f1a778164920e1c1a716144879684baf5ebefaf18526047e88387af04baf2304793123d20f1e5cba2180c10f1e7060a0a3dc8f0e5dc84180c085a21f1b7243e193147c6151e9ccbc5f7c398f27d3e8fe24bd1447d3a71283d0718144c9061858c7a1c382222462d04c9f91260f52f2e9c51f1e67389021458b1e84094063478f 0 0 0 2 0xb0001000003 ∧
    K [619,600,260,450] (56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 31 32 0x3e132e2fc3f1a4080cff3f15105c4433f809b03f0f989023f171187edf0108c3e40ff87e7e1fafb7c861f0f9e5c2232087c3e084f93c7e1f10ffc8a5f1117c3e223f988989f0127c6e5f98875fe492f87c065f6fd7c3ebf532a87e5d2087cca1c1f8fca25f250fc5e1c018fc62ae070043c3f4100446010f87cb2c20088c0c131c98842611f87c45a12f9fc5cae171797e342f8fc44110f8904701008440a5f10d7cc1ef3f8045a66b5a471c5facc7d32421fa8442e670953722480c2862816208644066198c44069e91432031307c2a150200c7c3e1100c720822a843c461c9a878212e0048415030647e3f 0 1 0x6578001 0 0 ∧
    K [743,320,600,260,450] (619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 9 10 0x3438f59cd142a425f17d8f2a0e92e971d4e3dba230859cc0a1dc20c2a0eaa9e3e8eee247a913d782a26968c8a9d7895a7fc640fafd084bc1ad52359b278a2539675809ac98b24fbff13fe82eba804330ecfe935442fe4e5dd30e2d995625b5f8a307bc005dcff4f227f236ae7ed3c64fa1ad2bfdf3376166b50557620f343e7a2d812254365735533731907211e4f909b9add35971fe7b38a4d687603d750852b275b283f2d68a6e785218bf57b37f0 0 3 0x57b009015e80240579009 2 0xb20090b1007 ∧
    K [27,2,320,600,260,450] (743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0xeb61860c7b348d9fd2272b5cb09b61ae03bf7b1df8b8293030c59fb2c11b0b576b7b54397c96f3e536c9eec69374e6347a49764bacc379969330a7327b40bbf6a48bac51a04f249d4078df88c85e3e16fae3de554575eacc803a9bffd6a7e5a612035472e90fd07e466a3c2de662cd4cded64d5449693786894b0ac404754d69b21786518367b7ec01fdc7ff8ed129cf63c8a5dbbb0950a6611d8c197f90b17d11e2643a9832b94a73633f0a 1 28 0xcd64400730a50016c05402335900036c56001db58f00a6d638029b58d00ae163002b858b00ae162802b302b00ae1624029b58800a6d61c029b58600a6d614029b58400a6d60c029b58200a6d604029b58000ae15fc02b857e00ae15f402b302300ae15f002b802f00a 4 0x40020b40010140040b3001 ∧
    K [172,2,320,600,260,450] (27 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 28 29 0x54506e16c2cdcc296b02cb9a4220575521b23d88012674a64787c8a2f1099677a383ec1520e1216d457a3a30bceed7136b26f4acc0f1d60d65546d70a08db3263998ba1bab5eb6af6d76a96fbaca2e65a432e1380d0e7b975a5dc1fc9f77d4eaa843bd828b48b701b0e77abb4244c761303786a8fa6479bdba736a13b48bbf096faef2c68465cf5255db0987aab744378d8e88aca8b2f1c1c21f0e68c13ec28b12185ef7e3a54523b508c38cdbbb37854be966c5433ab684e486bfe263343076390048fb3bc3db 0 2 0x3800000b802f01c 6 0xd00800000e01700600e00601400a0b5002 ∧
    K [697,2,320,600,260,450] (172 :: 27 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x4eb0c6618e5ad28431084a189c9f0cc3569c22f8563285b5295215dd69abd613b6a15eca738463594212846f28e210efa127ce3794a5194676df2737e7afe5b3ce7617ccdf3b6332952528e2389cb119421 0 1 0x3802f001 0 0 ∧
    K [85,2,320,600,260,450] (697 :: 172 :: 27 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 26 27 0xd86b814845ce8f8cb6828897d8a9e94385abff0f4be2be574c8f6775486db966a13ad6247b87a0bb1a715d4b61b1c0de55ee7ceb5ddc6b31f8df8c7ea5a3219cf906a415411be8ebea2eab83967b120874011b8806088e18f5159d6e76f5efedabe466ec930e7231dcc715bb08711bd863c735856b6d7d13207f9bbd57570c8119daaa01927988d4d100472a5acab42c232defe1a8ad35fff2c6ae538de4bc52504797ebf21bdd8763908db0daaccf0d40c7746c03183e4bc6ab1dfe5ab48c0acd87b1d68c2fe8e3dafa1952a642ce7fa1e8adcbc7bdbcf0230ec41d6b03241927fe13baa7e8f1776e14b9558a 1 8 0x6468001741ac01a64128068259201ae00bc06990a801a641f4069904701a 0 0 ∧
    K [2,320,600,260,450] (85 :: 697 :: 172 :: 27 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 7 8 0x1ce2f31fd897489a786421430f0e697112c25b9f21fc3b91e1ccef3e780ef0e0538e0c3c38182453942ebd79a425d7a74a8a3af0e067df5e688a11e5448f3c0478f245cf871c04b8f34340820e3e7871c0589d237c3dd129cfcd2a242171c0478faca97c92e7cc7f2264be8fe63fa74e2507a2c1f30512bcd116cba79b6f4970f2efd78f36443179e243011e84f06123c387 0 1 0x3802f007 3 0xa00400d003000001) ∧
  (K [616,421,4,320,600,260,450] (2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 84 85 0xdbe69f9cc2beac62d7a61a6a8a1047c2edf37542f7a47239e7119062cbfe782c585d5edc4d61a8479ed30e2769bcd6b4e6ee0b62a8917a62aa2ddf972115f7425e4b5bbd132f786d559917ad560861c049b7e84d404148d17a740b64512ef4595f0e6328d73931a485a0cf7b71625fbcf28671947bd71d719b7d0961962158cc1ee8fbf952d8fe4849fc9172fa4c258df8c3d28c0640e1c81b32443d3c510580b0a7d275e3623e016e61b58f88ef4b185d8c7b3086c89707f1f8f8f11d1220efbcd1a7dc0725b0ff4d517927826aae26240e56a4b0643a4f8e33c1afc01e3b98889bcfeab1afd44e6a9061e49999be3bf10a497a561e8ca397121f5078a8dfa69697cd7f2f23ccb9ddf9a924d73c22b4daef982613a012ec1ca4ee59dd939a89ac32fe43149df270240c6c39c6b0a33e 0 8 0x3c0840aa705c01e8c6c4031100600ce86c0153a1af054e86b815041ad054 6 0xb600601c00c00000c01701500300c00e00c ∧
    K [421,4,320,600,260,450] (616 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 240 241 0x9c02659ba717f10b18d8a02efff6ce7fdf81ef8ca14a9f7581cb9731e7d62fd169c71e5a411cc41d9759a9b79bf76a7b380bf98cbc6d22d25f0ae479fe969babb66508571ab513ed70e84d02f3948321aa958d582ca68785de7782eee0b8dba994904048ef706eec5e921d833d235e48740b7059e02a6d74925fd2942e2634edd4b1092f9bf61d19563710233484b9a1a84a5f16880cb40b64124b85af83e7dbcec92cd80c8ead8925468f6b803cc48bf04d26d4a74685db526d95b4a76b3834326cada64fa21e3781a4a2b4fc3c49b46738289b2f92b8bbc973f2ecfc3b93c2e32d31981b1f2e745edf07db6a5f3e76750165df5d1528b8fee847a0863e05624e75dcefa2e765381cd1a00cf1acf768d63ceba1baf0f9fd2b690d2c6e50a2c1b85b33b93224d367eeda5223dbe697e0ea3cd6af23717b8016e8ef7b1809ca1f715ad553820945215eaf6fc27abb36902c6e81954d51dd4ce0120b920be3259e3d2 0 8 0x3c0841e2705c03e8c6c40e9d00600fe86c03c3a1af0f0e86b83c041ad0f0 4 0x1c00f00403e00e05901d041 ∧
    K [29,15,4,320,600,260,450] (421 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x4a119da59863b5cc30f9fe50bc6117ce70e42158ca117d6b5dd699846b48435bacaf78d2759c235d6611865f0dc69285af38d31de4e6fcf5fac5232abf71a4e34d4b528debaa4633ac7119429094e129ca1 3 24 0x756a8005d5a9001756a0005d5a700175698005d5a500175690005d5a300175688005d5a100175680005d59f00175678005d59d00175670005d59b00175668005d59900175660005d59700175658005d59500175650007a593001 0 0 ∧
    K [15,4,320,600,260,450] (29 :: 421 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 180 181 0x581fb9c283c7ed4990a70737f18a1f766923a6815917a615535c7bbde4df3d8bd932180976563c3c9dbf4138dff30f313980e78fc60412b4383d41abf4563ba2325cf8f2e3c9bfa8df18e0269910318ae0e1721d771f855a74264b85d24c16ff90781ee63d0691b5806d7ac1b00a74cad8cd9b3c71f5cae8992a03523fa198c12b87aa077608a4b77628082e4914305fa17af555ae4a35c9860bc053c729653c455ce51a8b4b47dc3a763304acc6c742d280049d8d72daa82d42e2da5d2e849cecf313bb9572522b8003b4eee1e4bd13509111ece95ef64a5ba2fa9c6846ebcbb7f7bc61152a9fbcac3056201d0bc9b22cace136403f3fdd7c9a63b3353ae7e4c97ab0f94a4f7a98b7bd48b37e52c666bb189884c122a92f00ad0598d541a36c4198ae02e9ee061957fa3122807d35 0 8 0x9c05407a70f302d9c12400e70a20049d6b005670a10163c40005275ab001 5 0xa00a00d00a0b904e0b80180b7015 ∧
    K [85,4,320,600,260,450] (15 :: 421 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0xb7898033b395292017280856f93546a25e21568991719ab8a1050ff63b8164149eba4be06397e55652f677b292362d8f82ce474fd6476ffecded9878b79d0eec06a61c85f8baea4a1295da71d69998777cc51c4822eab460543324bc6eae292cc472aa1b2beaf961a28baaad602b3d01d995b12c35209551c0c9c0414cdfcd8e2e8cf4b 0 12 0xd06b001045b2004116c401045b0004116bc01045ae0046412801190f4004116b401190a8004641f40119047004 0 0 ∧
    K [62,4,320,600,260,450] (85 :: 15 :: 421 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 180 181 0x57dc8f59f6bd13d4f102cf94dc452d9f544d461494abb44a0354437477fb9824cfacf0e0089325fd2336cf896efb6e8ce4318be946f5c5855e84ce8e599e58603e486a4cdfa3a682675c27cfa1c35267259309ed9f56e0223a1548b326726f845ebf9511f663a1d37d9cf3b4719cb6f2cbc71f1ec9e154b9ba0d4589429c48518bcc72ef219806766007ad4b8a1bfb86db80dfde17635214ce9f0999bfb7df994d979cdc79dc8b3cd3625f5ab42a97ce41d01e7eab8674182cca37869c076e61853cd77b7fe331b2c42c41a1bfafc81b1177e99b81bd49e71f584882b452a8d0b64e9ba14dd5719c4e0b18318fc4c975879d4d73526ccc478fb3a728d686e6521945c87e37d0d70c6831d237930f9a83c6273375f323288be34d45d79f35ed1c76236073817bd5c5b8b0587a7af2e4a13e33f9341843c85c9568ed8799030568bc3da560496f 0 0 0 1 58 ∧
    K [92,4,320,600,260,450] (62 :: 85 :: 15 :: 421 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 29 30 0x48e79d9f0331b7cbc5c150d248cc90dc8d11c652eb091f4413221e0c6ed57a3fda3d846c6d7929ff0e30b41117cc1692aad6631d48a78b97155b80c10f1d2eae7fdb33598da57b09b22a14e8b5d0dea1b41a3050e5062a9f9639419fea14190ba782ee3df81c4f456907f47097498d0d8d8573a023a28202428b828cb334ba67619e026e05a218eccd7a06bbae1995cd2bdea86245e92713099f4fc7cf2566291f1e62a3811e4c021d78b7225c9e816a76ca79051993bb21850de7af9848328c1df0a476efbd2646f8cb635ef810aa0600065ed18ee210941a641969fff8ceb67f872ef2d13882d1a56c37234ec723e16e5285b67c4faa8c 0 0 0 2 0x4008000008 ∧
    K [152,60,4,320,600,260,450] (92 :: 62 :: 85 :: 15 :: 421 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 14 15 0xfef0446f1c012ce0022f31a8c8160394371800fd31c8ec2c067290be312dc10a2f5a3e31ff1135f74fa2c67088d259d05627e22abbdbf45cb6c34922342cb4829a51e2ac0de2cf153f19011ef622fc0b39fd223445c61e886e5d81caa117af1ca5991e8d266a2e13c3ce6825784ea36fd5299ec1c9b6039c46c7a35b07b13b9ad997ba59c433d488835b893807b2ecf71402b94957fcfa7a26e97d037986e71f3bf670c5570f47cdd534ce7658ebd6836384bea2324dd4365f5d7278380fb2ab4be4a3790f0a79bd8c92b4e54b6214f689094c 0 8 0x96cc011b0a90036c5dc004213e00e084fc038214200e08504038214000e 2 0xd004000002 ∧
    K [146,60,4,320,600,260,450] (152 :: 92 :: 62 :: 85 :: 15 :: 421 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x19c6a75ce730c3e727c2f1845f39f61094a32845f5ad775a6617a421add651dc6338e2708d752b42317e215ac63284a91ac671a52718e7329cdf4a75fac4271953b194237ac672946af9465483e54a5ef094273946b48c25 0 4 0x656dc007a5b6001e96d4007a5b4001 0 0 ∧
    K [60,4,320,600,260,450] (146 :: 152 :: 92 :: 62 :: 85 :: 15 :: 421 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 120 121 0x5459601f5b172f81e7de1d4d3d0611e63bcfadf2d57a5f4a1078ab6ca18f6d5b4fc030a8335f1358b27e5b0c3ed550cd67cabd3116b49e0e10677194b09018486e4126ac568e752b9be418fca91594f13b80f619e35b7ae6a8bf53a14f3fb7626770c7dbe93cbe2d30b9e1fa271fe8f3d4333d06fd4b1ce586b0b4b378820735ac632fbdd94fcfd544aaa2c623b4731b08906343a8b1e2da0cf35d1e2641ac66c80ea8f41d8b9b77d8e3030625b9b60a23648d40411caa5df31ad4917ad39595ff07110ff9444a86e9f63f0e62ed74928afb0cb95ba7999c3a2f25572229328530b596901d02150ee162361ee8227f5578fdb4caaf18e5f4ac111ef7053c4c7da4d01293d75e1bcd4237a38f56d104f1c79defdf25aca7e75c65387b9469c0bc0fb1b88c307bc9af9bcd1554452115edea 0 0 0 3 0x401b00001b01d00b ∧
    K [4,320,600,260,450] (60 :: 92 :: 62 :: 85 :: 15 :: 421 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 360 361 0x104b17c9fc7cf77ba64d38993ed5417bc37d0bc1119a130157129498e4c2f337eb2a5240d0756d75ef07357f01397bb4190b03a664551aaa9d15713ffe3fd991c5e750d7f7b4624d44700b5c28045db34da2b9511917cfcbcb2e1ab6526f5f83ed402e085038320560ec3539e8d795efe416aa8226571e89c7cf4d06721d9c36350b3fdad4d8e2bccfae08aaca97069b8eccb596fcb14ccdbd58ee6e8c672280e51f6c23229440de03a7c5786de889f7115e84e5495aee0e6578c00e31adcb6028b94e70ba2d30ea58d9fb9abc5cd63c80911bea9c8427a66b337e24039f95c1b4c050297bd44814d345f73cea082cd0e53f36d7e072dd0efe32a28ecfdcb5c0da49927d45e14637abced57daaeb2a5463541eed747f80ddef0dc1c830891a6c6a1cc8d64e9c4bbb7fd6a6b6127691ac660ce5654bd830ca8854cce04ca25d5d79628326cc433ab5f162f23fb1492f3f69d3b8fdc85d6dab5b9ace4a245d59bc989b9b26a33e8a9fda14fa3d63d 0 3 0x37128011dd6e0013717a016 3 0xba07500008801d004 ∧
    K [1,320,600,260,450] (4 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1000 1001 0x10058be70888e2dddd00bdddaf615a06cc8c389c098139cf35d9f1394ce5a27e44476672c86624347ec7a43cec37dc75a5bfe2719fe2e8f1d6f2a7baa1f35a972b208778e4abf5ac748c519b3483099cce615372c313226cfc464243c8bff4b03a037e66e7ca5560ca3e081feaa5a345ab8a4ab762d30c2007488ad6b083820bc03e93d9562ba4760064cbe4fb89be57c4e332ec7d94e00f0f6bce98950cb230d1b22050103767c54086efe9bc85c5e185c11722b4da785851df440d54f5db698c3f7d46a6a4494cf55a2be4e2d6a8b1c2aaab26adf7bac26016a830e612478c6522bea216bcbf99981efc690cbce801dfe9081c1316e027ffe043a7c0a90fbad171f64d4d68da4b2d0fc0d0899ba45b273f1ef642090ef642f087520e3a774ef30010c82c35adf52f9ab0a43008f97ecf162564ce7257d278d446657ca7dc205d00b9dd312eb874536f58a8446668b66f72ff82bf6c8dd72bb7e9e9d2b4455ad27e755b0d34d78d1dbf8e1e6c9a1c1f576b6bef6c52dc7a2dccc7b9c3b6f9290e66fb4657f92e5f017cf85a82239d6f24c5b4efc6a859b3c713d31dfcc27cca46a1906c3e4ca365b398 0 12 0xb96e413f70f5119044b0163009907b9c1700b0112e057044ac2563052065a43401fdd02101a044bc13c112903d 8 0xa03e01c05c00d03d04003e0000dc00300f00e0dc01d0dc) ∧
  (K [320,600,260,450] (1 :: 4 :: 2 :: 743 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 5 6 0x107399c338a2aca3873b13a92087afbe7b02d26fd4057e8beeacee5a00c126d6067e4721a86f38072e2d92080a5feeb5e3115a9e1becb55d61852463ece546417814ebcfec353a8e965ec981fb7d966068bae81aa5c63003c9cfee61d0b77e773cc4272cea251a59be6ebbedd89ddbf3c00804567c383 6 0 0 1 2 ∧
    K [16,600,260,450] (320 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 96 97 0x52b351af7b816734eaf2181f38d07b1063c5cd5c63fa6b75f1253ec0ffd02bfd32b0bfad36bc11d114b685beff08525948f45faf648fe1a715085e2c2fa96b35780a68b864c1efcd697b3b7126ba920e73f758581271dbc7b2b9c1df32b5719448e51d9905c72ef98389ea84efa18f64cf8c533082871fa8ae1497a1cd20d2647d64befee38bd906506cf7ab1ea166377873222a2187ee52ede94180ea6891033f7d6d1541186c17e93af4925de7ae24c4694e4a44160083b21e655359920e3e2f999141d2282ddd9c4c0f4299cc055eda34f73c7fb04d0c44f7a9dd140bd6199b489b8385ab3d66a5b94cc241444bdf440952bf883604555d5238fcb557418b372385aa50148a15663383dd9b14 0 0 0 2 0x1601e014006 ∧
    K [315,600,260,450] (16 :: 320 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 32 33 0x144bc735c6bca9c13573999f646ec1f7afeb8563f4833d41487128a95290752e74973f60deb7c81391f1489d5df2e9f2084d0c8b08ae3125825198cdac35e798a7eed33d413e4e2a2e333725cfcd7c632caad72c70f08836e684a47ee87bb3693d466e891a0055a201b35775eb9f0e3eccd05342ad0bae82fdfd7d630b45e1d85eb436c936638fc8292cfdc1950cf88ec1c5a2b52fe88398b710688bed2bf80c327bbfed4df0b2ea5d632ba11a91bef8fae3d425ed6ed27e82b1c0519f7b5acf5eb725f81bc66e71d3be4ee209d03e217bc6184d38a14987bbcc278e7c821ec6ccac089957c893b9462ce1c39145b 0 4 0xb81a4029d5ba003a45c0082916f020 3 0x4000a01600b000003 ∧
    K [600,260,450] (315 :: 16 :: 320 :: 619 :: 56 :: 242 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 120 121 0x3862b0ae96a542d8555b087be915548c35e0b07fe8b05c439c0866c08eccf6bd0ef0dbb6a1b85d431742394dc11410714ca38902857d5405225b1e1b148bd7036fd75ff363d22dffff1305098a9044fc2ca4de822ac45746dfae793d21adc9cfb6c3eb43c9d4d41a04358b1d806cf9449f5b08099b5b31afa264ac3ba5afea91bb510644050c88212092297a041543847eb42b7b0a85229400f86677c5963eb943eb6c6e33e96379b3cf4929487b9cafd2b0f195cc133b57aba5fa06a485847a86e8dff33567f56dd223f50a2089e422fe6539d4c5c56bcf1d00b845a5e1ee0d5c235f714e10d890dee64e9904243c78e530abf0968c429f37f4388b53746a 0 0 0 1 45 ∧
    K [421,3,260,450] (600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 180 181 0x22326c8bfa9a2683ac85e5a4a54d02c085d3692447ef986b1126acc946ff11ce7d8dc345ff7bcf1b8d209c95307def16e843485fc76e1469fefe2ca53f9b0cc347ff3128a998dac997e03494b63549393b3a6f0b18d4ae605b35d340e473bc48f7c7a0bfd44569a3763f1da8c45fe67813aa145a77b7eece5a21ed832055f9caa61064021bb35f58db28a3090d6439e0301e9a9549a4fae61a2641920c103b7dfc002c2554162763118c4934a520c9662b3e118a4123648827286d7d971d933d6515122c235cfe3b1509033e147520282c6ab8f389439b78c06ae1d617895e5ce0d995c9b0bd0f414bffae133438677ea1ed165769904f79db78dd06149f8b80331d9de424ad687ee0db97881d09bdd89c3eabf2e403ff337d5b0e0fd7f1afe2df15a89a9d3511d038dcaec691231376c8502c33c9b6a9 0 1 0xf021022 4 0x10130bb00100302c028015 ∧
    K [3,260,450] (421 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x8f37d3fa9f602c4ae9a1b3a90a9035f72d7813c51bc6d5919a1055f0fa692fc0e45ad269f1f913544cc8a5fbbf7fb64b227fa1b1ab89fcb3d9955eafdc922c575886edc21b0c1a44036e491f2450ecd642d0179d83a8a082c1b0615a319f50f4 2 0 0 1 2 ∧
    K [157,18,260,450] (3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 240 241 0x1a26a851f6aeae13e504ca753dd9ea34c6316b8f9ed5990c016d2c62b84f35e59e0f72116615311dbdee406949ffe8bd59675846dff12f02fc2ab3171b692b0bfae9a9b0a20ba6e1b04e3fb599643b3f822e861f85515252c14e7858239f8c10c09de53cac3619ec5a9d553c505bcab05590ee95c1f79f9fb2b7221c085a07f547b414ec2aa917e5b6383fe303b18c2478b45c20a5e799e5cec37bc983a1412d45982288447fba50de1e7cbcfcf8fc3761850932aa62c4cebbc4f0bbc564113d4ff86a26d8c94a39e0ce3e8631eb5cb9c2360a75a06e1bd87591f5bf5da44c54ea136866e51152f8cd648b088017958dfe083062bb8fbe389b0263f87c1e591e7a6acb119748ae7c2b22c941b24b39dab799e48b45001bb28ea4741626e586dd638eb267593a0b756e5ba913a1bb91 0 3 0x65bd01cf16f003465bb05d 3 0xbd0420230180bc018 ∧
    K [27,308,18,260,450] (157 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 5 6 0x17fdd31d3670d7ae1d90f4eaf2ce486894e8f0f06109def3b3d6e2bb3af9ba0a272871d56ac9a304952013161cddc557f94e040354eac2434d26305cfdf2d78c6b5b437665468f9b0223b1b39e74c6c05fd747a92d4a880a64fb9b9572191a5977afc54bcf2e0999c200b1d44408496649cd291e9f60d5f773d922c65450895684d13a4df4baed0b98221a3e434a372740b6cc670aa31e7d29 0 13 0x1b015002945ec00bc0cc002b80040062028005cc52801731b2005cc35c0162057005881540162024005881e00162056005 3 0x10020000010be003 ∧
    K [308,18,260,450] (27 :: 157 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 360 361 0x30f6c284716faf13523232b5007f9e3c7dbfcbf3bf0396c9e60253201ee3e0609169c071333150849b067da12b6046c9cb3c0f79fe673bb9287a2d338d771b5e4f608d5b6ea398456a4b384817ca1bdb2e06a8b36b9ca5f28462d262f55f5ed81a260b45d4027d46126fedd72d385b42e547eca14af1562fa41a0e810a49a69bf0322ee3a3f10078c75cf6acaf3d7da768972dbe533373b41fd62e4a21a592bad83ffbe1a94c0bc3e2238bc448d19dfa049fd305ee5527ce2e685166b38fffb41559eb36ff9105e7cb2134d00b2e0a4e2da6d2fd86c0044bb63002c4aebd531932a159610f51db2da1f1a825bc73d5dbca5715bb95f41888d8f9cb13bf3f1b25a86a4431306b118aa351ad6685e668d090301abfe9694cba97c40dfdb838ebf1ad295ef2b9a8c945e04914adb5b320050be4af8d11215218580d78be1383274927fdf575e1bead8f46643b68d 0 11 0x3c0010070000006a50f903a1000400ee001006880a05a22057168881545a22024168881e05a22056168 6 0x70060040370000f00bf01300e05e00903b ∧
    K [15,18,260,450] (308 :: 157 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 7 8 0x3832624fb6262447f21e438428647c8fe63e1f727ace70e83f962ee3f8b3ebc47f165e7831358387e8384cfd28478e12447912f5c7ae2f106870e047341c3838f4cdc07953e578e023cb7d01fc26c1cdeb0131e5197a625ba74e9c8e94ebcb892e247040dfcbd0fe5e52e327c08f2e3aba71c5cb070e3c3973c0449f 0 1 0xf5be003 1 0x5001 ∧
    K [74,438,258,18,260,450] (15 :: 308 :: 157 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 11 12 0x168ef5d5b9ca3cad6e6af1ae21bf959b230c9dc15cd22b1311d33883def7129e5d55ea92d855a58f5f5337787f5bb025734d189ab171e1217fcdb1d6126e74d1b50ed616718e699ef0aeb3a8d1031c2425436bcfc44d3455488e2d896772beb14fd2bccd25007aafe4e38ef129f363bccdc3698cd24739eadafd655939d6365c05e1de3e247d822ef193f8ecfdf6fb48dd4508f1c46be0adea2d85f98d76cf312688ef 0 3 0x125c100b4970002ce5bf00b 3 0x40c10020c0004 ∧
    K [438,258,18,260,450] (74 :: 15 :: 308 :: 157 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 18 19 0x1be3ac1b4953fd735ca64200e673fda6465910767312ac643433f3285c9bc849036ce7cf0786447eb49c4e70bea8a20e09c27203bc1fdd16a1823ea2a02455cfed7f2c71c964c8a5fb613953c63bb393ac251c91d3145f6f6ba8b20886d31085b637c93870434520f92f82d10ec181bc0e935c366b8023c3db8a0702db77a0f2a5c204e8151a3666de2fff18e3fe846e83607dcf34110533df997b8b1e19b9b6db5a8771d9bed9de3aba7333074019bf548f50d209d6f9235dd51 0 1 0x1c000002 0 0) ∧
  (K [258,18,260,450] (438 :: 15 :: 308 :: 157 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 720 721 0xcd8cdfa5c7692a98cd5176946465ea3964747d05b143e832ce6890d30834d2db8deacda8a80a52c83cd5eb009ed8282c8ea9295b7d42e80c24561eff685968c3b0356485f6f4e018de2410080813fdf0be6350f1b07be184ab4a45d2b842644e366ed9328e742f1149aae524c56d6a983ed76642a7a770f2bc07daa3c2f4f54adc2efc19a8b4ce88436a6752a9cfa383754a627f8c6bb540402c90417a86be52caee8f3c58b0d748823a34338aa98933dcbc147ba3c937752b1335a427953d0b161ee915dc7845943589c8d6292dbde20ef7178d811a940e9d68731b5f9c8154210f45ddf75454bf4d54f755c4da0272cde5fec6ac1776cfdf8f03f8c60738481c69779af86857620ae397b67aa57fdaf0092962dc42645f389017252cf0a5c4a5d0a3ec6e7e0e2a88c9c94b222453c52d3ee1d781dcba36970635e80f48bdf7e31d8eecb150a98dc30e57b7baf0ffa3fd67c6d0282dd5855c3e98565ea8c184d8663092313c28f20 0 3 0x2e08f025380000c8000500a 1 0xc200d ∧
    K [29,18,260,450] (258 :: 15 :: 308 :: 157 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x301a387ccea0078bbbe1be7611536c60f9f524af5e2d711be854e756039a2cd3cff508a1b3e4b753e476c9789caf52b5f856fec62dfc2653d0719fa79fc5d295e37ca0f47c02cc6d5485d52b77aa1d8575702acc58f9d02ae62e2cceaa880be07b98509995705 2 1 0xe5c2002 1 1 ∧
    K [88,18,260,450] (29 :: 258 :: 15 :: 308 :: 157 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0xc96da24586396709a1e4fdcfe51edc81148fc508b73f14f5c4fc51419c2c830ca93f03d1471862475d124a1d62d36c32464461831d354303db9d1571c11e944204237306144624fa9195b38ba856cb1d3481a534cf1df14e4eb27fac8fc30c53cb4eb3ca2cf0c14ce04204f 0 1 0x105c3002 1 1 ∧
    K [18,260,450] (88 :: 29 :: 258 :: 15 :: 308 :: 157 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 96 97 0xa549327a7c7804253f0bf5c6e03b51d1741994f5bad59a5affa81bb45b94b9dbf2eb377bd40eacf5dbb10ef0598fa3a0a27efef4155ddb88d68accf672fa40411d79a25e90dcf95f7fb32220854ac836f39e5cbe75a290d6c04bbefd0d4d6bc5e33b10fcb7e18f11b23e2bac4b6fcc4cc8db32e457a1d3dcee5225d9514925f3319fcdefd583d44ecb098a857ae33c63be74567b00a420e1775271556bba4d067efe8f936f7e9bad16e83595f1bc51521ac87bcdc3970653a0e5ad903f8aabfe235ddf0cfe0b9f7bda36f77a6950af38b7529371f1101511073c529b344cdcc86e3704d70d9ec56d45efa33c7535b9a420bf2ef228785fc26b4d 0 3 0xe000002d971400a05c4002 4 0x100200000700300a0c3002 ∧
    K [614,260,450] (18 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 16 17 0x1091b93111c5fabccc0d97816b957944d1174b1c5eb3c2956d509fae926e3bec7144f5f0d2c8c820841e7cb9d80efe9248f2a69038c320fabe1628d9bd75257e20d5fee67b057826a7458cae349319e19eb53a41bb0af4952edc21af0b242ad84490d14af4c74dcf2a13d3e7e8d93f9216bd110c201109efe159592b1fb9bb4435544b0d8755fe5dd731ac8f308048194ec5478b04148d503d1b4315bee3ca310329882e2e0129c5e0de40102606bf6ad61f6490d2100a68bc53 0 14 0x383f004140fb010502cc0416084010bc20c04140b20106c1e804140fe010503f404140b40105172004145c7010517180414122010 1 0x11001 ∧
    K [306,260,450] (614 :: 18 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x5c34813c6bfc4d95ce774807f4e7959892db69f0f2e465fbe85e948d6189aa296d753b01806d08a91d8a58640a9d0e01ba39aba42e81b582cb948b8b43f47f2a335c1e1c0641dfca9c7c187009a528e082df735d151 0 25 0x260ef002803b800a00420028064000a018f00280578009904a002801f000a00ed0026029800a015d002803b000a015c0028056c00a00eb002803a800a00e90028056800a018d002803a000a007b0028056400a00e70028039800a00e5002 0 0 ∧
    K [27,260,450] (306 :: 614 :: 18 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 120 121 0x6e8ebaa621f5bddd5c4a551674351d1c00262845b4a84cd55283dc04b6339903f0624df6eca1f51a1082453be5bdada6be09f3102ad595fd2b3805647b74e97f195dc41155822dc88eeb80c4e7047ca7b89009e65a39a898f7e8bc3cb3c7f2d21778d7b1ddc0c3690960c9deb71bfe2f8de94788e29a81ab8607af5132b810363a83a749499b836f7f84f9697c86c20b3f9fd0eab94d100ac035438735d8ca582ae4e4569bb4d342e7c8fcf27daa16fbbf3748fe393824d390dc15eb9bbecea075c8b3e08e7c69047ebdfb84faa470d51e2514e335527967aea92664ac7ecac8bc0243086d14dac2a42b09391fa5ab93fded57f3c4e70dc47bcbb3ee16d1bebd755d1384df8e25131a5c33147399fcc3f63625f346523938f40b3b42000f32ceac 0 0 0 0 0 ∧
    K [260,450] (27 :: 306 :: 614 :: 18 :: 3 :: 600 :: 26 :: 269 :: 437 :: 179 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1000 1001 0x3436991d1d7a93f191e86472b768c7d9e3794b84a0ff9cab25aeb7da48a59fc6bcbc8bae8d519c1f1b8653a89d46305bdf2e7f355669bcac8f36a34d6de59cf448253011371bd9b8fdc654db8c306318b7f4acce2319f531e371e4811206f29702f8517a22db15af8d34eb10593517c5844227637f61e5ba38a99441215e076e2d2c487129b0437e56d85aa81c725ae6bc52aa02bd6e9f26a97b06b27e2c93812d0db5589e7d148044a94f3f6a9a5d5849a1be1d3c84dd821acd134d2e55da5a061b8414333d05fbf3d16faa6354ae9b4bbd221c33de0624fc2a5722dbc4ace77958011c87bb2b014dbcabd2566f57b26fd0c2ec6f4784a3ab5f9b6e8b518a53116ff3d7d720d71615000e9fdcc64ba541127a322c4ea8f3c9a19dbd58a2a6b572d5f6a652be7362bf203140808a940a4d5943a008b620ce063d77313c8aeaa431dcefb4c421a4d8f7b2ba37bd8a88 0 2 0x74018110800607d 4 0x2212400105c00a0cf00317d ∧
    K [29,23,19,450] (260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 96 97 0x3e8b1f18fdcba368484ebb81c7555fd61290f2b55882dee97a0096a5dc2fea4c2b94165338dc9e18d1ed2448007861122af1b47419258e982d2d8604bee2351be34bf3d1843540fb848bd96b5008dd27b0efa49b9c8c7ca588faf3bc2f71ca4b75ff01415818a3b49e4d91d72b7de1bc752db68e145cf0c8feac594d53acb3c2ff12f7f5eb038e740e0298516ef6dc74a6b6c26dd8871b55aafa836ecb461f8e0bb8f3540eba5d51747c95bf23756dbe8b0826fbc4f5d8ebd2e49449233cfba8e438d10f754ea18729ea63953184984ee0064ea2d9f1dc26b909c23ee76c7b5f5ebf688a765d1710d46bf92eae878bcbada53d591a7dbdb24042ebfbed63842179c43b6d2ce1067ee1cb3528a830e2d738dc9a6a036e 2 6 0x5d730008c1b30025572c02955ca0044406400955c9002 4 0x3601200002700b0120c402d ∧
    K [23,19,450] (29 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 18 19 0xa071026fae0eea44fdea095a39f15859e675ced8a3db161cc79e69e137441d7a5d6e9d16d683afa61b1bb6970c384f97b255da82db55c37d6b135ae167d3337ff61a340f95fadabf0bd859fcc107cd59c23cd03d95b9fa3a2ebca26d0a89237b8ad3fc3f7de67e52af81f6370ab66fa86654a55027382ed9b62386720cc97fe761c5d4fb6c53a55c53ca87cd606836c00c03de6002032974d4a02e357d9f68fe39db63e69bdf09eab08403c722031cce07281afd 0 0 0 3 0x41008001001011006 ∧
    K [303,19,450] (23 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 5 6 0xbb1c258b56fb90b9f915f2557d3738ce129a83047fc5caeda11a276539a470b1fb524aed3af9fc48e20c35260d84060cd6861daecff509836f190e7785bbb31ddc02df37a75f186260565b3f38d7a69011006ccacb3adc92953512f473c59f7fdd3e530b3d8b16be5d5952d9d007ca8f8e7c5de960ab5cdd7aad81 0 0 0 2 0x4001000001 ∧
    K [19,450] (303 :: 23 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 26 27 0xae20c19d12972a5d2832128c19db546e2eaa1f9a5708b031d6cbedff6b9a763c73c18aa1368a73de7cacaceca260de56f0202166b8dab5c5f5e91815b766887819821ecf35957fa16b25cc365d77e896c1bfded2bc3fe772ef128009c88dda2dd769b741a846a169f11777f95fcb55aa4db7e22eba0773a4565f4f9cfc4ace002217b7c872aeb9e74b0f9ed3e6d153e7d6cc37c66c8d4a7db5aa1a1ecfb0fb21c83483b77e06a5 0 0 0 5 0x410070c500300100f004002000007) ∧
  (K [10,154,122,15,450] (19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 16 17 0x57019bb159c5bdeeaf9de053be760e37a92c1a33c3f6fe54e808b3297ad5d587c5e17d5ba06a8313dcfce6531ef3799d3c1fb24ad84b3d6be633586a9d1b598f5a180c1280a1612e86b560b98ec3bcc6b3bc72efbe1fb41f5dce58775ff7b7daf9f5fa5bda73fca41acaf73baf91b1bbad9984c92716a39fac762e3e07fd254ebf4a54e32cb236b4d7f0c6235cafaeb2774c6abec646f8e046896c881f0f65c2d4b04b887ed5052 0 6 0x2973801465cd0052834c01790b7010e42d80439086010 3 0x1006007004005008 ∧
    K [323,154,122,15,450] (10 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x107ee9fcc279afa167da557d298a4a109e752ad7d28c9f58c2197cb1dace50862b1bce34c463ad4df4c46109430f95a137cad57edf2abed1966318d23084e97846d2bd212e6e9c94e7585a9 2 26 0xe579400795e4001e578c00675e2001e578400795e0001e577c00795de001e577400675dc001e576c00795da001e576400795d8001e575c00795d6001e575400795d4001e42dc00790b6001e421800795d3001e574800795d1001dd74000775cf001 0 0 ∧
    K [600,154,122,15,450] (323 :: 10 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0xd5f540932dcddbfaed59829891c9ad5d69f5baa0c7f410ab4c7fd5f6527d3801a99f369d593fcb9ae778b7e0cd8abb7b194a2a25a733ece1ae91da41f77a19676d348f3e6625f378374b9ef27eec387b26db925bef2793dd3d36f47dd530fe5a4 0 3 0x395e8002e579c00b95e6002 1 0xc6001 ∧
    K [655,154,122,15,450] (600 :: 323 :: 10 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0x30ce4be2550e64cb24f4d92698c338335f6d313f27f8932d7061acb4c35d39cb14f352a831c30cf0d0fcb2cd1a71410862c30cb2c658b4924c333cf4e0619d10514c91410c32e9ecb5c343f2d373f5c5d4d1cb4d6a5b8571dd04b0e104e2c34822c31e95c75537952d27cb1c71461cf0cb3462c7 0 2 0x9d7a400f9086003 3 0x10010c80020c7002 ∧
    K [154,122,15,450] (655 :: 600 :: 323 :: 10 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 144 145 0xa3a8a440399e7a877d1cc0b02eef49aa846928ed0f6b713768e0275008fe3f30b6f22cd9c786e1d5297d3d554908716411561eae234c5cb6c894641fbbe62c1e11b6b5f91982015139e4294cce025da15f497bf56b3af8e0febf1d3c44289898262585d629c89ec662a24782e0ab8236374f289c75b13c73b6f08836473944700ec281c3579fe508026f1b02ef8bc785f5324c5b75fb01afce88f547fd81532169be97c64f906d5cee66185f655622efe7e38347fee1e9f1ca430b4a18e2ff6ef782a5892e8b4e9c2fe6afb82f34731202829d22afc3a94b47063e67d58321c124994ce67a1120992fa77b63b76343f2219d5388afde6b8660b291fc066b56f40127c59cb0464a5b84bf2 2 4 0x357a805b90b7090e42d82439086090 3 0x70210050540c9004 ∧
    K [122,15,450] (154 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 60 61 0x1451047ec88f716000bf8c3ca8bd5cb37721b7f7e05fa0e1fc408a98eb9996dad82e7462c8e63e56c7b266840d9175a9bcdc68fd42f13c6e2418cf43bb28fcc3cc0147997ed9d56f91eea640a5e36a152882bd6df6df3f4cbe1ba64351f97ed7a60ca66e8a12af9102077a0e899cbe99c3bb34c91c183a235509a1d6a6740d75ade7f3e2765ff4f92851edbbcad2278110b9b509f1ea346c8bf8d3e99daae3e707e55c1385e93afedb8ef7e8929ad6ed04a5ec42e2f5a1c4dca578090d433c9b37916ce2031205acd400a0c280525a731 0 3 0x390b703ce42d80f3908603c 1 0x502f ∧
    K [304,15,450] (122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0xa68e8c6989c4c1cbd124ec71021849e174036ea668ca1ca670c416db2b15e11204541b0e0f92b02be5dd4a20e745f209c5ebb4d08382aca341c01ccc93fcbbc1e5cfa21dea6b9c7dcf290baa1e 2 0 0 1 0x5001 ∧
    K [483,625,71,29,15,450] (304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1 2 0x12a6f50abe709c3d19ea11ec2b29437c7ea1084675f421094ab0bc671866f3ac210fda90c3ef184e5093e94b7a1de3eb18474f852547ca51fdaafcfa9bc4e10ec2f2847b1ade35bc6969425884f10a4e5 2 66 0xd58b0007562b0013d8a8005d6290013d8a00075627001d5898004f6250013d890004f623001d5888004f6210013d880004f61f0013d878007561d0013d870004f61b0013d868004f619001d5860004f6170013d858004f6150013d850004f6130013d848004f611001d5840007560f0013d838007560d001d5830004f60b001d5828004f6090013d82000756070013d818004f6050013d810004f6030013d808004f601001d5800004f5ff0013d7f800755fd0013d7f0004f5fb001d57e8004f5f90013d7e0004f5f7001757d8004f5f50013d7d0004f5f30013d7c8004f5f1001d57c0004f5ef0013d7b800755ed001d57b000755eb001 0 0 ∧
    K [26,625,71,29,15,450] (483 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 5 6 0x81cccdd2c226f6f1770b67af9bb3bed2e478dc757eadb6714fee97abc4b5715b4623245bc64fb9c2011d0b6c90b2f19a43279d8a8ed35e29dd19fa2b556d38b75cb2fe8ba259d3ff9a33cf5575246d9141d0a41f02512767a6385c650d82183e24f9910e22b6281314cfca044667f150974fc1ec1f032614dfb9717ff200adf9bb24f277858418601b0b18f5302b 0 11 0x35637005698d80175635005d58d00175633005d58c80175631005d58c0017262f005d58b8017262d005 0 0 ∧
    K [625,71,29,15,450] (26 :: 483 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0xe1cfe336bf93208bf35b1bc1ab9b1e4c4070483c27438e33ca089a1fadcd2df76f63d1e02099cd082fbf2d316e7f6e539b332695bfc627a243c8320df227b7db67d1da06c536d25cb662addf4c56566d787eb43f3c12fc7676ee5527cd5b8d1d6f0dcbe10e81b2a59c5e5666b1a6694de 2 0 0 3 0x130010ca001003004 ∧
    K [310,17,71,29,15,450] (625 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0xd774168154583d3da1562ea6cd9e733f63f79f14f8fb5d713f1462951f60c3e653c924a2712d32dd1831830cf1cd1c76426d11816568c3b554c60d519304d13ecc6bdd1c594154308103eaca6d11556cd0550cd2531d224158384b1d15811872494431cfbd16c72c3bc30c618604b0c30c3442181181 1 9 0x2902b003a408c00cf63e0033d8f400cf63c003a58ec00cf63a0033d8e400cf638003 2 0x6001001001 ∧
    K [26,17,71,29,15,450] (310 :: 625 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 240 241 0xb835cea77019ca198ca29c3df821cd630093f59cc863a581b595f3fc34fdc73bea07751f3d52d2a4d6999f4a5df51f962f8d59a2d14f29311d4c2f4b413aec12fa21723537942df7563f8c9fd920709b3a0ec828f309265268b91496f3914560d35919093e8d538f0654154f8bbc83e3b5944d75206110fcc579d5628737e615e25799aac99c1ad7e7323dc7e05c1e98b9c7d10dde5fa39e93c0dc8010f2681ca8707fa8c8f4e2794d89353bfee995c36859b97474e00441e5c8979fa9892077d18b5c8c3d4554949e7e073be640490307ab7d32b23b81cd44eee103867772b0257174ec20098f61a08e7470be83c795ae50a9601908f7062ecaa86b956c5a428cdcd3da1a7b61e070d87770e4b66de012329e384136eabd2bda0d01e77ae17232ab7314cf92450e93d0726be2d3011af9abc5f17c52012b3fc6f9b0da408a0abca1eb0cc288d605b4bab121ccf75008d302d0af03b3bbfbe4d6a33c3a8 1 14 0x3d9303c0f64b0f03d9283c0f6490f03d9203c0f6470f0d59183c0f6450f03d9103c0f6430f03d9083c0f6410f03d9003c0f63f0f0 3 0x1002a0cc0090cb018) ∧
  (K [17,71,29,15,450] (26 :: 310 :: 625 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0xd5f94f3f36bddb73fe3d5dd2cb7c63db2a53d75c4fcfac9ac30c0faf1415ff2d32db24358f5d34db6ee1e34b6f93ce76d773f19189113dacb1534fb0a70ce7c74ebbc7ad3bc7fc715f1c70c3bc34c73c30c36c72c7 0 0 0 4 0x600300500100e002029001 ∧
    K [174,71,29,15,450] (17 :: 625 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x8585d9bf9a1cae9102b5d027f2752b5668cb2a42eb41eaa45e43ae9bfbf6f5e65c93799add2f1f0a90d0f2d6203818776c2e2e8ab325e82f4b54eeed877298dff9bd257604c348e831bf745efe0ed04a6f6a95c4596d5d5686f3f1398a69a1438cccffba9146c35c75c0fe3b7a4a943b63ceab0883d3889a2 2 6 0x60298011864e004600b801181aa00461934011816b004 0 0 ∧
    K [71,29,15,450] (174 :: 17 :: 625 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 10 11 0x21c1a8936b5a07e06abe4b8cb2b7fabb4553b7f8a7f63eb5194b14bbd58f920b1fcff1b13925d702677e6ac3b4111e90ece8f22a28c086d917cc92df78fa531df3172f5a59926e5ccd54b3725e05cf90d5b4ae705e73f468e92143606331e96f1f1bac6087beae67d1b7841e55d800beb21bab7edb24c9b73d7c05ffcf40090e9d1029e15a088580bbff21c76b02f93cddf40733172402dd6d59138d5 0 0 0 2 0xcd006005003 ∧
    K [329,29,15,450] (71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x36e06ff126b9fdee2577e1ee37f370817d8eaa58e487425af33ca8dde53f8343611ef31dc220123c4fa3322ef1887364cf227685f8ef8a95ba91d454e4feed35a236d68668b3bc109024b5842f38e0e30ecf2f5b75326be672cb433dde 2 0 0 1 0x5001 ∧
    K [154,168,29,15,450] (329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x1e7a40532aa991295b565fd000a48a0f09a228e77356bfd321b1e0ebb766a41082f7d84170cf423bc263cd177a7d5034df5bd6211e976733e7fe8b010bc36384976da47b2ecf27cccb3f5f3228210ba93ed6f21bebd058eee 2 21 0x356610023d980008f65f0023d978008f65d0023d970008f65b002d5968009d02b0027408c008f6590023d960008f65700275958008f6550023d950008f6530023d948008f6510023d940008f64f002 1 0xce001 ∧
    K [168,29,15,450] (154 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 48 49 0x3432d3e97e310c9220a13cf84a1b97ce05f4aa7fe4c61c870da829611df7b15cf65c1f4f24cb2e43fdf6a7ecaf14f2f2797b9fe67379194c4b2d1cd847bceff0cf1c9279ddfc51040451d79c80a114ba8a6bea0119e6177d05e3763ee4bebbd7e35729993d6acfa1bfb351167715d475e2537200e3beeec4b5f789fc851ea946e496fa046b0bc5b70eb8a6dab8efe2b8358b38e5f0e0e9c36c1bbb53a19d5946d7a9a1c499254ace0d27f3ce30ab89bdf0891c72f6dba8f59ea00d8db96719f414f50140d18e5140771d113547a92 2 0 0 3 0xcf00400502100b00c ∧
    K [6,269,29,15,450] (168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 27 28 0x16b10baf49b3aba561b03a2b3239f4946dbbf2ed0539afb1002320ae9662e4dd87cda18301521f5951c5c42f87eb3a3dd5273b05dc39e672913ff348601991898eef870df5f70afea7237eaf2670838dff4b4cd3401b318ce2e30da3214a61f2a991d1d936374de78f851f8d1ea6929eeb19a4cc5c5fc545a99b79671a35f8de7d8a68b55381b91bedb96f498a52ced5528ecbd113446a4346919bc60b7829106eabaa8d980d4fbc95f83ec248b298c80bc08e29b4618cf948f220687be7cf82a44f06ca93a5891061a95 0 20 0x759d406dd67401b759cc06dd67201b759c406dd67001b759bc06dd66e01b759b406dd66c01b759ac06dd66a01b759a406dd66801b7599c06dd66601b7599406dd66401b7598c06dd66201b 8 0xd30040d20090d10060d000401b01100500402900400b002 ∧
    K [87,269,29,15,450] (6 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 9 10 0x13effcba14676e840ed5c4ab43b357598bbe20784a918fb298ab85411bdb1e5cdbca51bc3c55f7305f95dca1c2273e07c58883a60c8ef6d3fd73f97203c6e6b5274aa36f97a7a2198c7d040e8411c2a4ca5ff36fe8539f69bd974bbbd8820db9ee22941cdd3a1bf807df30e29c38f9e3393b887309932435cfb7c9b 1 3 0x1a678004759dc025d676009 2 0x5005042002 ∧
    K [317,269,29,15,450] (87 :: 6 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 11 12 0x4d2dc46a8771b08bc40616ce9ba8881da767a72c7a7b19a52964fe27f75583499c228f043c264125c34ba548681ab653552061f5b42de9fe2d65fd816fdeab481d91683c2e4917578320fcb06c7676b25a85264e262e12df8768c75490658919b842af1a34bb5c009bba2426579621ddd1f9696ab678fa8ec1b0f0831ac3124ce3e80ade42008806abcd665a29e16a6b3703454b74ebf994681fbd1ec22bc1820c4c88b25dd832d3f46ac45863c9e0bfe3 1 5 0x2b07800bac15c02eb02800bac15802eb05500b 2 0xd4003005002 ∧
    K [269,29,15,450] (317 :: 87 :: 6 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 180 181 0x3e74b41063f26249b2b6bf5189bbafb2ef2fa0abb7348a4c2e3e4d7beb318a956e9bb14592184fc36fa4fae4344e677270dc31618411bc46ae97112bd9d1a7132e39c8dc53d096a4e84c59101fc58408df6ca735944894d5ccb2ab919983b1f8aae23235c2a07732508addc3782c014f7dcab40301e5256e462bedc5cdbc3caa067e2cd47d54d146a2bb876fe09dffb8ffaeb87c17ab03688c8bef9ad103e27710e1b582c483cb4f6be70ce725521cc997cedaa25b0a2196d629e7eb1dfbc80b89c404e92d33156fdd6a05ef6d84c832e0c9ce86cc2f41907c3bd7aebd3f7198a051d87d00f1d1e6a1b962ffd9bff388cb6afc11f2b295d30a69e6e90e331cea8a32e 1 0 0 9 0xd901303d0180d80070d70130d601001a02100505a00b0460d500a ∧
    K [159,435,29,15,450] (269 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x204d4f1ca4d67d02fd569630fa8c1a806ba56334df87a2048cec2308d4a28f66931d74d2f3b13a08996fbae253be441d62dd365acbcd14155d7eed3f9aac8757c3475100463a2c7ded95d889680f80ad3f8 2 0 0 2 0x600201e001 ∧
    K [12,435,29,15,450] (159 :: 269 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 4 5 0x643d4b7f24df0ce1af99fc84f476f2f6909b2a6eef41b7506dba3ef5d7310480bbf8e764d21fb3b4f8acb3c5ee0aa3fb7d11203d50b05dd0a0fc9dbb3d42cd3ea98127eb860244222a0c82464f30a54e87b4003a078a7462f037d9e041d4d7f59bea3dde 2 1 0x1a051002 2 0x6004039003) ∧
  (K [24,421,449,435,29,15,450] (12 :: 159 :: 269 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 28 29 0x1fe9cd51d158bda77dabf08c957eaaea90df0433e3d94caae5872c7aa24fce19b8af263298b244727df68e233ad5bf2a16c151c978a8608147ec91c011a145d4e21b8fccde35f23340dc7754a1422e7f179bdfc3727f0adf81b9f45c8b0c7151cbd0e8aee789944619b8ad236c3aee1a39832c70dd16eda8b948ecae92539f1cdeefddfde23fe97793f02548e7de0881fd462e1681a523e47412a82a1fbb5b959c9222b453628c6ae1e94a00f295cc77973d7fe8c377e3e356ada5b7c59c9726958666b65b837f537cf08b24734df4bd79b1f75b349f125037ccb2750e3088dd4c936aa9e8cde1837d9 0 9 0x3068101c3da00073067f01cc19f8073067d01c3d9f0070f67b01cc19e8073067901c 4 0xdc0020db00a01e0100da005 ∧
    K [421,449,435,29,15,450] (24 :: 12 :: 159 :: 269 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 17 18 0x5c14bad82ed66a91e1696e716ce441920efaad88f7c660c7b8dbf969c4e4f23ca0afceda62248a406df4f0947eefaf65d1fd21d3f02073d91d1e7786c067d4201728ad47f2bb353ba4efd6060202af7adc7f795af5e12e59b89d484f9c21a332ae5e07d067a8b64e7411e9accde2271eebf9f4225d049ce5a11589fdd666ef726f5dfbb166154e3014b065e4ad7fa9123d55b3eb8d3ffa4c9fbc6b6a8313bc620ca6d8d6d5ac60ceaccbee1f322b546d3047ff193e6f7b9 0 0 0 8 0x600f0e10050e00010df00101e0070280070de0030dd002 ∧
    K [449,435,29,15,450] (421 :: 12 :: 159 :: 269 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 180 181 0x57c42d2df73947ebccfe7da6bb85614cb99e27c6b08bc26ba96af3ae1a9466dbb78ab3ecacdeb441ead52de08ec72c151f145ff7d616958e8c3fc09ae6e2f996f0306bcc80b1be314c310dc3d0cc2b40aae5c142e1628e8a4c86277853d052490a8a53361bb117c88d8d07854c6a91b87ad7742fe267fc8d9c0029058b0c3c5c8e36fc4d23bbd68f04f5f4c88e628fa4893451e4a16de5e267cf24b28f769ffdcc2bdb3a0a99235937953280f65c1db8a41f5b4ee7834bf4cb5d1e74f702540d2a61c212ac84b3ca0ef3391e6a4a807d222a8999fe3e2d0350d11f7d4df9d2a2d279888da680f3d084b3bd0e74f5b3949827955369580065d51133e6ae6aaaf2728f7648a971edafcc1778e698fa3ce0a2683f707a47dcc8b77d4a3d9818214b8a1faf3942dea7863212cb2027f709e9c54c7ee70e77edebd696591df803d188031526e4d8f4a3c44e65fe9073ae865284aee22a293a070e6c58b33d2f 2 2 0x180181808006005 10 0xe80150060850010060e70010e60050e50100e40020e300101e0850e2005 ∧
    K [435,29,15,450] (449 :: 12 :: 159 :: 269 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0xd6b504ea6e71909c38157f5a45ea5aa04371bffcc53605263b27e7e67815e9720ab14463a10120ec3fd7c86fe0b7bf6f80fd02ceda9c359d49b2c0c1b420547d6ef67005f54f990b696352e1df9c47eefd78cac46c7ed0aabb6b17e9d26ee92a683654c99fcd7601df70b59280499dbf99ef4a6a1d6706a88842b86d5bde347d 2 0 0 2 0x6003001001 ∧
    K [2,29,15,450] (435 :: 269 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 84 85 0x233ba858b6dbab871d0e0c2c7092260bb2256e9a755d160257961800e8b67d5ad036f52d3ef7355764d34d5cb99358f637a5097a3e5ae3995772628bf391eb149543c9291ff0933506d3598c7a75a59f672cf3b3e55763663364a8149f837c9efeadabf61df667ac6ae1286024ca1d6c74d62354c9e89911d0ac13c646378c0503324e3ec7545a917a348115aaf8cdbc1f792821ddfd1c786c4a62966b54099f1317ff2025921cbb5c707995878efd84f32cf2897ceed4ce929249522abeee9692193cbd5d1f47eae9b64de9a5f622d8ca52871f3b855db5677b294e5036a9d95e7cee5ee432fe8457fcc030eb2c278052224e57a1610ba47cbcb145ca584a6ffe069018ab31be52a3993f0364c94 1 4 0x1801804e50990012001803dd682054 3 0xe900800503900b013 ∧
    K [29,15,450] (2 :: 435 :: 269 :: 168 :: 329 :: 71 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0x32521d9219e983fae3e09180c72dfbb302895be12bc62bfcd815c2deecea398d76a53a771562734f079afc09c9ca5221c726dcce578fc28a58897ccc3679734ff7d00d8a448c19a1b20239b2d966f93e64643a17bc369755925ad9e63e7a20b5843a4e332f1efe0c976bb5cb4beacdc60ba9331 4 0 0 2 0x6004001001 ∧
    K [565,18,15,450] (29 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0xfd17888caa7ab871f5a67827a870c68316eeaeffec1e583a6f59ea3b3c4002e3ed9f0d2948d491aa284037534e10e26c887a022ef01da1a8c2ac537972ec535e620a3047f3f32dea858fbdfb2f67bee1f72c58101a85 0 7 0x3a68900201a20009368700251a1800806850024da1000ad683002 0 0 ∧
    K [499,18,15,450] (565 :: 29 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 7 8 0x1c39af648102564c39af49c21215abb87361c87fe43f5034f4cbbf5e10f87d47d7a70e9f3af06553ad4a54387c1fca010204bcc069cb8d2e5c6d72e3c92f469d513125c95251f3e421e6847d0e6e39a0e43f80ff36d52242938a22b4faac22938f2e08d420a2d2a72e4529226c979721ec1025e5c6921ab5202040410f2e1c78714101921e3410a 0 0 0 1 3 ∧
    K [430,22,18,15,450] (499 :: 565 :: 29 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 6 7 0x325c54cf48856606dd649cd42862b7a1146369fc3dc95339599e8fa9d8d9b5a2d3e6bffb1fc566b0ca48bef1e2e8d461fca0b3bfa08b80fa61032d84d02bedb4fad4ec91696a3c6367d63cb7eb6a878e44d6688c5f8b79ea1dd3ce0459bc01c4e5201ccdf97f5c5fea24d913e95395d0ab532f62a3c35380596199d1 0 4 0x3c054018f68c0063da2c018f68a006 1 4097 ∧
    K [22,18,15,450] (430 :: 499 :: 565 :: 29 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 180 181 0x7cb3ff909b054b9335fb4084ca04ae5d6b02bada58a5f82fd6539d915bbb360c8bc5dab1fa9a39bda62207279a7a83191a98f8f84f77803d652221d6cf5b218a2349cbb230199c08f578a535ca35f97a47fd7e6058c7c277588b6949c9051e3c0501c4c21aa9028132ddb28e622f17eba77652df6e3002236b5b19f6a7b5359d975f78e1400a6317322dc1b0b30c290def9585e97460f3db3098bde2ecb1e04d0f11f9821b80c732296b808d7b018072e740f48a5096c5b8d5b0b388e83b40b6fb921cf3c71ff76972c9277d51b429d7e79b7076cda537bf27bc3c86d29be21451227820c305ea009f65023835fa4d2995ec62c4f772dae0682f78d3dc1e906b20666ed2090f7c954868b4d0ad501b94b62647e44d2f28fac668ac97e7b5c650f61c5ffe9e71fedb6c73b912440 0 4 0xa8168022a0d200918330020f040017 8 0xed00200107500700d0ec01300503f0eb00601f02a0ea009 ∧
    K [18,15,450] (22 :: 499 :: 565 :: 29 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 360 361 0x49f97672bfedb4275984792bdff65bdaafe9ae6fa450fbde5460084551c3cfd1ce473134af03b5882615aa049803314ed0f4ca2e01c99687b50fecfa6f27028c05828f464ddf99d8a2131d8c117c38d354c50fe06cc975ec8fc17d0601ab5c83d76e901b529f14e08f518cec44182273d8dad09aa021734aa41895e73a82777441c21c6682f6c8c64ea6cb20f23bd5d3fc174c4fb3f33261afa158b6a3b960e0177844113154b21b526c41057edb48e5a133afbf9fadd1bab5085a654168c54fd2e7cc61f492cedb831e74b94b818887dd43e960b33704fcd80260d8e32e65040ec417ca81f294dcd079b4c7ebfaab121d234773755d4b65d36e1d08f01bea001a7e24abf56fedfe99c3eed91f53abc8be9ca3d084170296a1dad47085aa840cd8e3e87df8677f340 0 4 0xa8168032a0d200c3c33c032a04100c 6 0x700c0430300ee0030050fe01f03100b061 ∧
    K [442,24,15,450] (18 :: 29 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 25 26 0x119394ecb60e7d2a6319015f6aa50e3de6665bb4f0267a28d8cbb74fb429be4df8cd11339f3c48f742cc81927bceae28b41b7989497d1e3abe04a89134e5a1950f5fbd1012fb6336f1fefb85d95377bf1272a3c2032033c8c753185503a79be5a70241cb437e467ecb0b7fae17e01965a28a8ca54eb3dfb7f37e603efad850d5e17926231ce718273f6b3ff11f57419d71dc37fdcd62eacd0be6f6374e9112100c512e037c3a2dbabd7bbd0c8fb7785a4f8279d7fa94e8c3bb31b9f221a6f68f55b2c720b38b0f 0 3 0x300a90029c0540081127002 5 0x600200700901300100501201f002) ∧
  (K [24,15,450] (442 :: 18 :: 29 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 48 49 0x4a965411635b10108f3f6f7c9e9cfda56dc8368a43442ee7740c3d54921e77b4ff22471214d131b1caa61d7ab45fc0e3ca96547ff84ae15f0b5b88736a6a9061f38a09601db3569f8f3a4b18e24cd01087ff4303e3ea08c458b764be963b764cd36163210492d49861a7cadb54b3f5bb7eac4f65e94956a00d4bdf793b6126be6f7abbb82de2a5454c079743e4146e8698d108c85bf815749aa5366f44aa49fae57ae5dc6d7e30115973b243c706158be01b6b6d403c18a7fbd7beb7e3a2aa04eeb2ef00b2b381b0a78d82c86e1ba9ce58f6788f29cd16ed48ca7eb0e942c1f75a91e96f8d0674913621dd6d2b259c0437e359d2dbed94b51 0 0 0 7 0x1000100601b00100201b00100501801f00100b012 ∧
    K [421,15,450] (24 :: 18 :: 29 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 60 61 0xf25e1698216767440afff72c101668e4048122e9032954c549034058ff7cd51b558355b37eb15c7e2cc4759080216d39f3cd0ae7af098c735f3262bc7df9a153aefbc740903cc6aa912bee96efb7125916b0473d27dc089040100319100bb39d3375dc91a44dd26b125f47b4e6dfcdf0a1a028a13f4ee87770d6117516c0e8aedf7aa3ff1b60c7d86d1677dee3560ca5c70e76f8cd123750e94736f7ea10fb7d1b5aebe4733ca4827df98688cf66741064a18b1f48bb0c86d1b45ac4ac9e70ccf125984b39f38464fe3acede846d974a6f0498d4e551f51b57c640b861c52b5122df561aca1f733216152940414c1b70266015aa5c47f6f8f07e7c3 0 0 0 7 0x60390f000201b00800501004200b0280230ef001 ∧
    K [15,450] (421 :: 24 :: 18 :: 29 :: 304 :: 122 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 1000 1001 0x16059e99e4d9f1f933bf433d1b188df93c6a2090b4a4f4326884d210b747bb19aff738ac62900b380307439b242a1f36b80a3143de81394a8ff4ac4694813941ed01cb5d672aad909cb98e2e523444142aec7e7125e171d57c28f9f25aaaf1c7436a5cbc06471079f4e5f7809bfe9bf4d488c79f573dda5f8e0f843f175763de81ec1157706dece055a898212601f605fd47d8cb13fc6b5fc37cba32017cad421d7286693b44bfd75f20708b46d00908bf58725adce5b34fcac08a4732917045bc374dcce6f6db877840e1af5a637e0cf072fe05685938f20c932bb09c3fd1976429460ad726e60a303859ef8ee5ccb3e5d453be29d2f1f3510ab5c3d3a93980c67a878972c3f169d57e98998295f9df68c713ab5b1760fe577def18dd5604d6c6c84fbbbea74fb5203d1fb6d173a8f2edcd24910847cbac7a758b3dc74b95bebb11f19ef8e612228f9d82cf049cfdf91b901bad91cc8aac7f64cdcf8fa15a3109540475a12bffa54429f8c810595cd9a127dffed3711c6f972f394dc2271d13eba93bbb32ad6a93ef2815c8e69c52e22de 0 0 0 5 0x635600101b0052cb02904200b0a5 ∧
    K [172,450] (15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0xcd3d65765669c2db615373f96cff105b5cb6918d72cb13f44f5419890c37d0fe10451e10851c72c50e31c73c7141dab246c45044fd70d28911cb4e31c5ecb03d14743cf47b4d4d31b6375bc5ec114594d9d20b54f71de05b1cd08f4cd0812c7 0 0 0 2 0x13002000003 ∧
    K [317,450] (172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 36 37 0x5b7be08b8371d78f345e8bb4e03ddd2a7c11e27eb1af9b0d0c226ba310d0b111cb9d74095fe8bfaae56071bd3debf0c7461b9ab4f70ea9909bea34e4e5182f66a0c04d8f417793aa4bc035a926f55b88bac8816fe833de7ba904e3c613213c063cba3b5754f51b2d7f9d1ebc0b5c3ade2865f101db73c94d5c909d40a2b22d31992192a05ba9f731dd9c0c6cb23fe3b37799e1235358764781f6831754d18bec03ac72a0bb86a87758919ebcb7400d3602221494c09538dde6c54a15c192fdf97865ae0f06e1ed1a62f12acf9f9428cae2aa793de7849b93f90b31b9a0d188c2e0bca8192b33c469b01697b243834d6546da7734b596f312fc300b029e94e35d411912299c 0 0 0 0 0 ∧
    K [592,449,450] (317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x24dff35f824f08292f73407ee14b70748d601ecc29f25d9b2f38c9cb17be3ae0a60f6e20ced925d30466cccd982a56b8c9d50e0a9dcea0305818dc7cf6e951a352af8cae23da3b503cec6e7603f8 2 0 0 0 0 ∧
    K [242,449,450] (592 :: 317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0xa7516447afbba3ff69a21ba66e8e0b727ef0cbd89f78275e248b21ca27bcea4de187b9e9635571e706e7f8815fb02577c6e74f3172a68327fe389fb9a0132d5187c3d89a3ed7d4e84736eeb7db59d2015 5 0 0 1 1 ∧
    K [449,450] (242 :: 592 :: 317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 48 49 0x15f9f92cd59e7fc40069b9f8148bf3d4185b04a7dad687b814d4b10605130c17b729a1a51ff1ee0dd2dae24623fd11d6765a75703798e17453c75a43b51fc212202743fc7464b81a93d6d271dadbcf66cac70c53a444f6557529805c9cdae10f43627b9cacedc32bfc53f527ff63b8a8b0017d1ed1c194d1b6a08801a4da596072b970b151d9d4e74e06c4e75eb6892ff73e11e5d62ac31c5da477ef67b38ac7d910e7b52986c255dc6e0f4b3c3548f5c61d761ddbdad8c9ea4028627c973d3f9c8f73747eb54a7c2e315c2dde2dd9aa2fa5d4fc7472005a3bc7f69f7ab441b0cb7c8af5669487137dc13bd 0 0 0 3 0x6001007006000018 ∧
    K [242,450] (449 :: 317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x2077648fc352c4cb2b264a41ff0f35671844515702d8fc4e1e596633e25d525b99f23d5e2334f56ea63fc6ec0c4a0fcffa2eb939a8ce1a46dceafae860cb884a21999dccac90efb90048b 0 0 0 1 1 ∧
    K [302,450] (242 :: 449 :: 317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2 3 0x64606c7863c295f8387d2f679dee137fca8b86c72a6ead47f9756e3702089a58075c250f40895ac6bfcefbc8d98996d66f32680841750f06b9ff8e0e11720708f3ede45ace712dfd7603fe 0 0 0 1 1 ∧
    K [266,450] (302 :: 242 :: 449 :: 317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 36 37 0x6e6cf781d9010f52805d34709207fff6e7e06a74438b8ea71f8681bfd5646ca56c7f0efb3b70abd3fe3cc46f783dc9f0662690649b6dc6fc0389d58cc80ffc4a77dda13ac58e81d986df0ab1db1144fd88e5894ac3fa89eebe9294ac46570590b7d52dc704090f8121d5954d464db112117f4f3f92352d5571e56aa9903f0cc099d635c404e1e5554df93429146ace84598a3a41106395bb97e18d66854de168402e840566dcfe9d276d91c550802786b8d7983419b689b33d3fde3c8f73970c2f3e2e7a9 0 0 0 4 0x1000200601b00100300000d ∧
    K [11,450] (266 :: 302 :: 242 :: 449 :: 317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 2000 2001 0x124190219514f12e3034480bdc8234871132c7d6af696b6bef499e57d1a419836903f5c05a2c4f6630f11a8ebec86d480f2f714b4e9b560f784cf3764ab05b0697edb013eb396940588aa1266ffe144b5bfadff0e39ec2cfa6fbc73cabc6acd257c48c7f44f639c3924ad2c07bee8c1686ad51e29a051cde2414e69d7a1d1c694d4e39dc6158a2799ddcc5807d6cf15f5ab1b2e90b48cf09161f9ddd2b76f2f138764270c55961b2b1dde75a6dcbe1633d40e1f101e16b87b5abd648c55f270f27bb64358c8f90f797212c7c92aee56077d92bb58b2e14120a8f33a1b350ce235c6f36ce52642bd83300c1e12b9aa1cd0eb468f333ec0afe5ae68f243b4d84f3fdb5f8f05b94eb1ffce203c4b5bec2d4c07afe48488b6c1585cf06700541ad533a2a29e399863d192f19c4dad73748af70d3bc59520f3a49919a4ad123d4ae35c4dbf6a647c362f03154b3ecd20cc08e10cf077957f1d6e8ae3230528f80cd3bf0b6ec5611034e636f159fec10733b09eef5ba5d872912d46de496e9785c895ff1cf7e660d7a633bed5cf8dd69bb9bc9880ea331db4a08d971b35b7dc0a10667eadc88d616880a7afbf6057e48cddcdde8ad56362d3330857d7feb6c8e3974aa79e2558e08d0291c01732f315e81ce9476b309bee990ce92598f7164757b8716f990834947ca292701461fcd 0 0 0 7 0x240540066a000707404307b0f20ea0003420f1123) ∧
  (K [426,24,450] (11 :: 266 :: 302 :: 242 :: 449 :: 317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 3 4 0x3cee3528c54914c32454471b66cd33f43cff72d318f97714f5c4fe54ce9c30f9dc95932453830cb1cb2ca34f1c908fb936463ed194f5674539b2957865eb13d5d0f4fb3d6d3f8fbc5bc70f35f79d233f4ce04f1ff1c30c604f4d72c7 0 0 0 2 0xf3002000001 ∧
    K [24,450] (426 :: 11 :: 266 :: 302 :: 242 :: 449 :: 317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 32 33 0x20769d9f3c8e7755f0e7bac20f79c4195f1faa2c44d586ed93feb63d7c7f04191032ec4c04ec21d8935763b065740cdd5469df8ed3c98fb9cc7eae7f1f53b3a734c89d6f55bc9a4a2ba465b788756260de5acf05913211b7549db67b933b83a09bc7837d399fd84908a6836957bb534c1c2ec5655e8665e3fdad834a8018b23e40317dbc6c2cce37c14185d0507d4dc259810c33899bbd62b7bb12a2243f29af2720877811d2b79c1199190c86f8a08f26c3e88ca9dc974a942f43095c84d1faacdc103756b2d538d7f26f23b1114ae47f946b6ae7c857041b41ca52fae255ab7c273eeeff12f 0 0 0 5 0x1000200600e001004004002000008 ∧
    K [450] (24 :: 11 :: 266 :: 302 :: 242 :: 449 :: 317 :: 172 :: 15 :: 19 :: 260 :: 487 :: 301 :: 263 :: 9 :: 475 :: 14 :: 176 :: X0) 40 41 0x31066c39ea1c3a3e1db44337735ef5a957f05a66ba0cd7077827262655d7eedaf5791203d73b368b58fd44e79bc05bcd49a86338ba6befdefbda0fe7efb0c8a6f993f9ebe72080ee7bc3cb2391682a4b1d158ecaf2254c81c5ae39acb35c0520d11df0ef6e45040d530cf574dfa8f048c2e0bc4d28af2b232e2257ffeae656520856f39ff304488299ca890ab8c3c9a3330970d2ef4e49f26988f67e2556de6a4983fad62e175c1f164d10d3c4fa7232d87723d49d9dc77ed2602c1f181db0afb3b3960a742c616ff54d4582e1ffc0e1 0 0 0 1 0x6024 ∧
    K [280,168,8,546,570] X1 30 31 0x1424a0cc0fbbef7be2af7e73d25705501822bed1cb93f9443aba2d18f7c4c474eda4e3195406df218186e2a8ea906abffd61fe53b63cab41080b9345bdcdfd42bdf308b2cb05bec42b254b2a77386dbfdf188ed1bea7cf61c387d931f843cd0d0df4565797c196c697a16d1166341c7c6e8ec9f0616a7db60b2597ee3a1dc91cfa348024e2f15cb5c20e3c2ed56503112e89546a41ed2536fe8c12569881d921c38944c724900497a2176a0d50554c8bd7b6fcdc4be35496551eeb17e36c7c4ab726f2b045477a7ad7bc0fedb7ca4eb24eb93c1458edff7d39f44cbc7707f39ec3898aeb5680a838df812b93a587159a44292da7888c6f 0 76 0xa00c801c86c701e21b1807886c501e21b1007886c301e21b0807886c101e21b0007886bf01e21af807886bd01e21af007a06bb01e21ae807886b901e21ae007886b701e21ad807886b501e21ad007886b301e21ac807a06b101e21ac007886af01e21ab807886ad01e21ab007886ab01e2003807a200d01e21aa807886a901e21aa007886a701e21a9807886a501e21a9007886a301e21a8807886a101e202f4078803101e200c007886a001e21a7c078869e01e21a74078869c01e81a6c07a002c01e2009c078869a01e21a64078869801e202f0078869701e21a5807920bb01e48220078869501e21a5007a069301e482e807920b901e1821c07a069201e482e0078869101e04028078000901e81a4007a068f01e81a38078868d01e 0 0 ∧
    K [178,168,8,546,570] (280 :: X1) 2000 2001 0xf921856fcb3691b79bb177743831af2cc25aa98c65918e70c2eeac9688a064fb90d7f17f8d7dea76fe0d7386633fb1eb23d949dd27054fa2fb748047b174a202564fc25ff8e768b50ec4830019deb740526715cd5f9eecad52983faee8782aede93b2bffc89f3d05bee35666f37cf1706c415da0906079964665ee6f4057d6b12d629e8c367e8ce08701e70f90bd45fffbbb08244a1366e6e7016ab9c9117e61906421e3e683c50ad645da43a25044b5a408289357f7b193555c86f6859ad60472059a7517a522f5bba025f4908d3b52568214c248f73df5507dd31e8ed0c5c71cdb5861fc9313fc9634d08f8f6b0d84864f5e688f7f470cdfb514d6ed333cc8779a030690be53e920d15ba66b78dc4179248c27ff0b5ec48d55e905a6cb20784aa276011a4b55b9179fd683304fb80d09acde722679180e1458ee239bc645da67e894769285df87887361df4bab473832c689d176479a3d52cbf5876bd7b881434b8c9cca1af1eb4b3ffcf56c39465c92fe5d505f24db49ccf3c141fedd21539d365a60a788f0e5a9418a882b4153f3bc1c17b17df27e0fcc59e9859e242fd7f5cc52629a49e607c85cb714fae82e28f69d0bdbf7b7a4fbed72251ed8cc5c37c 0 28 0x14058d0e80322b8e00041aea00100c30074ae1205f6eea00041b34005024902f8023200506ba00301ada000073482edf4120887d020039f42200d7d0482e9f4120b97d0202f5f4080317d0200c1f4060877d0800b1f4080277d0482e1f40100a7d000025f4080bc7d0 0 0 ∧
    K [284,168,8,546,570] (178 :: 280 :: X1) 13 14 0xa6d456366e2bcec4b5a226966f708fc3269596c094813c81e36d58ccea162b120e5ed53afc6dd42d7fbe051eca301e75f6963dbbc67776d0c113a7e6ba667529c9bf8720b16a00892100f7452de2418acdba8e12de8a8987060b825eaa507afd16ef551dc83a9e4800be30bc171005b9421b54c571edd43be8d39ca185c8daa89ffd700001d69dd2ef54321cdf1085368ee55d2a504f2b65ba398dfec7ebb55a05c0885099e45cd4b64f5c6d5185c6289cffa7ce2915144783 0 21 0x22060003e00780224020002502fc009c019006482ec035208800d20038036200d00d482e803520b900d202f4034803100d200c0034608700d800b0034802700d482e0034100a00d0002403480bc00d 0 0 ∧
    K [168,8,546,570] (284 :: 178 :: 280 :: X1) 120 121 0x1cc3349175dcf511381eb2160f52dd4b6e815c15d7c1e2ab4cdbc4445006f07bf35a965f306dfb4746b315acb34d89e5ffa46eb5a2d0ac76d20dc1fd57169d01ebefa6d9821afb4317dc1e6857645726dbfc51bafda03e5c8e5f418aa439b85ff1386c6d5cdc7ee2b7b3d3e1168bfe7b2bfed3a3ca4490bc4d9df9446ae90cf1afa5ec46b031cd269e5b9b89885c2aa2af3902f1b6b131ddc4b0a075a422cac112bbd95cb86dab5b59d3b2b76d40b81578017f2cb958a0938c366bdbf48545b581c18b50548efb7f680a26d57e23fd30a89edaed77fd5caf7fc79d5387 0 17 0x1205f042202f41e080bc078482ec1e12088078482e81e120b90781821c1e120b8078200381e2200d078200c41e08030078800b01e08027078040281e00009078 1 0x2a008 ∧
    K [252,294,8,546,570] (168 :: X1) 120 121 0x257ad36b000425b9852dcd656910262df8a2ab83e054271ff276bf6dd256275b624fe62c00a7a2a9fa296f5eae47600bf42a528f81fc64e509df71439cdb278a18367992d4ffa8101cd06259e97db0cccf78cfc6cfb5c3bdafd71079bf0b85f9a51e2b2f13fed11493ddd6a31e23bc12919887c0d1873091a3b58fe4af35c55c2dd82b6a48c59e445aa0f449d1443eed669e968c7d4947047121e2892e423ab2bce71fa395b6a638ee34864b68b34f51d97487b99891b604b02269fc7c0dd618628b261a688a70b8fdcb921b58680b517e5fd51df95e0e098d583e73bc5936be048e7f276d8ea16f0b9456fba80925dccadcef78c8717ba3ecae08382ecb9319a58c72a205b0817501277004c4ce8805488070da05f0ae6d30025779ab0ecf181374e6b698a23cbdc9897 2 31 0x3801e02eb0000032e02003af011003080000368042c1e086c8078204281e08109078204201e08107078541941e1d017078804181e08105078204101e08103078200381e2200d078301901e0c063078200c41e08030078204081e08101078800b01e08027078301881e2e061078040281e00009078 1 0x2b004 ∧
    K [268,294,8,546,570] (252 :: 168 :: X1) 240 241 0x1c7371954b2978b30023ad6f8688aa926c171eff3107c5c3d69eace1ce789b31b8faa11c82541882872d5c2406e52274537bcb2aa981469fb63da7f13add3f1abdc968487c6bb7a16889239468ee846e5fc44fe3ab0977707a00a609d4b2aa7d51849db645aba6b2f140540f7c233bde3591a34f3660de8e9ffcfe47ee84074d129f588096a26f812529262511d8cb2d447fedc12c12a1c9bc47172c1a22fe5e342853279c60b70d5726c3771367f654f5148d763e06c8ad7b195d4b51a9139ac3752e09294896772cd5db5c456c7de0aa3fccaf0d6ae930715498c52468e30c837853442874f92e3265142e8fcfbc5d6de0fce09a5d1a1fd5dcf9ccb429651e61931e9468fbdf8d4c7b951c3c08642a08a6270d8ed3332509c83aded749aa05145b517501d407191d8826fcb75fd65565435c90c2947ad255744e9a2359f130106654ed7446e04 0 18 0x91b2c00d8019003f00000134005006c00800098000003200003a880310f0200c03c0800e0f0880343c2002c0f02009c3c1d0170f0040283c000090f005b283c086c90f0 0 0 ∧
    K [294,8,546,570] (268 :: 252 :: 168 :: X1) 4000 4001 0x9d78e2a02e768941fa5114d9d8fa85b08af94d3517a133913dafb869dd7db94a5f839bcf2078759768ce1f33f9056d153db2296bbfc2273a9e16d4769f28432cd6e0cc8d8aae1ade7725f69051d5802912bc365239e99acb80338a0e8285f09f2c6111ab4792463b9f4aa2b6a6de480338297410f513642c8b93bf36d6223d165e46a9e0ae599444a8cd080253cf05b233a891a21c5e84814e35f44d93ee991e91fc1b3d9015a7d80744de59ff2ee1ed39b30014f73e58df7bfaf3f83d3236fc97b11fb4ce3638223a223af96dc27f8b179cd12c9155515eb4e034a629d42d91a37e1e218b1203daff578a17595093448fcd27c40793bed59d6b118de1f10acb4196dfa504546bd9653fa215af139df47323e666e847b2d91648422f832250a01ec201d776452121e0c5f4404eda52d92cea148d6ccce66430159d197ac5294fb59f1616609a42fd91e359e6298e29c0b0ec04a86abf6175cdbb755a0f39119d81de1cbdc82afbf232e66d528385ddd9cfc761a7da9e4a5abc2f8164d531efab16e3ee61ee982706ddd3ec25d0bf90108ae89a95ea674314cb25580f6fa8b9b8c335c5b9a3f5eafff82f38ad238a497092f5218b6d2eb6463f37ea37059a364d661327201419ed38b25f7ed364578285a6df07ef75d14b88cb691bd2f53cbd597074f264a0b7afadb488b8f53669692a52637b0f344a409f5f6ac3d35d60c85d3 1 22 0x140588eae0201ef280b4225801906a60074362803254880080958802d0d8e8004149a02d17f7006432e20600d12000060c800efa088037e808031fa0200c3e82002cfa02009fe81d017fa00402be800009fa0 4 0x440d80f52f501877d0f41a7 ∧
    K [424,252,8,546,570] (294 :: 168 :: X1) 84 85 0x7cab1cafa9613fa112cec6ac1b7b8efc4767e602d079071939538ac9de4e99c72817452e951e2057b161e06a65745c03524386fd9c2cfcff1c9495aa66e412b8c16af9d33faa1970915c9b970a859ea076b9af606c20bbf6582cac6d1e7f31d40f48b634c934074a04a67a7dfedd8cd4af39c5313fff92f63b463a16b7a039974b7b72accd3be220bdef11420c456eab7666460b2363b29b046dca7bc0083a29e8f8ad7bee8978b7821a81c050f08289c7ee37bb7e041cb2d91255db81196d12b4d6f5bf890a5268f74458cbc36bc3827de45e1df7cbd1ef670be54e8bcc7d739d59c306f956cf60fdc33098c4c10e85b8f26fec5f8062e00f5cfd35d1e8e3ca63e4acdd69c4dadd97ee3a63e1dffa43b34c775ec14a3f0618c3d736e9c1138eb1b0ece8f0f6db22794c3d42897 2 41 0x3801d0028818002b801e01e70000027a6cc001f00c8043c044015700e8056c01d01120038152200d05430190150c0630548042c15081b4054204281508109054204201508107054804181508105054204101508103054200c41508030054204081508101054800b0150802705430304150c05405430434151506505430188152e06105430300150c08905430430151d017054040281500009054 1 0x2b021 ∧
    K [252,8,546,570] (424 :: 294 :: 168 :: X1) 240 241 0x159a0b571e419a38a9c205de31961c857d24e9afaed73c271385d7afabf09d45846734b6d4c1cb4d6a1a604a6250ae3e706d8824bdb7c841c40e774828aba1ee0cb33720b70a6acd06fbfb26735de4b5ece8ef2ca5c2397fbc3ce76a09ebb4e0827e52d7ee21c417132e5fdac87f234ee0371eeb25519200cc899c4dc80238a3614ffd130a80fac724752afdc4dfdfa49a487a27a7f918803ef942f95d9e36220c710b31bb9fc11a20282567724de87d8468f7f8a013df20a32cc1fe474fec6f0411b48ecabe8c36c5bd8b07a85c2d00a0318bf363b7907891f0f61917c846d39880c3faf180ca1a2f4c712e9370fbd88a88846821ee8d95f2c7c208ab0a04f886ce8fc0dad3ff51f86879de13925372273c55193271ea303f2d85c8eb23bfa7bdd2df67134b5a711ca1dfc1012de9d43f75446533967b93e902e67bcab3809737b5dc34e3e8637d5072656c1822570a9c35bf6a1838691b635850970e4 1 38 0xcc058057801e065a80f4046610e07a50000050400c00f8042c3c081b40f0204283c081090f0204203c081070f0303043c0c0540f0304343c150650f0303003c0c0890f0304303c1d0170f0804183c081050f0204103c081030f0200383c2200d0f0301903c0c0630f0200c43c080300f0204083c081010f0800b03c080270f0301883c2e0610f0040283c000090f0 3 0xf70450f600c02b0a0) ∧
  (K [164,8,546,570] (252 :: 294 :: 168 :: X1) 480 481 0x26a69b671ff995e3ee9cea997c210ea5f52c02c3555d8f4628329cd251e3080cdc0e6023260d2374497e00b398b1e858070860da7146b18036be13e9757d05e3052708233fc7c4bfd7d841825483f516abd93ff9748068c3c658bb5bf2a7a413c680703edcdc62b54ee4165fd0cd5e7d3a4238797fb9173f203d82ad40df1b9cacf64d8d6af62179441381b578f9a5f36e8cdf7a88e92e2929ed19485c94bd9f74b8174c679a2cc043051276887a44c32c4d7dc32787548e89ddaff0af57ac71f46b3714040fe018fb06e35e92fe2f7d0077470c8d54bd59fec22994f2f65b394a522c1203ad294eb5ea639e3b9c2daff565b2baa25eb3dfd1caa1724e49185c493c879998e562ad9fdc12e1d2d1f7ffbcec3bc5b150500548580d0b52e1d12ac1acc5f04a578dc5d91410ed0b69210209b532517e56301c69fe9078c98f1f98be79db1f39cd105840c13dd9ccfa251a0e2a12e7d8c9bcb6e2cb625af25bdc04f4642687894edea48641c3c0b3a7263fa35e02 0 20 0x400040fa41b8054d80040ce0020034080040ae8001033200b40bcc03d021902f802e206008c386dc780e1b61e0386d478086ce1e021b34782002c1e02009c781d0171e00402878000091e0 4 0xf805c0440330180fe04502b ∧
    K [8,546,570] (164 :: 252 :: 294 :: 168 :: X1) 240 241 0x720df35035cea5b0490e7c92f14e663682597f53e778affcebb83b1c3c170b035a0a6a8359b2158807c29f95d6edbc43ec34eab95c7ca21588abe1d72b62ed64e314bded20d262ba167ae9bb6c87f7f4af474e961af94599f989f797f8bbc92c0e00f782bb843616cb0a97a28cec82fdb46fbbc72534549df0440fb5b601d602df1698c651a8f51108373269d0cc606e6d134ffe2de6f1aae350b12c3acd195d29635b8657c8358d73438613cd7fa562f5f7953ed546dfe04a41940fb8eab36195d97455242b779996977c291c6f7f65901f18a0eaa5352b10197a441d86a53344235c4fba83346931d0ec98053efee1b8a820daae15b67d787d38e340a002128695c0b873a9090df8af8797744a2db89abd588645742116b7ff023201265c728c36c4d3ce 0 11 0x38000005881801dc800e0f0880343c080310f0200c03c2002c0f02009c3c1d0170f0040283c000090f0 4 0x2a02e0460120f9002018044 ∧
    K [318,420,448,154,546,570] (8 :: X1) 16 17 0x1bd93494369ecfb870e86014a04e03679d4444008a87ea2855bc9ae6bd7b7187b0ea9270c9ff719c3a3904b87d57497bc8888a098544b0c4cc7abb5a9796271881b3bba3598026586d0dfdae71d222c4d84634662810d69d9105147ad2b6d7ec188f548c7f2f6dcf2ff7c1b2cab46abbfa1059d307adef71eb2140ba0ca5c38142d529040d57fbe81a00b3539b3617db788cc164cc2289e49953e17c6bb80b4512636026a0338e267a1989441b7efc5b94cecaf0b2ac598980c3b6e2da7eaa12568b47 2 29 0xa02d003a00c801f8001006106e400da0000076443c00a50260064c058019c01900320038042200d010b1b70042c6db010b1b68042c6d9010b1b6004186d701085b58042d6d5010c9b5004310e3010b1b4c042c6d2010b1b4404316d00101830804316cf010040280400009010 1 0x47001 ∧
    K [420,448,154,546,570] (318 :: 8 :: X1) 360 361 0xc198ab6ba46d42ea6dffde8cd1f1e70ebbeae3a4ea0ce4b6cd07af353658ab153bf3606791efb8a628dd53cd4edf02ed3453fdd472d20210b919c0f8a0809e46f2955d77b3005f8cf43e1e6120bf576a3ee8c799b374717367ae6b71ddb27ed26f8d41a7ee4746d605ce968639a2a6b9e45cacdbbec20af6248335d95ef4b9d0f4c39c3fceea2e40d56020c2e865258a43a9f168622aeeae1d47bcf6555745b7b97c1d8f59152a106d72576e9772d9c67f0b1928d0cf03f71cb8e771b3b9d8a80a629cebecc3a2b9caae997640609210ddf7bc07dbd58ede91185476ce0ffaba131dec247e9b2e32a2bea530f32a9ae3f742c3e203bab90474806cbfb417a0894dae8b264ead225014e7394e7d6b91de0d0cbbdec6a812fb070c96bb8331612eb1be98d80a40d540130d3c621a5ccb6e279f2f51bd577b2f927899afeeecf7a5f2640d228eca83cd05ecf6b0d6e463202cf29 2 21 0x1802d036b00e804e400c0735401803a8032070f00000bc41b900b1db74096a00105b6007419e800104268000125c0c3019b4114091301604f7006415c800e168880345a1d017168040285a00009168 8 0x10004e0ff0640fe00b0fd0570fc05a0fb0590fa00b00809b ∧
    K [438,448,154,546,570] (420 :: 8 :: X1) 144 145 0x4619e48e4eb802216d404304c42ad8888f4c02c06fa8c90435b9ecf4a6204be5e193273cab2e4103dd5bb5d7304f2c87140c88ba4f26dce1324581d24ebfa87d98e216702774c60106ade26805db8e5bde3cd35684782c2c4272d86b9b29e227ffd028e5cad8f2560ab24c2d5696e997290f8adb13266f27cce2fcc88d85808b77f42521f749441da03115186889d45c8065815188a04c62b3b5fed259922174b7ee84aaae7eb0e0dc7fd472ab9ec73d1cf8d5ba86f1749150f121f9791e7e3f7ac691b3ae68db3f403389f928393fbefd474242849bf784349f64778efd1b473b1481cce1e9e978acc6e28d955a3420fc36d31c033574bcae65406c25fdbe58825262e7b053968983fa83c02cacb65944fe5e0a8cd241a6a6eb81151bb29c6c41ddb3e84761f18e 0 24 0x140580dac03a01ba00c804b86e801f4c09806cc00000460000013101601270064039d6e709075b98240800e0908803424046e509011b9024046e3090106a424216e209011b8424166e00905db7c240100a0900002424046de090 1 0x101009 ∧
    K [448,154,546,570] (438 :: 420 :: 8 :: X1) 72 73 0xe5a7fc66d659a5da2c9b5fc962677c11cee34733b7bcf0bb2803326c9da310411734e962df3ef0c7af22d1b8c1e30108d577b11da45f3d81b37bceaf85d38282fec27abd0d7e0746ff951dc63ef552cd08324fd599c62420f7a35bbb9e73fa71bca3f988ad53719a3c193128011cfe4b3e08594d1d00f0a993a87b3ec453e9839700c4464e327384a48cc2c274b08ec0b35b38a66c5dba81af5fa11d1ab0068ff2472cb0d359e9bfa98f07f1267a96e3e11b8fc0dd589a5a6d9c91f9736a6678a7b2401fd9d6930034fe8741300ef9505e74d927b24a7df0e0912267dfa9dcc92297c4371410bf7658c6c092e3e06fcd8b2617ad47ca9f3d554b2e719c48329a89e85a223feaf6edc3f7d3 0 9 0x2c03a00ce00780e2c00000360310014800e04888034121d017048040281200009048 2 0x15042008043 ∧
    K [26,162,154,546,570] (448 :: 8 :: X1) 360 361 0x41edae61fcaffce8c72eb9688746cc63f9157d00d09105f7f6d409357e117f5fc241269d8f2f28e78d881768b9f4896c78ea74a58736f540dae61d650a80f2da432c1f663834928c9191df15ed046772ada4057e9bfaf540484e0a80427faabe63c4c894e4b4709baf914f8e4df1f697c51324db85da7cdd337de5da22eb86834503e571db13f520f47a24db9175a113fa35fcbb09cc3ac77297922234295c2538ba3a464370dbfd25d01752df1176204f102cf9d0feb838df55dda6890833076146a93e2f9cf6c00960d2abd7ca50cf6c2319e54be117e3e2e0226804c4ee428ee4fd680a3476d93c2ff21a0705ae6048f8f8cda191ebf9b7827762c240d38f2171d145aacf7c2f5b2e3dc49bcdcd4786013376ba826a44c7dbc7927bb4ae73f66b1cc518a55ab24a6c778f6b40a9c13c9a01d9d8c06140ea1ed1783d14ff5034381666238add759a5ef1ecc00607bed723a220f5906f074011781ef1397338716b82c6032e62 0 16 0x1405802a803205d306e8015a00002fec43c029c0c300a6443c01530160903011010a46ea00a69ba45a0800e168880345a1d017168040285a00009168 5 0x4812500815910300510201f02c085 ∧
    K [162,154,546,570] (26 :: 448 :: 8 :: X1) 240 241 0x28dae730a285d339d6393244f1c0a6baf6000fd6e97cd57dc6fc2c38a1442eac7d42ae561d9a55c05c38f88e967486bf1d3c6185611bbacc6041982bd495a22663ef39d1a3df3f9cb0cb8527c7e768d80d3f958faac20fc43403662eb93c1c08a17e67c833910c0cef800ef2d30e6d4f9dbf41a3ac9efa953666c58adc905f7a6450dc0597d1609293a2dfbbadd8741a346c04598510f7a9a3ff6a64c583013e2b853187ae5918fb97826774eeba4e05971875593e6c12fec9439e6cf29716e52c0023469251c6313e8e7348ca79ca6c0dadac2d35b8c81d31cfa4fe13432060b13e97a6f8076175a7e199713fbed8eeebddab1d1f1bbf5e689a948100814fd1bd43c34f6cd9b6b91ef3ef92d09cb922bb28a740e60f04076e7e06083f6b238caede5d54c9786fa46dfd03d849aaec276a28b450b6acbbf08eb49c4d98607 0 14 0xa00c805441bb02a700740aa2060046c40980171016013502fc0a1301604c700640a8800e0f0880343c1d0170f0040283c000090f0 5 0x4809c10500910404600806202c042 ∧
    K [164,154,546,570] (162 :: 448 :: 8 :: X1) 480 481 0x6a49320f0058de99b94c875773fead3462d622ce8070a8e39dca97fd0a48480652facfde6613195e0f18dd05e76104cf9d65d1c93e93beb8dd735f3dd0b833e1ed53837ef98d1dde78bffbd218b0cdb16da646adf6f94019523da63455434ae947cabe50cc7c174c525ed725e7a665309edb5053c3b09824690b5b0c2920a68fbf27959eb3fb48696a349292f1f0ed1ecdeac0356bc3bf660e4a4c403ee1dbcefe7bc7b59222b9f31d7665730387e67926c94f7269eeed95ba9bf50a483e3cb0fbe1c08cf9d2f3623beb42c4a34c1449d7dc8513ac69788b9a694bbaf22692b67c06d89099b5f3a05ab7191ae0de465b562a1b867fb6c695c79a7fd6537478b64885d22595f9db8fb4b9d08acba5d7eaef75273c0b0dde81a99de7d1e64bcc999ac2970f95fca1c3cd259a9cfbc486cd6031d289fe935a257849db04ca35d6e9bc3c0492e7a8d76a0e13958ee6bb70b81b34bbe99e932f4d1ac5cef17109ad00add7223f2503437e84ba40c26407b5d2afa5c42b6d5ccda8a2472d714 0 13 0xc01d007a0030221a00003c580300fc003d02d70064220c04402c386d8781d0171e00402878000091e0386dc780e1b51e0 2 0x15030106048 ∧
    K [154,546,570] (164 :: 162 :: 448 :: 8 :: X1) 2000 2001 0x16929976bac623b5c8cd054f8f1a95a7629315af3ea515f585f0ee335cd69543fff610404e1a03a3c8c370db0201fd1ba5157db933c1fc288dab3019f76eac17d6eb2ea5bc28c1ca8e319625777ad7b84612ee8f6f2a63e102d2b39cbe597837d4c6caecd57e5ee51409ba6e1812e87e18985c58df0df3dc30dc7fa13650b5ce48afe69e9b67ff286fe6ccd8c56f221d0441636db9f41657fcfbd50c95ab1a0ee1117c00640eb8589bfc63ab8ebb379b0b4811b79a26396982c05a69864d0436c0c1ba2da9e8f7ddd48b036ff55a6815fc369d1c6413a4ccc0f51c63845559da20e5d47ac476c850386f37aef5a8038690d0cd7c4c7e30957267f292ab1e99e907a20292048f35cc502719f86e68b3fcf285bb69e212572fad63d08fbcd135b3afa2b74d3a4be641419a0040c4e5510d276ad21781d45c349192ac5fbc12097bd3a1b15f9b9df37c168f7b0bca5544efa9f9018c994843aa5401bb7b68d8f504e87540ff26f47757cd2940cb71bce930642c1ef7ffe64622b5ffba5d94c26a89de5d8b6d628351d671dd58d10a272b4a90433ffe577ab66ce3de66d7bd334f72cb4e55 0 14 0xe9bb00f226eb084e0078161205f094900800b040010845803011940bf684700640b0800e7d088035f41d0177d004029f4000097d0 11 0x2d15701542810a0221091fb02a3af0460090082ee1080c002c0c0107094018121 ∧
    K [252,294,546,570] (154 :: 8 :: X1) 2000 2001 0x65117b315ff516b41eccab58666f7af4806ba284ebec6661216b157fee65a118ba06872ec3ef969a28f535056afcdb73cad42d7ad6874fcea4167aff8d82148446276f33f3aff0c30f231044be53397a9e7853619fdbebdab72c087e73a0b7eff500208f84cc8de80b3b927d477eeb0260f5bd254d96a2ea1afff05565959847ea0cab78352beb2c71b0b8100a1a4185a99adfd0dd130cfec38b5e5aa8ae03309bff4beb539dfc6569b824e47061554570f4de0e79f49fac5209e6f1ae94a8dcb0d368949b4c92eb4ac1bea6a0cbdc0a8d6ee5657a6b53f2d6030af3ce18734bb0525a77f0612e544bd57551a39b86dd433d8f8a53bf3a50bab3941176fcab4d2663ef8c812e6ba3d14a37c3de2ba48b08bb24f9046895b6cbdfa44e4be1d3f531710f5a576bf029cb66b64ef1c3cd74a00e52b177b579060f23e6e84411c1e080657c5b93363ea26a1c354799e476700c637b55c0e7a8e2b5afa0933d313f63afd1f10069fc7df0d9dd66be691f486c0b3b11ba4bd6c0d510973904f91c660bd98156f615d3ec06f2c85e895961efa0cd9a64955e37874908597abefd393d592ef2654362608324c06b8fb3f706daee33a4598ae058db8418b9f5213e68fab56a3e5f733f8f3413c647026d54e708685c4 1 26 0x600646aaa03d0ca300f43bfc02d087f0000953801e1d26007438e80010ba3006c3273016083f011009e50261848c0980c23016071f007438c800011920039f42200d7d030191f40c0637d054195f40c0627d0b8185f41d0177d004029f4000097d0 5 0x10c10301535710b121008637049016 ∧
    K [280,294,546,570] (252 :: 154 :: 8 :: X1) 32 33 0x5492fa408d0a9cc72cd3ddc8b4de0047fe5ab8b1b0ee05d521cd27c9e416a887069e5b6bcf5dbcfcaa624f6d897059f1963283c6613405821e4b4ffd10d59fb6d29f73ebeca584aa25e1f76c45c2ffc940d8437a2b0b504bc480edcafe9af30576ec18023572cf7891f375e8e5d00581afb05b2edd306caafdfd17dfaac4e521aac931d7660ae348f5f38736bd0e555a52ca8301c3b0d2d1d1f0e92ba4a24bcf8d54a95dc45373bd3d779a215c04daa419b562a5f8ef5a4c0e9a50dfa148d7e48a4bf9a79d05cc8c1ca7b9a2df2923017b5362ee5ae23 0 8 0x60064038a01900b60000030800e02088034081d017020040280800009020 0 0) ∧
  (K [294,546,570] (280 :: 252 :: 154 :: 8 :: X1) 720 721 0x8075a02c6cb278076559dd09702b00b1e497b3b1675b8e8236bad35add943d95b5cbdd5e78df778542fd5b34466da92dbc00a5b5dfdec4a0521e6f42be504095bd63731aff6e76a01697eab785e94df651a0ace6506ae5a7b55cfdffaec3a520002ea04e8f737ea495a4154702dd8db8e2e9628475977c9ccb9305df0ca8da93886c238a3f4b41a1352228e5d018151840add3128fe63d69ae999e1f6b0f37f618482c0d33209fb44272e290c84752d196fa073ac88e7adc12d0f6689fb435731e9a0d1be2f4084b6a6df81c432c63614821c1db8c8444b5d7d890f9dc5341e39d374392a47e1612e79358913542a3a4a1b4235ed393150ddc69717d157f7758173ecfb7b76f050a3b9f19761b61defb15ce595547fa316119acf65d37714fe9b2df071aec789110efe3567c30bc45ceb62ad43c138af19c930fd7c9d4bcadf556f55c4d26bc30acc35e1f35ea0176e684a8716fc7826c124517c4694f7a4039e5f0e3a02a24f0fc317cfdc6fe0f43b10b02683b2bc132c83ec5f1582e4fd862f3dab2f000f84201e422ecc3686478b1e719927b37a057d7216 0 16 0xc803001d8019012300f40378001015a8004013801e02d6007405680010092807400e40be00d3006c004800e2d088034b41d0172d004028b4000092d0 1 0x817d ∧
    K [24,252,546,570] (294 :: 154 :: 8 :: X1) 144 145 0x138f6c48c1f17c620e44528a3895a2a0af4c1c0deff9c2d4908c0b5898006eacd0c4bcff30d5367a9dda97fd96e94b6dc737b668b017bffc315d840135b75810aa0fc54c0c7992b5803abf453b6ea35637cadc36e0826aed9c268bd85513b956f792fa7eef5611332aa3de89111ae01cb19042fd6bad0916504089aa57007f6e630f6af8c2505b492561f6920da1b52ce1b836079f093b71131a205f30d8c6f3f3112c4aa46b991ce94256f1813da31e7dad0922dcf52265da26a30e956706f7aa20f877d5dc524bc9bc93703c1674856b9bc12d0ad6055cfde22d9d5f465acb0f5230c41a6a06efcba2fda44f81bc2bbf00d9169b66e014483de390cb83964d9c8e62137f3cbdba551e20ecdd8e5a8224fa0240f1b598985df0ea1a7a38f527da5b0775cca91c07a293ee8bde8bf8c1b0b650b48839528db1 1 20 0x80300204020005a80f405b801e05ff030c056a01d00820038242200d09030190240c06309030304240c05409054194240c062090b8184240c0c009030224241d01709000024240100a090 6 0x10d01902d02d01504700801e049040045014 ∧
    K [252,546,570] (24 :: 294 :: 154 :: 8 :: X1) 2000 2001 0xcee0b6a89125435c9f2c8d39d6962f60aa8ab4c9769ee6cba98dcd3003febbaaca01905a1777b62aa67c6d4021648b68cbd724b31ba68d509f8e6288778186aaae72b98ba955239c441188bd88bccec6094006238e77c4b96e10f3e2fccc944b254ad64f9622ca1ab00b79f30a55138b487693e9ac9fa921086e76799cead06d8724bab9ccb36de89386c08c51d632ff647004d2ed0eb0310ae2b5b214f110fc1048b5eb43531d6c6db3842a2ef6a59fbd8ab795a277ea45c2f19ee767ac20f32097510d361769450dbc6107824500885906811755a5b094371e613baddcb105e0ee73e78a9882344a748eb81a79461301b9dab4463439b2cc09dba5c0302990fb3adef0bd014687b91b09d75131a3d6d4efbfbd1111fefef37ca562c911b2811c6a8b662c87b6f2a84dd1b0d75346af25b7a9baa5de1b8a77363621b32b6ed4f55e4bc4ad1eac82431d62d1bac37feb0ee6a6bff0f384f440a617c5e21c506bf09cdbc52d2ed27a54ff5a74f6e911fd0289f7f1e372f4832ee109ef4490d96720a15b76eda0149f253d7699b1713c50ce3dcd0801fa862fb516bfbf868945258d96034b50295a7d8b1c36b2f99fce6ef70023b22d5e8d0845cc5fe5965f0822792c7279093d6b1274dafde45df4aa9 1 28 0x9003014fc6ed00ef00b429fc0000c7e0078a73c0c3142a00041c0c01b057cc05830e5026266c40583cbc01d13320039f42200d7d030191f40c0637d030305f40c0547d030435f4150657d030189f42e0617d030301f40c0897d030431f41d0177d004029f4000097d0 2 0x150f000847d ∧
    K [328,254,448,546,570] (252 :: 294 :: 154 :: 8 :: X1) 720 721 0x2f328c775460bbe864a2dd326fed0472dc95d218f5b6e7fde2111fd1f720882f7a8d39c76ee13937a4070b44cbe6c6d36cc3705592e6cb48cdf74404b874b0e9f428fc192acb40401934f8d5615e51e7be98fa069dcd4cc7fb785e726665b248d4c6843d86cad7440e14d70db125f9c4cd795cf98f9351c0324edef5ddb3ba7f66b427f6d2e64b6b816dc0f674316ff26680c844032d14b3b1a332d7d40a393c72cb6dc0f99b7ee52ed047da7aff627053c9fca593b144aff8f7327a2f9a5bbf5671c0e79fe90d6a5f0f516ad3c3f7123c5c020468efe69bcdbef39c069b0a522e89b720aa1d5c0910409ce473b16bd4a79c9309c594556f972de18160bff94332f2f9d8c5a8dd2b390a8f0337571a4cc5e861bd6094baca37bd3898859056649348400740eb37281072087e1ca63a2ce39a08bdf301ecaf73d14f1d4225c88dd2024734dff9a6da56be809727a81dee05c00ec4fe8064a9c67b6299f8c173456af59f720891c1c27e4fc2889f80d9fc3f72f3f7e48ee26814356651995c252e592870f7fa078258ef4ee 0 15 0x1c0010489003021f8001081600740c280010673006c16b6001030d4098004400c0f3f007423c800e2d088034b41d0172d004028b4000092d0 2 0x10e01a008069 ∧
    K [254,448,546,570] (328 :: 252 :: 294 :: 154 :: 8 :: X1) 36 37 0x3652473f3eec4aedf39bee2f934699205837734c4dbac2e5bb8af9cc42f2916c5323c959beeba026bdd22764c2538d087f6c1848aca0d053c13191f2e5b5a3b547edd5461e62c89848d2f840681f49c932bc8f095165c76eed295c707a334956108e03f4dc830ea9b734f6b84a044a88d8c19585b81de39abc050167324f7c91cf3f329b470206d3fe7b82f1eb6fa2c2ad85c6f7df03e7edfd9d7c8a668d7d0db9e6af78ff377b312f530d7c7220b25037c2234c9e2ccf5d1d2481219b34aa91f08d39e669958c1dbeabe485f3c9045c8d8d316560f149049d3775f7fb7bb179aa30bebd6300cd77d8e6404d7316e07e8b7312e938ac7d921faab0f9273c20aeef6513754441323957a9bf88 0 12 0x30064033a6ee003600740053016002a0004018a01d003e0004024800e02488034091d017024040280900009024 2 0x4a00600800a ∧
    K [448,546,570] (254 :: 252 :: 294 :: 154 :: 8 :: X1) 144 145 0x167fdb854ce5bba9fa2ff15abfeaf4ce077a284e7262506a5f40def82f64312770fc6e480eed42f08b71c63237daa8ac99a29711cf4f1d916ce277229631316e88f1dbd5daaa280fcc9c21eb04de04111e80650d48b0d89532ff07ee6d7c86861d610fe117e1eb9ffe56239dc9baafdf8cbd6b3a420e873eedaa97bc18ce1609105765ccc443f8a1ce3bfff0e5740851b0dcc9d8528480641928a2fbc0fbfae85639552f20b049eae30a7239b21e903586cee698e6c926539bd55bed67f56cc3bcbd8b6d448c54f5467b2a27a47baede741a1772facb379a82dccfb51eff5515eb950ce34106e3651600e38d3decca621c8847b6bfed7a07cea4f28db70529d9054d801889f0b735ec6f38321e7406f146b306894a1eff0c0d00560952aaa33603acb1b4852ee3505b644f 0 10 0xa00c80ac41bb019300f4067801e00190080070800e09088034241d017090040282400009090 5 0x2d01604a00800806a10f017018061 ∧
    K [268,546,570] (448 :: 252 :: 294 :: 154 :: 8 :: X1) 1000 1001 0x418f125b306477fb1918a4dca940959deb12a3148e08c00e00edd9d25bc0d6fc1c21e8c48821c6fbaa1c00c5aa1d67e688c83680ed1bf2a809741791f31dd81fd4fae36defb4a20a5a9457dc968074a30083eee9302387ffc52c19878f3a09c984950ddd7abaf2f59f8e9dfaf5287db59e8a92f58deeeb53008bfbf9a7e6f30943ea3a9f2278401691eb32b2e084897c5ab7c4227ab681ed634ccd01e45f4962797f9ebc663b3763d6183397af134f2457b3a0cd7d962804af40b28259d0e66828ffac11a8d60a0bdb912ce5e83470a4fd2cf1e564069ee1aa4483165d22297f74c591851701e2214e9f667910be7c47bce983f931ccd2f8afce6bc8e1a95b9af50de99a3ac1d3318a9838399d7f5a554f74ff0c5c22e49550f07ee5cb7966ff8675ecd64b849bf258bb824afba9f27b8eaf3274f7f2ee5c3dc4583bb72e5c364c52305da3ccbc9c925ffd20c920ebf38f57c967519069154a8800cbcdf10c75672aefe437a9fc9769d611e6dfe1cc2068177740da21dc3e739c4d681e19225ef6e8e9027b237b55aca3a4b2335adcd02406444f4dfabdf31d4c95f2158447392e304a445d9ce8e2 0 18 0x90030076a03d0076013403f800100fe0078161801d00f44098058000100f1003009500010076000003f400c007f0074078800e3e888034fa1d0173e804028fa000093e8 2 0x47011110058 ∧
    K [12,546,570] (268 :: 448 :: 252 :: 294 :: 154 :: 8 :: X1) 240 241 0x267a966fc489abfa9378152be2424a31f3aa85eb5c73322fdf32dfde15102f68828c750f45e572ff0af1d7c6e2774243848308f45fc78f271d663d2892ba2ba7c00ced1a48853d754a4d3e02b726d10e961cd6bf5a5b54083c7649de99adf91e21f743b9ef14855a20d072cf5ff471d0c7d57903a753bf5f9e3bc40bf16c64f6706b31f762d9acf7f240a252e1ea26fc5b6f6f8dc380a22b21b87faabed60597b91fe5993de68f045ffac4c70ed3b8c701f0127852e9ffdfbd8083e4c53bb236fe9e80bc68ed895181f54ff4bc40383c817c00a04c52a151d1247e6bb41883c1128013e2eb8f7ae94b7796e4b6fa05a87a039dec3f8878b33eede95495f49c362894e54da39161ea9c7bd9cc9ebf4ea5684fc20463d24074163757d91f179df7c4fce243467193458a71c27d2e730be31713bbef89c883330377e8d11ab0a692 0 7 0x3801e00961bbc024800e0f0880343c1d0170f0040283c000090f0 0 0 ∧
    K [546,570] (12 :: 268 :: 448 :: 252 :: 294 :: 154 :: 8 :: X1) 360 361 0x1673ca7a493d586232779b5aa310a69761d532f62bed0a410d7ff5ee7becc73ddc9bd82fd56aaf219e1424ed96c45b395780019413f2b298ebda2faa79c4323f0e20fc750c77c8b947d74f4bbf4d1e8338bca45d2302cbf5afdf2c918ed210bc089d289a33905712970e1f6de589c795ea561662acf8c3301396323d4d5a55f1ccb9b667662157c3d708a4b3382bea62b6ded767da48c78901e318a7699e3ea7d7b599f7b85f0fc4857f13a44a548b4b96a7cc5eae44bb0d97c27f251090770d81e9ec927f738d3d3f415e15c898f716efdcdaa7f6fe4c301cab53472d17f30ba6a40a1863a9e55736845d89631b50f1b2b6f9a26b0dbf0f0a1a60fddd6d7ba255f035a85f0903a589720cbe15b1f39cdc05627f7ee09e1ebad9ed7a6152f05a9cac02a119578e60b95d3bfa67c20d12a2289360b62ca7dcf02aad3c590afeef05f1467269def9f45b4a591e30537b109b5397e7c2e6ba53671bcb154ab6151d3dec86ff2831904a4712a96732cbf79305048af6aed717d1e626b1c 0 7 0x1208802d5dbc00b4800e168880345a1d017168040285a00009168 1 0x8044 ∧
    K [298,438,178,12,570] (546 :: X1) 3 4 0x30c64ca2528c30c37a58c70e366b2d153f2d23c4fcb4e34432db15614925d5f4fc6785092be3e4d2c72c70c34db1423cf2dd9423c32d15537c70fa74f1c32cb48e8433e31c0f470d4f9b8c723f0c1b3f5cb1c605d24506b0c2053cc2d473e303f2e703f48609f1cb3410421c30cd045087 0 14 0x70000004c6f8003301a000cc0670033006c00cc6f700331bd800cc6f50039019800cc6f400391bcc00cc6f20033007c00cc6f1003 0 0 ∧
    K [10,438,178,12,570] (298 :: 546 :: X1) 10 11 0x126e6e8464ecf0ee082bf9e39755619e6bc847f696a431f134af28ef7d2ff2863ba411e9f186a863e896d800d454b78a5b3ccd2f8e4101e16c33eaab8981fe2c3198380e97e0b4c499b11b6073349d3d5a4418ed7c9b21bc6f5962dd96b36666a9d49812e7aa6a220f7f7f38828f1927a7e66f36cd8f321e5eda778112608cd9f8f7e89015b1f36e7fdcf689407e9f91be77f69f748dd71033c0506a7d356df93cda162e40 2 38 0x29c64028a71800a29c5c028a71600a29c54028a71400a29c4c028a71200a29c44028a71000a29c3c028a70e00a91c34028a70c00a91c2c028a70a00a91c24028a70800a29c1c02a470600a29c14028a70400a89c0c028a70200a301a0028c06700a91c04028c01b00a29c0002a406600a29bfc02a46fe00a29bf4028c01f00a29bf002a46fb00a29be802a46f900a 0 0 ∧
    K [695,438,178,12,570] (10 :: 298 :: 546 :: X1) 1 2 0x8e6188ce10976d0946b284e9384fafdf292943f98eb369f77bdd674b57528c21ebca92d4e76c4a9783e9185654d4e719466fabdf19beaffc6f3be291e41f3be6f29427f952578ca709c31 2 14 0x31c880064721001301a0004c0670013006c004c72000131c7c006406600131c78006471d00131c70004c01f00131c6c004c71a001 0 0) ∧
  (K [562,438,178,12,570] (695 :: 10 :: 298 :: 546 :: X1) 2 3 0x19a9c66618a34cf9bde651e829ab0da5a7f3fb8a4b72f355d35cb5b3be431a56116a0015a7401545788732ad93db7ff793a79ab28b073436895d846d199ec8cb1ebd1d4c15f9ab4dd9f180004d0df4d4af5ca6b83df9b5b6e741b9505d91eb85eec3f8 2 34 0x30700008c73a00231ce4008c1bf002306f8008c73800231cdc008c73600231cd4008c73400231ccc008c732002301a0008c7310023019c008c01b002306f4008c1bc00231cc0008c72f00290198008c72e00231cb400a472c00231cac008c72a00231ca4008c01f00231ca0008c72700291c9800a472500205c90008c723002 0 0 ∧
    K [434,438,178,12,570] (562 :: 695 :: 10 :: 298 :: 546 :: X1) 4 5 0x487700eee4b4bd08c183482847097c58bf6e157628628b663ac1f52b117e6a462f80780975a3818c4099d477e82314ffa6af1861e59f7694c352fcd6c636cb77f88ceb8d3e79a17ca031254f0817bccb4f27ea708e97ea905c750dfe6dc944a8c53c02aab1b0801ceda999838b7815679d2b476652867128ec57485b4949b4fe3 2 17 0x2800500191d10010c74300431d0801240c500431d04010c74000431cfc010c73e00431cf4010c06800431cf0010c06700491cec010c01b00490198010c01f004 2 0x11100104b001 ∧
    K [438,178,12,570] (434 :: 562 :: 695 :: 10 :: 298 :: 546 :: X1) 20 21 0x1271ae59702f2bb7952c608e40dff9c21b1f9927921f61d42404e08aa9b183f1e24d14cf3010d48c50860c3cd2cff47a5869d1162fd3ca0a45d5225b60da2e741731042234519ea5ad61930c1ad5aed5ba40e9740b66b288ce3e2f208fd79479a8989ea57ba4ad3dcb5030d2e37fc8d369bc79c34cc6af6eb9f9d1d29082e1d2ea14d7b5ee8df4fee9d2f78c6343940cd54d6a161e980d069c363947073669fc85fa3ab8ec0dce95568a0b05e940b59cbcd25c1326348 2 6 0x98030004c0680143019c050c01b01490198050c01f014 2 0x11200504b006 ∧
    K [548,420,24,178,12,570] (438 :: 546 :: X1) 120 121 0x15449bfe333553c1120fca1d8e50b581bb1e2dec2a8e4395526d0599c51e82e8cb100c2ef8a2a8c3b58d49bb8fbadb58f7edbe97e48d59a7a7e1d0a83da3831d02a5d868529b8e3220898efa4519b2a6c5e9b85a85e7e77f72713193d6118feaac59afce5104cf84120181b2b3a30b5c3adef81336c274174f2813ac7121182a8d13f3b9ab0ff1bb9741a5a8f9fc8dfab8ca90201542281ef8de471ef87ab02452cc8453e0346ae18bf789309f943d05b624f7660b9a3f463e5a3be09b252dc536e7fe1a924a29912818e01b9cab0cf6f96da9662d7080e13ca618a6f9975d57ed1e82427f2e933b27ec26daee4e5b7367c6c1f26557a4be22fe0e634490d892ec1cc6a7b4e139860666adc38f185f41ea79f11611f388a8b2b2e71691c1354eaf9045231d0642a999e83095827c13f33d7d485c3655cb089 2 26 0x1800003ee000005e822c00fa001012f0000052a001021900140428001012b000006b002001ad800403cc120005f01340418000003cc05805580c40054c05804cc0c6078901401e2408a078900881e0c745078b41141e2404f078901381e0c01f078 4 0x11501e11400111301004c017 ∧
    K [312,420,24,178,12,570] (548 :: 438 :: 546 :: X1) 4000 4001 0x1d96d75d95b40e9199a9d8ffafc6ce6f40eda5b35ff3d953fc1a37b446ebc01d8b1f578cd03a229ac9c5b3d6f72fc9d86de91b8f4f38436fc7b10c65316400aae72aae663a32cc9ffdcd33a1539d52ec427b34b5ecb6fef36b578aa2a02ade0a1b2d9b9c37af01607e15389aa1a888550c874605334eddad1e7417466fb1173639a13a2d2e546325d268c8ffe6db2719ee53d2b1eab0b2fc964be40c3fbef1ef6c1f774daea32361e88f69e8ffa8e5ace843d45f6c22585ba4a380eb7d4e49f83f256c2a208823f6ee0903f1db6b32de2eb12de440e20a21c94a34bbb4f193f906b45091c776eb8bb0223ad80ef8357ae91fa64f6b14c7447b1571d9ace41694a542b8090e8a0fe874bf9763489cad41ac3bdf63510c5cdfba3dd4bdcdaeba7cdd3d56fc5b2d0cb7c62785074ee5d38b3348bd343f2b638ffe0abf42c885636ff23ae89e9aa1a16e19a170cd1a61428265f6adeac663ce947e187b478f27dd9f2b0adc14fb70852e556edeabac2e4d122b5271a00fb4eaf0ae2faa4e75d10a68247056f1e066df58c5fb10716bfb53c7c572f0889694c8022a0d6cf8ed61f84dd713a8510d666ef48b8ddd3d2224a172d8f74438b4323a790b8fc6b30336afe545dbd 2 55 0x60000ad0803011ee00038f30019528a1c1061f0000e85010e03a900145af001903a400140a3c04d03a600005e0000510a60310eda20000eb8c0580a0800033b99d87e826760fa099d7fe82675efa099d77e82675cfa099d6fe80c75afa0c1d67e830758fa0981fbe824757fa098133e826080fa091d5be824755fa091d53e824753fa091d4be826751fa0b1d43e82674ffa099d3be824022fa091d37e82474cfa0b5d2fe82674afa0b9d27e80c0c6fa090143e82604bfa0981ffe82605efa030233e826748fa005d1fe826746fa0 3 0x4e04502e21d04d690 ∧
    K [420,24,178,12,570] (312 :: 548 :: 438 :: 546 :: X1) 2000 2001 0x59c748f15a47797c2b1fd00dd174f71914893477deaaf5d420494cacb7d5e5147c2016de19ba74cf711b481a30b3456fd92a4790ca2c4ba0a74292fb3857b349d19c0244fca7d7aaa8eb11b5fc426e4158a005c43481732d270ed21174b3438e8e81fc3a16211cd06a3b270b6cad816a30ee8d1ffa3449b1da7ab8c8162a9e6da92c788dca2f4c27fe394bd5fc726eda8f0a7891f728e9fa4018e432677422674bd70168194803504cfc326d93dd3ff171a107be89a4448b81c8e98ea875abc2d798d4881374884c4f0b90fb9df549bca068dfdbf935fc1af0c2b5bd131fe05541e7c574e024724612b4917bbf4bb1b5287317f6b9f092bcfe17b830da164b9b8c8bf30c93970dc2b4b4a859c5b8a82576f2998dc70c7a83c35153493a50b8b966191d184c0478241badf0aa6a76e3a3ff331e37ce6eff69eb14f4b1f6e65ee5030ebe845178a0d97d223b682c32bc2f886eee12b658b9ac3dd82922b31a28c869725bff6b3d8d7b347a95de2ac25103622aa351ca8ab013cee999693ea8fe388c3f1958ea8e6ceb38b28da648fb0b91b26dd6ae3c3f64c 2 16 0x6806436680050db104389f4076201cf013408580002a1200003ca40227d0b4115f4240507d090229f40c08c7d09013df42404e7d030319f40c01f7d0 3 0x2e0d904d1db04c27e ∧
    K [38,318,24,178,12,570] (420 :: 438 :: 546 :: X1) 7 8 0x45e2487f0f03c9f787c397069878f3f9c7f7be1c07f2e5db975e1d9971a3cbfc6fa3f9f330f3c701e678f560dbd42e243873c05b0f6e313378e5c6147eac7c71e1c10fa6bcbaf8e4c6094e8c6178ead3c97e1e3df5fbddcf4203f1f3e6cf8f522c587263d7844e5c3872e0d5974e44f88ff0cbdc12307871e8c6030e1d794 2 40 0xe044001cc78800731e1c01cc78600731e1401cc78400721e0c01c878200731e0401cc78000721dfc01c877e00731df401cc77c00721dec01c877a00731de401cc77800731ddc01cc77600731dd401cc77400731dcc01cc77200731dc401cc77000731dbc01cc76e00731db401cc76c00731dac01cc76a00731da401cc76800731d9c01cc76600731d9401cc01f00731d9001c1763007 0 0 ∧
    K [300,318,24,178,12,570] (38 :: 420 :: 438 :: 546 :: X1) 1 2 0x211bcf15dc271b425c83e13b420f8465aac3118f671af5f38bef89cf979c6147ca118de5185e8fe5e3684212b6af68f635c5775a431896ff9cbe77e5378c52d3ac2138e63495a508ce328467 5 43 0xc1c2001c1ea400707a8001c1e9c00707a6001c1e9400707a4001c1e8c00707a200191e84007803f001e00f800647a000191e7c006479e001e1e74007802a001e00d0007079c001c1e6c006179a001b4520004c799001c1e60006479700191e58007879500131e500070793001e1e480078025001e00cc0078791001e1e40007078f001e1e38007878d001e0440007878c001e1e2c0078087001e1e280078789001 0 0 ∧
    K [316,318,24,178,12,570] (300 :: 38 :: 420 :: 438 :: 546 :: X1) 6 7 0x5604c2a5df0d9bc18fcb15ab3c2cfa6581c2a4e9ded748a68dea69f53183b1424a544bf704278f257f5dd7b8b0822467a57b328a07e4e4225e4663a693d1f9ddb52001b56b521dfafa88bed84731eab87c1e02a763064b259c46170dd24e0e15fdd5efc98fc32d41fc9c649cfcedd10b94db574975053d61820f4ba4e62f80d11dfc3873637552d1341d5faf205afb23b2dbae387ac2 0 4 0xe8000008c11200690444018c01f006 0 0 ∧
    K [318,24,178,12,570] (316 :: 300 :: 38 :: 420 :: 438 :: 546 :: X1) 7 8 0x1254f1578718314a2de300a12c1ce167e5f380fef8f87535cb97633d0990e307ae2d5d7e8fe2c79d3e051df8e83f972e3c90114165816c5cb8734fc6077a48f9cce2abb3241d78f0e5cbbaac7e38abefe3a571fc3a0fe03e5334bccaa52b4f9f269e19f4eb4e8f3e1cc8c423d3b72b15785765c6ae324828f0e3cd020828387147c983 1 4 0xe8000004c1120079044401cc01f007 1 0x4f001 ∧
    K [665,250,24,178,12,570] (318 :: 420 :: 438 :: 546 :: X1) 18 19 0xbf352ec15b4692febb27d5dcda0c2c201298c68aa8940c30fcee2569f14aa9b2acdd254764fd93ab9e61cfb6602aaef94946548420fae1e8ca017054cf1d91a28fe07f0314e596bb592ed93cdf14c61bb7dcdb0bc29779170ee1bbf745b4d9771678e55768b5ac3bca3c8592eb9f6078d83961a5a191172016b350aa359e1ddff01b139bb0951bb9c771f55c17e7d5e4f67e3ec33496a9f5927a973254d150aaa8bb48c0a1689a07ae78178f95c82c732c6f5bcae3389b5be6141f1f640ceabf58781d9d498 2 15 0x3a000005e007803787af0026072004987ae01271eb404987ac0122471c049c1c60126071404811c401271eac049c05e0120470c04807aa012 1 0x116002 ∧
    K [250,24,178,12,570] (665 :: 318 :: 420 :: 438 :: 546 :: X1) 120 121 0xc45e466b40d1027eccfac1fc711ae1d686812fda11963900f62ff80bc8f492e5f3b8d1f7c291643f61e37d4841079eecc9b1aa2d40e1ea280ef471e4703c37046d3bd9b6dc3aa3370908d4954291418aab248c5a428e3ac1d81aaf0f0ff74d6794be776524ac0c92aeb9e0ecce0cbf72408f381a71b8d05545a7da639b1f3ba14f5ad9e75eb84c38cf4aa5e640e8c69e2d807086dfc5306cdc38c826381c0b07ac92a71c3d01d56c45521c76bd5d7186f43a6ebd18637c51ced99743e73470645e518384ab151aa891310026475ec092ca7f73e53ece2eb2ca4772b366954e4a4c94122cec13bc0b7a1d38270d32dc0577f05f08d2e9cd11a660155b1d75d31bee3 4 18 0x55ec0037801e075503c801ae1c9010702ac1e1c07f078702a81e1c05e078702001e1c04b078701301e1c07e078607141e181c80782471c1e1c1c6078047101e011c3078 0 0) ∧
  (K [24,178,12,570] (250 :: 318 :: 420 :: 438 :: 546 :: X1) 96 97 0x3794afd8daa7dd5725df99c71eb0a44b0fad3e255f04a81fcd971acb7b3b741dd642caf19db6adcaec0385a5293a5eaeed40b0ff79215e28604502aaf96e3cbdf3c9dc2ec4c7493147bf4dd5930d8e4beafa551e014e507d710c59f51e848307d5595515766d962ba52fd77ebf7841c148fe66f25da131bb51ffb2fca131ad0d6a0e593087664316b6b1380564978a129ded3a3c0c6599a4468be9979b7727ff5dbee57103139cb432afcdd252af185198dc9b839bac7ea19c9ad28c5ab18565ff189eed5f238994600f7255958b919001a538dac16246087a3cffa63eaaed8a9205451ae5d043670423f92e6152fffece74641e9dc09caece6a82752a2a863c455dc8f16748c32f73c5c53c706441e0935989e18589 1 10 0xc803001fc04d00200014012400c003b8724007600100728704010c11206030318180c01f060 1 0x20026 ∧
    K [562,420,178,12,570] (24 :: 438 :: 546 :: X1) 480 481 0x1497963820723c4940a3715d2fbadc8348cd2b9db2e6c2418dfe08432a3be361a4ad66ba13e885ff13e6e1a8dc9ad90bbaad131857f53f14d092ee85f93535759c2a9d6358af0e15efdc42e431d295105ef766f8e1b72b94c3ea47b0a6798446a5ddc14959eadbedfc6f7ac6b7dfbbeb11807cf27ed5210ca2f3bc2fbba741911ea775d8f4046671e68f33ee3ac3475f78b294c2b741ef117a2a846044ea1113d6155065d7f7f66977b8b96e7b81ffaa5db2d4a3f438e6942844b05dc20138b225a36957f179b8820748b53d7c2b49462a9eef59462503d736b25c44263f1821f787b0e55093f6ca094594176e968c21429493d3fe9f9f3266f233038479bc04e238f0e6817bd56938bd749e1469660281cf4930f1511e160acc61e6427ab0ba650f80d2d5f9373934a948a0a51ff3597630dfe7fed632e9d23ed1b57e11cbe7e315a2b34b373decbcaa87c45fa6217d51bc3f2a53cdc3da508e94ea239c62ee8a21256393457e42a7851160a634880eb45 2 71 0x2a0010ad900300a36001033a0004148a01d08e00004383c0000b691f88780c7e11e030700780c7e01e091f7c780c7de1e031f74780c7dc1e0306fc780c7db1e03006c780c1bd1e0306f0780c7da1e031f64780c7d81e031f5c780c7d61e031f5478247d41e031f4c780c7d21e091f44780c7d01e031f3c780c7ce1e031f34780c7cc1e031f2c780c7ca1e091f24780c7c81e031f1c780c7c61e031f14780c7c41e031f0c780c7c21e031f04780c1be1e09008878387c01e0e1efc78247be1e091ef478247bc1e0b4114782404f1e09013878240501e09022878387bb1e0e1ee878387b91e031ee0780c7b71e031ed8780c7b51e031ed078247b31e0e1ec878381211e03007c780c7b11e0 0 0 ∧
    K [665,420,178,12,570] (562 :: 24 :: 438 :: 546 :: X1) 22 23 0x2a9b24709d3287f14b00541fad92f017ea119880a8a4f1913e24f68885191fb2b288c60ae1fd46d7b5a5f140cf0513bc8630dcdb1226eff5848340007e54b5da1c4faff8de2fec30c042100c3be66bc547e64ccfb0dc9b51f07a847c0c5b0d417b625bb3fba6a7e291a8cdc3c8f9b8b1f60dedd5a7619ea979f2ee59fc06641a0469f94cbc1721209a973876e7a9f3bf0ba58fd72ca3edd1241bfe667062c78aa3ccdf9cbd31c7065efd820a319094732d8110b3dfd0ba32f7443271ca7f304a99a0c9a5537a6243a7d296676a2d6419b664e538cd1275d9b2b124f4b9df1 2 37 0x2a001002a0004014000100a31fe805a47f901631fe0058c7f701691fd8058c7f501631fd0058c7f301631fc8058c7f101631fc0058c7ef01631fb805a402201691fb405a47ec01691fac05a47ea016e1fa405ad0450169013c05a404e016e022405b87e801631f9c058c7e601631f94058c7e40163006c058c08c016e015005b11540163007c058c7e3016 0 0 ∧
    K [318,420,178,12,570] (665 :: 562 :: 24 :: 438 :: 546 :: X1) 36 37 0x7356b719aa1fd6ac2528f794af30ba4a19aab89d463d832b216d0efc7557a00848c231d08bc4c3c55739e3d734d32e00f7aa3e68c114c7e73fdc110fb7bb3b5fd5351629e7910bad907600f57f4b760b30374312ccc712496788156c064b0b25893ea52e464f254ae6f7eb7cb37a4cd78dcafebfdc1bcc88599800653e85ef6ed3855bc04ea79763bdd09117b1a042912d3b6eb70e5c7e766ecff0dad7f4d4539538268600720105cdb620f79c70d186bee802811a855ea71590126f185473c7449db8557dee8b91181b8345c14cdf95a20715b93f2fdb3bb6e20c2c0a4a1c752660ddcd9de12e1d74f140117e2a14449bca9 2 17 0x3c000009e000401ea0010074c098024000100790444092405002490088090c01b02430230092d0450249013c092404e02431ff4090c01f02431ff0090c7fb024 1 0x117006 ∧
    K [420,178,12,570] (318 :: 665 :: 562 :: 24 :: 438 :: 546 :: X1) 4000 4001 0xc11a2e0107d31af8138e59e80ef41201ca346c17b21656633915ef5e1579a89956fcbb3c600931a0e9e25367d497e3e60f24e2686ed1c6742f3d692d9375e42a0456ad0e30a92798b63983d6e3ae7e2fa4388f44046a8aa14a23774c84fa6157b83afe93fe6fd72b577e274b5e0365ea57ab43208b4de25561cb99f15c59f73db1e0f43ff0982825806a7f5421b6809cd0c9b96c699df61b305bc6dfcaa90736aebcf01c1ad8e8b5bec42d77c85d16378c0bc3096a30db57ac922d544dfd81c213139ec51c122702ac9c608b42e40724067cb11e153e47f2d1bb4913e2c4548b97bd99fead5dd06a82352da358d3872a371f125b6b630e7e280010de2dd59d781473cd485ea3a75c0c369cc467c703e13631cd31c0347194f897736f78eed3cc3836b0f5fd20a1a8f4841078e740412dcea59842e8b7d29c1568a24c503d65e5ec1ccd0486bbdd4effa224edf994e1d526a372c2d63d905e1ca887d9adf8295d1d1e30c1afde982e1b3ade2c3a8715ef7a4fa273951b9d483b70608b262821465465b4bb22e205c4d09ba7498c73ff140ec43990e468707c746b15cee04c9b3633902733832449e3e404bd9266baf944704a59670bdb04dbdf5b58e0f6e04126a41344f4fc961e1b2f70af7426bc9c7ebb29980ee5c1ba1f7154d78849e5b9ec83b2bb141a50b1835105ee428 2 19 0x1026234a80040e2400c034b80000d36001041a00041a031b3034900800d00001038f00001a24022fa0b4117e82404ffa09013be824050fa09022be80c01bfa030233e80c01ffa0 5 0x11903411803405010402ec68021f11 ∧
    K [332,217,178,12,570] (420 :: 24 :: 438 :: 546 :: X1) 4 5 0x176e72a20682045472474da991c2fe76c5679e88ec2dd7833af1a8a461937d86446f0b5069214b57f02ea6b8304b708e86231b117bebc100779d6ca92f64841c740486da23077523ee03d9838883e343b8e7ceccaea9ee7dcab65dc4793c32824437624f8e316117404492d57fb921897b6de0f81acae5b52009ae8178418444ebd92ab84d7cd7dfd 1 19 0x33016001e044c00ec0000019202c012480a00492024010c8080049201c010c806004b601401248040049200c01248020043200401248000043006c01011ca00431ffc010c7fe004 0 0 ∧
    K [302,217,178,12,570] (332 :: 420 :: 24 :: 438 :: 546 :: X1) 9 10 0x1303e7d4c573d4a1b8c82c440680674ab91611b5fa4eaeb7eda7d9d5182256c0b63297e8e7b99423b054646ddbacf1cf53d09023e62f4a3f756250398fc9065f1d9565c825ade10e6af7c6589ebcfb1ba0de0c295e1ef5fb67295ebd606c56fc0112dd5f34af5ba05b70382fe10318ee15cfeb6041640144856082eebff7b7338c7af6be6b09d5f7a3753ffcfcb2476e6dbcc9ea06b440e43da414e19e8ac96c1c9d354e1 0 43 0x1c1ba002a00040164831009920c0026482f009920b8026482d009920b0026482b009920a80264829009920a0026482700932098026482500992090026482300992088026482100992080026481f00992078026481d00992070026d1b20099206c026481a0099206402648180099205c026481600992054024c01b00932050026481300992048026481100992040026480f0093007c026480e00992034026480c009 0 0 ∧
    K [217,178,12,570] (302 :: 332 :: 420 :: 24 :: 438 :: 546 :: X1) 25 26 0xed67eb709b96780abc76837e48d1c1d31785abe724e9045d0e8a0cfdcb2e9315e4d92e1d0195fba9e369d0c0ef4440896accfd72c4cf7edea23e012884681d4a795a8eb46cd7a0f939c379c9b8e5b7d5b84ac2fbb974120226b95ea306d8a802d9ac7b6b404140857cb9bcee3496cea375e85301055de1e986a618c8236ecaac0199ef9cafde8e35e1e4a2adaa47ec7c16eda7afd15eb09516fa4f082b492d9b3d9f10dc77e93f6f0aa37bb9532885f34084c42aea72662319b4b68f9248f83ab023dfcb8ada5a736faf20352288c9e6a812484 0 3 0x3a0190033006c064c01f019 0 0 ∧
    K [324,332,178,12,570] (217 :: 420 :: 24 :: 438 :: 546 :: X1) 32 33 0xcce7de696bc9d3df88b6d1fe9220c43555afcdbc4a46890350df9682b838fa9008b2c81f0037b4b072664294dcdafb273af3728ded2e880ed9792291f3e0445efc278b4bc2fbdea3eb30d309ba7a87ebfbc4ca89aa25a4e177d746bd01e9178472822dbef5c11cb74e88117630767458b552999f59f22beb0599115e96b184d965fc02cb48682a501cc601b52eb2a04c9fdfb35d88cf9a4884b6120ec791f49452d10dff2266cf6d3a7b321f089ec7d8b3ff4371e098bdbf12acf9d372d5f81c1500ac005f9fc75c382415c6cba1d0edb534a04cffb01874b91eae319f1c5a1b6b616887b01c3dfae10623012428f465a2e41b0119ae34 1 18 0xa800000ba000002e044c06c4020001ba0e0012c0000093006c08221cf020e8738080c837020e8734080c83602090730080c8350209072c080c834020920cc080c832020 2 0x11b00811a004 ∧
    K [332,178,12,570] (324 :: 217 :: 420 :: 24 :: 438 :: 546 :: X1) 120 121 0x4ab4fa0c06b288ddd7c29112bedc66ef05cce6cc27c060e2b2c86c45fa0858544a2f244175677b73314cbdc2510dfe566d1ed4f9583ae3df45c4f6bba8022e12673ceb4aa0cccc95207bca0771668ccbdcacdfc17a6541824e2492fb1c56a81ede2a714364a7bc1bf3b949f99008209fded14b40d09ef89d0c0a4943dd4cb84eafe27fd2d2972c3723e6948285aebb4627b2053bba314682ffccacf8463a0b9b16cc87d6d18c936c51f9261a767f87ea30076fdcc60c9e40cfdaf9e660e430aa447e520b8ec5216bad88bde09d5bdc443946a4c7579fbcd55b87f7355994ec33733a87d2d0f2128c644377391ae416e3655aff6a45b036cbe42c852112f6042b9525fa1e1de866216d0b8175d767ec26c8b385bdc32a129fad8d833b526aab0d72533bd611 0 10 0xe044c0e2c000044560e405a21cf078e87381e3a1cd0789072c1e241cc0783006c1e011ca078 4 0x2f04411d00d11c00a051004 ∧
    K [300,178,12,570] (332 :: 217 :: 420 :: 24 :: 438 :: 546 :: X1) 23 24 0x512f3187725e1e8fd042ecd90f222a41796e963d00bafcda5dd6fe63f8238412bf2df20f5c8df153b829aaa674a7176bc6da2fc27030d1314f8ecc37ac2d6abf79bd00c73da0c37b3e9600aad2846b20489ea1b1b153074bbcad3151c5f6b0af18a93afb1248a6ef8a4a4c4bab143564e3f365b973a7662bb5b6a9db4f2bb7c24d98405233c833998a12fef29a8a6da3d106bed4daf983f39dbef80530f1136282783c0de4d5d82dfd4fa7b9725fc669a6ee18342f77a717f382bad532b39d22f6c231 2 9 0x3803f017e00f805f802a017e00d005d9029017e009405f80330173006c05cc1c2017 0 0 ∧
    K [178,12,570] (300 :: 332 :: 217 :: 420 :: 24 :: 438 :: 546 :: X1) 72 73 0x299d80e48d5bf0a9ff975c1613e9fb164e815952739bb4547471a82b2b0025bf85373ec20496eb26a083ff7a2d5197cfc9b3822f720f7cfe902b81c53d760fbe0f780889ba1b05544b84908b11598d0809f5909901dd06512f16eb3ad8c1f67ed38827d9a7c95c84b46f58206bcc3b223064b0f9209fb4e76f59e4bc4d222ce5725a7ce7505db4c65dfcea742e4d2a06473fca75d81d21bf7c16fd73f3ae31e9477deee5661a2d8a778bd817171d8ef7ae9d3c90bfcea9cd33cd42cc5302005d4b420d8554e3ed8d81ff25d8796bd4a40088f84e31a1e9a24e97d30f229b6468b84e313f08286749c6304b0013c54a03a12999e317047b4768b65 1 2 0x3006c120c01f048 3 0x4e00205001b021011) ∧
  (K [26,424,436,164,12,570] (178 :: 546 :: X1) 1 2 0x350d4a12ad7339da13952b67da398be3eaf6719ceb18bfafc3e977ca1a84eafd46349768fb4673ac611a41f18c351b6aef9ee127fb1386a7094ab08c6518e2769467494635affb994a15b42f 3 109 0x328920016a244005a8900016a23c005a88e0016a234007288c0016a22c005a88a0016a224005a8880016a21c005a8860016a214005a8840016a20c0072882001ca204005a8800016a1fc005a87e0016a1f4004c87c001321ec004c87a001321e400680020018c01c00728780016a1dc005a876001321d4006a00b001a804c006a00f001a80e0006a014001a8044006a037001a80e4006a012001ca1d00072873001321c8004c871001321c0005a86f001321b8004c86d001321b0004c86b001ca1a8004c869001ca1a00072867001ca198005a865001ca190004c86300132188004c86100132180005a85f0016a178005a85d00132170004c85b00132168004c859001ca1600072857001ca158004c855001ca150004c853001321480072851001ca140004c84f00130758004c84e00132134004c1d500130750004c1d3001300d8007284c0013212c004c035001ca128004c84900132120004c84700124748004c1d100130740007284600132114004c8440013210c007284200132104004c840001320fc007283e001ca0f4007283c001320ec004c83a001 0 0 ∧
    K [424,436,164,12,570] (26 :: 178 :: 546 :: X1) 23 24 0x191e1a3027a470ca6b5c4baa1a99cbe82382a8f695dc33f230ef1e681e13e162d5d741596278edf4d1c6e334afb35ba7e66eb243a83c86f97ac4a7bad9895158fc4a84b089d42b221a6e4fcb47b90f7380f07a331b1e2d01171194b7611283cd2a2c467a512b62b9b076cbd13a49e7ce327dc2888bd1463062e9d2fa1630def70161cdf1653fbdeed0f7617f066f0395e784743c204b8fa2de4ada3574d7a03095ca1aee57b3b8d2e16e790fa89cf18d42de08350fbd5c4e448177d3b24f39bb8318424878b5e49cf3280e0144f9472bf19414855e09f479d6c4507b8fdb5a0050853840c843f7e2be5650f6 1 29 0x2600c0023000002e4022011e8004018c8950039008002c0001001a000805cc1d60173075405e30070173075005cc1d3017300d805cc035017a802c05ea013017a803c05ea038017a805005ea011017a80dc05ea039017a804805cc8940173224c05c91d20173074405cc1d0017 3 0x11f00911e00200c007 ∧
    K [320,436,164,12,570] (424 :: 178 :: 546 :: X1) 1000 1001 0x521957f2dd78c46aa59f2109e016d2c1feba151ae9ee5c20dbaa148c606c4a7d77a957aef90ac87bfaf987316f51a0a55013eb84cc70c50a86dc0def1f4606430125f44ad92d72507abba6e21b033c9e94537f34b1d74937d8bed5856c42733c10e92ec511e125de5cb4853b947fe0aa378b7d1488f35fae3e1b921656b3242a841718561272792638d6d7461a0eed71c74a982e07325a3707328c1bfd4536ec3b50cc7b5d59a7bcd1f59d50539f993096f31fc715cb69999d72c790792e2e59197c596cb927f960658eb9374c52e41c8d062674645882593ad2e5a9f248287c50afdd952226a041fa8f57205cd35663033c0a5fb521b6b4d24c3b5a7618c8fbbf78ec67ea2ee7413fdc52055de3c087728562942017b58fd6d598b60ad2e67ce70a818c1b2c351cd4a97667309ec00a0ed1957efd3502114916649cc81ad6aaca8db08c44f9d740e06409dc9c811f452194c70a0df229bb5fb837e1b745e6769fb34bc24b07a44a9b3566a26988e68cab100c547ce5937e7ac0307e15a5b0f1ae0575f3b87a863bd7a6083d41e3d5a581170231bbe591554724ca58b3db475e140fedaea466c38721f562d689750e422318448c36db551da3cd1 0 18 0xb8000363a001103a0014133c00004ce0014146a001003d8014067202003c08004065a0000264000400e600c00c90088904a04d025300d8fa0c0353e83225cfa0c8963e8 4 0x12001800c18d020026021109 ∧
    K [436,164,12,570] (320 :: 424 :: 178 :: 546 :: X1) 240 241 0x2b3bff35cbc8cbf808ba1b63bfe3f66ae2e67b6b50a1bde7e1f67a01c8eb3f2d0845f204913d94c65e42a5de640edc32fbffc90c51884f1b222f09facf514baabf1216a86f942831ddc07cfaff9d175d6fc3fba0a40305b99d2e73893571e2ea63492cd6e735c0cd9045085dcf589dd36e4dcc0c2b2c65807d8e244b82d1a3e4e5a3112428dd5bae64a9c19b52589ea294710da020d68891aeb3994bce7577431253132f464ab22c790976008517db4caf2d9f476b48c012f8b06c3e65a2d9aad98fe68c8b93ccb2711ac7bb6cd0fc3c92b3610f3532f6f7afde2d5743296b5aea623457b82a0b5a0570235c11808d0989c84eb4b150e69732d6941ea28ea63e3b2f823a6dfc051b8cdb568ed5db473152b4288935c5d421e9ce0c6502cc652ad1c89ddc5280baa2b1b729e508cf4e04104537c3d81837be6f102676b59b4a81a125c4e0de1d6b68d414948c9fa6c1eb4d052d258b2207755f7b 0 16 0x90030036404e02b2806401ba001004a000401ac00000a680000235016008400040198000002b41140ae402200ed0030012404f01a300d83c0c0350f0 3 0x2f00800c015052008 ∧
    K [340,24,164,12,570] (436 :: 178 :: 546 :: X1) 240 241 0x146602d0f3756f3ba399b01e53b01a4b97ba090d0e6c6f0bd8feece4ba16f18cdc84c2be0cb61065ca04f7e17e8a529d55ced61020f05cf821e8d27355fab6a8779923b58ee94c7ca5d9c14acdfae606205f768a9fea6508ed5b89423aaa03b7e52be79bf449d479e724a03ef6e75050e6067a5ba3cda0dec08568d6f37b1fe6d6934f17585be710a5a214bf14ffdaed86cfb3ac8eb36820767346e34a73c88a6dd397daee5441d79c20b6a7edc289a1fee16b47074042f09c3e7fd506366eaefd4cf51dc637996c7390541f620bb82e52725857fd4f0bf9fd9d3699f865b184cca5c0dec619c1927f9c94390832da52b08e7abdc549d1d6a9c4321b494db77ecabc2a108bee5f8ebe487517515261d5a12ec69810f3a0f6213ece3b600e0d515dd6596b7581f42477d3150028f9157328de56b19dbf1fcd4 0 14 0xe822c00e6005010e800007f801e00a7008021da020007cc058010a02001a90088068789a02b300d83c248990f0322603c0c0350f0 4 0x12100600c09302000e04f012 ∧
    K [432,24,164,12,570] (340 :: 436 :: 178 :: 546 :: X1) 120 121 0x19367ce556783ea115725933dc8332032b47cb5f150fe1d403b327bb7d7f773aede176924ac38ffb66e554beaffb3c6734d779e98b5cd6dfa6620784802c70bec2883d65da8a09d7e483cb3210b6958ef091b1009f91f13e08b5be83fdf5affdaa7b350740155d4fe32022a5b4d04c99db1624ba63139ace84f0aa9c91c10cab146e4cce9700c5372441ce62fb5910852fe261970fc70a9dc1860dc07767dde5581b800357eb31f5bc8db1387b5a56026810ff7ec4b2973cdb343c6184f72260ce54e182cb901310d2339022e442fd87640967704405d7904f942f937ce10b3775da935c6de0bfb12341fdd16dec02b479b54306071a94d6d6985aebb31e6810d138adfff770d7b8ed8904a177252012fa56aa1474cce6c0a10568939c7e45d4d4574e5f32d3db17df553108f6e112e1ddf2984e003d6d 1 10 0xe800002f801e003b0000025a0000096000002c80000033011002cc036078300d41e3089b078 1 0xc049 ∧
    K [24,164,12,570] (432 :: 340 :: 436 :: 178 :: 546 :: X1) 10 11 0x138a865cd0cb300365ed56aaa5f5c447779f79ecd1758ef0f892ac2a7e0ea891d4b596a4f1c5af3db55966ab2e98a40b627b26fecd8e05c46258d4a78d273e3e9d8c13b7b5caa48a1a8925016cc28737d3631def5a8911cc68f89699b3f89d3298cf5cf91b446bd2355b7a9ce5222ae69fc09a015c0336fcaaa24839170ad2986fae301725d99544843ebd810371fb908244d767a9048a079644fc3fead693ba4fbdb7be3f03ce3da61 1 6 0xe0078016c000001700000064022005300d8028c03500a 1 0xc005 ∧
    K [282,154,164,12,570] (24 :: 436 :: 178 :: 546 :: X1) 26 27 0x39ab807158430fb54fcd4a032659c40a178caf82a0212874010961ebf4f104b82e589fd5c622af6c0e859e5670974bed6e21f372b48df969e5e96503db670130a6a4c62a983e2ad762fb0cc9e729254466258e9e43193e27732559d20670d885f6e88f06055c0f84d876796ce8e3d988524e2f3462b64202a6da852428d4f639f790d5cc2e141dc4524a1cf98e5fc7ee663ddbd89a9d4092a88a5ba311601d89445b6d5ffad037dd5d6166bda75aeda805fb72179dbf7a635066ca29f6f179071bd4e402aa454eab44 1 6 0x703fc011a000009e80e8020c03501a300d8068c89c01a 2 0x53006122010 ∧
    K [154,164,12,570] (282 :: 24 :: 436 :: 178 :: 546 :: X1) 48 49 0x13c2a9636c7897a02290176e29a332a6ff50177f784f8a89fa93d4ef363e63f097377495744f52a1a541ff2ec52761498418c2fb2dbdc047cefd471bd87039c99dbcc7e1d7b7f264c6344afa6e1785a58563fb543c4677f0dfebf6bb06dcf0f89aac87beb69350ce85ed002f7eff7691d278288f979bea741da5282f74f2c28850278f1f51437110ab70179143c7af8c8a5900791b3cb80f4ec7fe5620543cdb3ae9f83d7340cd29045461013adb1eb31a7dadfa98a217d7467db17ca928ba6330389594a4f18eb2da3ed3fb64cb7520319098133370877b568f99dc31e843f32725c8c2cafc071050e434cc1ffba4750994bda8a05e 1 4 0xb0000034c04400b300d80c0c035030 7 0x5300b12400205100305200812300300c00502000c ∧
    K [164,12,570] (154 :: 24 :: 436 :: 178 :: 546 :: X1) 27 28 0x201367ba8be11d2427d3c78360c5f45d594ab24dd711fe4f95c745ac4415f066acc5f9de39b2b8a81b5eea1c310d994578c81503af8765c97c4da3c4ec35e1cee0b99405ea17b415d144c5e1180c5b81ce204ff1dc41dbdcd2d4af4b3b4e4e3e87faa9a8bac03900e4d6de4e00b5740800073d2aa3cd726e2f8970601d2877709aaaf2c3e0fbe245b683ce335aaf499356c2ab3b33fb2299e28a2879d5bd0971a2fe38bb36bc610aba3f5d9672c5d7b4a09a70162c9febff32bb4977eda4a2150df34aefcf334a2b2bb776483f03833681 0 5 0x2f16e001b00000133016001300d406cc03601b 1 0xc005 ∧
    K [302,248,12,570] (164 :: 178 :: 546 :: X1) 1 2 0x5a18d46d1cea72e3e1b83e127ca138ca9d8e1ef93e4fa3e528cb53876988565495616abe1084e18a5e30a6a4f7ef96cdff27eaef975f994a54ac6d27c6549ca528ca7094a9 0 68 0x9235800648d50019235000648d30019234800648d10019234000648cf00192338004c8cd0019034c004a8cc0019232c00648ca0019232400648c80019231c00648c60019231400648c40019230c00648c200132304004d8c0001e8770007a8bf001ea2f8007a1db0019e2f400618bc001502fc007a8bb001e8768007a8ba001ea2e4007a1d9001862e0007a8b7001ea2d8007a8b5001922d0004c0c5001922cc007a8b2001ea2c4007a8b0001ea2bc007a8ae001e8760007a8ad001ea2b0007a1d7001ea2ac00648aa001922a400648a8001ea29c00648a60019229400648a4001ea28c007a8a2001ea284007a8a0001ea27c007a89e0016a27400640be001 0 0 ∧
    K [8,248,12,570] (302 :: 164 :: 178 :: 546 :: X1) 2000 2001 0x1d3f7818133dce324b193bb865f05a79655f6e71c4054469a9c5024484fb5074af0426012d89b3770b52a6bff2f87ac6a97d334df566b12df371ca97bccd9da64df88a7d5b50dddac4a63a3b8401ffed6c9cc683a421b667a92844d2b75e548f3b7addb8048bc12a657361105cc37c74d21f8e56dfcce59dfb3f461aa943ea09a317f66c381f856e6f35a348302f2104ee3cd61ef2bf7a2a9520152650ca843feb359baa2157882ec415eb21a42b05d75fb38b03d4072abb7c9d2037f4ea8ad2437fd65d235ed11006a1daa484a6fb7a18db929ff2a6420b63ac797324bfd29159da8eb0c40528944616ac9dde0958248e95b53c09207b6ef42ad363b9cc65bf60f0ee5f428374ecbb8e0b42140432cf82bc34300421f9506c56d5aad84baff181b5bcf92652058dfb2bb2fe15390cddf85ce5d9aaed19ab2d24c93eedf8fd2fc4c70f09c228bfa294dd09b1888b704013a835724c57f9f6266dfd73d7cec449947655c7719448eff8974b606b3fcbb5a86695902b73cc1006219fda008b131fc4c467ab4f84c70bc9324c785d86b031c30f657729269571e5bdb33487604e42c640b40a319a66a8755b6e605db997c696652006236006320c9c23704ba991db446d5918ab8aa030c1 0 39 0x28ea0166001401ea00500910000006800500ce00140136005007a022c00888e900608779508404d008883fc00628e8001a0000025c00000698000004a1dd28e0001402dc0050071022c004a0050046a39c01088e67d022395f4088e47d02238df4088e27d022385f40c0c57d022381f4088df7d022379f4088dd7d022371f4088db7d022369f4088d97d022361f4088d77d0 7 0x2f0061290061280091276ca126001125004021024) ∧
  (K [248,12,570] (8 :: 302 :: 164 :: 178 :: 546 :: X1) 48 49 0x1c9b2631b3311c65b9f14530f0731e2a590f507616ecb0b0bfa896be6a5ebcfca468adc5b2b07e417b4b43e4de086fab897616b054231d4d67d4c2dcf9f76137ef3acffeafde3767bbf187899e962dd7ed5771466f6fa21bd5f47753b6e5df3bc876ab3e6ca42e08ca24454d945522cbc5a457240231640a4a59359b39a1d9061b5cad83a2e38dd0d4d7d3ecc740004a32bb43c1c33d910984b5e77a7f22f7ebd2ff1e057f197ca384b281ae857ef4a5939e8a53f192949ce582eadb3baf95290ebe27fbd8fd128c90b0ebc5c20f1ae70cfdf42dd2c42cf76ec19bbbb11dfed8721f06272888adfefdb66aee2d9e52a09c264fd6e1bceb4ef8da164b3410df2e87c532291c9501ecae88324 0 9 0x2e8ee021e0078009608b00208778034a1dd002223b401248ec030323ac0c0c0c5030 4 0x12d00412c01812b02412a002 ∧
    K [420,320,300,12,570] (248 :: 164 :: 178 :: 546 :: X1) 4000 4001 0x2152d8b30bc044321c921646513ac3a5d366f75e1b74e9661a28399c31f3ffcd56a1c2e889659d0b0f1f60807eb757c21a083bfbc1b8a9f38e87ca79c4f529ed82582283dcb89c8bb76f946d8c644f4371bee494c21c0cbdf4ec7cb7c9545502dc341a749dc540a5c16bdc2cc8be03cfb3f42d6208f90164ec24c486d0908d367796662197429a76abbed1898be615d45e1b79f303121146714a0aed2c3124b96c9d9935c3dafcad8ddfa368c42f386a8b106e7a97685a7b8186a04f53af6d8d379aea85e669d1bba938a1b0342b0d4361c1ffbd63aa409953db9ffac9e41eaedfc120da0130f0687a0c305a6e2092ae79a2caa18f27603487cb37b216484fb8fc56372b78a79b21c85a5cbfe24f06a570d00a225994435c41f137b63aa6e8e3b8ca5dd0ce00a7be8e39e451769ad57ddbe6eaf4cd4a075f91bbb095d3200cee2bcc0f654251cb0d1006d2b02e2e82600ca90966ce10be67b0cfed73a03828bf17286e0edf526c7f391024a978820b6329aca1ba48b86960672ba3a8e99bfbe86fee62de2654856a6125dc54f552db477d6af728fe749dcf7425c56b2c25e2ffa4aac1112ead22af53af800630606bd3b4c97cec4ea347b350860b78ac851ee3376ad1261c8b58c03c643d88fb95459d1342fcde33c4ef13cb0e2f3370e5cbb8e3071 2 28 0xc429537f2020279be3f4dcba8fc927ba3ec3e0c000372623e937da0003728800083e4022fa0923e7e8248f8fa0923dfe8248f6fa0923d7e819029fa0923d3e8248f3fa0923cbe8248f1fa0e00ffe83803efa0923c3e83802afa0e00d3e838025fa0e00cfe8248effa0 0 0 ∧
    K [24,320,300,12,570] (420 :: 248 :: 164 :: 178 :: 546 :: X1) 1000 1001 0x80ef48406a837a662f0c012d38f1919b869d1d29fc954947a7b1777eea014c4877255ab3a0207eeaa7560c1949f9eaee5903ce147f6d9354ca312f8e197a0c4e4e21734d425aa89d3dc348e5648c899ee40f4a701bf0433f585a5798dadf9d5b8bb6b31aa948c088cca14adfbdb2932316476bbd3471c37765f933ba9b1dc2fb8cdb279517aec0f40351ea5df7b5e98808593e3870e2942b40e4dbcff15747be67d5cfb24a8327cc87f64de0d0fa94c6650330f007a221abff8def26426a6e10ce43299b6047725c796bd7ea75983767edb1a7f302efc08f116c1df40e0845ddd73988a19d7bb3f9124ebcdf9570593665161777067d29f24b337d02ee79d180d1e250e7e677fcc734b01ac3b51d560a85bfdc1ae7b483c2e3ae627f6b4fb556c5e886a6732dfda7e602563175f2d8d8b72974bb98ea605ff9a1b7237e7addb194e998b1ccbd087352e37fbf3ceb821e29c7682efdbc6f33f1783c82338029d3f8cedf1bbf0640fcf8ca692f8a3ac76cb729f32ef215dc9788905464a2bf9d447272503d9a3382f6f9a7b0daa3aa0ae5a7192cb4d0feec9a741 2 19 0x4001089a8014226602d0565801415a40f206a18030225403a033900b41ac600101a480043bb20440a2e0440227803f3e8e00f8fa3802a3e8e00d0fa190293e8e0094fa380333e8 2 0xd13f12e032 ∧
    K [320,300,12,570] (24 :: 420 :: 248 :: 164 :: 178 :: 546 :: X1) 29 30 0x184c07d870cec6eb7e0863e422b6c6efa2ee85de9a5b6d608c789d9d5637fdd4642615f2153fb926a9ef0e40d0d224abd3c92fcaa1bd42cd9498e9e21f40ab8b143b5d0c95bb09df35b8a5337096f01900e182c655310f3c5d415c1c95f1dfb7c5460dd6c90a5ca87f39d242ab52428c8033a50cd23f1dd018cdfaf0f6dac43c5cd30e4d9b26a4f541e503eb7aedf53e8d8238c8f9a4e3d00511b5c55ad059369df3e10e2d2f2ff0db4ea95a4ba7a9865b044c675378160ee4427e19bc9b4065604488d1d54d51714fb72156f24599d6cb19e5f38db 2 9 0x2e0c400318030027802a01de00d0077802501de00cc077803f01de00f8075902901d 0 0 ∧
    K [282,168,300,12,570] (320 :: 248 :: 164 :: 178 :: 546 :: X1) 14 15 0x1739e7b5e97b7d38d3721a0ebdab8b2b01b728f2e4d5edc648103db11dcd459cec8194c14a5a9fe8db5791956b792666ce29e63c38eff849910e672668e3c3397ae9f01d022ec2dc964b2f086151c068a8ec23a211f11d9c90cf5bee10a9086dfe67c468c224089221b68f23c0cdf0b75d17813d67485e960830fc5a738bfb7204ad5a5fdd5cf7724d40a89221ea6b358f0d9927db53e74c788ee249bab5ecd41ed0e85a078794eea53bff4969c5c0db48744593a924aa1226dc11f2345d55988016d74 2 32 0x92440038c90f00e32438038c90d00e9243003a490b00e9242803b890900ee045c03b808e00e4823403ad90800e640a403b890700ee241803b890500ee2410039205f00ee045803b80c200e4845403b811400ee240c03b890200ee240403b890000ee00a803b803400ee23fc03ae8fe00ee009403b803300e 0 0 ∧
    K [154,168,300,12,570] (282 :: 320 :: 248 :: 164 :: 178 :: 546 :: X1) 360 361 0xac66ed7a8ed1fcd44b1a6fb80e61ee33287dca213028a1168bea11f42beaad1e287efc206cac2e1c27f5c2b5cc00e084a494eb7c66cd0fb3f3a945188df07457860f4ea5a3ff7fe15cf1d26b0261cb48f227d2d8b633eaeda296b12021472152e26a7c458899fc1b1a3f594aac6dcf5178aefe943755555f8d1a92e1f861f7540e00264cc2ad618557813187ed4d1225fc7b67733a311d6a8fb442392d78f87f1c378039df664bae46819af048b00077cb0538a0b2ee7ae8fd4e18fb1a617d71c0ebdfa062d372fa84ffcd0da9c8c2692e6b0cd684cef6a6e7dd52fca0f0f6ffcc27542dca159110690a296c082260e8caddcf3b7697d1c9cd5d6eaaed73f3f216f47491ffa5de9fa1f1b3f5e5ad68ec81233171d138e6772435f3063866be2e9865b6c18436124caa9cb1d4fc640a9d21c429ffe2b7d21df6cadb0264833bd9623fbc8807d08de985e473af 0 34 0x9c340071d914035e244c3d36912035a8168026901600ae2444094c1e8168e00fc5a3803e1689079c5a0c1e6168307945a121e4168e045c5a3802a168e00d05a3808e168482345a0c1e3168307885a241e1168640a45a38025168e00cc5a1208e168487805a3808d1684877c5a1205f168e04585a380c2168484545a38114168 0 0 ∧
    K [168,300,12,570] (154 :: 282 :: 320 :: 248 :: 164 :: 178 :: 546 :: X1) 18 19 0x3911a0c7e333c3845f8176abff42e23f179cd8bda0e24a817a0b07a8c11fc61dc82f3f67732b0595bf01e4e2737dcc16674ad40308c564bca08f31fd7b2b88987b88fa31b967c8ff7820c68d871c60fa5e0b1a8b45626d54cdb218407be9d65b9cf8ec90f43d85bf98ceadb8e0d629102ba96aa46e1c40000041b74357835c8f4fca8cd67bf5c0afafb484a09848d74c426652f9ff8a762b47d28baecf0b8989ac293081b91a776afd7389259fd0a90a2834d2abb55b09ad8531b89efba9954791985 2 29 0x60086c018014c1e8012e00fc04b803e0129079c048c1e60123079404921e4012e045c04b802a012e00d004b808e01248234048c1e30123078804a41e1012640a404b8025012e00cc049208e0124878004b808d0124877c049205f012e045804b80c20124845404b8114012 0 0 ∧
    K [326,300,12,570] (168 :: 320 :: 248 :: 164 :: 178 :: 546 :: X1) 8 9 0x4c979c5cb91a720f240e573395befea33f4058f66be9682bb07d88aa976e2187e9f4a99c5f68af36e18af45c677969cac00bcd810d212c8445dcac613b79ad00a8df07cbe8804b3ba90a5dd0c1a46b9e1dbdb13b99dea0238e7924407c4472d879055419ccbbf861d3f86982bf203e3cf7ebc3781106bc77436866f4da27ae53ee97bd4c845ae17c42442867cc 0 8 0xe0078017802a008e00d00238033008e00fc023803e008924540219029008 1 0x12f001 ∧
    K [300,12,570] (326 :: 168 :: 320 :: 248 :: 164 :: 178 :: 546 :: X1) 18 19 0x16f986641395dfe2f2227dcadb9fcc0b9ae9f1ad193c05967937b22099e6ac04cf63749fbaec2c58674861ccdde823536b463b42839873c8afa65a1b17350ce5663c949373b5148502ac30465d4c48c19145e768bbeb18ebd53de6697c466369caa1f142ebcdcba918e5a225a0f2d2c7de8eabd2068c92b6434827fcfaf81bf3c44f24ec6d3f2fffda421f04fe85e60cb5c452cc2fadc912cea4a5c99ab780891c423fa944548b1fb39ebfd0 2 9 0x1500600140018007803f012e00f804b802a012e00d00499029012e009404b8033012 0 0 ∧
    K [589,321,12,570] (300 :: 248 :: 164 :: 178 :: 546 :: X1) 3 4 0x14c30cd1498c30631752df2c3acd2e70c8fe70c368f6cb0cd5933c13853ee83cf511c98452d2fc19f34c504219f1460421491830ce14948e34194905b24b2493c35732ca34da49149683ac5ecd3655971d54f397d9eba5964775d8452d13851493dd1d1dcd0910c74424860473421410850c32c5089041 0 14 0xb410000640590013246800649190039246000ef1d90039046000ef1da003bc75c00e4917003bc76000ef1db0039245800ef1dc003 0 0 ∧
    K [2,321,12,570] (589 :: 300 :: 248 :: 164 :: 178 :: 546 :: X1) 6 7 0x15c1601e1086c07c51d5e113f40ec6fc1c7613f08fc3db196e25b7c262734e3a91d66ddd629ba45d06e448ed04f220ca1b8e336a0b66e5c548db76f5dde173ffcf73123366e77294363f3dcf4d28008bbb510913b3f6e9479fd3ec17268278e6cbb69734b6fbad985e7df889d58b5d41f554d71d5fe5c9e90a5c415fcceaac0d96a3 0 8 0x9053000ed0400030a46c01820b5006907a401a41b80069046001b802b006 1 0x54001 ∧
    K [321,12,570] (2 :: 589 :: 300 :: 248 :: 164 :: 178 :: 546 :: X1) 2 3 0x11c4a7f45c4306fdefa4a3b440f2dc3deea75be3d11f224a200f45ede18dc760752ac21c67d8d867c90a68bd1fef2be94d027ec412a6fee2f7a36c606c7f692915d4a31a038cd925aad634fa7c9b7d92456bbc4d79388 5 2 0x9046000a41e9002 1 0x54001) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g2 : (K [420,22,12,570] (321 :: 300 :: 248 :: 164 :: 178 :: 546 :: X1) 11 12 0x55172db617b7fd8ef077f6f550e3b0e959e9e6b949d78b433923aed55f7cd2a454866077b1b605161f7460426fa51a7347998483b745ec8ef285c34c27960bd6270f3b82f0f2311a8852ab71a7a5af3061681b9cf356f8a4553cda248c3dd6307eccf89e2fa9553f9707def4244599e0dfe66c20297382d328e20ef1089fb8f75df967ee29799b5a8453298500873e8624127cc536df9971a0c1 0 13 0xc0000029014002ee92300b9022802ee18000bba48802ee92100b9008802ee92000bba47c02ee91e00bba47402cc91c00b 0 0 ∧
    K [22,12,570] (420 :: 321 :: 300 :: 248 :: 164 :: 178 :: 546 :: X1) 7 8 0x62c980897a500892e1d1092a268890a5d0b708a44c7a243f899e23fc77438f98fca3c79aa554892c994a19e644791a9c08f627838f4c5df96725dd8e52c48891e3dcfc5e6473f22f8ba602df0ae91e58a12ea4879d1e53b6eabe798fe2968f3ec40a90c1e7890e35f92025c8862e5c711941470f0e3408f221c3a10c1c78e 0 1 0x2602d001 0 0 ∧
    K [12,570] (22 :: 321 :: 300 :: 248 :: 164 :: 178 :: 546 :: X1) 96 97 0xd256d3787649d739bec6a5c6d6ec1207493aaa9b2cb5b261ac8d56badcdfb0d6487c94a8890d7920a421241c7ed4845d89e91a409a30c52b90ee9587effa547559ae2d47c07df0c8ce33f508eb903a9df3d3c3db852d89db4bf49f72201bd3ae543da4ee8598bd935578b746795562149fcaa792f33205c9c6d12ecf69bd5e239e4fc3be089bdcaae25cb70ff5f6abde4846844c1de28ec4656ff125a941b141bbcc26916609c8d5619cc32d1e65e9f5408865ee8babc20931a6b5d90243d05a77cd4e9eab331ba66ebd4b11476ef7a24975ea2c82f2c496c3f787c1f9d65a9bf3f34d376212808dc4e09f70243 0 2 0x83900182006006 0 0) := by decide +kernel

theorem root5 : Claim [450] (9 :: 475 :: 14 :: 176 :: X0) :=
  (branch 263 (branch 157 (branch 22 (E g0.1.1)
 (E g0.1.2.1))
 (branch 245 (E g0.1.2.2.1)
 (E g0.1.2.2.2.1)))
 (branch 301 (branch 253 (branch 534 (E g0.1.2.2.2.2.1)
 (branch 377 (E g0.1.2.2.2.2.2.1)
 (branch 304 (E g0.1.2.2.2.2.2.2.1)
 (branch 129 (E g0.1.2.2.2.2.2.2.2.1)
 (branch 27 (E g0.1.2.2.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.2.2.1))))))
 (branch 1 (branch 3 (branch 153 (branch 269 (branch 159 (E g0.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 317 (branch 515 (E g0.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 490 (E g0.2.1.1)
 (E g0.2.1.2.1)))
 (E g0.2.1.2.2.1)))
 (E g0.2.1.2.2.2.1))
 (branch 13 (branch 697 (E g0.2.1.2.2.2.2.1)
 (branch 260 (E g0.2.1.2.2.2.2.2.1)
 (branch 5 (branch 443 (E g0.2.1.2.2.2.2.2.2.1)
 (branch 116 (E g0.2.1.2.2.2.2.2.2.2.1)
 (branch 423 (E g0.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.2.2.1))))
 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.1))))
 (branch 10 (branch 452 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 258 (E g0.2.2.1.1)
 (branch 246 (E g0.2.2.1.2.1)
 (E g0.2.2.1.2.2.1))))
 (branch 27 (E g0.2.2.1.2.2.2.1)
 (branch 22 (branch 124 (E g0.2.2.1.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.1))
 (branch 429 (E g0.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.1)))))))
 (branch 320 (branch 244 (branch 154 (E g0.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 165 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 442 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 326 (E g0.2.2.2.1.1)
 (E g0.2.2.2.1.2.1)))
 (branch 318 (branch 602 (branch 29 (E g0.2.2.2.1.2.2.1)
 (branch 154 (E g0.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.1)))
 (branch 4 (E g0.2.2.2.1.2.2.2.2.2.1)
 (branch 11 (E g0.2.2.2.1.2.2.2.2.2.2.1)
 (branch 326 (branch 26 (E g0.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 129 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))))))
 (branch 260 (branch 304 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 29 (E g0.2.2.2.2.1.1)
 (E g0.2.2.2.2.1.2.1)))
 (branch 4 (E g0.2.2.2.2.1.2.2.1)
 (branch 124 (E g0.2.2.2.2.1.2.2.2.1)
 (branch 442 (E g0.2.2.2.2.1.2.2.2.2.1)
 (branch 20 (E g0.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.1)))))))))
 (branch 8 (branch 432 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 105 (branch 318 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 428 (branch 463 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 583 (branch 10 (E g0.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.1.2.1))
 (branch 260 (E g0.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.1))))))
 (branch 244 (branch 15 (E g0.2.2.2.2.2.1.2.2.2.2.1)
 (branch 306 (E g0.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.1)))
 (branch 25 (branch 20 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 12 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 62 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))))))
 (branch 487 (branch 26 (branch 156 (branch 246 (E g0.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.1.2.1))
 (branch 318 (branch 60 (E g0.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.1))
 (branch 611 (E g0.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 168 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))))
 (branch 85 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 713 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 260 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 260 (branch 179 (branch 242 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 315 (E g0.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.1.2.1)))
 (branch 437 (branch 719 (branch 26 (E g0.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.1))
 (branch 258 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
 (branch 269 (branch 442 (branch 318 (branch 435 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 466 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 1 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 13 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 158 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.1.1))))
 (branch 304 (branch 15 (E g0.2.2.2.2.2.2.2.2.1.2.1)
 (branch 17 (branch 1 (E g0.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.1))
 (branch 310 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 28 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 1 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))))
 (branch 572 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 170 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 26 (branch 258 (branch 15 (branch 246 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.1.1))
 (branch 4 (branch 28 (branch 1 (E g0.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 586 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 242 (branch 534 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 302 (branch 2 (branch 250 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 24 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (branch 310 (branch 340 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 2 (branch 438 (branch 442 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 172 (E g0.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.1)))
 (branch 442 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
 (branch 250 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))))))
 (branch 306 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 246 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 62 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 616 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 414 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 340 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.1))))))))
 (branch 719 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))))
 (branch 164 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 310 (branch 158 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 600 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 90 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 60 (branch 248 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 3 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 509 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 326 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (branch 4 (branch 158 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))))))))))
 (branch 600 (branch 242 (branch 16 (branch 595 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 332 (branch 85 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 521 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 461 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 340 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 701 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 614 (branch 464 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 493 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (branch 27 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))))
 (branch 129 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 28 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))))))))))
 (branch 18 (branch 116 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 56 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 13 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 421 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 697 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 267 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 595 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 521 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 458 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 307 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 170 (branch 212 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 701 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 320 (branch 146 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 435 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 92 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 368 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))
 (E g1.1.1))))))))))))
 (branch 6 (branch 85 (E g1.1.2.1)
 (E g1.1.2.2.1))
 (E g1.1.2.2.2.1))))
 (branch 56 (E g1.1.2.2.2.2.1)
 (branch 619 (E g1.1.2.2.2.2.2.1)
 (branch 320 (branch 743 (E g1.1.2.2.2.2.2.2.1)
 (branch 2 (branch 27 (E g1.1.2.2.2.2.2.2.2.1)
 (branch 172 (E g1.1.2.2.2.2.2.2.2.2.1)
 (branch 697 (E g1.1.2.2.2.2.2.2.2.2.2.1)
 (branch 85 (E g1.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.1.2.2.2.2.2.2.2.2.2.2.2)))))
 (branch 4 (branch 421 (branch 616 (E g1.2.1.1)
 (E g1.2.1.2.1))
 (branch 15 (branch 29 (E g1.2.1.2.2.1)
 (E g1.2.1.2.2.2.1))
 (branch 85 (E g1.2.1.2.2.2.2.1)
 (branch 62 (E g1.2.1.2.2.2.2.2.1)
 (branch 92 (E g1.2.1.2.2.2.2.2.2.1)
 (branch 60 (branch 152 (E g1.2.1.2.2.2.2.2.2.2.1)
 (branch 146 (E g1.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.2.2.2.2.1)))
 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.1)))))))
 (branch 1 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.1.1)))))
 (branch 16 (E g1.2.2.1.2.1)
 (branch 315 (E g1.2.2.1.2.2.1)
 (E g1.2.2.1.2.2.2.1)))))))
 (branch 3 (branch 421 (E g1.2.2.1.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.1))
 (branch 18 (branch 157 (E g1.2.2.1.2.2.2.2.2.2.1)
 (branch 308 (branch 27 (E g1.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 15 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 258 (branch 438 (branch 74 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (E g1.2.2.2.1.1))
 (branch 29 (E g1.2.2.2.1.2.1)
 (branch 88 (E g1.2.2.2.1.2.2.1)
 (E g1.2.2.2.1.2.2.2.1)))))))
 (branch 614 (E g1.2.2.2.1.2.2.2.2.1)
 (branch 306 (E g1.2.2.2.1.2.2.2.2.2.1)
 (branch 27 (E g1.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.2.1)))))))))))
 (branch 19 (branch 23 (branch 29 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 303 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 15 (branch 122 (branch 154 (branch 10 (E g1.2.2.2.2.1.1)
 (branch 323 (E g1.2.2.2.2.1.2.1)
 (branch 600 (E g1.2.2.2.2.1.2.2.1)
 (branch 655 (E g1.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.1)))))
 (E g1.2.2.2.2.1.2.2.2.2.2.1))
 (branch 304 (E g1.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 29 (branch 71 (branch 625 (branch 483 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 26 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))
 (branch 17 (branch 310 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 26 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.1.1)))
 (branch 174 (E g1.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.1.2.2.1))))
 (branch 329 (E g1.2.2.2.2.2.1.2.2.2.1)
 (branch 168 (branch 154 (E g1.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 269 (branch 6 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 87 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 317 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 435 (branch 159 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 12 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 449 (branch 421 (branch 24 (E g1.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.1.2.1))
 (E g1.2.2.2.2.2.2.1.2.2.1))
 (E g1.2.2.2.2.2.2.1.2.2.2.1))))
 (branch 2 (E g1.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.1)))))))
 (branch 18 (branch 565 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 499 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 22 (branch 430 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))))
 (branch 24 (branch 442 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.1.1))
 (branch 421 (E g1.2.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.1)))))))
 (branch 172 (E g1.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 317 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 449 (branch 592 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 242 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
 (branch 242 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 302 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 266 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 11 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 24 (branch 426 (E g1.2.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.1))
 (E g1.2.2.2.2.2.2.2.2.1.2.2.1)))))))))))))))

theorem root6 : Claim [546, 570] X1 :=
  (branch 8 (branch 168 (branch 280 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 178 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 284 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))
 (branch 294 (branch 252 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 268 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))
 (branch 252 (branch 424 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 164 (E g1.2.2.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.1)))))
 (branch 154 (branch 448 (branch 420 (branch 318 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
 (branch 438 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
 (branch 162 (branch 26 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 164 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 294 (branch 252 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 280 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.1)))
 (branch 252 (branch 24 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.1))
 (branch 448 (branch 254 (branch 328 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 268 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 12 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))))))))

theorem root7 : Claim [12, 570] (546 :: X1) :=
  (branch 178 (branch 438 (branch 298 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 10 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 695 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 562 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (branch 434 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))))))
 (branch 24 (branch 420 (branch 548 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 312 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
 (branch 318 (branch 38 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 300 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 316 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 250 (branch 665 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.1))))
 (branch 420 (branch 562 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 665 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 318 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))))
 (branch 217 (branch 332 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 302 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
 (branch 332 (branch 324 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 300 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))))))
 (branch 164 (branch 436 (branch 424 (branch 26 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1))
 (branch 320 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
 (branch 24 (branch 340 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 432 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
 (branch 154 (branch 282 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 248 (branch 302 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 8 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 300 (branch 320 (branch 420 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 24 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 168 (branch 282 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 154 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 326 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))
 (branch 321 (branch 589 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 2 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 22 (branch 420 (E g2.1)
 (E g2.2.1))
 (E g2.2.2)))))))

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H3

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H3 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2.H3 := by
  intro N d b bd rev tri anti isl fit gr pat av ex
  have h : Hyp d b := by
    refine ⟨bd, ?_, tri, anti, isl, fit, fun x => (gr x).trans (by decide +kernel)⟩
    intro x y hxy
    have h1 := rev x y hxy
    have h2 := bd x y hxy
    have h3 := bd y x hxy.symm
    omega
  obtain ⟨c, hc⟩ := conf h
  have n1 : ¬ Oc c [450, 176] :=
    noc h hc av _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n2 : ¬ Oc c [450, 14] :=
    noc h hc av _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : ¬ Oc c [450, 475] :=
    noc h hc av _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n4 : ¬ Oc c [450, 9] :=
    noc h hc av _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a0 : ∀ v ∈ X0, ∀ x, c.ix x ≠ v := fun v hv => absurd hv List.not_mem_nil
  have key : N < LIM := by
    by_cases n5 : Oc c [450]
    · refine normP (Y := [9, 475, 14, 176]) root5 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n5 a0 ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨_, by decide +kernel, n4⟩
      · exact ⟨_, by decide +kernel, n3⟩
      · exact ⟨_, by decide +kernel, n2⟩
      · exact ⟨_, by decide +kernel, n1⟩
    have a1 : ∀ v ∈ X1, ∀ x, c.ix x ≠ v := orb n5 (by decide +kernel)
    by_cases n6 : Oc c [570, 546]
    · refine normP (Y := []) root6 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n6 a1 ?_
      intro y hy
      exact absurd hy List.not_mem_nil
    by_cases n7 : Oc c [570, 12]
    · refine normP (Y := [546]) root7 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n7 a1 ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl
      · exact ⟨_, by decide +kernel, n6⟩
    exfalso
    obtain ⟨F, hF, o⟩ := oc_of h hc ex [[450], [570, 546], [570, 12]] (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact n5 o
    · exact n6 o
    · exact n7 o
  rw [show LIM = 58 by decide +kernel] at key
  omega
