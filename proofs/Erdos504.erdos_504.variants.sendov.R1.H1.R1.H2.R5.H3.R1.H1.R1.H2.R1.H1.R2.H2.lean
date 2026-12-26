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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H2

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

def co0 : List (List (List ℕ) × ℕ) := [([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,128],[18,77,138,377],[47,107,137,196,286,376],[158,338,457,487,637,667],[200,260,290,429,529,589]],0x520540534564634624614514431), ([[0,30,60,90,120],[2,61],[14,73,103,134,373,403],[18,77,107,138,377,407],[20,49,79,109,349,379,409],[24,83,144,383],[26,56,85,115,146,205,235,385,415],[32,62,92,122,181,241,271,332,361,362,392,422,582,631,691,721],[50,140,169,199,229,350,440,510,570,612,649,679,690],[168,228,348,408,467,473,497,503,557,647,677,737],[192,252,331,421,581,630,702,732],[222,282,312,372,402,498,521,533,551,563,593,611,623,642,660,672,678,701,731,755]],0xa80a78a07790a909606808b0b688368038707a0a60790950843b484936939a6a96a799759479b4b244525727828424a27627959b5b255a2a12a71a677969377139b7947482321b94a14a48ab7ab69b6b265125717853922a19b0936b92ab19b3ba9847), ([[0,30,89,90,120,209,299,389],[4,33,63,93,124,333,363,393],[6,126],[22,142],[34,183,334,633],[172,285,315,352,471,501,555,584,614,615,651,681,693,723,735],[194,224,314,464,470,488,494,500,553,583,613,644,650,668,674,680,751],[241,350,440,691],[254,284,423,523,524,554,632,662,704,722,734]],0x650530360650580870740764640674847714724732342683452412840450645684786845864543514), ([[150],[384],[497]],0x210), ([[150],[204],[497]],0x210), ([[150],[474],[497]],0x210), ([[150],[497],[654]],0x210), ([[150,330,479,509,563,623,641,659,689,701,731],[263,293,342,432,592,713],[275,305,461,491,545,574,604,653,671,725,743]],0x210), ([[150],[497],[575]],0x210), ([[240],[282],[456]],0x210), ([[150],[432],[491]],0x210), ([[0],[9],[19],[312]],0x321301), ([[0],[360],[461],[628]],0x320210), ([[240],[252],[456]],0x210), ([[0],[4],[151],[440]],0x320210), ([[30,179,209,239,323,479,509,622,659],[150,210,330,390,455,461,485,521,545,551,563,569,623,641,660,689,701,731,743,749,755],[156,629],[355,445,515,575,617,654,684,695]],0x310320312301120), ([[0],[9,39,68,98,99,129,188,218,278,308,368,398],[14,43,73,103],[69,248,369,698],[164,277,307,344,463,493,547,576,606,607,643,673,715],[176,236,356,416,475,517,559,565,655,697,727,745],[230,320,476,500,506,619,656,674,680,686,751]],0x650630613341401420450530350543452651560564), ([[60],[268],[485]],0x210), ([[240],[337],[487]],0x210), ([[0,30,89,90,120,209,299,389],[14,43,73,103],[158,338,457,487,541,601,637,649,667,709,721,739],[170,200,230,469,529,553,559,613,650,668,680,751],[172,232,471,477,501,561,567,615,682,735,753],[196,226,286,316,525,555,585],[255,285,424,584]],0x621652251542462532502651641560540652632561654), ([[0],[3],[150],[158]],0x310120), ([[0,89,120,389],[150,180,210,330,360,390,479,521,539,551,563,569,611,623,630,659,678,701,719,731,749,755],[240,349,439,690],[241,350,380,410,440,511,571,691],[252,282,331,421,581,702,732],[324,450,480,660]],0x310321352513150140351421452251542), ([[240],[480],[487]],0x210), ([[0],[248],[260],[483]],0x320310), ([[60],[268],[509]],0x210), ([[240],[481],[684]],0x210), ([[240],[481],[636]],0x210), ([[0],[158],[440],[450]],0x320310), ([[0],[64],[248],[483]],0x320310), ([[240],[487],[521]],0x210), ([[150],[438],[636]],0x210), ([[0],[3],[252],[479]],0x310120), ([[240],[487],[551]],0x210), ([[150],[384],[491]],0x210), ([[240],[487],[636]],0x210), ([[240],[487],[684]],0x210), ([[150],[438],[648]],0x210), ([[150],[438],[666]],0x210), ([[150],[438],[738]],0x210), ([[150],[359],[491]],0x210), ([[240],[487],[660]],0x210), ([[240],[337],[481]],0x210), ([[0],[249],[360],[455]],0x310120231320), ([[150],[252],[456]],0x210), ([[0,30,89,90,120,209,299,389],[36,155,156,185,215,329,455,485,628,665],[60,180,269,270,360,599,719],[77,107,256,286,377,407,706,736],[178,208,238,322,478,508,621,658,688],[197,257,287,336,426,526,586,635,707,737],[348,408,438,539,569,598,647,749]],0x432462634423362352302412463453251653513561625), ([[0],[7],[166],[259]],0x321302), ([[0,89,120,389],[31,121,150,180,210,330,360,390],[50,140,350,440],[151,324,331,450,480,623,630,660],[158,301,338,457,487,600,637,667],[240,690]],0x321201251541431524130), ([[150],[371],[491]],0x210), ([[0],[243],[248],[483]],0x320310), ([[60],[281],[455]],0x210), ([[0],[260],[422],[457]],0x321301), ([[240],[487],[666]],0x210), ([[240],[487],[755]],0x210), ([[0],[250],[291],[497]],0x210231), ([[0],[10],[153],[459]],0x320310), ([[240],[337],[498]],0x210), ([[360],[461],[718]],0x210), ([[360],[461],[598]],0x210), ([[360],[461],[538]],0x210), ([[150],[282],[456]],0x210)]

def co1 : List (List (List ℕ) × ℕ) := [([[150],[252],[281]],0x210), ([[150],[281],[438]],0x210), ([[150],[246],[438],[497]],0x321301120), ([[0],[159],[175],[506]],0x320210231302), ([[150],[204],[491]],0x210), ([[150],[263],[491]],0x210), ([[60],[311],[455]],0x210), ([[240],[282],[480]],0x210), ([[150],[252],[540]],0x210), ([[150],[252],[738]],0x210), ([[150],[252],[648]],0x210), ([[0],[6],[151],[156],[172],[178],[503]],0x532513541503320362), ([[150],[312],[456]],0x210), ([[30,179,209,239,330,659],[173],[203,233,293,323,383,413,509,514,544,562,574,592,604,622,641,653,671,683,689,743,754],[262,292,341,401,431,532,591,640,712,742],[454,460,466,472,478,484,490,496,502,508,550,556,568,634,646,652,658,664,670,676,682,688,724,730,736,748,753]],0x432412402210312410), ([[0],[3],[150],[252]],0x310120), ([[150],[389],[491]],0x210), ([[60],[156],[497]],0x210), ([[150],[419],[491]],0x210), ([[150],[491],[700]],0x210), ([[0],[3],[158],[439]],0x310120), ([[0],[248],[358],[513]],0x210230), ([[0],[159],[457],[626]],0x320310120), ([[0],[7],[259],[436]],0x321302), ([[0],[7],[162],[455]],0x310120), ([[0],[5],[247],[445]],0x320210130320), ([[0],[9],[175],[241]],0x320210), ([[360],[455],[610]],0x210), ([[0],[10],[80],[303]],0x320310), ([[0],[153],[506],[741]],0x320310), ([[0],[153],[506],[639]],0x320310), ([[0],[153],[189],[506]],0x320210), ([[360],[456],[612]],0x210), ([[150],[211],[252]],0x210), ([[150],[252],[349]],0x210), ([[150],[384],[604]],0x210), ([[0],[9],[175],[613]],0x320210), ([[150],[162],[456]],0x210), ([[150],[252],[636]],0x210), ([[150],[252],[666]],0x210), ([[150],[276],[491]],0x210), ([[0],[8],[66],[162],[487]],0x320210240412), ([[150],[468],[491]],0x210), ([[0],[248],[483],[506]],0x320210), ([[0],[5],[158],[422]],0x321201), ([[0],[7],[259],[346]],0x321302), ([[150,330,479,509,623,659,689,701,731],[263,293,342,402,432,533,592,713,743],[461,467,473,491,497,545,551,557,563,641,653,671,725,755]],0x210), ([[0],[172],[483],[506]],0x320210130), ([[0],[3],[252],[439]],0x310120), ([[60],[268],[455]],0x210), ([[60],[455],[610]],0x210), ([[0],[8],[600],[628]],0x310120), ([[0],[155],[622]],0x210), ([[150],[263],[617]],0x210), ([[0],[46],[320],[440],[466],[605]],0x520542432413301), ([[0],[43],[158],[248],[497],[615]],0x520542432413301), ([[0],[10],[155],[439]],0x321201), ([[240],[252],[480]],0x210), ([[0],[82],[388],[508]],0x320310), ([[0],[5],[457],[462]],0x321201), ([[0],[80],[176],[436]],0x321301)]

def co2 : List (List (List ℕ) × ℕ) := [([[0],[158],[303],[372]],0x321201302), ([[60],[281],[509]],0x210), ([[240],[337],[474]],0x210), ([[150],[281],[478]],0x210), ([[150],[371],[478]],0x210), ([[150],[191],[478]],0x210), ([[360],[456],[582]],0x210), ([[150],[384],[532]],0x210), ([[150],[305],[371]],0x210), ([[150],[349],[438]],0x210), ([[0],[150],[250],[440]],0x321301), ([[0],[252],[429],[464]],0x321201), ([[0],[84],[150],[440]],0x321302), ([[150],[432],[467]],0x210), ([[150],[354],[474]],0x210), ([[150],[474],[653]],0x210), ([[150],[474],[671]],0x210), ([[150],[162],[186]],0x210), ([[150],[162],[636]],0x210), ([[0],[5],[153],[155],[447]],0x420210140431403), ([[0],[8],[162],[186],[487]],0x430320310), ([[0],[8],[162],[487],[636]],0x430420410), ([[150],[491],[599]],0x210), ([[150],[186],[491]],0x210), ([[150],[491],[636]],0x210), ([[150],[491],[648]],0x210), ([[150],[491],[575]],0x210), ([[150],[491],[726]],0x210), ([[150],[491],[654]],0x210), ([[150],[474],[491]],0x210), ([[150],[491],[498]],0x210), ([[0],[9],[162],[426]],0x321201), ([[240],[428],[456],[461]],0x321301120), ([[0],[9],[88],[445]],0x320310), ([[0],[3],[252],[509]],0x310120), ([[60],[251],[455]],0x210), ([[240],[474],[497]],0x210), ([[270],[474],[497]],0x210), ([[0],[168],[260],[466],[605],[717]],0x421432231352502), ([[0],[168],[260],[466],[537],[605]],0x521532231342402), ([[150],[439],[478],[617]],0x310120), ([[60],[156],[623]],0x210), ([[0],[4],[162],[252],[286],[501],[619]],0x620652532543413403), ([[0],[4],[162],[196],[252],[501],[619]],0x620652542534413403), ([[0],[4],[162],[252],[501],[585],[619]],0x432453503523462602512), ([[0],[4],[162],[252],[501],[525],[619]],0x432453503523462602512), ([[0],[4],[162],[252],[364],[501],[619]],0x620652532543413403), ([[0],[4],[162],[252],[394],[501],[619]],0x620652532543413403), ([[0],[4],[88],[260],[440],[466],[605]],0x653623302312241625602642412402), ([[0],[153],[158],[294]],0x310120321), ([[0],[259],[506],[624]],0x320310120), ([[180],[440],[468],[473]],0x321301120), ([[150],[245],[263]],0x210), ([[0],[267],[484],[509]],0x321301320), ([[240],[380],[482],[487]],0x320210130), ([[0],[7],[360],[455]],0x320310), ([[210],[274],[366],[622]],0x320312201301), ([[0],[267],[454],[479]],0x320210), ([[240],[457],[480]],0x210), ([[0],[180],[420],[440]],0x321301)]

def co3 : List (List (List ℕ) × ℕ) := [([[0],[2],[245],[622]],0x321302), ([[0],[248],[519],[610]],0x321201), ([[0],[180],[440],[474],[610]],0x421432413421201), ([[0],[7],[455],[478]],0x320210), ([[0],[31],[252],[301]],0x320310), ([[360],[456],[593]],0x210), ([[360],[456],[533]],0x210), ([[150],[371],[467]],0x210), ([[0],[46],[260],[306],[440],[466]],0x432352542543514401), ([[0],[43],[172],[248],[428],[497]],0x432452534532513301), ([[0],[172],[248],[428],[497],[581]],0x421432312341453503), ([[0],[172],[248],[428],[497],[521]],0x421432312341453503), ([[150],[256],[382],[436],[505],[514]],0x310340413410421452534513251), ([[150],[256],[382],[436],[505],[574]],0x430413410421452534523302310251250), ([[150],[256],[382],[436],[454],[505]],0x530513510521542534413321302310241240), ([[150],[256],[382],[436],[505],[544]],0x430413410421452534513321302310251250), ([[150],[256],[382],[436],[505],[604]],0x430413410421452534523302310251250), ([[0],[10],[155],[378]],0x321201), ([[150],[384],[712]],0x210), ([[150],[384],[671]],0x210), ([[150],[384],[467]],0x210), ([[150],[155],[316],[382]],0x320310120231), ([[0],[4],[151],[306],[432]],0x430320210), ([[150],[438],[497],[618]],0x321302310), ([[0],[172],[430],[519]],0x320310120230), ([[0],[71],[150],[440]],0x321302), ([[0],[56],[248],[320]],0x310120), ([[0],[33],[158],[440]],0x310120), ([[150],[155],[359]],0x210), ([[150],[312],[540]],0x210), ([[150],[312],[636]],0x210), ([[150],[312],[653]],0x210), ([[0],[9],[151],[355],[506]],0x432403310), ([[150],[354],[498]],0x210), ([[150],[162],[648]],0x210), ([[150],[162],[738]],0x210), ([[150],[162],[371]],0x210), ([[150],[491],[738]],0x210), ([[0],[3],[457],[479]],0x310120), ([[150],[491],[558]],0x210), ([[0],[4],[162],[331],[487]],0x431301320), ([[0],[4],[162],[487],[630]],0x420410431), ([[0],[248],[483],[740]],0x320210), ([[0],[187],[440],[450]],0x320310), ([[0],[248],[290],[483]],0x320310), ([[0],[38],[440],[450]],0x320310), ([[0],[5],[158],[248],[483]],0x321301201140430), ([[0],[248],[483],[710]],0x320210), ([[0],[248],[381],[483]],0x320310), ([[0],[81],[248],[483]],0x320310), ([[0],[166],[432],[439],[491]],0x310341421201), ([[0],[166],[240],[432],[491]],0x432412201431301), ([[0],[70],[166],[432],[491]],0x320342412), ([[150],[252],[444],[468]],0x321302210), ([[0],[11],[166],[428]],0x320312), ([[0],[151],[241],[629]],0x321302310), ([[0],[175],[241],[429]],0x310120), ([[0],[172],[418],[620]],0x320210130), ([[150],[256],[396],[432]],0x310321201230), ([[150],[204],[316],[444]],0x210231302310)]

def co4 : List (List (List ℕ) × ℕ) := [([[150],[246],[256],[396]],0x321201), ([[240],[474],[731]],0x210), ([[240],[474],[701]],0x210), ([[240],[467],[474]],0x210), ([[240],[474],[551]],0x210), ([[240],[474],[521]],0x210), ([[0],[158],[262],[381],[483]],0x430320240312241401430), ([[0],[158],[262],[483],[710]],0x420230312241301340430), ([[150],[349],[478],[617]],0x310120), ([[150],[161],[459],[628]],0x210130), ([[0],[158],[266],[428],[452]],0x432403410), ([[0],[153],[158],[266],[428]],0x431401120), ([[60],[268],[622]],0x210), ([[0],[4],[244],[260],[267],[466],[605]],0x431421432362653543413403), ([[0],[158],[248],[425],[460]],0x431421231301302340420432), ([[0],[84],[320],[440],[503]],0x432312412201301140430413), ([[0],[6],[266],[472],[519]],0x310140421432430), ([[0],[150],[263],[440]],0x321301), ([[0],[252],[261],[429]],0x321301), ([[0],[166],[259],[427]],0x321201), ([[0],[10],[243],[459]],0x320310), ([[0],[158],[259],[303]],0x320310), ([[240],[281],[438]],0x210), ([[240],[438],[551]],0x210), ([[240],[438],[636]],0x210), ([[240],[438],[563]],0x210), ([[210],[245],[487],[492]],0x321201130), ([[0],[245],[487],[629]],0x321201130), ([[270],[362],[618],[638]],0x321201130230310), ([[270],[362],[618],[686]],0x321201130230), ([[0],[159],[481],[506]],0x320210130), ([[0],[289],[452],[457]],0x310120230), ([[0],[259],[452],[457]],0x310120230), ([[0],[246],[450],[457]],0x310120230), ([[150],[204],[434],[444]],0x321302), ([[0],[155],[502],[507]],0x320310120), ([[0],[254],[380],[452],[466],[471]],0x510120250540512231), ([[0],[68],[434],[481],[492],[497]],0x420210140450421231), ([[0],[188],[434],[481],[492],[497]],0x540410120250542421231), ([[0],[250],[472],[477],[598]],0x431401423), ([[0],[250],[477],[628]],0x321301), ([[0],[175],[434],[444],[481],[492],[497]],0x620210160640430251624652532423312), ([[0],[254],[259],[452],[466],[471]],0x410120250540512231451), ([[0],[254],[289],[452],[466],[471]],0x540520210140512231451), ([[0],[244],[254],[273],[452],[466],[471]],0x520230350540410524562312421231), ([[0],[254],[452],[466],[471],[709]],0x410150540430514521), ([[0],[254],[452],[466],[471],[739]],0x430450510130341514521), ([[0],[204],[434],[444],[481],[492],[497]],0x620210160640430624652423312231), ([[0],[55],[434],[444],[481],[492],[497]],0x620210160640430624652423312231), ([[0],[159],[434],[481],[492],[497]],0x540410120250421231542), ([[0],[254],[452],[466],[471],[505]],0x430450510130341514521), ([[0],[80],[254],[452],[466],[471]],0x420210150540521231452), ([[0],[39],[434],[481],[492],[497]],0x540410421120250231542), ([[450],[576],[605]],0x210), ([[0],[155],[250],[496]],0x320310), ([[0],[153],[158],[319]],0x310120), ([[0],[155],[321],[436]],0x320210), ([[0],[153],[428],[494]],0x210231302310), ([[60],[427],[455],[460]],0x321301320120), ([[240],[251],[493],[498]],0x321201130)]

def co5 : List (List (List ℕ) × ℕ) := [([[60],[250],[492],[497]],0x321201130), ([[240],[482],[487],[588]],0x210130320), ([[240],[482],[487],[618]],0x210130320), ([[240],[289],[482],[487]],0x320210130), ([[150],[439],[467],[472]],0x321301120), ([[30],[439],[467],[472]],0x321301120), ([[240],[276],[467],[487]],0x320210), ([[0],[259],[295],[506]],0x320210130), ([[150],[255],[291],[497],[502]],0x431321302240), ([[240],[276],[345],[482],[487]],0x430310321241), ([[240],[276],[435],[482],[487]],0x430310321241), ([[150],[245],[487],[492]],0x321201130), ([[0],[362],[450],[457]],0x310120230), ([[60],[446],[502],[507],[541]],0x321341403410), ([[0],[7],[168],[455]],0x320310), ([[0],[9],[162],[526]],0x321201), ([[360],[455],[718]],0x210), ([[0],[155],[388],[453]],0x310120), ([[0],[249],[360],[485]],0x310120231), ([[0],[286],[370],[460],[474],[698]],0x542514421452401251531523), ([[0],[286],[370],[460],[474],[578]],0x542514421452401251521231), ([[0],[286],[370],[460],[474],[518]],0x542514421452401251521231), ([[240],[289],[429],[463]],0x320210), ([[240],[339],[350],[481]],0x310120), ([[150],[261],[341],[502]],0x210230), ([[0],[262],[342],[503],[609]],0x432402412), ([[0],[262],[342],[503],[579]],0x420412431), ([[0],[262],[342],[503],[519]],0x420412431321), ([[240],[350],[481],[666]],0x320210), ([[240],[251],[350],[481]],0x210130321320), ([[240],[350],[481],[660]],0x321301), ([[240],[350],[481],[521]],0x321301), ([[240],[350],[481],[486]],0x320210), ([[0],[289],[474],[506]],0x210130), ([[270],[474],[731]],0x210), ([[270],[474],[701]],0x210), ([[270],[467],[474]],0x210), ([[0],[240],[432],[480]],0x321201130), ([[0],[248],[489],[492],[610],[652]],0x320352513541421210543521452), ([[0],[248],[489],[492],[573],[610]],0x543403320342352542420210), ([[0],[248],[489],[492],[610],[724]],0x543503320352342520210452), ([[0],[248],[274],[489],[492],[610]],0x432403453524523402230310), ([[0,30,89,90,120,209,299,389],[2,32,92,122],[18,48,108,138,197,287],[37,127,156,186,216,336,337,366,396,427,527,587,629,636,666,707],[77,107,256,286,377,407,706],[155,215,335,395,454,460,466,484,490,526,544,550,556,568,628,634,646,664,665,724,736,748,754],[172,232,412,453,471,477,501,507,513,543,555,561,567,615,651,681,682,735,741,753],[183,243,273,352,442,512,572,633,693,723],[257,426,586],[540,552,600,667,720,750]],0x975937753785837743714761945984413491954904461481421231674764624381935983543845524843342483), ([[0],[153],[175],[686]],0x310320), ([[150],[368],[438],[696]],0x321302), ([[150],[368],[438],[618]],0x321302), ([[0],[244],[436],[484]],0x210130320312), ([[0],[360],[461],[568]],0x320210), ([[0],[9],[153],[441],[485]],0x410120241402230), ([[0],[80],[174],[432],[506]],0x421402231410), ([[0],[174],[259],[432],[506]],0x421401231420), ([[0],[3],[158],[479]],0x310120), ([[0],[4],[168],[264],[293]],0x420410431), ([[0],[4],[168],[264],[743]],0x420410431), ([[0],[162],[258],[569]],0x210230), ([[0],[162],[258],[539]],0x210230), ([[0],[162],[258],[479]],0x210230), ([[0],[159],[314],[428],[471]],0x432402430423312), ([[150],[246],[491],[508]],0x320310120), ([[150],[246],[604],[628]],0x321201130)]

def co6 : List (List (List ℕ) × ℕ) := [([[150],[246],[444],[628]],0x321301), ([[0],[55],[436],[444]],0x321201), ([[0],[260],[457],[612]],0x321201), ([[0],[2],[6],[177],[243]],0x430413421), ([[0],[2],[6],[177],[473],[688]],0x543514431403513321352302320250512531), ([[0],[2],[6],[177],[473],[519]],0x543514431403513321352302250512531350), ([[0],[6],[249],[348],[496]],0x310120231230342), ([[0],[10],[268],[519]],0x321301), ([[60],[156],[251]],0x210), ([[0],[155],[250],[439]],0x321201301120), ([[0],[10],[33],[303]],0x320310), ([[0],[153],[442],[451]],0x310320210130), ([[0],[153],[442],[571]],0x310120230), ([[0],[153],[442],[511]],0x320210130), ([[0],[10],[153],[303],[319]],0x420230310), ([[0],[66],[319],[436]],0x321302), ([[240],[480],[637]],0x210), ([[240],[480],[588]],0x210), ([[240],[480],[667]],0x210), ([[240],[480],[528]],0x210), ([[0],[172],[428],[470],[497],[581]],0x531543541431423312241452502), ([[0],[55],[260],[306],[374],[466],[493]],0x432352562563615645524412462602610461), ([[0],[34],[172],[374],[428],[470],[497]],0x432462654652615635643413453504510351), ([[150],[185],[382],[478]],0x320210130), ([[150],[275],[382],[478]],0x320210130), ([[150],[155],[382],[478]],0x320210130), ([[150],[215],[382],[478]],0x320210130), ([[150],[305],[373],[492]],0x321201130), ([[150],[252],[328],[366],[458],[708]],0x540410514421201250512231351501), ([[150],[252],[366],[458],[588]],0x420430310321342201240), ([[150],[252],[366],[533]],0x321201230), ([[150],[434],[444],[474]],0x321201), ([[150],[162],[263],[366]],0x320310), ([[0],[2],[174],[250],[284],[430],[499]],0x652635643642432403450413532), ([[0],[2],[174],[194],[250],[430],[499]],0x652645634632342413403542350), ([[0],[2],[174],[250],[423],[430],[499]],0x652605540524532562642432413403640450514530), ([[0],[174],[250],[376],[430],[499],[693]],0x654604430350560635523542514312413461361621632602640420), ([[0],[174],[250],[364],[376],[430],[499]],0x653503540460620632643624652615514521532431321342432302350520), ([[0],[84],[258],[304],[372],[438],[464]],0x621201260650615641654625632352512541501120250), ([[0],[174],[243],[250],[376],[430],[499]],0x640620652645634653615413450520514521532421231342302250530), ([[0],[64],[174],[250],[376],[430],[499]],0x641631603604650625430413532510512531231341301150530), ([[0],[5],[174],[250],[376],[430],[499]],0x531501540460630613641634653625524532513413412231341301150530), ([[0],[174],[250],[376],[430],[499],[513]],0x653503560605635543514461413320312361621632602640420), ([[0],[174],[184],[250],[376],[430],[499]],0x642604632603620642654615531523514421231342430423302250530), ([[0],[35],[174],[250],[376],[430],[499]],0x641604631603610651625532513430341413301150530), ([[0],[174],[250],[376],[430],[499],[508]],0x421451524521532362563645604620), ([[0],[174],[250],[376],[430],[454],[499]],0x421461624621632352653645504420), ([[0],[155],[174],[250],[376],[430],[499]],0x521562635632643413614651501531301130), ([[0],[172],[248],[374],[428],[497],[506]],0x421451524521532362563645604), ([[0],[172],[248],[374],[428],[452],[497]],0x421461624621632352653645504520), ([[0],[153],[172],[248],[374],[428],[497]],0x521562635632643403614651410501130), ([[0],[31],[260],[306],[374],[440],[466]],0x632612651302653615641310451501150), ([[60],[156],[317],[383]],0x321201), ([[60],[317],[383],[700]],0x321301), ([[60],[317],[383],[520]],0x321301), ([[150],[204],[532]],0x210), ([[150],[359],[532]],0x210), ([[150],[389],[532]],0x210), ([[150],[419],[532]],0x210), ([[360],[462],[510]],0x210)]

def co7 : List (List (List ℕ) × ℕ) := [([[360],[510],[642]],0x210), ([[360],[510],[593]],0x210), ([[360],[473],[520]],0x210), ([[360],[510],[672]],0x210), ([[360],[510],[533]],0x210), ([[150],[185],[382],[532]],0x320210130), ([[150],[275],[382],[532]],0x320210130), ([[150],[155],[382],[532]],0x320210130), ([[150],[215],[382],[532]],0x320210130), ([[150],[305],[373],[533]],0x321201130), ([[60],[156],[538]],0x210), ([[150],[215],[316],[382]],0x320310120231), ([[150],[161],[316],[384]],0x320312201130), ([[0],[14],[160],[168],[244],[322],[448]],0x641631341461654624601), ([[0],[14],[168],[244],[448],[658]],0x542532312241401432453), ([[0],[14],[168],[244],[448],[478]],0x531501521532312241401432453), ([[0],[4],[16],[103],[154],[168],[176],[260],[434],[501]],0x543403450584504805510521180820532382831312371783867897928835), ([[0],[14],[160],[168],[244],[412],[448]],0x641631341461654624601), ([[0],[4],[16],[133],[154],[168],[260],[434],[501]],0x543403450574504705510521170720731532312361673786827735372), ([[0],[3],[12],[16],[240],[310],[444]],0x430453564563603610614621201140), ([[0],[4],[16],[43],[154],[168],[176],[260],[434],[501]],0x543403450584504805510521180820831532382312371783867897928835), ([[0],[14],[51],[254],[302],[324],[428]],0x653605530310563643623613651641421432), ([[0],[4],[16],[154],[188],[434]],0x520510540410541431403), ([[0],[14],[160],[168],[232],[244],[448]],0x651631351561645625601), ([[0],[4],[16],[39],[154],[434]],0x520510530310531341403), ([[0],[160],[244],[448],[706]],0x420230342340413), ([[0],[14],[160],[168],[244],[448],[736]],0x541431351501543564625), ([[0],[14],[168],[244],[448],[676]],0x521532312241541401432453), ([[0],[12],[240],[444],[521]],0x310320312210241), ([[0],[14],[168],[244],[448],[502]],0x521532312241541401432453), ([[0],[14],[152],[160],[168],[244],[442],[448],[485]],0x421472764624614261672752756735785807562), ([[0],[14],[39],[152],[160],[168],[244],[448]],0x762716651571701721261632673746706650620240472723), ([[0],[152],[160],[244],[339],[448],[485]],0x532513341453563605541), ([[0],[152],[160],[244],[448],[485],[710]],0x643613341423453504461), ([[150],[158],[166],[242],[379],[446]],0x520210542402140450530340513543423452514), ([[0],[67],[240],[310],[318],[326],[444],[478]],0x531523312351521562261642672702615), ([[0],[5],[14],[254],[428],[462]],0x431301320140451453523), ([[0],[4],[16],[154],[168],[176],[260],[434],[501],[564]],0x641431493973953903960694956976786827), ([[0],[4],[154],[168],[260],[434],[732]],0x540420564604620250562642632312351530563), ([[0],[4],[16],[154],[168],[176],[260],[434],[501],[750]],0x641431473794934973913793903963961960694956976786827), ([[0],[4],[154],[168],[260],[434],[552]],0x540420564604620250562642632312351530563), ([[0],[4],[16],[154],[168],[260],[383],[434]],0x653605640530620230370720743463362613621), ([[0],[2],[6],[9],[18],[156],[170],[178],[262],[436]],0x986926826652695906920978918951975581875715741734783823230340423352), ([[0],[4],[154],[176],[434],[600]],0x540530340420250452532312512531341), ([[0],[4],[151],[258],[306]],0x430420210), ([[0],[2],[55],[156],[170],[178],[262],[436]],0x643613341463674726652473542472724702), ([[0],[14],[49],[254],[310],[324],[428]],0x650530620230310563623342), ([[0],[2],[7],[14],[254],[324],[428]],0x650640540430564624412), ([[0],[2],[14],[127],[254],[324],[428]],0x650640540420564634413), ([[0],[2],[6],[18],[156],[170],[178],[235],[262],[436]],0x951905521520270572742794957765786847714914941481871897732931751907), ([[0],[2],[6],[115],[156],[170],[178],[262],[436]],0x763653645513341371741783847674714451524582854584835803), ([[0],[4],[16],[70],[154],[168],[260],[434],[501]],0x640630430370740754514521350653532372675735763786827), ([[0],[12],[150],[164],[172],[256],[409],[430],[497]],0x862602680836643453583873823654675610625745785817), ([[0],[7],[244],[485]],0x321301), ([[0],[7],[153],[161],[175],[267],[508]],0x543513301140504460624602240412231362652602360650), ([[150],[216],[438],[497]],0x321201), ([[0],[6],[156],[170],[178],[428],[444],[450]],0x741704421420432312361673726724703270750), ([[150],[186],[438],[497]],0x321201), ([[0],[151],[242],[258],[306],[458]],0x540510130341451534514521), ([[150],[438],[497],[696]],0x321302310)]

def co8 : List (List (List ℕ) × ℕ) := [([[0],[150],[438],[708]],0x320310), ([[0],[150],[337],[438]],0x320210), ([[0],[37],[150],[438],[497]],0x431301120), ([[0],[4],[151],[250],[306],[314],[328]],0x540534503560645604420210), ([[0],[2],[8],[150],[158],[172],[430],[452]],0x731743341453524572702740715471761), ([[0],[80],[436],[499]],0x321201), ([[0],[4],[154],[162],[373],[444]],0x430420452512), ([[0],[4],[154],[162],[444],[528]],0x432352502240450430530542412), ([[0],[4],[154],[162],[397],[444]],0x540530520514431512), ([[0],[4],[154],[162],[444],[732]],0x530540430420534412), ([[0],[4],[154],[162],[444],[552]],0x540430420530534412), ([[0],[4],[154],[162],[444],[667]],0x432352502240450430542530412), ([[0],[4],[154],[162],[217],[444]],0x532342402250540530452514512431), ([[0],[4],[162],[444],[702]],0x410130340420431423), ([[0],[86],[248],[320],[328]],0x432413421402), ([[0],[4],[154],[162],[444],[708]],0x432352502240450430542412530), ([[0],[4],[154],[162],[337],[444]],0x540530520514431512), ([[0],[4],[154],[162],[444],[630]],0x430420450534530412), ([[0],[4],[154],[162],[444],[720]],0x540430420534530412), ([[0],[4],[154],[162],[444],[600]],0x532342502240450430512531412530), ([[0],[4],[154],[157],[162],[444]],0x542432302250540530312512341340), ([[0],[4],[162],[331],[444]],0x431301320423), ([[0],[3],[151],[159],[173],[445],[506]],0x654624432604610362625602210150530513651501605360), ([[0],[5],[153],[175],[447]],0x320310120240), ([[0],[4],[176],[211],[440]],0x421231301340), ([[0],[4],[151],[252],[306]],0x430420210), ([[0],[151],[153],[167],[412],[484]],0x432402403410150541531450), ([[0],[151],[153],[167],[382],[484]],0x432403402410450), ([[0],[153],[167],[447],[484]],0x321342403), ([[0],[153],[159],[357],[484]],0x431403310120230310), ([[0],[153],[159],[177],[484]],0x320210130340), ([[0],[151],[153],[167],[306],[484]],0x540514531501140420), ([[0],[153],[167],[484],[577]],0x421432403), ([[0],[11],[153],[162],[167],[484]],0x432402450510120231130412341541431453), ([[0],[153],[159],[167],[484],[656]],0x531543504510120250510), ([[0],[153],[159],[167],[476],[484]],0x543504410120240), ([[0],[14],[153],[159],[167],[484]],0x530340543413451501320), ([[0],[153],[159],[457]],0x310120230), ([[0],[151],[153],[541]],0x320310), ([[0],[153],[159],[511]],0x320210130), ([[0],[67],[153],[167],[484]],0x421231342412401), ([[0],[153],[167],[246],[484]],0x431321241431403310), ([[0],[153],[167],[484],[607]],0x430423412), ([[0],[153],[159],[167],[484],[674]],0x531543504510120250510), ([[0],[153],[159],[167],[484],[500]],0x531543504510120250), ([[0],[151],[153],[167],[276],[484]],0x540514531501140420), ([[0],[13],[150],[166],[172],[327],[497]],0x420452562615501540430), ([[0],[150],[166],[172],[474],[604]],0x543413301320403420452502510541514), ([[150],[575],[604]],0x210), ([[0],[6],[151],[156],[172],[178],[610]],0x652632302250532513521542512241462412), ([[0],[150],[166],[184],[604]],0x421432302310341431), ([[150],[164],[228],[618]],0x321301320), ([[0],[35],[150],[166],[604]],0x432412413301120241), ([[0],[3],[156],[178],[610]],0x210230312241), ([[150],[154],[166],[604]],0x210130320312), ([[150],[155],[169],[449],[486]],0x321241431403301), ([[150],[155],[169],[486],[579]],0x210231301140431403423240412), ([[0],[150],[161],[164],[166],[639]],0x541521241431301340453423452), ([[0],[150],[161],[166],[172],[459]],0x430410421251452), ([[0],[150],[161],[164],[166],[184]],0x521241431301340423403350452510521)]

def co9 : List (List (List ℕ) × ℕ) := [([[0],[150],[161],[166],[172],[214]],0x430410421251432352), ([[0],[35],[150],[161],[164],[166]],0x321352542402450534504410513120231), ([[0],[9],[170],[175]],0x320310), ([[0],[80],[161],[166]],0x321301), ([[150],[155],[169],[486],[609]],0x210231301140431403423240412), ([[0],[150],[161],[164],[166],[687]],0x541521241431401453423452), ([[0],[150],[161],[166],[172],[483]],0x531521241431301452), ([[0],[150],[154],[161],[166],[172]],0x421231351541401543423), ([[0],[150],[161],[166],[172],[327]],0x410451501540430521), ([[150],[275],[432]],0x210), ([[150],[263],[305]],0x210), ([[0],[82],[154],[168],[260],[302],[485]],0x653513301140120240450530560645615641624513541), ([[0],[12],[37],[176],[324],[428],[478]],0x631321201240450530310360653623652645321352), ([[0],[7],[161],[175],[267],[309],[492]],0x320210130350563342413241451531351561645605640624503403540), ([[0],[12],[166],[172],[214],[242],[314],[497]],0x760640650530310340410471421251532351756725), ([[150],[432],[725]],0x210), ([[0],[12],[34],[166],[242],[314],[497]],0x650520210231341451501520561625542645642634), ([[0],[12],[154],[166],[172],[242],[314],[497]],0x760620650540410420210271231351543451756735), ([[0],[12],[158],[393],[440]],0x431403320), ([[150],[432],[557]],0x210), ([[0],[12],[154],[217],[260],[302],[485]],0x654635643624403413513351), ([[0],[164],[303],[312],[446],[466]],0x532302210251541534), ([[0],[55],[166],[242],[314],[497]],0x521201140451534523), ([[0],[164],[273],[312],[446],[466]],0x543514521201230352), ([[60],[160],[308],[324],[442],[462]],0x431301403410150541524350), ([[150],[164],[256],[328],[429],[481]],0x543503310341423412201510140450451), ([[0],[12],[152],[154],[217],[260],[485]],0x652642654635412251541542504514421), ([[0],[6],[18],[151],[156],[503]],0x510120140540430453), ([[0],[12],[152],[187],[260]],0x430413321), ([[0],[150],[164],[260],[319],[497]],0x521542504430402230342), ([[0],[166],[172],[260],[639]],0x210240430410), ([[0],[166],[172],[260],[459]],0x210240430), ([[0],[166],[172],[260],[687]],0x210240430410), ([[0],[166],[172],[260],[483]],0x210240430), ([[0],[150],[164],[260],[289],[497]],0x521542504402430), ([[150],[156],[252],[604]],0x321302), ([[150],[444],[474],[481]],0x321301320120), ([[150],[474],[481],[574]],0x321302210310), ([[0],[175],[469],[506]],0x321301), ([[150],[474],[481],[604]],0x321302210310), ([[0],[150],[166],[327],[460]],0x310120231341320342), ([[0],[166],[175],[440],[497]],0x421201230), ([[0],[55],[150],[166],[440],[497]],0x432312351402), ([[0],[150],[166],[355],[440],[497]],0x532312241401), ([[0],[64],[248],[312],[328],[466]],0x531341423402), ([[0],[150],[166],[440],[445],[497]],0x542412231301), ([[150],[191],[538]],0x210), ([[150],[371],[538]],0x210), ([[150],[281],[538]],0x210), ([[0],[151],[156],[503],[528]],0x410120420210231), ([[150],[164],[355],[497],[522]],0x310321241402230), ([[150],[164],[445],[497],[522]],0x310321241402230), ([[0],[3],[9],[175],[301]],0x410130320), ([[0],[151],[156],[312],[503]],0x321301120241), ([[0,89],[38,128,187,217,338,367,397,428,528,588,637,667],[150,210,234,324,414,455,479,480,509,515,545,563,569,623,660,684,743,755],[162,222,342,402,533,605,672,713],[185,215,365,395,514,526,544,556,586,616,635,665,683,694,724,754],[256,706],[258,337,427,708]],0x320340460260650615635632634613341461451501453), ([[150],[252],[332],[337]],0x321301), ([[150],[252],[332],[708]],0x321301), ([[150],[158],[252],[332],[379]],0x310140320), ([[0],[164],[172],[175],[266],[346],[497]],0x632312612631351503251541), ([[0],[55],[164],[172],[266],[346],[497]],0x631321623612251501352542)]

def co10 : List (List (List ℕ) × ℕ) := [([[0],[164],[172],[266],[346],[355],[497]],0x521562612651541504241431), ([[0],[64],[282],[306],[314],[422],[466]],0x431361643614421201423452), ([[150],[158],[252],[332],[431],[483]],0x410451501130150540520542), ([[0],[150],[252],[600]],0x320310), ([[0],[150],[252],[708]],0x320310), ([[0],[150],[157],[252]],0x320210), ([[0],[150],[252],[337]],0x320310), ([[60],[156],[268]],0x210), ([[0],[164],[174],[246],[438],[497]],0x410431301340453423), ([[0],[164],[174],[246],[598]],0x410431301340423), ([[0],[150],[252],[301]],0x320310), ([[0],[164],[174],[246],[628]],0x410431301340423), ([[0],[159],[177],[289],[423]],0x410430310120), ([[0],[3],[6],[150],[278],[442]],0x421402210251401130), ([[0],[9],[154],[438],[509]],0x420412231430), ([[0],[9],[154],[348],[509]],0x321201230342412431), ([[0],[33],[303],[463]],0x321302210), ([[0],[3],[12],[249],[466]],0x321201130341321), ([[0],[3],[12],[466],[699]],0x431421401130341321342), ([[0],[3],[12],[466],[621]],0x431421401130341321342), ([[0],[9],[154],[168],[509]],0x420412231341430), ([[0],[9],[88],[154],[509]],0x421231402), ([[0],[8],[245],[288],[487]],0x210240432412), ([[0],[12],[154],[280],[710]],0x431403420), ([[0],[8],[18],[324],[348],[390]],0x421451531501), ([[0],[8],[18],[348],[521]],0x321341401), ([[150],[276],[467]],0x210), ([[150],[276],[305]],0x210), ([[150],[281],[568]],0x210), ([[150],[371],[568]],0x210), ([[150],[191],[568]],0x210), ([[0],[2],[8],[487],[515]],0x410130340420), ([[0],[153],[164],[505]],0x310120231), ([[60],[160],[176],[501],[728]],0x430310140420), ([[60],[160],[176],[494],[501]],0x430410130320341), ([[60],[160],[176],[501],[698]],0x430310140420), ([[0],[68],[154],[168],[256],[509]],0x541521502241530), ([[0],[68],[77],[154],[168],[509]],0x521531503321540), ([[0],[68],[154],[168],[286],[509]],0x520512231351541530), ([[0],[68],[154],[168],[316],[509]],0x541521502231342453530), ([[0],[42],[141],[310],[324],[454]],0x521542504432413351530), ([[0],[68],[154],[168],[186],[509]],0x420412231341451531403450530), ([[0],[66],[68],[154],[168],[509]],0x530523342452512540), ([[0],[68],[154],[168],[366],[509]],0x420412231341451531403450530), ([[0],[156],[497],[624]],0x210130321), ([[0],[151],[156],[497]],0x321201130321), ([[0],[168],[509],[748]],0x320210), ([[0],[168],[509],[658]],0x320210), ([[60],[160],[501],[638]],0x320210130), ([[60],[160],[501],[668]],0x320210130321), ([[0],[157],[168],[509]],0x310120231), ([[30],[61],[161],[177],[502]],0x430310413321241401), ([[0],[168],[337],[509]],0x320210), ([[0],[7],[68],[154],[168],[509]],0x530523342452512540), ([[60],[149],[160],[176],[501]],0x310341403320240410), ([[0],[168],[427],[509]],0x210230), ([[0],[68],[154],[168],[196],[509]],0x520512231351541530), ([[0],[68],[154],[168],[226],[509]],0x541521502231342453530), ([[0],[47],[68],[154],[168],[509]],0x521532503342413451540), ([[0],[168],[509],[579]],0x320210)]

def co11 : List (List (List ℕ) × ℕ) := [([[0],[68],[154],[168],[509],[609]],0x541421402231302350543430), ([[0],[68],[154],[166],[168],[509]],0x531521502241432453540), ([[0],[12],[154],[176],[440],[668]],0x321342452502510453351541), ([[0],[12],[154],[176],[351],[440]],0x321352542402410543341451), ([[0],[12],[154],[176],[440],[650]],0x321342452502510453351541), ([[0],[12],[260],[466],[717]],0x321342402), ([[0],[12],[260],[466],[537]],0x321342402), ([[0],[248],[454],[719]],0x210231301), ([[0],[248],[454],[749]],0x210231301), ([[0],[153],[294],[308]],0x310120231), ([[150],[261],[449],[508]],0x210130), ([[240],[428],[456],[485]],0x321301120), ([[150],[258],[446],[474]],0x320210231130), ([[30],[261],[449],[508]],0x310120), ([[180],[262],[420],[509]],0x310120231), ([[0],[250],[438],[527]],0x210231), ([[180],[258],[446],[474]],0x310120231), ([[240],[299],[428],[456]],0x321201), ([[240],[428],[456],[749]],0x321301120), ([[0],[250],[438],[561]],0x210231), ([[210],[244],[432],[491]],0x320210231), ([[150],[258],[446],[498]],0x320210231130), ([[150],[258],[446],[654]],0x320210231130), ([[150],[258],[446],[672]],0x320210231130), ([[0],[241],[429],[457]],0x321201230), ([[150],[468],[725]],0x210), ([[150],[252],[305],[468]],0x320210), ([[150],[468],[695]],0x210), ([[150],[252],[468],[604]],0x321302310), ([[150],[252],[275],[468]],0x320210), ([[150],[252],[468],[574]],0x321302310), ([[150],[245],[252],[468]],0x310120), ([[0],[158],[300],[379],[438]],0x310340413421231), ([[0],[156],[358],[513]],0x310120231320230), ([[0],[5],[158],[481],[599]],0x431401130321201), ([[0],[11],[261],[579]],0x321302), ([[0],[5],[14],[150],[158],[248]],0x541501130321401), ([[0],[4],[252],[332],[600]],0x321301320340), ([[0],[4],[252],[293],[332]],0x421401420430320), ([[0],[4],[252],[332],[708]],0x321301320340), ([[0],[4],[252],[332],[648]],0x321301320340420), ([[0],[4],[252],[332],[678]],0x321301320340420), ([[0],[4],[252],[332],[349]],0x321301320340420), ([[0],[5],[158],[248],[481]],0x421401130321201), ([[0],[175],[429],[511]],0x310120), ([[0],[9],[162],[586]],0x321201), ([[0],[172],[483],[710]],0x320210130), ([[0],[172],[339],[483]],0x320310120230), ([[0],[172],[483],[740]],0x320210130), ([[0],[172],[483],[638]],0x320210130320), ([[0],[172],[483],[686]],0x320210130320), ([[150],[155],[316],[412]],0x320310120231), ([[60],[173],[249],[419]],0x210230), ([[150],[256],[396],[445]],0x321301), ([[0],[3],[9],[325],[457]],0x410130320), ([[0],[3],[9],[252],[304]],0x421231201302130), ([[0],[3],[12],[252],[304],[488]],0x542412402410451534513130), ([[0],[3],[177],[208],[439]],0x432412402302201140230), ([[0],[3],[88],[177],[439]],0x432413403302301140320), ([[0],[3],[177],[388],[439]],0x432412402302201140230)]

def co12 : List (List (List ℕ) × ℕ) := [([[0],[9],[154],[156],[438]],0x430320312241), ([[0],[3],[159],[252],[304]],0x421231201302130), ([[0],[3],[12],[252],[304],[602]],0x541521501502540410130), ([[0],[3],[12],[252],[304],[572]],0x541521501502540410130), ([[0],[9],[67],[249],[301],[303]],0x431423321352502510521502421), ([[0],[3],[12],[252],[304],[306],[442]],0x650615541524462610641130), ([[0],[9],[154],[156],[360],[448]],0x530543540524412231302340), ([[0],[9],[154],[156],[448],[719]],0x540524512231302350), ([[0],[9],[154],[156],[348]],0x320312241431340), ([[0],[33],[301],[303]],0x321302310), ([[0],[3],[175],[439],[541]],0x420410130), ([[0],[3],[175],[439],[721]],0x420410130), ([[0],[9],[154],[156],[421],[448]],0x530543540524402412431340), ([[0],[9],[154],[156],[448],[581]],0x430453450524512231302531350), ([[0],[9],[154],[156],[448],[611]],0x540524512231302531350), ([[0],[175],[241],[439]],0x321201230), ([[0],[3],[175],[271],[439]],0x320310140), ([[0],[9],[154],[156],[168]],0x430320312241431), ([[0],[3],[240],[252]],0x310120), ([[0],[3],[61],[252]],0x310120), ([[0],[3],[154],[156],[448],[509]],0x520532342412510531431413301150), ([[0],[5],[163],[457]],0x321301), ([[60],[455],[718]],0x210), ([[60],[122],[156],[481]],0x310120), ([[0,30,89,90,120,209,389],[2,61,122,361],[8,67,128,367],[10,69,130,369],[20,79,140,379],[60,299,330,360,390,420,580,659,749],[119,268,298,419,718,748],[131,340,370,400,430],[164,194,224,344,374,404],[170,200,230,350,380,410],[269,348,438,719],[284,314,470,500,554,734]],0xb92ba2a122616426146313919a1a71a67a47651531b499a4a64a566355939a5ab9a69b5a9b6a84a688365a3a376a3ab3b6ab868068a0a18a57876b939637366939434634535044606a4b06b50ba5b1ab81a38926602250603350605a535a3), ([[0,89],[6,65,126,365],[158,212,218,302,488,541,601,662,668,751],[187,217,277,307,457,463,481,487,493,516,546,547,606,637,643,655,661,667,673,685,727,745,750],[188,278,517,577],[192,252,282,462,522,552,642,702,732],[247,446,576]],0x641431321241451504530360361534563543463423362642), ([[0],[244],[426],[497],[519]],0x310140430423), ([[0],[157],[438],[509]],0x310120231), ([[150],[474],[695]],0x210), ([[150],[474],[725]],0x210), ([[150],[467],[474]],0x210), ([[0],[158],[319],[452]],0x310320210231), ([[150],[359],[467]],0x210), ([[0],[257],[260],[342],[450],[466]],0x542504510521502210412231302241530513140341), ([[0],[260],[287],[342],[450],[466]],0x310321241451524432), ([[0],[161],[286],[428],[483]],0x320312341), ([[0],[260],[342],[466],[717]],0x210231341401), ([[0],[260],[342],[466],[537]],0x210231341401), ([[270],[497],[515]],0x210), ([[270],[497],[575]],0x210), ([[270],[497],[654]],0x210), ([[240],[294],[432],[491]],0x320310120), ([[0],[6],[158],[262],[483],[497],[594]],0x540564604650520562635613), ([[0],[6],[158],[262],[497],[575]],0x540420250510140542432352513541), ([[0],[6],[158],[262],[497],[515]],0x410150520542432352513541), ([[0],[64],[278],[483]],0x320310), ([[0],[46],[168],[260],[466],[600],[605]],0x510541504430310341463603560620), ([[0],[76],[168],[320],[466],[600],[605]],0x643453514653513561625512501241), ([[0],[151],[479],[613],[618]],0x430410120), ([[0],[43],[310],[428],[497],[615],[620]],0x610641604430310341453503650520), ([[0],[168],[445],[466],[600],[605]],0x432413451524402), ([[150],[337],[478],[612],[617]],0x321302340413), ([[0],[64],[310],[497],[615],[620]],0x531523542514501), ([[30],[173],[471],[605],[610]],0x320312341403), ([[0],[5],[173],[265],[471],[605],[610]],0x540514431403534301503310150561621510), ([[150],[319],[478],[612],[617]],0x321342412201140), ([[30],[319],[506],[624],[629]],0x420412431403), ([[150],[289],[478],[612],[617]],0x321342412201140431), ([[570],[624],[629]],0x210), ([[150],[367],[478],[612],[617]],0x321302340413)]

def co13 : List (List (List ℕ) × ℕ) := [([[60],[173],[471],[605],[610]],0x320312341403), ([[150],[397],[478],[612],[617]],0x321302340413), ([[30],[306],[493],[611],[616]],0x420412431403), ([[150],[432],[612],[617]],0x321301), ([[0],[208],[615],[620]],0x321301), ([[0],[298],[615],[620]],0x310321), ([[0],[168],[210],[600],[605]],0x410430320), ([[0],[168],[180],[600],[605]],0x410430320), ([[0],[150],[168],[600],[605]],0x420430310), ([[0],[31],[168],[600],[605]],0x420430310), ([[0],[151],[177],[243],[479],[618]],0x530543423412510140402410), ([[0],[164],[168],[260],[466],[489],[605]],0x540430350510541431421463603620), ([[0],[164],[168],[260],[466],[605],[723]],0x640430360610641431421453503520), ([[0],[164],[168],[260],[466],[605],[693]],0x640430360610641431421453563643), ([[0],[164],[168],[260],[303],[466],[605]],0x630653513521541401460620654), ([[0],[55],[310],[314],[428],[497],[615]],0x640654534523513301160620651), ([[0],[164],[168],[260],[273],[466],[605]],0x630653513521541401460620654), ([[0],[5],[164],[168],[260],[466],[605]],0x643654453524532512201160651), ([[0],[64],[164],[168],[260],[466],[605]],0x643654453524532512201160651), ([[0],[164],[168],[243],[260],[466],[605]],0x642654452514521531301360653), ([[0],[164],[168],[260],[385],[466],[605]],0x542514521531563603620301160641), ([[0],[85],[164],[168],[260],[466],[605]],0x531521532542564604630402260612), ([[0],[158],[422],[428],[444],[680]],0x430453450524412251), ([[0],[158],[422],[428],[444],[632]],0x510540430453524412251), ([[0],[158],[333],[422],[428],[444]],0x210250540514521532), ([[0],[158],[422],[428],[444],[511]],0x430453450524412251), ([[0],[158],[182],[422],[428],[444]],0x540524520532513210321), ([[0],[33],[158],[422],[428],[444]],0x540514531510120), ([[0],[244],[260],[266],[457]],0x421431321342402), ([[0],[158],[422],[428],[444],[452]],0x542534432352503510), ([[0],[153],[158],[422],[428],[444]],0x531521542534413401120), ([[0],[82],[260],[282],[422]],0x320312341), ([[0],[7],[266],[346],[428]],0x430413321), ([[0],[46],[320],[402],[440]],0x320312341401), ([[0],[43],[158],[196],[248]],0x320312341401), ([[0],[196],[213],[248],[428]],0x421402230), ([[0],[196],[267],[428],[497]],0x431423412301), ([[0],[196],[297],[428],[497]],0x310341423412), ([[0],[175],[260],[402],[440]],0x321201140), ([[0],[196],[248],[428],[444],[581]],0x543524514502512531301503), ([[0],[196],[248],[428],[444],[521]],0x543524502512531301503), ([[0],[196],[421],[428],[444],[497]],0x531523342302413301), ([[0],[71],[260],[402],[466]],0x320312241), ([[0],[180],[246],[600]],0x310120230), ([[180],[420],[440],[481]],0x320210), ([[0],[158],[248],[282],[497],[606],[615]],0x610641421432352302), ([[0],[158],[192],[248],[497],[606],[615]],0x610641431423352302), ([[0],[158],[248],[497],[581],[606],[615]],0x321342452412361601514401), ([[0],[158],[248],[497],[521],[606],[615]],0x321342452412361601514401), ([[0],[244],[260],[267],[466],[605],[614]],0x321251542432362302361623), ([[0],[5],[158],[248],[606]],0x321301201140421), ([[30],[173],[443],[621]],0x320310), ([[150],[216],[628]],0x210), ([[150],[186],[628]],0x210), ([[30],[151],[629]],0x210), ([[150],[337],[420],[628]],0x321301), ([[150],[628],[666]],0x210), ([[150],[628],[636]],0x210), ([[0],[156],[258],[539]],0x320310120), ([[0],[156],[180],[600]],0x320210130)]

def co14 : List (List (List ℕ) × ℕ) := [([[0],[4],[254],[260],[267],[466],[605]],0x632612601630653543413403), ([[0],[7],[240],[250],[436],[601]],0x540514521231), ([[0],[82],[252],[438],[448],[619]],0x520512541431), ([[0],[240],[250],[427],[436],[601]],0x540534513321), ([[0],[3],[7],[255],[421],[441],[622]],0x431403453523562612615601140), ([[0],[4],[36],[254],[440],[466],[605]],0x651531501621201250230130340453564635625523), ([[0],[4],[9],[162],[252],[438],[448]],0x630643654514521502210241402), ([[0],[4],[13],[244],[254],[440],[466],[605]],0x621601631321342403350523572715341150540420470412271741724), ([[0],[4],[175],[252],[438],[448],[619]],0x320352503543413421361603601402260620), ([[0],[4],[9],[244],[254],[440],[466],[605]],0x532503543504512241570472470714701720762), ([[0],[4],[72],[244],[254],[320],[440],[466],[605]],0x731701721321342403360420412281841824643462140460634653513341), ([[0],[4],[162],[235],[252],[438],[448],[619]],0x620642654514571701705730), ([[0],[4],[162],[252],[438],[441],[448],[619]],0x641601640654534631643463623602651675), ([[0],[4],[157],[244],[254],[320],[440],[605]],0x531563643604420670716412710271721), ([[0],[3],[7],[247],[257],[323],[443]],0x540460620514501520210241461634653523401430150), ([[0],[4],[73],[244],[254],[320],[440],[466],[605]],0x875705540584875740784814871867726825502824872712701731321201210140460634653513420816341), ([[0],[4],[162],[252],[379],[438],[448],[501],[619]],0x872712251582872781851805870837743842835402843874704710760640410150531563623602541421803650), ([[0],[4],[244],[254],[440],[594]],0x521502241240432413401150540), ([[0],[4],[244],[254],[295],[440]],0x421402251250532513501140450), ([[0],[4],[37],[162],[252],[438],[448]],0x541401120561621231), ([[0],[4],[162],[252],[438],[440],[448],[501],[619]],0x872712241482872741784837753852804834853805705870710760650645534502614631341510140431463623602451803640), ([[0],[4],[162],[252],[438],[448],[501],[570],[619]],0x862612241482862681841804860836673872834873867706610650570745734703710140431453523502471712721540), ([[0],[4],[162],[252],[438],[448],[600]],0x520532543403310160621), ([[0],[153],[158],[248],[434],[444]],0x521532543403410310321201120), ([[0],[4],[162],[241],[252],[438],[448]],0x642602634603650310), ([[0],[4],[162],[252],[271],[438],[448]],0x632643642654504402410431), ([[0],[4],[62],[162],[252],[438],[448]],0x643603624652502240210), ([[0],[4],[31],[244],[254],[320],[440]],0x531563623342412261201260), ([[0],[4],[16],[320],[376],[440],[466],[605]],0x542514504564635673703), ([[0],[12],[174],[264],[357],[483],[601]],0x621642432403450), ([[0],[12],[174],[177],[264],[601]],0x521532342403), ([[0],[4],[16],[320],[440],[597],[605]],0x630653543645524514504), ([[0],[5],[12],[264],[430],[483],[601]],0x541501140461631623), ([[0],[12],[64],[264],[430],[483],[601]],0x631623602640420250), ([[0],[12],[240],[427],[436],[462],[601]],0x640634623302310120210231351), ([[0],[3],[7],[21],[255],[421],[504],[622]],0x432463604470472714712610701150), ([[0],[4],[16],[36],[440],[466],[605]],0x651521501631301350320120240452564635625532), ([[0],[12],[264],[483],[601],[656]],0x421452502530), ([[0],[12],[264],[476],[483],[601]],0x521532302340), ([[0],[14],[244],[424],[442],[450],[619]],0x654614601514431301130350543524), ([[0],[14],[244],[424],[450],[572],[619]],0x610651645514531301130340453524512), ([[0],[14],[244],[424],[450],[602],[619]],0x654514531301340453524512531), ([[0],[14],[159],[244],[424],[450]],0x432412401450524532312241), ([[0],[12],[51],[256],[436],[462],[601]],0x543514513531321362643453524514421462604), ([[0],[4],[9],[18],[252],[432],[501],[619]],0x652645634653532573745704765746634413513503302210321241402), ([[0],[12],[256],[436],[462],[601],[655]],0x432413421261642452532651463503), ([[0],[14],[244],[424],[450],[523],[619]],0x530540524462652510512513531), ([[0],[12],[256],[436],[462],[475],[601]],0x432413421251542462632351514531563603), ([[0],[4],[16],[244],[307],[440],[466],[605]],0x543503563643413654625502514570715710471741), ([[0],[12],[256],[381],[436],[462],[601]],0x431451521231341463604201524562602610631301), ([[0],[12],[81],[256],[436],[462],[601]],0x421451531321241462604301534563603610621), ([[0],[7],[16],[264],[430],[483],[601]],0x432413453514421531503320361623462362612651), ([[0],[4],[16],[217],[260],[440],[466],[605]],0x760620240462726652605645624472754570715710712731), ([[0],[4],[16],[260],[338],[440],[466],[605]],0x764704720604450520250562645634673753715), ([[0],[4],[16],[260],[440],[466],[605],[637]],0x620670756705740420240452574735563643614703), ([[0],[14],[244],[424],[450],[619],[669]],0x641631301340463654624612631), ([[0],[12],[199],[264],[444],[483],[601]],0x320350543540564634420230362613410210), ([[0],[14],[213],[248],[428],[497],[615]],0x310351563625512201130320342542402230), ([[0],[12],[50],[264],[444],[483],[601]],0x320350543540564634420230362613410), ([[0],[4],[16],[244],[251],[260],[440],[466],[605]],0x532503320342452572762746756583785865816482512)]

def co15 : List (List (List ℕ) × ℕ) := [([[0],[4],[16],[157],[260],[440],[466],[605]],0x760620240462726652605645624472754570715710712731), ([[0],[4],[16],[244],[260],[420],[440],[466],[605]],0x432403320352542472762756746483574784864816), ([[0],[12],[194],[264],[430],[444],[483],[601]],0x320360650520653562675735372713240), ([[0],[14],[244],[258],[374],[424],[450],[619]],0x540430410460624672742514412), ([[0],[12],[256],[356],[436],[462],[601]],0x631321251541534524352562632342463604), ([[0],[4],[16],[260],[270],[440],[466],[605]],0x621601671741421642746624402120452250562645634673743403450), ([[0],[12],[224],[264],[430],[444],[483],[601]],0x420250560630623653562675725602230532372713), ([[0],[14],[194],[244],[424],[450],[619]],0x520210240532563623312412241), ([[0],[12],[176],[256],[436],[462],[601]],0x421451531321534352563623512241342462604), ([[0],[4],[16],[260],[440],[466],[605],[702]],0x720752512501571701710120240452574735563673703740), ([[0],[4],[16],[260],[440],[466],[605],[624]],0x420452574735563673410170703740), ([[0],[14],[153],[248],[428],[497],[615]],0x310351523542564624320342402230), ([[0],[4],[16],[244],[260],[421],[466],[605]],0x652645674714731532512351543514501), ([[0],[4],[16],[260],[331],[440],[466],[605]],0x743763643624412413401450), ([[0],[14],[88],[248],[428],[444],[497],[615]],0x521231201261642674704720302), ([[0],[14],[45],[244],[424],[450],[619]],0x420210250532563613621412241), ([[0],[248],[428],[497],[581],[615]],0x510521520532342402), ([[0],[248],[428],[497],[521],[615]],0x510521520532342402), ([[0],[158],[421],[428],[444],[497],[615]],0x653523342463603610621302201), ([[150],[252],[258],[268],[474]],0x321301340423302240), ([[0],[213],[248],[428],[438]],0x410421402210231431301120), ([[0],[248],[260],[428],[438],[497]],0x420452210140451521532), ([[180],[252],[258],[268],[474]],0x321301340423302240), ([[0],[153],[248],[428],[438]],0x410421402210231431301120), ([[0],[248],[428],[438],[497],[710]],0x431301150530543451524502), ([[0],[248],[438],[484]],0x321301), ([[0],[248],[428],[438],[497],[602]],0x431301150530451543524502510), ([[0],[175],[250],[260],[440]],0x210241402410431231301140), ([[210],[252],[258],[268],[474]],0x321301340423302240), ([[0],[5],[158],[248],[428],[438],[444]],0x632602643614401210130321201450), ([[0],[212],[264],[476],[483]],0x421231302340431), ([[0],[152],[264],[476],[483]],0x432412231302431340), ([[0],[264],[272],[476],[483]],0x421231301340432), ([[0],[182],[264],[476],[483]],0x320312241340431), ([[0],[242],[264],[476],[483]],0x320312241340431), ([[0],[244],[424],[450],[452],[487]],0x532502342413421530), ([[0],[14],[158],[248],[460],[497],[615]],0x642432362602643413451), ([[0],[14],[158],[248],[460],[497],[555]],0x642432362602643413451), ([[0],[14],[158],[248],[460],[465],[497]],0x542432352502543413461), ([[0],[14],[158],[248],[460],[497],[585]],0x642432362602643413451), ([[0],[14],[158],[248],[460],[497],[525]],0x642432362602643413451), ([[0],[14],[244],[424],[450],[487],[512]],0x543503463624612540), ([[0],[14],[244],[424],[450],[487],[542]],0x543463624612631503540), ([[0],[14],[158],[248],[460],[497],[693]],0x642432362602643413451), ([[0],[14],[158],[248],[460],[497],[723]],0x642412261602451561651635643413451645), ([[0],[14],[158],[248],[460],[489],[497]],0x543523342413452502461), ([[0],[14],[158],[248],[364],[460],[497]],0x542512241402432561641634453513561654), ([[0],[14],[158],[248],[394],[460],[497]],0x531361643614651521542241402654), ([[0],[66],[244],[424],[450],[487]],0x543423412403410120150), ([[0],[244],[424],[442],[450],[487]],0x542502240432413), ([[0],[53],[264],[444],[476],[483]],0x542512241402451531450), ([[0],[14],[244],[424],[450],[487],[572]],0x543503340463624612), ([[0],[14],[244],[424],[450],[487],[602]],0x543503463624612631540), ([[0],[14],[158],[243],[248],[460],[497]],0x320342453514561), ([[0],[14],[158],[248],[273],[460],[497]],0x531361643654614651541421402), ([[0],[14],[158],[248],[303],[460],[497]],0x631351653543423402), ([[0],[14],[64],[158],[248],[460],[497]],0x541524432302561), ([[0],[14],[39],[304],[424],[450],[487]],0x420450524502562602230312), ([[0],[5],[14],[158],[248],[460]],0x541521542514431301), ([[0],[6],[243],[266],[340],[432],[472]],0x321352503340420250562)]

def co16 : List (List (List ℕ) × ℕ) := [([[0],[47],[428],[497],[581]],0x321342402), ([[0],[47],[428],[497],[521]],0x321342402), ([[0],[47],[158],[303],[428]],0x431403320), ([[0],[47],[158],[213],[428]],0x431403320), ([[30],[250],[441],[480]],0x320312301), ([[30],[291],[615],[628]],0x310321302210), ([[30],[243],[441],[449]],0x320210), ([[0],[2],[360],[515]],0x321302), ([[0],[70],[438],[700]],0x321302), ([[0],[242],[250],[335],[428],[497]],0x543413321251403320352), ([[0],[155],[242],[250],[428],[497]],0x532312241401301130), ([[0],[260],[553],[618]],0x320210231), ([[0],[260],[618],[751]],0x320310), ([[0],[260],[618],[686]],0x310320), ([[0],[260],[618],[721]],0x320310321), ([[0],[260],[541],[618]],0x320210), ([[0],[260],[271],[618]],0x321301320), ([[30],[240],[251],[449]],0x321201130), ([[0],[241],[252],[439]],0x321302310), ([[0],[249],[421],[479]],0x321301120231320), ([[0],[256],[428],[503],[581]],0x321342402), ([[0],[250],[381],[422],[497]],0x431321342413412201), ([[0],[256],[428],[503],[521]],0x321342402), ([[0],[3],[262],[509]],0x320210130231), ([[0],[243],[264],[481],[483]],0x431403310321140410), ([[0],[243],[481],[687]],0x321302210231130310), ([[0],[250],[259],[710]],0x310321201230), ([[0],[10],[243],[639]],0x310320), ([[0],[7],[455],[508]],0x320210), ([[0],[2],[8],[493],[521]],0x431421231423402), ([[0],[248],[259],[452]],0x310320210231), ([[0],[4],[250],[381],[497]],0x320342413), ([[0],[4],[250],[497],[710]],0x420432413), ([[210],[293],[454]],0x210), ([[210],[454],[592]],0x210), ([[0],[9],[222],[466]],0x321201), ([[240],[382],[438],[494],[501]],0x432312201341), ([[240],[382],[438],[494],[499],[735]],0x210241401431351), ([[210],[243],[389],[441],[457],[462]],0x321241432452502), ([[240],[382],[438],[494],[499],[681]],0x210241401431351), ([[240],[382],[438],[494],[499],[633]],0x210241401431351), ([[180],[243],[389],[441],[457],[462]],0x531523342412502451501130320), ([[240],[382],[438],[494],[499],[512]],0x210241401431351), ([[180],[267],[379],[435],[491],[496]],0x321352512542402), ([[240],[382],[438],[494],[592]],0x320340413421420402), ([[240],[244],[386],[442],[498],[503]],0x420412251532543403320312451), ([[180],[244],[386],[442],[498],[503]],0x321302340453503310), ([[240],[382],[386],[438],[454],[459]],0x320210150540410130), ([[240],[296],[382],[438],[494],[499]],0x421402250532543413321302450), ([[0],[244],[360],[442],[458],[463]],0x520542432412231), ([[60],[245],[361],[443],[459],[464]],0x520532342412451501120231543520), ([[210],[244],[386],[442],[498],[503]],0x420412251532543503320310312451), ([[180],[248],[364],[446],[462],[467]],0x520542432412231), ([[150],[248],[364],[446],[462],[467]],0x521541421432352502231543), ([[240],[438],[755]],0x210), ([[60],[244],[386],[442],[498],[503]],0x321302340453503310), ([[30],[247],[363],[445],[461],[466]],0x520542432412231), ([[150],[380],[432],[436],[453],[478]],0x431451521501), ([[240],[244],[286],[386],[498],[503]],0x532513543403), ([[240],[244],[256],[386],[498],[503]],0x531503543403320240452)]

def co17 : List (List (List ℕ) × ℕ) := [([[150],[248],[252],[364],[481],[506]],0x531523342403320542), ([[30],[248],[252],[364],[481],[506]],0x531523342403450510542), ([[240],[244],[352],[386],[498],[503]],0x430413351523542402230312451), ([[0],[248],[252],[364],[481],[506]],0x531523342403450542), ([[60],[385],[437],[441],[453],[458]],0x531521241401450530542), ([[210],[248],[252],[364],[481],[506]],0x531523342403320542), ([[60],[251],[509]],0x210), ([[240],[427],[474]],0x210), ([[30],[385],[437],[441],[453],[458]],0x431301140451531421), ([[240],[244],[366],[386],[498],[503]],0x430413351523302240451), ([[60],[370],[422],[426],[468],[473]],0x531521241401130350542), ([[180],[386],[438],[442],[454],[459]],0x531541421401120), ([[180],[264],[268],[380],[492],[497]],0x431423452352503310), ([[150],[386],[438],[442],[454],[459]],0x531541421401120), ([[30],[263],[267],[379],[491],[496]],0x431423452352503310), ([[60],[242],[268],[384],[496],[501]],0x531543423403320), ([[30],[242],[268],[384],[496],[501]],0x432413403320451), ([[30],[365],[421],[447],[463],[468]],0x531521501120543), ([[0],[252],[256],[368],[480],[485]],0x431453523503), ([[30],[380],[432],[436],[453],[478]],0x431451521501), ([[60],[253],[257],[369],[481],[486]],0x431453523503), ([[0],[180],[252],[600]],0x320310), ([[150],[445],[473],[478]],0x310120), ([[180],[445],[473],[478]],0x321301320120), ([[240],[252],[337]],0x210), ([[30],[421],[439]],0x210), ([[240],[252],[666]],0x210), ([[240],[252],[636]],0x210), ([[30],[250],[268]],0x210), ([[240],[252],[551]],0x210), ([[240],[252],[755]],0x210), ([[240],[252],[684]],0x210), ([[240],[252],[281]],0x210), ([[240],[252],[731]],0x210), ([[240],[252],[563]],0x210), ([[60],[250],[268]],0x210), ([[240],[242],[260],[447]],0x321302), ([[210],[297],[383],[389],[487],[492]],0x542402250512501140130321430423302), ([[360],[366],[533]],0x210), ([[150],[292],[325],[384],[482],[610]],0x542512231301), ([[150],[235],[292],[384],[482],[487],[610]],0x631623302210261231651605540410130), ([[150],[155],[297],[325],[389],[487],[492],[615]],0x432473372703760640634614403763716726652542402651514210501140), ([[150],[292],[295],[384],[482],[610]],0x540524512231301430423), ([[150],[265],[292],[384],[482],[610]],0x541521231504302430413), ([[150],[275],[320],[358],[386],[468],[602]],0x630620340240410451423), ([[150],[245],[320],[358],[386],[468],[602]],0x431403360321241620240410451401150), ([[0],[177],[289],[381],[484],[607]],0x321342452504), ([[150],[292],[320],[379],[384],[487],[610]],0x621241401602402230350352), ([[150],[181],[320],[468]],0x321201130), ([[150],[292],[318],[384],[610]],0x432413421231301), ([[60],[161],[273],[301],[365],[498],[621]],0x632342463603650625542412350), ([[30],[178],[318],[356],[384],[466],[600]],0x543563605640423420210150), ([[150],[271],[320],[468]],0x320210130231312), ([[30],[161],[273],[301],[365],[498],[621]],0x530360653513501140460650625542412), ([[150],[165],[277],[305],[369],[502],[625]],0x632613342341403450412), ([[150],[251],[292],[320],[384],[482],[487]],0x431351501521542402241504560610401), ([[150],[161],[292],[320],[384],[482],[487],[610]],0x431351521542504510561671726642402140), ([[30],[169],[281],[373],[629]],0x430423312402), ([[0],[169],[281],[309],[373],[506],[629]],0x632342463653603605650625542350412), ([[0],[64],[248],[459]],0x320310)]

def co18 : List (List (List ℕ) × ℕ) := [([[0],[153],[308],[459]],0x321302310), ([[240],[337],[457]],0x210), ([[240],[457],[636]],0x210), ([[240],[457],[684]],0x210), ([[0],[159],[452],[457]],0x320210130), ([[0],[289],[481],[506]],0x320210130), ([[0],[259],[481],[506]],0x320210130), ([[0],[249],[360],[509]],0x310120321231320), ([[0],[159],[177],[457]],0x210130), ([[150],[204],[316],[604]],0x210231302310), ([[60],[347],[365],[381],[484],[509]],0x310351523302240450), ([[270],[372],[377],[386],[468],[473]],0x320350513321241452), ([[270],[372],[386],[468],[473],[706]],0x520240412251531540543), ([[0],[243],[248],[459]],0x320310), ([[150],[252],[262],[402]],0x321302210), ([[150],[154],[190],[452],[457],[624]],0x432452512502230310340312450), ([[150],[190],[334],[452],[457],[624]],0x431401421420452532450), ([[150],[624],[636]],0x210), ([[150],[624],[666]],0x210), ([[150],[624],[738]],0x210), ([[150],[624],[648]],0x210), ([[150],[409],[624]],0x210), ([[150],[349],[624]],0x210), ([[150],[252],[306],[604]],0x321301), ([[150],[155],[391],[439]],0x321201130320), ([[150],[416],[434],[618]],0x210130320312), ([[150],[203],[245],[319]],0x321301320210), ([[0],[3],[9],[253],[263],[450],[475]],0x542402250562540410431), ([[0],[250],[260],[298],[477]],0x430420412431210), ([[0],[9],[263],[450],[461],[475]],0x321201130351320240), ([[0],[5],[259],[457],[471],[476]],0x210250532543413231301), ([[240],[250],[462],[467],[478],[588]],0x543403310140450524412231530523), ([[240],[250],[462],[467],[478],[618]],0x543403310140450524412231530), ([[0],[155],[434],[444],[481],[492],[497]],0x643614413451521421201260624652), ([[0],[157],[360],[709]],0x321201), ([[0],[6],[242],[458],[472],[477],[624]],0x541561625542412231605261602630623), ([[0],[159],[252],[443]],0x321201), ([[150],[155],[489],[537]],0x320310120231), ([[150],[155],[489],[676]],0x310120231), ([[150],[155],[489],[496]],0x310120231), ([[150],[155],[700]],0x210), ([[0],[155],[250],[321]],0x321201302310), ([[0],[155],[166],[291]],0x320310), ([[60],[509],[610]],0x210), ([[150],[161],[502],[590]],0x320310120), ([[0],[159],[500],[588]],0x310120), ([[150],[349],[491],[579]],0x321301), ([[150],[439],[491],[579]],0x321301), ([[0],[57],[309],[325],[469]],0x410430130320312341), ([[0],[32],[153],[169],[494]],0x410420120230312241), ([[0],[62],[153],[169],[494]],0x410420120230312241), ([[0],[153],[169],[172],[494]],0x310120320240410342432312341), ([[0],[6],[159],[175],[484],[500]],0x431401150453514521231503320302250), ([[0],[153],[169],[352],[494]],0x310120340240432312410), ([[0],[153],[169],[442],[494]],0x432412201130340410413), ([[0],[10],[153],[169],[494],[508]],0x543523542504514401120231423302240450510140420), ([[0],[153],[158],[494]],0x321201), ([[0],[153],[487],[494]],0x210231), ([[0],[153],[169],[301],[494]],0x321201130341), ([[0],[153],[457],[494]],0x321201)]

def co19 : List (List (List ℕ) × ℕ) := [([[0],[153],[169],[310],[489],[508]],0x430310321201140450530), ([[0],[12],[151],[165],[506]],0x420432312341401), ([[0],[153],[338],[494]],0x210231), ([[0],[153],[494],[637]],0x310321), ([[0],[5],[158],[483],[499]],0x431301140421201), ([[0],[153],[494],[588]],0x310321302210), ([[150],[349],[445],[478]],0x320210130), ([[240],[276],[295],[482]],0x321201230), ([[240],[245],[281],[487]],0x310120230), ([[240],[248],[452],[459]],0x320210130321), ([[150],[428],[484],[491]],0x321301120230), ([[30],[155],[439],[449]],0x321302), ([[0],[55],[320],[325]],0x321201), ([[0],[55],[320],[624]],0x320312), ([[60],[427],[484],[509]],0x321201230130), ([[240],[428],[458],[463]],0x320210130), ([[240],[251],[469],[474]],0x321201130), ([[240],[380],[458],[463]],0x320210130), ([[60],[250],[468],[473]],0x321201130), ([[240],[367],[458],[463]],0x320210231130), ([[240],[458],[463],[588]],0x310120320), ([[240],[289],[458],[463]],0x320210130), ([[180],[440],[492],[497]],0x321301120), ([[30],[439],[491],[496]],0x321301120), ([[240],[458],[463],[696]],0x310120320321), ([[240],[458],[463],[618]],0x310120320), ([[150],[439],[491],[496]],0x321301120), ([[180],[445],[497],[502]],0x321301320120), ([[240],[355],[458],[463]],0x321201230130), ([[150],[445],[497],[502]],0x321301120), ([[210],[245],[463],[468]],0x321201130), ([[150],[245],[463],[468]],0x321201130), ([[0],[599],[628]],0x210), ([[0],[7],[360],[605]],0x320310120231), ([[0],[5],[457],[582]],0x321201), ([[0],[37],[360],[455]],0x320310), ([[0],[360],[455],[748]],0x320210), ([[0],[155],[453],[478]],0x310120), ([[0],[155],[261],[472]],0x320210), ([[0],[7],[162],[479]],0x310120), ([[0],[250],[496],[628]],0x210230), ([[0],[158],[303],[571]],0x320210), ([[180],[293],[377],[385],[451],[467]],0x321302310341451504), ([[30],[292],[376],[384],[450],[466]],0x321302310341451504), ([[0],[267],[286],[378],[460],[474]],0x520532312341), ([[270],[277],[362],[384],[458],[474]],0x320312201240450514), ([[30],[337],[365],[373],[484],[498]],0x321302210241451504), ([[0],[286],[297],[378],[460],[474]],0x432312351501), ([[0],[286],[378],[383],[460],[474]],0x543514521501), ([[0],[65],[342],[370],[489],[503]],0x541524432402), ([[0],[151],[342],[370],[489],[503]],0x531321342402251), ([[0],[3],[286],[378],[460],[474]],0x541524532502), ([[150],[355],[361],[383],[502]],0x321201230312301140431340), ([[360],[456],[509]],0x210), ([[0],[271],[342],[370],[378],[489],[503]],0x520532312261641), ([[270],[275],[367],[463],[479]],0x321301140), ([[360],[456],[743]],0x210), ([[0],[271],[286],[370],[378],[460],[474]],0x651625602610531641), ([[0],[286],[370],[378],[387],[460],[474]],0x542514431361601), ([[240],[275],[367],[463],[479]],0x430413321201140230)]

def co20 : List (List (List ℕ) × ℕ) := [([[360],[456],[713]],0x210), ([[0],[181],[342],[370],[378],[489],[503]],0x520532312241462), ([[0],[57],[342],[370],[378],[489],[503]],0x532302350520542514462), ([[0],[286],[378],[474],[653]],0x321341421231301432), ([[0],[274],[342],[370],[489]],0x432412231342402341), ([[0],[286],[378],[460],[474],[743]],0x421201240410431453), ([[0],[184],[342],[370],[489],[503]],0x430320342420412251), ([[0],[286],[378],[474],[574]],0x321341421231301432), ([[0],[244],[342],[370],[489]],0x432412231342402341), ([[0],[3],[289],[381],[463],[477]],0x521532302240), ([[0],[267],[342],[370],[489],[503]],0x541524402410431), ([[0],[286],[331],[378],[460],[474]],0x542514531501), ([[0],[151],[286],[378],[460],[474]],0x541524532502), ([[0],[286],[378],[474],[725]],0x321341421231301), ([[0],[286],[378],[474],[695]],0x321341421231301), ([[0],[286],[378],[460],[474],[545]],0x421201240410431453), ([[0],[286],[378],[460],[474],[515]],0x420210241410451531), ([[0],[275],[286],[378],[474]],0x432412231342402), ([[0],[245],[286],[378],[474]],0x432412231342402), ([[0],[57],[286],[370],[378],[460],[474]],0x620642412231352), ([[0],[286],[361],[370],[378],[460],[474]],0x641401420260610631623351462), ([[0],[181],[286],[370],[378],[460],[474]],0x642402410160620632613352461), ([[0],[87],[286],[370],[378],[460],[474]],0x531521241462602), ([[0],[32],[342],[370],[378],[489],[503]],0x520532312241462), ([[0],[87],[342],[370],[378],[489],[503]],0x532302350520542514462), ([[0],[32],[286],[370],[378],[460],[474]],0x642402460620632613352), ([[60],[249],[359],[509]],0x320210), ([[240],[250],[330],[480]],0x320210), ([[0],[203],[286],[426],[460],[474]],0x320350520512531543423321241), ([[0],[54],[286],[426],[460],[474]],0x542502532514), ([[0],[5],[262],[342],[489],[503]],0x431403423452532), ([[0],[262],[335],[342],[489],[503]],0x432403413451531352), ([[0],[35],[262],[342],[489],[503]],0x320240430413421452351251532), ([[240],[350],[381],[500]],0x321201), ([[240],[350],[500],[710]],0x321301), ([[240],[350],[500],[572]],0x310321), ([[0],[262],[342],[365],[489],[503]],0x432402412451352521), ([[0],[65],[262],[342],[489],[503]],0x320240430413412451351524532), ([[240],[350],[500],[602]],0x310321), ([[0],[205],[262],[342],[489],[492],[503]],0x431403423462632351), ([[0],[262],[295],[342],[489],[492],[503]],0x432403413461352631), ([[0],[175],[262],[342],[489],[492],[503]],0x431403423462461632621231351), ([[0],[213],[286],[426],[460],[471],[474]],0x621602632643641431421423321251), ([[0],[153],[286],[426],[460],[471],[474]],0x621602632643641431421321251423), ([[0],[56],[262],[342],[489],[492],[503]],0x431403423462351632), ([[0],[33],[286],[426],[460],[471],[474]],0x621602632643251423), ([[0],[3],[265],[345],[492],[506]],0x431403423452350532), ([[0],[79],[286],[426],[460],[474]],0x210241251532150513), ([[0],[262],[342],[385],[489],[492],[503]],0x432402412461352621), ([[0],[262],[342],[369],[489],[503]],0x420432312352543514521), ([[0],[63],[286],[426],[460],[471],[474]],0x621602632643251423), ([[0],[262],[342],[489],[503],[698]],0x520512531542534413421), ([[150],[245],[355],[502]],0x310120), ([[240],[350],[355],[481],[497]],0x410421231), ([[240],[481],[497],[654]],0x320310), ([[240],[275],[445],[463],[479]],0x320210140430423412), ([[240],[350],[481],[497],[575]],0x320312301340), ([[0],[258],[286],[426],[460],[474]],0x541524502532), ([[0],[262],[342],[489],[503],[590]],0x521502542534413421), ([[0],[262],[342],[489],[503],[724]],0x432302312453)]

def co21 : List (List (List ℕ) × ℕ) := [([[0],[262],[274],[342],[489],[503]],0x542534403413), ([[0],[262],[342],[489],[503],[620]],0x521502542534413421), ([[0],[64],[262],[342],[489],[503]],0x431403423452532), ([[0],[262],[342],[489],[503],[634]],0x432302312453), ([[0],[184],[262],[342],[489],[503]],0x320240430413351412251532), ([[240],[299],[350],[481],[497]],0x430423402410), ([[0],[262],[342],[489],[503],[694]],0x532302312542), ([[0],[244],[262],[342],[489],[503]],0x541534403423), ([[0],[241],[351],[482],[498]],0x431403310321), ([[60],[278],[448],[452],[466]],0x320340423310312), ([[240],[279],[449],[453],[467]],0x320340423310312), ([[150],[279],[449],[453],[467]],0x430413421402), ([[0],[48],[286],[426],[460],[474]],0x521502532543423), ([[0],[41],[262],[342],[489],[503]],0x431403423452532), ([[0],[168],[286],[426],[460],[474]],0x541524502532), ([[0],[262],[280],[342],[489]],0x210140431430423312), ([[0],[190],[262],[342],[489]],0x430413321), ([[0],[262],[342],[489],[503],[717]],0x542502512531341421), ([[0],[262],[342],[423],[489],[503]],0x531321523342402412451521), ([[0],[262],[333],[342],[489],[503]],0x321251532342403413451531), ([[0],[153],[262],[342],[489],[503]],0x321251531341403423452532), ([[0],[262],[267],[342],[489],[503]],0x542534403450520514531), ([[0],[262],[297],[342],[489],[503]],0x542534403413), ([[0],[151],[286],[426],[460],[474]],0x421251502532543423), ([[60],[259],[339],[486],[500]],0x430410420210), ([[240],[350],[481],[497],[515]],0x320312301340), ([[240],[250],[350],[481],[497]],0x321341301320), ([[0],[6],[249],[342],[489]],0x432302240430413301120241421), ([[0],[6],[151],[342],[489],[503]],0x531321301120251541534403410120230352), ([[0],[6],[70],[342],[489]],0x432302240430413321241421), ([[0],[177],[339],[457]],0x210230), ([[0],[155],[261],[496]],0x320210), ([[0],[280],[454],[479]],0x320210), ([[0],[280],[454],[539]],0x320210), ([[0],[280],[454],[569]],0x320210), ([[0],[280],[454],[659]],0x320210), ([[0],[280],[454],[719]],0x320210), ([[0],[280],[454],[749]],0x320210), ([[0],[157],[348],[509]],0x310120231), ([[0],[280],[291],[454]],0x320210), ([[0],[261],[280],[454]],0x210130), ([[0],[221],[270],[286],[474]],0x432413321302241), ([[0],[270],[286],[474],[671]],0x432312402201410431), ([[0],[270],[286],[474],[653]],0x432312412201431), ([[0],[10],[274],[358],[489]],0x410420230342), ([[0],[10],[184],[358],[489]],0x410420230342), ([[0],[161],[270],[286],[474]],0x432413321302241), ([[0],[270],[286],[474],[604]],0x432312412201431), ([[0],[270],[286],[474],[574]],0x432312412201431), ([[0],[244],[342],[358],[489]],0x432412231302341), ([[0],[10],[41],[342],[358],[489]],0x532503513321541), ([[0],[270],[286],[474],[491]],0x432312402201410431), ([[0],[270],[286],[474],[725]],0x432312412201431), ([[0],[10],[280],[454],[705]],0x310341421432), ([[0],[10],[280],[454],[525]],0x310341421), ([[0],[173],[342],[358],[489]],0x432412231302341), ([[0],[270],[275],[286],[474]],0x432413312301241), ([[0],[245],[270],[286],[474]],0x432413321302241), ([[0],[259],[487],[506]],0x210130), ([[0],[10],[454],[719]],0x210231301120230)]

def co22 : List (List (List ℕ) × ℕ) := [([[0],[10],[454],[749]],0x210231301120230), ([[0],[10],[296],[451],[454],[539]],0x421402250510541401230140450), ([[0],[10],[296],[451],[454],[569]],0x421402250510541401230140450), ([[0],[10],[41],[342],[489],[492]],0x321341451534423403410), ([[0],[360],[600],[642]],0x321201), ([[0],[360],[600],[672]],0x321201), ([[0],[360],[600],[702]],0x321201), ([[0],[360],[600],[732]],0x321201), ([[0],[360],[498],[600]],0x321301), ([[0],[360],[593],[600]],0x321301), ([[0],[360],[533],[600]],0x321301), ([[0],[8],[368],[474],[608],[632]],0x543413321302350403450510541421), ([[0],[8],[182],[368],[474],[608]],0x542514431403420504520210251531), ([[0],[8],[222],[368],[471],[608]],0x320342412453513), ([[0],[8],[368],[471],[551],[608]],0x543524512514401), ([[0],[8],[192],[368],[471],[608]],0x542502512532513), ([[0],[4],[360],[463],[600]],0x410431321342402), ([[0],[8],[368],[471],[521],[608]],0x543524512514401), ([[0],[8],[243],[388],[497],[620]],0x542504430413421514521201502250530), ([[0],[8],[273],[388],[497],[620]],0x542504430413421514521201250530), ([[0],[8],[64],[388],[497],[620]],0x542514521502504430413421201250530), ([[0],[8],[33],[368],[474],[608]],0x542514431403420504520210251531), ([[0],[3],[8],[368],[474],[608]],0x541504510521524402410120210251532), ([[150],[444],[618],[624]],0x321201130), ([[0],[368],[474],[608],[680]],0x432312201240341), ([[0],[368],[474],[511],[608]],0x432412201230431), ([[240],[444],[475],[478],[612],[614],[657]],0x621652532312241401160630631351563), ([[240],[296],[444],[481],[484],[602],[604]],0x531503540514401460620230312), ([[0],[10],[258],[499],[502],[620],[622]],0x654635603340463653613321605), ([[240],[444],[475],[478],[612],[614],[729]],0x531521562612241401130360563), ([[240],[444],[475],[478],[612],[614],[699]],0x653513521562612241401130360), ([[0],[11],[166],[259]],0x321302), ([[0],[248],[378],[489],[492],[674]],0x541421431403423312310351), ([[0],[248],[378],[489],[492],[559]],0x321342403310413451351), ([[0],[248],[378],[489],[492],[751]],0x321342403413451350510351), ([[0],[5],[248],[378],[489],[492]],0x321201351501140420), ([[0],[248],[378],[489],[492],[706]],0x532302342403310250), ([[0],[248],[335],[378],[489],[492]],0x432403453504410320210231), ([[0],[35],[248],[378],[489],[492]],0x431403453504310140420), ([[0],[248],[378],[489],[492],[628]],0x510521231302342403310250), ([[0],[155],[248],[378]],0x321201), ([[0],[79],[248],[250],[422],[489],[492]],0x631643423413352503520312), ([[0],[248],[358],[489],[573]],0x210240432), ([[240],[350],[481],[551]],0x321301), ([[240],[350],[481],[755]],0x321301), ([[240],[281],[350],[481]],0x210130321320), ([[0],[262],[342],[459],[503]],0x432302312), ([[0],[262],[342],[503],[549]],0x432402412), ([[0],[175],[286],[426],[460]],0x431321421201423), ([[0],[248],[274],[358],[489]],0x310320342), ([[0],[248],[358],[364],[489]],0x432312302210), ([[0],[64],[248],[358],[489]],0x320310321341), ([[0],[184],[248],[358],[489]],0x320310341), ([[0],[14],[69],[262],[342],[503]],0x420210241432452), ([[0],[5],[452],[481]],0x320310), ([[0],[2],[450],[511]],0x321302), ([[0],[7],[455],[622]],0x320210), ([[0],[241],[439],[474]],0x310120321), ([[0],[177],[596],[621]],0x310320210130), ([[150],[384],[438],[456]],0x210231302)]

def co23 : List (List (List ℕ) × ℕ) := [([[150],[384],[438],[540]],0x210231301302), ([[150],[384],[438],[587]],0x320310), ([[150],[384],[438],[486]],0x210231302), ([[150],[384],[438],[720]],0x210231302301), ([[150],[368],[384],[438],[516]],0x431423302), ([[150],[368],[384],[438],[482],[685]],0x531523302542412201150520), ([[150],[384],[438],[527]],0x320310), ([[150],[251],[384],[438]],0x320312301), ([[150],[368],[384],[438],[576]],0x431423302), ([[150],[263],[311],[377]],0x320210), ([[0],[160],[166],[345],[378],[492]],0x320340450520542432413321), ([[0],[160],[166],[378],[492],[716]],0x520530340420432352513), ([[0],[166],[378],[387],[492]],0x310320240410421231), ([[0],[158],[319],[506]],0x321201230), ([[240],[252],[432],[467]],0x320310), ([[180],[263],[505],[617]],0x321302), ([[240],[482],[624],[637]],0x210130320), ([[240],[482],[624],[739]],0x210130320), ([[180],[440],[473],[618]],0x321201130), ([[240],[367],[482],[624]],0x320210231302130), ([[240],[482],[624],[696]],0x210130321320), ([[240],[355],[482],[624]],0x320210231130), ([[30],[245],[487],[629]],0x321201230130), ([[240],[482],[588],[624]],0x310120230), ([[240],[482],[618],[624]],0x310120230), ([[150],[245],[487],[629]],0x321201130), ([[240],[277],[482],[624]],0x321302), ([[240],[482],[624],[727]],0x210130320), ([[240],[482],[559],[624]],0x310120230), ([[240],[245],[487],[629]],0x321302), ([[0],[177],[267],[621]],0x310120), ([[30],[421],[629]],0x210), ([[240],[337],[624]],0x210), ([[240],[624],[636]],0x210), ([[240],[624],[666]],0x210), ([[60],[267],[509],[621]],0x321302), ([[240],[242],[482],[624]],0x210130), ([[240],[441],[474],[619]],0x321302), ([[30],[262],[504],[616]],0x321302), ([[240],[338],[482],[624]],0x321302), ([[240],[482],[624],[709]],0x321201), ([[240],[380],[482],[624]],0x320210130), ([[60],[440],[473],[618]],0x321201130), ([[60],[427],[460],[605]],0x321201230130312), ([[240],[428],[461],[606]],0x321201130), ([[240],[363],[482],[624]],0x321302), ([[240],[482],[624],[692]],0x321201), ([[240],[351],[482],[624]],0x321302), ([[30],[427],[460],[605]],0x321302), ([[180],[428],[461],[606]],0x321302), ([[240],[482],[529],[624]],0x321301), ([[240],[482],[584],[624]],0x321301), ([[240],[482],[614],[624]],0x321301), ([[150],[249],[491],[603]],0x321302), ([[0],[250],[358],[513]],0x320310321), ([[240],[337],[348]],0x210), ([[240],[348],[636]],0x210), ([[0],[160],[184],[250],[358]],0x420230342412), ([[0],[82],[310],[508]],0x320310), ([[150],[256],[311],[498]],0x321201230)]

def co24 : List (List (List ℕ) × ℕ) := [([[0],[157],[438],[455]],0x320310), ([[0],[155],[166],[453]],0x310120231), ([[240],[246],[438],[486]],0x321302), ([[0],[3],[6],[479],[517]],0x421201401130240), ([[0],[2],[5],[8],[447],[492]],0x421402230352), ([[0],[3],[61],[487]],0x310120), ([[0],[3],[150],[487]],0x310120), ([[0],[3],[240],[487]],0x310120), ([[0],[3],[479],[487]],0x310120), ([[0],[5],[10],[31],[451]],0x410421201130341), ([[0],[5],[10],[270],[451]],0x321201130341), ([[0],[5],[10],[38],[492]],0x321201130341), ([[0],[3],[8],[66],[490]],0x430320310120231413321), ([[0],[2],[5],[10],[368],[492]],0x541431421524432302340), ([[0],[5],[10],[187],[492]],0x321201130341301), ([[0],[2],[5],[10],[247]],0x431421231321302340), ([[0],[5],[10],[451],[720]],0x421201140431421), ([[0],[2],[5],[10],[492],[577]],0x432312351521241402250512531431423), ([[0],[2],[5],[10],[697]],0x421201140431321302340), ([[0],[2],[5],[10],[517]],0x421201140431), ([[0],[2],[5],[10],[447],[492]],0x532312341421251502240412531523), ([[0],[5],[10],[33],[451]],0x410421201130340410), ([[0],[5],[10],[63],[451]],0x410421201130), ([[0],[5],[10],[66],[492]],0x421401120231342412), ([[0],[2],[5],[10],[481],[492]],0x532502230312241), ([[0],[5],[10],[153],[451]],0x410421201130340), ([[0],[5],[10],[183],[451]],0x431403310120241431410), ([[0],[5],[10],[275],[492]],0x421401120231342412), ([[0],[5],[10],[363],[451]],0x431403310120241431410), ([[0],[2],[5],[10],[325],[492]],0x532502230312241), ([[0],[5],[10],[245],[492]],0x421201401120230342412), ([[0],[5],[10],[451],[539]],0x310321201140431), ([[0],[5],[10],[451],[599]],0x310321201140431), ([[0],[2],[5],[10],[492],[589]],0x432402230352512541531534423), ([[0],[5],[451],[708]],0x210230), ([[0],[2],[5],[10],[492],[656]],0x432312351521241402230350520512531431423), ([[0],[2],[5],[10],[492],[619]],0x432312351521241402230350520532512531431423), ([[0],[2],[5],[10],[492],[686]],0x432402230312251531), ([[0],[2],[5],[10],[357],[492]],0x532312341421251502230340420412531523), ([[0],[5],[451],[588]],0x320210), ([[0],[5],[451],[528]],0x320210), ([[0],[2],[5],[10],[451],[492]],0x532502230312241), ([[0],[2],[5],[10],[441],[492]],0x532502230312241), ([[0],[2],[5],[10],[63]],0x321302241240), ([[0],[2],[5],[10],[492],[608]],0x432402230352512541531534423), ([[0],[2],[5],[10],[482],[492]],0x532502230312241431), ([[0],[2],[5],[10],[152],[492]],0x532502230312241), ([[0],[2],[5],[10],[242],[492]],0x532502230312241), ([[0],[5],[10],[180],[451]],0x410421201130341), ([[0],[2],[5],[481],[626]],0x410120230312341421231), ([[0],[2],[5],[325],[626]],0x410120230312341421231), ([[0],[2],[5],[451],[626]],0x310140120341421231), ([[0],[2],[5],[441],[626]],0x410130120421231320), ([[0],[2],[5],[7],[164],[492]],0x421231342402450534453), ([[0],[2],[5],[7],[248],[478]],0x542402512201210514150531341421), ([[0],[2],[5],[7],[14],[492]],0x421231342402450453534), ([[0],[2],[7],[478],[485]],0x420210231130341421342402), ([[0],[5],[162],[254],[490]],0x431301340420412120241), ([[0],[55],[316],[434],[473]],0x421402430310341120241), ([[0],[162],[254],[273],[490]],0x410420230342431310341)]

def co25 : List (List (List ℕ) × ℕ) := [([[0],[64],[162],[254],[490]],0x421402430310120241341), ([[0],[162],[243],[254],[490]],0x421401430320210342241), ([[0],[162],[254],[303],[490]],0x420230310341410342431), ([[30],[305],[439],[449]],0x321302), ([[0],[6],[168],[264],[309],[496]],0x321301120140420421452), ([[0],[6],[168],[264],[279],[496]],0x321301120140421420452), ([[0],[6],[168],[249],[496]],0x210130321320342), ([[150],[155],[246],[444]],0x320210231), ([[240],[248],[598],[622]],0x320210), ([[0],[260],[612],[637]],0x321301), ([[150],[156],[444],[624]],0x321302), ([[0],[151],[246],[457]],0x320210130), ([[0],[175],[436],[444]],0x321201), ([[0],[246],[258],[539]],0x320310120230), ([[0],[258],[426],[539]],0x320310210130), ([[0],[177],[249],[436]],0x310120), ([[0],[274],[461],[519]],0x320312), ([[0],[6],[88],[484]],0x321301120231), ([[0],[2],[6],[459],[517]],0x431321241431403), ([[0],[9],[170],[235]],0x320310), ([[0],[7],[16],[161],[256],[289]],0x532543504520512), ([[0],[7],[16],[161],[256],[259]],0x532543504520512), ([[0],[7],[16],[80],[161],[256]],0x431423302350543), ([[0],[7],[16],[256],[696]],0x420430413412), ([[0],[7],[69],[324],[439],[483]],0x432403352543450514520), ([[0],[7],[16],[256],[618]],0x431403420412), ([[0],[7],[39],[324],[439],[483]],0x432403352543450514520), ([[0],[7],[57],[161],[256],[457]],0x432413352543451504521), ([[0],[7],[16],[256],[319]],0x431403420412), ([[0],[7],[16],[161],[256],[445]],0x320310150540534321352), ([[0],[7],[16],[161],[256],[355]],0x320310150321352502540534), ([[0],[7],[16],[161],[175],[256]],0x320310140321342402450534), ([[0],[7],[16],[145],[161],[256]],0x420410130350543421432), ([[0],[7],[16],[55],[161],[256]],0x420410130421432302350543), ([[0],[5],[12],[21],[166],[261]],0x431421201150540432403), ([[270],[485],[617]],0x210), ([[180],[485],[617]],0x210), ([[0],[175],[506],[608]],0x321201), ([[0],[457],[602],[612]],0x321201), ([[0],[457],[612],[710]],0x321301), ([[0],[5],[457],[612]],0x321201), ([[450],[605],[659]],0x210), ([[450],[605],[749]],0x210), ([[450],[503],[605]],0x210), ([[450],[605],[737]],0x210), ([[450],[605],[707]],0x210), ([[450],[605],[677]],0x210), ([[0],[175],[626],[751]],0x320310), ([[450],[605],[647]],0x210), ([[0],[175],[626],[686]],0x320310), ([[0],[7],[16],[303],[492],[601]],0x541521524502412530), ([[0],[9],[187],[485]],0x310120), ([[0],[7],[16],[303],[492],[541]],0x410150521502530), ([[0],[9],[457],[749]],0x310120), ([[0],[9],[67],[485]],0x310120), ([[0],[7],[16],[439],[492]],0x320312241), ([[0],[7],[16],[240],[492]],0x431321302241), ([[0],[7],[16],[61],[303],[492]],0x430320352450514513431321302524512251), ([[0],[9],[360],[457]],0x310120), ([[0],[9],[457],[719]],0x310120)]

def co26 : List (List (List ℕ) × ℕ) := [([[0],[7],[16],[303],[451],[492]],0x510140421402430), ([[0],[14],[153],[268],[317],[504]],0x432312351501341453530543), ([[0],[14],[153],[234],[268],[317]],0x542412431301451534340453), ([[0],[14],[153],[268],[317],[684]],0x432312351501341453530543), ([[0],[14],[49],[175],[309],[434]],0x543504520530210523251532), ([[0],[14],[153],[268],[317],[414]],0x432312351341501453530543), ([[0],[14],[153],[268],[317],[515]],0x432312351341501453530543), ([[0],[14],[259],[506],[613]],0x421201230), ([[0],[14],[153],[175],[317],[506],[613]],0x542432412451534463653503), ([[0],[14],[153],[317],[506],[613],[618]],0x620612601120231351561640543362463653645604), ([[0],[14],[153],[259],[506],[691]],0x510531301120230530340), ([[0],[14],[153],[175],[317],[506],[691]],0x542432412461463654534503), ([[0],[161],[457],[459],[577]],0x421431423312302), ([[0],[161],[457],[549],[577]],0x432302312241431), ([[0],[161],[457],[577],[609]],0x432402412231341), ([[0],[14],[153],[317],[506],[618],[691]],0x520512501120231361651540352563643453645504), ([[0],[14],[153],[234],[317],[506],[691]],0x532342412461654543564634653543503), ([[0],[14],[153],[317],[506],[684],[691]],0x643613301120240430463653645534350504), ([[0],[14],[49],[175],[309],[471],[591]],0x543423403360653563623652532512), ([[0],[14],[153],[317],[414],[506],[691]],0x653613301120250530563643654534340504), ([[0],[14],[153],[317],[506],[515],[691]],0x643613301120240430463653645534350504), ([[0],[157],[162],[455]],0x310120), ([[0],[82],[316],[508]],0x210130), ([[0],[14],[153],[241],[259],[506]],0x430310341401120240450), ([[0],[14],[153],[175],[241],[317],[506]],0x542532512541543564635603), ([[0],[14],[153],[241],[317],[506],[618]],0x643624432412431453514561564605), ([[0],[14],[84],[153],[241],[317],[506]],0x320310120230352251542513541564625602), ([[0],[151],[498],[719]],0x321301), ([[0],[155],[166],[261]],0x320310), ([[0],[177],[436],[699]],0x310120), ([[150],[241],[325],[439]],0x321302210130), ([[0],[3],[156],[431],[445],[495]],0x540534420423452502532312241401210), ([[0],[79],[175],[246],[260]],0x421402230310120), ([[0],[175],[199],[260]],0x310321302210), ([[0],[175],[260],[289]],0x310320), ([[0],[175],[246],[260],[379]],0x431301120240410), ([[0],[153],[428],[668]],0x320310), ([[0],[153],[428],[601]],0x320310), ([[0],[153],[428],[728]],0x210231302310), ([[0],[153],[428],[638]],0x310320), ([[0],[153],[428],[442],[698]],0x421201130340410), ([[0],[153],[428],[674]],0x210231302310), ([[0],[153],[428],[751]],0x320310), ([[0],[153],[428],[541]],0x320310), ([[0],[153],[428],[656]],0x210231302310), ([[0],[153],[428],[686]],0x310320), ([[0],[153],[357],[428],[442]],0x321301140420210), ([[0],[153],[428],[442],[535]],0x421231302340413341), ([[0],[153],[428],[442],[565]],0x421231342402410341), ([[0],[153],[206],[428],[442]],0x321341403420412421), ([[0],[153],[236],[428],[442]],0x321341403420412421), ([[0],[57],[153],[428],[442]],0x321342403410412421), ([[0],[153],[442],[601]],0x310120230310), ([[0],[153],[442],[541]],0x320210130310), ([[0],[7],[152],[166],[302],[455]],0x510120250241431510), ([[0],[50],[159],[175],[325]],0x430420310), ([[0],[39],[153],[303],[319]],0x420230310), ([[0],[69],[153],[303],[319]],0x420230310), ([[0],[153],[308],[319]],0x310120), ([[0],[153],[218],[319]],0x310120)]

def co27 : List (List (List ℕ) × ℕ) := [([[0],[153],[278],[319]],0x310120), ([[0],[153],[188],[319]],0x310120), ([[0],[153],[248],[319]],0x310120), ([[0],[153],[319],[607]],0x310120), ([[0],[153],[319],[547]],0x310120), ([[0],[153],[319],[457]],0x310120), ([[0],[153],[319],[577]],0x310120), ([[0],[153],[319],[517]],0x310120), ([[0],[153],[319],[447]],0x310120), ([[0],[88],[159],[175],[325]],0x430420310), ([[0],[9],[175],[440]],0x320210), ([[0],[7],[162],[323]],0x310120), ([[0],[7],[257],[485]],0x321301), ([[0],[10],[153],[303],[490],[492]],0x520512201130341230310), ([[0],[10],[153],[303],[492],[525]],0x420412201150531230310), ([[0],[10],[153],[303],[492],[664]],0x420412201150531230310), ([[0],[10],[153],[255],[303],[492]],0x520512201140431240410), ([[0],[10],[153],[303],[492],[705]],0x420210412251531), ([[0],[10],[153],[303],[492],[627]],0x420210412251531), ([[0],[10],[55],[153],[303]],0x430320410), ([[0],[10],[74],[155],[305]],0x431421301), ([[0],[10],[44],[155],[305]],0x431421301), ([[0],[10],[153],[165],[303],[492]],0x520512201140431240410), ([[0],[155],[700]],0x210), ([[0],[10],[37],[155],[305],[451]],0x521531523302241452514431301), ([[0],[10],[67],[155],[305],[451]],0x541531523302431301), ([[0],[10],[32],[153],[303],[492]],0x432412402230352503340410), ([[0],[10],[153],[303],[492],[494]],0x420412201130351230310), ([[0],[10],[153],[303],[492],[529]],0x420412201130351230310), ([[0],[10],[153],[303],[492],[668]],0x420412201130351230310), ([[0],[10],[155],[599]],0x321201), ([[0],[10],[155],[629]],0x321201), ([[0],[10],[153],[303],[492],[728]],0x420412201130351230310), ([[0],[10],[155],[719]],0x321201301120230), ([[0],[10],[155],[749]],0x321201301120230), ([[0],[10],[153],[303],[492],[698]],0x420412201130351230310), ([[0],[155],[451],[708]],0x321301120231230), ([[0],[10],[155],[337],[451]],0x432413421432312302201), ([[0],[10],[153],[289],[303]],0x420230410), ([[0],[10],[153],[303],[739]],0x420230310), ([[0],[10],[153],[303],[541]],0x420230310), ([[0],[10],[153],[303],[492],[690]],0x531543403450520542503230310), ([[0],[10],[153],[303],[361],[492]],0x520530543413301120251502230310), ([[0],[10],[153],[303],[492],[510]],0x532513503520542230310), ([[0],[10],[153],[181],[303],[492]],0x432413403320352502240410), ([[0],[10],[153],[303],[505]],0x420230310), ([[0],[10],[153],[303],[451]],0x420230310), ([[0],[10],[155],[707]],0x321201), ([[0],[10],[49],[155],[305]],0x431421301), ([[0],[10],[153],[303],[410]],0x420230310), ([[0],[10],[153],[303],[511]],0x420230310), ([[0],[10],[78],[155]],0x321301), ([[0],[10],[155],[257]],0x321201), ([[0],[11],[166],[588]],0x321302), ([[0],[8],[256],[258],[498]],0x320312201130340342), ([[0],[8],[256],[258],[533]],0x430310120231342), ([[0],[8],[256],[258],[672]],0x430310120231342), ([[0],[4],[8],[256],[258],[515]],0x431401451501450520), ([[150],[245],[319],[487]],0x321301120230), ([[150],[246],[434],[467]],0x320312201130)]

def co28 : List (List (List ℕ) × ℕ) := [([[0],[9],[56],[445],[476]],0x420230310), ([[0],[9],[252],[342],[496]],0x431321201), ([[0],[9],[42],[252],[496]],0x421231301), ([[0],[9],[252],[281],[496]],0x431321201), ([[0],[9],[252],[496],[731]],0x431421201), ([[0],[9],[191],[252],[496]],0x421231301), ([[0],[9],[252],[496],[641]],0x431421201), ([[0],[4],[9],[252],[304]],0x432412231302), ([[0],[4],[9],[252],[274]],0x421231432302), ([[0],[4],[9],[95],[252]],0x432312241402), ([[0],[4],[9],[252],[580]],0x432402210231302), ([[0],[4],[9],[252],[719]],0x321302201240), ([[0],[4],[9],[252],[659]],0x321201240432302), ([[0],[4],[9],[252],[520]],0x432402210231302), ([[0],[4],[9],[252],[749]],0x321302201240), ([[0],[4],[9],[252],[485]],0x321302201240), ([[0],[4],[9],[252],[360]],0x321302201240), ([[0],[4],[9],[252],[689]],0x321201240432302), ([[0],[4],[9],[252],[330]],0x321201240432302), ([[0],[4],[9],[121],[252]],0x421402201230), ([[0],[4],[9],[252],[390]],0x321302201240), ([[0],[9],[208],[445],[476]],0x420432403302310), ([[0],[4],[9],[252],[394]],0x431423302), ([[0],[4],[9],[252],[364]],0x431423302), ([[0],[4],[9],[125],[252]],0x421402231), ([[0],[9],[252],[369],[496]],0x431423412312201), ([[0],[9],[252],[496],[533]],0x431421201), ([[0],[9],[252],[496],[713]],0x431421201), ([[0],[9],[252],[496],[563]],0x431421201), ([[0],[9],[252],[496],[743]],0x431421201), ([[0],[4],[9],[244],[252]],0x421231342402), ([[0],[4],[9],[65],[252]],0x421231342402), ([[0],[4],[9],[252],[539]],0x321201240432302), ([[0],[4],[9],[252],[479]],0x321201240432302), ([[0],[4],[9],[252],[569]],0x321201240432302), ([[0],[4],[9],[252],[509]],0x321201240432302), ([[0],[4],[9],[252],[455]],0x321201240432302), ([[0],[4],[9],[180],[252]],0x421201230342402), ([[0],[4],[9],[150],[252]],0x421201230342402), ([[0],[4],[9],[210],[252]],0x421201230342402), ([[0],[4],[9],[31],[252]],0x421201230342402), ([[0],[4],[9],[252],[463]],0x321302241431), ([[0],[4],[9],[252],[528]],0x431421231302), ([[0],[4],[9],[252],[397]],0x431421231302), ([[0],[4],[9],[252],[667]],0x431421231302), ([[0],[4],[9],[217],[252]],0x421402231341), ([[0],[4],[9],[252],[487]],0x321302201240410431), ([[0],[4],[9],[252],[708]],0x431421231302), ([[0],[4],[9],[252],[337]],0x431421231302), ([[0],[4],[9],[252],[600]],0x431421231302), ([[0],[4],[9],[157],[252]],0x421231401130341), ([[0],[9],[205],[445],[476]],0x420230310), ([[240],[246],[438],[497]],0x321301120320), ([[0],[241],[445],[450]],0x320310), ([[0],[69],[243],[483]],0x320310), ([[0],[188],[243],[483]],0x320310), ([[0],[243],[483],[517]],0x320210), ([[0],[39],[243],[483]],0x320310), ([[0],[50],[445],[450]],0x320310), ([[0],[243],[278],[483]],0x320310)]

def co29 : List (List (List ℕ) × ℕ) := [([[0],[243],[483],[577]],0x320210), ([[150],[241],[263],[439]],0x310120)]

def co : List (List (List ℕ) × ℕ) := co0 ++ (co1 ++ (co2 ++ (co3 ++ (co4 ++ (co5 ++ (co6 ++ (co7 ++ (co8 ++ (co9 ++ (co10 ++ (co11 ++ (co12 ++ (co13 ++ (co14 ++ (co15 ++ (co16 ++ (co17 ++ (co18 ++ (co19 ++ (co20 ++ (co21 ++ (co22 ++ (co23 ++ (co24 ++ (co25 ++ (co26 ++ (co27 ++ (co28 ++ (co29)))))))))))))))))))))))))))))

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

lemma co_ok : ∀ r ∈ co, cutOk r = true := by
  intro r h
  simp only [co, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

def qo0 : List (List ℕ × List ℕ) := [([85,246,264,276,385,445,575,714],[450]), ([145,264,343,384,433,445,575,714],[450]), ([198,258,288,337,367,378,397,427,527,528,587,588,707,708],[450]), ([174,186,246,276,445,473,503,515,557,575,617,695,737],[450]), ([246,264,276,343,433,445,575,714],[450]), ([241,259,271,338,428,440,570,709],[475]), ([85,264,276,306,385,575,605,714],[450]), ([49,79,109,139,198,199,258,288,289,378,379,528,588,708],[450]), ([69,99,165,219,248,278,309,369,399,464,548,608],[320]), ([38,128,157,187,217,301,338,367,397,428,600],[475]), ([37,67,97,127,186,246,276,337,366,367,397,427,527,587,707],[450]), ([4,343,433],[450,461]), ([145,163,343,384,445,575,606,714],[450]), ([156,174,186,216,455,473,503,515,545,557,617,635,695,725,737],[450]), ([174,186,216,276,306,473,503,515,545,557,575,605,617,695,725,737],[450]), ([67,97,163,187,217,246,276,307,367,397,606],[450]), ([174,186,246,276,445,515,575,617,695],[450]), ([145,174,354,384,414,445,473,503,515,557,575,617,695,737],[450]), ([80,241,259,271,380,440,570,709],[475]), ([78,108,174,198,228,257,287,318,378,408,617],[461]), ([165,248,278,345,447,464,548,577,608,644,716,746],[320]), ([246,264,276,575,714],[450]), ([164,255,344,424,463,643],[14,264,320]), ([83,113,179,233,262,292,323,478,562,622],[244]), ([241,259,271,338,428,440,709],[475]), ([177,189,249,279,448,476,506,518,560,578,620,698,740],[453]), ([162,192,216,222,306,372,402,461,521,545,551,605,701,731],[450]), ([174,186,216,276,306,515,545,575,605,617,695,725],[450]), ([163,246,276,343,445,575,606,714],[450]), ([8,38,67,97,128,163,187,217,307,367,397],[450,461]), ([80,241,259,271,380,440,709],[475]), ([20,49,50,79,109,139,140,199,289,379],[450]), ([69,99,165,219,248,278,309,464,548,608],[320]), ([38,128,157,187,217,301,338,367,397,428],[475]), ([274,304,359,449,460,484,490,519,544,579,658,688,724],[431]), ([274,304,341,431,490,573,603,652,670,712,724],[449]), ([257,277,307,426,493,727],[9,447,450]), ([280,310,335,425,466,490,496,525,550,585,634,664,730],[437]), ([46,76,106,136,255,425,525,585,705],[437]), ([188,248,278,447,458,464,482,488,517,548,577,644,662,746],[320]), ([5,64,94,125,274,304,364,394,573,603],[328]), ([85,246,264,276,295,385,445,575,714],[266,450]), ([156,174,186,216,455,515,545,617,635,695,725],[450]), ([85,216,264,276,306,385,396,545,575,605,714,725],[312,450]), ([309,334,424,465,489,495,524,584,633,663],[436]), ([203,263,293,342,402,432,473,497,503,532,592,641,653,671,713,731,743],[450]), ([174,186,246,276,473,503,515,557,575,617,695,737],[450]), ([216,306,330,390,420,461,521,545,551,605,701,731],[438,450]), ([339,369,399,429,530,590,614,692,710],[14,320]), ([168,198,222,228,312,378,402,408,467,527,551,557,611,707,731,737],[450]), ([49,139,168,198,228,312,378,408,611],[450]), ([168,222,228,312,402,408,467,473,497,503,551,557,611,731,737],[450]), ([9,39,68,69,98,99,129],[619]), ([11,70,100,131,280,310,370,400,579,609],[304]), ([23,236,326],[14,450]), ([54,84,114,145,174,354,384,414,473,503],[450]), ([37,97,127,186,216,276,306,337,366,367,396,397,427,527,587,707],[450]), ([259,271,301,338,428,570,600,709],[475]), ([177,272,302,357,452,458,482,488,542,722],[429]), ([166,226,268,310,347,437,496,609,676,718],[335])]

def qo1 : List (List ℕ × List ℕ) := [([343,379,570,714],[263,450,475]), ([145,445,515,527,557,575,587,617,695,707,737],[450]), ([19,78,108,174,318,617],[611]), ([379,527,557,587,617,707,708,737],[19,450]), ([43,73,133,252,343,373,422,433],[450,461]), ([8,67,247,277,576],[600]), ([8,67,97,163,307,606],[600]), ([64,94,160,214,243,273,304,364,394,459,543,603],[315]), ([8,67,97,163,307],[301,450]), ([179,274,304,359,454,460,478,484,490,508,544,658,688,724],[431]), ([80,241,259,271,440,570,709],[475]), ([174,269,299,354,473,503,653,683,719,749],[257]), ([140,259,338,379,428,440,570,709],[475]), ([159,177,189,219,458,476,506,518,548,560,620,638,698,728,740],[453]), ([88,249,267,279,388,448,578,717],[453]), ([145,264,384,433,445,575,714],[450]), ([246,264,276,433,445,575,714],[450]), ([272,302,339,429,488,571,601,632,650,668,710,722,740],[447,453]), ([159,177,189,219,290,320,476,506,560,620,740],[447,453]), ([249,267,279,346,436,448,578,717],[453]), ([20,49,50,79,109,139,140,199,289],[450]), ([50,170,199,283,289,313,350,469,499,649,733,739],[450]), ([124,243,273,352,363,424,442,572,584,651,693,723],[327]), ([121,330,360,390,421,521,581,605,701,713],[13,450]), ([199,289,379,527,528,557,587,588,617,707,708,737],[19,450]), ([168,348,467,473,497,503,551,557,605,611,647,659,677,713,719,731,737,749],[13,450]), ([145,384,414,445,515,527,557,575,587,617,695,707,737],[450]), ([131,250,280,359,370,431,449,579,591,658,700,730],[304]), ([53,173,202,262,292,316,472,502],[244,507]), ([156,216,330,390,455,461,485,521,545,551,659,701,731,749],[450]), ([237,327,417,460,466,483,490,518,550,687],[172,388]), ([154,179,214,591,622],[172,388]), ([76,189,196,255,376,459,465,483,489,518,639,645,663,687,705],[172,388]), ([189,459,483,518,520,550,610,639,687],[172,388]), ([66,96,162,192,216,306,372,461,545,605],[14,244,450]), ([161,232,322,341,460,466,472,478,490,496,502,550,562,640,670,730],[244,388]), ([161,232,322,341,460,478,502,520,550,562,640,700,730],[244,388]), ([179,322,478,520,550,562,580,610,622,700,730],[388]), ([7,28,87,117],[65,388]), ([69,165,248,278,345,369,464,548,608,716],[320,388]), ([309,495,507,530,590,608,639,669,675,687,741,752],[388]), ([154,214,309,453,459,465,483,489,495,543,608,645,663,675],[388]), ([156,216,330,390,396,455,461,485,491,545,659,725,749],[312,450]), ([276,360,575],[2,446,450]), ([38,128,157,217,338,428,487,600,667],[446]), ([346,406,436,477,501,507,561,596,639,645,657,675,687,729,735,741],[328]), ([173,256,286,353,425,472,556,585,616,652,694,724],[328]), ([173,203,472,532,556,562,610,616,653,671,677,754],[18,312]), ([271,301,338,428,487,570,600,649,667,721],[446]), ([85,216,264,276,295,306,385,545,575,605,714],[266,312,450]), ([69,99,219,248,278,309,369,399,464,548,608],[320]), ([125,274,304,364,394,425,490,525,573,585,603,652,670,724],[328]), ([95,159,274,304,395,458,490,724],[1,14,328]), ([128,247,277,356,367,428,446,576,588,655,697,727],[301]), ([98,218,277,307,308,398,463,487,493,637,667,727],[326]), ([77,107,173,227,256,286,317,377,407,472,556,616],[328]), ([47,77,107,167,196,227,256,286,347,377,407,466,472,496,556],[328]), ([152,277,307,332,457,463,487,493,547,576,606,643,655,673,727,745],[314,450]), ([158,188,212,218,302,398,457,458,482,517,547,727],[314]), ([70,249,261,291,340,370,430,590,699,711],[166])]

def qo2 : List (List ℕ × List ℕ) := [([75,173,254,353,616,694],[166,328]), ([0,27,89],[320,328,436]), ([332,392,422,457,463,487,493,547,576,606,643,655,673,721,727,745],[14,314,450]), ([52,82,112,142,242,442,512,572],[260]), ([121,122,421,422],[450]), ([39,69,99,159,188,219,248,278,339,369,399,458,464,488,548],[320]), ([85,264,276,295,306,385,575,605,714],[266,450]), ([164,218,224,308,398,404,463,469,493,499,547,553,607,727,733],[320]), ([264,276,306,575,605],[450]), ([90,156,299,330,390,455,485,659,749],[450]), ([172,226,232,316,406,412,471,477,501,507,561,735,741],[328]), ([166,279,309,346,465,495,578,608,639,645,657,675,687,729],[328]), ([72,192,251,252,282,372,521,545,701,743],[264,348]), ([114,144,244,383,413,414,443,444,514,574],[26,264]), ([244,414,443,444,514,515,574],[26,264]), ([23,116,326,625],[14,264,320,450]), ([156,216,251,330,390,420,455,461,485,521,545,701],[348,450]), ([309,465,489,495,524,554,584,608,614,645,663,669,675,752],[16]), ([88,145,208,268],[0,16,24,450]), ([23,326,625],[14,320,440]), ([23,326,625],[14,320,450]), ([271,301,457,487,570,576,600,606,637,649,667,721],[8,450]), ([164,255,344,424,463,643],[14,247]), ([156,251,330,390,420,455,461,485,521,701],[438,450]), ([17,47,107,137,196,226,286,316,472],[24,438]), ([156,251,281,330,390,420,455,461,485,521,551,701,731],[438,450]), ([173,256,286,353,425,472,556,585,616,652,694,724],[298]), ([156,216,330,390,420,455,461,485,521,545,551,701,731],[438,450]), ([77,107,173,256,286,472,556,616],[298]), ([429,614,692],[14,320]), ([154,172,184,214,453,471,501,513,543,555,615,633,693,723,735],[208]), ([187,246,247,277,416,446,517,547,576,745],[266,450]), ([153,248,278,333,452,458,464,482,488,548,632,662],[266,320]), ([63,93,159,213,242,272,303,458,542,602],[284]), ([332,392,422,457,463,487,523,547,553,643,703,721,733,745],[450]), ([85,264,276,385,445,575,714],[450]), ([32,92,122,271,301,332,392,422,457,487,541,721],[450]), ([271,301,356,446,457,487,541,576,655,721],[428]), ([174,186,276,445,473,503,515,557,575,617,695,737],[450]), ([344,404,475,535,559,565,619,643,655,697,715,727,733,745],[464]), ([69,248,368,369,589,619,697,698],[464]), ([42,72,102,132,262,432,532,592],[250]), ([277,307,344,434,493,576,606,655,673,727],[152]), ([36,96,126,256,426,526,586,706],[244]), ([72,102,162,192,216,222,251,281,306,372,402,461,521,551,701,731],[258,450]), ([170,206,230,469,475,476,499,500,535,559,656,674],[152]), ([236,308,356,416,494,517,577,607,619,644,656,674,686,697],[487]), ([118,178,232,238,297,322,327,412,418,453,477,483,507,567,747],[244,304]), ([25,26,114,145,414],[244,616]), ([84,85,263,264,384,713],[450]), ([172,285,315,352,501,584,596,614,626,633,645,663,681,735],[244,304]), ([12,41,42,71,72,132,191,341,371],[14,430]), ([4,34,124,153,327,626],[602]), ([10,69,99,165,309,608],[602]), ([161,286,316,341,460,466,472,490,496,502,556,640,670,736],[244]), ([9,154,214],[18,250]), ([292,322,466,472,478,490,496,502,508,562,646,652,664,670,676,682,742,753],[250]), ([198,258,288,337,367,378,397,427,528,587,588,708],[450]), ([162,216,222,306,402,461,467,473,491,497,503,545,551,557,605,725,731,737],[450]), ([247,277,334,424],[18,25])]

def qo3 : List (List ℕ × List ℕ) := [([49,50,79,109,139,140,199,289,379],[450]), ([64,243,255,285,334,364,424,584,633,693,705,735],[160]), ([5,64,125,334,364,424,705],[160]), ([198,199,258,288,289,378,379,527,528,587,588,707,708],[450]), ([254,284,333,363,374,423,583,584,632,703,704,734],[5,14]), ([328,454,484,508,513,543,573,603,627,634,664,682,688,753],[5]), ([303,489,524,554,584,602,608,614,663,669,752],[10,16]), ([2,32,62,122,241,441],[450,619]), ([38,128,157,187,217,301,367,487,600,667],[619]), ([23,326,625],[14,450,619]), ([19,20,49,50,79,109,139,199],[450,619]), ([146,271,385,570],[441,450,475]), ([146,379,385,570],[441,450,475]), ([92,146,212,271,385,392],[441,450,475]), ([244,286,316,353,443,502,585,615,634,682,694,736],[161]), ([272,302,357,447,452,458,482,488,542,722],[429,475]), ([146,379,385,570],[21,450,475]), ([11,70,100,166,310,609],[603]), ([192,251,252,282,420,421,521,581],[293]), ([209,269,299,348,389,420,438,538,580,598,647,719,749],[293]), ([44,134,163,193,223,307,373,403,606],[475]), ([2,25,32,84,114,122],[157,450]), ([2,32,84,114,122,263],[157,450]), ([32,84,114,122,263,332,422],[157,450]), ([32,84,114,152,263,332],[157,450]), ([145,146,385,445,446,576],[450]), ([11,41,71,101,131,250,520,580,700],[609]), ([11,41,131,160,340,603,711],[609]), ([198,258,259,288,378,379,527,587,707],[157,450]), ([43,192,222,343,379,570],[263,450,475]), ([19,78,108,288,318,587,617],[611]), ([239,329,419,467,473,485,497,503,520,557,647,659,677,689,737,749],[395]), ([80,241,259,380,440,570,709],[475]), ([379,385,570,714],[263,450,475]), ([43,343,379,570],[263,450,475]), ([174,257,287,354,426,586,617,695],[461]), ([101,167,280,310,341,401,431,466,496],[179,461]), ([57,147,152,326,357,447,452,482],[450,475]), ([142,261,291,340,381,430,442,572,590,639,711,741],[315]), ([8,38,128,157,301],[606]), ([245,257,287,354,426,444,586,695],[461]), ([241,271,338,428,440,570],[475]), ([22,81,111,177,321,620],[692]), ([126,245,354,365,426,444,586,695],[461]), ([188,248,278,357,417,447,452,458,482,518,548,638,698,728,746],[475]), ([67,97,163,217,246,276,307,397,606],[450]), ([267,268,346,406,436,437,537,717],[335]), ([152,212,254,326,333,423,482,625,662,704],[351]), ([159,213,302,303,393,458,488,489,524,663],[351]), ([53,83,113,143,243,443,513,573,693],[261]), ([254,266,296,345,375,405,435,536,595,644,704,716,746],[351]), ([174,473,503,557,611,617,719,737],[19]), ([80,241,259,271,290,380,440,570,709],[261,475]), ([155,239,304,329,454,460,484,490,568,628],[275]), ([57,147,152,182,212,326,357,447,452,482],[475,570]), ([249,279,453,459,483,507,519,549,633,639,663,681,687,699,729,752],[267]), ([154,249,279,334,453,459,483,519,549,633,663,699,729],[267]), ([57,117,147,296,326,357,417,447,452,482,566,746],[475]), ([80,259,271,301,380,600,709],[475]), ([159,219,333,393,458,464,488,524,548,554,632,704,722,734],[453])]

def qo4 : List (List ℕ × List ℕ) := [([46,136,165,195,225,309,346,375,405,436,608],[453]), ([25,84,114,332,422],[343,450]), ([93,159,272,302,333,393,458,488,632,722],[453]), ([145,384,433,445,575],[450]), ([177,189,249,476,506,518,560,578,620,698,740],[453]), ([4,155,329,485],[9,245,453]), ([27,86,266,296,595],[619]), ([267,279,309,346,436,578,608,717],[453]), ([177,189,219,279,309,476,506,518,548,560,578,608,620,698,728,740],[453]), ([41,131,160,220,304,341,431,490,603,670],[449]), ([177,189,219,279,290,309,320,476,506,560,620,740],[447,453]), ([145,163,384,445,575,606,714],[450]), ([27,86,116,296,326,595,625],[619]), ([27,86,116,152,326,625],[619]), ([274,304,460,490,544,573,579,603,609,640,652,670,724,742],[11,453]), ([52,82,112,142,261,431,531,591,711],[443]), ([193,199,223,283,289,313,469,493,499,528,588,637,643,649,667,673,733,739],[450]), ([166,291,321,465,471,495,561,741],[249]), ([193,199,223,259,283,289,313,469,493,499,528,588,637,643,667,673,733],[241,450]), ([260,290,339,399,429,464,470,488,494,530,560,650,668,710,740],[447]), ([50,80,110,170,199,230,259,289,469,499,559,565,733],[241,450]), ([78,257,277,307,493,727],[9,447,450]), ([260,339,399,429,464,470,488,494,530,650,668,710],[447]), ([4,63,93,124,273,303,363,572,602],[327]), ([50,110,170,199,230,289,350,410,469,499,559,565,649,733,739],[450]), ([199,223,259,289,313,469,493,528,588,637,649,667,709,739],[450,611]), ([50,170,199,259,289,313,350,469,649,709,739],[450,611]), ([4,329,485],[9,245]), ([260,272,302,339,429,488,571,601,650,668,710,722],[357]), ([37,67,97,127,257,427,527,587,707],[245]), ([159,252,421],[4,603]), ([264,384,421,581,605,713],[13,323,441,450]), ([155,280,310,335,460,466,484,490,496,550,634,664,730],[437]), ([384,527,551,557,605,611,707,713,719,737,749],[13,323,450]), ([121,360,384,390,421,521,581,605,713],[13,323,450]), ([335,425,466,472,490,496,525,550,556,562,585,634,664,724,730,754],[437]), ([19,49,139,168,348,611],[617]), ([63,242,449],[13,159]), ([177,272,302,357,452,458,476,482,488,506,542,656,686,722],[429]), ([272,302,357,447,458,482,488,517,542,577,656,686,722],[429]), ([11,40,41,70,71,131,190,340,370],[13,429]), ([40,70,189,190,249,250,370,449,519,699],[9,429]), ([11,40,41,70,71,131,190,250,370],[9,13,429]), ([337,367,397,427,527,528,587,588,707,708],[450]), ([168,348,467,497,551,605,611,647,659,677,713,719,731,749],[13,318]), ([199,289,379,528,557,570,588,617,649,708,737,739],[19,293,450]), ([199,259,379,570,598,649,709],[19,293,450]), ([145,264,343,433,445,575,714],[450]), ([172,267,297,352,471,477,501,537,567,651,681,717,747],[255]), ([145,264,343,373,384,433,445,575,594,714],[15,450]), ([145,174,354,384,414,445,473,515,557,575,617,695],[450]), ([198,258,288,337,367,397,427,527,528,587,588,708],[450]), ([78,108,174,228,257,287,318,473,557,617],[269]), ([23,53,113,143,232,322,478],[0,431]), ([286,316,353,443,502,556,585,615,634,682,694,724,736],[431]), ([323,438,503,538,598,659,677],[0,431]), ([311,312,466,467,497,611],[9,431]), ([21,80,166,226],[0,431]), ([163,187,193,217,223,307,457,463,487,493,606,637,643,667,673],[450]), ([249,279,358,369,388,448,578,579,657,698,699,729],[0,9])]

def qo5 : List (List ℕ × List ℕ) := [([260,272,302,339,429,488,571,601,650,668,710,722],[177]), ([41,71,101,131,261,431,531,591,711],[249]), ([156,216,336,396,455,461,467,485,491,527,545,551,557,635,647,659,665,707,725,731,737,749],[450]), ([29,59,178,208,621],[154]), ([13,72,102,168,312,611],[605]), ([15,135,556,616,653,671,683,754],[318,443]), ([43,133,162,192,222,306,343,372,433],[450]), ([3,33,63,93,242,272,512,572],[23,154]), ([3,33,63,93,123,242,272,572],[23,154]), ([43,133,162,192,222,306,343,372,402,433],[450]), ([29,59,88,149,178,208,358,388,621,699],[154]), ([131,250,359,370,431,449,591,700],[304]), ([11,70,100,131,310,370,400,609],[304]), ([97,163,187,217,246,276,307,367,397,606],[450]), ([131,250,280,359,370,431,449,591,700,730],[304]), ([11,70,131,250,280,370,579],[304]), ([290,320,345,435,476,500,506,535,560,595,644,674,740],[447]), ([165,290,320,345,464,470,476,494,500,506,560,644,674,740],[447]), ([260,290,339,399,429,464,470,488,494,560,650,668,710,740],[447]), ([41,131,220,304,341,431,490,603,670],[449]), ([262,292,341,401,431,466,472,490,496,532,562,652,670,712,742],[449]), ([41,101,131,220,310,341,401,431,466,490,496,670],[449]), ([49,79,109,139,198,199,258,288,289,378,379,708],[450]), ([37,127,257,427,527,587,707],[245]), ([121,306,330,360,390,421,521,581,605,701],[13,450]), ([145,174,354,384,414,473,503,515,557,575,617,695,737],[450])]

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
lemma g0 : (K [507,244,388,320,14,450] (176 :: X0) 21 22 0x45fc947f50dcdcf9d96cdaffb6700a0688f761300ec8ed713892d086a6a4b25b2bec3f899be5908e9ad9b8c69cba8d14c897dba6e9accb9a350d35ef01161c2336e5a4f1237c7c28c92d641c02104f5255623d1e5abd1cda9098d38bcb860b7645c476e7a35640402562b6a6c6c3cf371f2baeed545616be44fc4587aac5e532ece4158f94f6bff77fef09f8741254861cd6fea3e9183d5ba006a6b4a6e926b24ea5ff9141a32acf55c44d361a4b046caa3caab54bc4a3899ff2920b0e5266a201900a3e58577773ba843dbe3aab298864f6c2ec11c6767c1 0 21 0x600000118004007400000190000008c0000133c60c056e182015b8604056e180015b85fc05630bb015d82e8057605b015d82e4057607e015985f8056e07d015b81f0054e17d015b81ec056617c015 1 0x58001 ∧
    K [172,244,388,320,14,450] (507 :: 176 :: X0) 28 29 0x38e3ee9e5f9bc85c7b34423a4e60ff46a4aa7ff6cf6c1e58541807e149027f48440557a81797b77131184416d6717e2745c37bd4cb0510018e53f0eeb62e680b04811ff124ef78f7db635ed0835c1f22053ecfd40880ba32b5eee80c0cd1f5a2c4031694ebc0a49e59dbfef72d59776a56edd2e5a5e9e533632bd6121e78938e5953d094fc317c89ee7ac96c8cb4585dd3f43075fb5ce4fc1415f9f5fad49f5143aaa14abdb7413a984bad11128cd2a60bc6d18c263170de82256ba92dfb7ab3b98ce413dc0a65cd59e2819946d95fe98082424157d427ea83ac47 0 20 0xe0004009618800538000013401300a0006c009c000002e000000e4000002d0000024618700258618071605d01c580f0071604601c58114071604401c58170071602b01c58614071618401c 9 0xd00205d01505c00305b00b05a00200600800001401a002059004 ∧
    K [16,424,244,388,320,14,450] (172 :: 507 :: 176 :: X0) 8 9 0x479726c2b4888395d6f2f9cfd054e34394a39bb285a390d4fdb2f89fb8fc1ab2c8bb6ba23cfe59b1093901b251f17884b472f711ba72706a8019a63db3bd1e8577dbbbedcba01bb35cde916c6d1ff883eb253e6b559b719130d8d0e3b12ed10fc9bfdd3c0d596b95206558ccecc7558ec5fc38b62f99a0a88bc9a069e8352e211b96dd3e2deeaae062fb007c85621ca7b9e7672a86535c659c9faff4e93374f055dac3e2d9358670d991 1 28 0x70000007800000190000004c000007a065c0228196008a0654022e0c4008b830c022e0c2008b8304022e0c0008a06500228193008a06480228191008a0640022818f00840638022818d008a0630022818b008982fc02260be008a06280228189008982f4020e0bc008 2 0x7027001 ∧
    K [424,244,388,320,14,450] (16 :: 172 :: 507 :: 176 :: X0) 84 85 0x384e2b3f2e2d708a489f45172f7d5e9e6b5f691d30a34de5241534f2ba134a65824613b1d2587d3ba6411f7c7f4279989f4d32f88a7c5a7ff29a6f0a19d6429ca0f4daed50abfaa318fe9aaf860034a221c4f74c915258b5e9b4430484cc95e9c8cffa2731d727274576be6878563544cb066360348f23f8fe86398810e5cf905b85c4d2ac2135f2652d09ce9ab44778473ad3dd227c673a50f7251641fa037a9bf644ae88f930598028c3eee53d1e921e8cf1f024572a5948f7019da939f01b17304cd915c6ab4d1e9c577d3bfbeb2255c0247a160dfca83e99a8b6e36358ff77e83678e17153582467cfd7eaa17130dc35178d63c8576e872efc4a984 2 16 0xd0000008a0c500290000018e19b05498668152619905498660152e0c4054b830c152e0c2054b8304152e0c0054982fc15260be054982f4150e0bc054 2 0x6002000052 ∧
    K [244,388,320,14,450] (424 :: 172 :: 507 :: 176 :: X0) 2000 2001 0x18d7878598880b28d946c9c3a8d0846579c2fa3b370c75ac60a6ced1e63c9fbebe5a1c9b3bfb288693312a684d2694b4cafe690e01ddd651d615830824d223b98f200db9319ba982bc913c248297517149fa74178be889e0c0938e1fc4a7e73e6fce547fd5c67f67d01cf0ff7c1ed7f7734c27a96b4ea16a90e1cd37621d7faa20b9d5543c493044cb03621a5c5dceef43c86f071d4ca50d36bda3caaa62e7b23a96db2f6617edd555484f74e73e0211f7812db3989c63e8e55aef109859729ab0746666ae29317eb7954cf7944f015b84d33902d93d35435e43b23fab06fef59b31fb5d54c553a44eefe58bb1205be8045135c890814a600cd5edc05723faf0b7039b626813952d49d9aebdccf6cbccd741633f64921f5245ca45a8b3397d1cb74ce537fd9d26dd4a19ec438d5e9890faa11c502118a66397530963e662c4f4734ece7e3bd44c81b074c8b82810d4823d27345315dbc867b635ebbb003a08222a28fa502ee0e1b62a373837144ef652842ad4692496bbef2768a936a126cd9c1dcc4eb5d2e2da98fd2957d2138441d9383647df326b4dbcf5ec1d968bbf492e09cf69436a3707c841520eb 0 9 0x3800104b180080cc8015021980000d56015019d000012bc01404a8403c0858001067 7 0x6103106000205f0330080450060660006b005e036 ∧
    K [322,65,318,388,320,14,450] (244 :: 176 :: X0) 6 7 0x87192c86ca2f31821c529e774aab080b513b702381c51a7ff2fcc8082e9aac76f4c5901d491aeb4e0aad2f29dc551d0aa1c958aa583aead80b7ecdbd25c266a3fb77da9e68bbb7599a1cdf0f8a4f9c2fc096e5da78f0e5bdcf70995b64320da3ace80965c47a61abdd45d9e319d4e65a08f02a1b128d8eb725afed0319edec803a7f60c9f57d2c085ad382813b60735961d299ce1 2 12 0xe000000c519e006c008401910800061467401b00c80061467001b00c7006c000c01b005e006c01fc01b00c6006 1 0x6005 ∧
    K [65,318,388,320,14,450] (322 :: 244 :: 176 :: X0) 16 17 0x5dcbb8c1e33f737396f78c8083f59061a0f0d2cbeb2f65d4186dd9e34f0095ecbc236a9f566b87eb516c8bff05ab0c5eb562606e2401834d1ebc1f639dad17d84c1aa2036a16ab557446392b324f1fa75f74f0154129e42507dae760cddacdc45cc1ad916a6970a7e1aa152ae5af2489530aa69b8af173b8f36ee6e4405c40ff0fdc4f0560a3f58ab753d01495132f3fe9a3fdf73840ae11fad40beda711dc3d7a4eb9bcca534d0e54d706b24e905a2441aa49458ec6fd6cae0fcea424614f29329c529 0 2 0xe0000004c000007 3 0x63009062007000003 ∧
    K [518,318,388,320,14,450] (65 :: 244 :: 176 :: X0) 3 4 0xc0f4f1d8f530df0c314bdd519b3c78e31c36c7353bc71d4fc60470c336a5c30cf1c92c4fd31fb0493c31c313f7d7ad51c91971410c30c35d70db6c53c98852df1dbdc72932d61931c303f2733c10c4fc70db1cd5d504f23f44b1c34e655fbc11f11e21cf8814df1d39813c60ef6a104b1df0c21c7141286 0 19 0x1c0000013000000741ae0033c6b400ee1ac003b86ac00ee1aa003b86a400f61a8003d869c00dc1a6003d869400f61a4003d868c00ee1a2003b81fc00ee1a1003b868000ee19f003 0 0 ∧
    K [12,318,388,320,14,450] (518 :: 65 :: 244 :: 176 :: X0) 5 6 0x6c241e2dc7fabead2435169aaa12cbdea10ac981b4fc98a69831128af21b0d601c82f63ef46aafebd920349e7902a119c8cf0cdbd75091fb63e0de79e8a13983d932d38fe9ba1b2f713ba02b6c6eb2df79f942cbb2d744f0bba30b6ffd80e70e51ff387994ec6735275cc5c1d72e0e78b875f276eca0547409bf6f2940edb4efcf860e512d6ec7ca 0 2 0x30000005c000001 2 0x64001000005 ∧
    K [318,388,320,14,450] (12 :: 518 :: 65 :: 244 :: 176 :: X0) 11 12 0x1c3a7ec2ba2dbbccc373b7d4ec0a1f9b73491d7088f10a0b583909e5ba8d774c002af15b387aafece3afd7abb35b45fa34c515435066d8c21347b69f1c439be7e801f5ab507794e883a2c642ed61d88b8999a65660d55aef22d971fd2ecb5fab95314786ef7b87405a72864214013237300cacd23adb24e5a28deff3471696bc571664fcea30fc26e4e9997605fdf9b5ae152e80ab49681898f3f53c1d1c9a21bdf55733e69ec4644579c95574413e59928b2170c2005c7c07e2f165e2bf15 0 2 0x70000008c000002 1 1 ∧
    K [422,388,320,14,450] (318 :: 244 :: 176 :: X0) 9 10 0x7ccd39cefd4d79dba6678bd7cb9b593dabb997a08e65628a7b68c4fdc018e4efdf9f8e9ae5331945250c756e307d4c17d517a27292c565f6848420d41fc47e6d7b72e09bcfc64cd25b06046bcdb35bb40d9e19e0cfe53986a5c7d65d044c19c224caac21d1bc6794a2888f5c8f6640eea2cecaed77d6de4b5c0089633a15fa488ff10a101afca9dcea9d055eb5b015283f9af070c2d6c3d 1 7 0x1b0063000000fa023009e8088027a012009e80580278011009 3 0x300600e002000002 ∧
    K [374,388,320,14,450] (422 :: 318 :: 244 :: 176 :: X0) 23 24 0xb68ccb97d8e7433f02cf5bb0ddf5e9b205570af76a612e675a52377e72fa9e487287726c4349c07f19fac328dfd07af80bf0dc7f915c4825e5d18f29c46ee1534bf1e31b18f4cfce468d0889e40a9e1f752908b1beb1b072cb19f87c4e0fb909f91384be4d6ea65a09fbc4d2ac5817c52b73ca5c350700d1b4424ae07524b97e3b2acc5f2c39f080c5b1def1cc6751faeaf618fadd5682f83e74866716bcdedf993245bc8bd8e42a8c5bc98c91d5cb187d26d3701e03e17233c1c61f7022fb82fb097a0748a8c3dca7279c98b5688 1 4 0xd805c028001b004b8324020c000009 2 0x3012006007) ∧
  (K [388,320,14,450] (374 :: 422 :: 318 :: 244 :: 176 :: X0) 17 18 0x743778b7b825a9a13a66cf6dfce1200a800882f834b45b867b7aa00240038a5d46af5dc82c1f026b376666ee140ad57ba63ee3c4d05958e09a4928bc0d81ebc84916ba3ebca0a119cdc580d8a03fc5e4d12a9a47919f7ba9820df23970f777d16514a03d522bc1b5a9f1d27a120d5c5f707e860aedacbcbce0548f3cc14b65d006b651e62ce83060677da5d8449821e7dde4f93059b44c4663ba9024c8191fc7d8d6a620a82ac6c107908b40efe9d5eb5e76d188be053be8679e21f2c805c53951e9790fa9f 2 3 0x2e0c9004106c0012e1af004 3 0x3010065004006006 ∧
    K [242,2,446,18,312,20,328,320,14,450] (388 :: 176 :: X0) 2 3 0x28a1f8a24a8d055255d25b2ace500a8cf25cfc6ee35d7a01c31e0a4f5ba8ddaeafba17a26c3814696469a97074cf780d723a2af27a83a0c6708b9cd09f6c15743d815eb6acdcc099d7d500f567d17d1aed1c8a992882a309b82772b30f217f64054250bedc8742cf32ebfba2 1 49 0x3a0000023800800661d8002a875c00ac1d60029802000a60030029801800a60040029801400ac1d50024875000921d30024874800ac1d10023874000aa1cf002b073800aa1cd002a873000aa1cb002a872800aa1c90024872000821c7002d871800b81c5002e071000b81c3002e070800b81c10020870000b81bf002e06f800ae01e002e06f400aa1bc002e06ec00aa1ba002486e400ae03d002a86e000821b7002a86d800b81b5002a86d000b81b3002e06c800b81b1002 0 0 ∧
    K [2,446,18,312,20,328,320,14,450] (242 :: 388 :: 176 :: X0) 96 97 0x22e3055025e79e5d61e7f7b85d64fac0b007b2e2a6f5a56a5aa82b12f625234c14a0b21cc534d16f3cebcdde0012f0780da6bb99d7073f1514ac324c84411d0eab601cd39acc762fb51cdf546e378ad69fcfb48e58062b794aaa1905e77536ea46ed60a5c76cb05da6af5c052eccb452b696b6d80864ee447cd8aa2291352e9f4b9b42242c6d0593d52d278a3329254183be6297348f8adafe9bc3162a2920a1d5e8683359466e2d805ff45f8e8a4bb1ba0c4a35b4ead586cc31f68efa31de044d0fdf0aa9cb1986df35525c56f7868dbd80ae1f27df12cf0c069ce2d9558ddb526ec6d93fe986f3bd1c7d27d6cc67cf2d76eb694ca96c50c040292f1227db3180a6bb41f15fa1bc3b61a18a36e5d92942257ef8f2caa8d80 1 17 0x3a000023d0000024e002024b0000009400000338000026c001001a800000800010173832818260080609800c1826006060980101826005060c806018381d9060 7 0x6b00101b00306a02206900206800206701a066022 ∧
    K [446,18,312,20,328,320,14,450] (2 :: 388 :: 176 :: X0) 36 37 0x1216ee20d3fb1c3f307021824f7147ce18d76930786de63b5fe9c4c6688ac93c9557b53d73503c921d46f0b1655affcd6160c5df99d62ca872f4e6ffbb65485db4c4d802c7b61d6dc8b9be86a9a7e7c1b560e8f0138ef01a468b54d8afc08ce777a80d72f0f3b0b560ba7f0029a17951f96913927ad4cffd03530df26f74b3ab1c5364ada08548bbcbd6760d0cf269df83de119aaf325a95d514d1b8a2b9170eede53061853ae7f555b2949ac5236ccf9366e02ddd45579125658dcf51d1e92362d3139decec748039823ec0a1597370af249e7e97ee71635f8b1f0a53 0 11 0x340000048000401240000033832809260080249800c0926006024980100926005024c806009311da024 2 0x1b00106c001 ∧
    K [264,250,22,18,312,20,328,320,14,450] (446 :: 388 :: 176 :: X0) 8 9 0x4efb2515da954aec23d191deacb4a9287e2d68b11d753845989c11e64e6d1641b915242529f5d1f6331085be9280d09b5a0c8184d7a15de50160b72d1eecaf9743bd9810c4ba7036a835ad4b65ca5cb595f9f2ef18cb31320d958889cebd5b7f25510bc5a0a9f60c2e803c499520b445f02557e1b7e9e8e066f7d77723b87f8acab38341b69655a78c3579f21dc9dfe58eb584dc2c7f78cba6431bd9ab21622d4c12950a574 1 32 0xe8000010e00200450000008e1e3008b83300236081008d809002360250089878802261e1008987800236026008d8078022603e0089877c02260cb0085877802261dd008980780226026008980200226003008980180226004008b0770022000a00860024021800d0089876c0226025008980900226081008 0 0 ∧
    K [250,22,18,312,20,328,320,14,450] (264 :: 446 :: 388 :: 176 :: X0) 32 33 0xf8260e81f8827b824acda74fca5cc6049712f93f32e4bcea288a0e57e8a1eafa79301ab9f730ad963e7c1d6716e9fda3dd0b7968ae83c922b7121536929c3dfd122f0ebd9ea973923ea00d0615c6e77815d886abb5db3f89ecff7f829062a38a6182a2161fce90927ea0bc2dbc7bd1bd49c5a56fa3bcdee19069609ab2363792a5ef55016267b2339e7f0a6afdf702603b7971009744fc671fa31edbf646946b813663240a5591de1bb23c027cc92ef1eb2a3b96731e28823f6529671a4e39ff34bd03cd10be1b95a4cf71 0 15 0x6000001e8000040e0020106000400ae0cc020d82040836024020d80940836026020d807808260080209800c082600602098010082e1e4020 0 0 ∧
    K [340,22,18,312,20,328,320,14,450] (250 :: 446 :: 388 :: 176 :: X0) 60 61 0x34a868d49712df5d559c86cb38d321e892435d9045b3275b0fd2139de6b7a5c3213b5c459a57cc90ead16134453343ad192335825c2f6530bd405755866f72fbd0d7aaace2c1630ea1d12ace49ccddebfc6522d3f0a3db617891680d6fdc427e47f131a0f288e6dbcdadec2843b6462a2048f86f2ac79dea082555e3846f05f0f2c22ea23f059255ea1e8f5048323a7379588811bb39466b723b70355655d1ba1fd907df38754a2fcc773075b9a392c1d9e1b6b1e37b034a9f23f63bf4a64c5ce348e75e08dc35601cb55990d8f1de5cc6610906f6f63169873270a92689406f5d01d7075bacca90fc30342a7653f17b61b786cf4fbc89937039339ef51b4da 0 16 0x1800800b402c0128000400ba000016380400116015002a079400b40000073800807720000042000401e600803c9800c0f2600603c980100f2600503c 2 0x14002000006 ∧
    K [262,304,22,18,312,20,328,320,14,450] (340 :: 250 :: 446 :: 388 :: 176 :: X0) 6 7 0x42c41820756c830ab54526f8212c3c80112a07ac1f0531cfafe90d2e1e7e7436fc1ce74c52484f9ec6f4b8c4c2604410cada221a439e27908e3d6ab7562bcb99caf5166a7c1b160d3cb7fd7a3375a45f10657ae05968572cf643979fa4aac86a4cdc613132c58df5eb5d6ec90b8ef56aa0b51ac28db13025110e9b2e3f76a85da9f835de6e7366d227e21b2492f5eab80d76353eeb43bedc65aa824e6053 0 29 0x3a000003d0000004e0020039802001a60030069801801a60040069801401aa1f5006a87d001aa1f3006a87c801aa1f10069833c01aa1f0006a87bc01a6014006387b801aa1ed006a87b001aa1eb006a87a801aa1e90063833801aa1e8006a879c01aa1e60069820801a60cd006 0 0 ∧
    K [304,22,18,312,20,328,320,14,450] (262 :: 340 :: 250 :: 446 :: 388 :: 176 :: X0) 16 17 0xddea2ab01891eaea275b6da1b959bdc0c2002b4c0f456b2cd4d2ec3c70c84c09da134281699ab2c655a12a3b5e0afdf15e2d1c7a2ea91040258033afe154e51edafc9f26b9fbfdbb222dfee10f184c12a1a6ab203069ea757b14f4e277df7b23d61e188ae68203aece17ad06da95c875ff0243479dec32ab9414e3c94da0743c8e92e1b8bd2a210d68a16559b565285996e7f669d7044d50add9e87fa83ee5db0b2433d086f06fa50897e8ff3c9de593f3865c5f42388 0 9 0x3a000008d0000004e0020089805004260080109800c0426006010980100426005010 0 0 ∧
    K [22,18,312,20,328,320,14,450] (304 :: 340 :: 250 :: 446 :: 388 :: 176 :: X0) 48 49 0xb2059dc0efa2c70ddd6bc69ec8ff1fa8eb1b463340e44540f8b0b07c15638d4618088780b74a7a2b835e816cf3be13f6c802c7808c9420cdc214567cc45f6588ccd6c57c62aeedbf4a91fd411b70b871edc8d4e4138ff1311ecc9157c748267978fde26fa274acb0f5faf175a25cf9dd05023ebdb2a89a105a387f2bd00cb0225e6e683072e9538b7a6fefcef7ca2d768dfc72264386ddd5699d0acf8947b9f408e17f4b3a5f04c76aceabae5a6bf2029e78ab8a9f479d96b9b1e7722ad921024bef60d2e0e63d3d3c4c596f225bb9d764f861ca4f162e17d6b2cd8 1 8 0xe8000060e0020186000400a60080309800c0c26006030980100c26005030 1 23 ∧
    K [266,18,312,20,328,320,14,450] (22 :: 446 :: 388 :: 176 :: X0) 30 31 0x2b9103430b85bb15d6012b52fe7211cd7b8c958d02d7c0a03e40abd5d08c956dd87ff2b0efb285740da2be0fb3f180e24047076881604a3f631dc7edf02022af84f08b9bffe3827c83c6fdf627d1ed52b9ecae680102e749fa0b00a0334c9284f07173f6c3551d2b58b6f385c545807e8f8af5febb3e96aeaeb4d152115210810388d0a3be68cebe3aad53229031c28472d25e908c8e219b650034747d041c54b08d2795d719eb053e7c7c4cb16dfd0f3df2e571d8af1f606a12207f7baab45d155f848b920fce8682ae8e355c26f47f 0 13 0x3a00000f380080250083005387e407aa1f801ea803807a600801e9800c07a600601e9801007a600501ec47dc07af1f601e 5 0x1000506e00802900306d005028003 ∧
    K [18,312,20,328,320,14,450] (266 :: 22 :: 446 :: 388 :: 176 :: X0) 12 13 0x759c1b3c5c1840bb013e2a1efe9c90df299ca22acb9fcf7363157366948fce923fede220e86468dc3f381b26ec4c390d062ccc94875ab1f4f88b1f8389b5a39f50f3c4deef06fcc954d221672ea63e19f4cc733039503e4a321a44a583dfd8b704e3c3cb65dfee8a39ac1810a74c7ca72fa36a817849bced5ad8c927546ac2f55b3a883a155b9018d5119b33593780dd9dea05a7a22fc939b7af5e0f98d498e6a992edc832f61a7ba53a 1 8 0xd80b4007a0000023800800e600800c9800c032600600c98010032600500c 3 0x6f001008002028002) ∧
  (K [1,326,312,20,328,320,14,450] (18 :: 388 :: 176 :: X0) 3 4 0xf50af13e4c38c33878f32c71cf7ef1c72cb1978577d18c71d30d31caac70d75c4fcb1dfdc70c3c3f3eb14f1d72c30c30cf0c904b0ce1c8f6f5c31d725389748b1817c70c71d765bbc71cf7c59c71d77ccff57f1a40fca2de4cb7d71dd0c71c70d30c114b0cd34f8c714f4865db3c33c30cb3462c3 0 29 0x2603e002800b400e620e003dc83400f720c003dc82c00f720a003dc82400f7208003bc0fc00f7207003dc81800f7205003dc81000f7203003dc80800f7201003dc80000f71ff0039802000e60030039801800e60040039801400f71fe003dc7f400f71fc003dc7ec00f71fa003 1 0x70002 ∧
    K [600,326,312,20,328,320,14,450] (1 :: 18 :: 388 :: 176 :: X0) 18 19 0x1b876902fe97d3d70b811013d58cc4a94b2dba041a33cb0649fd18b0692abe2a0823f59895e8c5bb1a289d32ed03fee927676e8e3be4245ecd0eae7b061b3cabf60be3af9ad4753f3457c152321aeab66b54af1eda6f390f704661539c10bb331c4d3c945b2268c18cc6e1169f518d4b815a75b39c1e298efbad4f536e58fe7e0478934120628c5df684967dd2aa5c149403b0b97c7e0de3c23422f3ce005e2667a0592cf74c8d2268ac5c9aa396127431e2439a345c6d04796ab66dc52a3ea9ee848f8fb8c3d8389b51f3 4 15 0x340000029021000640000019885804af05f012b085404a6214012d084c04a6212012b084404a62100129817804a60060129801004a620f012 0 0 ∧
    K [301,326,312,20,328,320,14,450] (600 :: 1 :: 18 :: 388 :: 176 :: X0) 11 12 0x536d2fb22aae164ff666e5be821d1b41c31f1b0182d2c999010704acfda3ceb54f60b72baecbf862e0933ac449bf30dce2c89b7a4c6af784b1f3b4e75da4fbc6775eb899a3217be3058d7e6afd9a4465fb45060d5c847c61efc282c793f65d78d16ac5d8790ee4bb190adb9ef0ab613e66d690e136104fee3203249ce2d25fd50a7a03c865cc88b515bf36ef10676716dcb8b5997849b666e77e7e13c8eda496ad81b7bf2e4d40d904bcd1ddfaff28ed350782190f96347898b15beb490e7e0689b559 1 23 0x6002001d000000a622400b9888c02e622200b9888402f922000b9887c02ef21e00b9887402e621c00b9886c02e621a00b9886402ec04700be486002e600800b9800c02e600600b9801002e600500be434002f921700b 1 0x71004 ∧
    K [178,2,430,326,312,20,328,320,14,450] (301 :: 600 :: 1 :: 18 :: 388 :: 176 :: X0) 5 6 0x72d0545e5fd9e3738f88351bb503d0f8c8eaba6f1a84ac5ef50197a7c424fd210f4d1cc34cad790b8b47c4fde1c48917bc2667bba2d50b9d67aea381fed78d8e93184a2db063ca6f2669475d4ff65f9d3aa0b62cf65f906da07749824cb41864c3f32c45f478c019fde66066911d3ea3e9dafb1eef4b8726da380d5ac37271f436a2606423f6af08c0f65d2e73d0fe825 1 27 0x34235005488d0014e233005988c8014e23100598020016600300598018016600400598014017823000570214015c22f0055033c015422e005b0338016622d005988b0015c00a005708ac016f03f005988a80161229005088a00178227005ec898015c225005 1 0x10001 ∧
    K [2,430,326,312,20,328,320,14,450] (178 :: 301 :: 600 :: 1 :: 18 :: 388 :: 176 :: X0) 7 8 0x22e793916e7bfadee9458f8e849972e3c79f7f7c78f5effbbf42295071e3d387047c7ef1e1d7922ecab8a2efd0bd0e3c387c1fd7894e68b871c0450f3e1c3870e347872c7c392265949c1e79cae4e3d78b0228b8754257993e3d7893e3c7974294927ae3c7930efd3371e3cd0f7e5c918f1fd07f44d958f2c5cb89267ef82125d7844e5c7874e1c1971e1ebc3083d2871e5889f1e24f9f0e9c397363c787 1 10 0x3c03c0178238007bc0fc01ec2370079802001e60030079801801e60040079801401f8236007 4 0x501000201b00202a001 ∧
    K [430,326,312,20,328,320,14,450] (2 :: 301 :: 600 :: 1 :: 18 :: 388 :: 176 :: X0) 15 16 0x24f8f22ac1108cf00f33f02066f6fcf140f1f1f072f422f624f1f1f5f7fef4d2f1fa70f1f1f251f0f023f1fdf1f0f5f5f61af4f7f2daf1f0f0fc0ff5112491f1c0b030f0f1b2f2f1f0f0f0f0f0f121f0f2d3f0f31172d91030f121d7a03152d2d1f1f26061f1b5f222102124a0f323f09220c04030f120d2f1f1f25d33f217f1f1f3f7fbf1f1f03221f7f2f10f0f14f40ff21027f2b4f044f2f125fa61f2f2f1d32045f1f1f0c350f0f5f0f3a2bb302041f5f7259063301092f0f3f0f0f2c031b2f 4 8 0x8000400af03f00fb011c03e600800f9800c03e600600f9801003e600500f 4 0x2b00301000902a002072002 ∧
    K [442,326,312,20,328,320,14,450] (430 :: 301 :: 600 :: 1 :: 18 :: 388 :: 176 :: X0) 10 11 0x1f055260180e6ea75e3d29623cc7aef09afe7257ca7d4b80bca9b5fc2b2e74ec626e13ebefcce946e110b08606c2b9f3ab5e371ef1e651dc09fd292efb78a13c6efbf16c2cace18bf342705ab16e9865e4061dcfa569e0e76e68f00e7df7d6b028181ef5376d779dd82ec1b62adafe67fee8a04f5fff71356c53dbf99151c8c3346d8eb99908c84d60740f0378d3bd5c956e4e0907ecff6b5b40f03a84742792c3c768f7b7a05e6287790 1 16 0xd0000006603e0079800000bc23f001988f802a623d00a988f002a623b00a988e802ac04700a988e402a600800a9800c02a600600a9801002a600500a 2 0x10002000001 ∧
    K [487,326,312,20,328,320,14,450] (442 :: 430 :: 301 :: 600 :: 1 :: 18 :: 388 :: 176 :: X0) 17 18 0x1f42ecc9fe73352b685d579dda0b604088e5601c1f9d8028764384b545786424b4ea7d063ce04730c061750b991347da36ac7a6f39a443d9806f93e82c8dc7308e7bbb1c7b6ff4afd69f659bbc10e10ac7844bca68c52ed0cc140a71bde79ad6631989fd5c7c6f9bd0162ed42ffa9e5a1108c34119a3ae4d7f87baab684a986cbacb6a44712f2f61ad0d8338559f6b73b8deeb09018d85b96885e50651ad26c5227ebd5d6490e6cc55cedec42aa617d5a44b8377ebd65c12bbe280b8bacda824f1f3fdf6a353fe272e590cd33bd216ef2e1ac9deeedcdba5f951ca3775e4c 4 18 0x180000074000002989100462060011d00140474088011d090c046f242011d021c046c047011d090404660080119800c0466006011980100466005011d02180474240011 0 0 ∧
    K [262,326,312,20,328,320,14,450] (487 :: 442 :: 430 :: 301 :: 600 :: 1 :: 18 :: 388 :: 176 :: X0) 10 11 0x346fa024ecd2e5cddcb554063a6857420db4f3f37c15baf0c56dd00c35f5cb876000615c6044b0d4a11b5f0ce75f6d3255b3ff1636df08707e0265cb1f1aa0898792bfe278d754d312802b9c66846bf159a6210c145f891424c9ad554e44d474b688db4038f6094534418b5fbb2cbf4e3a964a325adc12f7626584ae4714dd7a4f7484b7f36fabe66c06af917098b07d2f5708d014d8a54ee2a9800934678c2c28c09e27506b145cd2c25016de5aaae0 1 14 0xd004c007400000298924028e24800a9891c02a624600a9891402a600800a9800c02a600600a9801002a600500a9820802a60cd00a 2 0x102b009 ∧
    K [520,326,312,20,328,320,14,450] (262 :: 487 :: 442 :: 430 :: 301 :: 600 :: 1 :: 18 :: 388 :: 176 :: X0) 9 10 0x59301fabcd0942acc5e04285c64613a8131e3b4e758665089ed1d21e26de29a40dd96243e13d9546ea7beafea0ae3acbfc2c731356245d9fddf4c11194acae24c5f5fcfa36a90d0e0ac416160a0be86eb98d9448da39b38cf4aabaaa3fbb83778230a5fbf225ce421a39b245816094bc56ac98f764c02a34d0d332a1f4659166f9cb90db6aa35f5e0ab29f4977fa8fb4a52b40af83e1618591981dba2679440d6bb6df75af581a31c3d3d638c37fd 1 14 0x180000074000001bc0fc026624f00998938026c24d009d8930027624b009d892802660080099800c0266006009980100266005009 0 0 ∧
    K [326,312,20,328,320,14,450] (520 :: 262 :: 487 :: 442 :: 430 :: 301 :: 600 :: 1 :: 18 :: 388 :: 176 :: X0) 26 27 0x62b35b8cb34f263ca80462891e44efa4aca2a3b046f729f49a9072e99813a1d82b6c64a10c0c4af8556dcf417ad520787dd93ba1844075ccd19a39966450bd6572b8b88f4c5f0eeed37da4cf05aa09d2bfcbaa84da5e4d3434e4ac37ff56f27aaa3b8bdaea97da94d61a6d7e8bfb25ba7af70401070155466de903646f77759c5b59dc9d8a3abc2cca3e93a921b16ccf5e4073171aede8d878dde22a15e122ada83a88739d516c80c4dfa2b5fb989b8c406476ffafedbdfa128f066986a85e8313c108f0feac575fb361bd7f8edc0 1 9 0x60000035000000ac04701a9802006a600301a9801806a600401a9801406af03f01a 1 1 ∧
    K [156,312,20,328,320,14,450] (326 :: 18 :: 388 :: 176 :: X0) 6 7 0x83d37687b8b4e8e2ea11b7690cf3c4ed4d6abd31f3af6110f3b5a135272a5839e714f9f3ba47ae0d71f78529dd9b98cdafa58ecc353b7b4a9e82003952c970c804b4c3423b8314307ae64b6e402c300ce950d824481a742c7578dc014fbd713d0a3ccdfa5e3e8048fbcc9082b8f17aa127f193ee7984412bfcb83adea0393e77d892d361d6f7d271e1e8e8f4 1 10 0xd0000006c2510062c94001980600061822001a60030069801001860050061821c0186086006 1 6) ∧
  (K [312,20,328,320,14,450] (156 :: 326 :: 18 :: 388 :: 176 :: X0) 180 181 0x1db2653d48914cc449ac7694d2ac5842be2a7b4c732d738e1010f7ec14731410f48a58e672768c0949b8be70240ba60d08aaf380a6edda87ce3b2471f00310c0fb53542fa924d86319bea07a4c1f124e6dbe7eaf5988f16609acf71c4c8bb19ffc77787535a214be73d48aab12a9a5e523cf773625ef206be609ce8c02452962a39d2baef13afff4278757786b4cbd197e383ca07a38de7b2b59e47ee6ca6d0c87a0162fe05e8563dd521d46bf0524d03dbba6a8f04280d5f17d23ef59a4e6366c07bbb01f9985643f3181971b70478d4f8ca1bf2f475599bc2062c93aab69bda3f14c0f4ea244d9537ce8e1cc0f955827845ccbdbb6026795ee5753dbe6ccae56b2118799b577cbb827e6d908202ec1d4c234b67e 1 7 0x340000189832c04e60080b49800c2d260060b4980102d260050b4 6 0x7401a07302e01000401b01400803c000014 ∧
    K [166,314,20,328,320,14,450] (312 :: 388 :: 176 :: X0) 360 361 0x5d308eac8e7dd084e6b518c1f079d3edeb4ba76c71fb8a510a0414fca63af3620a022059882d60e27781d79839f8630fc1e49b47ac311584c0fbce85aae5c38c8075e2cb2d6cc851dfa54f9ba17176048dcbeddd5f448322d5711061a0a4434a63af2e865db0639b5d7d6c79e87444264b891e06db6eaa7e086c2811d3745962645eabffa4cb2d3e34bde831961d0032e8725a4a354e4d4eb15d7c80acefe9dfe02f5f47a9eb79ea82a455e497c76193ce425382b1b2e66d7e4099598ccec4d3b9e4bc0f29b7b07a5b9a6e333d3aab4cc8732a0ab98da9a3146b179199987965d5cbc7e60a7833d6fdbf27c759a5fbfbd158260a9b335bd164f0f0cb4b2ee3d50f0b850b7baedd5e243ae0c74e7ec98476d33a26d6c91034eafddb77dd381836a29820b30322de82eb453e6936dc222d508848a9c3d1ec5ff9fee610a9ce9f4c79765f59c58ee26497721d0952eb0c636d9f95ecde690155c457466124c4f450502edf5462fc823d4 0 17 0x2e00005aa000406aa00202238000102a00001a109480f0000202a5c124069a02c01a403445a10048168d834c5a100d21684034c5a360d2168d83445a36048168 6 0x302607801a07701a00005807601a07501a ∧
    K [436,314,20,328,320,14,450] (166 :: 312 :: 388 :: 176 :: X0) 2000 2001 0x394672fade4c1e8b7e3b6468cb5d846660dea3b916cd267930b30b4b3484c2159f6f30e6d12ec88d72d0177ad87035896aad153b38db2db59f5ec6db8b5f9d017d4ed330c7892d7f98ea0f51c6e506a84f2916995a61d1f1a2d33aa04159a5f11e84532846a56ef6ffc2a6083c7af72c22e455fe57debcbb58b3a071bc61ee3e66cd4dd5b9ae47dc5fd4d064228fb2a1f99e2eae24789748a50e0c2a5670ddea0e658313e549cb127048d89ec5e83502b18019c323073ab20f461b1f49e543187964cfd30f219afd2652287f507203cea3ab8ef2326e0832aa52703c9d5bef33143a8fa2fd6667d71614a5622df581fd7d8c13f44001f11d8dc0e4b088c7c4bc5194bfddbb8a329d95f4aeeb1cdfc9914d9b295c66f154582b9ea33e1354031eaad8e8161363fb96ff3a43e212d1d19c40e4ea992afe9f66ee7b466ddffdc8d508e6b5f802a9f7875dbdb8a844520312fc500a2e86b1c3ddcdb5e2f0955b3ab13ea479a7c0b60f40c5ede0fb824555ca028e87a68df26b9b6faa7f18a17381 0 17 0x3a02e0b6b80004aaa00204fe805421a80010ec380004a400021b4680b03b3603c7d0d8175f4360467d0d8189f4360457d0d8185f4360447d0d80adf43605c7d0 6 0x2d01301107802c13b0002d407a0ec0790ec ∧
    K [260,314,20,328,320,14,450] (436 :: 166 :: 312 :: 388 :: 176 :: X0) 240 241 0x3ad721e297718f5ed2a8651a7861d236ad8f6629f4453a26b2ef4d214e11cb52efb31714da1d455dc88297ce16ded1b5dedd90fda99312023ea6c43a74caadc8197061b161db7d2f4d9c4b39e433210cdf2cfdbe91b0cc56d24875b3628d75a83a7b21f30e740c09b3e68aa3c678cb6a6ead34c3618f9e3a915944b1409c839a97f1a89c684dc226d68a84ea58bbf8ebc6194a18eecff6554dbcbab654cb85c17ed9bd96c951dc3b13df3e8cde6381df394de95e8439e9d4fab1a41b8d2bdd724a59ff3ef072b9ceeae5bc5941c8531f45cf818df0f4a6673ebd6274ffd713f0e5260a6a781c13d7ff7d961dd8a7daaa31a914ade4b7c2d97cd17c6e1e58f0472389f5eabcfca957ea8a1e406476684c21449b36b1e7e6dd642a8eab07bd6c25a397d3d214d272539e2a7fa5d2a0712ddca546760db 1 5 0x34000002580040080002075800040098001006 5 0x300200601600005e07b00201a002 ∧
    K [314,20,328,320,14,450] (260 :: 436 :: 166 :: 312 :: 388 :: 176 :: X0) 15 16 0xf64713aa0fa1a288f43246525ab2f3f042f450f854f1f452f5f49911f3a1f6b211a042f3f4f0f4f41297f2f242f242f01b44f4f5f35416f150f0f11f5af220a19051b042a054109051f1b04153f0f2f151f0f251f0f2523240505353c150144550105033a044f0a411f1f3f25150288020f5f250521252b2f1a1fb430ff3f01160f252f854f1f7f5f594565217544424f41f1c4114f351f316a4e24152f5f0115240425251f6b0f0f152f0f41d114041f450f6904113a210a19062f0f1a051f0f0e01090509021b04150a 1 1 0x3a000005 3 0x300400e006000002 ∧
    K [436,296,20,328,320,14,450] (314 :: 312 :: 388 :: 176 :: X0) 84 85 0x233f5778cc4948c76acf900ee7f6ade83f846d31da68ccaf71adf23cc5815c1d3f1429713e82a8e9cc90252956f2c90f67d9fa38d7f8aa86edddaf7b9f44b1dd7feed4eff0fe2284588a8b14a9e0cb9f0cac78b27a95b0333cb5258ce3ca28bb28464e7d6d7aca640fe03eb021a21dca3c98e7b2099464f4df21bca215c34af84a66d90a96055abd3db5f9df13074b6625f6bd0ce1e4aa489809677c6d68900090383e905712795758e3f470c6dc421555b6990a2ce0b973682ecf17604f224d2a23ebb839c4743f9955e65188f0c2622e5d98e7206e175de23470d254769127d5c7dd991a64733e55b58b9f926885fd0b53a238006c623a42fedc88e4d4e61707ec0634eca0981a8e0ac3d997a48 0 27 0x2e000002a000404aa00201c3800000b601c001700000124000005e80b801da02c001d8968150e25905498960152625705498958153603c054d81741536046054d8188152e0d5054bc3501536255054d81141536254054d81841536253054d8110153602b054 2 0x2c022000022 ∧
    K [296,20,328,320,14,450] (436 :: 314 :: 312 :: 388 :: 176 :: X0) 480 481 0x67c4a850d904dc5ec77e06e305ca5aa0b257e3a08ce0f21f7d948ce78061a795d3976d60996c8681a336de9f68995446f592f317da484c25d6589f3e115aadb91559354a2add056616601b73bc80a5b3f09328c2d5c18b089fc94f442cefa2a1beabfa65c0d13a3924bb1ac5f43faec674ebf81594dfd7598be158375495bc8a3d42529ce2818ce53400a6e2f2ec6160900246539726b2cce51f37e4ef571dea79ce1c7d53f114b1ec9f396c753df9b16db09fa6348aa754c7c30391afdd4fc4fed2957ccb94fec99676931d95fb76f6185421274dbc37cfba8e26497116c3e31159316f8dac7a42f14786fb1e7281b93aec68ffc0f06347dc6c2511bdc98092ac9fc68e8ae1ef6b510124fa97e45474be233306322766669e30bcc081a3b747893536cf5c88ecf0374964fb5ddbde21b8701bfde8b 0 5 0x3a0000daa000402d800102cbc350782e0d51e0 3 0x608100005307c00b ∧
    K [426,318,20,328,320,14,450] (296 :: 314 :: 312 :: 388 :: 176 :: X0) 6 7 0x2a153085ae40d6236cbb070598d088ab1b3665e3809c66d6af06492e4332348ee2aa2c436b9a332b65f2328b8a2536fc41f9bf536ef67c9a0026af426a0ee6125a1b3c03395d1a063917c0192dc16ebf631ad7b8a5847dea966e1852d0cec5f3a8355be18ef9ed5ec6f3aa39c413d571d5ef131ed77feca033b77424bc20a07a3fe4 2 20 0xd0000006c04a0069898c01ac2620069898401a6260006b017001bc25f006b097801ac25d006b018801ac061006b00ac01ac03c006b097001ac25b006b011801ac045006b011001ac05d006 0 0 ∧
    K [340,302,266,318,20,328,320,14,450] (426 :: 296 :: 314 :: 312 :: 388 :: 176 :: X0) 18 19 0x2b1288868375210437d9e232e911c4bb553f7f72b8f64bde931a18a33ec2e835e96d36998978ecf7d60f4206fdfe7ed0df16176c62a0fef9f1a433e459516424a5fe5bd2a23dbf5e0f6e22af97ce49208c5dfab7d336ba304ec6937419bb3c6c14252629303a36ef156c639b87675d80e9fef52da27c1f1aa91bed153f842031eae5b9dd4cd9e2fa812aa5393376872bc5d1482d9e85b08127e0aae17a112da91c9296209669dad883151657518be71452eea72e2f997444309e7b310b3bca5b9d95a352c6f3e514954ceb97560bb4345be8f6759168 5 9 0x3a0000049000001ac265012c422c04ba0d7012e835804ba08a012e822404b7264012 1 0x29009 ∧
    K [302,266,318,20,328,320,14,450] (340 :: 426 :: 296 :: 314 :: 312 :: 388 :: 176 :: X0) 12 13 0x3fb02024568aebec2b494ec285af3652f07eb9095fd07589f09644278d1202f20885f4dc4b7d43e140cb9035cd67542bb432e711fd54c1d665eb4979d9551377c11260ac83f42691e821b1f3322da404a4180c460e10f1ce55fd758743e33f698c94856a3fe46b865a696b9eaf3bd8ef28b6170707a21c0484a3c94999daa11bd40f2edaeb698ed54db4f6b9002f8bbf86318afea03c0c49fa12b8358ab026025e8524a2f9221bc92b3e44bcd0 1 7 0x3a000003e835c033a0d600ce8228033a0d800ce8224033108b00c 0 0 ∧
    K [266,318,20,328,320,14,450] (302 :: 426 :: 296 :: 314 :: 312 :: 388 :: 176 :: X0) 25 26 0x1ad5b9b0ee16c31f48834e419f5d427a937dcb5c126f350507cf743da91f90ff82ae4c107e56c56a7b518d4c585458593a218fab1100ddc4fe921f8712dba7c2042950045cfef1de5bcc0f66cad2ed1e64d9f4e9b0f06d14ea6a6ca6b26ede1ee80249cb4cd9ca83a39bd57d0c45cb334e107f7f12c2c369617d3195a039011b3b2b3000c41da21a6d06fe05321c007b3ee63904e17014bb22691502bd928efa6cf2238978c0725da7cf48c98cb4373820ebc2a7bbcbafa0a6c25933f92f5a7223cf648ea4bb689c280b303eeefd5b798fe1046a64c071066076c 1 3 0x3a00000618008013108b019 3 0x800907e00607d001 ∧
    K [318,20,328,320,14,450] (266 :: 426 :: 296 :: 314 :: 312 :: 388 :: 176 :: X0) 72 73 0x88bbce91a41bad463171a8468b27378c1bffdef8131d75e32df6fc91fa9b0edde77f49c85f21d56342b6459dfe66b49031707fb6cf39f88d27ae2eb232b495f3be53fd60be16df6deee847e1dc725a2b9bc7494a4fbe330babbb8c22996172813a6e4557359c0ac24d43939e0b674d4b93ba81af787f2d5036553228a1119a1904db54af83c3281116f7de44485d6234fc6db7fdf151e64811f1107bc95ab96e42413563858c5604ca9a025d39d9da4df952c1e71c4779c3ad73d840c594c25bcf1f780fb2ba7f295f5b74c272e2d59b3b47c83f55b6a55c1cafc2c3917a3b7881563473f108727c6f8205c42faa496c8b6bb190cceca2863c85adc818a462f666914fab50d8 0 3 0x1a010001580540064000007 1 6) ∧
  (K [20,328,320,14,450] (318 :: 296 :: 314 :: 312 :: 388 :: 176 :: X0) 48 49 0x12e008eee05a66a75d466ca68d30eff914a72d7156a4e70045a36aa73299dca6dd276f6e0d03306a4163992a10a6733dc085a53e81da4ca0d2221986a7e56d44f71224e383a5f18564df45b563b57487a490c81323203db184ff0536bdc8a05fa76969f2dede7a8d377f21eb1199b78cd783cfd17893cb55a95154d40b8b40dabbe6dd6f929ec181a38650dedaebff5c696c11f3f71a95ec90380d841b7a24a2913c42679080c4977a423512ec786c1489a8e23c74a565da7691ba5cfda9e57352ba71888f49fd0a31b78fecabaabca7968b343c4e197a64269 2 2 0xd805c0634000001 4 0xd00100800207f018000018 ∧
    K [17,26,328,320,14,450] (20 :: 388 :: 176 :: X0) 11 12 0x12be07df82d76e8424fa025f4287339362b642c6d1f55f5b5ea372d4216ed85b4794447ab49b2bc5f6f2252bc0df259060126e8297e8056254969be9c118b4754fee6ea95f85db71fe0ced0ddf576ba9882c20fd5fbdc8816f914514122930458151884e01bb8c53afa0ec6f034cae6923e26da70f97078014e2b338d54b984a21bb0bc3b3470583fd41f1c7889de37d5b61c513eec8566ed3157 2 9 0x14000002c89b402f226c00b389ac02ce26a00b389a402d126800bc899c02f226600b 0 0 ∧
    K [344,4,26,328,320,14,450] (17 :: 20 :: 388 :: 176 :: X0) 10 11 0xef1897d62a6bd0b312797361c7162bb6c3cee7ddd9f504221ef09b6e6f0e0cdee7297f033e6402bc6251a7df035d9f6a65eaf124cad7e80d31e19d4d1c8463425090d2de4bf72fe30d49eeb4edf83b710d9bd585703450ccf38100138b513b2bcd54b31a3ab941aee9d334a494fe030951c417fea8ba0486d63a732ca9e5daef0e9cfb3d443c5ac680c8e81cb2eb4f7e6cccb0a61035cd4ce3cd58e9148654e9f258355f4b5d0ffed61253f0 1 10 0xe8000015c02e005e819002ae27300ab89c8029a27100a689c002ae06300ac89bc02ba26e00a 1 0x80002 ∧
    K [681,4,26,328,320,14,450] (344 :: 17 :: 20 :: 388 :: 176 :: X0) 4 5 0xc486c62eac4ae9a795d47ec231be667abb0ba5cd053ceb210f9936597ec2138e3248f42bccce813508e44df9eb1031325dcae954656d6aa981a54727080592ecee9a7e22b82cfa4081879856e5b7281756cb6fb645073d6670806948a07f25255e0ad477bb39c1eecb106bd81d9f27a2980216d9778a09e753372fa5becc89e8f95b8ac7c9417ea89f37795460c106c64b247 1 7 0x3a000002b89d8012e275004e8190013a08d004b89d0013a08c004 1 0x20003 ∧
    K [2,4,26,328,320,14,450] (681 :: 344 :: 17 :: 20 :: 388 :: 176 :: X0) 2 3 0x1b0ce6b74278741f7788a939c322f1a3d862144129e3ad8bd454886212bdf9b8b252ee085e6dd47cdf63aed1f492210c7df6debcf9228a72c63843d129110a07e0c9ccfd4577e52e97025762e1efab9dfeab806d49a8d8e9bccd8d5d8262 1 5 0x3a000002e819000ba08d002e89dc00ba08c002 1 0x15001 ∧
    K [4,26,328,320,14,450] (2 :: 681 :: 344 :: 17 :: 20 :: 388 :: 176 :: X0) 3 4 0x33cde90f3f79f48a7cf08b33f1d51d8fd334d8cf4c34ff2d75f24d39c335b1c30dcf532418d37d70cb2830cb88a1dd04b1c74db1d37e2c437d74cb3eb092ecf04b33f1dff6ad63c3f3471db2cf1cf2ca1df3ca6d32d31d34537ef2464cf3c32db0c30d71c3 3 3 0x3a064003e823400fa08c003 1 0x15001 ∧
    K [472,26,328,320,14,450] (4 :: 17 :: 20 :: 388 :: 176 :: X0) 3 4 0x33eeed93d246f6a17532cf0c31cf07b1df63fce31474c31c60cbac72c92c73c75e74c60c39922cb0db53f241a561562c32cf0e11c904204f147a922816df7c325244313e04b14723d7933c71cffc7157951b43446c47e7f2430835c51c918d14b1875824c944a3cb4c54c9ecf1573528c39830c2247053 1 28 0x18008007604e003d813400d0048003d802800d1042003989e000f6096003d819400f6041003d825400f60db003d810000f6094003d824c00fc04c003d808400f6092003d818c00f602f003d824400d70da003d836400f6090003d823c00f608e003d812c00f6027003 0 0 ∧
    K [3,26,328,320,14,450] (472 :: 4 :: 17 :: 20 :: 388 :: 176 :: X0) 20 21 0x1184ebcd4d73f6769f41118a1c2309bad5ad65acffc6d2558ef9cca691743d43014a2491540fa780828f553803ef59e555a0fdb81f1e82c797469fee200e998861952bd310421929a3b03181d17f6f125655fe5ea9b634fb90f254c49d58d08990c806bd6b5e56c0b308741b275199fd9d3f6c6c1919de528cc8a4f6d32f6da2b785f732149527ad2c0464e8c740b42140b1a55f76ade2815c2d9d020b10f218d682605879f13b04504626942a5ebb772c72b855207b63e5f161292ad344abe949 0 1 0x2409700e 3 0x2e00800d006015008 ∧
    K [306,137,26,328,320,14,450] (3 :: 472 :: 4 :: 17 :: 20 :: 388 :: 176 :: X0) 4 5 0x4e5882c2cd77b7b163873f5cd988c5c8ebd337ad0b58ee6ec62844cf2ae945287bf917a0d362cfbfda43dbeaa9bd371c3255cb57fba5a9713574115b5ff950ea47cbc57a07a00ffa033e6464dfd89208236b196075ac150e49e35298a780c6ac89c1313bdcbd2f549a65a206ac40ba9e647a3f3d140898eb758fbcaaa3c603611 0 52 0xd02100066000001c8a540132294004c8a4c012000a004c8a480132291004c8a40013228f004a8a38013228d004c8a30012b28b004c8a280120027004a8a24012a288004801380132287004c8a1801262850048025401200960046012001262840048036401200db004802380132283004c8a080120091004c8a04012006500480084012004000468a00013227f004c89f8013227d004c89f0012004b004a89ec012004d004a89e8012a27900480250012009200480240012008f0048024c0120063004 0 0 ∧
    K [137,26,328,320,14,450] (306 :: 3 :: 472 :: 4 :: 17 :: 20 :: 388 :: 176 :: X0) 15 16 0xf3820f340f0ff427842019b011f3f052f30ff1f531f60ff162f4b2a140c212f131f4f0f172fd11f2f2c2f5f65554f4f23432eaf2f0f5381428f062c2d213f4f1d1c011d24180f0f2f210f0f82224f3707031c32134c1806010e2d021f4f03411f160500f8120f7502325e2f1c1f0911732f21031952133f3f3f11720139033f1f7f3fa2614c50f30fdf137222531f12480f0f0c1f1212213c4c1f1532054f030103211a570f2f110a1f0a024f040b2d01bf131c531f41cf0f13027f0f110b110c02020d2f07 0 3 0x600000158000006603e003 0 0 ∧
    K [244,26,328,320,14,450] (137 :: 3 :: 472 :: 4 :: 17 :: 20 :: 388 :: 176 :: X0) 13 14 0x6acc5b6fe15fbb03860c31e8e014edbd192e03d06c20a9fc98396baf3bb501643715531aeb0f48632cfb53364e108661acdd0bf95e5543edd7dbbbcb01e0c539903a7e5aa6d9184eabd4f930fd66578e472fefb6ac1b25550e38f839718c8e9d1617b1ad0eb33460765d115bf8d19af12e609aa2bf44df6d8db494794ed52479bdc871781153432527c3eaf0cc775792a18ddaf7c0ea596274bbbfe3d47cb302617bd37ac62790ab555b8b41c11c1501c9b65d5b598868fccf8be322 0 10 0x980f8025c02e00238000009a29c00d68a6c034e29a00d38a64037229800dc8a5c037229600d 4 0x83002082002015001081001 ∧
    K [26,328,320,14,450] (244 :: 137 :: 3 :: 472 :: 4 :: 17 :: 20 :: 388 :: 176 :: X0) 10 11 0x17368beed5166b8e31526d41ddfc790a8d51c963dd9a597d3a15da8217fff8ed1a1618aa75018bd1300ba554b4a6f4529bb7ea141bcc96925e8051eed8597996ff5c5d2d5f75a45c2caaccc96422caea547d5e174c3ed65be12a1dfff396b894f8509ea1b39479335300b7ebb271fcb56b7dca66a5580a15ae582d102136a00dcf95856254020d09268b1326f2311d3820bd813be34856490f249f32a18 1 0 0 4 0x2e00300e00400d001015003) ∧
  (K [6,4,328,320,14,450] (26 :: 20 :: 388 :: 176 :: X0) 4 5 0x13a5fb6bb40b6d7d9fb3c3534dab7b23d585a90f2b00b47d5ae5b0a9ebf446b08c55f34e2635919355a4641d78af4be1d6e81038d4a6d600bbe3981bd635476099f11fbb86487c66dd5952dd334f7f9ea850f8184f2976246af9a822806085a9874cf3af21e327cfc548829b9db2fda553ade55d4a6523babb68a54c 0 0 0 1 1 ∧
    K [4,328,320,14,450] (6 :: 26 :: 20 :: 388 :: 176 :: X0) 8 9 0x3056313fe1bc18d6cdb3a71e33843dfc42d1956a9212294f69277aede25d0eafda5e6462b3db00bc24d768ba1c708a7d09be50685f891c25ba3455110d71b845b99d7e768a9fdc87cedbd5f3e97444dbcaa8352ab6e89e1f7f4958082f90459210426572a7060542267a71cc6bd5ba26faa8db79c72762fc17c3efa6b934e41dfe359b11855bf1 1 1 0x3602d001 0 0 ∧
    K [328,320,14,450] (4 :: 26 :: 20 :: 388 :: 176 :: X0) 6 7 0x17e703b97045dac298a341ec807c5df7d9034cb73b296acf653177f048f05ca67047bed573c636d5dbde53d989ac6f3e9cc86a078b4f8662c921492e6b2805c2cb9ddc498acab3123823198482f7ccfcaa95d082283d8d4514b6b4343e91fc76089bac0930873a36afc9d841dfa956c51f0c99e865f8c6f8192a79756dd36c54c64fa09d0d9 1 0 0 1 2 ∧
    K [26,264,0,348,320,14,450] (328 :: 388 :: 176 :: X0) 1000 1001 0x118b66fbafb4ceb1f98d53b575c3243c4dbe8a13d48ffc966a2e9530cff942e0538b69ecbfcbb7ae7297cdaa9a2917b188123091907f9926c742b96e7179ae3362c658b524241a73654168dcc8d516596b67c514dec71c94337a2d1b86dbba357af296e36dd31d39a550ad9112ccd2afd1dc76363a2bdaa2231c04a8254435d9f9cfbd3d3c361bd917f3b6fe1e9a2392eaa7b081de402c4d7d67cc81928c6d9ed9f1f83023109e5613922bd264fbd8f6f718febd1033fc67ee8d03234a08523e910f9459af5281e7da53cb5ee5019120254607995efc88e2259e98cff25c7023482b04dd324508c413ad800e9c94d5a4f69c80b5c0cc832337ef9a72a9aa96f4bb0052a32dcfbcb0e5775c40535e74e0072fea46207983737dac9ad2e096fd2cc0da89a4eca01fbf144070cb47e6fe5444436a050130ae09c1511f333295966b9d56ee12f25df90cf65c315a45f59d34dc470f481888dff3fedaddf62615bc6da44248d3079fd4eb172c3b1dfb888823d396fce8226384b3bac1be5fdf7b4dee6d3f093c75db5e8bc59ad3c5b288f0735ec6d187aa1fce4c0eb8659be9e941d19ab811 0 11 0x1400007c18008171800701950008173a00015a980f86140001103c8000172000a3e860024fa1800d3e8 5 0x860b908512e00807c01603108400c ∧
    K [264,0,348,320,14,450] (26 :: 328 :: 388 :: 176 :: X0) 19 20 0x2ac71033ea48da4b0f6bbeffdf99c68295d4699aa2889ccc22f2e89fb2b86e8730530796ae39992b50709f7256e6748aec66e34f09f2be548989a1bc800fb26cc49e20855df18622b991d24ade6e816ab82c1c2da24092ab6038264e4d5aca5c4172365aab6463d03f5da9d1fecce2d1fc7f24c996e4b1575d412343494c11696efc148c80ef9d349f154c075fced524fc408525e06f9c0c0f67496b243a54b50a5a8b00c3217168a27d81e2344c3c590c4cbd618842653899a3b3942e326e7622c6a0c7d91a7 0 5 0x1c002001b000000a000a0136002404d800d013 1 0x87001 ∧
    K [16,4,24,0,348,320,14,450] (264 :: 328 :: 388 :: 176 :: X0) 60 61 0xa5a1e99d60763604829f5fe224199214ba6f8815493bce50734ec3187e6f504e0b18527281f7afe28f18085e7e9fe34875126341cbd5051dd2daf7de9fd93d33bea9a870c04025912d28ceb5b6e8f3c9cc87f9b47f00293554d533d169e83cf4558b2aad7d0ef61685d6d2d83e5f2392c6e628b605fe5f1a371b5ae5f1a5aecafcc01272662ec59290780bcfc5acf5ef08d9536674cc908a7d8f2bccd2f140f2ffa2958cdec2cfe559de82e125c3d84c9a9de0e68328e424313a61b7b070e0c03008a4e448dff0b1ece774e674b1b3075367d5905bd490142421ed6a25e7f3e5059 0 10 0xd805c027a000020a80040484007003b0000008e00000190000020000101be83740f3a0dc03c 3 0x8a012089001088001 ∧
    K [4,24,0,348,320,14,450] (16 :: 264 :: 328 :: 388 :: 176 :: X0) 22 23 0x76da2195971b10a412b785fa0250e044ca35c0a4a56e8bd3d76bd10f3ad928d8f170e7bcd5f43823e55271292b873303361e9cfc356eec7d46f3b8d53150154afed538cc642f9fa9bac5af8f4f41a5c4a34d1b7248e12e0bfb2ac0479dcde815f2a4417cba704dd5f96b2d0bb19f44668fa3181f5dc0d715ba88519ae76b710d1b00f97f48e733a98ebfa8917f52b57959c919ea50e476474001241a4549b0dd38823ffd8149c4ae39f9ef6f4b7f76e8fb6d1aa4d40b0efbdad6da8be3e784566eccea8012608e28dd 0 6 0x180000056000001900000058001003e837405ba0dc016 0 0 ∧
    K [24,0,348,320,14,450] (4 :: 264 :: 328 :: 388 :: 176 :: X0) 48 49 0x3049575b6679ed9f377d37defa2391db50c5567d7ff9beb73e14d7d24426516634b47e085e92d44505c38fe63fc62e2023365a9583d9349f1ba5a92ef748e707c384e530357ce4efaa383d0991bc8a1aec8d8b766925b2b6e30170c98a4934eb371cfaa07e4c18e998b178cf9892237aca503734471b93a1f3da5605548d3dbf65f023539a7f8daa5d95fcd8d0dec44b95b8d5835b9a91182236b98d3e2d9a9a11481d413d2ee44e5ab3d435c88f9ea1e156c102ae9efc7f97e5755896d5bd4a372b4198cf519e357c35a963c14e748a89891a4c5eda3adc456179b813e6923f1b3da2f48145b5bf46a70bc39c035a8cb4602f070ecbf0545ffeacdc15004ff45b4944a1821c70 0 9 0x1600100158000006c0000013800000aa0000017000000c0001005d0000009c001001 0 0 ∧
    K [440,0,348,320,14,450] (24 :: 264 :: 328 :: 388 :: 176 :: X0) 19 20 0x26e7f2ce1d1f0edb62f1073810e8fc55206fbdc7c5e4084167abed96dd466af9a743bc4d539c19fd2c3956a7f5461b86b0aac241f59b8c3069a312ec6b96f2707352b2182509cc783ba979d3c1d49fc640cf39450ebd886a0510af1daf14bd193c003e2b7da6401b383f7cbfad12966e443478f45accf971dd0aee8e430d7586dac22968dd58d8b613135b54eba58d1fecef76e15513974d8551701dec484968d4c726ce28865ee1d6f50b724fdeb9943e1eded0ce41aabdcec43009118991b8e5a0e854d74449c4d6433bb1b9307e5aeb3427 0 17 0x3a000006700080066014003b000000b60e5013d805c04f60e4013d838c04f6030013d807004f60e20130038404c001b013d838004c00df013d819804f60de013 1 0x8b001 ∧
    K [0,348,320,14,450] (440 :: 24 :: 264 :: 328 :: 388 :: 176 :: X0) 120 121 0x4c043a50048d09ea844268c5f366b4f21491113ae213609764350688ac0976d242d571987ca7ee1634c7d41b3d67e895db9d94a04adb30cbf18d8be5f4c787cd828074ff47d899c54441ff78de61e1be61c338a062e93601c9e595821913e72e80d25d42d7ce35e9b479823110130a7098712a661f90a173561779b7a39469e503ba28b4824f6f78c760cfa0183360e5578958678a3ff0471ea81067231268ec13c6798b9f1e28c5050df00ae2396415e88b966e164bba29ca8eadf915f672f90d8de0dc162f63d30e357768a91bf38dd6cd38b3884fbf43817d041c5dc1c0fbcf3284aaac01093cf89fd6c041f9112e12ad0e3c8aa77375b3b5bc0e04a5d58608b5a9d228903f9a1 0 6 0x98a7400ac000002e8000052601400a700080076067002 2 0x1000808c001 ∧
    K [264,348,320,14,450] (0 :: 328 :: 388 :: 176 :: X0) 11 12 0x4d2c297f2d9e472631588e02f079b6a443637bfc4047a57a2545c1298e2a99765e7a458958e5604d6d2b7f8425e0ba01d40de8db82298017918ca43b395eef695b3cc0b5a57667e3077a635cb81a74fa9b70c1cd701e6dd80a21522ba105da8a9dc7600d1a65735aabea4182a54bfcdd474c2b7ae4c60355ac715f9cf0ece2f3b771fe86e37514306ecc9d982f50ccf79223ee33a223413ee12a5dc5d17982e3d829e0299ee1437932f399efdfc92f63c6 2 4 0x50000006000a00b6002402d800d00b 1 0x8001 ∧
    K [348,320,14,450] (264 :: 0 :: 328 :: 388 :: 176 :: X0) 144 145 0x14bd2ed832ef462b908dc24900d3ce37b0ef228011fe7a0628ef97db7aa6adea316efd3ffc392a4cc9607b19939be7d7ceb3ba9366c0f107792757b5379700133c0f80d59deb37f320585714aca58d0e61a149327ebdd0cd89a2a0007fdb1d46a70be2590e476a7d75d30bf2fd0ec667973af4f49b506f5324a792052aa84ee7304ab5e3ce23348b388965835a9e609748cc278f30777b5350c20c3a2f480b6954047d7acd6986daa45e42844375482e77000b04575fea597fc67dfaccdf993a777c1eaae3c43af562dcf6a649de6456cbf2cf4e1b657030a3c86a01d2cc65af3bdad8206c69323c7fc9cd08668b57aec8ba8ca909a82c395c2c018 2 3 0x6000002d00000058001004 0 0) ∧
  (K [24,8,264,320,14,450] (348 :: 328 :: 388 :: 176 :: X0) 4000 4001 0x16e82ac1dbcfb1cbb48ba75d2f0bba2bca733b1a3126e096c6ce1bb649f7e5cf9dbf9911a7ef587e5b03cab5450891dd47547739d9ed12f1e403c1a538bfcffc3df7ec9413de7a463e3b0f81bcea81b35a4c7a8c0013d40fcd1f57afae71708aa091345f08407f9dc58c60a4f18531fd397a82264db4b294b904a882baae5ebb9bc69a1aaca39a4e006f9966b85cc89ed3d1ce1bc900d8308f732782efa689ce098d0d89f274d5a833a69925466dfa1984f2a175ef11413c8ef875a0c59506dd3e813f60fa62f1db2ffd62666c33399d08015e43747ab87c5ace3922c4f1e12bc2a595dc2ce579464e408425bcb5fbc3c275ad0b61d1d79075b956f07c86312f1093ec6fe8e0a0231ad2bd26cc4ff867a506c4b99613e38eac211d72356481a0afd5d5b03a337fdf3ecc39e5b83be9a9598a692d9ddc58c5652082ea1f8807b2b655d59c63fa22ae09fb8ad579c52091e03ed3f3bf6003d5d26a06d213e6bdd25e042884e0ea2f40c28fd852e0142a749ab60be0d3ec969a42a04447dfec4d22456bd15ae4126052088b5c90827876b80d2fb22da3bb094de1e0a5adbadf3bfbaceccb222f0f53b5f1130c8dfde67ce23b4a1125d60b095a0e 1 12 0x1800073aa0010205800401b20003f650000fe240005d9803a3e8200e7fa08039be82000afa060027e81800dfa0 4 0x82c80141d301640308d1ce ∧
    K [8,264,320,14,450] (24 :: 348 :: 328 :: 388 :: 176 :: X0) 18 19 0x6b99712564e47c2092ccc0438755dcbf2500005b81421ec6cae4fe3c0b135705afc3f7177e097a5246fe189197e758e9fd7417ae8b050233dc9feee414ff5808dacace8aeb3531b68ec493217f3e4a0572bdff483e638160ec6883b33b22ce5d006181676015d55c6a38181b0ddadccd9518ac617b21b870d43b8de9fc69d44b0e07defe0afd2345b08cb18533133798216306347684f1c37ece33c74818e15f2adc0c421a4bb3e48526d2b4b4342ed60c8837b9c27034fce918d714b677ffc142cc9d0cc33a61a0821d0009e325c4b5df7d91 0 8 0x30000009c000002803a004a00e70128039804a000a01260024049800d012 1 0x16002 ∧
    K [422,264,320,14,450] (8 :: 348 :: 328 :: 388 :: 176 :: X0) 360 361 0x16fb84140ce2799f28f0f0bd080efe054cc3d84ed73cee5be1cc304b7e22db5ed1cf73457a309417a7d0fc9454c1b80b132859ef1d8254d703c42ac8f40f02b2fb7333b5b576151549457774956bf6113e88604e92ab78da14c6b2ec7cbd9546562918ccead73743712d4efe19b4f39ec024fa8ffaac698b13ff28e0be0a454b7299f17ca841e0d26beea25e5e28386c539cf1ae0d2ee7c6ba4103380d0f3069a80f5d35edcaa57c02cb3e811927a3fbf30c093d0a4073bc97f643d83d11655a79dcc5bfa45b9426ed8a56f771bcbc98766054a8d8ea18352ee3458f1f88febcaafe5d558bf917bafde83c1a1d94cc1a3601785eca557e89ef301da8f98db42cadcae281f91736f55bdde8d4732164ddaeae0dd18a361ee4c237ed2a6d93315493462538855239ab67a065d899fd99250bbc3816974a939f2eab32d57e390f49d95372eb45ec5a31ec29976a89f9c4725913c2dacae45106be5241af80c5fcab3a6c47083ef1caa63d45ce68ae9427 1 24 0xd0000069c0000436800015460020335cab05a2e2ab168b8aa85a2000a168600245a2e2a9168600345a202a816838a9c5a182a616860a945a062a416898a8c5a322a2168c4a845a3801116818a805a1809816860a7c5a3129e168 1 0x80b0 ∧
    K [162,304,264,320,14,450] (422 :: 8 :: 348 :: 328 :: 388 :: 176 :: X0) 36 37 0x98348150fc1c59b26376ff2e79e2c01373d74185711089bd845bb6c2aa0ede3d2df17b3c12f492e867d0344317794f0fac14158f87ca9a954e45181d8bd142554f66d50268083f00937e2d2154751b9bb3ca808e56c71eb49b793f8da610435075d354668b14bb46d128822cbfe59f320b7a0d8b4213f332ac1197ce64552b9f93aee1226ebe783000d739095c50c49ff6f0ed94bb19c38ddd41de9bf8004765edb6cd8989f4d51b408b0680d28b1b7c88e03fd6100c617a65b6a631a8cc3358533fe2f432ec039977d0e87f6fb580e92df058b12b02f710e50be65a57605c97caa0a8804b335c684d0f5891f4d0ed051712fda0837070532043bb8ad681 0 19 0x2c0000013000000ba0000017000000a6067001e025c00cc03c02498ad00918009024303a4090c2b302430ac8090c2b102430ac0090c2af02430ab8090c2ad02460034090c065024 1 0x16001 ∧
    K [304,264,320,14,450] (162 :: 422 :: 8 :: 348 :: 328 :: 388 :: 176 :: X0) 15 16 0xf5f17eacf2953ef5f018336836f3f1171212f3f0d8f1cdf6fc42f1e4b2f211f0f34041f234f532f232f0f3a0fc24f112fa34f7d0f0f01c105c10f25052e4d01092f23031e112a21211f141f0f2f51113f0f0145021f0f3c2e1b2f1807311e1b123f122f1121af421f494d2a2f2e312f71011141614146011f220fed0f3f236f5b2e6f57141f70ff01291f10f14111118114031f156101021d732e11012f414d98050b0f411f380e3f216f04030321211f6e0e6e0a1f13212d01091f0f190731210c02 1 6 0x3804000f406700130000006000a00f6002403d800d00f 1 0x14003 ∧
    K [264,320,14,450] (304 :: 422 :: 8 :: 348 :: 328 :: 388 :: 176 :: X0) 72 73 0xf4229833b97f1d7e448cc609415bb128da13c421e316f37f7df8575f4a96ac1498022af1fc0d6ec9639f2996e5a31a1fcecdee266d7d831e27bff388d57c9e00aa8a68e9b07e58ed9d26a68d35eb4f39ca6f518ffe70fc84e7f6301aa6b631c9725ea3e498e3dfa4b491be0196bdb78dbdc3ba5ca45b947e2bb342af761c088f2afea689aaaa7e7c49b4c0effc8848dfc1fc71b4cb62d9b77be26489d9645bc03684dfed4383eead5a886ebec40bd2709cab76b4762ec0c2d1c34138d821bf8c4ca7cb8041e6713a3a5690f0aeb510994b10b89a78da1a05a08d50673a6ba70548feab6676ab2992460b59be3da5adb966897dbead060c834f57732e65fcfa35c1fa6ec046b8ba437edfc973df2bcadc360afcd5499abfb25e 1 4 0xd805c01a000a04860024121800d048 3 0xd016008012016016 ∧
    K [247,298,318,320,14,450] (264 :: 348 :: 328 :: 388 :: 176 :: X0) 9 10 0x24e00b57a5dd3402cd8880d2ea51173e31a044638e4a4965036f90b32d5e186b6aac3ed074b0a6163df9e271db44851600f489c6ba1f3f36ca556864d87a6de165bc30b78c8e4df8b01ced049bdf8485debbddf4597887218d9083ecef78f71c5d4cb938b74001a01f7d6c5d0f8bcc698dff80083644725c4be23a5141226e08e5632b49d73258ad174247a7951e4cc43192791cee1a64c3e35d2406ac55e5f3 0 2 0x700000097099001 1 0x8e002 ∧
    K [28,697,298,318,320,14,450] (247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 18 19 0x1bfc5713ae866b876a63584f39debf6dbfbe7d79c2504acd1fc46c5049f0528962b02bed6f08f0e2bbec6ba7da1d7eb07de2a9add8bb64f4cc473ab343d851755cadfa9fc486b1a0ff4f94c2413481d849a350a950e5d572e847a8d85df16ecf0b90c4928518e562d199d1035bae70db3c1da7fb1254ea7621458250ad7a3d85f9b66ce423098ea62e684052e568346a53b7f1f81b13e77df1718c66075bbba8462246617d703e05003f1551a087a7181ae13718409d1adc30b32 0 4 0x70000012c002002d0ad804b42b5012 0 0 ∧
    K [697,298,318,320,14,450] (28 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 17 18 0x8899354bf1de7d7779f600c8b5d59ed416d84f9a52bc016809cf6484f582a76710ad1bc814f862ad009959eadf1518451676a3c066b8760166fd4aac06d5d97dd861d7e09586775618388d131f5b10c95bd4047fd54fdf2f1a29074ad42f350aa8aa6aa5c2f896a45129ee9e33c9970c3f65ab73e0ddb9db321010a213f1f3be4df07eed00191dd6412a49fa4f7ce6d17b262f36d2b06c1e027840d4b872abd802150783d01fac7ef91b13c06fcb3a93b030ab8e0e012fd2a86bea3d622da9c938848302a1233b64c48df25589e3e64427eac2 0 7 0x2a001005e0004004e0000019813c010c0000018cadc0076030001 0 0 ∧
    K [326,28,438,260,298,318,320,14,450] (697 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 84 85 0x22116c1e85b7ace9aa79bac3c65eeccac5d56dd2cf962c6e7e5d88cc21f596e853a90b58679f2a05c80661a2201ce7c84347ac79f48bb78607364b8ee64ed04b3362871fe4d5b44fbd25065bba83fecf9adcca6b2eb78c756972d58ae3e18be72ebd95b9051110430e5724c5d03d8e8989988126faf593ff81bc5d9af5934cf9ce24439a5b06beb0dd0d5167007f45ddc63e37cccf4b6f5e6987e31f622aebd1cd23662b8010a2080e4d93247fbf4735dd45525b29a7041bcd70d5dbc8a8a8bb13a169e5f76c680cdb029accc02f62af1ce05fac11666711d272eab4db2ffdb5dba721b2bf9ab265e79e404c854b712040f7ca1ae2fcbc331bc7d691eecc00f45aae6fbea784fed6 2 9 0x2a0010125800400e60ea008e80000ee4000007d00000234014054d0ae01534050054 0 0 ∧
    K [2,24,28,438,260,298,318,320,14,450] (326 :: 697 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 2000 2001 0x3b739ac5cd708ad14d34db069e218fb460bce751e14e6457d7c2a1f9d661ea65d46a902031e31b4f4b8a85a6803278a5ce3cf879ddbf65c7b862037e56ac4cb2e8460ce185edc49a1fae099d9a3d78e19a98f0c734c110822bb73da78cf59aa9a852dba828a4614f65cda1531fb764eaa97a653685b01cbbc97416f5d569c049ac56a1fec9d4abcce9d192957ed654fed9a3c76adb8b2bbcd3c3a1f278e93404c04ad5a0246f77811ebe6fbc6327f014cce52ca4d06b46aef62c91938912410e4e0403ea3a0779c391c4c80b98df2d692de608e1a3401e015a68bde383eb1e285ea260de847908b5838bd2198431dc0c67fa2c25535b6e61fab22f516bdd9c1e8b297d9cfb6a8ffe5cd09955a4b0b7e94155a697017fbab84174a4c24540e18cf3daf6fe5fc93662481d20a5f8208eb247d04c2dfb16cb9a8777ac8b57dfb392c7c4d8811b747d7a2e85865d6955c3c35224f1b3bb209aa1c5cc21e75bb5619ac700b535073cb77b62fda50a34270b128d7378f68392fc2e6d4b5966fcc2a504b9e704af6f88b2f2534ccf2d23c11196638f691e317be43dac78ca0805aa24fd1dededc28c2a3565efc21fa914ab4553d563312413973f07fcc48783803ff5e369c959f29 0 19 0x3400009aa8005ba5c00004d580040a5600009438000030800101e1800807b800101ea800003240000a06000422382be7d0e0af5f4382bc7d0e0aedf4382ba7d0d0141f4382b97d0 3 0x9003002000b08f018 ∧
    K [24,28,438,260,298,318,320,14,450] (2 :: 326 :: 697 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 15 16 0xf0f0f7f7142195f0f412f4944028f0f0f2f2f1f5f4a792f3f062f1f10ff1f7f1f40ff1f1d07d42f3f19021f0f0f3f4d27af5f5f927f4f1f743114740f0fc0ff5204182f0f452f181d6f0a2f2d0f0f0f0f583f25040b3f0f6f0f076e3d1714073f0f095f0f1f0259527f1f2827190227221b172b1fa21f58764f3f3f1f12a84f1f036f1f0fc25f165f9203552f1f7f2f1f3165223f0d061f4f2f1f2627320d1f2f3f365f22248f0f3f2f1f4f22bf0f121f1f0f6f42187f0f0f170f0f272f2f0f06051d27080702 3 3 0x3400000290000013405000f 0 0) ∧
  (K [28,438,260,298,318,320,14,450] (24 :: 326 :: 697 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 5 6 0x3eb07a279c25f6368d1c1c750bc25af47b29e160edb25d3c4a9529ff96914d1ca99d08be1fa159446586df0ec826defacadf543de635a30144b22296629dbd13505bfdea20732da49afcc941abbb95c8d4984b383f9a8013723b5e1b083aed79769553f2a8431e4984288e5535c17f81523a83821f966e37cca7a335b510909df515131e0455cd96c7a1c52d74312ff875eb18d53c2ded29 0 4 0x38000004c000002d0afc0174050005 2 0x92001091001 ∧
    K [438,260,298,318,320,14,450] (28 :: 697 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 480 481 0x21e876dcee999ef5a92879361e562b03e74a132562c8102f4599e16508e12ee0f6bbb20f8aef9d369aba8490faf6ec4d5af077a0db72725da657fddedf243d743bf0246848ae42144b48ea3d4c54dd018a0d9e3b2448139c3f7698b9fdf0238d2a83f6b835145b247e961e7cc62e27fbdc44d512baff7e6eae04eab7a4858aa59b8bfa5b7aa6ffd84f5745589a11819720d27e8c79e0fdbcfdfa5ee3a6537e0e057d66199a83a82f6cfc04361b483e40b77b02fa5a7a9dd79c64697fc07b602ba5119a9b7e296eb77030cda8ad6184fb1767131a089d5dfc293df2dce7851aa7527e0fdc385a378f60ee43dc3df81199b70a02edfb427ff01560b5eb42b24a7c0a0c0fac696c173357f5efcfea57ed315bf960680bd81d1dd44a864b312cf029317279cc3b4707bb594c9772c66ff670d599e5415286e1908e60aeb560dd0105756c7dcf676b25f3be5e37517a50956f6cea07952fbe233340c3d3cebeb7f2669cd1a6450 0 3 0x2a00107f3800017cc00007f 5 0x9403901400d02700c02f019093046 ∧
    K [426,260,298,318,320,14,450] (438 :: 697 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 22 23 0xf64a51e2ae88325cc2793b4c71f0c5d46cd17debc1ac0334b58a85791ea425e16a88d4cfc074234ef66f56c59fd9c3c1fa9a2722aca64e3a12671389f56843bd5e685ad8107cf176c8243ce94ffe944ea4e47c69ae5fb3c2117eedc13d7a85feffde2ec9b3987c395796263c94e7121758360de31edc15d51dd337d44d8d4a95af0b9dbb6c3fc2baa1e2986d1e0b3f7c4a21a47ae91c1520e817af0d304e69bd2118e7ee8abf11fdf67ae9d0d74fbaac3ea815b804e193e369e93e870e04da030af76a60f078cb2b248285 1 11 0x30eb001d000000fc014001b017005ac02b016b011005ac062016b018405ac03c016b011805ac045016 0 0 ∧
    K [260,298,318,320,14,450] (426 :: 438 :: 697 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 60 61 0xc7b5c4de7c2a9b8262698f6c7690a8c28fed9bb08063f0bb2f4ae11e5df6d90f60d4d77e1c775409ed2240609c5b0eb052e962ecc93bd14fa8624989773bb5abb1fed504938e426bbbc8feb4cba4b732418d58b4957c11ec4e0fc3a9ae71ca5992ed31e682560bbaba3c681800669bca0a7fb055e07a34f8ef7ea7a22ea6e60f4af9459ad046d8a42a8eb6e27ef68c6217de4490cb2d5fd68bd88e38114e275f0602ca1ed86a729cf6f9dd9e588c1f63beaff801e4bfdaa1f44b0440ecfd158c3b510c5bee8021f49a07342395ea29cb680b67326c520b41c8993610c20600410982c0611a23997b77e8601bb6455df83f4871505f8f549e91fb33e205eb0999b 1 3 0x6000002300000064000004 1 0x20002 ∧
    K [9,298,318,320,14,450] (260 :: 697 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 20 21 0x159760f8f80c67181afdda71ff15e6d756bb4a36749995e748b1f4db063ace399b7f64959548585de5a1477c2068ffaee988ac92f07b3a02283f6062422bd9d63c0d87406d8f8e6740b1d745386070a55486e86c0bc3214b869e366e924df0b1312ccb52092adb41232e8c9177c051cca4b8e9f6a856601ce76fe270c2cfa706386edf567b755a6201d9c98e389f2766f86bd77a1d66392d763d434d51189837bf4af180883708f883d767e901d97297a336f36c23390b7062c66ced47ed619d3bf32e714e9ef577bdb47174d 1 9 0x97001a8b040136068002243b001092c000430000005c000001101a40068068001 0 0 ∧
    K [298,318,320,14,450] (9 :: 260 :: 697 :: 247 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 17 18 0x1a6b0419e54c370c77f1797b39f86314667e80f72c100107794416a7220bc8202ae44bf7bb66aaa63a34d6b050d6522b15aeb1c4f91010a56113a3b7c64ec88addfc24c52a12303c657936154a68c352094fb77159f7323f15524d50589907967693510caf27d277356d2b59d1bb6b3c54e7de7ed02b7f0860e6ba0cb2672dd24c13ead3c52d1fcaabd40bca62c048bde25a7aaa31e544ec561daa32ed13817e13f4e1de71ef60225ae3b213af3fc7b857f0426b832a803bbea41cb497dcf018ad670179a4 0 5 0x2a001001e000400ba000005700000045049001 1 0x30001 ∧
    K [464,2,208,318,320,14,450] (298 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 7 8 0x71e63d1124bf7a71c6cb8f223c08a01e539f3e3cfaf327c7bf1e83f8f1e0fd271a5c387369d78e5ebc8973ebd78f141c78f761c3862425b871f9f7ab058808a180c7bf3e1c3875ebdf9638305a7584c59704dc790fe3c7bca85c78f8834a1c231cf930e3cfaf327c7bf1e63f87ce755012e3d5b2b27d2310a5d62f2f0d78a0239b97062938f047d08132183890e28d017ecc4811eb45810888b870238902060c787 1 37 0x6000001a800400a6030001d4b20004c00000470000007c0ee001b8b1c01340ed00198b1801e606a007b818c01ee08f007b824801e62c500798b1001ee04d007b808401c9042007b80bc01ee04e007b809c01ee00a007b810401f404c007b824c01ee090007b825001e62c300798b0801ee04b007b810001ee065007b824401ee08e0072012001ee096007 1 0x95003 ∧
    K [2,208,318,320,14,450] (464 :: 298 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 12 13 0x3e6ea8bd17b60b5ba38192f2a63a450ce5082c9125191969bbc5e5cdff6c7eb6d7bdc21cc95062349c4d6daeb66940594b44559f2673441b87703e9548eae7835622678a2d85e759a4e3ca4708f2c4f18968cc34a443fc455cad810f1f855a413ee30710da253eaf52321c749ca9b002a3f3045f23320e39c6639c9f8d6ddde46e2e901586d208228576409d4d6c7fc8db28c7f5222adbcc3ee040502903314937b92b0f53d3d14aa4d3a0555c 1 6 0xa8004007c0f000338038008c000001103bc023c2c9001 2 0x96001030001 ∧
    K [208,318,320,14,450] (2 :: 298 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 20 21 0x339c5cf3f22632f256e86032830bffa62452c9daaa70fe4c1e76e582fe19d0d6b5ec7e608abdc8679a753c23b018469c9279b119323cd9471507e1415da6a22035cda66a1ab5dcfb23799fb91344aaaf101dab8faf8101ae7944cc6713db08c41b5db88a5a8053bf8c0fefbe951f84125576584adbc053c7a66945c45121b6754bdc5399d489e8f1563ccaee97a5c35bb33eb7a7b200339dd85d5c77c5c3a8b5b0f00b46021630174bb1668e60ce75d48597d7e0fa7c563c3fcb92b1e453f21922e725aae4 4 3 0x6000001580000064000001 2 0x800e014001 ∧
    K [2,26,318,320,14,450] (208 :: 298 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 2000 2001 0x23ea0782cba5a3952e5988a300c116d60cbe7424b2b7156846d868edda133282da15fc8337113a3f05e642150a42e317b2f42b7c5d87eb58cf132f0be6a6c31a8c399fe61c41f9663793038884a467f116b5de6b6b0c9f10800f3bd9f82a481fefb5ede797c6e3ae65f7d7cdca6722532b9909628f2f4b6d767421107642c6788e4b83719197f560dcb2ebcf5fd23cfc44b4bd0bb950b75792f3cb2ac0fc148744d742108cfbf4a23d0c02588ae1c6d276122b442253ec239f4e582e3dd452c14afa34cb6f8d4a096e24433962e414f350563df6c4b917d76fc0cd949a5d8ba73c6a80c7b2f5eac5ab5731f34bfb8b32268de1c91f07d8a5818b6e7df12a0abb159e28bbce62a45b728569cb08eacbf8d27288c53bf3e4d775b5a7b6b5f99aba9a00f114d675fcc90d46501da6b9e5978f8cd36ebc8f296e072065d8795eb43ae522a26273a00a059102fdc989f042884a84883431f993b4d745d84557cb5009066b865b6c59b29db78d9cbdff90f1e576788cf3a68f060d2f161c961e0 1 8 0x180000616001031f01a4012600001490000157400004d6000401172ca7d0 1 0x8018 ∧
    K [17,266,26,318,320,14,450] (2 :: 208 :: 298 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 1 2 0x13d3e5f94693c3ed38cbd98d1f1bfe9084f9594ab17d2367c393d43d384232cc630842b2ad210ecab5b47978f6b18de967c631b6b319fa597cfcfc4a3894eb295210d46518ca0f84e92bd25185e1184ab 4 30 0x38b8c004e04a00138b8800722e1001a4b8000692df001a413c004e01f0013826800722de001381ac00722dd001c8b7000692db001a4b6800512d9001c8b6000722d7001c8b58004e2d500144b50004e2d300138b48004e2d1001c8b4000692cf001a4b3800692cd00138b30004e2cb001 0 0 ∧
    K [266,26,318,320,14,450] (17 :: 2 :: 208 :: 298 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 720 721 0x65e41dc150bde9f75a358a3cc32de9e3175ce90c3071243011e0b722edc27204bf03cb8d2ea9c7584020355c6f3ec2f3562206c346a1ac047203f0f581b519b146730f2eab6ac5aed6c521fcab6ebb1fbfe5902033060c9f226f959811f924986a196a97eb19d0427f6dd3a8f6f756f1b3b5548002bc6a6478a011ace1a8576f925e25c2ffb100be663bb94eb4cda97d623b159a1a9239a2a553adbfcc57cb27efb08fd407f319910888b8b3a04fff308576533a399f87d695a6c192e1213643190ec1278bdb161f58673cc2fb792441000e3f35603ed75050564c357c2cb3762cd5c14b88a897fa4668a8d2151c3f23d3836080c3d1f3b3a0dc05d92cd0c44e6ab3909c602a4b1b41c8729bc50bfa272b10d6c08a371f14246f4f8053810056d5d63b8a7411bbe197e84995383b08ddaaff31a7d7691ce6bfa3d9d018fec4a469b0d8d199adf961261f72b23a83b43e2b974be30cc9ab5e83474e682e88d01adf569b3114b1cf8b7f1d4a5d 4 8 0x18000099600000e180080ba600004690000093400002ef005008b22e42d0 3 0x9800609702e01a007) ∧
  (K [26,318,320,14,450] (266 :: 2 :: 208 :: 298 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 144 145 0x3c5e610e745336de8609d156424521d7b76a692e457640436a848a04b82bc080b46ae8e15028bc9a6c33f7ef065e0358755f0c9537ed4b77519514f4482bbfa3c5ddf648a0dcc532b407ac2769dc3778587948fe47aad33d5762347c665e6a81c080dbee6d13d7549dbbc82168997ef7b42cfd8a1b1864950a12ba51455b6891b3146e6106dc1ad5ee3eaa3fb2b14114b128391c3e18145a0ce407e10fad9d7bd137a2f9f6192372ee3233cce5b6a9788d7c4c053d6383014c4d2273386defccdf66b89dd40ca9bc4ef969a33243182f79c2ab12143e085a400935b127d4e81ba00e13fad6316c00590f855a62a5fa9f7103950ea93f6a570be9630b5ebeb71 4 4 0x58004053400000a2000001792e5005 0 0 ∧
    K [85,318,320,14,450] (26 :: 208 :: 298 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 8 9 0x27587f11c80a438f4798ef661a2649b3f0254ebf0255ce33da1080667f58c9cb2e7aad6f62453aebc6d11b58a3ed5a8ce302d5cf98c6f8d6b75396e34daf82208c23ca35a0a6e89bc71e0deaacf840b36efb92cbad40e30626d749978bb10f40b1f13968d76c9f03d645a7c2afa872e82f6ea75b4436bbbf2a4b83d6b781280a92d2bf99691da6a72f2d48f906a50a57cdd97ba1954 1 7 0x342e700864108021906d00864b98021906c008640c4021909b008 0 0 ∧
    K [318,320,14,450] (85 :: 26 :: 208 :: 298 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 2 3 0x573932a8d82b02e9ea1e3c6c3e68f0ad694f1c063ecc1ee0eda8c5baed808900c5621e3968d322f4247e56dd298283a4255959bc8e9267c2c946953a6d6f59b4b5aeefb83ff9220883ddf01792b5078250bfdce72183e3b8c1 1 0 0 0 0 ∧
    K [308,440,2,320,14,450] (318 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 18 19 0xdcea34baf29274c1ef82ea230ded5161633446a84877281e430adfe7a57e30178a797a2ecd598c9e036ef8536cc7b335c6d0c1860c291a95783ad04144df181d7865976b529118b4b6e41e3715db5c06b422acb9b5caf716ea65a18ec331545e449dd7643736e96c6d9faade5b7517e1ef6e1c3cff21b384b886adc4a1b3be3efc383344a6fc05084fa69277eb957e694bd026cc017559750330c9435901292af63c27ee93096636fa09aab0c089902c165d97df208a2df3faf663dec4097bcbaca246e791902 1 7 0x36017010700000066000002b822404ae0d8012b822804ae060012 0 0 ∧
    K [284,440,2,320,14,450] (308 :: 318 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 84 85 0x301bbf0eb0e55447918b629f4e75086a281d3c0a84eb0058fd4a189f824380a714b2e7fe94f667b68b03230264b1a1f1b11d365506b3e75397085707a308ebab7217d843e043dc4780338bb2e8e5ebdca44937532b042eb37f48d7a5364f2a41aa29aacb568c75ec0e35af4d1b58c718ef3696e26afc64004133814bb9ebc233d2f0576f72fc370fbfb35a6d18155d8f62d17c441773397ad49cdb55f34332b8dcef89e506f94f401e276f755867e0f220d373b67ab18661784dea5f79a34595e84cf86057b19698bd1755ca0013eaa02abc77cbf8b80983c3e59759c60f92252ac3e54f5efd83f1d27875e5096d522ef53ed5801e54d098ed02bbf431cd9d662d83b4c4f16ab26b5d082ab4b8cc063ba93eefe6c04b5d060ef1d93da5484851a3227665ab85354241 0 9 0x6000001d805c0ba401000238000004c01c00170000094202c0016000400402e8001 4 0x32001031001003001099001 ∧
    K [440,2,320,14,450] (284 :: 308 :: 318 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 720 721 0x37f2269b48cee94fd509c27d5e9fb24c3bb41ed39b88d65988f409d1793e9f7c8bd3e016dffb8cf486cb60a8ddee1d46c07b505fe4dd8459f58a2e2ecc3529c13953dbe347cd5ad45dea8b3336c51307251359d48057e1c3f963918669d27376597c6d495078d6650c972018271937a9f518ad554f93e6a91d48ac41b6eb27b643dbc10298b75756a3418abfe19c8ce933bc485794f20e4fe5e198cef04b47c5a78367c57e46e58817a0858d298622d4651a66c4d2fcbfa23bab4a61242888c62bf12d02b589405f3ac316ebe321542ba909274fb94d729e24b0d63c6b7d0e53b479e27f863698dde333229f128634b34c7f49fcbc4e09a2a14273ef7b89603a5e5a3a3553567f7d97a1aea0dab41d4226376a617106c188e5c919c62d05b53a1beaad98c1c2ac7f458164b9afb7ac22ce4d84a11f8ebcf5bf300da89378e2f30f6bf71bebf0d0 1 7 0x6000007d805c07a20150037000000e60000039000000d8001011 2 0x3201b0330ee ∧
    K [2,320,14,450] (440 :: 318 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 2000 2001 0x71e3b504eec97e747ec183e7322aa2fc9b1039a1d0c9236ed5f213481173bfd15ccf3de6c2add780602bef7b43868f2049d25efbb30f381100a2138a1c4b666ca26511f270fe22039e76e4499b64f9eef63e2896e25e86f7dcf2737e732d0e151397051f85a9d33812ab9f4983eead13cc0e7db8d5c7c2b136660aa901a187dfe0c981887eb3a45116ba51a7191838f35ce9cb498dba4ad6bfca766dc61032b720c94a124e10bca4e986d8ab4a3f6c528ee0cfd646e7c68dada8877ad9e036580c397d3f65fb2f4f241c955e5eafecf9f49a420d2882742fb4f3f68aef9c758d3ec65e5ff30a92242da28c88eb89d48764aa3c0b1d0799cf6193d84fd3e3c2abfdf6873c58a8282af8f2581a9b637c605c70afd577407e193cac5828e7643b3e5ae2faef5d013e6c312e7fe1938a9140701f61c1ebe4abc2b4f6b4ac441dd7c9cbc86f093f7f0b39ba96f3652ab88dc6211c4a20746502a8f6c7cd2ba9f17347505a09ef6f6cbe6fc2fac92735e7a9c19f372bbb940cba1364cefe3d681ab7e3caa81eca60138f04e0c93f723781ee03 0 6 0x1fa0001035800400ce0000032000000ca2e9007 3 0x300a00801309a00c ∧
    K [320,14,450] (2 :: 318 :: 264 :: 348 :: 328 :: 388 :: 176 :: X0) 16 17 0x3fc68273a7cbdb9a1f210120238aa69fd70eff57d7fc0994fac85e3d7c45e28d0d5c3d4f9f0e988b01bc702825c73d9600d307b419f3f9df5cb7b87056b6c1974b9f32965e9190769b66f8ec7e95ec66e6eaa4f9ea244c160d5f51a4d79fdbe55e9decd2fcd152f8a8f6ff9bcab4d71d76de66e05d5797071c46dc7d475972445918ce8c1c2201d89d85a23ec5f3a504d5c8ffdb0b6ce122d9d2c5257efdc7e0ece31 4 2 0x880540066000002 0 0 ∧
    K [246,428,14,450] (320 :: 176 :: X0) 9 10 0x77eec4969d64d7bbb909ee913a6e2f1569a34892f7d91a707e2d31c02c9f528aa2a0ec160f3e355b7855b88de8513e5fd9fe18f259554595f919be0f508b716993843ec674cd5c4c5a0d0920c946ee3ac5cf8ef9ae9a433b5e5c760a8d43ce8e4efd1346cfdec98b928ffeced42a16abca92c6fa464297fbe4ce62653d1ad3c822cc3 1 13 0x36017002e800000722eb00898ba8025800d0096426c02460f5009183d002460f3009600ac02460f2009183c4024609c009 0 0 ∧
    K [156,428,14,450] (246 :: 320 :: 176 :: X0) 24 25 0x258eecbc9babcb88bb5c5bf3e1af60a2444b4bb1e51759a9aa9985e802f1c50e5651af40f3fcfdd82f9cee3dba720d9621625f64fce77c69f8a66a6bc4f9e26a7b084fb17ea3f87d055912529bb0714d526ca00def3fa8b5d01d470286091e1172606eb00918f83e340babfef22dd0bf6e9829839d4b4a2498a6450a3db1ffccb2d80ded5608a14fd82ea7b3d12510a4268eda7726c326d3c5f1777a7d4012f9d6943f7ace99ad3b6527a8883fb33104a5ac119f447364d1fe0661e8de3615446d6e9b5fc5f7d5e942c28b171572e1d6baea4fc4248512777f321652d84bf11 0 13 0x3601700538000007200100170bbc028609501818bb8061806001818220060600501818bb406062ec0181821c0606086018 2 0x600909b006 ∧
    K [428,14,450] (156 :: 246 :: 320 :: 176 :: X0) 12 13 0x242c79d2defcc70e72da14cfd728874425daa183e9c8e50baa95f563a9f42473b8ee3a4a9e3083ac3ed87244948d5c6d64a119d1ba5a98a1dc84ff04cc2512f1c0d2c10801ffa813ca872955151a864e6ac18a94046e1864c5372780a7db3f2a8138dbfcc0f8277cc030a08636a580a0f85d893a2c9429e3f0c45a298ad6c531ba6af8286167fc8c1dd55c96a183b1d650505b2abb09 1 2 0x2403c005700f001 4 0x9e00200e00909d00209c004 ∧
    K [356,464,304,244,14,450] (428 :: 320 :: 176 :: X0) 13 14 0xce60feddabe43924fd89860dfd5a6f16bb21ab8b83004a358060dddd982d705ba6bb6f5d17c4e8cc9eb29da22c026c343053fa3e5c647cfb8645c601898bd188029e542b88aba2106027b52278109fe6f08970133580cf4d2f75c31ce5aed581ed9d852f88d10fcd09b4ac32fbe8ea44c72de11456c5eb4013d35a427f2136f1f86fca946a97ed8513e407c08a9273d5af334f5298c221d77a8c46d418731d10f15920e7c582bbc69f64994a38f507cae046e4ac5cf161 0 13 0x1c000005b8be40224000001d027403742f800dd0bdc03742f600d38bd4034e2f400d98bcc034e2f200d38bc4035b2f000d 1 0x17005) ∧
  (K [424,440,464,304,244,14,450] (356 :: 428 :: 320 :: 176 :: X0) 96 97 0x14b3e937143bd6f59e530caa5a3b4c060a37410a9b45619c481aff1fe41140346e2608660527a2cdd51a4288fe25e553771bd865fc8b4859bc73f6af723d36ec89290add5dbe2c07cb1276a52477c189b3c3f86f42af304b6f55b8d12bb30100cbd75bcb46f2b680525cc1310f7888a392be5667e0e23acbeef9a63f78307d54a892a67d1236586cfe0cd86fee204128d6abb8f91d6088565036d11e5e923162d424cf9885d7f255e4a6ca8c894b70c8af1d576f9db88132790299c2961b8ddf6e4dbda006061d2e739a944c2e30a73c52b77923f981bc2f58254e42a0983261dbfd855e1a283 3 17 0x6e001d8070054c0000037000001e60660603806c18260e20609807018260300609838c18260e40609805c18260e506098378180e0df06098380180e0e1060 0 0 ∧
    K [8,440,464,304,244,14,450] (424 :: 356 :: 428 :: 320 :: 176 :: X0) 25 26 0xc685779e435a7c7e2e393104b8ad10364f2411afbf6f12babde0f5a129c4cce7579722f0fb741cafc492b94e70bba8c4fa5aa38d1fedc7eea71b4e5cd5b8f982cff5823c31300f84ea9f4224f408a1d22dbf55b562d1fc528bba09be7842cbe5e206d5e9abecd186b5d0474e296c73fb7068cde19f12862cbea4fecd7965a0d9704cfba918d7d9754048e08f4500565bca257c1b525eceafa81daf5647b324d79e972315fb510c56da72d0d6feaead60a8c8e5f3e6b6430821e9a9282362f3b354761e4bbf49dcb3868cd531 1 7 0x262fd0057000001262fc019983dc06660f601998bec06662fa019 0 0 ∧
    K [440,464,304,244,14,450] (8 :: 424 :: 356 :: 428 :: 320 :: 176 :: X0) 5 6 0x8222ba29cd76b374dd277aac8390fc7561c55cea6220bbee327ea7a445d1a394fe33136817292de5ae02444377022d50329a06dce39e78029d7465e56d7b4d8a1a594ea1bcd0c0c001a6a97d3af0ffb1d38f6e2a3517690c04b76a2e0e25b49645c3241b182d485ce0a45a09af47b7eebe0da8379b70833df79a21a41df5ec5a 1 3 0x1c000001983dc01660f6005 0 0 ∧
    K [464,304,244,14,450] (440 :: 356 :: 428 :: 320 :: 176 :: X0) 11 12 0xe297cfb9f5b6ab109a55699a6089750797a02798e4334bf5e605212e6e6f8532cf5d4b99b2e5b840a7b6995d847ddfc942a9ac37b5176baa0e50adb1c74bcc51e1e26a0cb6b8e8db5a3dd69c5ed141c94b793095f21d1d85cf3ae33496a1c27d51458811105fffda59296afd3b8b15abd8fab809f1a196048b1e8fe9d24082e8f6a53fd18cc2f99cbafd0e288e8ea62b9e9dcebb28eb58c9dd5f0f 2 2 0x30000005c000002 2 0xa000209f002 ∧
    K [614,619,152,304,244,14,450] (464 :: 428 :: 320 :: 176 :: X0) 7 8 0x7ae9c8b771f179f03b1b9f0f1cfa7ae7c53f4edcf874e1c39f0edc787467c38f2e1c217245d3af1e1d3873e10380fe1d3a74ebdf870e7d3e70e7c387581d6045e927874e5c7cf0e1d0a756740971e3c3845c3d38c2e541af0edd39b6e90b870e7c5971e9e98704dd9672e1f1571fa3f970e284af475d37f963c4bc387c5c7429e3896eca3a7029cbab083c793084c20f0e5cf8c 4 32 0x3000000ce31500738c5001ce31300738c4801e631100798c4001c230f007081c001e230e00708c3401da0a10075c14401c930c00708c2c01d430a00708c2401ef30800708c1c01db06f00724c1801c930500798c1001c230300738c0801c20a00073827c01ce09e00798c0401c130000738bfc01ce2fe007 0 0 ∧
    K [178,619,152,304,244,14,450] (614 :: 464 :: 428 :: 320 :: 176 :: X0) 6 7 0x903c15b1f1092bc0c408ca51b2383c032d8eedd67cc312fb3e8a605edbc7dbc28d15d60d37265a01856c2e6274d82ae085469420954c8b88ff605725532535dbcbc6be6496d6b177018c62bb6e9aff39770edd77b5fa3e5607d3d88ef2423294728aaf9b09e4b3a24fe4b901466d9a82bfb33dc4f4becbc540c48a673a1a69d6d17ebcb11e6619d104176acd3671ba300a666a740e9da4263d524dab5a 7 24 0x3004c007a0000017000000d50f9006081c0019a0a10065c144018e32100638c80019b06f00638c7c018e31e00638c74018e31c00698c6c018e31a006083e0018e31900638c60018e31700608280018e09f006382780181316006 0 0 ∧
    K [619,152,304,244,14,450] (178 :: 614 :: 464 :: 428 :: 320 :: 176 :: X0) 4 5 0x4ba60664a868258847944b893bf71e5a3da603a5b635b8a865ab2f812d093aead44d811628a244d798d4b9292a75f88c3b69fd44aa917f378e6e7f375c8544cb99910b42a53f373959c9e40302e1891b4ef79690d626c5fc09e907a38a0203014df473434e435382a938b2ea8026613491b5a091655ec79a0c14d5d64c7a23d4fff12e06d4fa489c5457 1 10 0x70000005b06f0043827c011a0a10043827801150f90045c14401020700040828001020f8004 1 0x34002 ∧
    K [250,258,152,304,244,14,450] (619 :: 464 :: 428 :: 320 :: 176 :: X0) 360 361 0xcabca15b47fc28119c0e22ccb23b6891ba75e22acc4862d9c4428a1bc85d81d90f2f45f41d8ad2928c915a737a4b1ae281776f0d13c12e3850973db8b53ebe138ce271451cbc34b987e07c1a10de81f2544e8306f32f20b0f4ca6f0b4a4955308a07ac05a540e7eb47b725a1fae5b77c681868420f93334ed20d3254559ae5e41a30f629c3b8d3334f182a729e9ad3ee4ca5036e843fa20b219f9e2a88d72b98a9317c998fbaa75333b538565d978766c1ea59d81c8e3cfc9dedd6f99e3724ec45ceb7ed6e30f54a4568666d51ca666d59ef68c97a3e1ffb2956139e85db63b95624da80832bc8d69388829942d000b0cfb5dc8047f50c4c8ae49da75e85f4d2474ce739bfade2cb0593e6ec1463762a6e85234a32b000a09d1ffb5171874be7fc18faba6f17d700d5f20039ac68e739c1b354845b28b9a210a 0 13 0x1c000097680000ea400005098ca85a2632916838ca05a2632716898c985a2632516898c905a2632316898c885a26067168 3 0x1703a0000850a1028 ∧
    K [296,436,258,152,304,244,14,450] (250 :: 619 :: 464 :: 428 :: 320 :: 176 :: X0) 17 18 0xc24bfdde029a95294190114fe06689fd0bf6bf5f2cbc06855374b4de10797ac6a601d967b3a807da1297d407a445f9b934238498a726370fe6988547ad2de160150ac5dd06c244cb3019a20aeebe4e84028594cfb9e7f4e44f46ae986a51fbaaf2fa286f4fcb2659495175a29a3d5ef3021c55e3d528c66bc637615be86d079cffdfdfd239cc285bf03eda67fdabaf9c2eb7bd9b18536445de783625a286471f274df616827952dcc4e4b8ffccaaebb8476d30d5eb21ddf286621bd344f6cd2375bdc1961e40bf0d56c1033811aa3f2f4b21605c4e9c 0 9 0x1c00000da000400780010019000000e60fb011983e8044e03201198cb0044e32b011 4 0xa30080170040a2001000003 ∧
    K [436,258,152,304,244,14,450] (296 :: 250 :: 619 :: 464 :: 428 :: 320 :: 176 :: X0) 31 32 0x387e5f409fc866b02afdbe751182c7fbf2587cbe3c470fccc964fa053f816f9fff2446fa0806541cc0cbe310188cfe1f141fd0c86208fd045f0f8a44a3f01a7d833f0f889ca8b5fbfc3e1f022060d9f0f9d0be3f4f87c46220597d7e41030fc3e210d98c0d1c1d07c3e991f92002111307c3e1f1ca18080b1907c3fdf042d1be1f40805746b0a2fcb8381c87c3e1f54294beae6f9904c3f08884d2a26f97c3f463f988469f0182f7f810f97c3e835587cbf5f4481450d11587c3e3f02b64724b070d5091f1598c06430f814a883571fc0a051400c423f96004147f4fa44503f45898081405820223f072fc3e260583066b4 1 5 0x380010069000000e60fb01f983e807ce03201f 5 0x3500e0a50190060030000050a4001 ∧
    K [258,152,304,244,14,450] (436 :: 250 :: 619 :: 464 :: 428 :: 320 :: 176 :: X0) 9 10 0x55fe0041514ff6782964569469c21ea541d86d6f5ab85c7ae9397aa539929f91565785e434789689178de945d57fd11f69001dff841a6a52bb5cfb5e034a0d918c0bc11f506c20f7bcfe57b246972d06483d0125538de7df65be9d8e4ab02ee72955278b86c000655ce2f42e3dd62f1da32f9f13d76831fdafb258d5bb15e3745184614c6217341c97278fb38fbe388facb0637dd4e3d0320d95b653afef6aa396e55dc9aa036d9ada 1 3 0x3a000001700000064000001 1 1 ∧
    K [152,304,244,14,450] (258 :: 619 :: 464 :: 428 :: 320 :: 176 :: X0) 2 3 0x5ff30c5887c7d4075257d1bd1ca91a3b7752423cf0bc1a82664c0fc21975729bc215311883971cb2bf57f6181d6f71ca5eefaaa4524bcdcbf0782644f8a5720ba6e6282d54b08febc9d99b68e49ee5410a25369a16a80d1a80e38aa1d 1 1 0x1b002 1 1) ∧
  (K [416,258,424,304,244,14,450] (152 :: 464 :: 428 :: 320 :: 176 :: X0) 10 11 0x1ec7d6a46ef8c40365b2a2eab7e430bf22e20e025b10868add84d98887d0eee3dab476db6d484beac243d64c8ef41e28cba96784c2811cf78d3f0826039d06c67f193139597162f207c55d4397e824209bac9007aabae1a6571ec22280648842357eb5ad59ed96af8ba1a40b3adcb4fdb22d72da9d2645a4fa830ad54e335f776477b8243a89b382327dcebc006921a97a848f06b2c313cf3d2e95f5a74b3be7bf1b60e07754d9ddb2b9e 1 13 0x3433800490cdc00a600000638cd802a633500a98cd002a633300a38cc802a633100a98cc002a632f00a98cb8028e32d00a 0 0 ∧
    K [628,619,258,424,304,244,14,450] (416 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 32 33 0x79d6332a8ab12dfae26f398cf1b1f2df2d897d114d2987baa21ad4456450ba0762a86e5e718a9d2ab3e14b8d7a29e5a8955f5fbaa197414e21be8514895c3569e23badcd9c5d4c2ee0507d02bffb35d3670498d88bb8f2f630a13ca306c69429bf9deef28be5d545f6a13bb929545700ec7c9004afa7aac6bcd9cf51f6684a3f32491060e29bf2c1dc2c12e3818254df83cc42269bfe7c32e651296e4d5d8913e2daaf355ce81c0aa34b6117140fc17599ee8e75e08341b23380a28209e9faa373f85eda62400ad9a70e9a0ab88675e499fa37fce886d22afcf88cb45045b1beba269851 3 21 0x1c34700870d18010c000006d03b4013c345020f0d10083c343020f4d08083d0eb020183f0083c341020f0d00083533f02098cf8080e33d02098cf0082633b02098ce80826339020981c8080e071020 0 0 ∧
    K [268,18,619,258,424,304,244,14,450] (628 :: 416 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 8 9 0x30c8915f0de86af4c8c0d135d3ee7d650783cfa08e3d2892277cd07f9096b49327f62e52c4200761e69eff741025b8bc07600b2edbca84487ee2da97eee5d33d86e6b60b3f6409d712df73025d6353700bc850f74dd16118ec2692532dc600c60d874f0042fe758b2a16abb35562bcc542edd43f8240a690de00cd1bf8758ddb28ef3ddce9f85a3148e401500d7097a4b031afa103836af1e3ce5eb61c49ea0506b4 0 40 0x7000000ce00000238d8c022a36200838038022a361008a8d80022635f008a8d78022a35d008a8d70022a35b00838d68020e359008a8d60020e3570082cd58020e355008a8d50022a35300838d48020e351008a8d40020e34f008a8d38020e0a8008a829c022a0a600838d34022d34c00848d2c022a34a00848d24020e348008a8294022a0a4008a828c022a0a2008981c8020e071008 0 0 ∧
    K [0,18,619,258,424,304,244,14,450] (268 :: 628 :: 416 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 2 3 0x18dae0a5115af00cdd03f91cc807d86a24896eec9e7b6797d74b98a861d36dd7235eeebdb7fcdc95d7201ba5846adff74cb9e3ad493853882062510cbe37c0e17c4d2b1adda75fd4c541e27157c0519e473e01ac8b21ca198ecbe864588e2275f512d17c134232b0b9c7ca2ba8b 0 57 0x39300298e48008e00e00238e44008e39000298e3c008e38e00238e34009238c00200e2c00b638a00238e24009238800200e1c00b638600238e14008e38400238e0c00b638200298e0400b638000200dfc008e37e00238df4008e37c002d8dec009237a00248de4008e37800248ddc008037600248dd400aa37400248dcc008037200200dc4008037000200dbc008e0a8002a829c00aa0a6002d8db800b636d00238db000ad36b00248da800b6369002d8da0008e0fd002a8294008e367002a829000b6366002d8d9400aa0a300238d9000aa0a2002 0 0 ∧
    K [18,619,258,424,304,244,14,450] (0 :: 268 :: 628 :: 416 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 2 3 0x87be3774e1e5d062f014d59bc4d81f278f611f8478c908b9f9dfaf47a0fafe7dae1840aa58a7fb59daaa04b55051c589f696ddc95a0e288753d8bff1e047f61a209d38bb29bfb3f46f6c8b78d748f1bc1d8dd2694119fac0041c97fa2a0e039feaf748b5102c2f12c8c2dd9cb 3 11 0xe0a8002a829c00aa0a600238038008e0fd002a829400aa0a4002a828c00aa0a2002981c8008e071002 0 0 ∧
    K [619,258,424,304,244,14,450] (18 :: 628 :: 416 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 2 3 0x1828cb9e5bd0a2efa044615648fbb6c027ead60bf8bcd8e9d08060bdd6add53e66c6895376d504a5994c81ca2325673d78de6045aac7b791ccb7a219dc703504f1cc8bc2ecec428a43ed4daf128f56b3a9ef8e0b719412777d679eb8100d8235593f779196392137334c5daad707b7c9d1 1 5 0x2639600298e5400a6394002981c8008e071002 0 0 ∧
    K [264,258,424,304,244,14,450] (619 :: 416 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 12 13 0x162962f81a1a959e2315642b017cc6e5aeafcaa786fedb8ffeae7f20019497d4f37db7b6252f48c241e75adaf288655f16ebf82b3f3c65a96ea4ca1d79c8c43c8fa2ff91fa259511a2e659a57ac31e8d3682f2ab1d676da0460dae24fb080203ff492b5a482741cec4bf13060697f9cc2573eb0c240b5fcfcde6bfb2a41ba99c4fb39ef4c2af0e837a069a5314327c3b82bf4348bf0e0246ec234879b03696a634a3ac6ad0fdada804c377d783b47c35248e 1 16 0xc800000663a100c3820803063a000c38e7c032639e00c80028032639d00c98e70032639b00c18e68032639900c60024032639800c18e5c031800d00c 0 0 ∧
    K [258,424,304,244,14,450] (264 :: 619 :: 416 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 9 10 0x3f0a5aab59484cea0adb9e6050bdb4ee3d7489c91f82a7a478c554ef71073c2678a1a1b1541bca5ba528c9ce8c9a8e0f507dc74fd4a23d21d1c8e2edce5000bd7e74f56dea92189186511f1a28c9aec4e919430a85b5300c1b151af03e48d0a8b2f437ab6c62aaeb813dac7f9fa41fd1f184a6c4c37f9166390e032dcf4210d92679a588e5e9ad9e758e8b3a5aa54b1a54db733c539ed095b8d3791bfbbea1 1 2 0xe8000005c000001 0 0 ∧
    K [0,487,424,304,244,14,450] (258 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 1 2 0x43d584e4f8c2f3a67118df5594a127da58d4a349423a9c615ad75586a3194a5587bb6a467784a52bea108e6518e61c7c2cf95b4fc43f2943f4a4232bfe797c3969c654dcfb3b53148c232bcab28c2b394610aca5 0 31 0x263be00100ef400663bc00198eec00663ba00198ee400403b800100edc00763b600100ed400403b4001383fc00663b300198ec800663b100198ec000663af00100eb800403ad001983f800663ac00198eac00663aa00198ea400663a800100e9c00763a6001d8e9400763a4001d8e8c00763a2001 0 0 ∧
    K [487,424,304,244,14,450] (0 :: 258 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 3 4 0xc30a24d2053a5f1e33c13496da1870437eb5cb2c393f2c903f2db5e54c70d714f24b3493d70c606f1432c11d30c3c3f34b6c92530c35cb2530812d60c308364104124f2c91470f12f30c4f532c74c924a1d124e3e30655cb2c3f912470c749aecf189f530ccfcd18b3d534b3c4f498c624f54545f2572ce0410410861cb1c31410411cb 3 2 0x983f800ce0ff003 1 0xa6001 ∧
    K [246,424,304,244,14,450] (487 :: 258 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 8 9 0x331c89c42455725339bb93f0b37dd59fb9f230808e5650e681a4f2d68bb3cf9709ae17a473a2b61827f7b1de5c0fa296ab8e5b46ee7b2201aa5e2261172e18149aff6e355d9daa963fba808bc056b367ff5b25eaef661cfc8897646fcb2b7068b864cb9d727ace0499a3341ba869bb9bcba4c1047bed9d2414ae6fbe0d7cf86d7db4dd1fe299115c302a4695a4ed9657f4a1f90eb2aeb0ad0b38614705c7be8dd8e8 3 11 0x1b002d0000005800d0086426c02060f5008183d002060f3008600ac02060f2008183c4020609c008 0 0 ∧
    K [424,304,244,14,450] (246 :: 487 :: 258 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 25 26 0x1565ebd86f7e9fecb2a63ff409fae291bc58921ac0b720a922ca90d90bfd957b6988648f9864220f67fc7557d71f1c6c8bd70d7b0cec2b2c1a96e31de2e9bbcaeceea4c18bbff4b70e8f79028ac063dd2f0393548ab89479b92f4bc4ea1907358d0d6fd13a14dace1418d7426dde9a1f3daf6197f8a7d1ce582c65538d871fa5395d07156abb3db4e6f918399ea4b23f156113ba0211ffd9a50917ef33130975dd87e9b4b4d504922f62107fb98ad6213f36ef798f994d53686564 3 2 0x6c0136066004 0 0) ∧
  (K [440,348,8,304,244,14,450] (424 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 30 31 0x3f5f221b617a91946ddcc19b4c7b71ce60b5c1c07feb2613e29fdfc867334e1a940e1b02962598dbe5f6b99505c251f9f8833fa9bee7abbdf75191ff3bc0b5ae572bb940a9546d2f56d067bfcbc223882cf9242be115f28105ea2c6e7a19d17c204f415452afc73ae71f3df968ac36050a2e7491fd124a266e9ed4e580fd5fb2cb750c28acba49ebd8299e4ccdf0e81aebc70b6f815dfc63a83928604e9ece9094ffc549343ab202f0ca1714f001c93b2bec447c06d8e0d0b1694baea48afec8fb8ba 2 4 0xe8000020e002009982a407883bf01e 2 0xa700900000f ∧
    K [348,8,304,244,14,450] (440 :: 424 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 96 97 0x7d470fafa6b948acc64a8f075627e697287aee5ad7677544217a6272d35924c7b5e73a5b7f23b2e824d3fac14bbf36cdaba06fa3efa068f9d093938e118a4f74ca2135347d8f727c9627c2487633eec4c2d2eb661e9d9d5a817d0d0e3ec57ae5a6b90babf9bc9c768adb6ea8296a3e9913a6f2f02c325b22a824c0ba8a228d40b6d3ace34b585289bd9e110cc86988dc090f363088d3adb17198f42c79ac43b29c8b365083395ac5aee5cc93926e8921b0cc7da95709029edf324adb33e80038ecfef0d596f18eb4d8f522fab0b5cd81d485835c05a939b59fd4e04fbbe567e143eb56d063105d815e81629744bcad99b85a15580ae5df91846333cbe52764cef5dd 2 4 0xe8000050e002015700b805260a9060 2 0x6014000012 ∧
    K [2,8,304,244,14,450] (348 :: 424 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 2 3 0xf60c14db9f09b3b9f109359ccebac16b08a4bd1a977f901a01367b2e47672a46700977f8fdac423a1acc0d7d54768cca8d53ebff7f79717c4cbc2ab978926cc80a8addc9b698bce1c73108a2c13cb30efe9738ad655ac54fc2e48d74a2 1 1 0x8100002 1 1 ∧
    K [8,304,244,14,450] (2 :: 348 :: 424 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 2 3 0x2991381643e0e8478e98d967b0aed81e942c8c442cda766d3c93a16eb5b8f0e0db9dc79860e7001c5c440a0b4b985a4eae6e3ce290077b39e74d8c90d9d21abfba3b38d87d29d41e399eee7830634bd435f700696b7d1375fb26f68cc4b59b519aa708e462 7 1 0x8100002 1 1 ∧
    K [116,304,244,14,450] (8 :: 424 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 13 14 0xc90f3440126a84efac88493f2b4246fdaf927abad7e3d209120bf59315fe12bb3b88db791792a99a5f357ada920258b68d67bca0f2e242577c029bde32a99d579bf5f68bc5a5e408950e627562c2b541ebedd7b6f43558e03f1e3e20ea14273fe6fe34b8f2a0926c384fa537ad8531e5460a7822c30820dc2c7d771ff52a0b489b340e024f0a30b3f63c24f2ff9d3fa626f8ef91c9a7816f16574c423f13f00f45aed0c1b8a8b83257fd4fae9d2329338739a8e59e83d1634ee27fb7c8912d25688b4e313afe24b0dfdba26 1 8 0xccf18012c101001ccf1400f33c400d98f0c03663c200d98f0403663c000d 0 0 ∧
    K [616,304,244,14,450] (116 :: 8 :: 424 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 720 721 0x8e54763cd448d57da7853f7c09e9f7bafa43c72e9aedcc23d61f0b8a2c50d0fce8a51909e3bae9ea1730bdb1984b07457a85f08be9b5451061b53713db8c22d8975251daeeebb015f9adf3d9a7380ea37ee4237f9278fd0f2dcccd1a7f4ef65992e6843ad8bac025749478be09a112542bf65bc8601c7564acae77899d33d0d7c735f4716d639f38174cd303338438c4806fe298f1bd251d39799d35b08924467ba9dd785ca8b08b316252551a35a1066c2c28630e78ac369abc3a959a3a561120e131675c2abca80158bfa50d534ea10a8797e42c40d8339ef5e1eadfb54eb7aee99f2e382ab6b55958abf1043426a404d56353bcbfe39ca5f2d9542eaad78b10f8f58cee9a9c39f2c049a7c8e34e77798741eb4e7cc64c2b13beb052ad24bf949b31dbbb879190e7a22e399786c6ac6920ad443a840f6563afc037b7ee573cc0328381fd8dad3e8e94f2a6d2ff54078a6df854421e77c589942112b1d41a0810c384c0455d27f1293aeaf0001f6fe6f3 0 5 0x1c00001600f1c032c00002b3800007e105f01c 3 0xa902900000c0a802b ∧
    K [334,304,244,14,450] (616 :: 116 :: 8 :: 424 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 40 41 0x4667ba755cecbd09871bd4b507eccbd6ef0e9675fba92936ad94e961005bb945afdfe0247728634c3ce780275c865c9d1f26eabcb62535feb85c4e56d3219cf2b75dda8ada696c2d0ce764653d4ef13090a03b36098d05f4ada187d320563c86e4a04fbe87ede3e5f1b60d20a8762ecf9342252c121ccef8e3fea75f1dd297c867aa253e781a0be92f5f89840b4d825cd5622469649baf8e0adf21cb650dd61762554074e6ba5ba9c89fd94c4c32fa4504236aaaa487ec3b894eca3324fde8f1f670f0c7907907c19cac1be64f8cc2478bb39f23c452482f3bfa1a5e24ee0880c46cf86d89b329c1f 1 3 0x2c000002e8000020e002006 0 0 ∧
    K [304,244,14,450] (334 :: 616 :: 116 :: 8 :: 424 :: 152 :: 464 :: 428 :: 320 :: 176 :: X0) 240 241 0x7921af9857d6387b6964c0f75aae9eb88483fc2e67dfaa514ef8dcbdc2d865d8e120e40ba8accee0141178d4297dbcd68409d78678aa9137a678448231050d3a7c5b23b06e0f5c86e17e64d0c2d860a8849a0464c210b6203b9c3b6ff4a99aa241bedab4f0a9ff9cf1e04daa303ee53be5f26ce2fe7ed54ed11e8f08bd80839c6f9711231d6f86a235020c566a2e4e1e0214d1e883ee4e3d581c96debd218600d1ffb6a7587e0425d8221d51200085cdb1625b91aad3cbfc3d83c4dd2878e196baee50775dae5ff0377e0194e0a8a28ecb7513400b599ea04b98f7da202d0aa7748c218b8ce23a4aab1fbb36a02b00d3667bcc18dfaa7bb424ad7165d05d8002b876bbca6aa0f52ab3dc2ab1819f2c3adc0a8a5341d45ab2d8838da8b341f4aa80d48c7 0 3 0xc000007e0f200286010003 1 0xaa03b ∧
    K [422,430,244,14,450] (304 :: 428 :: 320 :: 176 :: X0) 180 181 0x160c74d5e00c253aaeedcea383e5aa158dbc918e0a85b7f11866f65f1f67aa526f59144fc13cc7cbeeb3e8277c79d242f8b9ef19eb2563e187712f154bede8657257fb964bc49fcc0621471745cde8f4a4a27d05e9c6314261c37846e96bc2926a314ab206e2e4be539eb66a545e3e9ff16d81c37f32bb10cef030e93491889acb276beba89fc99066ed596f69497edcb10f7284087cb33dd7b7d7709db975ba482ed2eb40f796de932c16a21ffdb20434c3deba3fba643b518b67fcc9baa8c34b23f1e16d3b6c360e6bc7466702999f9d892925245fc4b5d5cec385322a71fcefb78c9bde4777e8eb01c9e924b45a32aed576b746934e4b0fd0466ea770e424a8e47aed62eaddb5bd8890f62b001c91da004 1 19 0x320020240006c091c00002468000092400001f6000403a63ca0b4980d42d263c90b4e808c2d3a0340b4e80802d3a0220b4e80cc2d3a0120b4e80582d3a0280b4e80742d380110b4 2 0x410ab00e ∧
    K [360,438,430,244,14,450] (422 :: 304 :: 428 :: 320 :: 176 :: X0) 1000 1001 0x193c0d574c7227c961929ea600febbac1651ce787b01d0554764af5edd2a097dff89a9830c59671931f04d14ffc7a61c2f69402bbb848191b4c85e56604a9251332c97f53fd777ae8843038b6e72bb23ca4a6dda9da33f66b319bb214e75ad3a29297aaace91dd1c459f74ad05f8ba001491825de50b97b7f0de9668e8d6bf8d46166bcf51382a7cc274cf5d7af0709b548be4b138ddd67bf89814b5bd27e7dca809820e512de41e6de56b773f921e6cc0a32eb1afbf5058d72c2d8fb8a363c9ea0698ed31c313e533d25618e048063cd893a0e996ec377f552e1413c0a93f1fbfd698c30c3112e998231a41cbfd3bc2a90818d777d9d7ab7adae0d6d01a5cd3c05efb672e1259b3ae955eabcc7ead076600698ec17116ac6f438d720999c7bbfc018f389722daf17678701ce3f11ba34d442a70496d1d612e33146f86f3b3db9dd9e7269ec6a209e60f5a9114f8d3422fef910facf6f9c2c6a81dcb1ef084901c7c383d8e4ffadce03b524b3390c8730dc097dbcce3f621fefb610f055893884c17db1c5ffe86 2 7 0x320020c6e8000225c0000893800002aa00008990000420c00000a 1 396 ∧
    K [438,430,244,14,450] (360 :: 422 :: 304 :: 428 :: 320 :: 176 :: X0) 60 61 0x45cc1f1e6849368daf9778f3ea0260229aa10cbc6d88021e9748e734bf36587e657d307f5b6b00c1b126c79b6e2b81490a5972e0d348ed8e1547fcd47dee69c1948944540a6721861f03ed7d10c5821a5ef7f602d92c869412ce763f32dff053e1e8319beafb37be3486116e499b7ddfc4f70ee34780792a2f3f87f7a5b9092d29e6a01b3ba5e6509a56290ca0a3f1f300fe75cbece70279efff5a360a894cb4396bd70360d9db5952245b10713d355adf7fa412e2c9ed5f235b4441817c37ed30cf4e673b589b9b754070571314018087872ff0d42f5c67fb7b5940405183baefa4e122682269c0c4d9a87b678615f597fda3c932cec822 0 3 0x2a000005e80000164000014 3 0x1700c00001802f011 ∧
    K [264,430,244,14,450] (438 :: 422 :: 304 :: 428 :: 320 :: 176 :: X0) 2 3 0x1bb555ac1cb763a124f0cd5dd5e0c924a29027a352249d03bb3a8d55021a172595c599bd37275fbcae5c10af3b8229b0cc648e6ac7904fea09df2958f9e2b587d51f1e97ac84cde1a1f363acfb028a317ac2f6ecce10101b3cb15fbc878c48b 2 4 0x10000006000a00260024009800d002 0 0) ∧
  (K [430,244,14,450] (264 :: 438 :: 422 :: 304 :: 428 :: 320 :: 176 :: X0) 10 11 0x460b41dfb2b01df9316e43bb4396dd4a96cb3197be4e11865fa1ac4e70f2bed64a737b6a34f4633702e73827c37e125102ada9f8b652b998bafbba25a297c7f69a31ef6f8b5386b89b636225ed4ff0caa1a430ac46510788f27ac2207617b2fd844b8759b7489ad0455148d6d1684fc2e221b23a4a9e520f98ce544930cf9a26dceca2eb703c1caa775a82e0311742f9cc56a12fe1cecbe99b3c6 1 1 0x24000003 0 0 ∧
    K [602,244,14,450] (430 :: 304 :: 428 :: 320 :: 176 :: X0) 17 18 0x1fe9a7868660e3baa34368446569db8410618d43802e3cda1fb1b1c73cedc2b98a78f6d7af1d9ff0e050314bbdeef84fdf6edc32d4ea6f47767ac7378be91cbbb2cf3ba3eac1a792a71512726328cfbffdf95e53cbf62762f3acb422b766e221d6226b11c62116e9de6ece9caf9ccc69102a484392c5e51d18d62671c740d5b4ce2d2ec588e6295d2731ddcaafa1b5f7a9bf286523ca1d6dad429070c529fa441551577fde66c35dbe115f1c7b963 1 6 0x38f40044e3cf01138f38044e3cd01138f30044e3cb011 4 0xad0050060050000040ac008 ∧
    K [157,244,14,450] (602 :: 430 :: 304 :: 428 :: 320 :: 176 :: X0) 7 8 0x7250899902bcaa2568922f3e0a121073c8b771ffc7f4f1c6171e0d3af027f3952ebd7b34ebc5bc4c0df8c241c3b0febcf971e45d9a3488b8c48b8a222e54b8f146c90f2e7c3b5642825f7a8cc81525c39d1ebd9b42e66388febe8e391e8f8f3e2b54f222ed05063d91c1649211147c6940e669c746955bd0a447ba0e842821e3cb8902080820e1c10f3a44104 1 2 0xd840c0078102001 0 0 ∧
    K [10,244,14,450] (157 :: 602 :: 430 :: 304 :: 428 :: 320 :: 176 :: X0) 240 241 0x88c66595cffa54d338aca75e0ccd96345f3cdebecf55a6d62b0c6430b7bae6ca6572faab31688c8ffcc36694661c2edee1873cbb62835fe281855cbeb37e7f43ae482c94870bd67e4651e876c21302fa5d2d58569019132a51f6671ab087eb32b7c3217536e5216583b361567ffa378a071b624e4c8273cb3042c2951aeae9dfdc14104882349caf6ab2db4833e1809bf1843e9d4954da773899233a99174feb8deb9614e6b68c22f913b77627b222e5a7f03145576af974b27ede2f3e1183db78d2287cd8d0daf605c04146a90a6b856e2b4fb9072110ebe1099e5eb0d5953e09f4c9e01dd31d3b5118d33231e4e89192b7401e211a9ba393de05b10882064c18a43cbf451c954d3b62e0e2a4aed9d7834c90bb0d9e89ec1b3f33c2575af8bf9 1 5 0x1c02e00d4403c01ba00002ee81a4141800100d 4 0xae00601700d00601a000036 ∧
    K [422,244,14,450] (10 :: 157 :: 602 :: 430 :: 304 :: 428 :: 320 :: 176 :: X0) 36 37 0x1226d98a2d8bcc947fdc91601d0f3d01a09ec578083fef227ee2e4256ba01822835bf5d8701bb5ea7e508cc72e0ab70650f5db49f91bf3807d3a46a4385665c97a0c623da6315835a372bd1f77417545916ea4e60b351163b7d8f4cf69f0419cef5517081db59bbf49ca43ac65a2edd87d6fb8f74259001fb40f5b27669fbc311922c61cf6cfc793baf94b43f1c6fcdbd9b922df2b9453fa86e37fa79ea69ced76b5fccd29626ade8e8d2ac4f82506699fade4c75b4ad2701aa376bdf9b3aa89d8473911765803d16986cc7b2e734a54f409dc622d9bf3b2d68b8046c6 0 13 0x1c0000043000000a6035024e808c093a034024e8080093a022024e80cc093a012024e8058093a028024e80740938011024 1 1 ∧
    K [247,244,14,450] (422 :: 10 :: 157 :: 602 :: 430 :: 304 :: 428 :: 320 :: 176 :: X0) 25 26 0x3510357a64fcfb71ccb2786a9fd6b69aff61e53eafeacba057c495c6da8d1cdaed7b1779cff3815d977280374c644fdbff8163a05aa59782e5b79732e812ac79db03bc299ec9f51c89076aae0ce60c6b9b3ebd6709f783154d77ca996c6be619aaab16f74117c9e5505878dabdc95f32c708fb24d024357a638459e0b0cffd0a90d0402258a33edc38157bd883e5f894142695a72c86c352e3198b37bca9b2c444852e2d245f797cf9230f7eb3a35830dce1c56525334f0ce62a20cff005dc9892702af1cacf75c3a6a46abdfcb0fbf 0 4 0x50f48005c000001d840c00ae3d1001 0 0 ∧
    K [244,14,450] (247 :: 422 :: 10 :: 157 :: 602 :: 430 :: 304 :: 428 :: 320 :: 176 :: X0) 27 28 0x1646dddc9e50d82cea9d51f60c442a08571f34dac40ad53f88ca85d49ec2419e914446fcc2846bddf68b46c8e5dc9ad48e4076ccd4dd5f5d80b0b8b1dc6917d8abe1d64fb488415fd307894f311761a1df2724a8aa58d6210832f0047aa74df84ad27073fdce8c166bdef76981684f2b685ba11d672dc1fce569223a5419a7fab79f3c1f93e495a389055a1b5d75355333e482a98d022f1c10d10b4ddc2f780bbb10eb9e7cb0f6c035b1496e0bf0e92869e25f7a3bee346ac71f2548ef08816753c859a343 0 2 0xe800000cc002001 0 0 ∧
    K [248,18,14,450] (244 :: 428 :: 320 :: 176 :: X0) 480 481 0x2aff39e0478515ac2160ab06cc1bd7278f9c1962db33db235580cb6f59799ccf876b42122020042b41310eebbf9e8fa1eb247e2ec87035017c162167dcf3358d80b3d485f07fb662dfd729ef2653daf7ad25f0bedb3454d7f4ee190c49dc6792314b860e01bf96e907c1ee8a0decee44cec4b0e56df440a9ed67a3381819c60a486c2f48ca8911881f0b9772936d1011f969a75e176532b60577e89d0fe402bbf404d6922d64cda3db8aa61ea04c60f7fb8e22162a2549182efcc7ebc704fa97bbf667c346aec054b052f903715d5213964aa5730a867389cb8af9937e376bd6b7e9ae916a21f3564f9f1397fb21b39c0246375b5b4033d1e41458b52ef208c4036f787bd364ee643fb2bd1ecdd29fc59f010a10121bd52f5153df836c38004bed328944bcc05fd864e0147f57038037fec3818dfeda22cb644d5 2 4 0x10000029200000fc00040178000005 4 0x21910070250060050001d1 ∧
    K [250,422,20,18,14,450] (248 :: 244 :: 428 :: 320 :: 176 :: X0) 2000 2001 0x7cf81610f929211be755c1251c8d66be950337dc5831e98ce747a7a4a66e91f5c03f0d021c0d15324fcf082edf304e48aee28ff2304cff886b3936404407a51e925988883e304ab27083852288910333ee7f7dc7dbfead3727ebfabc5815bad3bec89f930e6a712301a9db3957355f8d89b0da585c89a7a86096f7aca2b9b8ff572b192de97ddf3e1e77dc0251608598aab6317d63e088632739a26ec90c077fe70a9a49840e4762967e898d07d66f5fd805e760def5f68d51f7bd89702fabb4ebdff2a8d69e1c91407876e3a4670650d59ea51ae7c288f0ed13f1d78e0255a9364760090d44ef0a13185d8c96a4e57e26fb3d0ad4f0b60e8f7cd7fa8489a71293f82f391bc2f455a384b6659b6fc53717bcb019b65ce39224b9a7da44291ff719c384f9656023e53e952c5d9a316c97cd6d75930407e296568433729203e7217b4cdab59591cc101c02dd130aba84ed98190be221aff17cdb4604f41bbbb276b5db5544e6611378c1da34502f96645f1f1ae834c2b98b519a910e062d0cba8835cbfd8a388ec3811 1 25 0x3a00004d0006c03dc0000d5c8f5c387801001e2403c075a0000e4e000403ea0000633000038660357d0e808df43a0347d0e8081f43a0227d0e80cdf43a0127d0b0f59f4263d57d0b0f51f43a0167d0e80a1f43a01d7d0e0045f4013d37d0 4 0xb16fb0b00040af0a201a00f ∧
    K [443,28,422,20,18,14,450] (250 :: 248 :: 244 :: 428 :: 320 :: 176 :: X0) 2 3 0xcb1b3c750b01a4317067d07372687138b3ab848572cb2ae38865a218a049b1f732e8050fe09e9ae191b95e2215c39a125072c6a2301844f3ce3f247cae3e3f3eb2c0617ec7c7f29fa97f0a436d8a8b90b6e17ee69735f7e9f833124aefb3d2ca48a4aee1 0 17 0x2f0aa001980d400ba023002e80d000b43db002d041000ba020002e808800ba033002e804800a63da002d0f6400b43d8002e805800ba028002e807400b8011002 0 0 ∧
    K [28,422,20,18,14,450] (443 :: 250 :: 248 :: 244 :: 428 :: 320 :: 176 :: X0) 1000 1001 0x1a67f048e99949f6c764d9344d175bfa5ab099aa1cfa7c85f14cfe70f02e18bd13008e14e895e32a864f3d31db07963aa770ba57bd07685a2b336fbe25816b787bbf6c973b14e1dbbc0f014570359c1b453788f864967e118c525e1a704e31389b598f678d1ced73adfc8c9ad511e2be4b76f1f76bee907bb2c123ee43ba9b3de2039cc2137d98be5873c03b2a33416b6282f697e82c967f0002f86de4db1e2a4367160fb1a33df30cab3392cb5a8303e2b627b301718e73c137eac3272e674b7141817297d2f481dcdce83ae744a4d52260b3bbc8bb947ab61e9ac36caf0ef621e3f755bc56832a06a258ea80f9d95af3a52dc09a74c2f7ed9a68dcf09c1df4fa4749748e041bfa14dd7b6f44fa4de90c1ec0fd821c5cef47262e768ce41720ebbdda2e96f2d80f305e2b77e3c28c4426788d35ae9cad6bebe52442cfb15b0f76a885d2bae795d60993ee772bafa14bb61fe975558291273df69467683359d49fa067c9ec24cbcc18e999149bf486e32ff4eeb2ae9782383b60d3ea9bf9529f07825c1 0 16 0x7000012720100047004c011a000051a800001260353e8e808cfa3a0343e8e8080fa3a0223e8e80ccfa3a0123e8e8058fa3a0283e8e8074fa380113e8 4 0xb200400237000302b000005 ∧
    K [422,20,18,14,450] (28 :: 250 :: 248 :: 244 :: 428 :: 320 :: 176 :: X0) 240 241 0x3403083bf3899fa1cd2b417e005680ae391dc8cd975995f86d671a7fe559039836f66d9956825083111b482e1371c196e5dd930626ecb37bda603f05d96eec10c5fafbe12a810a3f09c4ac0613b84363d23017e859514085823652141dd3ca84d4da81543c49c726a293044788f5b455dd54424d5a96d19f01aa4d3fe2c9c5a4c4ac8a9d8fa2f545678f67fd9563cf296d13ff2e1fe87f49bf7eff61e5cb67433bd8d65d53a0f9f5f409356f4107b6f769fc65246afefab17f80d9feca1260ffffddce8ab7c7b09ebc8fb693311d8dd74407c88aaf53abeb5f41a8263de518752ffcb1b4dbfd88ff1ec7457ec95f57c98a9d1eee0b9de9d7e8f0633c8ededa9bb446ff5ab83a470777976d4f5af281360a5bfd2c0acdc2171bc466d11b8a2a3008c2c71cf8d24ffd2059d7102821659c4c82eb688ac131eee 1 13 0x360680043000001260350f0e808c3c3a0340f0e80803c3a0220f0e80cc3c3a0120f0e80583c3a0280f0e80743c380110f0 1 8377) ∧
  (K [22,20,18,14,450] (422 :: 248 :: 244 :: 428 :: 320 :: 176 :: X0) 1000 1001 0x1a01032ee9e1b50714bce87478bf7b32893027b29f35ce618853bc2bb56107f95d0341f7cd572551b9035dc8735634d41214ab0e7d7e84975cde7fad47c6fe0ba7134cc3f8e9f087bccbfdb16b454dd3d8ddda6b4af35643a1ca246b9f61d4935bd9034f4a0e339ac57ab0452b0bad2b4c1a39e3f99074c0202a0018b2694c3b271461dd91f431f686ea68da244f6994f7e5c2f5dc888d51cf98787ff3f0dee066826b7a43229107b86708b0e9ed5e0787576bb8dab7cf7bbf71f71ddcd02d41caa063578239ff8c722ed955e6c87c350a1131e225fe675bd9db132a94ee4dbe7835b54214a3cd841852634468056260a1674ce6c1ff8086d15bf4a7236e0b1ff6740c4dd60aa6af1bf0fbb83ca85b2703a14f1140090351c0bb97cd2c4ecb722de84690fe34087451189d1e3b8548d8a8fe05007eb7711bd81c33b6b1d534f9d47ecc0ec9487190ec3c03a7ad2f532c634bbdbb343acc7c21a20eae04edda71f2c5875a52ae7c129f5c0333f5cc244b0a685c12eaff4 1 4 0xd80c0097a000101a80041a4c002026 3 0x233c00302500e01e ∧
    K [20,18,14,450] (22 :: 422 :: 248 :: 244 :: 428 :: 320 :: 176 :: X0) 6 7 0xcfff286becb53fe0ed6cccae44c7576f2add072ce7e83e7b107a29916777970a9233f19b8f92cc30d81fcfee8b405f260d1fd6759c4a5c59319e22728520a37ffd4276b5179780ca350683929e6ea842edb2d6b5f58811c9af9d5d0c54e902f4bee24e6b8156d2b249f3ba51c9a6c4 2 1 0x4073001 2 0x2004036001 ∧
    K [25,18,14,450] (20 :: 248 :: 244 :: 428 :: 320 :: 176 :: X0) 18 19 0x2104175cb349f3c043eb8645c4ca4afcf55cf0db27736ef71a7b9a4f11a784f671de9d98cc919e7d7f1ddac9a943e04076626446c3d763579cef137ed1fcb7561f2275c86ddde6af6ddffb0cd16981dcc9bc8a4e98362e330b472f7198f9a823500250f94b6de067978fc273f12420e2256b80bdefcfca8872f1bbf51e7a64c3664615d0e6429e4002d67457d92010fea6e29c0b0e5f65b6c5207dd272812a994814c7905a3800c0bb9f41feaa027e5dab8c7ecdb85b4f2e81a3e97 0 3 0x190530045c14801313dc012 3 0x70070b40040b3008 ∧
    K [18,14,450] (25 :: 20 :: 248 :: 244 :: 428 :: 320 :: 176 :: X0) 144 145 0x834e8f39feefb67743902aee811c84b8b44c453e45097d660e9cdf6310b889f598d1d4d73c0e07bc08a9ecfccfd37c0dff959a43ce09a66ca9c5f0bc66c7a96f9076231876e1a9df68499183fce3606f0d0459d841dc63d024ae1cc7ce7150883b75d13fad706d8ccc0998f18754120de1eea4f50df088d42fc1ea63518af3ecffb1860f3b140a35626ea52e6018f6a53735359d23d8ad043e0fe2be00a95448a1878be7e043089e64cfb3cccdde62251892b09c1f542c5224e0aa3571378ce08252e2f15473522f7f28cb28c8ede7b7d64f6a7e652b5801a964ab3215c7aee3860296edffc0772892 2 2 0xf402c00af0aa004 6 0x3300100709000a04a038022037020036002 ∧
    K [2,8,160,10,14,450] (18 :: 244 :: 428 :: 320 :: 176 :: X0) 19 20 0x133542e04df6a0be7f9635d9b5fa1d17d7564acf2bd35a1325dff3d17738abb8f0cf8b0615cb2023796b04d68526459424533de6b466cc88713c681018ec28dd4ef00c9a0df0e410f4fc59bf8311461368a31643e8a1f591a97cf7617da8fa315fd31edf0a7241138232e6833b9f0ceed4bd689cd7efb9ae011f188b4abccb65b4ca4be5f30f190e15e14295463e37b1007251fb2aa8a553a3e6a82b4f1350ad8a1db395a843e583a141a04b5402957d10ae330d30d3 1 1 0x223dd013 4 0x300e0000020b60020b5002 ∧
    K [8,160,10,14,450] (2 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 6 7 0x5a622cc09eef04ae09065f6a815fe8663e231389fb2588ed7cb6c924dffa68269dca2689a13a49e7aa758f368e529b43cc57821523541d75d2a15e703c625336d7b9cfa3a89f5b6ae42123e1bcbde0c025c8ad4c5f820d1e6f43e809fc35f006fb33abba2518d81a0eaca573b8329f0cfb8035543e7053c48eb8d4df17ff67c9f4 4 0 0 2 0x3004000001 ∧
    K [160,10,14,450] (8 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 21 22 0xdeb44fda2486b0a6af03c027e562eec5012a89ff6dc6662b984b89b61c5c906f99c892e341ecadfa388b285f8e495db5c49b8603e15c1bede29187795b1326514f807800cafac2f395bf2f8edbba2bbc9c19a5ee21ac61b2d340eddece160c2db7afd2d8b123580a2a2dc147266fa8113fb9798ad5addf3888f418c3eaf6f6a1936360c269a116f08fa150b7fdae6934e8d7baafd91ee50bd673c79292554682d107fd9bd1118f75297b8133d9eb 1 0 0 4 0xb700200a005003008000004 ∧
    K [5,10,14,450] (160 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 4000 4001 0x1559a03aeb11a62fd434714ea126de9f6425a5900ae1560318891f57467ef637528916a056530da245e1e4b6d4c88bb70e4c9903ac298e3a609691a4956aaaa0d22a511423e0f9f07ba15990bac78ff31e6241f70da279526b52f021c93f5d10eb0e0576edc19bed361082830876bd2015a23681625d5a8241ff35e79a86b7c22194908b74850b9ed68a795cd09fc6c2604db759d656d7bb202bb8f32ec648c5692245bdb013a2274f4ed68df44ab4bc939e232cbf0c8c7b122246913244db11782db162fd185d24c876af0c93d5cc2b6f3782366e7818fa329a147dc52da2139bf44de37632992c4007c961bb0e90df05ed8cca685da33d4836a4512ca2c6922a213512add97ac51cb0e34dd021145a57c4131ba2d4ec877a3d1c0f5bba1d7eebb32bf08b9f4e12d67aff184076c9191777e53ce30eb25ec29151e9fb31239275aea7fff3f692ea133163409806d24fa9993bcb5a26b3a6eb6aae279f01770c90c87908890fe8e926d8b955b0eafcc7f52cffc493b49b098120c97937e8deda7b62700266a3acb7b0d7e548de5ea50170d47f93485c5d56be827d70865f77cde3d93597483b38dda30521cc4652f6aaf02ece770cbf2680f330d7dd07abbe 1 1 0x1c3de164 5 0xa2930370240b90470b8024000024 ∧
    K [422,10,14,450] (5 :: 160 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 240 241 0x884b1e7947ff0e0698e9cc888b20f0cf61fa4abe11455b11855b079ae953a92257bacd7ce3d8309bca9eedb6523a255dfd805f90ebde49a25a20fd1f87e736eeaafaa02d0db6f596f6877925828b155a5d7ff005c90ab2b2e34508b34e44cf563b48f323d4314d4afa0708e79b208b5e8cbc2867f6e0ad54b78b700b47bdb6011caff92ce250d303eaa5d5159bd25775949be070d0aaf8472d5b5187472ec5ccf05b8bbd68ac7fc913cf9db9d2aaea3e64052eeb6aa44c876fea30c3f6e4d04e3da0d447fd5c45c0b972e593b6cc5da1f7a47c414f4f5d3417348a4c226dedf15820501660b9654717ff7fa7b4760629be2349a1769b797fac104f7d4f879daad066101b4b87f82b20c6d2484108f4dd083e88ec9c16f30000805958a4db54f59f1bac68faae9cf08a96e4bfd161fb32ea699f8d6aadd3960b2ea9d881b147e7e44b19ee6bfb45ee2baf30b281e39ce310f35a8dbc22a470e24dae655fd19a7b2c0006ad21 1 13 0x260350f0e808c3c3a0340f0e80803c3a0220f0e80cc3c3a0120f098f803c263df0f0e80583c3a0280f0e80743c380110f0 1 66 ∧
    K [16,10,14,450] (422 :: 5 :: 160 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 2000 2001 0x4a84b4582f51f573b29f74c8a91695f3003e497491b309b78c3c0488c7cb7c0574ad341307516ba23d0308b5a63f00ab0975fb73330e968829d98f90cb075a9654d57fbb5930f8cfa0c5be979536aa3bf012148b5d06f93ab9db2bbfb8bad889263b35b7d568edd85a24063cdafdd0a4f0b9fa9147663e0f1d63a19ba9025c3e0cad3c1cd3e064c4171534fd666ee786469bfd1ebeceb325e0cdee0aa3ac7235ee80cda40c3f656d074e0c364da7808f3a3100af9338a0d52b9bb2f2cdb3231678f5426c30d5ab14b2182e25f5008058a8210b5cc270b40506a5e97d8f8383e6b9bb98af4d35cfb79bf904e4ab37f86a27a4f34256cea342459c19a410ecce0e187915ed90521fa51d470f9450a94936b99ea039e8fc554c01faaeb26a1e853062c2c20bf96ae0ed32f0985d7f7d5b0684e397f738f4f1988dbf1f4bacfdb427dc0868d65e3c29221a736eef71ae0a4bdeec6599e51986c8c79306dd011bda58cda14c6a575c470571353250e8c98c13f1a38afb7f2209c4ff917e7e3f284bc5dd8d0878e1b863e78d2a9a5a7e811b120ff21c3005147435986eea1a6b845b6ae68422af7636b0649ee73f45f92c898bd6b353ac2f 0 3 0x30070208403c081c007060 6 0x220100713b00318f00d0400002940ba040 ∧
    K [236,10,14,450] (16 :: 422 :: 5 :: 160 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 14 15 0x3d11edc761bfd39cc4ad71846a0f36b80123ba6670470cd56c65845d44afe4d0594173e807db41f4d5cea662692c93bdb3e1f5e9606084199878441238a276b1264b8d4ba29034167aeb33c64615d5ec88fb8516397189b284aaeff6ce8ef7fbcebeaab46685cbf18b355033c37b52823e91f633a04a1976b623eb31ba0f11a1629c78329bccd4c1a4117d219c22f9c9143e7e3b5102ddd0c105fbfb8e85d9cc212ec177590a0a22bf52fc47d3feecc7c3500a370ec2f6d862900975b4c61 1 3 0xe3e300e68f88039a3e100e 0 0 ∧
    K [10,14,450] (236 :: 16 :: 422 :: 5 :: 160 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 36 37 0x5a88f245c8245ac18b928c7d21334f6de02161692ac1781da97938a63c2c0b086360e158639976acf71d3430643f69bc060aef7fa51d87582708c27aab511f4fb1f8d2100411c89e433aa182c93abc395d701f64051eb500a1e971bf02e0c87edee772e59af457b9b732d25f730a5043cdcde01d1aafd013e9be33902d29abd85c478f220a52d0be39aba9f1aa34fbbd9021c1964f81be7b28114aa1fb3d35acb73bb33f3946cc5361318ec9524dfa919fb34f8cedff330e242ae7e4126aa3d55ea832c83049be77844874983563cc6b9f005f3 2 0 0 3 0x200e00300700000e) ∧
  (K [619,14,450] (10 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 96 97 0xbf74a917fd036e1bed9a9d2665241c98654a54df6625c6b09ef60e4d01d31f976f90045e9e548490b256b6364774f5e0bf66f7a5afd1ef5dca9b70cc5f89f6831c99efa32d4444d0192dedd55006e505f6ba07c01fbdc4bc101294f12f64cadc7e8e72471ba932453b3d371c45b4b9b2a47870984e4fa1ea540f7b4fb666aaa3cda53dd216ac1afa026dc1a600d18738d83299d74e6741d542786740447dc3f04ab1bf8b29d11294b2cc4a61253158d657b270ebb4e34c763707db93c92e7b9d26dffeff03fb07612547eabbd5fea69e5e2b6abdd9e2f3211e1945f 1 4 0xbc2a800970510063815001a6105006 6 0xbe0060310020340580bd0060bc02c0bb002 ∧
    K [160,14,450] (619 :: 10 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 4 5 0x21a257b380ee5bc2cd49c87eed12a2bea736d489602d94818463207b228ee976a26e9ac64427b608904869ee06f7bcda9f81e6f272a5738bfee0bd44ce26caaf62a6d4ca2a172a99840b1d28bf1e829d21c83baaa449bb1eb9e668ba0b158eee82ed8cb71eb90e8e55c9fd9778371df25e06d259 1 0 0 0 0 ∧
    K [14,450] (160 :: 619 :: 10 :: 18 :: 244 :: 428 :: 320 :: 176 :: X0) 360 361 0x661f6e5c35c3673b20049b10d6382a4de8dffd91fbf2e024e4a7dc8c2958cf066baba6d0c9c822839172c50ff6f72b4da905f90c7d160abdde1945f8c3306bf8df3d5026d22d90ae1dd3083f2339a919e828413a1001554a7ff6c01a9dfd026bbe8ba761374010bf7f7ae659d0acf717f1c8f0171f0f97e00393e9f6b2d084aa74625453ce791c98941c79730b379aec62bcc3c2857cd08b0d976da86dee628c5cbabec3f23e47fe2acb8caa5c0e01b217ca7036bae0afce0ce439bb44e49950f96d9940f810da80039415fc702bb0b6130b2cbc4f16dde7be38419f2a799c86d57bb54c55be2165c6914cd3b69afbfce4285f1b83ebd0d80a10b8c71c483ceb1397a79ed9e83d998c9adc73a34143a77af03ef56dbf95fad514709ea764b95e2f860eff226656da83563439b66a001cadd4017188771 1 0 0 3 0x205a00700900304e ∧
    K [441,475,450] (14 :: 176 :: X0) 120 121 0x8a8fd814ce2c5cfad1915f0421603bebb8706ca3da249f544101b8ff5449e0b5ce89f4334fa87cb9a9cec782dcc50c82dd0c5bc8438f6e0f1692001b0561421decf8e8e191d9d2c956077d6683532f0e3781d92725733da5983473d66d7334a36296fc00343c0c432dc3a6b05db0542959fd3e9a78c7fe3e893c5d60053a9f5c3f885ba711bd5ffb447acea24be95d259bfdf062c2b5f4d69b3bc96cdbb5731fea2c39e0a0af8dbc107fde24b3ec8be6f29cf268b1fb934f0b4ebc129218e4d21c26deb5ba59f5d187952d924511bba17135ad5ba6e75ee2e701f6fd5a5371ef1b24ece956d5b43816 0 7 0x150360054c030017d000002bc0a41e2f01a078bc0641e2d018078 5 0x10780c10550c001d0bf00603900d ∧
    K [279,161,429,475,450] (441 :: 14 :: 176 :: X0) 13 14 0x78693a8e28e2e5f89962412d40307779b0b5a64fa1459487e033fd1b5f3211862caaa72cc4fdafba9a86008930ec6f7ce0f0b7864d37e9cfb26a9f58a20e4220a1d1d67b062651fd05a6a7c20959cf9979422af568482a4b0e24f3fa895ede9ab4c6c991da021fde0eeaa2dbaa6d31ecdcf6cd15cf6dc9329dfa55f8b3c550f54214b1368ec48cfa7e078e9f189e0173dc2c232d480a87cc9b952c2a3a388e2d08e0dfa1365270e8ade8015348abdee6beb2fb42b0297e29cde792 0 4 0x5c00002630150025c0b00097013002 0 0 ∧
    K [161,429,475,450] (279 :: 441 :: 14 :: 176 :: X0) 96 97 0x367892f887cf2ec4ab5ae5429c90c0ad7692cfb500855f9f849e8db6faf9e42510ead64fb4b0d4ba0c7416751f64d01e378b9e2d98ea34ece5510e9b358f2975d16debf0803c2e4a1a63c0e132aa629a579ec1ad694094f74379706cf3f6894126679fe09a2d7931eb99b4bd53c0de3ffdac146b1f1e62b4d4609da80d7d5cb0a40623a8b3cfb80e157c7c1d61fb5e3f13c678a13c6f067ea32c4d160496d999a43d368bc0e5d9abd7bdfa52be1efbddf5ad91fa8be4269546072693144dffd7e37146b91dfd04569fb4a97c26a02e7887c9a08fd581fb1fd4712d1dff827c2a67a220c0bd262034c29e6c14fccee3c262785dbf4e8107dacd26e8d4bbb097395b26fd1ccd6ce354c40907feb2328bc42ffc63fca4eb7264b98b 0 2 0xc0040151001006 2 0xc204203a057 ∧
    K [261,377,429,475,450] (161 :: 441 :: 14 :: 176 :: X0) 2 3 0x18053976444eedd1eaca9725e98da2a788e70657ea1a333fb42aca0fd247973d7a418733985319e51d12f7bbb4dc24b12d1bfa5b1cf18a87ed4887a163ff59a15bfe877cb19147b4d3b63350cd1c55c54bb542a77aed1478c9be33fb624c618 1 29 0x231090025442000a310600238fe000a73f70025442400953f60028c41c008d3f500234fd000a73f300240fc800913f10028cfc000953ef0029cfb800a73ed0028c42000a33ec00280fac00a33ea00248fa400a33e80028cf9c00923e60028cf9400a33e40025441c0095106002 0 0 ∧
    K [433,377,429,475,450] (261 :: 161 :: 441 :: 14 :: 176 :: X0) 1 2 0x21184233c3e13d46d59ca6f8c2927f231c3e0fa429cad2109c29ca4333cc273a7e3a9c250ac633abf13a66319ceefad65a8f2938c710a49fca4e78b45fc84e31f46739daaff5a7c7be339ce738c65 1 27 0x344100016d03c007340e00131034006540c0019502c00600410018102800554090018502000670370015501c00474060019d01400564040011900c0073074001c9008006f40100159000006f3ff0019cff8006f3fd001bcff000673fb0019cfe8005b3f9001 0 0 ∧
    K [377,429,475,450] (433 :: 261 :: 161 :: 441 :: 14 :: 176 :: X0) 22 23 0x684b6a46c7943a62e1e299ec155ab995b7676b51e2ad85233c7377ce012e5a15401fe47e82ee52f9876caca9e6628a55b7fb7941867bafce4325141168ec4dbd1379961e8441395456972aec4554410afecd3cd3b9abedffc140a0a7594265a28369e5c7249721ac13aa0af1891239420923dff5f9a7711ac36b806c06ae3ba4233d25229656af9d34bfdd12a1aa8582201ba850d65903522e274e004bb7513ddfd52c14900f369dadc1acc2b27ed70ff8fe9dab5329bcd45e8bc17ed2c473a1b 0 2 0xf4000009300c002 0 0 ∧
    K [3,197,429,475,450] (377 :: 161 :: 441 :: 14 :: 176 :: X0) 18 19 0xb8b1478b81bb6afad484ef205854684bdbf50482dd739da97b1939531c79946d8be33740be2af676fcb54663c72e58efe34d6f4addee0e682d22859ba0acbe4699e43bf84f1b62117e976d80547ed5c35f0d9ebdffed6a61f07e2d376c0e11dcdc75769deeec3852e9edfddab72c19588de1953618b12e474e3dd8f0182d638dba314bf24001a309144bb070eb90027441f5e7d1f7498b0bf57007c3d216398873d0cdef9f6a1b7954a523a76fedf67fecffec333877b85f4a89f36cc51f93557a9e65d7d81 0 3 0x300100204000011141100e 0 0 ∧
    K [197,429,475,450] (3 :: 377 :: 161 :: 441 :: 14 :: 176 :: X0) 22 23 0x551e42251ec4b3009e4e2a6e34e794d297db2d4c83b44f70d119d2f6fa272a26fbd325b27fe9cee8ff58759298591999dd88ec2eeb40cff56d5f69b37c8cc1225990ebfdaa72b2061f0eb5c7c8a1b18ea9f561c85ddaf97be942d91023de27821fa0b5eab0d2455f2e18deb86adf1371b48883804d4de765a7a624d0bec14111d4558d4d65a94116673e279172cf0fce30b9b53827a7f4f22ef882cbeb17d261857145d64821899cc45fa582843ccd505e5bd9927331dff71a7316fba12d031fe14db7908422c466961330daaa077df061282ace583ce8e9e87d6a6b071c64868 0 5 0x37000001b403800750000015c0000049000001 1 0xc3001 ∧
    K [447,429,475,450] (197 :: 377 :: 161 :: 441 :: 14 :: 176 :: X0) 60 61 0x87e0886c63a720dfdc7aaa3b57a878a203eca9e490b6a43b3c5a2379a81fec7d5e3c2299a958df03bb5d4e12fbc9b32a1f90873d58996c4bb45e576300da7057042571ed534ef768b05a68e3bf06e64a0e2837319a6f0799bf7cd1764a6632fa868ae91ee09ca34d404932cf5dd60049c454081bf5aa6780702325fe3e9508b6b2cc17f5b405549f1b56070f1e7e9585efabbe931e479442a1f0906200735a32110a0d6066cc58195e67b6c140ad5ca67448def9d765225b4f628d34f4a71837d2300714b530d039819053eedd42084ab299dae90b2341bc83541bb00fc0bad20a316e43f95bb9e4d7772128465e040f3ffb75945f87b21c98bddfac7ec9a21b43e05fcce5d34a01febeb 0 34 0xcc00401890000085c0000223015002e842c009902a002dd08009900490025c04c00a141f03cd42b80f2341e03cd40740f2341d03c8d0700f2307403c8d06c0f2341a03cd40a00f2341903c850600f2300d03c8d05c0f2341603cd40580f3301103cc82b40f0841503ce82b00f2341403c1c2ac0f3a10a03c0904c0f0241203c 2 0x1c008004002) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g1 : (K [21,429,475,450] (447 :: 197 :: 377 :: 161 :: 441 :: 14 :: 176 :: X0) 10 11 0x465a1a1e4065243f1be3b6f7d30df9fc29a7b198616256ab44f209adc875d0c4467a369b7c690705fae624025eb889d7c3cb562fec7b1ba0ea1ef648ad47fcea215e5c54a41e480200164b5447a8862b31a9607397689d037141b48adee3fb3e157a30828fcd4f8aa3130d144968b7c548a5922b9c26fb91c5a22c13aae84f2d5736d9fe9cd1156af9b5dbd83833e56c922b49b8b45e69a900b33 0 1 0x35000001 1 0xc4006 ∧
    K [603,461,429,475,450] (21 :: 447 :: 197 :: 377 :: 161 :: 441 :: 14 :: 176 :: X0) 36 37 0x41f7269eba2cd82a82725c735f0f985782335121c4d2c48c9cd25a80f3f21fe06e338da3176e250cd62afba6044cbfc42177f1e10f68eaf9661e5b0b5775c0827ff8d3b59009003981dc4cabd18b4c43bd01d7a1ccd6b9ea536fcc43de49086e1ca165485790be862e28fa87de3dae56724f9288aba50e1491314648196d7326ebef43a0cbf7b6baf64f324d79f8481a6b1fb2106a4cf9c53f84b97f859ada9ec02bed125d7c21cbc40202db6ebca3448b87dc806d52c3faafb0aa0825c7925f5c864a04388f941afee6679 0 3 0x190af002c41d40089000002 2 0xc500200b002 ∧
    K [461,429,475,450] (603 :: 21 :: 447 :: 197 :: 377 :: 161 :: 441 :: 14 :: 176 :: X0) 1000 1001 0x193d4366fdd6efdbe3a68eb68ca9e064e786893dfd256193b46b6d7728ee183bb4e50ec152a6414d9965b435f0956458c24e1a7fb7df7ec55a48d13b4988b22187d11d4ebc091a2daa83a7a6004640b8457332ec6501a8fe296c58c040a6e40651acee83482cf22de95274dbe40782276747c0ddc740927b14d1fd9b311c82ac693a5d12cb8e621983568459e2b7c29beaa2fadf994a1562b04461352db20c8f6ef08a80c339b5afac98a6814d596df4bca5582f7feced55eeaf9816512bf2a864bf1859040198f741f78b600d6bd89a52c0d25533c7a06a79cd281a28d37e0aee3f450527bc90017613a60f3c4be23dbf50d7bae057790e0df6ab498c2b1619a8c2e46780f2be513c14123b91e63e35ee80dfafe4a97775a50e6bc3f0c0bfab7bdea2ae76cb9d424829cc1c24568f2a4363fb5fe7e5c45fe5f46df168f2e9b2be3dd73c6c79c074db4dab32fac7163772d8991114d159e8e35d408b1cc9901a95fe42fcb88fb9fa75f0ea3f9aa7a2d99b76afeb94c253cef70d823c48b95970fe98b84a80d53b 0 9 0x190af040dc000083101c00dc41d40cc90000131c0000357000006640a8082700000d 2 0x3a00600b01a ∧
    K [429,475,450] (461 :: 21 :: 447 :: 197 :: 377 :: 161 :: 441 :: 14 :: 176 :: X0) 72 73 0x3a020496b2a6a4b01ee287c02bd02f266b88e5c6719926d7fe64c070f11b9471ea02b6d415397d37677ead683315774c47b36135c4ad686cd5cc80cf4313346aa50d403e06f14f5ed0927b847d1359f4feb9610acf4095da8b79a42cc9b47a5ba7440f0636bcb59643d7ac824772ca63a0afb2578af2427a51965d4fd0792d1e012af622b051901433fab9804a615b084e68d90d51637c5f9aa19a67a6e763054fb67c6f2cd3a21b85eb9a7149fb9b3adc215321695f16c0d51e551ac3493dc960ea9adabb67864ed89a1e25ae81375c974d52f9655921e01b16221a42fcd47aa38fa444bd7b43796639f19b0f722cddf 0 8 0x642bc0137000002c407000af04a001c41d4011902a004bc07c0067000002 0 0 ∧
    K [369,335,363,475,450] (429 :: 441 :: 14 :: 176 :: X0) 360 361 0x6ab8e8d2c55afcbf3d17f66bef075bb89956e4a80d2db4cae7299cbe1141c5944023f1d2f89de7f2f40e7717b34bc3556c6e02b26d0d815b18a299f1071fbb8a83988dfded2cd59531813fdf5fd3b747abb901d45c26a016c7e184aef3cee5d3247040c8a39244587f2384ab1f7899c8f870ae470a2d41ba779b95d16c7bbb6b77beef8f0483d91b8c59121fc722d0788535560efe4ec81af384f90813d1fce1b719fecf6f187e4f4c9178e1986dfc79a9829ba81cd2fb92a77bba5c79363ab6740ef832cec1ae5d277ee798d93bd84b24ed745ec23192d6e8c3ed7f57af60a385f2dec600dc40a235f0d49567f057428963b9a88357d40f81e3cd4d315aaac62c293226d9b162341c72166217e879dda3221f255b713dde6d85b61b324 2 5 0x30010045c0002c910010b60d0885a3a421168 0 0 ∧
    K [293,335,363,475,450] (369 :: 429 :: 441 :: 14 :: 176 :: X0) 480 481 0x262f7188d0288ed5d13df48f944cb23cdd8c7878b48a89577762814dabe2c09cb208505541309f78a4c6c60a2ce4de4f57fd1c955e02cb4e2f7a5bc36aa659cb0a6bcabd289e0a676315c0a7fa7a2c0e25ee1eaef91b6aa9061dc1f4d39f882c2d4061aba374c4974cc0e446d7a28863e159c5c32f781ca628e1f1dd52b3be3b44230f318e574e7a358fdade5b492c557e7f80d901a8937a92f028e6c14571ac6d5ceb74096e1f7cdc257a52dd22d2e06f068b3496d6ae0566efab2be45ec4d95708e849d710b31123de9a272b4b9d4a6003792edce98eec7f9521fe8aa4e172edb1f71040f97875ab00fd8b4e904e586080e2b5a94c51b36814efdaa86cbb1f48aa7e5b69e0554883ea704c5271c9c5d4bdd682120938cdaa6a6106d77f3183f1d1048b82e52a3746dcd7cfee7ec28b5971ee6dbfbf4bcc70e1ad4e6ef48b6dfe1e5e1d504e79ef6a2260b91e772de 0 6 0x40081af50010210c0040ac10000659400419d1001063 5 0x3b09d0c80670040210c706b0c6019 ∧
    K [249,335,363,475,450] (293 :: 369 :: 429 :: 441 :: 14 :: 176 :: X0) 32 33 0x24903d709be853842e244f1453daa15c9da596e709853186f64faf00423398b327c2070cdb9187d1ce4531f101aad4232f8784d225965320ad1778a7db901e529914017e488eedf90e7ca8439127ee4f8e16dcfdcccd89784f60a4cd0a19bae192575db169bd774dbd889b7f2e433b820ce92dff5c3dac4b31301391f370a45523aad787cbf632bef2a2d5c2ea358b9630e3a8693a5d742a5b5c5a462fcf624ba0a7b4d7ef0eeeec6df3b8ebad1e2e7ce4888d1b6e3b075baf39cdb3741e97e53c0fdf14102b93d7eb8545513971359337f4133d9aff955508e421f0a6a506e0fecef4979a09c43522d878 0 3 0x1002001040000435000010 0 0 ∧
    K [173,157,335,363,475,450] (249 :: 293 :: 369 :: 429 :: 441 :: 14 :: 176 :: X0) 144 145 0x27b4a830c14e9cd2bf885b7fb11b4b6d5cb0408a22fe6322f6572c44cafc52aa2425019e1a69dde9126419292c843b356c2b17da9a6da168c502c0e6f49cd76755ceccd227ca0e3b0d50e7721327abd34435ae7882f1172bbb56d562f1e4fce992e2228290dd8577ca98f8dbe96d49b7c5a633a162525cdf684739edde4683f8199e457c014931f3ed51a5f453c254ebfb46c0485bdad19c75b5c67b575d8142e1af6a13ddd0217b6426e1e1d6a1f493187f4fb7247cb679d972060fc46586489f67219894f0e6f93e60299319f5aa86a03f867af8b90bc69481dd2205db4f9e86fb093d450c0773701170f575ca88189124d1c30beadf15f462ff518785531e95b7423a39a32c7d5fb62374bd36ed63c3d1ec33f568939c2c7c67dc65496e0df8a7556e70bbbc06cc8 0 5 0x3001016f4000054100202804000105300c005 5 0x3b0230cc0150cb0120ca01a0c9027 ∧
    K [327,609,157,335,363,475,450] (173 :: 249 :: 293 :: 369 :: 429 :: 441 :: 14 :: 176 :: X0) 6 7 0x16624b9c2f1a402f2b48404c85649c1bf198a90c50554d9baf298ec1614324b57b0eac3a1931dabb3ca78a751fe707ae842180a6cd3104ef66e40608d46dfe67dd0fee31c2536b00b0ee3a2903f16ff3e848effbf6c6c76969f29079d0ef020721abd52eeccbb442dc9714ecab49faf7aa4b9e81c67b3d05783c0dd4848299fb00eea750962f64d83ff1f86a93cb8cef62074a000b8913fdfad74c41be49 0 28 0x550dc008a00f0023017c007d00000104000012a436006a90d401b5434006d50cc01a6432006d41780196080006890c401a30b00061d0c0018942f006890b801b542d0061d0b001b542b006c90a801874290061d0a001b5427006d509801ba425006d509001b5423006 2 0xce0010cd002 ∧
    K [609,157,335,363,475,450] (327 :: 173 :: 249 :: 293 :: 369 :: 429 :: 441 :: 14 :: 176 :: X0) 9 10 0xe4e1f851720cfdda10750b235fd56dacca45740a13274b94bc2a726f4d0786130c65e81b5ba8b5d751e4fab15ef8241b36425adc1705ee1f344cc03b20242b542ed5a77a1786e5cf8f6aef1bad87f058d4534e758092cd48b6b7140a8fe931ef76901c6c7e5ef440646ce45ad68baa6bf5b0d391664aa2729f9045764a80d523032d6fffb3c556846594f8f5a2030560bd3647c2559940761853483274a7110fa92 2 6 0x540d8005300c0020400000630b0009f4434027d10c009 1 0xcf007 ∧
    K [157,335,363,475,450] (609 :: 173 :: 249 :: 293 :: 369 :: 429 :: 441 :: 14 :: 176 :: X0) 24 25 0x6e3b9d7413089905c5e837e2b6ad6740f2642d46a7c30ae31adfdb07dcefe1c22498e269d2f654c2aecc6514e330dab2041e07376226d2299630f300bdb6cb07d2b09b94caeada265fad4c0c26e3ee146ea66444215f18a31155c6ade549917054d3e53e8c178b58447055b5757e811567034213023868267c49d1078bf7e716a6804d9e91bbb1304102359b8c2a7a989acd74eb2ac11b5bc96f3e020f9e948db81c88f07c37d7f10c6c0f403f4609634b64e11bd74a33ea75a3a25386a5bff6f274b09cad344e53047dce7ab68c783b1530a51dc 0 3 0x30010070400800a2055005 1 0xd0005 ∧
    K [609,335,363,475,450] (157 :: 249 :: 293 :: 369 :: 429 :: 441 :: 14 :: 176 :: X0) 10 11 0x3c9821f239b29e498869632665ad40a88694dcef28136b855ad8c4fe9474bc78698b12c91b74f366cbaa6da0657192b0abdd7ad1194d8bbd2bd9d30b83f199fa3250a62c903a8751bfd468fbe67dd916687837583144957b441a0e0e75cec47b4bfac0c96760c0a22aa42edaefa024bd7cea00f3f28a67e3147bf97538d72d4931b8ce212e32e7ea8d771bf52f92d22fa8606091 0 8 0x14070029300c0012803c0295438001f400000630b000af443402bd10c00a 1 0x39004) ∧
  (K [263,335,363,475,450] (609 :: 157 :: 249 :: 293 :: 369 :: 429 :: 441 :: 14 :: 176 :: X0) 14 15 0x15ced6814abd5bb6825fe7476ee1a0ba333e4e8bcf8ab1d3e50201d17fd87eb03fda99f6960edb39e992b7e649647759ae98c76b8f76029702ec08fa5c4a67751ec6eefa97fcc4a0ba7b6696bb50722e273b40e31c44e11c52217819833ddec98417f34fabc031a0f14563a162be052611db62caf63e89704e59c16d3191f0398bcf0ed2c88da4e1191b91b26c18daad14dcc99bc8f74f301f1ac4316434d5559c0b4bc17ada413eb27b835e489cefeada151d003bfe82e12e157a9c0bc7a407eb3f1a952906ae76d54533a4bb8c5 0 8 0x4400800c9000004641b0039743b00e5c2c8039a0b100e5d0e8039743900e 3 0x3d00103c0090d1002 ∧
    K [23,335,363,475,450] (263 :: 609 :: 157 :: 249 :: 293 :: 369 :: 429 :: 441 :: 14 :: 176 :: X0) 11 12 0x186b44a86300aba94b41c1ab0fb0fb2bfb3ba1b47e29e6fbf299040209fd0cc32f98b4a85f2d0682b135a670e1c4ef2996462aa8144e81add1501e6dfa4a4adc90aaa4e7be02f2ac4225952d271928efdac536058da1bd9f7257cbeb92c92c1122a43db1107e0b1f90e3ec6f2cea8953d668b6b4bcca6c817438e66bcf44e632f715ea1d04ccfb05520a46ea9802272b3f40e9fcb7e3e6f29fe50bc32f299982db07d07b21f00140aa3202a4ab2d1cf79dbee7cd90 0 13 0x18007003040080157111003040000091002001bc1a8005711000b5c43c02ef43e00bbc43802d207600bbd0f402d743c00b 0 0 ∧
    K [335,363,475,450] (23 :: 263 :: 609 :: 157 :: 249 :: 293 :: 369 :: 429 :: 441 :: 14 :: 176 :: X0) 14 15 0x45ae1096f850fbb9496335dc18caa2cd989fc0666deac51e83a19fa9d7d3e5f0b5e004d3fcd08f309758bfa9f1aa0f8fed7e1c015fb7e133e49a5e5ee2851c1d378797b3b034998b097f26028a59773982d1dbdcc1e305e9f7c38956b55694ff1a16e436746ee4b8738b1713ddf56e7563751bdd6e643e8803d7b9e1be4d75f43deaf794ededab77b97726dcea6775731bcdebb281adeae4011d26f57b921b6f28d263eae493757999032f8a3e5e6fc9355a029008810b422baafe4fd 0 4 0x4c0300064440001f4000006d43f001 0 0 ∧
    K [395,277,363,475,450] (335 :: 429 :: 441 :: 14 :: 176 :: X0) 48 49 0x52604a199a792672c2d17d9dfbc70a5eb79863a88d559e6750f8f92e92e882444ce8651c5a93159ed4bbff6a96e22af4e5795e9d2372996e3e0bc74c6d874d677ed7b0998a56def1e745cb6a1dc7c74de83073ccb139018523afbfbc15ad418ad2cc74e95c6f97370cb82e99d8df4b9bc81869d740bd38394f300f2daaa97b3290109651edc8b0bc218f3c25079edbe640f0b8cf32b4113a6fe32f721ae6bc15f1410a5e042b478f5f70027102a1d513b04fdb0b0bf750b8dcec5d2bdbf44c512047fbc097dabd8fbe97a33b3d138933f9a80d703861c1cf12b9ad62939898c3912dfff0236644847d904d3215d66261be103764e5e899936ee9679dca3d46a29f7d5a511 0 6 0xd400000fd0b3011dc3bc03b7441011743b800e0027030 0 0 ∧
    K [379,277,363,475,450] (395 :: 335 :: 429 :: 441 :: 14 :: 176 :: X0) 720 721 0x19e925dcb0956278e4b5706ab89c63aa5bfd23dae886fa6c2f00987014b90bc85cb9c7dc96b1b266c50e1011392c23e0e443264ba9ea5ca187834d818ef0792ce0a60a7ba6a2ec7779fd199a7661644cba0e508823fe8c34e01847c89e2de0b32c7fd7bb8b93db80769cb1fee1afd0a918b97396dd02c4db6b0615dbc6e74071c0a45249e090f963d4e56745f61eedaf7d75c5fc437142b2c9bf8f7ef3a7baac677dbfceb89902c66406f8e8f3effa324cfdb6b4dc39c51b4c031d01b11245a069f88c3668a4d4a4e66789780e81159e3a532e8b828273846df70d742bca0d85dcc2179955db0d32fe00d56bdb4f6deb57d374c51fc73282978daa31f3a774b54f8b66433131f08a26928226691bf8348740d54745c4c92ed589d948546472c3358faa6a6add23ebeb9657442706926e6eab0027ca19b4f8c8e1962325869e48f89e0f21a7f08be8d345032b8bf0e94a4e6e1bf8cfbcedaad8517c90f465b2ec72f77562126 0 16 0xcc00453ad00e034d4000035700000d55114086d00003454410081303a2d08009cb4074442d04c0e4b41305b2d01d10cb41307e2d04c0e0b4324422d0 0 0 ∧
    K [277,363,475,450] (379 :: 395 :: 335 :: 429 :: 441 :: 14 :: 176 :: X0) 72 73 0x45aa9716b8a7ce02241949a1d25a890402afa61b6aab45bf164d3f5bb685b0cfa8708912567ee42d11a4b790ad468d2b2b4ebfdf713eaf65615f31fdc6edec68e080a36ef11831411cb6a8400fdb1bd2118f2282d79ba8c6bb648b760c48235dc81995b6b83a5fb9142bcfe145026f209e82f8ddea61bc59d760801d8ea1a32e745fcbe3c22cd5cf95e8ecd8f407e664fc3a89946557dbb1614cd2e46e4ae26d25f88d1847f3aea6b61d7bc9b8a54a1ed68ef876284b082b55ad6f9c30525451b8adcc25b7b2f3bdd702c4f995e70b879bc8c97a2025fe75b5f01fc4575df9dd1896b53596515b938e92dd60cee2d260c5dee06d8affa2d00578451f88db3bb9036c944b9594ee5d3f91eddc68157da2a80052b12c74bcd240286 0 4 0xcc00401b50000065c0000360027048 0 0 ∧
    K [159,395,363,475,450] (277 :: 335 :: 429 :: 441 :: 14 :: 176 :: X0) 60 61 0x160d2aa1cb47b18459fc5ff0d8e81da9a60779c4f87c522af76b3490fc87f135a9829a537f02570538467d166986f740b14399ac0e2eeade3acdd3708cdf26655d6ccb1e665cd0e07819afd1ee9526d22237bbe40d65e161480b520f954bfd863d419d1781d98f9d3df3ae4acef8f840afcfaec8e8d71237af54638b15a820c9969cae89988b807572554904d903fddc305b87cc6f832ad15c5c770157bddaa726feeb75f52188c6ff47d86fe6b325180c148fdc284704a47f0804e8e3ec423d33750ecd10d0699ff647444faeee5d2be7423e92fa13fe618111c678167543bf2d60eb7941df2b92cc187f9ca666f54d8bfe0ec338391122c87678f1142052f18c8e481dbc9070cf099cd1fa8e67b4ac484a68c2608e 0 6 0xd40000137112010f42cc04d300c001040000517446002 0 0 ∧
    K [611,395,363,475,450] (159 :: 277 :: 335 :: 429 :: 441 :: 14 :: 176 :: X0) 9 10 0x120da6ecf085ae65755ef7b8d7010be5f30b37ad34cba3c3d0fb217e3c4b4736fd1150b0ff46b2c85428362b9acfcb3796a5f39f3de36d8ba734d476f6530f1f4808aabc3b97105ae0ae721f55c098bfa0cc6147ce99040fe598c41f6d9a8d67fe76473dae39ee64d677e82138c9bb059e1ef35848bc37cb3a58e3f86f8fc44644c769650169e07ffd9089605f367a78c093f2a9bc4152989a1dd69e0a674baf0e273f51f216b77a117838be1ce2ef97f35cf7e2ebe44f0f7ca0be935 2 2 0xd40000077112001 2 0xd200103e007 ∧
    K [395,363,475,450] (611 :: 159 :: 277 :: 335 :: 429 :: 441 :: 14 :: 176 :: X0) 17 18 0x257a85094c08232fad792d924301dd5ebd6d1d3569e7e1a0165a8e1be327252962b637a7e91c9e2ea8ffb1ed4b7bec17aa3c62a35343f1f45112df02edc95d999a28a80ae1a6a9bc29ae6dcf59382ecd8558a6ece72b0f648fd2a1b9a85f4f34a718831e9444941201c5a834012d525273b02654758da4cef2e789405c9c9eb739aa15a20e11fa51b814cdab0e5d88e791ae4d6d6b60243b98b7c977f31bf7546bdf0c35a0ea2b5a9435151a60804d42fac9b01345ca326d209421a74a4f3c992d3664b9b1c77228 0 1 0x35000002 1 0xd3004 ∧
    K [19,363,475,450] (395 :: 277 :: 335 :: 429 :: 441 :: 14 :: 176 :: X0) 144 145 0x27b4a9b1cc5c19563548822d62dbd99e3200c8fb56eb53bbd824383ca6aa535ca5a82453b5352d20c05a204ae17df91d920923c181a040a34cf67aa57a36023de653e78a32183f937ca8a7cbad5885de4a706854169ee171545dd4aeea60e0dcbabb8c7d898eea8084c1bb9b0d5a17b100c350417d8f6b169c1390fd92f421db9e6715b154632c2aaac675b2581f21306b1224db2acf47fcae7eafb7e469330e1d98b9aa96881e54ee9a3155504e59d62eaa844dde70b73e1d58d0a0da3790580c4a5c237cef6725a2c40fd83534ff8d9cc7e0859e30450d67bf641fc69ec77da95ff71cdc3eed97396c142a5299b2d43c76cbc5d5c2038b1b887a62e8a8911cda4a241c27e1148739b8dc9b4998af851cf56a8519585b50873c81e48f71f8f4098d291e38e7342adbb 0 4 0xf400001350000022400000ab113090 4 0x3f00303800300e025004002 ∧
    K [363,475,450] (19 :: 395 :: 277 :: 335 :: 429 :: 441 :: 14 :: 176 :: X0) 11 12 0x271d59b68c422ee9f5c6c6a1905238c26048f56bde403521312b40a1956054a8cef2551e9be90ad1b106504d127b3f08991e8954f4bf0e02fb7ade9603683ae6a956002823b2c22b11a8174f6ea5bdfc8615bdd879d9628576bab559c1f1853782c89ddbbc1fe2cf34cafa5ac256c89819ef684f4846cb398e4a2adc0cf91035a7631ba45d60cb6877055ffa64d7aba5994d4b92d5dfeec818f2b03ea42e8d25c160d8ff09656e37e1c8bc63ee9e07c8281771b449987699d154a9183 0 2 0xd4000006f06a001 2 0x9001005007 ∧
    K [617,173,183,475,450] (363 :: 429 :: 441 :: 14 :: 176 :: X0) 2 3 0xd9286d2908ef583a161214d470f8720a1b60d17749ee10cf5193f3c9dc202e6af0baf2a630316697a48d24017a17b4f7dfbfde4baa0cabf6319154e587ddd6e0c896f204476a924f196474ae53b38deb0267935c92a84b633b2eccb9bcc92ae91 1 10 0x4c030007744f0025d138009744d0025d130009744b0025d12800974490025d1200097447002 0 0) ∧
  (K [173,183,475,450] (617 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 22 23 0x24254841674cebdf57cc2511d55b1ad62edc3c6e211b89d6ba5888f272cbebf3732eb60890564309eacbb4dd77d3e9c81e6f1bfd0e4ce5d5357950352de4285689fff75e8bc3f7234ce573021edce4a55d93251ab86be4ff64fa06eb5e6d01c777dc07c2a074e23a0595c80af771781acc21bd957ae43c31cf22fe9e0dafe32674762565a4ffe255ce94b044de828ce174cd6bdbda2f97776decb3c0aea59a23fd9064be22a273eaeb688848c203ad75aeea7ec050624719daaebc67536a837e4366354ebaa92d4dc9f3ebb9411a4e5136412cfd75c3 0 2 0xd40000049000001 1 0x4001 ∧
    K [183,475,450] (173 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 72 73 0x2f64972b694529167238cf0f4c2c149f6c46c8b08875f9bdb451b9fdafef9854f4249f4a57707ae34c01ed5967ee09a9f013c612f07c22d424d6a089299c10646bf5ebce08fbd389d1035cf0684221a2c9a6f8aafaf79b2d3dc816e12c104b424c53477099589f8e753e051935c1b8c998628a47940acb329626e2c0319c40e96ff198f1d6a26a6aed02f762fa399cd2423bbc61729f3acba570b2d5ff5504888e3588c400ef46b5fc1bbb6bd9c5137d4f77b3258ed632e76b089e1508945cb9022758e007a4f72b8e95670325e1b8961583090d3068faae80ae198cec5829ee816886991c173605df58c5c3c2a6e76d87df4a9395a74ead8cc1b6c6 0 5 0xa4520026001c0061000001dd14400bc450002 0 0 ∧
    K [3,263,253,9,461,475,450] (183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 13 14 0xb64d623cabe3cd35d493038fd505cb041af8b51e95f3fbb60578e6682b9237d57d65e6b9b63f30e49e81dd2005c5ace0aaa087e52c6502721baf1584be18fe356f40fd189a70cf4962de9c000aba3e455eaee144ad0f19995d1bfa70e4eac5ce9878df68110e65021a97633cc6716b93231243b7a04682251aea47e05d1edc9ac10f7fba80fd28d592f5841002afa408e8a66f8d1195e1ccb6430e33e6085605d172db2fe4166c710fa8b1d81f7c9ca9905fa90ec5a063ad 2 24 0x8c1dc01c90000015c000006112400d2448c034912200d84484036112000d8447c035906c00d24478034911d00d682c4034911c00d2446c034911a00d84464034311800d0c45c034345400d84458036111500d24450034045300d 2 0x3c0070d400c ∧
    K [263,253,9,461,475,450] (3 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 6 7 0x21f07e79165efca7cac19bf90c20f78c238a79f7543552bbc2048467176be489ca727e051a79439974ce7bfd87c1d17240c24f53ee69c0c80e2099e05ff02823338ada10ddaab71c766bb266f5be206fc8298dfe1e8c705db4bee07a7a787286f0609d5678583829f5a37b5d359021a475806a7fb98eecc23b54f36bd8c866efbd1f02536a5d0f166dec40bf81f8f66b1 5 24 0x5c00000490000018449001891230062448801a11210068448001a111f006641b0018911e00624474019a0b100624470018911b0062446801a111900685164018d4580063515c01844560068445801a1115006244500180455006 2 0xd60010d5002 ∧
    K [3,179,253,9,461,475,450] (263 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 22 23 0x5c4c3c76a82acb51652f5c266232275a03d763cac7d70caef942e11f593e83887080c6af1b829dfd0249f35c818c1fc9156ed2a80f9558ffec737aa5baaee9038c1bd9cd815f009e9f7ae40f77e1943fb3229f04ecaa27c8fe4cd453284e76d7f0f7a5f8119542bd328f8cc2985f581726abe2a53aea2257e7253fcbb29db632f09ec39585981428d532672d1614025494cb4d5093046dfc83ba3643fe661a59a001e26edcd9275f72d07f79a5083d1e1a546740522276c6 2 4 0x2801c009700000b0c4600583117016 3 0xd700401300801200f ∧
    K [179,253,9,461,475,450] (3 :: 263 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 9 10 0x5fae70d32ba196964f5ac43759be3345583fca626b4215279be6d490fedb6aef68d988b5468c02cabd52808c36e04a632ba7037851be1bfb5a433614a398a3d48369b5d9197fd564a5342c214591db96dd8d2fbb5eda7f0417be5f76ffe2de7eccadc274edaaa8d708e35cbf7c4e151e17faf33eddb578678d7824053cd8f73a9055cfa4eded85c83eab8c16f27728d79cbe640488a493b0ef21a77209bd 5 3 0x350000011c0000057000001 2 0xd800100b001 ∧
    K [253,9,461,475,450] (179 :: 263 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 7 8 0xe7c39f7e4c79484bd1a11e3cf8f047c3a634dc981de1d3bf5e9dae8f3adfa70e28ba41e44b870e7d387185c3a77e9c39f0f081970e123873fbeb96589d32d2e9cb89449e10492489170f16884563ffac4bbc7c32e23fa70e9f7a7e76df9b7e3eba94abcf591c170811e4847a8fe890b06fe7ec0e1cf8f240c2a6022828f1a086033c3c395040810f 0 0 0 2 0x1300500b001 ∧
    K [531,9,461,475,450] (253 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 14 15 0x3e0e352bd738af206b8caf9fb8e7099c3c61c9b9b98b9cacce9b30571764cba5d2fedb806c71f0c51f9646bf38b7bf9348e24e46561503c9fbe1cded1d173e56e87ae58cb8346759e25b0e3f7521270a52fdff3f324eba8375815ade8056bf63a525ef5bed351a3701b0ebe6fe6c59fd54cf4603d672a86c66a9a76528aadd1d846db7af319a4ee5c492d67d1aeb35500775b1d50a1303bf432ea31f35bd5cc200ff8f5c53c610a56cb59c639b0a8153a932672d1d748bd3d35253619ba6c 0 2 0xcd1680049000002 2 0x4000200b003 ∧
    K [245,3,9,461,475,450] (531 :: 253 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 14 15 0x277f95e50d3f0d3b2bbfac1242ab46b8d474a615f0d1e2a1e48d4631a40a77db4b9d692a26861d7bc33a6d85b85f7b343bc948ecf7641159ebc77bd66cae9e84802bf33a2f24e36171d47b145d6837f43b64b76648caf0de0132db2db3127ed968b3e41f86205d4ec7ef2e93bb5b0511b16f921341d10eee3d8aa056cba4f7a17b4cb479c128d672740ed9875920218ab2a01102f034c360df4c48c24ffd4c936b7b553c9f0ce02e41770dca491a690d422234980590d928fc22a45ae37bf628bba00c3b2b8 0 7 0x330010019c000004900000114034038500900eac028038345b00e 1 0x1200c ∧
    K [3,9,461,475,450] (245 :: 531 :: 253 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 8 9 0x2411162bcbb28551f691cfebe5867220cf87c94a8d3fc73d5430f4f60993170793f0911d16e1a52b75da0a349ebe3c16392cb679e494d8c44b4b2062aa8555d5daf9e4e86fa1ba59d731339ba2cb7f96128bd3a002b5e9cc739363b6d55c9948175b9762adaca886ed993b38471e293e4e54573967bfccdb856beade9905c398 2 1 0x9000002 0 0 ∧
    K [9,461,475,450] (3 :: 531 :: 253 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 30 31 0x6cd04da06453aaf64076012170ecda6700ebc7b7ed9e6b54df3f954a95213feda12ae4ec048b85fb11b9818bd1031eef759c704efe63767b88c9c540ed30849575fb92f5fbb50770cba202c970c6692707a572e99464782f21c0f84172efdf96cc6eb5d0adef088ac0712b1df2cfb8152e3637187ffd2c5a0a2f886a801d61c86c143737ecbfd4927cbfdff826b88ec5611031c5359ab2330ee9c7119df0eb673fd05af4750713e667b2b57bb3eb379e04f2d53c540f198e23896fe0593194c21d95cdc9c58880da 0 2 0xd40000089000002 3 0x4000400b0020d9002 ∧
    K [600,461,475,450] (9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 11 12 0x16f0b6d206c9ff6877cceec7060d705ff220860e70eb402275dd520e126eb59632578407d6d6e4b05c10bad2eb41f6b83856a3f0b167b4620bcbc81bfdb27adcfb41f00b1e0f10ef45dd09b02df2091d11f36b2f1ddd74ed5a02899ec7c841db85f995fe93319ca615538b4bef8f96a0746ef7bab9eb0a1c6ee5facabb04de868dd199b2a35d11342b5d9e3a9391a91a3091bf6e8b631c5d1d59a34b4d46ea0c1f7157 0 4 0x640a8005406d00b6449402d405600b 2 0x42003041001) ∧
  (K [432,461,475,450] (600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 10 11 0xdc835c09f42598066f0ef3a3480ca216a47485cd42a6890efd7cb40b12ca984a70ec36eea37380bba6c7eada93b1bf4973378f987ec0f61ecfa360dc56eedb2087fab4ce3d8dc6d29510924a2bbabb117eb85945d1bc5e4b09d831c278ac68c4d9c4b6c379a4bb294fcdc17faa9f17fb2efe5e996de7d503e5410541fb47281081cf9601fe984098c8554c04005fa76834b50bde5913525 0 2 0x80498007245c002 4 0x13002021004005006012002 ∧
    K [63,315,461,475,450] (432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 4 5 0x1092a0316393aa57f6989c5af35bd6e50b19295e0af004e6f7bc0e37746411af429e981ff64c21fec41304d23f5f1ce6f0f77adeefb118355d9d63acc7c2e5dc5e8cfeb173d3b19be5c63aefee8d5f5f7fb8569b37a005f36a2d0774a120dc7cf97a978572796b3b5ae7493583f8df771355a591cc6a9 3 0 0 0 0 ∧
    K [310,315,461,475,450] (63 :: 432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 11 12 0x5719fd05bd0756ed925c2a9b8b772b7b5fb38991e4cc4797fe4f43bdb799cd1bd453515f8a1090659cfe9634332fec2af01462e3ba0aeac92c9a93d90cde0a0d19b00ed1836a93bad514a821f48adba05c39158fa11cd358854a02b5b1b590ee8f62899182a544cadef5739982b79367e7c8d17668007b203b66b0582552d299e122e43a9b15f6f660692dbe87bff7ced098911144241ca023186f139a8cffcf36efe1db505a156 2 7 0x20461002b049c00a90d000ba518002e945f00ba517802e945d00b 6 0x430090da00301d002021006005004012004 ∧
    K [260,315,461,475,450] (310 :: 63 :: 432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 15 16 0xf3f0f9f159104bf4f493faf0a2f5f214f1f35af0f4f3f3f014f4f05319f1e87a30f40ff162f0f042f0fa12f4f4f0f112f0f4f7f4f0f3f0f3f8f0f810f0f3f16159f1a8f2d19040714254e1e1f1a15061f390f2f185b0f0f5e1e3e4f312f0f297111141b1f711f252f00ff5f2f1e884e1f73d4cf0f4f3f9f063fef1142318f142f8f15146f9f50f10101253a2e4114334e51612e62312101352735041f51051a1111017a130f0521111f291617144e1e1a283a6e0125140a1e 2 3 0x20128001f1188007104f004 2 0x1d001021005 ∧
    K [606,315,461,475,450] (260 :: 310 :: 63 :: 432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 4 5 0x156b71c13e2409a653c71996504d91af9309a8eb91e9d7fac97bbc8b70c89255ca60e255be0c2ab12883effec08b162d5f7b684455e11cbffa8219edb49fc4a2ac433e346bfe5e9566bbcda35136d779889b8b9c7f8f6e8625cb18e1a6bf18c70074b93beb4fc1b5fbb41361bfe3355161192117ee5591d00c8ddc23469f042fb3a202393fb591c6291dd8 0 2 0x6016c0132463004 4 0x130010dc0010db003005002 ∧
    K [290,315,461,475,450] (606 :: 260 :: 310 :: 63 :: 432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 6 7 0x13e505eb8df4afc68c8af44ee3303b4c973431cbcdb87649adb4da7978618ddac7c0b6ff51965f3cd6f8c5d09cc691a17d894ccbf45667e635bdca0c40f31f9f73c8212871d8bda21353b464feb1800945fb501b97ecb7eb43ad37a8071414d2b475bc78cf95f5477ee6240abb39fd924535aa826613645ca3f2ce6729c4c717339c2bc8574ff48d2ec6c557bd758c849dcb18b8 0 2 0x5802c0075012006 3 0xb00101d0050dd004 ∧
    K [692,301,315,461,475,450] (290 :: 606 :: 260 :: 310 :: 63 :: 432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 14 15 0x765297468c6486a3501a0d244adb3565082fada6d98f00d2c6fa6c938757f3a174f4e02152110ced278aa34cba208311b9660aecb4ea5819e8f0b8c44753aa219d412ab8e5cc29fc977bf128b6296a515a5413c6b4822367b2b3b21411b44187273d7a35ae228af928c70a445fd2487dcfa20c9a3c79fa356e6f1164841e257ab013a492d331b4a132bd7fe51a9eb29951a2a09317284a9da8b78b9ed13d8d51c63eefd57bd9839ef5dcc62672aeef63789efb49d 2 13 0x1902a0015802c006104c00ee410403b946700ee519803a446500e9919003b904000ee40bc03b900a00e5010803b902100e 3 0x440080de00100b001 ∧
    K [6,301,315,461,475,450] (692 :: 290 :: 606 :: 260 :: 310 :: 63 :: 432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 2 3 0x15471b8bcd7ecdb47278279a6e2aa276130041ddcf235a04f573bd6fd81b3aa9ab1cfb20bd7d88258539967b16ca5192aee574db28fa46d77fd2dd25e61009cf1e7e3e267781d94807d3eb1747658966f8e9e4d9b1344cd3b020c9868304642d8e159ffc05e5f5ee8a51caacde2 5 30 0xf11e400bc1290028d1e000a104c002f11dc00bc476002a91d400bc474002f11cc00bc472002f11c400bc470002f11bc00bc46e002f11b400a446c002f11ac00bc46a002e412c00b9040002f11a400b9027002e413800b902f002e410400b900a0025010800b9021002191a000b904d002 1 0x44001 ∧
    K [301,315,461,475,450] (6 :: 692 :: 290 :: 606 :: 260 :: 310 :: 63 :: 432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 9 10 0x6e502fafbe28af2369c3372bdec9d826466c83ed74bc5806f2b1c19e25733609a37bff8ef07104111b5d18b9173255f59155ce10d05862a4e07cef28ffc8b66bf83c48d018b097e3f2c4521c0b9b5866ed8ca72fbd568789436052303c2a5fba4da07a54d05ab1677ac5ec43b2af8eaa041fc7464810e01862848c26162e329e052c19c70ed3cd923100a819df3 2 11 0x3904b009e4100026104c009e409c027904e009e40bc0279041009e40280254042009e4084027904d009 2 0x130050df002 ∧
    K [315,461,475,450] (301 :: 290 :: 606 :: 260 :: 310 :: 63 :: 432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 84 85 0x118e691123d8c42d50cf8eb04fee8d7e80444b55bd982212252bbfdd7668dc7eb12b8bcb322f4b6a01efb6dfab6e22b831b14c484582096addb7bd0802bdb07935510e6b80b5d66306e39e6fbdfcb61b30029d898b896c22eedf6d90649dca32a428e5d9575dd03f32329e1be4099a28f720094e950f37433034c78c8b64bdefd1deb06871bf5d19a379140317ea9c23449c231d1eadd5fe0a3f0b4f7360f3eee107e77664c3c79ade481830efa5920de307c8164fbf4259d574e5d90396437d157ea700843302a8b6f2ed9759006f411df54cef6002543b7fc3674ab623da7c0e56ade735909643dd2781a1fa3749504570 0 2 0x5c0000089000005 4 0x430250e000200b00701d025 ∧
    K [461,475,450] (315 :: 432 :: 600 :: 9 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 84 85 0x953668a6f48fe5facc287f87fa6a9e3dbc564e01aa5e7e740cc5643b4c7aef67f02a395bf0e3725098dda0536acd15b5d0b917ae1cb6e55794db80ad229a1062fef0b80dba0ea46eed2f079eb749d4dd8df425ce66ca2f90c4953ebd3d97083b2433d3bd071ef9d1c5724fb5f5917cf0bd8383b3601f89eeb03994da4a0c994174660390284852377d820690dcb919a72d351a221bc7e1aecc3605f7be5d377f287735b18d75decea7e909a94e561917b6a759cf068500767f3d2df0d51901f1d1e05dad0cea9ae3310f1b04b28a1f2f3901bca4235fcd1823ec2b7ef29a11ba2649 0 1 0x1902a003 2 0x13019005035 ∧
    K [3,431,351,475,450] (461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 360 361 0x2fd7940ed5a46cd5454555a10c2062cd3a3085e08a3eb06d64fe36d4abf9c962231c5a14e855aa25fb75c1b46b9e9c5162da3d04c49e9a193dd7b2b969e15e77e5f075bc9a96fecf6bf64ddfff37f459d4477182bbb46fdbc0bbfc09892e35b2176c2e120c44c15c2997dc8fd9d43cc3e32ea57defa49dd1405b555493605edefb867e7a014c1053f4be862c2a1731b9f5b3b7b0f85e8976f0c15ad31787b4ab57d793c603c2a5fc07ac195dfb22bd3ca62ab8745327047d331fc3837db658fe5d89554b4a6399021589ae39101d5cffc451dd76486222d8997592021911bb533483eefea8becf9e9b016172529968146bd61ffb30cbdd400b435f361e7ef0169c159e1ca3704859f5aec44ee8a4df42d38e5ce3e6c98e027b0f51bd791e80847fb988b21c63cc5781a8595269e3bedc353b0126ec799bcdc2fb1f9111efb55c715b2b2a28e892594de52a09f2715ea05224d4567e23a32438 0 5 0x1800708e1c0000c970000680c004067d00009b 3 0x22097045036005072) ∧
  (K [431,351,475,450] (3 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 8 9 0x7c2b141488089655e1df759ba88e915ca7c1ab22971f02b0b6d048bbdd082a15c0ddf13448775eda772661f4a9f26c609d6d49959bc3a07641614580508e63af0d091e90c67017656babf82e53c050d6db319665e30338913c6e2a7cbf3a6a63c7f2de3076e1c2f84c8086fb01874c6fc0c05fe84825ff8bae3430eb980c7ff0a2e96bd533b600c2049039147c502515edf62810fe009883f4e00f6502437b43caa95e0bc575eb4548 0 2 0x5c0000063001001 0 0 ∧
    K [3,447,351,475,450] (431 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 96 97 0x2f77ea2cd34d14536f3f706efc15eae657a316c94df8c9fa51bf51cf6a4688524f57afe117ab865761701bd4b6456e4b0feffc45d62eb48604f236176c53d6e0fa2cb363a3fd231a74dd9b4b316c4de4a838e858a1669a3c071d7207acfcdc17bc24651276b6ac2e6ca46ceb3e627ad290ea670f69965473a4a3fe635c22030e325890b765dac4b0899238a10fe9fdeea86cee6706e4f4fef4e62c1fb9a1805a4160458bb93ad8cb7c3b27f08b8d7a50f57ccb5c9e9e0c16ad4f33c0924cf6420eef9c5a09c7114e4d2a6cd611afdba1c6d23e5a100560051a2874556c312c08640d9a177f7b52e62154a6134337ac26ca8f7936a5a055356a67b81f6e8c2d11e6456b5 0 26 0xcc0040317111007d400004580070132801c01c3001024c82b41835136060d44d41826134060a84cc1835132060d40801808131060204c0183512f060d4074183512e060d44b4182112c060884ac1813098060504a818350ae0601c2ac1833011060 1 0xe100c ∧
    K [447,351,475,450] (3 :: 431 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 18 19 0x4c6eae64518b8fee35c8280c3955c7f9111668912fba64172deda3df7df2d01ee1131651c8a206a44457f9b23f795cadc055139f25e4356b83b3a21fd4cae712059df04be234f823af28a78130a3a698635736ec6ec5848878800e0795be13e5f6c8bac7d8923576eb121f6db51d14f9ed4d010a9b8e914540766a5c2dfb4817da95c99fbb4e54cf5af7f97315c341e140689172b82df3979ef9fc50fa669559ebcfb9f93c2ad656fb5820cda53131dd4ce1c6d1b356fe511d52201454d05c134b0f55d50ca59536dfab97123949e6288a 0 27 0x350000025c000012a133012984d004a112c012884ac0493098012504a804b50ae012d44c804b5020012d407404b3011012c82b404b5136012d44d404ba47c012d51ec0488131012204c004b512f012e84dc04b512e012d44b404870ab012e8428048247a012 0 0 ∧
    K [341,351,475,450] (447 :: 431 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 144 145 0x1390e35cc8ee6a8f89ac01fdb3fe07cf28f3be22255c14787d1b0f77ffa06c1208f8cc2d1fc971c1d93cc53c69bd668fd95f1bceff1bc2ffbf5e9cbcebc24aac91730c8b566b97977a5b17d83620d109280db7dd667e090815691992fc23fefdaf4858380cf44ab694b062c1433bfb9cb6b60ec884b071d8cf83f525f30c6dbb5b51ca936a72012762b83d02a31da12a919c93ad7ecbe8b00ad036968ec912869a3f7111f843e77a1e05f280b7e5eaa251e10d0cf570e3d1bba2afb82994ab0def8457e43bb2665ef026d68b9ecaf739c978919a9d1a601c476a1a3ee11ecb47fed9e0d77ba8fae2d78dd473ab8c9e8865d11aecf00bf1ba907bc5b1c145ae0ae28657cbf8841b6b6c7176dcf06889853f405a22797f9a7964640099b3b5644046c2394789390a28b6560296b93d41e3ca9dcba367150d32c3 0 7 0x350000396001c029700000edd1f8059547d00a0c004071502e019 2 0x902f005043 ∧
    K [335,351,475,450] (341 :: 447 :: 431 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 26 27 0x17f9ffe5442bc3ae38313c016a12021fb0913bcbfd263abe9fa7b83ccf5e5acf8fb79cbeaf3c2da244c7f803ec2a5dbc2b2088a932e9a16de0fd62937c9a73f77bfe88a9614043a82cc588bd3027075cb4c11e99193433b19307d340093b0a67fe9e47e1d5bbcc2391f3b87fa4c1b842e45fb51c75c013c4151aedc34ecfe0a5bb29d3d13112a1d2c98195aed85fe3340b12498a6f5191696beb387f44fe8e51fd6e1867ad6f7ca26941366b7fdc5da26e978a06ac37412ddb76b165d79bd013e4c5a86c37ad 0 3 0x3001008bc0b0029300c001 3 0xe2004009003005002 ∧
    K [261,351,475,450] (335 :: 341 :: 447 :: 431 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 720 721 0x65e466e8fda6d6aa64cda585979838e9c7c4c02114a0c86b4eae1e8f83c2419111a9f766b5461281c30c707750cb184629fa80b5dce1308cba275575077c646000442ccd88349d471b10d137f988cfb9cd7fe8bc6aa8f958033894d23b6372573897222e04003e8c6fe36cb95e3e993d6c03bc82dca506f0855560599c5c9badf4983a5baef28b615bad6097a4d2e225db8ce90eb78e93e264eaf1347b9e20745dfa12b97003564d7aa80a9b2fd2edcfae2ccbbbeae5f26a88ac0e62d83a5742d6aed0eb7c86d2477fcf47e2e490aa267f4f163fdfcf09687ed2bd9a6289d7491bba0e6d004602a65f22aaa6952c5e1caddd1a327719769f528206188291c3641d7f72f9e98729d93162a6f1fe376852bbd3d9beb1cdb5c3d304793c1c1438bbfe1e85ad296bb54436f0174bbe4614e14405e0356c030a77f3b155865c5765a0b68e99ca75bd71d93235ffd6b36b60e0600b84faed2e26867ce6c148f89be9744b29100406ac236dc0a90938 0 5 0x3500002f5c4e0019710f0155c440062f10e055 8 0xe602c0040060e502f0e40130e300300901304608d005214 ∧
    K [3,13,351,475,450] (261 :: 335 :: 341 :: 447 :: 431 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 22 23 0x117e0d49fec62e23283334d57d97513b8193615663d1434ee918ecceeaa48102b333cf104df1508d772f6f3b127d3394400a9bbf3ab3f45f4f066a357819400a050e7ecbacf31eb3cbd12dd02446df3b611200aa0f49e0ee4cf4f0ba0a8ad36ae60a378c8f32ed988a10320acc11119bb898e28a9db5c6267330741b9d1caea85d830ac0283c39007f1c4c7bf21f460bc163eb5ee167d1c3efca857d3eb1f603c5759dbb10c6ef8dade9ebc59775ce5384cc1971ff2dbb7e16ec89dd769e13a58f572cb684780f0d061d70a57a64cc341b9422b6 2 3 0x2d00e0062801c00d5036006 3 0x9001046008005009 ∧
    K [13,351,475,450] (3 :: 261 :: 335 :: 341 :: 447 :: 431 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 11 12 0x7234f8b438e5ec868c763a234510706858744da5955669d597fb2af77896cbcfe6b43589e84e830b87b3b954d437475637c7fec68926e65a1e351d03637900e747ef802aac108551cf59d4e82233bf701a353c86c79e33236e349382d0d0f44300e0cd430a622d22303bed23d38def7221f0b89874bfa2eedec06aee0c67e56ee4133a94d131695ffed56928b5aeab1fc9156298fbb6efd74285af80e5eac98fb9af6e5cd3179 0 1 0x35000002 0 0 ∧
    K [351,475,450] (13 :: 261 :: 335 :: 341 :: 447 :: 431 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 14 15 0x2c59228628fa72f6ba2b117d7fadee7ce12ee949726d0f7dcc27f16c130dc24f6aedf89741db2b0123432e8686dbcb1244439e15cf3272660f9fcefc715cdf1baaa11260b59433cdb4c59d4dc8214e18bead2c67614f4aef5079021735cb163dedf69ad8f26f5ca6a6e779bb66a6cb024ddff47d82811bedc40106fc8ecb8dbd054fed7a72a615697f1f6fbafba56af688035a614f8813eb7600ebb7ed41bbd72b97ba72553e24c429df9ec59d57a43b5210e4e4580df0e2fe27cd54f38b22f5c4567b4 0 2 0x6001c008a007002 1 0x5002 ∧
    K [19,245,475,450] (351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 360 361 0x43634115a2a4497c18500b1f16b6f89beff822b3f856157e2b204907c84b7e878e066cac41e8412984677a5d491a7a25b0aebd20d3ba15ac3689171cb335f36d653e664310bafacdcc492404b5f9694c9dc6010f371d7e036fccb74cf446ccbd1cca72ac54581477964f794df157f30ebb3475e916f23e6d553d768ccf581f6d1c7ff6821edcac1388a23a96a2194dfbb3e30c8bb41fe702e9080e835c42ffdddc92b22caff78d2e18e2d832f8aa8f365d933995cce9fe879644825edecfb9a6df2d2ff43ef06753e4d0aeb3a8507bd15f0e1f2a26ab7fcef58e38f20decfa5cd5a6e7e1fd298e5e4645fecbc4807d1624cd78fbf1b3f746766f7be2aa4e26b546dcbe11d25caf7a8f62a6a5d9bf3ed0eea7bcfdbf5a59a0b4d8c7b4160e8efa4cee6feeec5f44cf752abc3a075bed68edc539aacc07d54f93c0e946379235c35b7ffe90d472fb499f364016bde53ea6b13e9626c4c899aadc6570652015aefb0c5101da7bd2c7f286dfa14a0a93 0 10 0xcc00400b101c0026400401250010045c0000357001002f11fc00bc00f0042400006ab113168 4 0x3f0030e715d0090f5005004 ∧
    K [3,7,261,245,475,450] (19 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 31 32 0xf87d625fa19347e4b08884fe7f070b850bc4fa7cde9f52bb87e058f87d3e40ffa03c1e9019ac1cce01a24203f1717c3e6b0fa0c5c4e06bfd3e1f3187c3e9fa08fc5c230f87e1c948287c3e7f81b0d1c7f2c17c74ac080b06e1f28b3046162f88d1c05059d09cee1484d101f0fa44081e1991cbe1f9117c623146108483f7e20d420e188ac9c11159247f1131e9402df0f8b8be40ffa11c42321425fe7f4357d3ecd1f9bafe06029cc4eff7413c7e231f98ce2c2019d0825f0197ccc210bba806030604c126d1f8d8061f31a287ea55b17c3e5f398e00606040347e730204cee07008fc3e260f87c240c 0 3 0x17000001bc1a80449000002 1 0xe800e ∧
    K [4,138,7,261,245,475,450] (3 :: 19 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 7 8 0x1c3910c9c5110425f9a5e7c18a22953821a3d5172b547848e1d390fea3d18f9acba70e1c887e47d3874e1d3c92e28b87389c14b2a1c39f71e83942e48f86265d3141a4c08f1ab8c832a3408e053438758489970f28bc26e257a104e86950e293e7420bf874e43f8a1209fa101fcfff4e6538d1e44d27342c4ba0e1d5821a3cbb0f27cba2269560404bcba3443d90b28283871e2c60a08081050e2869734080821e1c3870e08103 0 3 0x270000010407c00ab139007 0 0) ∧
  (K [138,7,261,245,475,450] (4 :: 3 :: 19 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 14 15 0x66a0dc62ff2d4c831c45075c02e7a8af8eba4fc2836000039abc7d3856198b2bd34dc8e2c85556b19faffd3e0b9cb0dbd37dfc25f29dd42ea41c277c2a98b0941f03f95f423676c2c6b960b65d2c5376cf7defac95a7ed771b3db294362036ec4fe102b8e9280ffc36d1f3af11d638bc9206a9179eacd0f49bf44a3559eabe6d708807f1974355a21daa553ee0c9c536b576da9c7f5f63daba3aa26c2017c76a71b62bbd2662169b8a57c46a2191333241308ee5ffcb5 0 3 0x170000012400000ab13900e 0 0 ∧
    K [7,261,245,475,450] (138 :: 3 :: 19 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 25 26 0x141caee4938c99bfe1581be914ab0f90e689fc733b92b16577d07cc40327f1db43ac2935e680fb8e9cd3236e0a4c3900d86bbb1de578218e6f1c71c4dcf6675909eebe278d5270de95596cc7f518881ca08ee167f8f84df9b27939606bdeccd4521a603996d98300d4ecd502f6ed1032c2a6936b6d7ed57ede5541e3712de633a599c53bdb8bef9b8b8f5297c0d683c02a4e79662b9b8e77ffd55fb594f1da67bda28e3c4e2032b2ace30bf7a99464b8bd8f1772186994c70a63ba4c8c8840f194d0efeb2861957760547436947 0 5 0x17481001d400000971380035d2000052076003 0 0 ∧
    K [261,245,475,450] (7 :: 19 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 19 20 0x30a244e9adda4f4d2191ad71b253f813aa3e816ed65765a1e606c9df828c04393d9e7663aedf2f9ff71805ee561b76bd9e772456519b4cddf47c97a6bed4872c0c453a00172d8e59e2ea268f8e2c211638d07f6675192f00c3045df7270e54e5678d992a77409a6170c1300747c788605fec7888ee5f1b5e41dcca722d1c4e333d2fc92a8321ee9acf821ccabef97263eebb10868d2bf5a3bf6b4189edf891a758fda858ec4d62d46e50e9b30a9c6a3b1029361a7fa55cc91963284838f8390e9de91d7809e56eaa7fdf465579bef7f53cff750b 0 4 0x240000097000001dc3a800d2076009 1 0x5006 ∧
    K [245,475,450] (261 :: 19 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 16 17 0xd7122c1b5a9e9427e0529f432baac05c48a6e3b65a78fc0a2059dab13ef6da79da613a93cca7a509c5ca8e5e03ddd4fd141f368380db3d0cce68c392196e5e6fc82540c0f0b8cfacd7660e2b52969b7152e2c155d652da8d77f9b0ad45ae33a2b67e9a195c7d4a341e2af2569fe275ef01cf0e43c9f449c0b5171359817f98b8a7f448621e74d5e9d10e194a2c58977cbcea09b4bd7232a0f51f0756628e4981bc167d0413e1a64b162a3f503c98dba6d9d3fa143f831 0 3 0x3a1370018c00400440ec001 2 0x900401200c ∧
    K [275,475,450] (245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 40 41 0x1702c05dc025ba96de9b94c9d83f47676fc93c922225f645d93c575fe48ef90b18d79dedfa217fed575219a82cb4e1c495fd021f0f6c37c89629da62f00f120530a36ea6ca8208773d94256e7960e221ffc0254af39898fcc8c5240960499465dd53846cacb569a11ddc87533969fdd85a5578aafd925fe82df38e7907d97ea0d61fd07d6ec1e02ebb61bd8f5609410431740b8eda4d11d1078a625a874f63810dcb6705b76b9d3c8ec852989ca1fbb91dc4a4aba51df736f6c970c993127e125ca1a38c6e56b84a9fc40600895d4b162d0203810644c363248390dc74f1d8a12205e07d6424bf 0 3 0x1913a0021c0000097000002 4 0xe900d00901f005004012024 ∧
    K [257,5,475,450] (275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 17 18 0x81afc9f1c185a0f5fe6df585f38f1f213901d3c653fdaca4370470d51f51b0ded9ed3ee7567a683c7844266b5fbeec7c5ea4a2be5a34030fe847554a584e5a2e489fe030787ba952d0af42b7a8a5af9e61eb0a61e46f249c07805ba0ef817fd921085fe54657f054f2cf7205f214269302ea4c15ac2cd74fd31b11dff15681b5c917906e1e4c69632b49d6d834a55e7b5fdbf29592e053c3f1cc4b1cf0dae1433ccf909d751f671fab6e80b65af7e063ddbfce2ea5b9cd09a2700 0 19 0x110010033124c044c4920119924404514900119923c046048e01145234045148c0118122c046148a0114522404514880114521c04474860114521404464840114520c0472482011 2 0x4700c005003 ∧
    K [5,475,450] (257 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 29 30 0xed5a00c45265efcd5da253ad48c6e055a8c4ecc20c3bcc52fcdd2322cced0d4366438672241ce1fa8c8b9b074a3f1d9bfdfcc5399c5c7cdce8f786714e8ce206b61059806b8dc10e237665bb702c0ac3aa508e0a4e9507f23feae6adba5dda0949cbb41c4103831022cd46f8c3f1e3a6dc05bd603af6b973cd12a510a0f1b8af07d5414477bf2c49c51de20fb1735a1337874f5c49d1a51702bfd478620b2ad0e8045453ae554732c347d08685fe01beef172ea81918fdd172cb6cb1aec42b9dd7d7ccbd96ef0971e5768e51c4cc6e2b15801e0fd5ec575 0 3 0xa00700c440040061000002 2 0x4800c005001 ∧
    K [600,2,475,450] (5 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 3 4 0x30cf18b9c34d34d34fbadcfc34c4fc3ac4fdfec35c72c34d37d74c34c34db5d30c3dcb5c33dbbd72974d25cb4cbcd13c77538462c0f3f2d74d33c72c763fbc34c8ff353f83f03cf4108f0cb56783d4e38d31932d28c72971c72850532d20532c3 1 4 0x6525400424940035015800d406d003 3 0x42002004001041001 ∧
    K [2,475,450] (600 :: 5 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 4 5 0x191cf352cde6f3653775552f5b1b87b290e46d2ebacc474d7b22dc451db5555fb11f1ba1774b4545c7b08fe536947155026fe6878f32ec7f1f6ac3db3d10b4cefffb6423d18d03c82d9c38aee3b88cd17cc4937011511b96fb2c4145e58cd44 0 1 0x19053001 1 0x48002 ∧
    K [267,570,475,450] (2 :: 5 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 720 721 0x1834301529f109c24c300a250c40aac97dd5e26fc2fdf1e254c8eebbc52aa0ad890195df2d65c5895c3348aae77475a7ea5b19994c328a4b2264623c067d4067ec4526ccc378789fefca1f5ad8c900309f18b0a8edc9321d7a70f0f24ec2cde952f63f45189aead0952f81cde9532e231b773c0a48fefc394b51d947269407b3feaf16efb48e050f4b8554107e585301ab742ee70f6c9aec29471ff8ec263596a108bcf14232d1ceae0f669d71b4097c8327b8106d740a5457fe111cc3b04955c21d470fc558fe0b58b7dbdddd81353ce4c1a39d4e24182868609e0552ad5700cbb0f351ac557351cc42ec65da2e671612f59b017e9c48453554dcef889a9ebca05156d536e21327f8b8c01688ac47804087a9e33e54dfecc31428d25fc2e96c6d8e7038bc54beaa5a5715f0ead9e0a9208bab7f1d9e0ed73c2b26de8a95beb6be826c7ac3874b9ab8784ab54c99cb0535e5beebb0932d24673648baa5b5aa3bd614c7a7345fb7b790ac4830456d2254bba4dfad9b9dc2a5f3c44c855f232e6db 0 8 0x407c040700000bcc4ec0417000048640a80f1405400bc41dc0412076047 4 0xec02c0eb01000403c0ea00b ∧
    K [570,475,450] (267 :: 2 :: 5 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 84 85 0xc78cbf3aed81399da08653e020de2ee59c743a4bff9216161d57507154307e6a54dc485c513c78f6586f2384ee3657f89f34743afffff852f83ed9184e800e21c15e445cd781de0f0469a9b5480f620a06e30e3d2e17028faf916a618f3ff2f7c3762467b7d91f1c99965e81cf31832022023ef8ce07c6d0589c78d49d0e9ba53808cc0c583a893e1ec2e58a918a84fef84cad022d97857a1a2cf277d888070825fafd413667afe68f34d0d7a15acc9ca2c25cf484c943336a3f9dc9dc1858a169eeaab2dfc346cda984c2c5c8b571189ded2514d54db177ab63a844ca731ec1a8b677e6cbf5f088f66d173b2202efa905024d5df88e78b55a01b27d8754c11b3db0d9db2748efd9f9d6a9ff57d59e593e6eef8694d8c621017bfb0d9 0 7 0x101f0032400000dd0690024925801570000023c1e0014600b005 2 0x10030ed001 ∧
    K [609,385,27,475,450] (570 :: 2 :: 5 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 26 27 0x15a5e60444b00973d3be5362973596a17219d788087cffd227883c32aaf48c03f33a9f30a63029727519aeb29b1a09fa0b70a4e6eb7c8fe3c0515d95a6720d3fff776ac5483e8b25f36da996c4ec72583055dc7b63770fe34041b485f437cc57bc39548e897ebf6f9b045f28732aab9d0c7c9e5fc3aa609f73d3510ce70287c79db52e89f074a14134578fa09a40ae2c925ba4c0f4855d851e3d1d288010698e1e24d2ce748d171a8d4c5d71007b086fc0ad53a52540ff4e1a6ba11f7fd1fe9e8b2c0a7362d26ba996485bd2f36a0e0d6f8d8521139e839e9a3d909758 0 9 0x3101c00b5c000009405400bcc2d000b313e01a6c4f406a002f01a64158069913c01a 3 0x901301800401e013) ∧
  (K [385,27,475,450] (609 :: 570 :: 2 :: 5 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 60 61 0xc8b2b0e6c02fac4443b46235b50395792ed3c3d3fe13f294bb8f1666dbb631716a66a12c185bef826983deef336fb8cf694dcfb87b8896e0dc306fd99d503d99b736e1c960a851e8344ba247180ef528f447f4e17c8617249ce5e5205146897eec32e973132d62abe2ee8f57dff0d0ec425e94f9f0954f60414ef5675d029b7171e6e862dc6f0cae044ab6cdcdd41fa64e83b41a748f89af6bf2b9b9ab5f19caa11fa988d46706a120e2de2dfa5cfaba2e486a0ea1ae50fddbfac849857bfd255f6d7a80fc5ef7c234093a99e9ccead2f375e845f3ae318b80a69841c 0 11 0x194980062400001b107500f6525c01f10300032c20c00e002f03c641580f1913c03ccc4f80f1b13d03c 3 0x903501800701e02e ∧
    K [27,475,450] (385 :: 570 :: 2 :: 5 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 8 9 0x7ba766ee934c1246c6900b93921cf228ef8a7d8d9d388cb3d84a4a340ef5636f9f637dc758c37f8912f5a021b9aae19910fa83b0989d09c30689feb4840ca0d82d742bff7e83a916e6bb282b0f2bc4556c4f4c19545e64cd92a47f43105d201fa97a567011c3da3f3ebb4eb713370175e4be2c59fdc25c933bc 4 3 0x3300b00121268005b499008 5 0x40080090050ee00101800301e004 ∧
    K [1,475,450] (27 :: 570 :: 2 :: 5 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 11 12 0x5125d5dfe63e2985823df73f616a8aefb7635f3d799a8e5bc98573961a7ddbd2eb9e7ab34d997236ff955fecbc92cb42354e9abc77388a4767948ba5d945dcd80df15fe08b757d3ae6518e823f73a461f50f396cce16ccb1eb689c88a1a35160ae639372a98091cd99b6debf5d8ad61d34f76ff3d050f1c92c4b 0 3 0x2012600181270004149b002 3 0x900701800401e007 ∧
    K [475,450] (1 :: 27 :: 570 :: 2 :: 5 :: 275 :: 245 :: 351 :: 461 :: 183 :: 363 :: 429 :: 441 :: 14 :: 176 :: X0) 120 121 0x30796955d2e9b4b445c0193fdc8337fbadeca210fe45ea839fbe62b7f9edab0a59517aa73ecbbcc9fb19e80c6abe9857fd447fb1bf45b5bdb596127a47b303298a7e7ef7bc1ad2f14900b222d07e76ae37d45b431f13d9163a48fa57fca256a14f09967d6b40bf054e9b40057570f11fee9e059cb89775ee0e3a411b7f64a54b0d299ba449d593d49973ec181dcabb144dd3ded03b8ea85697e83b77b2bf4491932635f0242855427ee2fb7932bdc0d70f7d7525e9aef92c9fad4cc7ba640e2add9160718be2f42e0196ce19b7c22a3594c6202a1d582a72c20513560680d4ac36588705e66566fcd7e15399ece08f94f4fe6ae54c4b3bc43065a34cc4910a0c9682961baa8d24e5ce4f1cf7c1b476548ad4c50 3 2 0x2815c03f2000006 3 0x100600901f018056 ∧
    K [363,343,453,9,450] (475 :: 14 :: 176 :: X0) 180 181 0x580513f73922fa5381fcbc34ddda1913099b5c9027a20e86c8b1928858cd6eb76b535c6b720723f805c40598ee4066cbcde3ff359d991531e94d39f64539a2c2d3f639ab190e8f58dc12fbb79d5ba8969072d71fc7b42cd4a8b4abff208f727602284394a07782b9901b1938b7e6df1948643b468d09039cfefb52795b2f15240f7dcf54f473250c77e406f895142235135cdaa57ae869bb8b82e6af1b7e7bc1f6b790acfa05f53706b47ec7059f7fc99f743b5ce260df5c74297476f0703214d569f403994b65f39d69ae9120198a9f4bd7ff111ad2e4024916ad0e28dcc2ba70c3a56d40f91ecfffd238f9e449c1748451a08b69fa28addd98cb6ca5a4a9b7bc958f110880d2b2d232f26697ba6ed1e2cbbffdf71bf673944aff1cf05c52344d2af92af404273e4b2757a2adb275dd7b776deae545fa7b7bf5e 0 7 0x370000866400405c100000c4c030048607a0b4cc10c2d320790b4 2 0xd02b01902e ∧
    K [628,343,453,9,450] (363 :: 475 :: 14 :: 176 :: X0) 360 361 0x450eb2be74e04f56c47d2a01ef4bf3ba9133ddf5f248d0ee7135bf66958b1eb91de37bb7f70050fe4fc1e165aca97d0bb5221587fac96e0020d72c6a7bebc1412483f475d0c9203f568a2082318110ec5207c090cbad57c6da5a29aaad91f0e3dd6e8665a78dee6e3137523d553b823d028edb76128bbdf946f8d60aff50a044cc7539760aab2c0608d42552d454cea9c267def5ee36f15c47e8c191117a0102013e0b653e14572df9452394492df6047dd7e8ba2ca1e2edc68bc118f6668b9b5c85fbe8a354774547e6f0b56f2398ab934d6b0cc3079b02d1d092fe5ffd1cda2157a35f176092016298751e3754abac40d7723e1c12865347f80bc0e8ab9862bed2fdf263664ade65ec671f820ac506ffef4d22d18772222b7bcfe2565a10453995decb27190a35272ab142703e0f411422313f447964bce540e3c54c645de9bc4c2092a9f4e70096a799327b71 0 5 0x1b0680029c0001f8607a168cc10c5a32079168 0 0 ∧
    K [155,343,453,9,450] (628 :: 363 :: 475 :: 14 :: 176 :: X0) 8 9 0x12376779a314e54775a050a997653e1a346748fcf7487f6a0aa863fe84f93d369f8cb71b40ac482a6ca1acd8f62c62f136eced97a6f4f6357e1aa9ba198ce98c033ffe239e10aad913c7711bf047cc64d63d71d3ade916e47e306fea0fee40a45b09e1501ece2c4259025d7397cc3709b7c7de188b90ed0686b288a6adc56c7047cb0f2868bd20917258eb4b7994222432e8cbc2a9ed24246e4a2428d16d55c84cab5c13007e49e8a7295e97dac74a600256bb1b9f 0 9 0x37000002752740067000001141f4020607a008141ec0233043008141f00232079008 3 0xf10010f00010ef001 ∧
    K [343,453,9,450] (155 :: 628 :: 363 :: 475 :: 14 :: 176 :: X0) 28 29 0x55907fa61e55fbc5dce2fc97b4b0bf2006501ecba306f188c1f4d21c5f2ec2eb2ca13cd55d93ff0fdb495779f59cc0d0798a69c362806157f1f8a374bfc00ed304d2b9179ebc2602ef467da85675cc9f83901c9dcf8df6a16c0ddb19c87d937bc50490658311504a53bc5bcbaacdb2c0a8967511f646b867638168532685a2df2bb4f0e07ca9f9eade71a37bd897f55195bb080f0717392aa8b21a783d8afdb043b0b0bf00b9be3366539f50eedaf49e7354a18fb59d1f1cd7f6d38efc77f21e11694aa7cfb21146332e9ba9a76881e529eb148d5a75b362e38d091a0f53cbb801be7037c39d 0 8 0xdc000032101400a6400401210a90029c000010607a01ccc10c073207901c 2 0x1900e0f2007 ∧
    K [387,379,469,295,453,9,450] (343 :: 475 :: 14 :: 176 :: X0) 14 15 0x246f1e2f216727c640c079d6b393a8dcc25fb80c97340360713816d827096f52c51b9f0920ddcad30041747fc53d9ca96ec6a98eece2a4ff7a8238df4138eea288e2dcfb4971a46c3c341c9c5e39a5665628ac4392690cadb1501357a3f167fd3e52c0afe740b2dafbcecb0afa2e98a0842af7f542bcf469df1ed37468b460f8dbef6ba9c6f569aa1c2bdf714f06c883e61bb160d7047c50804132c630037a6ced85f52be7304727d820073ca20dd81e1a54680d5a7b0ba89ceb159cdc01ba608b5a074bc2192 0 61 0x370000024c1b8011300c0039c00000890000062532403a14c800e8531c03894c600e2531403894c400e2530c038e03100e2530803894c100e2530003894bf00e252f803894bd00e6c2e803894bc00e252ec03a14ba00e192e4039b0b900e340ec038d00900e402ec03a14b800e252dc03a14b600e252d4039b05b00e852d003894b300e852c803a14b100e24504039b4b000e512bc03894ae00e2450003894ad00e6d2b003944ab00e852a8038913f00e6d2a403ae4a800e6c1f803894a700ee80dc03a14a600e8529403894a400e2528c03ba4a200e6528403894a000e0d27c038249e00e 0 0 ∧
    K [379,469,295,453,9,450] (387 :: 343 :: 475 :: 14 :: 176 :: X0) 2 3 0x70da8b4f9fcf0f7ef5ab7b6bb6403965e8fb36e61a26f8cfcd64ca09b1dddfbc56c1324445fd7220dd0ed8e42344f9ce97e477a09b957736236a86ae2e3193346f49dc32246d117913eeb3ca9249cd080fe5564b9df9dda28a4d8070b0a3f2abbd29302711fa5ec868 5 8 0x4c030004e031002340ec00ba03700234024008914100224500008913f002 0 0 ∧
    K [435,469,295,453,9,450] (379 :: 343 :: 475 :: 14 :: 176 :: X0) 11 12 0x3471b41c0e88253d60d3c6d08b03de88fc3b2ae3600442bb2f3e624a032c83f5a43b101cd70f18ca927c7b59ef7c7faa031b84967e2b0c378b40fe5edf281b5d5807389a952d8cf291e747a15be88c6a1bd41bac21828877d34f0974806873c6aad13e2354e95a526a85a59cb6b28c2c7b48fc63d5c4a8ba836c152f191eecd086c20eec8e2f45a09efa95844d17765a0da870e5cd344ca8f8f7be5c78696e2f1872b4452317dd32be2bfb706d6768b2bc79aca698d14f0be010810 0 82 0x9c00000c9000003a541802ce03100b9c06002e914c00ba452c02e914a00ba452402e950500bf141002e914800ba406802e901900b2540c02e150200b8540402e150000b853fc02e14fe00b853f402e114700b8451802e114500b853f002e14fb00b253e802e14f900b253e002cd03b00b3402402d04f700b413d802d14f500ba93d002e14f300b853c802e94f100b853c002e14ef00b853b802e14ed00b853b002e14eb00b853a802c94e900ba53a002d44e700ba539802e94e500ba427002ee4e400b8538c02c94e200b8538402e14e000b2537c02e44de00be80dc02c94dd00b8537002c94db00b2536802e14d900b8536002e14d700b8051002e94d600b8535402e14d400ba534c02e914300ba534802e94d100b8534002e14cf00b8533802c614200b2533402c94cc00bcd32c02f24ca00b 0 0 ∧
    K [3,469,295,453,9,450] (435 :: 379 :: 343 :: 475 :: 14 :: 176 :: X0) 16 17 0x2ab22237290477015ae8dabc930b04cec5aaa57a5d0ac8d0819c87c48fd51485eea42ac33b42dac1a769ea7a53c2833650e6e12b246f2ebbf7eaea8055e54a0b4da3dd614c3144621d457605bc0ec71565dbbd70154463a1b5a187024f8e15432dde1bf7bb1588ed70bb2b24748bee96b6eb7229d177db1744da3fdc8020dfc0f582a16f828fd95a43933268340ec348376e710e92904cd7031875c425ffba81d475407ad7f275d6cc136e21bf80e5d2a9b12c7e94bd0f3cee3d9c66a2e7b174a617f9647a14d1ee4b20 2 9 0x37000002f1428008900000785424040e031010340ec040d009010854200421507010 0 0) ∧
  (K [469,295,453,9,450] (3 :: 435 :: 379 :: 343 :: 475 :: 14 :: 176 :: X0) 19 20 0x5ebc6a8d2ea1350d16e22d4817e52d1a4a98fc9811fb2f79738ea657c317d304a6778605dd6c3eeb65c1a024a6dc5828c99e1f8cb097146b305b30ef1131f649dfd1022b704792c12f1cb2af5e50c87356bc7e273ddd45033923fea3b8c72bba1716d5681c131dea7f2e6849da4835ef80cce4eb9a6e701a8d88584b5636672f5c38adacb84d15a48a9f408a3f7b208b8eb7fcef1edfd02b2f4cf372e5dce76aa89a68dce8b559ef9a06bcc0e1e0b75b2e65c183d8ae4ecd30413c3c43ec2ab644e97544e776f56e7b0bac384a01040a52bc448139eb1b 0 7 0x3700000418534032850b008380c404cd03b013e80dc04cd009013 0 0 ∧
    K [279,29,295,453,9,450] (469 :: 343 :: 475 :: 14 :: 176 :: X0) 120 121 0x385292801f06d78e8acd3b17963824ebee9e5bf9d4a9a2067acfb17f8d9e98c3a7bb9276852ad840a81505b19891e9958cddc9de757f144acaf77339a919178140c046747e2fb63923ca38fb80d96e160bc2bcfca32f12bcbcfe132b1b1effe7f3e8e9f8f20fc5b86200f9bdc51629dce45e3186580586c4f638433cfdefce4b82bfd22f2d7ab8366edabf88e3a43ce8c296365a94e58490bd70512a087f5ff09f8fce460a1bd9f453da3459e191ab328cc9b3765fac135329606450937dcd2cc20f165630a9f25219888f454a287aa9815736dbde9d1cbe50fc94a24acea1bbefdd0520cb53529e669d5dcd4d99f88d4de94f73655383fa9a0ad8760c745836b6138deecc340082679d76b851b2809f614af6f621dc96fdb4299606478f2d45e5165bcdc042d871e76416126aeaf657b36 2 43 0x901300118534014f01400224000193a5260025c00000b70020099c00805a7000009254941e095240788548c1e1d522078754841e095200782547c1e091500786c0ec1e2151e078854741e0951c0782546c1e0951a078a80dc1e21519078854601e09517078254581e095150786c0241e0914f078754501e0914e0787544c1e0909d078d54481e1d511078754401e1d50f078754381e1d50d078754301e3a012078 1 0xf3003 ∧
    K [29,295,453,9,450] (279 :: 469 :: 343 :: 475 :: 14 :: 176 :: X0) 36 37 0x177ffe07fbcbdc3416e902ab3c70bc24a4ae12878acfcda63cd463ac42dfe7d38ab14d56df57a4b21142fff97cffa2ded01958540966b60a9a18b6119cd52500aaf02c0b33e0fe1474bed06d6d63abe365493b07759e57fcf90ad21b213f7d920ae77098fbdbb0efaadd685ba610ebeba76c8aa6fd28ef613917d58054b9161a6cd322914ca24ba7f541c5eb775323240bc1727f0ebe2626ba7b03e33fc5317055c828c3866a8930bdd5cb2804267bef461f5b37f5c85bca5cd7b70b4eb347530d740499f7b98126a744895db364a331b598b2fce6d86f59b4b 2 9 0x2f001001f40000041000001854ac091d52a024754a4093a012024754a0091d527024 2 0xf4001049012 ∧
    K [295,453,9,450] (29 :: 469 :: 343 :: 475 :: 14 :: 176 :: X0) 9 10 0xdd444307195251058d814d75f3570a7d7fb96e302490a7a9e3146b7258edc22d3be915643639b11494dd5b96bb74f8a93b45574d7b8aa3f1141decb84c1d464dab72ad57b05d5a43b13975468f5be146340952b880bacd2215aec20ce8b7e9b055d4faece47b77c4986f3c569bf3d6345bd7b48b9ac49ea34fadd1c911c9ab15267e3858a3ec28c643d3679400c3a36dfaefb69d99c19ed437730b74ed55430e2123a025756fef 0 2 0x4c030007a012009 3 0x4a005019002049007 ∧
    K [17,617,377,453,9,450] (295 :: 343 :: 475 :: 14 :: 176 :: X0) 18 19 0xb9f43488de33aa02b65825c968ff4c1c2ab590a3812e4df422c028d7d1591f911957957476462428685a6f08785c7326b46780fa1123e418d85775c0ae2b409b62cae3c062e020c9eb32a5edf7e8155f218429db65c2adefe4d5f6c3f04ca9c7d50d1e654c7d2ef735e9a8dc84a8e5cc7f9d21b381a4266ffa493f0059327d00b9dbf64bca479e58eac1a9631fdf2656276cb8ba47b4ff7583aaf0c89014084b1206738269de61009cbb97f0ce9466a40a75bc9068e4085046ff85e40815e6cc5aeb4c03d31 1 22 0x24000004f53f0014c1b800c953e012254f404a953c012a54ec04a953a012254e40491538012254dc0489536012254d40489534012254cc0491532012454c40491530012454bc049152e012454b4049152c012 0 0 ∧
    K [617,377,453,9,450] (17 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 13 14 0x9ec3e563cca71f5242c8723e62b6620ee2e41640b4ff8b12f6db626dcf1819786f4785c8a38bbfa969c7a5d4de91e0e8691e73ef7427839439fb829b024f6e5726c2ce33ee375ad82348854cc79a5bc2087efccff0cff3e8655462dfadc6bc1557a3ba1c733b3483b51d09ce3e6d8bab84833f31be490de22f69d8c2e51a2a373a45dfdc0b219930302bc8118db092aa3f9acfaaae1ef68ba7ffb89e2f973331c69d498c874ffe8bb4b761ad50ba9d1b509db9ec7cd6e1e824 0 4 0xd4000006700000125504034954000d 0 0 ∧
    K [377,453,9,450] (617 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 72 73 0x4b99c9b54d4d93b217454b937333c206f293402fec99e2547ad63a29ef8d74909219fddce6c8b2fa8e03a8fd7a2dbdd5b7ab4b09dfcaf6930a98736d5c441ed04201daf219fead4f043450cf37d1a2991c988f856653e70a72e4a0acf23f022fbdd459be8b7e651d15d063972270fc06fe02de73425e3a3154bf109a8780b6becf3cec3636c825f3b617fa5e388ee44e5955a07ad92cb7d624382e4149ed0a68b59bca1b06f227a4c9c4aef976e54422dfadc378b1b74bf6d2058b7ee6c763e6dd041fc6316c65436fccfffdd766c6a7fba6b24970707305bd04ec746d85d2c01999a65c2251b716aba1cef860e7e713c446b3 0 6 0xdc000019503600a3003c0117000002cc54400a7000004 2 0x1904204b004 ∧
    K [617,245,619,449,453,9,450] (377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 6 7 0x9113c60db8b94d564e913ccb95f84a63df2ac7f4d71f87377fe4d17198fab68ae5d67ce215cb2497490fcdd2b7ee4c5b9c75195dc4035007e5f65ada0381b89ceb20cd44349a78cd6c2600c7785a312dc630957a46861091a75e47b5e96a4c70f0f088ca750c07ae51d9331d44688d4152d6c744171c8dac4ea559c2fa6381533720466804cce2ba27697a9ba3d7b7fc57dc84ff77e437216ae9c0ffc9 2 13 0x370000019c0080077019006dc06801b7029006d406001855460061551401890b6006842d401ab544006dd50c0185542006 0 0 ∧
    K [245,619,449,453,9,450] (617 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 72 73 0x88059d308a559279ff18402ed89d211c5991807948ebc6e0e9b5d3f7c1319a68a0296886e9410cd3ff0964c7f0974be99ff0932bfe044f31d54a6458de476786733852c0f67e0946443f81067aa33d82fe8a24196d5db6cc86af698c76944027c8a85413cd6adc7ca44b4086b0e515166581b5d6af0302c9ef62975acde8c94572b82a5bd460ba78b7f1fa16fa70ccf7036a631fb5cbfc2c4a738bddd61f2ec09fb57fe583ada1c460885f9fcdb853953a2b07a230b942aad2bb5ff4b2c9f98560d269c6752800fa8594faceb2b5fe0534d0751230e2612cd16fba7f5922af71034ea082509fe759f9df9c706caee8533bfabbf8f57150ae21b3c2c789a4f4716655d6f204ca 0 14 0x3c1e000570000019c000018b0b4002845541221154048dc064123701a048dc0a412350180488454c1221152048242d812210b5048 1 0xf5002 ∧
    K [619,449,453,9,450] (245 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 36 37 0x464fca49d91b7172e3826e12731782a6add56b9aee39c295da4a189e5332eca009644338b2e7e85385dacd33fda4e2b250463cafad244cd544bdfe99ba4b7a1c7a4cd1e9d346d4b6aa01679e94944e3a1b63e67664aebc7e1998499fb02ba5ea3e16b32d43d817a4528b69333982b005d0bcd1e2062c9b1d60b16a455f424a54241d79d36124589bf3eb1baf42c35f4c6b3795c7a7455d8d0c534df9b8a80906216df7294fdb27b706d948292ca4821f379dd2db37cb11474daecb1c6eb4b78dfde2d35f54dde6c8a682d736e04063b2116a7f8b9c2af0 2 14 0xdc0000049000004f151c00a7002001d40600921153024242d80921152024dc064093701a024dc0a409210b5024845540921154024 2 0xf70040f6002 ∧
    K [379,449,453,9,450] (619 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 96 97 0x4814dd0488ca5063ccb99215bd823d7eb60cb46c1f6c351f6ec52507d2db069b3cb13b22e1a635acf27203d8e4aa95c2e5a89df7250c7826b90323d1a2fed6ae443d55f5d5aeeb837bb3df8300ca06dd14de2b378efeb9a0417e8bfa7e5a6bb83c6d4d1af66b1a2215dbb2c80afa3d5a9351aee87759e434650a6a7d3248a16269d1fd750be1fcfa773663a8f74ee9099ce7d7c9ffb6dbf0b83a5425bf801da4e625e64b624ed5e0337d9228abc263f1d1abf41a5100dde1feac670e248e65f7b1d872195c2df1d7ecf8d848cd4256a8c594a42de9cc063440d03bef7225cfdace3749faf4268e1e37511474bcc984f37492029915c067c 2 23 0x90000044c03006630150183c3a40107078002f40000ba7000018d406018215500608553c182154e06085534182154c0608552c181303a0604c0e41837019060dc0681837029060855281821549060855201813038060 4 0xf902502302204c00a0f800f ∧
    K [245,447,449,453,9,450] (379 :: 619 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 20 21 0x3d462999ab2a840623894a43698bcb6a85dee8179f66b9baa1da6d479c1653f36736748c2c60242121691a4ecfc5112ccfd98775f2f48f79476032318462b36a14de16855bcad344e83df5e1abb2ae69c5e3ed7cf2ff7e2a1b4990e9916304a32a416432288446c11e554983955c6b5aa1221a08ddd6bbb71a6d608c4747b41f791e592b1c574a6f4a8cfba516928c1c19bbbb608128cfac49649c854c186d444d07cfa90ee291a8fcb5fef96226ac5ba1bc9d8879b4d8b12d923eb1df18b8b79c28d101d32551765b78f708aa5c47c5f0a94a804583155bad528c 2 8 0xd400000970000089c0080117013004dc064053701a014dc0a40521551014 2 0x4e00404d00c) ∧
  (K [447,449,453,9,450] (245 :: 379 :: 619 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 120 121 0x29bf3af56698fb39a49e382cd7f5b0f3aeba77a0bf7a2fae3d0c9e5a38209d7607ab6aab5385e6b77b847ef2f28a96394253ca3f41573ceb91adb6009c98cd41e5002df5034e2433098098f81733b2b6b3eae005b22f9c0140d7d7508dcca7d4be7c71152ebaf359dd11f0c97e2e73721d423dede4c79c51ad5d6e3e9eca6afbda5c2c0ed5b820fd673ab3837bd132e47bfb64823a90121fc54790be5eff7be8bd08ed9d1adab7fc0673049c36f033c36269b4a636df7d807520b28ffc9663f92fb2b9c3cbbc047134ee55641be305b4c8657174d1a67a9dafc3eba62e2f36077b1c990aab65399aec859d492f13f297b056ce6def05744e5c4e2acf64056f47887b13df827fd05901ade54ca6192b806187240d084ea2e5783efdd7ea67fab697e16a42d8a4784f 0 6 0x9c00802170000021c5580237019078dc0681e37029078 5 0x2301e0fb0160fa04004e01804d018 ∧
    K [279,23,449,453,9,450] (447 :: 379 :: 619 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 2 3 0x24c299ecd7867319abdd32e6a6a17755312984b21a727b533cf7b31aabd0aedeeb2ec97e5394c3438b26a2d885ec1eb1e2f33ebd471e62039dd4f31b885a23fbab21b84f36448714cb7781e2a3c4e8e857d1aa78f98e923f744137615d5da57ce3445d5109aac5c3ff0869f5 3 36 0x9c008006f55d002a80dc00a155c0028556c00a155a00285564009b0090025d56000af557002bd55800af1470022453c0094142002bc51400af1460022453800b7143002dc06400b701a002dd55400b7554002dd54c00b71480022427400ae144002dc52400b714a002d406000b714b002dc530009c0310028414000a155200224540009b03b002 0 0 ∧
    K [23,449,453,9,450] (279 :: 447 :: 379 :: 619 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 30 31 0x13c3346bda72ccc3e0d0b0eae6976691ff6694fc30c5cf3b75ccb89423c186e5b4797fd0be48f49729aab497d685ef5b4da701b3d029cb7999c2d46bc45faab969f4c3a4f1c212e2c3499152fb369ec02300e5ae63bdb737e8bc0fa730ba8fdec815d97ca878d384a2e2db73c703d0339b3f8390348c19fde09682c4114d9d1bf64258230734a25a02f4d4e3c771e8e4cc17d82d9d19efb78dcb68ad96b638cfe559962a7c67d51a9f34ecd87df2a902c3b70906a9c5878dd503d0adeaa68e7074226f900fe1bdf1e41af93611927ecbcd1b1fc 2 5 0x17000002242cc03f501801edc06407b701a01e 0 0 ∧
    K [449,453,9,450] (23 :: 447 :: 379 :: 619 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 22 23 0x6bfa1c50127b43bbcd2f36308bacc906e364fc4c5591cd1135548658775631bd2229f7575a76e7d7783b596627babf9fd6db30eb4b4a5dbaebf96064ef10fb7d28e98d371a7d71d33939a4884616afa8a1077edf8324c946bf7c71e6fdc16aa4d9480840d93dc61c56059b99fcd103a97faadb32fb509a82472bc67243a04e402968ef78a362da4ae62927be10ef0a9d90e9d480f483ba951e3ec7146efde10980db48520fcb089c94266f457b9db2409699f296d2bcaadb24b4ed903381e5e8fe592944f4914775e15aca8a8e2ae13ba31e0678889085dbdb 0 9 0x350000035c000006a1570029c000004155e001dc06405b701a016dc0a405b5018016 2 0x2300304c003 ∧
    K [5,3,619,453,9,450] (449 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 120 121 0xa0ff05c5b2c3ae28f20cbbd2cf580a1aeab9cc36be6aaed221599def17ce254618709c78e34de044bc91e11c99edc3459466a068f51635b482fdd1700799f749ab8004c7300c908f3c29c25d0fe1760bbfed4a7c52a5458092243dec1538d6cf6642a7ddb5462b298697918a1fe3ad1007c0d57218022f841684b6656ae4a4b466aeb369c1e34027a76296d8902b95b34c00fe98617a503174534810dc0fd742b27d3d1c0e9eaa1381d39940bac9ecc93dfb8b84519f1c141110b323417d24585cf18a1639d7a409b94b3865431e913213f0da85075de2436771fcb4c2b7bc4c9996fec385475aa8dc9d1fc1bd172114b0dd62165bc858e8c26e24451704f3480a1b4bc2b0041c 0 5 0x3d00003bdc000035306e008040000b4355f078 0 0 ∧
    K [3,619,453,9,450] (5 :: 449 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 8 9 0x777a74a3c818af570bbc9b0c488b924755bd12caf8c6c2cea0ce3624041c81a687ae9a2ac6dc274c07bd1f9feb13082c88b3848402ee49d05b3d2fed0378be443f134cb881639a0f786fbb3feb60bd2f963c23f5c0c3ab5c4ec1e69cca92bb2d335a5edfb497b520d4e6f4f7bd9dcd0cd5649136adacb694408f93f1593088a56eac861bd0610a4650c2dd22453d2d17cd0a78a 0 1 0x19000001 2 0x4f0010fc002 ∧
    K [0,619,453,9,450] (3 :: 449 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 5 6 0xb207cc65903afb4ca0aa2ec8d04ae17714eca0b498036529ccfef5809100afbf6a29391af3741c2c140510e22232602500659828e9748920a92576c171ef7d769690c8e4b04976d3dd1e701b5d5862c4a0211b342f53cc454fdf515bc14f70c8752dccbd4ec9d84bca0a6fafca7cf76b90f3d11741b2603f52bb6555d4a9326cd9b93e005242d53a7d 0 3 0x19053002641500059560001 0 0 ∧
    K [619,453,9,450] (0 :: 3 :: 449 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 40 41 0x45bd825ac9c2c4713cd80f834d81dfa6fd2ae2b708a72bab7063efb7793cdca1e199e39e8355526afcc1ee8e87d06dfa62a0c62d1ac4f331eba7157d92b3a317262488441f893c2afe859d761af06c1b95b4da18ffbf4cc21cd34a6973f2349c8f3fdc586e7f2becb67add29e807b2b1853875038c71b0d31377235ff36149230b8a509a5c79885bb4935ac458ad647614d3999bda08d47fa48f12e143bf0b7c936ccb5c615ad9667eee7a770e8bf689f9821aaf45b39b48a7c6c6b797cc8eb2bb47fded5170d020ffb2c4df8a4b2e2689f60c875ea598985fa09ce66429fa1f5783892ca2d4a9655 5 4 0xdc000016c5620016c2d00046561001 3 0x4f00504a0010fd00c ∧
    K [11,453,9,450] (619 :: 449 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 5 6 0x1346792ed9b30349294735ff18d509145e3a2d6a72fe9eae58e0a9829af4351a40dcb781635c866833822e879403725544dc8252e88c93993c762b67ef19dde080c7ec08809d3b0a3c4e19ec6a340ce180849248abaeec1f896bcd0522866b36ffd155799a5206e5c64fd0ec2f205e50f0ada58b 0 1 0x1300c001 2 0xfe004019005 ∧
    K [453,9,450] (11 :: 619 :: 449 :: 377 :: 295 :: 343 :: 475 :: 14 :: 176 :: X0) 16 17 0xa00fdf23ebb37499ed7b19b9623eb95583588c74895598f366781896536d0bf57c37e03dd107398cdc0122f6e3f2f74e693af00902b7cd52415adbe9f5518be27bd163e839a1c2cc3ca262354b3eff7b6ae8885d9f0e22edd22828d45e118c6d68a89ef2c14d26fe1c78ac8a82f6859de9749a3e1aa7972a2d82f2bef84dcaef833c46e9ba6fb9d2e478ba4fda2fe109e9f3dd1e091879454fbcf4f1f218356740c9c32b35ce7af0300ddfd06d48f380431 0 1 0x1300c001 1 0x4b004 ∧
    K [363,249,379,327,9,450] (453 :: 475 :: 14 :: 176 :: X0) 24 25 0x22dd3c1d68c6061448578d7e0d06531c9eeea95fffe71fcf6b140348957f936636407da6d5fe436370a56df7ed5b4057b47ff3df441a5df972063d23fb3218c0851485459a46e75ffb6caefa168d29485d244ca161665fd138b3032c0fa1a3b9eb5cebe65446519d73803c2df8c3f1beff59a69a1f0bfc9d0bb7d84f3a53458ea28c0173cfacd7b0eeb82dc2f09302072eebdfda9096d76abcdc8bd5e42e1f28fc46702db64f90c7dad0e5885574329d9d73169557aa0e7d7a3b7e4d332087bff6bab8849 0 35 0x1315b0044c030013715a006f400003170320039c000025056d018d40f40635003018d4320063556c018d41fc06350c7018d4084063556b018d4318063505e018582000635159018d4560063556a018d55a40635024018d55a00635025018d559c06355660184c0e806355650184c0e40635026018d40780613038018d55900635563018 0 0 ∧
    K [249,379,327,9,450] (363 :: 453 :: 475 :: 14 :: 176 :: X0) 13 14 0xb8beff5b4aa14a562f9ec9d3a0df0976dfa16a606caa65d80a0c550f43893e78ec2f485912f987fc4d31def5741d506951835d0dffebab34f298419a49dcfb8da0d8404f14d5b979f59331c3b5954fe6f254b85b4ed06c893e6978843dcedce701e488ac93ede641cba91a62f1caa723931431edf8491398f35ba2983827dad21165a841a0884ed92592483a97e3655037b9f1af9015a5d59b37b76107896862ef1aefb 0 12 0xf400000a7000004d4090037502500dd40f4035303a00d4c0e4037502600dd4078035303800dd4564037515800d 1 0x1c004) ∧
  (K [443,379,327,9,450] (249 :: 453 :: 475 :: 14 :: 176 :: X0) 120 121 0x38912be6e875ea68e52be85f19446f68fcae2f6697108507fbcf862f48f34ba89d6f810ba8f1d7cbcb4b7ade4c2f36d45df93dd12a7a0f239739c11fb1cdc9747afa147b62750c9d622f26e57fd414067a2ab68a9919e1dfb0e8f5461ce67bf5914894fbf54098e95d3394f6368fc90dbeab209962d3493444956042739945fd50e8c73c029132dfa772493fe3249acbc8b1ccf8fccdff4d783e3ddfee7df16b02e90c828fcfb19a105a1c98c1dc5dee87caf2fcaef01e05b579cdb464d1101f0691328b23ae869ea28d23155191fc4ade02127b555ad5b0500640cc2eed93f9ec187b1480d647b3e2fa46d584724259ed2dd86dada18a8fac556d91803aad 0 8 0xf4000071300c01f5c0000f630150154c56c07d303a0784c0e41e13038078 3 0x1c00c00105c0ff00c ∧
    K [321,379,327,9,450] (443 :: 249 :: 453 :: 475 :: 14 :: 176 :: X0) 120 121 0x4c2ced7d6a5ea8b94a077a86f63738ec07d3c0ed2c8ddc2e05e0d1fc8c03664c4f10c8b931e76e89a6b8eeaa04858764887a4ac9604b17f10e2aaca99c96562824511dc31924cf499f0a58648a73978f5b1b3fc2977e7e0053ef8c0e431a340f53597b3031b6cb9e77b54c51849eb6d1b4ffbe0d00593440cae012fe15ff590d5c9a4cc1716529ddc0e1a06d3fd7c7434a94c430f1d1a850904a10b569e4d59419f387fb3cfe449cf7fdc3431c42134054e0446f1a9038a4b77b47d9ca9a549b4e07bc58b65d2e3b532b8b31de4937f8ba2cc46e369e7593a9fcf653bf5c092330ca06673ebfaedfe512896afba29d3e369e920bbc1d22873eda807011dd13e709220b935a17cf3ce 0 9 0x3d00003ebd5c405d7000013855c01e2156f078855b81e1303a0784c0e41e13038078 0 0 ∧
    K [379,327,9,450] (321 :: 443 :: 249 :: 453 :: 475 :: 14 :: 176 :: X0) 84 85 0x2220778bd4e17fe1bf5504d5447dad66c5ba237660a7c10be2e797209e5a34aa16eb8340835cdac55ccc86d808e47968d7f28ca5c9b61f539c4027e1e070b477efa02d51910b5dab473e82c790290b65a5de8ccaffee57dd41b14fd690b7ea09e12fb2a40843210e5e3d820bea710bd555c4693a2daa6421c1fe1cd162f24b34b7299465cc8ec4f616decfe5fc1c481578177e0302bb075af8adb99f6c777b1c9b99187cd45c3bb57349bdb2517c8507a59e6e28434ff9b67e59d69baf863f0af955571832dc6302c5e800ba910e1b95397a19510c0ee22f2a48f28110e863f825c43e690a3f4265444db31248eb48c1c3036a8e4671f81a1a72ff60149a7c90c3c5f747125ecab9 0 8 0xbc19801bd00001a6c01c00d7000020d400400d303a0544c0e41513038054 3 0xc01c00103800f018 ∧
    K [265,23,249,327,9,450] (379 :: 453 :: 475 :: 14 :: 176 :: X0) 32 33 0x4045fc1a9265547c867c1351f8035450b0183b716109bd372a1d924e784aa93714f35e087dee822b6aa70f0607542b20c33a887d4415d96424e358cef8fe71718c034bd596343952e77adae389a3ee6e28be491d1a40cefe911e631fe369b4c8b500f9b55b63518ac497478b1fc6f42e1fd70110639df939b486c573057f4660e4fc47a5fc64007a5f32c57a15615d26a5a7a4ab63012fe6310a2b625fef551a5e9bfcffaab8aeb92e3bb28ffd787c2f4f5a7146025d535cbe4ddfe5df7d4c2b9aad97fc97500b9240e3c37240bcbed0cca4463f34f13b98dc8829eca3984ea810655de9923084e401affc3182 0 15 0x33151006dc00003410100038c1dc00d9000004e4000010d57200dbc578082f15d020d40f40835026020d4078083815c020d40900835025020 2 0x2007050007 ∧
    K [23,249,327,9,450] (265 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 480 481 0xdacbf2ab02263f630b56e8a79ecccab01815468e959fae4f1290a30946d68d9aaa64bc6ffa1796ae6ba33ecf4a928c1c2c2a6f482ad9672d81e393bf74146b9dbf11d63ca5aadd6d079eff853f9ff84078d029c7f99e62589d09ff95d522180dfb126f5cfa3e6e5461ac8ae235832bd49cd80eb0cf94fb7a5dee4f6396ffa2cea5255edacc1c645b827bc77d9f361950930de0a09e9ab6c57f70e22154ec55678a037d6508054621b1fe476e9b3e106606f3951b7bc956a0f280d73e8f47a55a7473994caad8cdd22019a91693d6e66792a364e52b0243d37655725cd9b7d31fd55611ca6f0bb2692db572e9c3a4a233634d8dbc17e47f97c2d8161519d4114cd1f337aaaf7ede8904f906665d6ebba6ad2fe97d1d383da9de2d6b27558b56da0d74a5720abc8a476dffd3fa85f8b17b47bf6ebee74c746df36aea2 0 13 0x370000518c1dc26e708400b2400027d70320fed40f478350261e0d4078782f15e1e0d409078350251e0bc574783815c1e0 2 0x5100e100007 ∧
    K [249,327,9,450] (23 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 20 21 0x48e498e729a102167599dcc51716e299d520d1c79534676a030da311df0e5e55954e0367cc90671c97e7cec8809d7d45876bc7628de8dca6b67c7bdf0200c5d36cd20f963d8653dd0b3d576972c357229cef5d27b835a31d05160f1990be6d9131b20b30c17c252b492b1d564b2b39ff1aaaedae5a8f278763f052927666fc283f90c33806512c77fcc0e31108bc6add034609d53a1200819f8325c2265b7677aacbe03dfb342bc8779e64a6b3e76e4e122d7326ac0b7adf37609c7 0 8 0x640a800a00490029c04c00b503d014d4098053501e014d40900535025014 5 0x200400300510100300c008001001 ∧
    K [241,447,327,9,450] (249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 36 37 0x2f9a3c81795f119c18a3b608b947aaffc285445e4dd96514d3b415e19ffc924e902dfc03295f0772101f26ca825641bbe39e58e42f6254aa543b33a905e91634ab3dc13b30a8e637019a96a4dac5e3210f7eba23326249777ead06ca13737de26f7eae97c74fef377bd53863a483ef7930e81a3f69afb2a77ee81b5b578f1422cdf2517080e265411c72033325825f30abfdbd21e25c29ac76e928806c7fe51fc040a07c6dd3b8f14675da38ef464bb222660d7dfc1c71c4b709b118bf59e4f38d2f04456de9280abdba966a93839f5fa53c2369c745e86d1aeba018bcf55e1679610446e360f316f936b380a728263de47185a29 0 2 0x24000021700000f 13 0x201405000e01100300d00100c00100400f00101110500710400705200f10301000f01d102002 ∧
    K [625,447,327,9,450] (241 :: 249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 84 85 0x12c042eb56cca7ea422cd4c1a65cee7962f9676c910ea2b6537729df007f950f17b63246c6701ee67f10c2f844c7e19245ecd091e57c116944759f2e40e03cfa1dd35d4faa11106033fbf434fa1cbcfc534a6e0f9a89d7a29520029521c428b1544dbb361ab7ef39491a1f909b38a286b70214505b64780392da4c907399eb8aafb5006c13f797e6e0a20e8446463afc3eef0b009d325927c00a9f45684cc53084756609dfaabf09b75eb3dbfdf484c4d476f9734e1a68bcb998c2df25f408cb1d8fed2c53c0fd033c0e52ab9d0652464eb7b1429bff358db0833763deff96028c5bec307329ab95f4123ad1a8e713183410c09d60524dcf2e1ecf53deeb0f 0 45 0x170000125c04c0609000016816641535598054d565c15355960544d6541514594054d564c1535592054d564415135900545163c150758e054d5634153558c054d562c152d58a054196241535588054c961c1535586054d56141535584054b81c015330fc0546960c1532582054e96041535580054d55fc153557e054e95f4153557c054d55ec153a57a054d55e41535578054d55dc153a10b0541d5d81535575054d55d0152e573054 2 0x24008106016 ∧
    K [279,447,327,9,450] (625 :: 241 :: 249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 32 33 0x4b83447eead68c255141b4e5d9b603dc103be5cdc6d75ba8a750306dd896a8b329db95b126a7c468c9a92646273956db3b000964b9955222d73e13be97cecd803cd6d8494fee52a5ab153dfe492144942fea035421ed902114ae4a63de0639c84967ff10dcf6b95184b107b5d0293dcd7664feff14808fb90ad29623134cce5e52fcd0d81c346362e329b034b9e298dd4d93fc53e16ac2e198196549e1a69fdb863bbe591724fb0e8a5f30c3e81c0549fd7d7b3d85899af2601877cd4b84ff8124fef0662c43dbfdc9d42c5ca59fd1139137 0 12 0x6568001c9000006644e800d700000a9d67c01b159e0034012401d701300485674083559c020d566c082159a020 6 0x1c00700101902400305200310700700f009 ∧
    K [447,327,9,450] (279 :: 625 :: 241 :: 249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 10 11 0xb99383d1a4f9276c8636dfab68676858ea02208492332dc566e9819e007ef075723a9a0c79c8d1871b4999ce45931d3a65695e4b6eaf225ed59dbe5851730f4e1503c4c825f862c146417f162deadf3f230be793672fd8f4f64c4d31bb7a2849d73bb806026a11d466b3166366ff6615b1b16c2d20280b53351fead0bdecf1d3b6e005ff3f94f1dbe674836cd5ba3e9085 0 1 0x1b5a1003 5 0x200300400100100900f007108003 ∧
    K [611,327,9,450] (447 :: 249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 31 32 0x7d5c4c2c918fe062f0c4e953609614c7f649151c0330831247f2f97eff7f2ff7c82813f934cc7f0fc193e5f1c9fd128b492047e3f328fd1e1f0f803fe268099826862f9fc7e1f30bfc83860f87dfc9d608947c260227c3e3f2a8048c19908344c1939809220e13106424600afd0a2512a043ead8627d325b18af87e041fdfc0ca58927cbf43cf97f2a118078602614fb14d6261101d0a41228ad9241149881c51068fc8243088094a680220442092fa8ce61f091941026af891d45f798a41e3e3f8e8a66c012441c360082c5614428fc3e5e0082c1c31 0 4 0xe5688039700000c9c000006a055001 5 0x3e01400101100f00310a008109002 ∧
    K [17,245,357,327,9,450] (611 :: 447 :: 249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 14 15 0x285467036d9ddd623a4e587654bfadd637c95468bcdafd541b869363589becb6d22b88bf5978d4fafce4b0495ef84fa6d325342e5860cf08bccb87d6921b0ba2a6f358a9ccc823179277b333d29c994ea5925b003c59c418d18c3d9b3e8955e5ccb3e43bf4a6494a5b070bda0d7e5fcc2d4d12863b60e3acf1fdd64a1897ad0ea8ae30bf4f4fc092ce5e843b54f0a7f91fa9db39fe4a22598c047d 2 1 0x1700000e 1 0x51002) ∧
  (K [245,357,327,9,450] (17 :: 611 :: 447 :: 249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 60 61 0x1ae39e96ea3e2418016a8c06e11716fce4430db1cd0df6737a2e8590a777b5e157fbfe1b5b6650f06acb9b5e4a54f6bd7d40df48659a457f277b29b46fb3c641bb777a7655d2920ff8d345d1191fc4cff5ffd055255f6900569e936b89d4b33503ed9ba07a8839b14a96632be6cc0d1a864a53940bbfc3890422db4c9f248a1eab7ebf504b65af91125440d15cc9c642032123210718b899333aa43beb2a293ba29f8d3392c8f029f619718ca8862aaeec04abb494d44c2605c596898726581a3f0e73619f0eeb217d2056264c8650acd822a087646b0464ece5efb71b239cc2591566ab266e73149c1360fbf0d6e855a9cbcdd9a034eb7e4d74b235f8257fe9182ca4af32fc9811009020f4dafaafd945 0 3 0x370000049c0080127000011 3 0x10d01110c00d10b011 ∧
    K [357,327,9,450] (245 :: 611 :: 447 :: 249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 60 61 0x20b696e96faec72a225dde6032c4151f4a819b2edb3dd0886fdc3e6458c806ed91f059336a0a249e03dd13402e6051715caaca8cc194a183b50b0db12a5fe0082b7412cba2ce1c8b8b40b0926713010789fdbe911c70fe3a735ba602a148f3be061fa604ece870506a32e1d1248897718dfdc5085f544cc572d977519ab83d24625a9ca1544048e116628aea77584a9ae240cdafb01c353bfa524c3325ee8fbc40035eb6af510062088a65a701fc81fa13f55975d0b38b715becb7fbb8ed152173c5b404c34217b6881f9b9e7c5eca7e82197e72593f52a6ed96a4bee45079e20e837494126a6368 0 3 0x17000011a855c0127000004 5 0x203400a00400303400100800f025 ∧
    K [321,327,9,450] (357 :: 611 :: 447 :: 249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 17 18 0x236a17917690983d408cb760b4e6bbbeaba926306ca337742cc2b391a67bbde4d045f9769e493c60ec7f81b0adfe5f2667c7c630ef083340aca67dd3acbe79e62d5b5b8ae013d63d9281c5eaca838367d75daae6dd3b4c1997d441044f06b96653df92d8217e34fea9ed106d624efe83f0ff2e6ad2afdd23f776a75b1a70008b590dcc6add19cef1e26a445f7d33bb8bca36d1d5213ed8e19a8b612148efd3526c5bc45a78065663ffa4ce795bc9da3 0 0 0 0 0 ∧
    K [327,9,450] (321 :: 357 :: 611 :: 447 :: 249 :: 379 :: 453 :: 475 :: 14 :: 176 :: X0) 4 5 0x25c0dcb2306c4d40b4e1b6655fe746838d61c3bba3466a6df4a09008001a236e84264f478f1627b57c6dbe5a69ab080ed4225047f4ce545899b6458825d32ba7aeb7f4b5cdfc1c400b2267bd6afbe6ec475b6d0a7339310ff394c67d03ca65662fc579fc7518ae31b92010b5c13c20fe80f91b53 0 0 0 2 0x2002004004 ∧
    K [1,4,7,9,450] (327 :: 453 :: 475 :: 14 :: 176 :: X0) 9 10 0x5af3e80adf9ee294f6697d91be52ad47990645e7906666e3d4e1cbfe321a38a946236ce2e7d3ffe45599f2b074c209414f38a1e32cdc757472aa1393776b29037cecb04e57c23bbc9397587172bc3296c062978769bb24a045388fd2fe2683779ec5e7463829190bca1abab41884eb62696b16deadc1838c885292fa6f150e295948aec012b5798671762832acba66b094a6719b2cf61cbe27ac1ffd42b05f95e370fe9 0 9 0x101f009056a0024115f00904368027a5a7009e9698027a5a50098569002415a3009 1 4100 ∧
    K [29,4,7,9,450] (1 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 2 3 0x5027bf504f721f0b00f487620e91fb69ef21bd650d267e75ab0588423827dfb9878dd52044097fffd8d86586a73be2b14cdf2bd5018a9f019821a64b5fada9d7b1bbce81baa0bd6d352a1d911d93b58e2726e23d469feeaded19572f2 3 41 0x2a00b0017574000a15cf0028573800a15cd0028573000a15cb0028572800a15c900275720009d5c70028571800a15c50028571000a15c30027570800a15c100275700009d5bf002856f800a15bd002756f000a15bb002756e8009d5b9002856e000a15b7002756d8009d5b5002856d000a15b3002856c800a15b1002756c000a15af002856b800a15ad002f56b000a15ab002756a8009d5a9002 1 4098 ∧
    K [603,4,7,9,450] (29 :: 1 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 8 9 0x133878215a2f386f916de973703bd3fb91739ca0e40658610ddfc5001e899eac0c95a853f9efce713109c6983d76c65f6d732e573bda7abd26da9c76fbba5cab5c53738738254e8c1f40c1de849f404141de364d5cb57db86f87ea0200d527a830e9fa3747243675fa767b4aebee91b4f6b386632760873d094c205feab3860640849e985824f456ca27eeb58106e7b8a6bc802ad1eb6163f9e595 0 9 0x1202d001f41280157051002e040800420520018575002215d30088574802215d1008 3 0xc00200100310e002 ∧
    K [2,4,7,9,450] (603 :: 29 :: 1 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 4 5 0x175206607952aaa6e4d8364db51041fd4b78368660cdd4bd9db2e73c07230f02f4122f0a4c74262ef03c2aa4e64fb435173594e48d12e0aa08e43e9bf187a6a07888a975d894afcf0ad8d03ff5fa6c77a312a8fdb5b535f150cb25c380195a62cda650d5a88b4ab544 1 5 0x25d8004082dc01215d70040975801215d5004 1 4098 ∧
    K [4,7,9,450] (2 :: 603 :: 29 :: 1 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 84 85 0x1ef2647825bd4217518a44a1406262c687066e987671109fe59c20809a7f619496a81a1d62a263c542c8c955d31f9ea6cc2729a5fd73816d0883ccb8587f8b2ed7afad758c666735e124e707b1cce1a39e76c3aae5152330b13108f983cde3a6935bd1b3330c01b6690551de387c5cfaef0401a0de200107b2b313629034a3ea262dc3225d53910d5d6a182da7bbf9d39579d7e25cb85b27080201f084ef3415443a97f987b1df417942ba22c09e97482fb13f55e9ed563c95dbe3739dc0447796c9f9e217146451ea8e0a86ae01693790fea3e8892e3d453ac7a1ced740812c0bf8386d28bc76d5e14c9933d05f3588eea539ff8 0 3 0x3d09a0101013c043d01f010 2 0x2044001016 ∧
    K [441,323,437,13,7,9,450] (4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 22 23 0x4a7f90af8f2313a4284076a8d101fcafc3010970cf23823589eab172016114d3a3e67dc3149d2757d0f46c386843183b3fc1e5c267fe19c516e9a75c6517581fc6f7f4531041a78fe79a2d02b9eed24ce8768c44604b150c7cc84dee9f420f97b569544641835f9924b824244f264edbf1e6cce2ee74c2a307174897c3f40ca0467d421e538d6b9dae0fa4914bbefe2ce5dce7cb53c929d2f3ac96ea645044632620ed7622bd85aa16c88337fec60e3d19d8cfd03fbd6fe3803f0b5ca33a720aaad45c91af8374e875bbc0cf3de843623c8cfd6bfb0d2a8e 0 22 0xdc00000b11680036c00401090000064977c0219000002c43c00241000002c459c007d5de016c45980589165016f577405bd5dc016f459005bd5db0161d76805bd163016f458805a51610169458005bd5d9016 5 0x700211100102500111000410f001 ∧
    K [323,437,13,7,9,450] (441 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 4000 4001 0x2d3d492867c057aafba19d459f2c5198cbea1ccb4b6cba7176186903d87de4bd9965f70fac2ca16cda2d670435e5fb4a5656b84611270cf177ccb3a08d46cb040fff77cf14754afa2c1d7ec711629271958310d17d0b09b784daca61fd7c9e5f8c48bc3acbe9fdc018a41f312eb5971f6bb2f39b4fd17223e1ab515bb96766f49abd6e607d6de7977f03cce55df10dec6fc045aadd0d20b077f39c856c25c1104ce65b39ff25aee5a8d9e313feb58bc1ca788de7fdef56f9ea39d853bac17b2ee5d66071b7adf65d5dc6d4e2026e24ba4f4ebd64c430a521a8f5c29bbac120ac4c28957b5b4809fb50a9e3fdb75903a117dee959dcd79edd6ebc9ff8de8a4f4c0daad0ce23c216863a97667cb554a8d70769eb951faa73708ecaad0c64a856932e76a8a30a45328d2fdd72139f09843b7345b0b7334da23184f0e584b02c7055b89efb90d5c5d71b7a7eb94b8c6c72deadb52ab319b11382391595f2adafc05395c5d388803d9f8384fdcc383f385f85022df9d1b5de4eb675fe2024f6a75e 0 18 0xc45a13e1b00140d240012859000094840015fd716930ac578cb331167094f458fe83d164fa0c459be809165fa0f458be825161fa094583e8255e2fa095787e8255e0fa0 3 0x26457025401112167 ∧
    K [617,429,437,13,7,9,450] (323 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 2 3 0x467f07c208a43620c00a0f3fc611aca1edc9542fb76bf0a3df3427fbc942c30353ad5c59b2ebb5a503024a8d99fe561adbb9b357ea0fb59c354704171ae5a4364e8cbde91ba5c00bcad9868112ea6bf9365b0a3887156ddf4c58de6ebfb7b7942c8726b 2 4 0x5d798006116a0028579400ab5e4002 3 0x114002025001113001) ∧
  (K [159,429,437,13,7,9,450] (617 :: 323 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 28 29 0x7d8c1f6bd0e9af56f10b1a4a9dda5cac9dc51e7ff92f4af7b0e1bb6166e8b705aa695269037d46fbecdc2a078e519544528a814f78bfb110ceb9e352f70b8f4d51483e4e7659a6d47eba5afd8dfe681361675c06b58c28b6da8abe1f8ab3edbb915f5922ddd914ca93b462e09d907134c74caa04c8d2e77cf8a88609d00b34ba7362ea6379810f302a2b218684466c76f20af180ee67de79cb402c2e320400b9bff14e41eb930f0410b6ff35324754c7b2545246d7c3bc4086f4f89a9c27087b6b0f1da55a605cc2be4f8a0fb3afc930ef31 2 5 0x370000049c00800a7000001f40400209000008 3 0x100c115008053005 ∧
    K [429,437,13,7,9,450] (159 :: 617 :: 323 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 720 721 0x98505e109e1589e223eb4494206ee2283c399443fe8f4a6557def5956974961262e849967ca2b7cfed60cc7057a8c629b95511cf193970e1458f8f2a0051787b6bdba0fe876433c9de72c9eb5ea3153842b8cb77c97ddf71d3066f01a4fc8e978a4497939b380196502371129a2760ef7e246e870db85b421ec2b3c20486275d5e06da72cd4cf63fc36f950372ca95d26e5ef9ca9cdfda7e8c952799edeb133f740900534302210d647da60942516c9c1cd97eaea41c093b2e1f51125d78e44c91af6607694045d41e9d71d790a158774ba387729f51f562ce56b965daecec5086bc10798d074baffdc71ca274ac3ba965b90c0ed4eb63642b77bd033943e5eac0242dd5b22b9cbaa9250bb5b21095a92cbe74a7295ec8adf50d91073bae683c345ee4bf8e9b33f76aafc9e9a302cbe8949c05c25c3a4babdb7a0324ad439e213c3ea7036638f763e2d9da3006d6143ca5dffcac3a6a 0 9 0x150360e7f40402e490001213d7a01a210000135c5a4155d0070775d79c04e700207b 8 0x2601311a09211907c11808f00107211709211607705308a ∧
    K [257,437,13,7,9,450] (429 :: 323 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 16 17 0x84ee90d7ae36df1f1a9a71adc7a1f1bca9c8dc8dfec944f377e6fae812d7c327c6c9d11779f0913f320530fe6096ec8431a97edc310c52987789b465932667ff4b4a897bdf318c59dcabfc177632fe84961ff0440d6934bc43f6dbff21dcc52c67c8e081accde861938a1a1dd8c5e0c5db05b01c1eef9b76554574ca041eb7789147b0354bd73f4b0cdde45ca5827474d2cb6970121f86e044f01285c6457688bddf0cb9a74c86abb6a72f3159c44 1 2 0x840000209000001 2 0x47003001008 ∧
    K [19,437,13,7,9,450] (257 :: 429 :: 323 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 180 181 0xf9970c6bb3d69d2cecd567c977a1e8068c1588e18d93c716c0648641659e76274f40c39e118e76d689086667811fd3783a0f0298f91801c3926be08cbc3744546ce8386d2af61cc38a9e4294b4f6f2794b685859370c44030f096e6e80e023aa7a3bbce0211b01d6c5297169bc332d69882ab4cd5bc10869468d0470a686b8ea671c81a0f013127fbf3ad4d60fd66594449fa180e42e6de5210b4a4de741c86caa0220015241030210db3ec0569f423ce1ee70130c126908f128d27f30fcaad2f0c465491c6935f74359f901256fc34919a6415ceed7f403c11414c0876482d130309ad3ca39284a4dcddf1d419bb8f3b07232f6367b2d3bc390b9e4fc2837e180839e3da1f14dafc72f00f2c095bde3a176678 1 2 0x540d8100900003c 3 0x11b074054040001006 ∧
    K [437,13,7,9,450] (19 :: 257 :: 429 :: 323 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 48 49 0x4e61e105330055ddf8b950afd5ec15a7c116af5b905663da606242c34bdff635d417b6e608307425ebf9e43c7d29377a74b8d57b38ff9e31674a2760a0dfad204937b29ac488b36118bc0f551f10e0b808b0e7f68148bdca72e39f15607e28d4107dc8853829f7e187bd2441fcdb468dd5ee096f5afd2d135eafc5e9a76e2697cde2dca8ee1a315d8ccf2b5db14389ae2dc266a00bca2b8c92b62f10fbde118f3cef20f12b64e2a7d920a67e241c0bce12fa6f42289ed7099229cca92343074551e65bd640d9f49fe8ed8c81b045d3ed9075e75fe9b95986308ab7629a4b2c189286587f4b223e516e6fcf93d6b8b4a9bc7497dd24795958bc88d6a25f7fc 1 4 0xf57a800c900000c84000013d5e9005 4 0x200d01f022026004001018 ∧
    K [318,154,13,7,9,450] (437 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 36 37 0x1daf38334d665def6fb32055556a0101077a69122b218a8776a87003e2bce93d90dcae8ecb5d6500f9e6fb957e40a015ad3033d3613cdeb0c1a04ff9901bf65857f083c46c27dcc14a7863491a93daa6f5b1a8c2da6cc20d1799c5093c624799fee0e74b1ecf265aa62ccece1abcf1db026e241ffb81fbb15f3eca2ca42edb5763dd7e85aa9dba37cb3c8e6015322ef9ff341f63be3cbc439a540f8d5e99c69f36eef33bec89177a15e6bf7e6ae92a7d134b521e97f55d3daf190b82a64141011e52de06ecb955bb5274ad8 0 10 0x84414030f05700cf404002bd0b800c7401c02a70000041d7ac030716d0241c5b0090716b024 2 0x11c01a001005 ∧
    K [154,13,7,9,450] (318 :: 437 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 12 13 0x231f97adad12e0b4e4c666f10e28b144fb2b1ed613da7d0258355b55919a1fcdd482ddf37fd8ea1173e9aa222b4aa443c3de46aa237c8eccff2c90946ae61d4315bd70a3f66b53f4111b73e4c5a1594f73da69a28234e28dac99d2d15b08094759fea6d13a6c5d24a4ec4338d79ea0690334f5e7a0019d0efdb148d9ab27280393d2253a3336a23d3e9 0 6 0xc03800bd0b80029c000010716d00c1c5b0030716b00c 2 0x55004001005 ∧
    K [19,293,13,7,9,450] (154 :: 437 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 21 22 0x6d96f58b78c011d0a185be0b81b8e6f6e085edfb9ae8daded632ca16dc050eae36037a6bf10b06c74af682f326e63b69981d52130dcba90e7aa334ae138c4cd56b314784ca2d3af0a3017c5f894530d298de0256d5b9ce92c800cc18b317a04d3e8dfbbd6c9ad1d21ff1f69e546c963158164c32c1b516f6827f9f275d5742d139c75497a81db933d169fb2c2678e049ed6655f16cdcf6b70fca4dde27647f913082d402eb1bb306dcee44d9c8fa6755385a2821163ec7c8499d1f3b113aa6e494ebb71388f8832 0 6 0x5c0c80065001009b404003090000014d7b0056516e015 4 0x5400303d00711e00111d002 ∧
    K [293,13,7,9,450] (19 :: 154 :: 437 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 72 73 0x1c099aaf457fadc1b00d2a62aba07498d647d59aeaf7586080776739536a9f629133b0fab640df9364ac4541675abf3e0cd8c5db8d555ff85752bc8d08cd1f0743db7345cf674f657620ac4b1f659376542e472c6bb27202b4ad56d94415df5c928e057792bb1ef681149d88123b7981eb794ed679f9821fa9e291da1718a01cd37d93eeddd86e08b252351127fc027cacba83b5c95de5fa367941ea8471a8eb71b462e2b377b844ca83543c7cc3cee869a602942e3f79f1281ef7e60c8157ddc0ca07cff5918b8073f17f3496c7e8ee3d7b55c17c07f19504a03174a99ce8a02f8eedaad224a9bd45d6e1a9fe0041f39a021cb9aead63 0 7 0x1703200e1c00002375ed009b4040089d0070082400003a516e048 2 0x1f03311f008 ∧
    K [483,3,13,7,9,450] (293 :: 154 :: 437 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 3 4 0x32e214a0528865770590c124d3e60d14cb9534432cb098f3d45f2cd1c69d104b0c72cb5fb2e504d4471871c70d58775411530453d62cb1431c62492c8f95261041e45945b452410497cb760fcb148fc11cbda1e5626717163d04524f08b1cf7454531c71cfb4518f3c73ce2cd1454cf1cf5ca0450452c70cb0c30c20430c7 0 2 0xf400000615ee003 1 4098 ∧
    K [255,3,13,7,9,450] (483 :: 293 :: 154 :: 437 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 1000 1001 0x819a047c668795d4bb41e768ca30b35bb7bf54d0a59b2f3c3b06c4212e54b3873f06e605b28ca79589a66d32ef647fc2e16c6f572fa4c4078cfebdba82ca3660793b3164b993245187f2582183cf1853044ea55e69c8068094467eb41990b7afbc9b651a79e594b68b04f806b44c011e1a1d95c5371f108e79726139eaadba488ebf5b38fd9539552d412cbd935c4a76810c971721617f01b00e642f52d3b7a31f120547660d3697ee6c915b0a2d44e8e4f6618dde69287e2b190d8a11dc20b8d74380bb656d59c4cd1f03d48a78fc7cb045b69716c650036f47b9ca32f957ef77b97a7ff0fee083360a2ad15fa852be1da682ebe47fc9dd16d3ef229fbf7ab0ff2df4c8401510ace5c416bbec7782337a3818e2e4e175063746d6345979dd7c7e498b7f79e73fec2e51918e1cda665c1f3930883b97d482b39f5a10b9018f2fc457db683e2b3b8f79a74f85cdeff370b23a5b898a28484c4efb9b52bc4b7c2726065c7be092f5206e8bd01e794a41d627241b1 0 7 0x900101acc00426e7000027d803c0d3715a01a240001f7d00e3e8 3 0x239201134012001a ∧
    K [3,13,7,9,450] (255 :: 483 :: 293 :: 154 :: 437 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 28 29 0x2f318c6fb5cde80c9dd83322f0c2e26bc4400442dd09bd2799ac32cd567a1cece27c81a4cd2058d1eafcec29c035205704df08312d6a34aa12ce44f067480539b39b8d4c06ca96a5d477fb0ddda34f75eaa04d9c05bb2efbe5a588aa462281a22ce37695aa05013767abc1bb4eb6470aa9b44f4f58486e3528dac06d42de19461f56590f03955d3d032ab72f5717d91f80d68d0f22b431f022ecea83e52425b653b930f39c33c2510aff0a41a7ca6949b46f1038c40ea23146848daaf22a15d7662425514495254c1dcaa712ef0e6f9973f13c6c6c627d062d9273f97138b6c71e2f3343f3 0 3 0x3300100404000007d002001 3 0x2008056003011015) ∧
  (K [15,13,7,9,450] (3 :: 293 :: 154 :: 437 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 10 11 0x13974a85a44dd7d2b1f4b70e9d1e1053080867f9911bd8c08f7e3fb15bf182b1f433e79db87d7ba264166628e1ad51454f051f967a37ef6a2f3aac4ed868ea65cdd935c98e567448e118822e4c004f7fe5ceeaf0291c19ea01567a116bc83525fd6d263dadb561ce5a1b19188268bb8995ab3fb80a70b2cf9d0685bf225f988dbf030c0da495fddbf6914e770ad6edd0094110249ea110 0 0 0 1 0x121003 ∧
    K [13,7,9,450] (15 :: 3 :: 293 :: 154 :: 437 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 96 97 0xa524c1985c86bd2c77bfc08bfa799cdace69e4b80daeb7025042c8d93cc4957aba784d07db1f0bafb3f7fb36c4f8569afc9979ec004287b738eddbb3c14466c78d4184b5aa7c13cf3716ed8b77adeaf41fbe224b8fd57f2445ad49483227b46a0b69fc93a4d9d529ca1b4c127c19789c83ac86825196003cd97a1afad5c8f976c5bbb36651a1247fccad33430d5e59b64295481497af827d67d5face53b460c6f664c4c38171139c9006794c13eab75a2a52b68e44acd0240ed6ffea0f3046b5a398d0badd621dac2b52650c2493c0cd0280451eec786b28200775febe05225e25618f4849768ab1c50142dd7ccfc9b0a5aad5a8e36670c988ed7e9974a687022ab87c9bfc83718068d2296ab264497d02de4a1fb3dbe4c754283e8123eb3e7a9f8287e0ebe0cf9b4af856d908f615 0 0 0 4 0x201d05500800c01200101f ∧
    K [269,431,7,9,450] (13 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 5 6 0x392320f26b7d701d7291ee3df125b2ae5f13862c99a83449be7d392cb53da0759ab59f6c96b2a3707c9d8493dad796202ecf56a83274cbe168e283e8ed83e421d274db7aefbf876add23f57e2e216e75ad44a26dcc08f0992c7c7b40523c125b41a0288d643d3b8de1f9b9b96185187bc932ec16c799282481b0795d435fc 1 1 0x9032005 5 0x12400112300212200102200500c001 ∧
    K [0,431,7,9,450] (269 :: 13 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 60 61 0xa514927632654d9b49a8dadc9e43e57523a7b319b137fc61a330932e67c702d4be24a20ad4ea38d1719fcf63d992c9d49e4e18b0be17d867d6fd54c2c6075755636bd25d191c462c66e9118edc1091cb5bc4de55534f6490f8b3455446dd234089c2a18810d517f4d7cad8be89015cb7021ccdf1f316aba659e8f795ca82d91133aba4a41242941e1271691723b268261175299695f9875b58f15b2369391081c5c029738de02ba931bf909c16ef3e86d0b268e74be36ddba41fd2601ebe01f9c30bf50f2dedfc76b1145fe76a5ac5eefa6531459dd8cfb1ddc99ce02d1ccf4d9e393fee86623b1c7fc0beaf446f30fbd277888cb0477c8adc3651ec389c768ff37a0c798fc 0 0 0 7 0x12900b12800700201e12701112600f12501600101e ∧
    K [431,7,9,450] (0 :: 269 :: 13 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 13 14 0x13460d08978b0df915aa0acc8a4f69ef292953ec340c5fc996e25fe0c1c3115285c12fe8491dfc260e880eccef788c0def698bde2d3c3d58f36b27ae0da00da05dc98f6afea34875bfcf71867742cf35db6c8f6765381b285e1877156cbd5d1186e3a34bfd2fc26d9923a8564107896f5b6abef890420f48ede975b51af64ee495dc495283c142bbc658eb826d012b3b139dd88489c093515db711c3f1e26f5369da4fc6dde1e8859aea1799f1dfeaffccccf7f96 2 0 0 5 0x200601100202200204500500c008 ∧
    K [0,7,9,450] (431 :: 13 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 720 721 0xd4b2276339cb56a2ae739ea88e48a758d8fc32664e38a141e377831d363bd96aaacf21d51f9ca8c62f657e2d27c40b6955d8de54b58931781f3df111e6fbfb962ae1642d10877d83358e8ec410f51db64f124f8c661ae632db85db1a35dc341e4a1ea2beec6550ffb5b3c50f8a631d0a9f47f3c54c3326de23205fe6f59d9e44138fac5fa59f1fb771acafa893c483d3b00c7ac3b0d5a61b343563bf192da724ae2847e4466822d00908a165d635854cbe24f070027a3b70c5c6498f937dc0ab4f30c97c1a9b5f36837da2aa5fbc503204535feb30995aebb1deaa0134607727e8464654f61ffd3517d1bc54a8207066e010124b377878c0d099a72799fad18340f230400ed57618fb4010dc99281f1a5b4b3d0de52e25d26987c3afacfac22393e240cda840e47a34e56462fd1cd87afd2ec1563e828d29190a1df2ba3a30aba5edc17d6ebcd52e0b5651d7756a8360be395d8aba11e21f72a4f1 0 4 0xa002c0ad90530216c1ac04970520d3 5 0x2d03c00216801f0a812b02b12a021 ∧
    K [437,7,9,450] (0 :: 431 :: 13 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 27 28 0x43e64d58a7d7b94089e5db9101b705e4ef8740e699f46471cb7ecb82c6677cdb00f8b6fb50e96a0bc237e38f9edb44723724500692e4a865f203d860087a18957a9904e9453807c2f11fa512d370b8396b9df974308c8d529eaa26032c5abcabe29dc5ac54e28985705ea76a870d121cc92d53b77d435c5688bbd746dab743f24927a35c0fd0168c83a528cbbb955525a0c959f531ccf6de8c401057f8c818564b3c7c09779d29c24a64c1305517cb631b1c5b852e60dfacfd10835d2d04866ef384d4ebee2146 1 4 0x540d8008716f003a45bc00c1000004 0 0 ∧
    K [7,9,450] (437 :: 0 :: 431 :: 13 :: 4 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 8 9 0x1cef2194e7c019adc5b76cfc197a68f28c2a21cfd4c60354afe281ec7afb4516ec4d0ef27264b24af79a90859a2318247748a3648209964a7e0560236969a439b7c1ae3b9b2215a21322d89608c09174154061fba59bbfd86273dacaac86ffa49cac5ebc4a3a7c9cf1a34583fe2a92d0d8f536b629215df6169298f31987aa0fbe8c2897927a9d2db3 1 0 0 2 0x200401f002 ∧
    K [177,154,9,450] (7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 16 17 0x17d76c95796e14284ecb4c546f5a076269a857b438f2e854ee4b8302392f296afdb20c4ccb751f9d870c3cad8331d9d4ab1cf79927b79d69f55c0260ff2818176579fce80cc77d030295f51ba70aa47c32c114be78b2fac57e8d1a359ec3e5db25c334dd7e4000f5f6d590bfe6c59a572907112eb78bf14a2392dae0e662990c4ebe2ee6dfcb05e7786eaf9d46f4d9518b9dfd9b9199ed06ff3c92018e3982adc912df82204910cb2d4a89ea1d9b9ec025c9377c6ab7e5cdff928950fc8e8b70 0 4 0x5c000005d0070071c55800595ef001 4 0xc00300100612c00200f004 ∧
    K [0,249,23,154,9,450] (177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 1 2 0xa3e919c6bac51febbe4fe5eb78ca90a3e55afa5f95252865f28c63ba4e1194af57ded0a3ef17d2b19c211cbf309be527bdf596b307d6f88d3149d2d7acab68d2b08d2309461095a308525 0 17 0x125fe0015d7f400575fc001102b000575fb0015d7e800575f9001705c000575f80015d7dc00765f60015d7d400765f40015d7cc00575f20015d7c400575f0001 2 0x12e00112d001 ∧
    K [249,23,154,9,450] (0 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 12 13 0x5d379b5dd133b0656798ef6f3e4ef31469132a2d25f85818327fdccab777a58ebeff965d9b3bb262218d8a7981e6252cb36926887abf8055c46bac4831c3d343997c66552712c4deaa3542b82d86cc72f019f5cc47dcb64c421186675915c3bba827da7ef97488416af57f9ebd88c001e14ce123063c427eb3fac728d1709a30d79faa01f761bba56facbc89527fc5fa4df3808a9f4b5a0185cff963a44a2 0 6 0xdc00000aa00b0027401c0073128001102b0031c17000c 1 0x12f002 ∧
    K [605,23,154,9,450] (249 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 2 3 0x2044f1dcf8eb3f91c1eafeeeee35158a10b470b0c04124d42cabd52f9ec100a5495113f2183c51a2ef3bd4c285784f13bd9779087e24071f5d4d6b022cce205482446c8d83a38913eadf615721b777f2f57f00c4cbdf2db5507560d158bb535 0 19 0x960d00201830008960b0020182800806090020182000806070020181800806050025d810009716a0025d80c00801250025d8080099056002641b400af601002e180000b85ff002 1 0x130001) ∧
  (K [2,23,154,9,450] (605 :: 249 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 6 7 0xb92cca28f7e2def882fb238178d367d9adce995f609a8c0e881353c2d7eeeb5c7c1f0b5066a26b410347a75c740003e833d4467ff9411264d1908fb3cb6aba014fd2552571d8a8b720fcd2c42a88569e978196e173fa7862326e5e11aeccde9cf6b50b005c9009e6fca20eb00afab23b9d5e37a34ac335d15590d9b90cd0abaaa21ff69aa3984a6b227d49de57ba3 0 12 0x8586001976170065d85801a16150068585001a1613006e184801976110068584001b860f0068583801820b7006 1 4098 ∧
    K [443,318,23,154,9,450] (2 :: 605 :: 249 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 11 12 0xe4e2f8bc5e566229007210a1892345c39cc2faf5a5c0c19bb1d449e8c141e870294e6dc7f09cbb189ba9b04cce2e09b452029c133e6635e065d6ffe32c2d58f17ff1928c88fd0ae4f93fbb26754b20f27b464c9d3d314086fa2e48933c6f998aa80d292dd968762d4730c18c3d2e791c4baa550a754f8c62afec4f043e328060d822e5fd6c1114b163261c6adedbb0da56ed2b730f224381ca5e92 0 12 0xa802c00970000023c1e0006f61e00bbd87402c961c00bbd86c02ef61a00bbd86402ef05a00bbc16402ef05800b 1 0x131001 ∧
    K [600,318,23,154,9,450] (443 :: 2 :: 605 :: 249 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 8 9 0x46215f054677dde1ebc4209e5992d302c3fca7e0fe3e7bb0e07a5234f5be5143d4ee5ed6f1d9075de973db4a497e3549f4700a0796eadec3d7592126c0e9cda2fc0e513634a496d5ecb0200e99bf0c6b9f3b3189646072057955069e659370ac9aba9999704c464aa6d0d7402c3d8df20af7882fd1295973f648b5232fbd7e42fbbc1e09f751fe76b6f43ef6c18e5702f2c3ea5c2 0 9 0x31171001c41cc00c606b004bd884022f620008bd87c022f05a008bc164022f058008 1 4097 ∧
    K [570,318,23,154,9,450] (600 :: 443 :: 2 :: 605 :: 249 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 20 21 0xbe24829cea86e136df30523f0f6d7e4de334a87d6dd700b59865261a2b9c29586d90e8c1ccd69a3eb6705d201ff06710a968c4a46b929a6fe14571968cfd64e0c0de69abfa492dc23f0dcc0171c435d4e33d1df1004a239f81e38029c876276d9bb888b138f67378ceab21b1050cc943a058d2673a112321c936c2f77fa39577ee810d8d9bb9baf5caf8ccb0acd7c468486e692c436623c07fe32a9afb871a04b697114d2f434427b2085dd10e14d512e58e0bdff87e492317d52ea187cd54bfe8aef8cd8f1d2924fa5756b1498caafa5e3fb9ee5 0 19 0x3162e0023c05000490000010457c005962d003bc168052f059014bc160052f62c014bd8ac050962a014bd8a4052f628014bd89c05176260145d8940517624014bd88c052f622014 0 0 ∧
    K [440,318,23,154,9,450] (570 :: 600 :: 443 :: 2 :: 605 :: 249 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 96 97 0xda90db3871924503384bdcedcebfcee24e60501d00bff46f9187f50f4df2cffeb4520306cbf8c96dfa2f046761dedcd6543d0830bdd6e2834d7c15a0eaf125be59ba4ad3e052a871eaa3d335630f769246ee8c8cfca9e1b334b7257e9207cd0c3cdfcb889b6f47a23a66854483a3e9e5f0246a81661d38a56671ddd3eb4d5403a2b823bead3bb359849f8ec3945d8d4985a380c0190866fd34a0d07ec18e4d69a4d1d2b70e5f53b23efbf772d9bd60b8c77a7fda6e5b3166d38a49d38706aaea726250279080a2760d92b7319ab400ba0a68950e49ffb44e0cb34dfd3c2b03a07d649ef7d101535267c28ec36421ee7bc9d8 0 13 0x2f04a009bc268025d007001bc07c025404f0071802c0c6f632060bd8c4182f630060bd8bc182f05a060bc164182f058060 2 0x1031132001 ∧
    K [318,23,154,9,450] (440 :: 570 :: 600 :: 443 :: 2 :: 605 :: 249 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 18 19 0x60452d460c09a9ec9b95f9dbc521aa1a910263429bedba656cfe027f1c2ba544a81036b77f221e2c710bbb8ae3d8ba3e9e0841084b242b81f5ecffd482a05d38272cd8413250076ada3fb1df0ac6bf10a81e3e52a8874eedc94efce03a94a57747c81c1ccfbf84f44d0c794b6752f638eccf3738b8f7023a4161ffce0deaf8d928bfa739262af17b3a210f1aba809104980ebb15bdef43c86103a310c9fbde8ea96365bf86adbdbc92407f063c6839d6f36d77ce956fc5e3090ac29efeaec861af0 0 9 0x17635004f18d0005d00700390154008600b00b0d8cc00af05a012bc16404af058012 2 0x1004133006 ∧
    K [23,154,9,450] (318 :: 2 :: 605 :: 249 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 60 61 0x1421dc48addd92bf444328f2a4c2a9c37f79257384b1038eff35abc8f15704553a06a0c2d2cb38bcddd8bf2c9be3abde83ce1a945141946958a548b35e6377bdefcea478042362127fc0ad7e4595824c4d2dfd540d6154425393d5795a60b82ed2c457e1791f47d0d08ceba4ec07e064edbf02723debaf2b86a9c2f0df69b6ff7da07a327af6c190cd65c4aa60003ae0aae036ca14b0c8e6757b4449133714aa733ceb7b9bbad2e086a13030dbae86638b97c01f4583c30410555e960ee7dd84e89b3d57699d2aefee4feb3fba4ab96cda96fc28bbacfe97036927f30a10765b0568638bcc15fa59ec669055aa08d533bf9e7be22 0 7 0x37000005a802c0257000005118d8005d0730018415c0061172001 4 0x136005004004135001134001 ∧
    K [269,255,304,154,9,450] (23 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 20 21 0x5dc6b5f4fe678fb5696a828b7d31c027cfbe61e528b397630e41e6796c47c355f5e638c494d2eaa816033ded55e5151a7d4f1c6fd9fc820fe852b8e700fc961584f22eea609d865415668e838363f48aa5515f82075c19717cc84dbaa91111f77dc1a4d5f88e1c5eb44804d01cfb9e045b907bf571768ebe09bef1cff6fc694b86c5b42bae761b2af151792385a885783da556fd70884b63d7b51140d134920c6932052dda73356804348bade72be23ebf845d33dc4bb6cdb6d257044 1 29 0x9000002442e002210570081802c00a1175014845d0052164b014859280521649014845cc05216480148591c05216460148591405216440148590c0521642014859040521640014858fc052163e014858f4052163c014844a4050963b014258e80509639014258e00524637014 3 0x138002137008004001 ∧
    K [255,304,154,9,450] (269 :: 23 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 3 4 0xed2c756b29fed19d646733f3e4ffe0c92c72c72d70437cb1d72d75fb2c623f2cb1c30c183f2c90917495cd0872ca1ed2c35c90451cb0c32950861e128bbd55c754b5c32d65779d6dc32d9a416c8fef2dd6d52b118b7474d6d862cf3bf18f3e12493c93c96c508108908b5410c30423c5 0 5 0x21175003845d000e11730038593400e164c003 1 0x57001 ∧
    K [168,2,304,154,9,450] (255 :: 23 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 19 20 0xc872c10736d4889addbf55fd961846c33249b8b161895b2b605ac2168bd34a6540fe30ad47c737927d34afbd8fd9fdcce0e3f2fcb9c6574b446345d9d18d598e3cb09204d93e30b763953a9a8d4f0aff52f81e142f54b68782f44dc9baf43841f0e0eb7821adb50b9fac6616f483c457c255e8effd882d11e9d2dde5c85610c84c53b0a5042ddac95f31ced954673869e6b96913e5aef441b1baa3fa32b1b09652585ae23fe3989c5b04d203f6c802211ed10431ebdbb801cd607d3 0 23 0x1905300110148004606b00c100b4004965d0138597004e165b0138596804e16590138596004e16570138595804e16550138595004e11270138594c04e16520138594404e16500132593c04e1176013080b404c264e013 2 0x3500a139001 ∧
    K [2,304,154,9,450] (168 :: 255 :: 23 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 13 14 0x13b8528a2a1fcd4760dcfe84cf43dbb87dc57eb1e323e127fa292a3881dae8c59ca768ea54ce884eb7c607afd3f864a64818849e59da24801cb0db504270bf22bac99cb55178ae91103e1ea03a55ff9f2b4c7e4869ba84b15653612981445194824474034e582ef1773b015eae658a6e51536daecd8ba4be73c3d85695847ee6d81a3225d381055d631b6316dda526000b8f520f4da3a4aa5e6e72a3056fa764 0 7 0x386600022d97c004965e00284154006a13b0022415401020b700d 1 0x57002 ∧
    K [60,304,154,9,450] (2 :: 255 :: 23 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 4 5 0x1a26180fbbfbecb84e83a888717f72d67e30d0b0a13c6310faa35d100b5f783f7a1b7400b85bc6127a7ad14ed276be77bee141f7a68e55852af0ee96c0321b62eed3815651c076b5aeec12edeeee9e3fc9098b6bd2175c336ae3bce294c78443ebff9b339a1dd19afa95e108cb772f5b5e3108b6d56f2595e381de2b42d02a7ba9e 0 2 0xa802c00c600b001 1 0x4001) ∧
  (K [29,304,154,9,450] (60 :: 2 :: 255 :: 23 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 4 5 0x91dfe65f787d50a40fc9d626dc3e9718ceb6ccec30bb92a88d619a9251f4fde47c7fc831e0b447edc6d053853c93f9a749c558cb3ba376d5d02c4a0ab39031da69ab49668057715137425eb591be549fbc1020d5f79d586ac3360c7e7e1442128363b01cb659813cd2776a2fecb6e8 1 46 0x75a20011d687004a802c012168600485a14011d68400475a0c011d0c50048415c012168200485a04012117600485a00012167f004859f8012167d004859f0012167b004859e8011d679004759e00121677004759d8011d675004859d0011d673004759c8011d073004859c40121670004859bc012166e004759b4011d66c004759ac011d06f004859a8011d669004759a00121667004859980121665004859900121663004859880121661004 1 0x13a001 ∧
    K [304,154,9,450] (29 :: 60 :: 2 :: 255 :: 23 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 4 5 0x77728d81ec29a676cb1739f7bd9bc961dac1326fcb1ecf61b76c07a4a0aa89857713c3865a5276ae5484154d47bf6bf9415661b072d3394ef22eb194e83b9501c21438f97ee967f58d4757edba95a79cb3b6521829d0268d72023a57145d5a4df3d94191266a1e71f65 0 0 0 2 0x13b002001001 ∧
    K [603,154,9,450] (304 :: 23 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 22 23 0x1350f7ff1cce5477218a24f16396c6c545d3e1f1eaac197fdc11ae0900320227caad416eace0ba7872e0c8aff18aefc9a54c2ea213cb3fb688e97a4fbd9500e1ac9bae20293a84311c13d6b55fe1b37ebf8e6623f2df4dfd5947a98c1fbaa51227af0f082597bc931b7492e1426388c770909c24fa1b8633b5ccaa0a28fc3f7e98bb56fda9d026c8043f4b78b49bb3daff8d77d974e735a228153391ba30559ef5da45ddb013350c8e5196791c63d527f586822699137ea7365887e1b5446c69a6cd99f4 0 5 0x1202d003c45c4013c689001c45dc004600b002 0 0 ∧
    K [154,9,450] (603 :: 304 :: 23 :: 177 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 4 5 0xb226dbeb18d4fda7474bfdd9f0d869521dcf8234f8d9d43000e298e2dc57dd5fc6794ad176e97fc13bbfba35ae3ab074794ea680d3a7d7239cab6956f642d92089cf3f46a20507ee93eb02183e8213ec3de5319cceec0fb41bcebd19 0 0 0 1 4097 ∧
    K [447,17,449,13,9,450] (154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 12 13 0x19ae6cc8d696e9bbd8c0e5b05ff69d357b925b653937eedf04604d7a9d8f282e36b284fc1cff7401bafd6e8ef6719bece61d0e8be1611a074e9e7ff572edf97be676132851f55748c61ce2e5ff0a8758f9b27ff3ab4661ee5a406bed9169b9c7878e4456dc979430b9157844eb42bf820181afeab11f57fd88e4af151e3e35189d020b12b9c00400ca3c32d585073e97f5418245450a10c6fb8e3aa735fceff2672b76e69 0 8 0x24000010d68f005e9a3800a968d00c24038032968c00ca5a2c032968a00c 9 0x700900a00900e00100100c02400113e00213d00113c00700f001 ∧
    K [17,449,13,9,450] (447 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 360 361 0x245c8e3dde282803dcb34f89e28307f93971ff4a2986602165b6ed397bc98554c0b1901ea191c097a760504f9a17b0e5bcd52c0cbea12acc17de496277f30446c05550d77e9e7fb14c46e1012a5f38faa72ef9d70f21e9436a36af1d72cb90875def20a9a65dbaf2995b1f67f85ccb08a9ae2534917b7f79aab5a2a499ad414a9ea6fa256f09df89a8f48b2e014b40a16f83bbec1de5f97cc5fc3031b57c8512293c3d96a51f2c447ebf352ae9e5ca2532393bcc6e942352a96eeaafec708e52da456d6ec02a8a98528b1ad5463a82583ce841ab1df448ec32a97dadc1273b30e328551d7509845dd9ebd471d158125154a7b34865eac37872bcab0548dbaae0c38b43818a6de755e2e4216d50586b15884ab6308d22d99e5f3dd3de83feddd5f582b9aba6cb69ff0553afa5767777162644 1 2 0x240001d0900e168 3 0x706d00a0d5011034 ∧
    K [4,449,13,9,450] (17 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 4 5 0x5222d25f026d1f06228e1f4bd4cc4aa9cc33d473a9c19b97ff5c458a605d5e939b9f439dd7c70925d9aec581d10fa63cb7949d5bfecfcb8f99565abe67d7fc984151425c5e282d307762d8d6c28cf0381ba220ff49508b626999b5db188fcb40bd325239b3d8439e6e76f90a928ff2bb5bd9b4d48e6d44 3 55 0x46c30042403801256c200495b0401256c000495afc01256be00495af401256bc00495aec01256ba00495ae401256b800495adc01256b600495ad401256b400495acc01256b200495ac401256b000495abc01256ae00495ab401256ac00495aac01256aa00495aa401256a800495a9c01256a600411a9401256a400495a8c01256a200495a8401256a000495a7c012569e00410150012569d00495a70012569b00495a68012569900495a60012569700410264012569600495a54012569400495a4c012569200495a440104690004 0 0 ∧
    K [449,13,9,450] (4 :: 17 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 120 121 0x3456d39ad32c9ae35c87f79af1a747d14b9dd9a7f3aa37dfc8349c35fdac80fc3c4bd567a907b476155f7cbe9bba9a464b92963ad12b12206b9124b4fca417b6b780a4e53365a05d62e52a8f620fcf11aec0ad3ae110684bc98c89847bcad4c2108ffe425399309431140f2224a7c595171405cee7ff15aad3f9724058e456886dca83806185e4112bcb417c3a5e5a99cd2083180c34a58cf4462d39b32bd55c367b561658d68d5916e58dc672ca0bd40b57135850752baefcb54109ac21322042dd2a6cd5e2e89d7f67ee7478506bc991eabd0d4f41f2e6682f7cba46e7ae31ec64fddcc7abbb3ccf43dc9cb20ce191 0 1 0x900e078 8 0x703000a03014101614000713f00f00c00f004009001016 ∧
    K [152,13,9,450] (449 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 2 3 0x1de3c459e71951ce578264d2ee4fe31d14729cc4f57722e57c8a69a39b703d16d466f3ca2e5d7a0ad3b31320dbccdffcf877c18db59be1d4349ffc9d5fe956ada7be85e846757050c14d331a9f1ed8b517b22f938e 0 3 0x207d002081ec008207c002 1 0x4001 ∧
    K [307,245,13,9,450] (152 :: 449 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 180 181 0xafe58b999f4caaac9053f8e9202a7546baf6f809f400c7b31a2c467b6c4083bc4551e9b3bd909c660965fc5bace4021d71c46205175ce08cc3737749572a84a724dbdd8e096cc001b9a3199d3ba7d0d1d95f79feb5080e3607ce463b4e5efa66becaedd05a38bf6951ba9d0d72a666468504a32fd448576633a88cb044c9f77a47a420d99d02361e472e9e03a81ec73dcf6182f6895a82eb8a8f5f21ac7ecc4fd4694fcad63941a9c7e0564fdbda4c296a301fd59920f72ea39e5b2b93c874446f7cfda6a43162e8f6f44a6236ec5d5f7d41e41978f7daa3fb74fe76abdb4d65f296bb96c70aa85988c0add1a4ffb739fa8619b8daaddc1c890b1bc4617f67c89294a0bb13486d8e78d48b18b779b2d253e660cc59d6b4f2c066c900c6a05e625458866c257976419588f0f99789f9bbd43871b69627803 0 1 0x37000036 2 0x14301414207e ∧
    K [245,13,9,450] (307 :: 152 :: 449 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 144 145 0x2922bb305d9a2bc7e80cd844f9e6ca9650065ed03326521ddf7e38d6254ab311820e387cb4dacb3e50bfb5a71180b723aee8cf159288cdb3362fc33e8792bc5e857d431d6c2f5ac99d80f93f7f42ac3fb63fc7d83bc31a49bce2f35d6987f67d85c425e09276a8f38a5f9a7dcb2f6ec87360776161a4f10485b287c6ad8d73611e3ba8defee7ab5b6a3ec1eebee3ea9d52df8ad13187d7f59f3869f03cdbc0cdaa534491944489bbf63bc44c03342ff86c5cc9316488471e78b232a1053b426b5542be6ba363f14f438622763e8bd9b2c1c2e515b59d4829a1a8a4a9e66ae2703f5d3f0ac07e9b1d96d84ba65b4d6436d6472f3a7add59b67260bdcdb63dc9c5147f943aa3fa24e98aa9c81f5da8cdc175f09c182802303970fbed08125e078a0955cb15797a40cc45ac6a1d7cc38275c0fa13f42804efbbc334aee8ce1624a85d326095af157af5c0ea4d1dc7ba8faf709bd7367f91fb00515f 0 3 0x316c401cdc00000bc00f01e 1 0x7035 ∧
    K [17,13,9,450] (245 :: 152 :: 449 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 96 97 0xbe52b783fc078c4b9bfdd3da9b12b3e570d4a9a6a484b83d43d0bd433fb44c372f3678ab267f2552e04c5967dccbc0e7a362a89aa26cf2c4b2e88eb2f744048fcfc36235f490d14dd801cefce305f560dc9b15d582cd957f6c63b09dfcda852bfb87517f3ded62b8713e1b61b1ab954a174a2def3f0872d54235978122ccf2da7feacc977478b8bf749e523063b63bd6a141b69ed140806c06a96ad37f279589b8e2ace069eee2b9d47c7133a15f5d5c04c8923921d9c8abec4ad6467f9745ceb6064ca12521f5bfec4e408106d16c2eb0d4974dfdf66673651b11f9b060f6654cbe50125d9bc7b5d2c3c626c008020cddab8ffeece6 0 3 0x19002001e4000004900001e 5 0x200c00700c00a037003027144002) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g2 : (K [1,13,9,450] (17 :: 245 :: 152 :: 449 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 21 22 0x9c53e07a7ad3835e9be591eaaa5f53f400ea3b4fc94f309992e98ecf8bd601e59a3bae729cd7e46b1ac91e3b03d1ba06e075bd3fff4e0b5ca78ba6324f81d7f68a621faf7f9cf2ab2d33ab0ac7cee815b1cd4f8ccb08d94d6fb03fed1a7dfad78cd318792ce108cc480ae17be6862693e3dcea87452e2e6b8bc2bb45e33a9985246f050686deaf9662b2c3094ded0f6fcf2208bb5eccae23f6397205242da903aed24c9c982f73bf94816f2335 0 2 0x3c5c8004101f003 3 0x700600a00b011005 ∧
    K [13,9,450] (1 :: 17 :: 245 :: 152 :: 449 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 96 97 0x47fdd5b1775c7f5529346478c36ff8d234c8e3010ef793aec742540a288d82f91d006c5850bb18213c1e3aaa7f9ae950a0ea21e5c2189e018a4d0837a2f418e4815f043033d577394461fbdb5bab70f82f50d54b3560bb45bccba019eaa3a1b64a67461ed8510ae0b70f53a28d65d7fe305d119451e7bcbcddc65aeca358a6bafca6af6a00208689e75a3c6ba41a50052e0cc665620cd5c9fcd5f7d3365f52a1a5780f3c987c06f60df8628f1da0ad383e3b770f1ce6a181f9a87678fb1c4d3b05f8167f9e16b63e3114df922bbfb1fe995f4881ece8c1246fb2d05bee769cd957772d36216ba325085894a478a69437f68a929ca01317d0b459c299180e053e3ac60f3ec02953be1550df87164dbda228c7 2 0 0 1 0x56003 ∧
    K [0,445,9,450] (13 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 9 10 0x56cd77194a05ffad621e6a925268e4f89b575d4addadd9fb5a19b6bee832999497ef41f4f73b9a226b56bd0883661ee497e6ed412e7bb24645912a0d86fc2eec95c1e0b7b5889e7d22695500f72d0d59f9898cf06264e365a8c47c0d2c9cbcfae0def05432abc799b963ff28df2bc3532b25ac0e5e160b1d66e496c8a3a6778c9747c264c926c657e04e144c72036a38057fdaae6a08cf3b9d059c3cb951c28ffdfd09956f36fd7549 0 21 0x2c1010044020c004d085009cc10c0273074009cc5ec027317a009cc0580273179009cc5e002730b20090026402766cc009d9b2c02406ca009d9b2402766c8009d9b1c02766c600901b140276030009 0 0 ∧
    K [445,9,450] (0 :: 13 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 8 9 0x19a0805ad42d8ed21c318cf7be3000125c2e62f6cecd9ae454b5324126a26ae098932c5384b6980a5277aa5cf7ef96d1eeaed25a02b8911f07e0c82c24f7ba86ed62ebeb4bd1fea2f813edc6fbe5151c1823a21e45e8defeda024e10d1ad0d5ee1faa44b903695440cd6444ec80c01ca0d3f452368c3c294ff18afdc15a3776c85ea6f5cdd95790e1fdde73ac72 1 10 0xb1b34008d085008cc10c023317b008cc1d0023317a008cc0580233179008cc5e002330b2008 0 0 ∧
    K [23,9,450] (445 :: 13 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 18 19 0x458fb66301398d723fa63c42ac92eb18b11b7fb361d178f3da34132b7a4022bca5dc7cd9a387207dbfd4324e1f95b3857a816349aad32028d952f288a7cf37eac216b9ceba7b04e833c1029b8c64bbd246a894ef115839256706b93351ceed1e237feb2907120f88a17e4eef323dd87dc734521d2667c78256adcb594be1c8ff2f82cf7ec3c28bcaaa4e70b339b022c558d26bf92f61b816f4a812b851ae6 0 1 0x17052001 2 0x700900a009 ∧
    K [9,450] (23 :: 445 :: 13 :: 154 :: 7 :: 327 :: 453 :: 475 :: 14 :: 176 :: X0) 1000 1001 0x244b031d48e4416250ef606d9c22f6c109511e81b45ecdba65342c3d26a16e43690f1215f96c140736b38bc9c153d4eb090fa3b1a3eac4512465fdbdef6ce5e2447ff554aff7ec495c035ba908b26476f05c381f2c7b702b215b426ea426107571c425aca818e505276fda008817362f3ac95995f89799c9e94452ffaaeb7d8aa50d9bf4e2e9359285092efb25ca71210ecca3862f2c12c16dd05867c4a9a4ab1e9f237571fe413d8654ba46d9a11983cddf8f58da6155e4054f5ee09fa83d7ba518d5ed2b437721b68e51da8325105d228d6e8f750d9ae6a7b867dbc87212d82ed4877ffbb569fc12b967fa3340edd1f82e65f3d7765f143c2d1892d91d8b9725af1270531d6d8386fba175813f96a0cecb2b45d00706fa5aeb0b71bf4bf927451f9746b2c25d7bb2eed7eb9562fbf5c19ff1ff72281ac6071f06dffd6f80d3317934f3cd17aff63fa609d3bee9306629c32eec2ad6d42b2f272a3c969efdbcdcec856085b660540d3baa 0 4 0x8417c014b00b005d85dc00ce002005 5 0x20ad0071a500a26600e005145099) := by decide +kernel

theorem root2 : Claim [14, 450] (176 :: X0) :=
  (branch 320 (branch 388 (branch 244 (branch 507 (E g0.1.1)
 (branch 172 (E g0.1.2.1)
 (branch 424 (branch 16 (E g0.1.2.2.1)
 (E g0.1.2.2.2.1))
 (E g0.1.2.2.2.2.1))))
 (branch 318 (branch 65 (branch 322 (E g0.1.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.1))
 (branch 518 (E g0.1.2.2.2.2.2.2.2.1)
 (branch 12 (E g0.1.2.2.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 422 (E g0.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 374 (E g0.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.1.1)))))
 (branch 328 (branch 20 (branch 312 (branch 18 (branch 446 (branch 2 (branch 242 (E g0.2.1.2.1)
 (E g0.2.1.2.2.1))
 (E g0.2.1.2.2.2.1))
 (branch 22 (branch 250 (branch 264 (E g0.2.1.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.1))
 (branch 340 (E g0.2.1.2.2.2.2.2.2.1)
 (branch 304 (branch 262 (E g0.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.2.1))
 (E g0.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 266 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 326 (branch 1 (E g0.2.2.1.1)
 (branch 600 (E g0.2.2.1.2.1)
 (branch 301 (E g0.2.2.1.2.2.1)
 (branch 430 (branch 2 (branch 178 (E g0.2.2.1.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.1))
 (E g0.2.2.1.2.2.2.2.2.1))
 (branch 442 (E g0.2.2.1.2.2.2.2.2.2.1)
 (branch 487 (E g0.2.2.1.2.2.2.2.2.2.2.1)
 (branch 262 (E g0.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 520 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))))))))
 (branch 156 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.1.1))))
 (branch 314 (branch 166 (E g0.2.2.2.1.2.1)
 (branch 436 (E g0.2.2.2.1.2.2.1)
 (branch 260 (E g0.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.1))))
 (branch 296 (branch 436 (E g0.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.1))
 (branch 318 (branch 426 (E g0.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 266 (branch 302 (branch 340 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (E g0.2.2.2.2.1.1)))))
 (branch 26 (branch 17 (E g0.2.2.2.2.1.2.1)
 (branch 4 (branch 344 (E g0.2.2.2.2.1.2.2.1)
 (branch 681 (E g0.2.2.2.2.1.2.2.2.1)
 (branch 2 (E g0.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.1))))
 (branch 472 (E g0.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 3 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 137 (branch 306 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 244 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))))))
 (branch 4 (branch 6 (E g0.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.1.2.1))
 (E g0.2.2.2.2.2.1.2.2.1))))
 (branch 348 (branch 0 (branch 264 (branch 26 (E g0.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.1))
 (branch 24 (branch 4 (branch 16 (E g0.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 440 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 264 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 264 (branch 8 (branch 24 (E g0.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.1.2.1))
 (branch 422 (E g0.2.2.2.2.2.2.1.2.2.1)
 (branch 304 (branch 162 (E g0.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.1))))
 (branch 318 (branch 298 (branch 247 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 697 (branch 28 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 260 (branch 438 (branch 28 (branch 326 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 24 (branch 2 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (E g0.2.2.2.2.2.2.2.1.1)))
 (E g0.2.2.2.2.2.2.2.1.2.1))
 (branch 426 (E g0.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.1)))
 (branch 9 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))))
 (branch 208 (branch 2 (branch 464 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 26 (branch 2 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 266 (branch 17 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (E g0.2.2.2.2.2.2.2.2.1.1)))
 (branch 85 (E g0.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.1)))))
 (branch 2 (branch 440 (branch 308 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 284 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))))))
 (branch 428 (branch 246 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 156 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 244 (branch 304 (branch 464 (branch 356 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 440 (branch 424 (E g0.2.2.2.2.2.2.2.2.2.1.1)
 (branch 8 (E g0.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
 (branch 152 (branch 619 (branch 614 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 178 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
 (branch 258 (branch 250 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 436 (branch 296 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 424 (branch 258 (branch 416 (E g0.2.2.2.2.2.2.2.2.2.2.1.1)
 (branch 619 (branch 628 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 18 (branch 268 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 0 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
 (branch 264 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))
 (branch 487 (branch 0 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 246 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 8 (branch 348 (branch 440 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.1))
 (branch 2 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
 (branch 116 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 616 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 334 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))))))
 (branch 430 (branch 422 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 438 (branch 360 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 264 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.1))))
 (branch 602 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 157 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 10 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 422 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 247 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))))))
 (branch 18 (branch 248 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 20 (branch 422 (branch 250 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 28 (branch 443 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 22 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)))
 (branch 25 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))))
 (branch 10 (branch 160 (branch 8 (branch 2 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 5 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 422 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 16 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 236 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))))
 (branch 619 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 160 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))))))

theorem root3 : Claim [475, 450] (14 :: 176 :: X0) :=
  (branch 441 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 429 (branch 161 (branch 279 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 377 (branch 261 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 433 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 197 (branch 3 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 447 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
 (branch 21 (E g1.1.1)
 (branch 461 (branch 603 (E g1.1.2.1)
 (E g1.1.2.2.1))
 (E g1.1.2.2.2.1)))))))
 (branch 363 (branch 335 (branch 369 (E g1.1.2.2.2.2.1)
 (branch 293 (E g1.1.2.2.2.2.2.1)
 (branch 249 (E g1.1.2.2.2.2.2.2.1)
 (branch 157 (branch 173 (E g1.1.2.2.2.2.2.2.2.1)
 (branch 609 (branch 327 (E g1.1.2.2.2.2.2.2.2.2.1)
 (E g1.1.2.2.2.2.2.2.2.2.2.1))
 (E g1.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 609 (E g1.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 263 (E g1.2.1.1)
 (branch 23 (E g1.2.1.2.1)
 (E g1.2.1.2.2.1))))))))
 (branch 277 (branch 395 (E g1.2.1.2.2.2.1)
 (branch 379 (E g1.2.1.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.1)))
 (branch 395 (branch 159 (E g1.2.1.2.2.2.2.2.2.1)
 (branch 611 (E g1.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.2.2.2.1)))
 (branch 19 (E g1.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 183 (branch 173 (branch 617 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.1.1))
 (E g1.2.2.1.2.1))
 (branch 461 (branch 9 (branch 253 (branch 263 (branch 3 (E g1.2.2.1.2.2.1)
 (E g1.2.2.1.2.2.2.1))
 (branch 179 (branch 3 (E g1.2.2.1.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.1))
 (E g1.2.2.1.2.2.2.2.2.2.1)))
 (branch 531 (E g1.2.2.1.2.2.2.2.2.2.2.1)
 (branch 3 (branch 245 (E g1.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.1))))
 (branch 600 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 432 (E g1.2.2.2.1.1)
 (branch 315 (branch 63 (E g1.2.2.2.1.2.1)
 (branch 310 (E g1.2.2.2.1.2.2.1)
 (branch 260 (E g1.2.2.2.1.2.2.2.1)
 (branch 606 (E g1.2.2.2.1.2.2.2.2.1)
 (branch 290 (E g1.2.2.2.1.2.2.2.2.2.1)
 (branch 301 (branch 692 (E g1.2.2.2.1.2.2.2.2.2.2.1)
 (branch 6 (E g1.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))))))
 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 351 (branch 431 (branch 3 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.1.1))
 (branch 447 (branch 3 (E g1.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.1.2.2.1))
 (branch 341 (E g1.2.2.2.2.1.2.2.2.1)
 (branch 335 (E g1.2.2.2.2.1.2.2.2.2.1)
 (branch 261 (E g1.2.2.2.2.1.2.2.2.2.2.1)
 (branch 13 (branch 3 (E g1.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))))))
 (branch 245 (branch 19 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 261 (branch 7 (branch 3 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 138 (branch 4 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.1.1))
 (E g1.2.2.2.2.2.1.2.1)))
 (E g1.2.2.2.2.2.1.2.2.1))
 (E g1.2.2.2.2.2.1.2.2.2.1)))
 (branch 275 (E g1.2.2.2.2.2.1.2.2.2.2.1)
 (branch 5 (branch 257 (E g1.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 2 (branch 600 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 570 (branch 267 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 27 (branch 385 (branch 609 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.1.1))
 (E g1.2.2.2.2.2.2.1.2.1))
 (branch 1 (E g1.2.2.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.1))))))))))))))

theorem root4 : Claim [9, 450] (475 :: 14 :: 176 :: X0) :=
  (branch 453 (branch 343 (branch 363 (E g1.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 628 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 155 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))
 (branch 295 (branch 469 (branch 379 (branch 387 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 435 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 3 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.1.1))))
 (branch 29 (branch 279 (E g1.2.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.1))
 (E g1.2.2.2.2.2.2.2.1.2.2.2.1)))
 (branch 377 (branch 617 (branch 17 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 449 (branch 619 (branch 245 (branch 617 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 379 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 447 (branch 245 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.2.1.1))
 (branch 23 (branch 279 (E g1.2.2.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.1))
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.1)))))
 (branch 619 (branch 3 (branch 5 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 0 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
 (branch 11 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))))))
 (branch 327 (branch 379 (branch 249 (branch 363 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 443 (E g1.2.2.2.2.2.2.2.2.2.1.1)
 (branch 321 (E g1.2.2.2.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.1))))
 (branch 249 (branch 23 (branch 265 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 447 (branch 241 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 625 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 279 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 611 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 357 (branch 245 (branch 17 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.1))
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.1))
 (branch 321 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))))))
 (branch 7 (branch 4 (branch 1 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 29 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 603 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 2 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))))
 (branch 13 (branch 437 (branch 323 (branch 441 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 429 (branch 617 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 159 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.1)))
 (branch 257 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 19 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))))
 (branch 154 (branch 318 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 293 (branch 19 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 3 (branch 483 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 255 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 15 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1))))))
 (branch 431 (branch 269 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 0 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))
 (branch 0 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 437 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))))
 (branch 154 (branch 177 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 23 (branch 249 (branch 0 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 605 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 2 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (branch 318 (branch 443 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 600 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 570 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 440 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))))
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))))
 (branch 304 (branch 255 (branch 269 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 2 (branch 168 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 60 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 29 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 603 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 13 (branch 449 (branch 17 (branch 447 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 4 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 152 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 245 (branch 307 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 17 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
 (branch 1 (E g2.1)
 (E g2.2.1))))))
 (branch 445 (branch 0 (E g2.2.2.1)
 (E g2.2.2.2.1))
 (branch 23 (E g2.2.2.2.2.1)
 (E g2.2.2.2.2.2))))))))

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H2

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H2 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2.H2 := by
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
  have a0 : ∀ v ∈ X0, ∀ x, c.ix x ≠ v := fun v hv => absurd hv List.not_mem_nil
  have key : N < LIM := by
    by_cases n2 : Oc c [450, 14]
    · refine normP (Y := [176]) root2 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n2 a0 ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl
      · exact ⟨_, by decide +kernel, n1⟩
    by_cases n3 : Oc c [450, 475]
    · refine normP (Y := [14, 176]) root3 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n3 a0 ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_, by decide +kernel, n2⟩
      · exact ⟨_, by decide +kernel, n1⟩
    by_cases n4 : Oc c [450, 9]
    · refine normP (Y := [475, 14, 176]) root4 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n4 a0 ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨_, by decide +kernel, n3⟩
      · exact ⟨_, by decide +kernel, n2⟩
      · exact ⟨_, by decide +kernel, n1⟩
    exfalso
    obtain ⟨F, hF, o⟩ := oc_of h hc ex [[450, 14], [450, 475], [450, 9]] (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact n2 o
    · exact n3 o
    · exact n4 o
  rw [show LIM = 58 by decide +kernel] at key
  omega
