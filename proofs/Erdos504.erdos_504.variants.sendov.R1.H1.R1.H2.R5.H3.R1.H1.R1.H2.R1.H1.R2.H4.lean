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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H4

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

def co0 : List (List (List ℕ) × ℕ) := [([[0,89],[38,128,187,217,338,367,397,428,528,588,637,667],[150,210,234,324,414,455,479,480,509,515,545,563,569,623,660,684,743,755],[162,222,342,402,533,605,672,713],[185,215,365,395,514,526,544,556,586,616,635,665,683,694,724,754],[256,706],[258,337,427,708]],0x320340460260650615635632634613341461451501453), ([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,128],[18,77,138,377],[47,107,137,196,286,376],[158,338,457,487,637,667],[200,260,290,429,529,589]],0x520540534564634624614514431), ([[0,89,120,389],[150,180,210,330,360,390,479,521,539,551,563,569,611,623,630,659,678,701,719,731,749,755],[240,349,439,690],[241,350,380,410,440,511,571,691],[252,282,331,421,581,702,732],[324,450,480,660]],0x310321352513150140351421452251542), ([[30,179,209,239,330,622,689],[161,221,341,401,532,604,640,671,712,730],[173,233,616],[203,293,323,473,479,497,503,509,562,563,592,641,653,659,677,683,731,743],[454,460,466,472,478,484,490,496,502,508,544,550,556,568,634,646,652,658,664,670,676,682,688,724,736,742,748,753,754]],0x432413403320), ([[30,179,209,239,330,659],[173],[203,233,293,323,383,413,509,514,544,562,574,592,604,622,641,653,671,683,689,743,754],[262,292,341,401,431,532,591,640,712,742],[454,460,466,472,478,484,490,496,502,508,550,556,568,634,646,652,658,664,670,676,682,688,724,730,736,748,753]],0x432412402210312410), ([[0,30,89,90,120,209,299,389],[36,155,156,185,215,329,455,485,628,665],[60,180,269,270,360,599,719],[77,107,256,286,377,407,706,736],[178,208,238,322,478,508,621,658,688],[197,257,287,336,426,526,586,635,707,737],[348,408,438,539,569,598,647,749]],0x432462634423362352302412463453251653513561625), ([[150],[263],[695]],0x210), ([[150,330,479,509,563,623,641,659,689,701,731],[263,293,342,432,592,713],[275,305,461,491,545,574,604,653,671,725,743]],0x210), ([[150],[155],[700]],0x210), ([[150],[599],[695]],0x210), ([[0],[155],[700]],0x210), ([[150,210,330,390,479,521,623,659,701],[156,216,569,629,755],[168,228,611],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750],[455,461,467,473,485,491,497,503,509,545,551,557,563,635,641,647,653,665,671,677,683,689,725,731,737,743,749,754]],0x430423413), ([[60],[156],[701]],0x210), ([[150],[618],[695]],0x210), ([[150],[558],[695]],0x210), ([[0,30,89,90,120,209,299],[119,239,268,298,329,389,419,538,568,628,718,748],[156,455,569,629],[174,234,473,563,755],[198,228,288,318,468,474,492,498,504,527,557,558,587,617,636,648,654,666,672,678,684,726,738],[269,438,598]],0x431421201250451534523), ([[150],[695],[738]],0x210), ([[150],[648],[695]],0x210), ([[0,30,89,90,120,209,299,389],[4,33,63,93,124,333,363,393],[6,126],[22,142],[34,183,334,633],[172,285,315,352,471,501,555,584,614,615,651,681,693,723,735],[194,224,314,464,470,488,494,500,553,583,613,644,650,668,674,680,751],[241,350,440,691],[254,284,423,523,524,554,632,662,704,722,734]],0x650530360650580870740764640674847714724732342683452412840450645684786845864543514), ([[0],[152],[697],[710]],0x210130), ([[0],[152],[590],[697]],0x321302), ([[150],[599],[665]],0x210), ([[0],[9,39,68,98,99,129,188,218,278,308,368,398],[14,43,73,103],[69,248,369,698],[164,277,307,344,463,493,547,576,606,607,643,673,715],[176,236,356,416,475,517,559,565,655,697,727,745],[230,320,476,500,506,619,656,674,680,686,751]],0x650630613341401420450530350543452651560564), ([[0,30,60,90,120],[2,61],[14,73,103,134,373,403],[18,77,107,138,377,407],[20,49,79,109,349,379,409],[24,83,144,383],[26,56,85,115,146,205,235,385,415],[32,62,92,122,181,241,271,332,361,362,392,422,582,631,691,721],[50,140,169,199,229,350,440,510,570,612,649,679,690],[168,228,348,408,467,473,497,503,557,647,677,737],[192,252,331,421,581,630,702,732],[222,282,312,372,402,498,521,533,551,563,593,611,623,642,660,672,678,701,731,755]],0xa80a78a07790a909606808b0b688368038707a0a60790950843b484936939a6a96a799759479b4b244525727828424a27627959b5b255a2a12a71a677969377139b7947482321b94a14a48ab7ab69b6b265125717853922a19b0936b92ab19b3ba9847), ([[240],[337],[702]],0x210), ([[0,30,90,120],[2,31,61,91],[14,73,134,373],[34,94,154,214,334,394,543,633],[142,381,442],[152,451],[183,213,273,303,453,459,483,489,507,512,542,572,602,639,651,663,669,681,687,723,741,752],[338,428,528,588,600,637,667,708]],0x730723762756320240753642452625352542543514421632342462563645634), ([[0],[5],[247],[445]],0x320210130320), ([[150],[665],[700]],0x210), ([[150],[599],[635]],0x210), ([[150],[599],[628]],0x210), ([[150],[215],[700]],0x210), ([[150],[305],[575]],0x210), ([[0],[152],[571],[708]],0x210130), ([[240],[636],[702]],0x210), ([[240],[684],[702]],0x210), ([[150],[647],[700]],0x210), ([[240],[666],[702]],0x210), ([[240],[702],[755]],0x210), ([[240],[702],[731]],0x210), ([[240],[563],[702]],0x210), ([[210],[246],[708]],0x210), ([[240],[551],[702]],0x210), ([[150],[263],[305]],0x210), ([[150],[312],[540]],0x210), ([[30,60,90,120,209,269,299,360,389,390,420,580,719,749],[81,111,260,290,381,411,710,740],[150,330,479,623,659,701],[166,226,465,555],[168,467,551,611],[201,231,291,321,507,530,560,590,620,639,651,669,681,687,741,752],[263,293,342,402,432,533,563,592,641,713,731,743],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750,755]],0x754735713721261651645605520524703320532302360643763724762702640620746624260), ([[150],[598],[700]],0x210), ([[30],[421],[599]],0x210), ([[60],[268],[700]],0x210), ([[150],[432],[725]],0x210), ([[0],[37],[326],[432],[571]],0x432413321241401302240), ([[0],[152],[256],[291],[697]],0x432312341403201140), ([[0],[176],[259],[436]],0x321302), ([[150],[599],[725]],0x210), ([[150],[275],[432]],0x210), ([[270],[575],[701]],0x210), ([[150],[162],[371]],0x210), ([[240],[281],[438]],0x210), ([[240],[438],[636]],0x210), ([[240],[438],[551]],0x210), ([[240],[438],[563]],0x210)]

def co1 : List (List (List ℕ) × ℕ) := [([[150],[211],[252]],0x210), ([[150],[252],[540]],0x210), ([[0],[155],[173],[693]],0x320210130321), ([[30,179,209,239,323,479,509,622,659],[150,210,330,390,455,461,485,521,545,551,563,569,623,641,660,689,701,731,743,749,755],[156,629],[355,445,515,575,617,654,684,695]],0x310320312301120), ([[0],[152],[231],[256],[697]],0x432312301140241), ([[0],[10],[155],[707]],0x321201), ([[240],[242],[260],[447]],0x321302), ([[150],[252],[636]],0x210), ([[150],[252],[738]],0x210), ([[150],[162],[186]],0x210), ([[150],[312],[653]],0x210), ([[0],[152],[256],[321],[697]],0x320312201140240412432413341), ([[150],[348],[738]],0x210), ([[0],[56],[248],[320]],0x310120), ([[150],[162],[636]],0x210), ([[150],[252],[258],[580]],0x320210231301), ([[150],[258],[312],[580]],0x310120231), ([[150],[252],[427],[700]],0x320210231301), ([[150],[628],[700]],0x210), ([[150],[432],[557]],0x210), ([[0],[3],[150],[252]],0x310120), ([[0],[158],[213],[571]],0x320210), ([[150],[252],[666]],0x210), ([[150],[252],[648]],0x210), ([[150],[252],[349]],0x210), ([[0],[80],[176],[436]],0x321301), ([[0],[153],[158],[571]],0x310120), ([[240],[288],[350],[428]],0x321201), ([[0],[246],[258],[598]],0x210130321), ([[150],[263],[557]],0x210), ([[0,30,89,90,120,209,299,389],[2,61],[154,214,453,543,567,627,664],[172,232,471,555,561,615,682,753],[198,258,288,648,708,738],[208,238,298,328,454,478,484,508,568,658,688,748],[241,271,350,440,570,649,691,721],[459,483,489,507,633,639,651,663,669,681,687,723,741,752]],0x741704460650615571731530750520735725523), ([[0],[150],[440],[700]],0x321201), ([[0],[5],[152],[314],[697]],0x321301320120240), ([[0],[155],[301],[439]],0x321201130320), ([[240],[348],[636]],0x210), ([[240],[337],[348]],0x210), ([[0],[177],[249],[443]],0x321301320210), ([[150],[281],[438]],0x210), ([[0],[155],[436],[573]],0x310120231302310), ([[150],[252],[281]],0x210), ([[0],[155],[173],[573]],0x320210130), ([[150],[162],[359],[570]],0x320310321302201), ([[150],[162],[570],[700]],0x321201230301), ([[240],[252],[427],[700]],0x321302301210), ([[150],[162],[427],[700]],0x320210231301), ([[0],[7],[166],[259]],0x321302), ([[0],[3],[252],[439]],0x310120), ([[150],[245],[312],[582]],0x321201130320), ([[0],[152],[314],[415],[697]],0x421402230340), ([[0],[152],[314],[355],[697]],0x421402230340), ([[0],[152],[159],[314],[697]],0x410120230312), ([[0],[152],[314],[602],[697]],0x410130340423312), ([[150],[204],[312],[587]],0x320310), ([[30],[155],[317],[592]],0x321301), ([[150],[312],[378],[695]],0x321301), ([[60],[156],[318],[593]],0x321301), ([[60],[162],[324],[707]],0x321302), ([[0],[155],[317],[592]],0x321301), ([[0,30,89,120,209,389],[22,142],[46,76,106,166,195,226,255,285,346,376,406,465,525,645,705],[151,211,331,391,450,522,540,552,564,624,630,661,702,720,732,750],[160,214,220,304,459,490,543,549,603,664,670,753],[186,216,276,306,456,462,480,486,492,515,545,546,575,605,636,642,654,660,666,672,684,726,744,755],[196,286,316,585,615],[240,690],[334,394,555,633,723,735]],0x865635583683873847835803843473784817370821827762603680310613371), ([[0],[151],[301],[439]],0x320310)]

def co2 : List (List (List ℕ) × ℕ) := [([[0,30,89,90,120,209,299,389],[2,32,92,122],[18,48,108,138,197,287],[37,127,156,186,216,336,337,366,396,427,527,587,629,636,666,707],[77,107,256,286,377,407,706],[155,215,335,395,454,460,466,484,490,526,544,550,556,568,628,634,646,664,665,724,736,748,754],[172,232,412,453,471,477,501,507,513,543,555,561,567,615,651,681,682,735,741,753],[183,243,273,352,442,512,572,633,693,723],[257,426,586],[540,552,600,667,720,750]],0x975937753785837743714761945984413491954904461481421231674764624381935983543845524843342483), ([[150],[229],[434],[695]],0x320312201130), ([[150],[438],[648]],0x210), ([[150],[438],[738]],0x210), ([[150],[349],[438]],0x210), ([[240],[289],[427],[594]],0x321302210), ([[0],[3],[150],[158]],0x310120), ([[60],[156],[248],[446]],0x320310), ([[0],[158],[303],[571]],0x320210), ([[0],[33],[158],[440]],0x310120), ([[0],[155],[443],[695]],0x210230312310120), ([[0],[155],[261],[436]],0x320210), ([[0],[155],[436],[443]],0x310320312201130), ([[150],[157],[312],[587]],0x321201), ([[150],[312],[587],[600]],0x321301), ([[0],[152],[213],[314],[697]],0x410120240432413312), ([[0],[152],[303],[314],[697]],0x321342402210140413), ([[0],[152],[256],[314],[670],[697]],0x543504420513), ([[0],[152],[256],[314],[531],[697]],0x420450534513), ([[0],[152],[235],[314],[697]],0x431403320240), ([[150],[263],[312],[587]],0x320310), ([[0],[152],[314],[339],[697]],0x210130320240412312), ([[150],[282],[540]],0x210), ([[150],[282],[738]],0x210), ([[240],[438],[755]],0x210), ([[150],[162],[540]],0x210), ([[150],[665],[738]],0x210), ([[150],[245],[319],[594]],0x321301120230), ([[150],[438],[636]],0x210), ([[150],[161],[445],[706]],0x321302210130), ([[0],[150],[263],[440]],0x321301), ([[0],[151],[158],[440]],0x310120), ([[150],[245],[432],[599]],0x310120), ([[0],[8],[174],[379],[434],[571]],0x543423452524532512501530302350), ([[30],[151],[599]],0x210), ([[150],[359],[598]],0x210), ([[150],[268],[440],[700]],0x321201230), ([[60],[319],[441],[589]],0x310120), ([[0],[7],[259],[436]],0x321302), ([[0],[151],[271],[439]],0x320310210), ([[150],[162],[258],[580]],0x320210231), ([[0],[151],[439],[691]],0x310120), ([[0],[69],[328],[598]],0x321201), ([[0],[152],[223],[256],[314],[697]],0x543423523312301150514241), ([[0],[152],[175],[314],[697]],0x431403320240), ([[150],[439],[562],[695]],0x310120), ([[150],[162],[720]],0x210), ([[0],[170],[235],[697]],0x320210), ([[0],[170],[175],[697]],0x320210), ([[150],[371],[665]],0x210), ([[150],[648],[665]],0x210), ([[0],[249],[357],[596]],0x310120320230321), ([[150],[251],[438],[575]],0x320312201), ([[150],[263],[341],[706]],0x320210), ([[150],[348],[636]],0x210), ([[0,30,89,90,120,209,299,389],[14,43,73,103],[158,338,457,487,541,601,637,649,667,709,721,739],[170,200,230,469,529,553,559,613,650,668,680,751],[172,232,471,477,501,561,567,615,682,735,753],[196,226,286,316,525,555,585],[255,285,424,584]],0x621652251542462532502651641560540652632561654), ([[0],[159],[252],[711]],0x321201), ([[0],[153],[278],[571]],0x310120), ([[0],[84],[150],[440]],0x321302), ([[0,89,120,389],[38,128,187,338,367,428,588,637],[166,226,346,406,465,471,495,501,537,549,555,561,645,675,676,717,729,735,747,753],[172,232,352,412,513,543,615,651,693,723,741],[178,238,358,418,477,519,567,621,657,688,699],[180,240,270,349,439,539,599,630,648,678,690,720],[184,214,274,304,490,573,603,634,652,664,670,682,724],[227,317,407,503,538,556,568,616,677,683,736,754],[246,276,355,445,575,654,696,726],[280,310,496,579,609,658,730],[282,312,581,611]],0x8727427848a7a97a29a52a39a23a122518248525a2a42a32241792732532a02230390392963943)]

def co3 : List (List (List ℕ) × ℕ) := [([[0],[88],[175],[697]],0x320210), ([[0],[153],[248],[571]],0x310120), ([[150],[598],[738]],0x210), ([[150],[598],[636]],0x210), ([[150],[186],[598]],0x210), ([[150],[598],[648]],0x210), ([[150],[598],[666]],0x210), ([[150],[216],[598]],0x210), ([[150],[371],[598]],0x210), ([[150],[281],[598]],0x210), ([[150],[191],[598]],0x210), ([[0],[155],[323],[573]],0x320210310), ([[0],[170],[235],[589]],0x320210), ([[150],[251],[438],[713]],0x321201), ([[30],[173],[429],[443],[445],[718]],0x210241452451504430453503), ([[150],[337],[420],[422],[436],[695]],0x410430453350513321352512), ([[240],[242],[577],[594]],0x321201130), ([[150],[251],[438],[588]],0x320312201), ([[60],[246],[433],[440]],0x321302310120), ([[150],[432],[438],[690]],0x321302301), ([[150],[245],[263]],0x210), ([[0],[9],[19],[312]],0x321301), ([[0],[157],[252],[439]],0x321302310120), ([[150],[162],[427],[580]],0x320210231), ([[0],[213],[278],[571]],0x310120), ([[0],[175],[350],[697]],0x310120), ([[0],[152],[163],[256],[314],[697]],0x543423523312301150514), ([[150],[349],[562],[695]],0x310120), ([[150],[161],[543],[706]],0x210130), ([[150],[211],[282]],0x210), ([[0],[152],[171],[256],[697]],0x432312301140241), ([[0],[177],[249],[447]],0x210230), ([[270],[624],[701]],0x210), ([[270],[564],[701]],0x210), ([[0],[152],[291],[436],[697]],0x431423312241402), ([[0],[150],[348],[708]],0x320310), ([[0],[9],[175],[241]],0x320210), ([[0],[168],[244],[519],[577]],0x431401421432403320210420230), ([[0],[150],[250],[440]],0x321301), ([[0],[151],[252],[439]],0x310320312), ([[0],[245],[432],[439]],0x210130320312), ([[0],[153],[308],[571]],0x310120), ([[0],[9],[88],[445]],0x320310), ([[150],[349],[432],[691]],0x310120), ([[0],[156],[175],[438],[697]],0x310120231240), ([[0],[170],[175],[589]],0x320210), ([[0],[599],[628]],0x210), ([[150],[256],[443],[591]],0x321301320), ([[0],[245],[592],[707]],0x320310120), ([[0,30,89,120,209,389],[39,69,99,188,248,278,339,369,638,698],[138,377,407,438,538,598],[154,214,453,543,567,627,664,753],[176,206,236,475,535,559,565,619,656,674,686,751],[189,219,399,518,530,548,560,590,620,639,669,687,728,752],[290,320,506,589,740]],0x432312251241452502510160560640650453530563513564514645), ([[0],[9],[88],[175]],0x320310), ([[150],[263],[438],[690]],0x321302301), ([[150],[263],[275]],0x210), ([[150],[263],[617]],0x210), ([[150],[263],[725]],0x210), ([[0],[155],[250],[321]],0x321201302310), ([[150],[312],[636]],0x210), ([[0],[152],[530],[564],[697]],0x432312302340420412), ([[0],[256],[387],[424],[697]],0x210240432312), ([[0],[87],[256],[424],[697]],0x210140431321)]

def co4 : List (List (List ℕ) × ℕ) := [([[150],[282],[439],[695]],0x310321), ([[0],[69],[256],[424],[697]],0x432413301140), ([[0],[152],[170],[298],[355],[697]],0x532513503342301120402240450), ([[0],[152],[170],[369],[697]],0x320312341340), ([[0],[152],[170],[339],[697]],0x320310140312), ([[0,89],[6,65,126,365],[158,212,218,302,488,541,601,662,668,751],[187,217,277,307,457,463,481,487,493,516,546,547,606,637,643,655,661,667,673,685,727,745,750],[188,278,517,577],[192,252,282,462,522,552,642,702,732],[247,446,576]],0x641431321241451504530360361534563543463423362642), ([[180],[355],[557],[598]],0x310120), ([[210],[275],[672],[702]],0x310120), ([[60],[173],[291],[688],[718]],0x410130320240), ([[150],[298],[367],[665],[695]],0x420230312241), ([[150],[298],[588],[665],[695]],0x420230312241402), ([[30],[173],[291],[688]],0x320210), ([[150],[298],[337],[665]],0x321201), ([[150],[298],[665],[708]],0x321301), ([[30],[306],[338],[540],[581]],0x430320310), ([[150],[298],[397],[665],[695]],0x432312302), ([[150],[298],[528],[665],[695]],0x432312302), ([[0],[172],[290],[687],[717]],0x430320310140), ([[60],[307],[339],[541],[582]],0x430320310140), ([[150],[298],[428],[665],[695]],0x432312302240), ([[0],[249],[256],[573]],0x321201130), ([[0],[296],[590],[697]],0x321302), ([[270],[701],[744]],0x210), ([[270],[654],[701]],0x210), ([[150],[438],[666]],0x210), ([[0],[6],[150],[254],[301],[348],[697]],0x320362642614360631653523543504643341403413461420), ([[0],[150],[337],[348]],0x320210), ([[0],[6],[243],[272],[440],[577]],0x321301150340320), ([[0],[6],[150],[254],[301],[326]],0x320310352542514140), ([[0],[6],[150],[211],[254],[326]],0x432403420452532513), ([[0],[6],[150],[254],[271],[326]],0x540410530130320342413451), ([[0],[158],[304],[393],[440]],0x321302240241432403310), ([[0],[158],[379],[571]],0x210230), ([[510],[547],[696]],0x210), ([[540],[593],[719]],0x210), ([[240],[427],[564],[713]],0x320310120), ([[240],[337],[564]],0x210), ([[0],[153],[447],[571]],0x310120), ([[0],[153],[571],[577]],0x310120), ([[0],[153],[517],[571]],0x310120), ([[0],[153],[188],[571]],0x310120), ([[0],[153],[571],[607]],0x310120), ([[0],[153],[218],[571]],0x310120), ([[0],[245],[432],[707]],0x321302310120), ([[0],[150],[159],[246],[432],[691]],0x432412312251501), ([[0],[3],[9],[301],[445]],0x410130420), ([[0],[6],[156],[697],[706]],0x321342403), ([[0],[177],[249],[596]],0x320210310120), ([[0],[153],[308],[709]],0x310120), ([[0],[6],[18],[168],[355],[577]],0x420410150421432), ([[0],[6],[18],[168],[175],[577]],0x510140421420432), ([[0],[155],[316],[573]],0x321201130), ([[0],[9],[67],[438]],0x310120321302), ([[150],[263],[311],[598]],0x320210), ([[150],[161],[359],[706]],0x310120), ([[150],[337],[348],[420]],0x321201), ([[150],[348],[420],[708]],0x321301), ([[150],[438],[540],[713]],0x321302201), ([[150],[438],[713],[720]],0x321302301), ([[150],[162],[444],[702]],0x321302)]

def co5 : List (List (List ℕ) × ℕ) := [([[0],[598],[622]],0x210), ([[0],[598],[700]],0x210), ([[0],[153],[158],[176]],0x321201), ([[150],[438],[588],[690]],0x321301), ([[0],[249],[586],[592]],0x321301120230), ([[0],[249],[586],[719]],0x310120231301), ([[0],[249],[586],[622]],0x320210130), ([[0],[249],[586],[693]],0x320210130321), ([[0],[249],[573],[586]],0x320310120), ([[0],[249],[513],[586]],0x320310120), ([[150],[245],[432],[582]],0x310321201120), ([[0],[7],[162],[323]],0x310120), ([[0],[4],[151],[440]],0x320210), ([[0],[158],[213],[698]],0x321201), ([[150],[427],[438],[700]],0x310120231302), ([[0],[3],[158],[439]],0x310120), ([[0],[7],[259],[346]],0x321302), ([[0],[9],[167],[222]],0x321301), ([[150],[162],[440],[700]],0x321201230), ([[0],[9],[175],[691]],0x320210), ([[0],[67],[152],[256],[564],[697]],0x432403410453451504530513), ([[0],[246],[256],[564],[697]],0x432302310140312412), ([[0],[152],[256],[445],[564],[697]],0x542432402504430350513), ([[0],[64],[326],[432],[571],[663]],0x543504503510120251513240), ([[0],[5],[157],[261],[569],[702]],0x543413403514401150520240420), ([[0],[152],[186],[256],[564],[697]],0x532342543413512403420210150), ([[0],[152],[256],[515],[564],[697]],0x542432412402504430350513), ([[0],[152],[256],[414],[564],[697]],0x542432412402504430310341150), ([[0],[35],[326],[432],[571],[663]],0x543523513503504510140421251521), ([[0],[152],[256],[276],[564],[697]],0x542432412402504430310150), ([[0],[152],[256],[564],[575],[697]],0x540524432532312302340410150), ([[0],[152],[256],[384],[564],[697]],0x542432412402504430310341150), ([[0],[84],[152],[256],[564],[697]],0x543423413403504410120250241421), ([[0],[152],[216],[256],[564],[697]],0x521532342543413403420210150), ([[0],[152],[256],[545],[564],[697]],0x532342542412402430310513150), ([[0],[152],[256],[564],[697],[743]],0x542532432312302350510514531140), ([[0],[152],[256],[293],[564],[697]],0x542432412402504430310341150413), ([[0],[152],[256],[306],[564],[697]],0x542432412402504430310150), ([[0],[152],[256],[564],[605],[697]],0x540524432532312302340410150), ([[0],[152],[256],[564],[697],[713]],0x542532432312302350510514531140), ([[0],[152],[256],[263],[564],[697]],0x542432412402504430310341150413), ([[0],[52],[152],[256],[564],[697]],0x540410451510521241431423403), ([[0],[8],[152],[256],[564],[697]],0x432403410453451504530513), ([[0],[152],[201],[256],[564],[697]],0x542412402450251520532543413403513512), ([[0],[152],[207],[256],[424],[697]],0x320250542512), ([[0],[256],[424],[578],[697]],0x310340423312), ([[0],[152],[256],[424],[657],[697]],0x420450534514), ([[0],[256],[279],[424],[697]],0x210240432312), ([[0],[152],[256],[424],[697],[729]],0x520540514534), ([[0],[152],[256],[424],[561],[697]],0x420450534514421201150), ([[0],[152],[256],[424],[531],[697]],0x540514421201150420534423), ([[0],[53],[152],[256],[424],[697]],0x541501521231302250130431), ([[0],[152],[232],[256],[424],[697]],0x320250542512231301150), ([[0],[152],[202],[256],[424],[697]],0x520512231301150230542432), ([[0],[88],[249],[443]],0x310320210), ([[0],[151],[241],[439]],0x310120), ([[0],[256],[369],[424],[697]],0x431423302240), ([[0],[39],[152],[256],[424],[697]],0x543514401120250), ([[0],[152],[256],[339],[424],[697]],0x542534403310150), ([[150],[276],[305]],0x210)]

def co6 : List (List (List ℕ) × ℕ) := [([[0],[156],[358],[513]],0x310120231320230), ([[0,89,120,389],[31,121,150,180,210,330,360,390],[50,140,350,440],[151,324,331,450,480,623,630,660],[158,301,338,457,487,600,637,667],[240,690]],0x321201251541431524130), ([[270],[355],[557],[598]],0x310120), ([[150],[275],[672],[702]],0x310120), ([[0],[270],[515],[667]],0x320210310120), ([[0],[168],[270],[515]],0x321301320), ([[150],[282],[636]],0x210), ([[0],[152],[270],[515],[697]],0x410130320), ([[150],[432],[439],[695]],0x321201230), ([[0],[245],[252],[599]],0x321201130), ([[0],[6],[88],[249],[304]],0x321301120241432), ([[0],[6],[150],[211],[254],[348],[697]],0x420462460654632653645634543524534423413361), ([[0],[6],[70],[127],[150],[254]],0x520230210150540524532513231), ([[0],[5],[11],[63],[309],[445]],0x532542504503510130310), ([[0],[154],[295],[440],[577]],0x320210241), ([[0],[154],[205],[440],[577]],0x320210241), ([[0],[189],[260],[577]],0x320310120312), ([[0],[173],[358],[693]],0x310120230312231), ([[0],[9],[175],[440]],0x320210), ([[0],[9],[170],[175]],0x320310), ([[0],[9],[48],[312]],0x321301), ([[0],[9],[167],[312]],0x321301), ([[0],[9],[162],[426]],0x321201), ([[0],[172],[244],[426],[440],[519]],0x510130350540524402250), ([[150],[204],[434],[444]],0x321302), ([[0],[6],[244],[440],[519],[577]],0x320342403410150240), ([[0],[71],[150],[440]],0x321302), ([[0],[150],[371],[440]],0x321301), ([[0],[153],[175],[686]],0x310320), ([[30,60,90,209,269,299,330,360,390,659,719],[62,92,241,271,362,392,691,721],[150,210,479,521,551,563,569,623,660,701,731,749,755],[159,219,339,399,458,530,548,602,638,669,710,728],[167,197,221,227,311,466,467,497,526,550,556,610,647,677],[171,351,411,470,512,542,554,614,650,681,692,722,740],[177,231,237,321,476,507,560,566,620,687,752],[185,215,275,305,491,514,544,574,604,635,653,665,683,725,754],[203,233,293,323,509,532,562,592,622,641,671,689,743],[249,279,358,418,448,519,549,578,657,699,729,747],[252,282,331,421,581,630,702,732],[347,437,597,646]],0xb64b54b65b266525929656a26725245a25725325025b24b2ba2b929829a2ab9b2ab02b3aa53a15561a218727a2a02), ([[0],[153],[174],[434],[571],[679]],0x432412251402403310140410351541), ([[0],[88],[249],[261]],0x310320210), ([[0],[155],[256],[443]],0x310320312), ([[0],[88],[249],[327]],0x320210), ([[0],[8],[77],[262],[312],[340],[705]],0x653643624604610412261621), ([[0],[176],[571],[708]],0x321302), ([[150],[575],[604]],0x210), ([[150],[263],[311],[706]],0x320210), ([[150],[575],[671]],0x210), ([[150],[540],[575]],0x210), ([[150],[575],[720]],0x210), ([[150],[432],[444],[702]],0x321302), ([[0],[245],[432],[599]],0x321302310120), ([[0],[249],[261],[436]],0x320210130321), ([[0],[177],[436],[699]],0x310120), ([[150],[246],[258],[598]],0x321301), ([[210],[251],[263],[598]],0x321301), ([[0],[155],[256],[573]],0x321302310), ([[0],[152],[183],[344],[436],[571]],0x520230340310150), ([[150],[245],[342],[599]],0x320312), ([[0],[152],[213],[344],[436],[571]],0x520230340310150), ([[0],[152],[273],[344],[436],[571]],0x520230340312251), ([[0],[55],[252],[284],[326],[438],[697]],0x651501130320340460605610), ([[0],[12],[152],[337],[571]],0x431321423302240), ([[150],[155],[310],[599]],0x320312201130), ([[150],[215],[310],[599]],0x320312201130), ([[150],[155],[310],[711]],0x320310120231), ([[0],[152],[312],[337],[571]],0x421432312413301140), ([[0],[150],[252],[708]],0x320310), ([[0],[150],[252],[600]],0x320310)]

def co7 : List (List (List ℕ) × ℕ) := [([[0],[150],[252],[301]],0x320310), ([[0],[150],[252],[337]],0x320310), ([[0],[150],[157],[252]],0x320210), ([[0],[12],[150],[256],[589],[708]],0x543514503501520), ([[0],[12],[150],[256],[589],[600]],0x531341503451501520), ([[240],[251],[350],[685]],0x210130321320), ([[0],[3],[61],[252]],0x310120), ([[240],[251],[350],[552]],0x210130321), ([[0],[153],[158],[294]],0x310120321), ([[0],[159],[447],[699]],0x321302), ([[0],[153],[412],[571]],0x320210130310), ([[0],[153],[352],[571]],0x320210130), ([[0],[153],[442],[571]],0x310120230), ([[0],[155],[226],[261]],0x320310), ([[150],[221],[256],[263]],0x321201130), ([[0,30,89,119,120,209,239,389,419],[8,67],[12,42,71,132,191,371],[18,47,77,107,347,407],[48,138,197,348,377,438,598,647],[49,109,198,228,288,318,349,409,504,648,678,738],[128,258,337,367,397,427,428,528,588,708],[150,210,234,324,480,563,569,623,660,684,755],[169,229,468,552,558,612,679,750],[174,354,414,473,479,503,509,653,683,743],[241,271,350,440,570,649,691,721],[253,283,332,392,422,523,553,582,631,703,733]],0x8428148212414a2a646044808348036808908606505a0a101606505a0590540461654826652695625a565a2a959859a8a19a848a0615534582a828b2ba2a828a24818b1a81430a898948924319589788a7ba1b8ab58a58), ([[60],[158],[391],[703]],0x321201), ([[60],[158],[331],[703]],0x210231), ([[60],[158],[361],[703]],0x321201), ([[60],[158],[703],[720]],0x321301), ([[60],[158],[690],[703]],0x321201), ([[0],[157],[222],[569]],0x310120), ([[150],[438],[527],[713]],0x320210), ([[150],[438],[587],[713]],0x320210), ([[150],[256],[327],[591]],0x320210231), ([[0],[5],[252],[589],[603]],0x320342413412201), ([[0],[5],[252],[573],[589]],0x431423402312201), ([[0],[5],[250],[441],[714]],0x431423402302310), ([[0],[171],[267],[589]],0x321302), ([[150],[359],[665]],0x210), ([[150],[186],[665]],0x210), ([[150],[636],[665]],0x210), ([[150],[221],[256],[713]],0x321201130), ([[30],[321],[443],[591]],0x310320), ([[0],[161],[443],[628]],0x321302), ([[0],[245],[622],[707]],0x321201), ([[0],[249],[267],[711]],0x320310120), ([[0],[88],[249],[711]],0x310320210), ([[150],[154],[166],[423],[574]],0x210140420412431), ([[0],[154],[158],[170],[256],[578]],0x321201241452514), ([[150],[154],[166],[254],[574]],0x210140420412431), ([[60],[151],[165],[169],[589]],0x321342412431403), ([[60],[152],[156],[168],[576]],0x321241431423402), ([[150],[154],[568],[574]],0x210130320321), ([[150],[154],[574],[628]],0x310120230231), ([[150],[154],[166],[267],[574]],0x210140420412431), ([[150],[154],[574],[736]],0x310120230231), ([[150],[154],[574],[706]],0x310120230231), ([[60],[248],[326],[692]],0x310320210), ([[0],[8],[166],[178],[435],[440],[586]],0x650610150560615651635623642), ([[0],[158],[170],[258],[432],[578]],0x543504524512531), ([[0],[158],[170],[213],[432],[578]],0x543403524512531310), ([[0],[158],[303],[432],[578]],0x321201341423302210), ([[0],[79],[158],[170],[432],[578]],0x541504534523512), ([[0],[153],[158],[170],[432],[578]],0x410451534523512120), ([[0],[8],[70],[166],[440],[586]],0x540510140450514521524532231), ([[0],[158],[170],[432],[542],[578]],0x410430453523512541), ([[0],[158],[432],[578],[602]],0x321342241402410), ([[0],[8],[166],[249],[440],[586]],0x540514501410150540534530523), ([[0],[158],[170],[432],[578],[740]],0x530543423412451)]

def co8 : List (List (List ℕ) × ℕ) := [([[0],[158],[432],[578],[710]],0x421231342402341), ([[0,30,90,120],[57,147,176,206,236,356,357,386,416,517,577,656,697],[154,214,334,394,705],[177,320,476,506,619],[196,226,286,316,376,406,502,525,537,555,567,585,597,615,627,634,646,664,676,682,735,736,753],[248,447,698],[326,482,686]],0x520210160650520512231352540514241512431461634423352420), ([[0],[8],[161],[166],[350],[586]],0x543403524412523231), ([[0],[8],[166],[178],[266],[350],[586]],0x520562645615635623642), ([[0],[8],[166],[350],[550],[586]],0x320352543413421542), ([[0],[158],[342],[578],[602]],0x421231342402410341), ([[0],[8],[166],[350],[586],[748]],0x320342453513452), ([[0],[158],[342],[578],[710]],0x421231342402341), ([[0],[8],[166],[221],[350],[586]],0x542402534413532321), ([[0],[158],[303],[342],[578]],0x321201341423302210), ([[0],[8],[87],[166],[178],[350],[586]],0x530563625615645634623), ([[150],[162],[422],[449],[570]],0x421401430), ([[150],[162],[250],[422],[570]],0x431401420), ([[150],[162],[235],[422],[570]],0x431401420), ([[60],[151],[169],[441],[589]],0x431421402), ([[0],[155],[167],[427],[575]],0x430310140410421432), ([[150],[155],[167],[427],[575]],0x432412401), ([[60],[156],[168],[428],[576]],0x410421432), ([[150],[162],[422],[564],[570]],0x421401430), ([[150],[162],[263],[422],[570]],0x431401420), ([[150],[162],[422],[570],[732]],0x321301340), ([[60],[261],[311],[323],[693]],0x430423412410320120), ([[0],[166],[178],[430],[438],[586]],0x542512541431423403310321), ([[0],[166],[178],[261],[438]],0x310340423), ([[0],[82],[166],[178],[438]],0x210140431231), ([[150],[162],[383],[422],[570]],0x432402430310312321210), ([[150],[162],[422],[570],[712]],0x432403320210412241410), ([[150],[162],[341],[422],[570]],0x420430310321432312210), ([[30],[151],[169],[441],[589]],0x431421402210130), ([[0],[35],[158],[448],[596]],0x420410130341), ([[0],[5],[151],[163],[423],[571]],0x531523502240450510531), ([[0],[55],[158],[176],[448],[596]],0x531341451501520), ([[0],[64],[240],[302],[320],[702]],0x540534513321251501540), ([[0],[158],[176],[231],[596]],0x410421432), ([[0],[157],[302],[320],[702]],0x430423412), ([[0],[158],[176],[560],[596]],0x410421432), ([[0],[158],[176],[596],[620]],0x310321342), ([[0],[158],[176],[596],[728]],0x310321342), ([[0],[158],[176],[596],[698]],0x310321342), ([[0],[158],[176],[445],[596]],0x410421432), ([[0],[158],[176],[246],[596]],0x410421432), ([[0],[67],[158],[176],[596]],0x420432413), ([[0],[158],[171],[176],[596]],0x410431423), ([[0],[80],[158],[176],[596]],0x420410431), ([[0],[158],[176],[259],[596]],0x410421432), ([[150],[155],[173],[443]],0x310120), ([[30],[155],[173],[443]],0x310120), ([[150],[162],[337],[420]],0x321201), ([[150],[162],[235],[420],[570]],0x420410431), ([[150],[162],[325],[420],[570]],0x420410431), ([[150],[155],[167],[425],[575]],0x410421432), ([[60],[156],[168],[426],[576]],0x410421432), ([[150],[162],[420],[564],[570]],0x421401430), ([[150],[162],[420],[570],[624]],0x321301340), ([[150],[438],[588],[720]],0x321301), ([[0],[151],[169],[719]],0x321301), ([[0],[168],[249],[700]],0x210231230), ([[0],[88],[244],[249]],0x210230312310), ([[150],[246],[697],[706]],0x321302), ([[0],[162],[166],[249],[586]],0x432403410421201432)]

def co9 : List (List (List ℕ) × ℕ) := [([[0],[166],[222],[249],[586]],0x431423302412201431), ([[0],[166],[249],[312],[586]],0x432413421312301), ([[0],[166],[249],[342],[586]],0x421432413421312301), ([[0],[166],[249],[402],[586]],0x421432413421312301), ([[0],[166],[249],[432],[586]],0x421431423312301), ([[0],[166],[249],[551],[586]],0x421402430), ([[0],[166],[249],[586],[611]],0x321302340), ([[0],[166],[249],[586],[641]],0x321302340), ([[0],[166],[249],[586],[731]],0x321342402), ([[0],[166],[249],[586],[749]],0x321302340), ([[0],[166],[249],[586],[689]],0x321302340), ([[0],[166],[249],[586],[659]],0x321302340), ([[0],[166],[249],[447]],0x320310321), ([[0],[84],[312],[439],[712]],0x321201130341423), ([[0],[166],[249],[364],[586]],0x321301320342412), ([[0],[54],[312],[439],[712]],0x321201130341423), ([[0],[166],[249],[274],[586]],0x321301320342412), ([[0],[35],[166],[249],[586]],0x321201130341423), ([[0],[166],[184],[249],[586]],0x321201230342413), ([[0],[151],[312],[439]],0x321201130), ([[0],[155],[316],[603]],0x321201130), ([[150],[252],[427],[580]],0x320210231301), ([[150],[245],[312],[702]],0x321201130), ([[0],[9],[170],[235]],0x320310), ([[0],[180],[246],[570]],0x310120230310), ([[0],[9],[259],[434],[691]],0x321302210130340321), ([[240],[252],[427],[575]],0x320210), ([[240],[254],[429],[511],[716]],0x430410120230), ([[240],[254],[429],[541],[716]],0x430410120230), ([[0],[250],[257],[425],[712]],0x310321241), ([[0],[249],[291],[436]],0x321301120230), ([[0],[3],[176],[266],[445]],0x410431423), ([[0],[177],[249],[577]],0x210230312), ([[0],[176],[266],[439],[590],[712]],0x420250530340413), ([[240],[289],[427],[577]],0x321302210), ([[240],[252],[337]],0x210), ([[240],[252],[636]],0x210), ([[240],[252],[684]],0x210), ([[30],[421],[439]],0x210), ([[30],[250],[268]],0x210), ([[60],[250],[268]],0x210), ([[0],[250],[268],[590]],0x310321), ([[150],[156],[444],[702]],0x321302), ([[150],[276],[444],[702]],0x321302), ([[150],[157],[312],[700]],0x320312201), ([[150],[312],[582],[604]],0x321302210310), ([[150],[312],[570],[700]],0x320312301201230), ([[150],[262],[312],[582]],0x310120231321), ([[150],[275],[312],[582]],0x320310120), ([[150],[312],[574],[582]],0x321302310210), ([[150],[312],[379],[700]],0x320312301201230), ([[60],[157],[319],[589]],0x310120230320), ([[150],[203],[312],[700]],0x320312201), ([[0],[166],[418],[698]],0x310320), ([[240],[251],[350],[588]],0x210130320), ([[60],[176],[248],[692]],0x320310120), ([[0],[151],[164],[278],[326],[432],[571]],0x631321201351543503320260623642), ([[0],[152],[256],[314],[350],[417],[697]],0x543504524412502560), ([[0],[32],[164],[278],[326],[432],[571]],0x321301351543501160), ([[0],[152],[237],[256],[314],[350],[697]],0x542502532513302260612)]

def co10 : List (List (List ℕ) × ℕ) := [([[0],[152],[314],[350],[626],[697]],0x543423413403320250523512), ([[150],[294],[312],[587],[647]],0x431421401), ([[150],[294],[312],[348],[587]],0x431321301), ([[150],[294],[312],[587],[677]],0x431421401301320), ([[0],[67],[152],[256],[314],[350],[697]],0x631653523503510561645624), ([[0],[152],[246],[256],[314],[350],[697]],0x653503520210523160562645614), ([[0],[152],[256],[314],[350],[445],[697]],0x642452402450560564615634613), ([[0],[152],[256],[314],[350],[375],[697]],0x420412452450564560635613), ([[0],[37],[152],[256],[314],[350],[697]],0x621631653351523503540460624), ([[0],[152],[186],[256],[314],[350],[697]],0x621632352653513503540460614), ([[0],[152],[256],[314],[350],[515],[697]],0x542562642412402430360615613), ([[0],[152],[256],[314],[337],[350],[697]],0x542512502530462360654635613), ([[0],[152],[256],[314],[350],[636],[697]],0x421432352513521502530452543201360160562645634613), ([[0],[152],[256],[314],[350],[684],[697]],0x521562645605541524462642412402540430360634613), ([[0],[152],[256],[314],[350],[697],[708]],0x652642412402430350645534513), ([[0],[152],[256],[314],[350],[697],[738]],0x421432362602630462652350613643645534513), ([[0],[52],[164],[278],[326],[432],[571]],0x651635531543503320260642), ([[0],[152],[256],[276],[314],[350],[697]],0x632352652512502540460614), ([[0],[152],[256],[314],[350],[575],[697]],0x541524462412402430360634613), ([[0],[152],[256],[314],[350],[397],[697]],0x652542412402430360613), ([[0],[152],[256],[314],[350],[697],[726]],0x652642412402430350513), ([[0],[152],[256],[314],[350],[654],[697]],0x521562605530541524462642412402430360634613), ([[0],[152],[256],[314],[350],[528],[697]],0x652542412402430360613), ([[0],[152],[256],[314],[350],[558],[697]],0x652542412402430360613), ([[0],[66],[164],[278],[326],[432],[571]],0x531321301160651531563635543503320260623642), ([[0],[7],[159],[263],[357],[704]],0x432403320240450520312251), ([[0],[152],[216],[256],[314],[350],[697]],0x621632352653513503540460614), ([[0],[152],[256],[314],[350],[545],[697]],0x542562642412402430615360613), ([[0],[152],[256],[314],[350],[666],[697]],0x653625542412402430543360613), ([[0],[152],[256],[314],[350],[697],[755]],0x621652605645640641624452412402430350534513), ([[0],[152],[256],[314],[350],[648],[697]],0x653625542412402430360543613), ([[0],[152],[256],[314],[350],[678],[697]],0x654605625542540412402430360634613), ([[0],[152],[256],[306],[314],[350],[697]],0x652532512502540460645614), ([[0],[152],[256],[314],[350],[605],[697]],0x651625542642412402430360613), ([[0],[152],[256],[314],[350],[672],[697]],0x530560625542412402430360613), ([[0],[35],[152],[256],[314],[350],[697]],0x532513501160621541461601624), ([[0],[152],[184],[256],[314],[350],[697]],0x652532513542402460614), ([[0],[152],[256],[314],[350],[513],[697]],0x654524412402430534503360634613), ([[0],[152],[256],[314],[350],[412],[697]],0x543524504560625542462642412402430360634613), ([[0],[84],[164],[278],[326],[571]],0x531321341301320250542), ([[0],[152],[256],[314],[350],[364],[697]],0x654534524504412430360613), ([[0],[152],[256],[314],[350],[693],[697]],0x654534524504412402430360634613), ([[0],[152],[256],[314],[350],[352],[697]],0x654534504524412402430360634613), ([[0],[52],[152],[256],[314],[350],[697]],0x651501531523503540460645624), ([[0],[152],[256],[314],[350],[551],[697]],0x521562605645541524462412402430360634613), ([[0],[152],[256],[314],[350],[611],[697]],0x521562605645541524462642412402430360634613), ([[0],[152],[162],[256],[314],[350],[697]],0x632352602653513503540460614), ([[0],[152],[222],[256],[314],[350],[697]],0x620632352653513503540460614), ([[0],[152],[256],[312],[314],[350],[697]],0x630623352652512502540460614), ([[0],[152],[154],[256],[314],[350],[697]],0x652532513542402460614), ([[0],[152],[256],[314],[350],[518],[697]],0x543504524412502560), ([[0],[152],[256],[314],[350],[687],[697]],0x543504524412502560615), ([[0],[152],[256],[314],[334],[350],[697]],0x543524504512530564360613), ([[0],[152],[314],[350],[663],[697]],0x543423413403320250523512), ([[0],[152],[256],[314],[350],[633],[697]],0x654534524504412402430360634613), ([[150],[294],[312],[587],[665]],0x431421401), ([[150],[294],[312],[587],[754]],0x431421401301320), ([[0],[152],[256],[314],[350],[681],[697]],0x654534524412402430360634613), ([[0],[8],[152],[256],[314],[350],[697]],0x631653523503510561645624), ([[0],[152],[195],[256],[314],[350],[697]],0x530513523520562260642614)]

def co11 : List (List (List ℕ) × ℕ) := [([[0],[152],[256],[285],[314],[350],[697]],0x521502562645632643614), ([[0],[152],[214],[256],[314],[350],[697]],0x520532513260632542462602614), ([[0],[152],[256],[314],[350],[543],[697]],0x654524412402430534503360634613), ([[0],[152],[189],[256],[314],[350],[697]],0x542532502513302260), ([[0],[152],[256],[314],[350],[639],[697]],0x654534503524412402430360634613), ([[0],[152],[256],[314],[350],[697],[741]],0x643624604650625642452412402430350534513), ([[0],[152],[350],[369],[697]],0x321302341340), ([[0],[152],[339],[350],[697]],0x320210140312), ([[0],[152],[256],[314],[350],[394],[697]],0x654534524412504430360613), ([[0],[152],[256],[314],[350],[697],[723]],0x654634624604412402430350534513), ([[0],[152],[219],[314],[350],[697]],0x542432412402430350513), ([[0],[152],[314],[350],[669],[697]],0x543423413403320250523512), ([[0],[152],[256],[314],[350],[651],[697]],0x654534524504412402430360634613), ([[0],[152],[314],[350],[399],[697]],0x543413403320250512), ([[0],[152],[314],[350],[530],[697]],0x543413403320250523512), ([[0],[152],[201],[256],[314],[350],[697]],0x652512502261632653513503540460645614), ([[0],[152],[191],[256],[314],[350],[697]],0x652632352653513503540460645614), ([[0],[152],[256],[314],[350],[371],[697]],0x652642542412402430360645634613), ([[0],[152],[256],[281],[314],[350],[697]],0x632352652512502540643453460614), ([[0],[42],[152],[256],[314],[350],[697]],0x653523513503540460645624), ([[0],[77],[164],[278],[326],[432],[571]],0x653543513503320260623642), ([[0],[47],[164],[278],[326],[432],[571]],0x653543513503320260623642), ([[0],[13],[152],[256],[314],[350],[697]],0x653503540543413321302460260645624), ([[0],[151],[164],[231],[326],[432],[571]],0x531321301501160631543341342463), ([[0],[152],[217],[256],[314],[417],[697]],0x652542532312503560261), ([[0],[32],[164],[231],[326],[432],[571]],0x631351321543463501160), ([[0],[152],[217],[237],[256],[314],[697]],0x532342412302403360613261), ([[150],[215],[312],[624],[695]],0x431321301201140), ([[150],[215],[312],[695],[744]],0x431421401), ([[150],[215],[294],[312],[695]],0x421231201), ([[150],[215],[312],[564],[695]],0x431321301), ([[150],[215],[443],[695]],0x310120), ([[150],[215],[312],[695],[702]],0x431421201130), ([[150],[215],[312],[373],[695]],0x431321201140), ([[150],[215],[513],[695]],0x321302210), ([[0],[152],[217],[256],[314],[684],[697]],0x650540564635513625623302312614521261), ([[0],[152],[217],[256],[379],[697]],0x320352543423312524251), ([[0],[152],[217],[256],[409],[697]],0x431453403450524421251), ([[0],[69],[164],[231],[326],[432],[571]],0x651501160631621531543463642), ([[150],[215],[573],[695]],0x321302210), ([[0],[152],[217],[256],[314],[654],[697]],0x531563623302605540312460614521261), ([[0],[152],[199],[217],[256],[697]],0x430453524432413351), ([[0],[152],[217],[229],[256],[697]],0x543413403350321251), ([[0],[50],[152],[217],[256],[314],[697]],0x430463614431423651625362), ([[0],[170],[237],[302],[438],[577]],0x520240210432231352), ([[60],[177],[212],[251],[309],[692]],0x520240230312412251), ([[150],[215],[242],[254],[312],[695]],0x521241231301401150), ([[150],[215],[254],[312],[441],[695]],0x541431401421201301150), ([[60],[158],[225],[320],[426],[595]],0x520210230240432352), ([[0],[159],[224],[263],[704]],0x320240410312241), ([[150],[215],[359]],0x210), ([[150],[215],[389],[695]],0x321302), ([[150],[215],[543],[695]],0x321302210), ([[0],[152],[217],[256],[314],[697],[755]],0x650640654635613625514621251), ([[0],[152],[217],[256],[314],[678],[697]],0x650540564635523312625614251), ([[0],[152],[217],[256],[349],[697]],0x431453403450421251524), ([[150],[215],[580],[695]],0x310120), ([[150],[215],[603],[695]],0x321302210), ([[0],[152],[217],[256],[314],[672],[697]],0x641604450560635513521261), ([[0],[152],[169],[217],[256],[697]],0x430453524432413351)]

def co12 : List (List (List ℕ) × ℕ) := [([[150],[215],[371]],0x210), ([[0],[35],[152],[217],[256],[314],[697]],0x531341423361601523362), ([[0],[152],[184],[217],[256],[314],[697]],0x632352342413502560615361), ([[0],[152],[217],[256],[314],[513],[697]],0x651625542504532312460614261), ([[0],[152],[217],[256],[314],[412],[697]],0x542502560625512532312261), ([[0],[84],[164],[231],[326],[571]],0x531321301341342453), ([[0],[152],[217],[256],[314],[364],[697]],0x652542502532312412261), ([[0],[152],[217],[256],[314],[693],[697]],0x542504520562635513321362302532312460614261), ([[0],[152],[217],[256],[314],[352],[697]],0x652542502512532312261), ([[0],[52],[152],[217],[256],[697]],0x431301351521423352), ([[0],[152],[217],[256],[551],[697]],0x431453504524421432352302312251), ([[0],[152],[217],[256],[611],[697]],0x431453504523524421432352302312251), ([[0],[152],[162],[217],[256],[697]],0x543423403413312351), ([[0],[152],[217],[222],[256],[697]],0x530543524413321342452402412251), ([[0],[152],[217],[256],[312],[697]],0x540534523423302312251), ([[150],[152],[215],[254],[312],[695]],0x521241231302402250), ([[150],[215],[254],[312],[516],[695]],0x541431421201150), ([[150],[215],[254],[312],[685],[695]],0x541431421201504150), ([[150],[215],[254],[319],[695]],0x432302210140340), ([[150],[211],[215],[312]],0x321302210201), ([[150],[215],[254],[312],[332],[695]],0x541431421201301150), ([[150],[215],[312],[661],[695]],0x431321301201140), ([[150],[215],[254],[312],[631],[695]],0x541431401421201301150), ([[150],[215],[312],[546],[695]],0x431321301), ([[150],[215],[312],[695],[750]],0x431421401), ([[150],[215],[254],[312],[679],[695]],0x541431421504201150), ([[150],[215],[229],[254],[695]],0x310321201140240), ([[60],[169],[236],[301],[576]],0x210231342), ([[150],[191],[217],[312]],0x210230312), ([[150],[215],[312],[361]],0x321201130320), ([[150],[215],[312],[422],[695]],0x431321201140), ([[150],[215],[312],[522],[695]],0x431321201140), ([[150],[215],[312],[582],[695]],0x431321201140), ([[150],[193],[215],[312],[695]],0x421231302240), ([[150],[215],[283],[312],[695]],0x421231301140), ([[0],[152],[214],[217],[256],[314],[697]],0x532342413362602513361), ([[0],[152],[217],[256],[314],[543],[697]],0x651625542532312504460614261), ([[0],[152],[189],[217],[256],[314],[697]],0x632352502342413260361), ([[0],[152],[217],[256],[314],[639],[697]],0x652532542504312460512614261), ([[0],[152],[217],[256],[314],[697],[741]],0x642602650625612632312251), ([[0],[152],[217],[314],[369],[697]],0x430423452412451450), ([[0],[152],[217],[303],[314]],0x431403410120130320312), ([[0],[152],[217],[256],[314],[394],[697]],0x652542502532312412261), ([[0],[152],[217],[256],[314],[697],[723]],0x652642602632613321352302312412251), ([[0],[152],[217],[219],[314],[697]],0x432403320352312), ([[0],[152],[217],[314],[669],[697]],0x542432402412), ([[0],[152],[217],[256],[314],[651],[697]],0x652542502532513321362302312261), ([[0],[152],[217],[314],[399],[697]],0x432403420452412), ([[0],[152],[217],[530],[697]],0x432302312), ([[0],[152],[201],[217],[256],[697]],0x321302251352542534413351), ([[0],[152],[191],[217],[256],[314],[697]],0x652632612231342463403413615361), ([[0],[152],[217],[256],[314],[371],[697]],0x532563625645623302312614261), ([[0],[152],[217],[256],[281],[314],[697]],0x431463654624421432362302312615261), ([[0],[42],[152],[217],[256],[314],[697]],0x651621231341463403423625362), ([[0],[77],[164],[231],[326],[432],[571]],0x621641431351563503543463642), ([[0],[47],[164],[231],[326],[432],[571]],0x621651635531503543463642), ([[0],[13],[152],[217],[256],[314],[697]],0x643403423654514421402230625362), ([[0],[34],[164],[316],[326],[432],[571]],0x510531563120260632342453564603605610), ([[0],[55],[152],[162],[256],[314],[697]],0x541531503510140431463524523603342462604610), ([[0],[152],[162],[256],[546],[697]],0x532342543413403450542451)]

def co13 : List (List (List ℕ) × ℕ) := [([[0],[152],[162],[256],[314],[697],[744]],0x632352563613603562605640450514651), ([[0],[152],[162],[256],[294],[314],[697]],0x632342643413403642604450301560160615), ([[0],[152],[162],[256],[667],[697]],0x532342502543413403), ([[0],[152],[162],[256],[697],[750]],0x532342402453513503540), ([[0],[152],[162],[256],[314],[564],[697]],0x632352602653513503540460614), ([[0],[152],[162],[256],[649],[697]],0x532342502543403450413), ([[0],[152],[162],[256],[679],[697]],0x532342502543413403450), ([[0],[152],[162],[256],[552],[697]],0x532342502543413403301150), ([[0],[152],[162],[256],[697],[732]],0x532342402453513503301140), ([[0],[152],[162],[256],[612],[697]],0x532342502543413403450301150), ([[0],[152],[256],[314],[375],[564],[697]],0x521502542540564605640460634613), ([[150],[157],[312],[679]],0x321201), ([[0],[7],[159],[321],[541],[704]],0x520240410150540514431420351523), ([[0],[152],[256],[314],[564],[641],[697]],0x652542642412402645604430360613), ([[0],[152],[256],[314],[564],[592],[697]],0x541524462412402604430360613), ([[0],[152],[256],[314],[551],[564],[697]],0x642452652512654502605530360613), ([[0],[152],[256],[314],[564],[697],[731]],0x652642542412402645504430350513), ([[0],[152],[256],[314],[564],[611],[697]],0x652542642412645402604430360613), ([[0],[152],[256],[314],[342],[564],[697]],0x652542512502605530360613), ([[0],[152],[256],[314],[432],[564],[697]],0x541461624452652512502530360613), ([[0],[152],[222],[256],[314],[564],[697]],0x620632352653513503540460614), ([[0],[152],[256],[314],[402],[564],[697]],0x652542512502605530360613), ([[0],[152],[256],[312],[314],[564],[697]],0x652532512502605540460614), ([[0],[152],[195],[256],[314],[564],[697]],0x531503563623605520562260642614), ([[0],[152],[256],[285],[314],[564],[697]],0x520532563643614), ([[0],[69],[152],[314],[564],[697]],0x421401430251350523150), ([[0],[152],[314],[369],[564],[697]],0x431403420351230350), ([[0],[39],[152],[314],[564],[697]],0x421401430350523), ([[0],[50],[164],[326],[571],[663]],0x541531501520240432), ([[0],[152],[314],[399],[564],[697]],0x543413403420250512), ([[0],[152],[191],[256],[314],[564],[697]],0x652632352653513503605540460614), ([[0],[152],[256],[314],[371],[564],[697]],0x541524562512502605530360613), ([[0],[152],[256],[281],[314],[564],[697]],0x632352652512653502605540460614), ([[0],[42],[152],[256],[314],[564],[697]],0x653523513503605540460624), ([[0],[77],[164],[326],[432],[571],[663]],0x521541461564634604620250532), ([[0],[47],[164],[326],[432],[571],[663]],0x654634614604605620250532), ([[0],[13],[152],[256],[314],[564],[697]],0x540530563513643413321302460260624), ([[150],[154],[215],[316]],0x310120230312), ([[0],[164],[300],[303],[571]],0x321302301340), ([[150],[154],[305],[316]],0x321302210130), ([[150],[154],[161],[316]],0x310120230312), ([[150],[154],[316],[604]],0x210130320312), ([[150],[154],[316],[341]],0x210130320312), ([[150],[154],[316],[712]],0x210130320312), ([[0],[152],[178],[256],[314],[353],[697]],0x542564605614530), ([[0],[53],[152],[178],[256],[314],[697]],0x410160651625531), ([[0],[152],[173],[178],[256],[314],[697]],0x620652532240615), ([[0],[78],[152],[178],[256],[314],[697]],0x531561625601140), ([[0],[11],[159],[267],[325],[708]],0x310150540420), ([[0],[152],[178],[256],[314],[652],[697]],0x542564605530614), ([[0],[152],[178],[202],[256],[314],[697]],0x532563603340615), ([[0],[152],[256],[280],[314],[567],[697]],0x543463613351521201160603614320352), ([[0],[7],[159],[263],[541],[704]],0x540520240430423413), ([[150],[257],[319],[337],[594]],0x432413403), ([[150],[282],[409],[422],[695]],0x431421401), ([[150],[229],[282],[422],[695]],0x432412402), ([[0],[264],[344],[379],[571]],0x432412312301340), ([[0],[152],[284],[291],[424],[697]],0x530523542512), ([[0],[39],[152],[284],[424],[697]],0x432452514401120250), ([[0],[152],[284],[339],[424],[697]],0x432403310150)]

def co14 : List (List (List ℕ) × ℕ) := [([[0],[152],[284],[381],[424],[697]],0x542532512513301150), ([[150],[162],[282],[422],[695]],0x432412402), ([[150],[282],[342],[422],[695]],0x431421401), ([[150],[282],[422],[432],[695]],0x431421401321), ([[0],[7],[159],[263],[291],[431],[704]],0x632603320260640654312261), ([[150],[282],[419],[422],[695]],0x431421401402), ([[150],[282],[359],[422],[695]],0x431421401402), ([[150],[282],[389],[422],[695]],0x431421402), ([[150],[282],[422],[520],[695]],0x431421401), ([[150],[282],[422],[695],[700]],0x431321301403), ([[240],[350],[577],[692]],0x210231), ([[150],[191],[282],[422],[695]],0x432412402), ([[150],[282],[371],[422],[695]],0x431421401402), ([[30],[168],[270],[440],[713]],0x432412402), ([[60],[249],[311],[359],[586]],0x432413403310), ([[150],[159],[328],[434],[573]],0x431321302240241), ([[150],[219],[328],[434],[573]],0x431321302240241), ([[30],[171],[319],[425],[594]],0x310320312241341423403420240410), ([[150],[254],[282],[328],[668],[695]],0x520542534513501120413241), ([[150],[254],[282],[328],[529],[695]],0x520542534513501120413241), ([[150],[254],[282],[319],[695]],0x431301120241432402431403340), ([[150],[229],[254],[282],[695]],0x421201230342413403412401140), ([[0],[152],[256],[284],[670],[697]],0x531543504420), ([[0],[152],[256],[284],[531],[697]],0x531543504420), ([[0],[8],[152],[256],[297],[697]],0x542514504430), ([[0],[8],[256],[387],[697]],0x320340413), ([[0],[8],[87],[256],[697]],0x320240412), ([[0],[8],[152],[207],[256],[697]],0x430350523513), ([[0],[8],[152],[267],[697]],0x432413403), ([[0],[8],[191],[440],[579]],0x430413421), ([[0],[8],[42],[440],[579]],0x430413421), ([[0],[8],[221],[440],[579]],0x430413421), ([[0],[8],[256],[355],[697]],0x421402430), ([[0],[8],[55],[256],[697]],0x431403420), ([[0],[8],[175],[256],[697]],0x431403420), ([[0],[8],[152],[515],[697]],0x420230310), ([[0],[8],[152],[695],[697]],0x310340423413), ([[0],[568],[719]],0x210), ([[0],[8],[256],[697],[744]],0x321302340413), ([[0],[8],[256],[294],[697]],0x421402430413), ([[0],[8],[152],[256],[667],[697]],0x531543423403), ([[0],[8],[152],[256],[697],[750]],0x543523513503510541), ([[0],[8],[152],[256],[649],[697]],0x531543403410423451), ([[0],[8],[152],[256],[679],[697]],0x543423413403410451), ([[0],[579],[659]],0x210), ([[0],[8],[256],[654],[697]],0x421402430413), ([[0],[8],[204],[256],[697]],0x431403420412), ([[0],[579],[622]],0x210), ([[0],[7],[15],[159],[263],[704]],0x410150530340450534524413351), ([[0],[8],[152],[256],[353],[697]],0x541524432302250504430), ([[0],[8],[53],[152],[256],[697]],0x521502532342403350240), ([[0],[8],[152],[173],[256],[697]],0x531503523342402250340), ([[0],[8],[152],[256],[391],[697]],0x531543423302250524), ([[0],[8],[152],[256],[331],[697]],0x531543423302250524), ([[0],[8],[152],[256],[361],[697]],0x531543423302250524), ([[0],[8],[152],[256],[697],[725]],0x541524504510531), ([[0],[8],[152],[256],[522],[697]],0x531543423302250), ([[0],[8],[152],[256],[697],[702]],0x431453523302240524), ([[0],[8],[152],[256],[582],[697]],0x531543423302250), ([[0],[174],[248],[634],[719]],0x431403321320342412402)]

def co15 : List (List (List ℕ) × ℕ) := [([[0],[174],[248],[585],[719]],0x320340413321342412402), ([[0],[8],[152],[256],[552],[697]],0x531543423403302250), ([[0],[8],[152],[256],[697],[732]],0x510130540514531341453523503541302240), ([[0],[8],[152],[256],[612],[697]],0x531543423403410302250451), ([[0],[174],[248],[664],[719]],0x432403320342412402), ([[0],[174],[248],[525],[719]],0x320340423342412402), ([[0],[8],[152],[193],[256],[697]],0x541534423402250), ([[0],[8],[152],[256],[373],[697]],0x531543423302250524), ([[0],[8],[152],[256],[283],[697]],0x531543423302250), ([[0],[155],[248],[719]],0x320312201), ([[0],[174],[248],[335],[719]],0x431403321320342412402), ([[0],[174],[248],[425],[719]],0x320340413321342412402), ([[0],[8],[152],[256],[682],[697]],0x430450514524432302250), ([[0],[8],[152],[232],[256],[697]],0x430350513523342402250), ([[0],[8],[75],[304],[440],[579]],0x543524504432413532312351), ([[0],[8],[152],[256],[652],[697]],0x541524432302250504430), ([[0],[8],[152],[202],[256],[697]],0x531523342402250503340), ([[0],[8],[152],[256],[697],[747]],0x542514504530), ([[0],[8],[152],[256],[567],[697]],0x541504430524432302250), ([[0],[8],[256],[578],[697]],0x320340413), ([[0],[8],[152],[256],[657],[697]],0x430450524514), ([[0],[8],[152],[697],[717]],0x432413403), ([[0],[8],[152],[256],[537],[697]],0x541504524432302250), ([[0],[8],[152],[256],[411],[697]],0x410431423302250), ([[0],[8],[152],[256],[441],[697]],0x531543423302250), ([[0],[8],[152],[256],[351],[697]],0x541431423302250), ([[0],[8],[69],[256],[697]],0x431403420), ([[0],[8],[256],[369],[697]],0x421402430), ([[0],[8],[152],[256],[549],[697]],0x542514504430), ([[0],[8],[152],[256],[697],[753]],0x541524504530532302240), ([[0],[8],[256],[279],[697]],0x431403320), ([[0],[8],[152],[256],[697],[729]],0x542514504530), ([[0],[8],[152],[256],[561],[697]],0x430450514524432302250), ([[0],[8],[152],[609],[697]],0x432413403), ([[0],[8],[152],[256],[676],[697]],0x541524504432302250), ([[0],[8],[39],[152],[256],[697]],0x530320240412251), ([[0],[8],[152],[256],[339],[697]],0x431403420250451), ([[0],[8],[152],[256],[381],[697]],0x410431423302250), ([[0],[8],[152],[256],[670],[697]],0x541524432302250504430), ([[0],[8],[152],[256],[531],[697]],0x541524432302250504430), ([[0],[152],[323],[695],[697]],0x410130320), ([[0],[152],[599],[695],[697]],0x410130320), ([[0],[152],[539],[695],[697]],0x410130320), ([[0],[67],[152],[695],[697]],0x310340423413), ([[0],[5],[157],[261],[700],[702]],0x421401130340251), ([[0],[152],[175],[695],[697]],0x310320240140), ([[0],[5],[182],[261],[429],[702]],0x520230310150540534), ([[0],[5],[242],[261],[429],[702]],0x520540534512), ([[0],[88],[259],[427],[596]],0x432412201), ([[0],[259],[427],[577],[596]],0x431403310321), ([[0],[241],[261],[429],[702]],0x431403410321), ([[0],[259],[427],[517],[596]],0x430410421), ([[0],[208],[259],[427],[596]],0x432412201), ([[0],[5],[210],[261],[429],[702]],0x543504510521), ([[0],[5],[188],[264],[432],[571]],0x520210150510531543), ([[0],[259],[298],[427],[596]],0x420410431), ([[0],[5],[150],[261],[429],[702]],0x543504510521), ([[0],[5],[39],[264],[432],[571]],0x520210150510531543), ([[0],[259],[388],[427],[596]],0x431421201), ([[0],[259],[278],[427],[596]],0x421402210231)]

def co16 : List (List (List ℕ) × ℕ) := [([[0],[248],[259],[427],[596]],0x421402410231), ([[0],[188],[259],[427],[596]],0x410420432), ([[0],[162],[261],[429],[702]],0x410430423), ([[0],[5],[261],[429],[605],[702]],0x410450530523), ([[0],[5],[261],[429],[545],[702]],0x510140450530523), ([[0],[5],[261],[429],[575],[702]],0x510140450530523), ([[0],[5],[261],[429],[515],[702]],0x540410150530523), ([[0],[5],[248],[264],[432],[571]],0x521201150531543), ([[0],[259],[286],[427],[596]],0x420410431), ([[0],[259],[427],[596],[736]],0x430310321), ([[0],[259],[427],[568],[596]],0x430410421), ([[0],[5],[261],[429],[702],[713]],0x510540430423), ([[0],[5],[261],[429],[702],[743]],0x510140540430423), ([[0],[5],[261],[384],[429],[702]],0x510130350540524), ([[0],[5],[189],[264],[432],[571]],0x521201150531543), ([[0],[5],[69],[264],[432],[571]],0x521201150531543), ([[0],[5],[12],[261],[429],[702]],0x543504510130320342), ([[0],[5],[71],[261],[429],[702]],0x543504510130320), ([[0],[5],[250],[261],[429],[702]],0x543504510130320), ([[0],[5],[261],[371],[429],[702]],0x542504510120230), ([[0],[256],[259],[427],[596]],0x410420432), ([[0],[259],[427],[596],[706]],0x430310321), ([[0],[259],[427],[596],[628]],0x430310321), ([[0],[222],[261],[429],[702]],0x432413301), ([[0],[259],[427],[596],[676]],0x321301340), ([[0],[259],[427],[596],[658]],0x430310321), ([[0],[5],[261],[429],[672],[702]],0x542412402450530523), ([[0],[5],[261],[429],[702],[755]],0x542512502501140540430423), ([[0],[5],[261],[429],[654],[702]],0x542412402401150540430423453), ([[0],[5],[261],[429],[684],[702]],0x432403420452412451453), ([[0],[5],[261],[355],[429],[702]],0x532302312513501301350150540524), ([[0],[196],[259],[427],[596]],0x410420432), ([[0],[259],[427],[596],[646]],0x321301340), ([[0],[259],[427],[596],[748]],0x430310321), ([[0],[5],[261],[429],[533],[702]],0x520530523542402210412), ([[0],[5],[261],[563],[702]],0x432302312341210), ([[0],[5],[204],[261],[429],[702]],0x532302312201150250540534), ([[0],[5],[219],[432],[571]],0x310321342302240), ([[0],[5],[55],[261],[429],[702]],0x530523302312201150540534310), ([[0],[166],[259],[427]],0x321201), ([[0],[259],[427],[596],[609]],0x321301340), ([[0],[259],[427],[579],[596]],0x421431301), ([[0],[50],[261],[429],[702]],0x410431130321), ([[0],[69],[259],[427],[596]],0x421402410421231), ([[0],[39],[259],[427],[596]],0x410420432421), ([[0],[2],[7],[159],[263],[431],[704]],0x640420260630310160614361651645), ([[0],[58],[157],[261],[429],[702]],0x320312201150541250540534431), ([[0],[5],[178],[261],[429],[702]],0x521502540534231), ([[0],[5],[207],[264],[432],[571]],0x541524432302210512201150531543), ([[0],[5],[261],[336],[429],[702]],0x320352502310210150540524), ([[0],[5],[261],[366],[429],[702]],0x520532302310210150540524), ([[0],[259],[427],[562],[596]],0x321342402403410421), ([[0],[259],[427],[596],[622]],0x421432302403310321), ([[0],[5],[261],[429],[702],[725]],0x420452502510210140430423), ([[0],[5],[261],[429],[635],[702]],0x410420452502210150530523), ([[0],[5],[261],[429],[695],[702]],0x430310341453504410423150530523), ([[0],[5],[261],[429],[671],[702]],0x510120240452504530523), ([[0],[5],[261],[429],[702],[754]],0x520210140542504430423), ([[0],[5],[261],[429],[568],[702]],0x542402210150504530523), ([[0],[5],[261],[429],[653],[702]],0x542504402410210150530523)]

def co17 : List (List (List ℕ) × ℕ) := [([[0],[5],[261],[429],[683],[702]],0x542402410502210150530523), ([[0],[5],[261],[354],[429],[702]],0x532302310502210150540524), ([[0],[5],[53],[264],[432],[571]],0x543513501140421), ([[0],[5],[261],[280],[429],[702]],0x542504510120230), ([[0],[259],[427],[719]],0x321302), ([[0],[259],[360],[427]],0x320312), ([[0],[88],[261],[429],[702]],0x321341401430423), ([[0],[5],[202],[264],[432],[571]],0x543513501140421), ([[0],[5],[261],[429],[702],[730]],0x432403410120250), ([[0],[5],[261],[429],[658],[702]],0x532503510120240), ([[0],[5],[208],[261],[429],[702]],0x543504510130320), ([[0],[5],[261],[429],[532],[702]],0x532503510120240), ([[0],[5],[261],[429],[562],[702]],0x532503510120240), ([[0],[5],[261],[429],[527],[702]],0x421402452502210150530523), ([[0],[5],[261],[429],[702],[707]],0x521502542402210140430423), ([[0],[5],[261],[429],[587],[702]],0x420412452401502210150530523), ([[0],[259],[427],[596],[730]],0x421432302310321), ([[0],[259],[427],[596],[700]],0x421432302310321), ([[0],[5],[261],[429],[557],[702]],0x421402452502210150530523), ([[0],[5],[261],[429],[702],[737]],0x521502542402210140430423), ([[0],[5],[261],[429],[617],[702]],0x420452412401502210150530523), ([[0],[5],[261],[429],[677],[702]],0x542402210150504530523), ([[0],[5],[261],[429],[538],[702]],0x542402210150504530523), ([[0],[5],[174],[261],[429],[702]],0x532302312251310150540524432), ([[0],[5],[157],[198],[261],[429],[702]],0x640650645634423412261), ([[0],[5],[157],[261],[378],[429],[702]],0x630650635643423312261), ([[0],[5],[157],[261],[288],[429],[702]],0x630650635643423312261), ([[0],[168],[261],[429],[702]],0x420430413321412231), ([[0],[259],[280],[427],[596]],0x430410431423312), ([[0],[250],[259],[427],[596]],0x430420432413321), ([[0],[157],[237],[261],[429],[702]],0x310321201250542150540534), ([[0],[5],[67],[264],[326],[432],[571]],0x653613601120251542504460), ([[0],[177],[261],[429],[702]],0x431401430423), ([[0],[157],[207],[261],[429],[702]],0x410130431321201250540534542432), ([[0],[5],[261],[429],[526],[702]],0x430310341423453150504530523), ([[0],[5],[261],[429],[702],[706]],0x530310351523543140504430423), ([[0],[5],[261],[429],[586],[702]],0x430310341423453524402410502210150530523), ([[0],[5],[173],[264],[432],[571]],0x543513501140421), ([[0],[259],[427],[611]],0x321301), ([[0],[259],[427],[581]],0x321301), ([[0],[259],[421],[427],[596]],0x420410431412231), ([[0],[5],[261],[429],[676],[702]],0x532503510120240), ([[0],[5],[261],[429],[537],[702]],0x532503510120240), ([[0],[152],[259],[321],[427],[596]],0x530310150520542), ([[0],[259],[427],[596],[715]],0x420430410413421), ([[0],[157],[261],[429],[632],[702]],0x310120321241401450530523), ([[0],[5],[261],[429],[692],[702]],0x541504530523), ([[0],[5],[261],[429],[512],[702]],0x541504530523), ([[0],[157],[261],[416],[429],[702]],0x510130350540524), ([[0],[157],[236],[261],[429],[702]],0x510120250540534), ([[0],[259],[427],[596],[607]],0x430410413421), ([[0],[259],[427],[547],[596]],0x430410421), ([[0],[157],[261],[429],[446],[702]],0x510140450530523), ([[0],[5],[261],[385],[429],[702]],0x531501301150540524), ([[0],[5],[68],[264],[432],[571]],0x520210150510531543), ([[0],[5],[85],[261],[429],[702]],0x521501201150540534), ([[0],[4],[9],[265],[433],[706]],0x531503320210251541534), ([[0],[157],[261],[356],[429],[702]],0x510130350540524), ([[0],[157],[176],[261],[429],[702]],0x510120250540534), ([[0],[170],[261],[429],[702]],0x310320240410412431231321)]

def co18 : List (List (List ℕ) × ℕ) := [([[0],[218],[259],[427],[596]],0x410420432), ([[0],[158],[259],[427],[596]],0x410420432), ([[0],[259],[344],[427],[596]],0x320210240412231), ([[0],[157],[261],[429],[702],[734]],0x310120321251501530540514534523), ([[0],[157],[261],[429],[566],[702]],0x310120321241401450530523534), ([[0],[5],[261],[429],[614],[702]],0x540530523514), ([[0],[5],[261],[429],[681],[702]],0x540530523514), ([[0],[5],[157],[261],[386],[429],[702]],0x630650635643423312624412261), ([[0],[5],[14],[261],[429],[702]],0x542504510120240432), ([[0],[164],[259],[427],[596]],0x210140421231), ([[0],[157],[261],[429],[536],[702]],0x310120321241401450530523534423), ([[0],[5],[256],[261],[429],[702]],0x420410421432452150502540534), ([[0],[5],[166],[261],[429],[702]],0x543504510130320), ([[0],[5],[261],[346],[429],[702]],0x542504510120230), ([[0],[252],[259],[427],[596]],0x410420432421231), ([[0],[5],[226],[261],[429],[702]],0x543504510130320), ([[0],[5],[197],[264],[432],[571]],0x543513501140421), ([[0],[5],[167],[264],[432],[571]],0x543513501140421), ([[240],[252],[587],[659]],0x321302301210), ([[150],[432],[552],[695]],0x321302301), ([[150],[432],[695],[732]],0x321302201), ([[0],[152],[172],[237],[298],[697]],0x420230350513), ([[0],[152],[172],[298],[687],[697]],0x541504430423), ([[150],[152],[162],[600]],0x321302), ([[0],[152],[172],[298],[639],[697]],0x541504430423), ([[0],[35],[152],[172],[298],[697]],0x530543504514310150521), ([[0],[152],[170],[207],[284],[298],[697]],0x432352512562561635613603350), ([[0],[152],[170],[284],[298],[657],[697]],0x532542412462461654615605540), ([[0],[152],[170],[284],[298],[697],[729]],0x632612642452564615605640), ([[150],[432],[612],[695]],0x320312301), ([[0],[12],[152],[298],[697],[729]],0x510521542504530), ([[0],[155],[166],[711]],0x320310120231), ([[0],[152],[270],[316],[322],[355],[697]],0x540534523410362603150560160650), ([[0],[156],[162],[303],[358],[571]],0x420432302210140431301350), ([[270],[654],[671]],0x210), ([[30],[168],[282],[683],[713]],0x432312302), ([[60],[311],[347],[545],[586]],0x432312302), ([[30],[311],[347],[545],[586]],0x432312302), ([[0],[168],[282],[286],[683],[713]],0x320342452412), ([[150],[250],[294],[298],[665],[695]],0x542432402302310), ([[150],[162],[294],[665],[695]],0x432312302), ([[150],[294],[342],[665],[695]],0x431321301), ([[150],[294],[432],[665],[695]],0x431321301), ([[150],[222],[294],[665],[695]],0x432312302), ([[150],[294],[402],[665],[695]],0x431321301), ([[150],[294],[312],[665],[695]],0x431321301), ([[60],[169],[283],[287],[684],[714]],0x542432412312301), ([[240],[348],[684]],0x210), ([[240],[293],[348],[591]],0x321201), ([[150],[275],[443],[702]],0x310120), ([[0],[250],[358],[513]],0x320310321), ([[240],[252],[587],[622]],0x321301302), ([[150],[162],[280],[379],[707]],0x431301320342), ([[150],[162],[280],[570],[707]],0x431301320342413), ([[150],[162],[280],[349]],0x321302), ([[150],[162],[280],[690]],0x320312), ([[0],[7],[159],[341],[537],[704]],0x530320250510140342312251543341451524), ([[0],[9],[152],[530],[697]],0x420210231140430423), ([[0],[9],[152],[445],[697]],0x420230310), ([[150],[296],[328],[573],[710]],0x430310140430423)]

def co19 : List (List (List ℕ) × ℕ) := [([[150],[296],[328],[573],[590]],0x320240430310140430423), ([[0],[7],[159],[443],[541],[704]],0x540520240430423413), ([[0],[152],[216],[436],[564],[697]],0x521532543342413403), ([[0],[152],[436],[545],[564],[697]],0x542432412402504430310150), ([[0],[152],[436],[564],[697],[743]],0x531501530340423352312302140), ([[0],[152],[293],[436],[564],[697]],0x543423413403504420210241150412), ([[0],[67],[152],[436],[564],[697]],0x432403453523513), ([[0],[152],[246],[436],[564],[697]],0x431403453523504420210150), ([[0],[152],[436],[445],[564],[697]],0x421402452532504530513), ([[0],[64],[252],[326],[571],[663]],0x531301150340540524502512), ([[0],[5],[157],[441],[569],[702]],0x431403453503520240), ([[0],[8],[152],[436],[564],[697]],0x432403453523513), ([[0],[152],[306],[436],[564],[697]],0x543523342413403), ([[0],[152],[436],[564],[605],[697]],0x541524532432312302), ([[0],[152],[436],[564],[697],[713]],0x531541524432532312302), ([[0],[152],[263],[436],[564],[697]],0x543523342413403512241), ([[0],[37],[252],[326],[571],[663]],0x410431351521532502), ([[0],[152],[186],[436],[564],[697]],0x543423413403504420210150), ([[0],[152],[436],[515],[564],[697]],0x542432412402504430350513), ([[0],[152],[414],[436],[564],[697]],0x543423413403504420210241150), ([[0],[35],[252],[326],[571],[663]],0x542532512502504510140431351531), ([[0],[52],[152],[436],[564],[697]],0x540410451510521241431423403), ([[0],[152],[201],[436],[564],[697]],0x542402450412251520532543413403513), ([[0],[152],[276],[436],[564],[697]],0x543523342413403), ([[0],[152],[436],[564],[575],[697]],0x542532432312302504410150), ([[0],[152],[384],[436],[564],[697]],0x543423413403504420210241150), ([[0],[84],[152],[436],[564],[697]],0x543423413403504410120250241421), ([[0],[152],[199],[436],[564],[697]],0x431403423352), ([[0],[152],[178],[355],[436],[697]],0x321342302403350351), ([[0],[175],[178],[436],[697]],0x321201301140), ([[0],[12],[152],[436],[664],[697]],0x521541421452534504), ([[0],[12],[152],[436],[549],[697]],0x521541421402430504432250), ([[0],[12],[152],[436],[697],[753]],0x421451521542504530532), ([[0],[12],[152],[279],[436],[697]],0x521531321352503340), ([[0],[12],[152],[436],[697],[729]],0x421451521542504530), ([[0],[12],[152],[436],[561],[697]],0x521541421452504432430), ([[150],[161],[327],[706]],0x320210130), ([[0],[82],[280],[328],[693]],0x432402410130341), ([[0],[82],[280],[328],[723]],0x432402410130341), ([[0],[82],[280],[328],[394]],0x431301120241432), ([[0],[6],[55],[88],[286],[304],[440],[577]],0x610651625120231572271732763746654726623624632603732402302230), ([[0],[82],[280],[328],[615]],0x420410130341), ([[0],[82],[280],[328],[555]],0x210130341241), ([[0],[82],[280],[328],[525]],0x431301120241), ([[210],[251],[293],[598]],0x321301), ([[0],[82],[358],[693]],0x210230310120231), ([[60],[306],[336],[701]],0x320210130), ([[150],[185],[316],[573]],0x321201130), ([[0],[173],[293],[598]],0x320210130), ([[150],[215],[316],[573]],0x321201130), ([[0],[150],[325],[348],[434],[697]],0x431403420450520), ([[0],[34],[254],[280],[328],[571]],0x432302210250510), ([[0],[150],[235],[348],[434],[697]],0x431403420450520), ([[0],[150],[348],[355],[434],[697]],0x421402430350450530), ([[0],[55],[150],[348],[434],[697]],0x432453514503510), ([[0],[150],[175],[348],[434],[697]],0x431403420250450520), ([[0],[174],[235],[248],[342],[428],[691]],0x651621642634432413423312302260), ([[0],[6],[150],[254],[271],[434],[697]],0x540410130530320342413461), ([[0],[174],[205],[248],[428],[691]],0x431321302250), ([[0],[6],[150],[157],[348],[434],[697]],0x542504530513361320)]

def co20 : List (List (List ℕ) × ℕ) := [([[0],[6],[150],[254],[348],[434],[600],[697]],0x542504530360643423613671604620), ([[0],[174],[248],[342],[428],[564],[691]],0x542532512312502560), ([[0],[6],[150],[254],[348],[434],[570],[697]],0x542504530320362613671), ([[0],[174],[248],[428],[534],[691]],0x321241402450), ([[0],[6],[150],[254],[348],[379],[434]],0x632352513541502540), ([[0],[174],[248],[342],[403],[428]],0x210241402430150541431), ([[0],[6],[75],[260],[286],[304],[440]],0x640654624652635452512), ([[0],[175],[260],[286],[440]],0x321301201140), ([[0],[6],[41],[162],[254],[332],[697]],0x542512412231352503510521542160), ([[0],[6],[162],[254],[332],[341],[697]],0x542402410431351521160), ([[0],[5],[11],[277],[327],[445],[582]],0x410130320240430423312351301350261), ([[0],[6],[84],[272],[322],[440],[577]],0x321302241240432413301320352350160), ([[0],[6],[162],[254],[332],[431],[697]],0x521531341401420452160), ([[0],[274],[286],[519]],0x321302310), ([[0],[3],[9],[175],[301]],0x410130320), ([[0],[3],[9],[175],[271]],0x410430320), ([[0],[3],[9],[175],[721]],0x410430320), ([[0],[9],[175],[613]],0x320210), ([[0],[9],[175],[350]],0x320210), ([[0],[9],[78],[312]],0x321301), ([[0],[9],[50],[175]],0x320310), ([[0],[3],[9],[175],[186]],0x410430320), ([[0],[3],[9],[175],[276]],0x410430320), ([[0],[3],[9],[175],[366]],0x410430320), ([[0],[3],[9],[121],[175]],0x410130420), ([[0],[3],[9],[175],[421]],0x410130320), ([[0],[3],[9],[175],[252]],0x410130320), ([[0],[3],[9],[156],[175]],0x432302340403310420), ([[0],[3],[9],[175],[541]],0x410430320), ([[0],[9],[175],[511]],0x320210), ([[0],[9],[175],[680]],0x320210), ([[0],[9],[175],[410]],0x320210), ([[0],[9],[175],[230]],0x320210), ([[0],[3],[9],[175],[246]],0x410430320), ([[60],[160],[177],[262],[428],[444],[595]],0x632613643403450520624452562542514431463423362604620610651), ([[60],[160],[262],[428],[444],[511],[595]],0x654624452534564604523362603562612602210410610160621650530), ([[60],[160],[262],[428],[444],[595],[691]],0x654524462634654504623352652512502210410150530563503560510521), ([[60],[160],[171],[262],[444],[595]],0x321302251240450514521532513503310150531520), ([[0],[72],[172],[213],[244],[577]],0x542534523342413421251542301531350), ([[0],[72],[172],[244],[303],[426]],0x542504520240410431321241432), ([[0],[72],[172],[244],[333],[440],[577]],0x632612231351543504460641), ([[0],[72],[393],[440],[577]],0x321302240), ([[0],[72],[172],[244],[295],[440]],0x530543340423412450), ([[0],[248],[358],[513]],0x210230), ([[0],[244],[270],[426],[440],[519]],0x420230350540514401150), ([[0],[166],[244],[249],[426],[440]],0x420230342340450534413), ([[0],[166],[244],[440],[519]],0x310321241302240), ([[0],[180],[420],[440]],0x321301), ([[150],[154],[256],[305]],0x210130320312), ([[150],[154],[256],[712]],0x210130320312), ([[150],[154],[256],[604]],0x210130320312), ([[0],[5],[155],[277],[445]],0x410130340420412), ([[0],[6],[88],[304],[621]],0x210140421231342), ([[0],[6],[88],[304],[699]],0x210140421231342), ([[0],[6],[88],[440],[445],[593]],0x321341403320352542402), ([[0],[31],[440],[593]],0x321201), ([[0],[88],[248],[705]],0x210231), ([[0],[248],[388],[705]],0x210231), ([[0],[180],[440],[593]],0x321201), ([[0],[248],[579],[705]],0x210231)]

def co21 : List (List (List ℕ) × ℕ) := [([[0],[248],[519],[705]],0x321201), ([[0],[6],[88],[159],[440],[577],[593]],0x542412201140451564635615402231130514431351531), ([[0],[152],[245],[337],[434],[571]],0x432412231413301150), ([[0],[31],[251],[440]],0x321301), ([[0],[158],[251],[331],[440]],0x431301340423), ([[0],[158],[251],[440],[702]],0x430410130340423), ([[0],[67],[152],[245],[434]],0x310340420210423312), ([[0],[180],[251],[440]],0x321301), ([[0],[158],[251],[440],[630]],0x431401430423), ([[0],[158],[251],[440],[732]],0x430410130340423), ([[0],[248],[437],[519]],0x321301), ([[0],[158],[251],[440],[678]],0x430410431423), ([[0],[88],[327],[688]],0x320310), ([[0],[154],[158],[244],[333],[440]],0x421251531543504420), ([[0],[154],[158],[244],[393],[440]],0x421251531543504420), ([[0],[6],[154],[158],[244],[343],[440],[577]],0x632302372672742764736756734453635513371), ([[0],[43],[154],[158],[244],[440],[577]],0x632302342413361621453), ([[0],[73],[154],[158],[244],[440],[577]],0x632302342413361621201453), ([[0],[154],[158],[440],[577],[594]],0x510541530524), ([[0],[154],[158],[244],[373],[440],[577]],0x540410431321421261201352342), ([[0],[46],[248],[320],[324],[444],[691]],0x543513341463403523), ([[0],[154],[158],[440],[534],[577]],0x430410451524), ([[0],[154],[158],[244],[403],[440],[577]],0x540410431321421261201352342), ([[150],[256],[396],[713]],0x321201230), ([[60],[520],[557]],0x210), ([[0],[88],[155],[261]],0x310320), ([[30],[116],[244],[352]],0x321301120), ([[0,30,89,120],[8,128],[18,47,77,107,347,407],[44,104,164,193,224,283,344,404,463,643,733],[48,138,197,348,377,438,598,647],[174,228,318,473,557,617],[194,284,314,523,553,583,613],[202,232,292,322,382,412,531,561,591,621,711,741],[209,239,389,419,520,538,550,568,580,610,659,677,689,718,748,754],[264,294,343,433,593,642,714,744],[276,306,492,575,605],[450,456,462,468,474,480,486,498,504,540,546,552,558,564,630,636,648,654,660,666,672,678,684,720,726,732,738,750,755]],0x5434034101303717637967535035a03a0a204a3a42a74ab7b979a79b77b5b87361a93ba7a87ab8b48a24b989489a4a14451521241741a673606106a1a96936a91420421ba9824), ([[0],[56],[69],[320]],0x310120), ([[0],[31],[271],[439]],0x320310120210), ([[30],[151],[273],[441],[686]],0x431421201230130), ([[240],[429],[564],[607]],0x210231302310), ([[210],[250],[439],[544]],0x321302310120), ([[240],[429],[559],[564]],0x210230), ([[240],[429],[564],[727]],0x310320), ([[240],[277],[429],[564]],0x321302210130), ([[240],[429],[558],[674]],0x320310120231), ([[240],[429],[564],[751]],0x310320), ([[240],[429],[547],[564]],0x210230), ([[30],[250],[439],[684]],0x320210), ([[240],[289],[429],[564]],0x310120), ([[240],[429],[564],[588]],0x320310), ([[0],[67],[245],[434],[679]],0x310320342412210341), ([[240],[362],[429],[674]],0x310320210231), ([[180],[251],[440],[685]],0x320210), ([[240],[429],[564],[739]],0x320310), ([[240],[429],[564],[637]],0x320310), ([[180],[263],[422],[557]],0x320312201130), ([[240],[429],[511],[564]],0x320210), ([[240],[429],[541],[564]],0x320210), ([[240],[429],[564],[674]],0x210231302310), ([[240],[247],[445],[564]],0x321301), ([[60],[156],[593],[671]],0x320310), ([[0],[7],[174],[254],[434],[571],[629]],0x532342542412461604450564605614615), ([[0],[7],[174],[254],[434],[571],[636]],0x532342452542564615562605614), ([[0],[174],[183],[254],[434],[571]],0x541521231501504430320350520), ([[0],[34],[174],[254],[434],[571]],0x542512231502504430310350510), ([[60],[246],[324],[433]],0x210130321), ([[0],[151],[421],[439]],0x310320), ([[150],[215],[430],[730]],0x320210231)]

def co22 : List (List (List ℕ) × ℕ) := [([[150],[162],[648]],0x210), ([[150],[162],[422],[589],[708]],0x432312301340423412401), ([[150],[162],[738]],0x210), ([[0],[162],[169],[174],[434],[571]],0x430420230350543523512541421423432312231), ([[150],[162],[422],[600]],0x321301), ([[0],[158],[259],[303]],0x320310), ([[30],[151],[250],[439]],0x320310), ([[150],[249],[359],[438]],0x321302), ([[150],[249],[438],[700]],0x321302), ([[150],[161],[445],[598]],0x321302301120230), ([[0],[177],[189],[697]],0x210230), ([[0],[177],[369],[697]],0x210230), ([[0],[3],[31],[301]],0x320210130), ([[0],[31],[252],[301]],0x320310), ([[0],[31],[301],[439]],0x320310120), ([[0],[151],[252],[569]],0x321302310), ([[0],[153],[314],[434],[439],[571]],0x430420320210310150250), ([[0],[164],[249],[511],[697]],0x320210231342341), ([[0],[164],[249],[254],[415],[697]],0x320210140310340450150), ([[150],[265],[587],[713]],0x321201230), ([[0],[164],[249],[254],[441],[697]],0x310320342452412451), ([[0],[164],[235],[249],[254],[697]],0x430310120410420250150), ([[0],[164],[249],[254],[355],[697]],0x320210140310340450451), ([[0],[164],[175],[249],[254],[697]],0x320310120342402410250251), ([[0],[249],[254],[511],[697]],0x432412201130341431), ([[240],[245],[592],[718]],0x210130321320), ([[0],[155],[321],[436]],0x320210), ([[60],[246],[433],[570]],0x321302310120), ([[240],[247],[434],[445]],0x310120231), ([[0],[183],[296],[436],[571]],0x420230210140), ([[240],[289],[429],[594]],0x310120), ([[0],[213],[296],[436],[571]],0x420230210140), ([[0],[188],[296],[436],[571]],0x320240210140430423412), ([[0],[252],[332],[380],[697]],0x210240230340410421432), ([[0],[68],[296],[436],[571]],0x320240210140430423412231), ([[0],[5],[11],[161],[257],[337],[443],[702]],0x753705503730360640470714513610150571541723450), ([[0],[80],[252],[332],[697]],0x320340310140420432413), ([[0],[9],[261],[341],[706]],0x321341301140421432403320), ([[0],[55],[252],[332],[438],[697]],0x320310350140451504510), ([[0],[39],[296],[436],[571]],0x320240210140430423412), ([[270],[575],[731]],0x210), ([[240],[339],[350],[715]],0x321201), ([[0],[6],[156],[252],[332],[385],[697]],0x430420432352512501210160563560643654), ([[150],[261],[341],[706]],0x210230), ([[0],[6],[156],[252],[332],[697],[704]],0x421402401430452512461210150564), ([[0],[150],[246],[356],[369],[432],[691]],0x631321301320250512643241462614601340431432), ([[0],[6],[79],[256],[272],[328],[442],[577]],0x431403463653450574724625672752542514471461705642), ([[0],[35],[250],[296],[322],[436]],0x430413321241201130340350420), ([[0],[156],[234],[252],[332],[438],[697]],0x640430420250512), ([[0],[156],[252],[293],[332]],0x420410120241431423), ([[150],[246],[356],[377]],0x321302), ([[0],[156],[203],[252],[332]],0x430410130341421432), ([[0],[156],[252],[332],[592]],0x320310341423140), ([[150],[246],[356],[706]],0x321302), ([[0],[156],[252],[332],[532]],0x320310120231341423), ([[0],[157],[250],[438],[571]],0x320312301120241), ([[0],[80],[250],[252],[438],[697]],0x541401504510120241431351503402), ([[0],[9],[250],[438],[571]],0x421201402410130321302), ([[0],[6],[156],[225],[250],[252],[438],[697]],0x640634653623523372712), ([[0],[6],[156],[250],[252],[315],[438],[697]],0x630653645625524572712)]

def co23 : List (List (List ℕ) × ℕ) := [([[0],[150],[244],[246],[339],[432],[691]],0x543514421452514413461601), ([[0],[57],[322],[436],[438]],0x310120241), ([[0],[250],[291],[438],[697]],0x420432302210), ([[0],[6],[250],[664],[697]],0x321241432403), ([[0],[6],[250],[438],[549],[697]],0x532543413423302401120251542504420), ([[0],[250],[438],[571],[755]],0x321341421201342403420), ([[0],[6],[250],[279],[438],[697]],0x420452532514531503320), ([[0],[6],[250],[438],[697],[729]],0x531523302501120241452504), ([[0],[250],[438],[561]],0x210231), ([[0],[6],[156],[250],[646],[697]],0x521542432504), ([[0],[6],[156],[250],[438],[609],[697]],0x654514504561625632643413403612361653605530), ([[0],[250],[438],[551],[571]],0x421432431403231301320), ([[0],[6],[175],[256],[444],[577]],0x432302210150241), ([[0],[250],[438],[527]],0x210231), ([[0],[34],[152],[250],[300],[344],[436],[571]],0x731361301643614451501150560520270703710), ([[150],[186],[248],[328],[342],[434],[599]],0x642452432412261652564605645614604401), ([[150],[248],[328],[342],[366],[434],[599]],0x631351321341461651543564605635643603403460), ([[60],[174],[242],[322],[336],[428],[593]],0x642452432402260652645614604504410160), ([[60],[158],[262],[294],[306],[448],[707]],0x653523513503560625632643603302240340460), ([[0],[157],[261],[293],[305],[447],[706]],0x653523513503560625632643603302240340460), ([[0],[175],[178],[252],[284],[697]],0x430410421201150), ([[30],[173],[241],[321],[335],[427],[592]],0x642452432402260652645614604504510410160), ([[0],[178],[369],[438],[697]],0x321302240), ([[0],[152],[250],[300],[344],[427],[571]],0x541501120261602251520532), ([[0],[7],[152],[250],[300],[344],[571]],0x431401301160621251541), ([[0],[82],[178],[284],[326],[438],[697]],0x321341401450564605514150521), ([[0],[152],[188],[344],[436],[571]],0x532513503520230340310150), ([[0],[152],[344],[368],[436],[571]],0x532512502530320240210150), ([[0],[68],[152],[344],[436],[571]],0x532513503510130340320250), ([[0],[80],[252],[284],[326],[697]],0x543513503510130320340450), ([[0],[9],[152],[344],[436],[571]],0x532513503510130340320250), ([[0],[152],[303],[344],[436],[571]],0x520230340310150), ([[0],[39],[152],[344],[436],[571]],0x532513503510130340320250), ([[150],[252],[599],[604]],0x321302310), ([[150],[155],[166],[248],[599]],0x320310341), ([[150],[164],[229],[262],[583]],0x432312301), ([[150],[164],[262],[319],[583]],0x210231342), ([[0],[152],[168],[337],[571]],0x432412312413301140), ([[150],[262],[359]],0x210), ([[0],[156],[250],[379],[571]],0x321302340), ([[0],[150],[252],[256],[424],[589],[618]],0x431421451561521502), ([[150],[252],[256],[379],[424],[589]],0x320352513301340410512241201413451524), ([[60],[255],[319],[423],[427],[700]],0x410450530310120241231543423413451531), ([[0],[150],[175],[252],[256],[424],[589]],0x541531561621631603), ([[0],[150],[252],[256],[424],[589],[685]],0x431421451561521502), ([[0],[150],[235],[252],[256],[424],[589]],0x541531561621631603), ([[150],[159],[261],[265],[433],[598]],0x432312352543503), ([[150],[201],[252],[256],[424],[589]],0x432302352543513), ([[30],[158],[260],[264],[432],[597]],0x432312352543503), ([[150],[231],[252],[256],[424],[589]],0x432302352543513), ([[150],[252],[256],[291],[424],[589]],0x421201251542532), ([[30],[257],[321],[425],[429],[702]],0x432413453513503), ([[150],[252],[256],[321],[424],[589]],0x421201251542532), ([[0],[150],[252],[256],[325],[424],[589]],0x531521561641621602), ([[0],[241],[267],[439],[574]],0x430423302310), ([[150],[165],[241],[267],[439],[574]],0x432312302340453504420), ([[150],[245],[309],[443],[447],[690]],0x432413403410451501130), ([[0],[81],[432],[436],[709]],0x321342412341403), ([[150],[252],[256],[424],[589],[608]],0x321201251531341423), ([[0],[252],[256],[367],[589]],0x321241432302341401)]

def co24 : List (List (List ℕ) × ℕ) := [([[0],[150],[252],[256],[424],[589],[696]],0x431421451561521502635523362613), ([[0],[150],[252],[256],[355],[424],[589]],0x531521561641634621602623342413), ([[150],[252],[256],[279],[424],[589]],0x421201231341451524), ([[150],[252],[256],[424],[578],[589]],0x321201241431351523), ([[0],[9],[243],[441],[445]],0x420230410), ([[0],[172],[244],[248],[446],[581]],0x432312352543503), ([[60],[173],[245],[249],[447],[582]],0x432312352543503), ([[0],[150],[246],[252],[256],[424],[589]],0x541531561621642634423403631603412), ([[0],[150],[252],[256],[424],[445],[589]],0x431421461651635623342302621602), ([[0],[150],[216],[252],[256],[589]],0x530543423403412312), ([[0],[37],[150],[252],[256],[589]],0x530543403413401301120), ([[0],[150],[186],[252],[256],[589]],0x530543403423412312), ([[0],[35],[246],[310],[444],[448]],0x543514501120241421), ([[150],[252],[256],[275],[424],[589]],0x542534523342513301), ([[0],[173],[245],[249],[447],[582]],0x321302250540430340), ([[0],[5],[155],[257],[261],[429],[594]],0x542532562602640634413403632613420), ([[150],[252],[256],[424],[589],[712]],0x432403410451504534350523510), ([[150],[252],[256],[383],[424],[589]],0x542534523513301342), ([[0],[55],[150],[252],[256],[424],[589]],0x542532562612641632603634413421), ([[0],[64],[264],[328],[432],[436],[709]],0x532342362613641654514504653605431), ([[150],[252],[256],[424],[589],[604]],0x432413351523501), ([[150],[252],[256],[424],[574],[589]],0x532543524514432401), ([[30],[243],[325],[441]],0x320210130), ([[0],[10],[155],[599]],0x321201), ([[0],[8],[168],[244],[577],[636]],0x540520510534523), ([[0],[8],[18],[168],[244],[577],[726]],0x654605620632612634), ([[0],[10],[62],[328],[432],[709]],0x432312301251), ([[0],[3],[10],[328],[432],[709]],0x320312251341), ([[0],[8],[18],[168],[319],[442],[577]],0x541561645524564604420432), ([[0],[8],[168],[244],[515]],0x320340423402410), ([[0],[2],[571],[708]],0x321302), ([[0],[2],[12],[337],[571]],0x432312341403), ([[0],[2],[8],[318],[551],[699]],0x431421251402), ([[0],[2],[8],[20],[318],[699],[731]],0x642402260612430251641), ([[0],[8],[18],[168],[521]],0x321341401), ([[0],[8],[18],[43],[168],[244],[577]],0x650630635613341421530543), ([[0],[12],[150],[256],[301],[424],[589]],0x653645504614401420), ([[0],[6],[18],[165],[252],[316],[697]],0x640634423613321352), ([[0],[6],[18],[168],[577],[696]],0x410150521520532), ([[0],[6],[18],[168],[577],[618]],0x410150521520532), ([[0,89,120,389],[39,99,188,218,278,308,339,399,494,728],[42,132,342,432],[158,338,368,398,529,589,638,709],[212,302,488,541,601,662,668,751],[260,429,710],[334,394,465,489,525,555,633,645,663,705,723,735]],0x521532362603610120241310251231342452502510653431), ([[240],[564],[701]],0x210), ([[240],[624],[701]],0x210), ([[0],[3],[186],[439],[574]],0x421201130), ([[0],[3],[240],[252]],0x310120), ([[0],[3],[216],[439],[574]],0x421201130), ([[0],[3],[252],[355],[697]],0x430310120), ([[0],[3],[175],[252],[697]],0x420210130), ([[0],[3],[244],[252],[697]],0x430423402210130), ([[0],[3],[156],[439],[574]],0x421201130), ([[0],[9],[155],[445],[580]],0x420230310), ([[0],[152],[306],[342],[540],[571]],0x320240450514), ([[0],[152],[264],[306],[342],[346]],0x542504534523512), ([[0],[152],[306],[342],[571],[738]],0x320250510140), ([[0],[35],[172],[286],[326],[697]],0x540410430423452502230210150541), ([[0],[150],[157],[162]],0x320210), ([[0],[88],[244],[699]],0x321302210310), ([[150],[155],[256],[573]],0x321302310), ([[150],[185],[256],[573]],0x321302310), ([[0],[38],[152],[258],[575]],0x420410120230340241413)]

def co25 : List (List (List ℕ) × ℕ) := [([[150],[215],[256],[573]],0x321302310), ([[150],[256],[275],[573]],0x321301320), ([[0],[51],[326],[430],[693]],0x420410120230340241413), ([[150],[256],[305],[573]],0x321301320), ([[0],[152],[258],[569],[575]],0x410120420230), ([[0],[152],[258],[539],[575]],0x410120420230), ([[0],[4],[240],[575],[712]],0x430420210231301320342432413), ([[0],[240],[575],[592]],0x321201130), ([[0],[4],[88],[318],[564],[575]],0x542432412402), ([[0],[156],[318],[575],[719]],0x432413403), ([[150],[152],[312],[600],[713]],0x430413421), ([[0],[4],[166],[306],[387],[697]],0x543523342312341451453504420), ([[0],[4],[87],[166],[306],[697]],0x542534423413421452251502230), ([[0],[4],[166],[306],[612],[697]],0x532542342412402450), ([[0],[4],[151],[306],[697]],0x430320210), ([[0],[4],[166],[306],[335],[697]],0x543413421504), ([[0],[4],[166],[306],[564],[697]],0x540420452520532342412402), ([[0],[4],[166],[306],[649],[697]],0x532542342412402450), ([[0],[4],[166],[306],[679],[697]],0x532542342412402450), ([[0],[153],[164],[541]],0x310120230310), ([[0],[153],[164],[739]],0x310120231), ([[0],[153],[164],[601]],0x310120230310), ([[0],[153],[164],[709]],0x310120231), ([[0],[4],[9],[35],[325],[575]],0x321302201230350540420), ([[0],[4],[9],[121],[325]],0x431321301423302), ([[0],[9],[88],[325],[575]],0x420432302310), ([[0],[4],[9],[62],[325]],0x431403420), ([[0],[4],[9],[182],[325]],0x431403420), ([[0],[4],[9],[325],[362]],0x431403320), ([[0],[4],[9],[325],[632]],0x431403320), ([[0],[4],[9],[325],[583]],0x431403320), ([[0],[9],[162],[526]],0x321201), ([[0],[9],[162],[586]],0x321201), ([[0],[9],[162],[556]],0x321201), ([[0],[9],[162],[616]],0x321201), ([[0],[9],[162],[197]],0x321201), ([[0],[9],[162],[287]],0x321201), ([[0],[9],[162],[167]],0x321201), ([[0],[9],[162],[227]],0x321201), ([[0],[9],[162],[317]],0x321201), ([[0],[151],[322],[599]],0x321201230310), ([[150],[161],[252],[580]],0x321302), ([[0],[156],[175],[575],[619]],0x431403320240420), ([[0],[156],[175],[575],[697]],0x410130320240420), ([[0],[213],[248],[571]],0x310120), ([[0],[155],[250],[573]],0x310120), ([[0],[88],[291],[438],[697]],0x420432302210), ([[0],[88],[321],[438],[697]],0x432302210), ([[0],[80],[88],[438],[697]],0x310341403410120), ([[0],[9],[67],[447],[706]],0x431401403310120), ([[0],[88],[355],[697]],0x320210), ([[0],[55],[88],[697]],0x321201), ([[0],[39],[121],[250],[571]],0x431301403410120), ([[0],[159],[252],[573]],0x321201), ([[0],[153],[427],[571],[715]],0x420410130), ([[0],[88],[175],[249],[420],[695]],0x542432302210310), ([[0],[175],[249],[267],[420],[695]],0x531301120241451230), ([[0],[158],[268],[303],[439],[573]],0x532342452504403530310), ([[0],[175],[249],[420],[436],[695]],0x531321201140451241401), ([[0],[175],[249],[420],[511],[695]],0x532312351502201510140)]

def co26 : List (List (List ℕ) × ℕ) := [([[0],[175],[249],[410],[420],[695]],0x542412451502201510130), ([[0],[39],[268],[303],[439],[573]],0x542432352504403530310), ([[0],[175],[249],[420],[680],[695]],0x532312351502201510140), ([[0],[175],[230],[249],[420],[695]],0x543413451503301510120), ([[0],[73],[268],[303],[439],[573]],0x430310413421231351352), ([[0],[175],[241],[249],[420]],0x320342413421210231301120), ([[0],[175],[249],[420],[440],[695]],0x532312351502201510140), ([[0],[69],[268],[303],[439],[573]],0x542432352504403530310), ([[0],[10],[155],[259],[430],[705]],0x543423452513312521201), ([[0],[175],[249],[420],[691],[695]],0x532312351502201510140), ([[0],[175],[249],[350],[420],[695]],0x542412451502201510130), ([[0],[50],[175],[249],[420],[695]],0x543423452503302520210), ([[0],[175],[249],[420],[613],[695]],0x532312351502201510140), ([[0],[170],[175],[249],[420],[695]],0x543423452503302520210), ([[0],[14],[159],[263],[434],[709]],0x321201302340420250452), ([[150],[263],[409],[598]],0x320210), ([[150],[263],[510],[598]],0x321302210), ([[150],[263],[540],[598]],0x310321302), ([[150],[263],[587],[598]],0x320210), ([[150],[263],[366],[598]],0x320210), ([[60],[174],[257],[592]],0x321302310120), ([[150],[263],[349],[598]],0x320210), ([[150],[263],[598],[690]],0x321302310), ([[150],[263],[598],[720]],0x210231302), ([[150],[263],[527],[598]],0x320210), ([[150],[263],[396],[598]],0x320210), ([[30],[305],[432],[707]],0x321302310120), ([[150],[263],[431],[598]],0x321302210), ([[150],[263],[401],[598]],0x320210), ([[150],[263],[341],[598]],0x321302210), ([[150],[251],[263],[598]],0x321301), ([[150],[221],[263],[598]],0x310120), ([[150],[161],[263],[598]],0x321301120), ([[0],[249],[436],[711]],0x320310120231), ([[0],[260],[637],[690]],0x321201), ([[210],[261],[341],[736]],0x210230), ([[210],[261],[341],[568]],0x210230), ([[60],[223],[324],[428]],0x320310), ([[150],[252],[275],[573]],0x320210), ([[150],[252],[305],[573]],0x320210), ([[150],[252],[254],[268],[328],[339],[348],[573]],0x731321362652605751570725562672642602706635701743742), ([[150],[254],[268],[328],[348],[354],[573]],0x652612512241461451541431401604632524), ([[150],[254],[268],[328],[348],[573],[695]],0x652612512241461451641431401504532624), ([[150],[252],[254],[348],[409],[573]],0x530523302342402210), ([[60],[171],[271],[319],[425],[427],[716]],0x642432402430453230350560635632610), ([[150],[252],[254],[328],[348],[379],[573]],0x642452652502510561635210402645604601), ([[150],[268],[337],[348]],0x321201), ([[30],[171],[245],[319],[339],[594]],0x432412402430403350510), ([[150],[268],[348],[708]],0x321301), ([[150],[260],[353],[422],[436],[695],[711]],0x542504430460614431413421351561625605610120261250), ([[30],[157],[267],[429],[443],[702],[718]],0x621641451504430423462604), ([[150],[155],[436],[695],[711]],0x210240410130), ([[150],[260],[289],[422],[436],[695],[711]],0x641604401120420452250532312), ([[150],[260],[335],[436],[695],[711]],0x531503510540524), ([[150],[260],[436],[634],[695],[711]],0x430320250510540534), ([[150],[260],[422],[436],[674],[695],[711]],0x540430360613321251542564605630610541613350523312341241), ([[150],[260],[379],[420],[422],[436],[695],[711]],0x621601651625532543514401470420602230720732362673763706750715713716641421), ([[0],[173],[253],[429],[445],[704],[718]],0x310341403461604450524462652605150615531521523160), ([[150],[260],[425],[436],[695],[711]],0x531503510540524), ([[150],[260],[436],[585],[695],[711]],0x521502510540534)]

def co27 : List (List (List ℕ) × ℕ) := [([[150],[215],[436],[695],[711]],0x432403302240410130), ([[150],[436],[544],[695],[711]],0x431403301140420230), ([[150],[260],[395],[436],[695],[711]],0x531503510540524), ([[150],[260],[436],[695],[711],[724]],0x421402410430453), ([[150],[259],[305],[580],[594]],0x431423321241402230), ([[150],[436],[604],[695],[711]],0x431403301140420230), ([[150],[256],[396],[432]],0x310321201230), ([[180],[246],[264],[440]],0x321302310120), ([[60],[440],[442],[578],[715]],0x420230310140432413341421231342), ([[60],[426],[440],[442],[533],[715]],0x431301320423352502240), ([[60],[440],[442],[518],[715]],0x420230310140432413341421231), ([[60],[426],[440],[442],[448],[715]],0x420452532342403430350513410421310231341453), ([[60],[422],[440],[442],[715]],0x430310120240432312413421), ([[60],[302],[440],[442],[715]],0x430310120240432312413421), ([[30],[173],[443],[688]],0x320310), ([[150],[337],[420],[665]],0x321301), ([[150],[420],[665],[708]],0x321302), ([[150],[242],[319],[436],[663],[695]],0x541504430320352250), ([[150],[229],[242],[436],[663],[695]],0x542504430310351150), ([[150],[161],[253],[447],[674],[706]],0x530310321241451401450524534503510150), ([[240],[661],[684]],0x210), ([[240],[661],[755]],0x210), ([[60],[268],[689]],0x210), ([[240],[521],[661]],0x210), ([[240],[551],[661]],0x210), ([[240],[636],[661]],0x210), ([[240],[661],[666]],0x210), ([[240],[337],[661]],0x210), ([[150],[425],[443],[695]],0x321302), ([[0],[88],[175],[429]],0x320210), ([[60],[158],[223],[324]],0x310120), ([[150],[164],[319],[695]],0x310321201230), ([[150],[164],[229],[695]],0x310321201230), ([[150],[155],[166],[711]],0x320310120231), ([[0,30,60,89,90,120,269,299,389],[21,51,141],[40,70,100,189,190,249,279,370,519,549,639,699,729],[160,220,340,400,459,531,543,561,603,670,711,741,753],[187,247,277,367,446,516,576,696],[209,239,329],[262,292,341,401,431,532,562,591,640,712,730,742],[303,489,602,669]],0x310340413361601630370720230360320453573523503250473371650673623), ([[150],[263],[343],[690]],0x321302310), ([[0,30,59,89,119,120,179,209,239,359,389,419],[8,67,128,367],[158,338,457,541,637,709,739],[184,214,274,304,490,513,543,573,603,652,664,682,724,753],[202,262,292,341,431,531,591,640,670,712,742],[256,286,335,425,585,634,706,736],[257,336,396,426,527,707],[268,298,347,437,597,646,718,748],[272,302,458,488,542,571,601,650,668,722],[280,310,496,579,609,658,676,730],[290,320,506,589,619,638,686,740]],0x9859259788278929529a2a49a54584a848648568166516a5a255022808708575828959a8a398a5a35a73a277a2a17817a15a812707127515616959752a1694570946573750795974), ([[30],[250],[262],[597]],0x321301), ([[150],[246],[311],[438]],0x310120231230), ([[180],[251],[263],[598]],0x321301), ([[0],[166],[513],[699]],0x321201230), ([[0],[166],[573],[699]],0x321201230), ([[0],[151],[312],[599]],0x321201130), ([[150],[245],[432],[707]],0x321302310120), ([[0],[155],[166],[261]],0x320310), ([[30,120,209,330,389,420,580,659],[48,138,348,377,438,598],[167,197,227,347,407,466,526,538,550,556,568,610,628,646,647,665,677,706,718,736,754],[208,238,298,328,484,658,688,748],[245,275,354,414,444,515,545,574,653,695,725,743],[250,359,449,700],[260,339,429,710],[272,302,571,601]],0x542432472732712762602502260612631603650675301320312302350), ([[240],[247],[434],[709]],0x310120231), ([[150],[263],[318],[690]],0x321301), ([[0],[88],[155],[321]],0x320310), ([[0],[155],[267],[321]],0x320310), ([[0],[5],[63],[171],[729]],0x420430310120210), ([[0],[5],[63],[171],[561]],0x420430310120210), ([[0],[5],[63],[171],[232]],0x420430310120210), ([[0],[5],[63],[171],[657]],0x420430310120210), ([[0],[5],[63],[171],[207]],0x420430310120210), ([[0],[5],[63],[171],[699]],0x420430310120210), ([[0],[5],[63],[171],[621]],0x420430310120210), ([[0],[5],[63],[171],[322]],0x420430310120210), ([[0],[5],[63],[171],[358]],0x420430310120210), ([[0],[5],[63],[171],[178]],0x420430310120210)]

def co28 : List (List (List ℕ) × ℕ) := [([[0],[5],[58],[63],[171]],0x320240410130310), ([[0],[5],[63],[171],[595]],0x421402430410120), ([[0],[5],[63],[171],[296]],0x421402430410120), ([[0],[5],[63],[171],[340]],0x430420410310120210), ([[0],[5],[63],[171],[711]],0x430420410310120210), ([[0],[5],[63],[171],[382]],0x430420410310120210), ([[0],[5],[63],[171],[639]],0x420430310120210), ([[0],[5],[63],[171],[741]],0x420430310120210), ([[0],[5],[63],[171],[412]],0x420430310120210), ([[0],[5],[63],[171],[687]],0x420430310120210), ([[0],[5],[63],[171],[237]],0x420430310120210), ([[0],[5],[37],[121],[312]],0x320312241201301401130), ([[0],[5],[63],[171],[625]],0x430410420412), ([[0],[5],[63],[171],[326]],0x430410420412), ([[0],[5],[63],[152],[171]],0x430310320312410120), ([[0],[2],[5],[63],[171]],0x410130120321420230), ([[0],[5],[16],[63],[171]],0x420410130), ([[0],[5],[46],[63],[171]],0x420410130), ([[0],[5],[48],[121],[312]],0x421401130), ([[0],[5],[63],[136],[171]],0x430410120), ([[0],[5],[63],[166],[171]],0x430410120), ([[0],[5],[63],[171],[226]],0x430310120), ([[0],[5],[63],[171],[316]],0x430310120), ([[0],[5],[63],[171],[346]],0x430310120), ([[0],[5],[63],[171],[406]],0x430310120), ([[0],[5],[63],[171],[436]],0x430310120), ([[0],[5],[63],[171],[609]],0x430310120), ([[0],[5],[63],[171],[676]],0x430310120), ([[0],[5],[63],[171],[717]],0x430310120), ([[0],[5],[63],[171],[537]],0x430310120), ([[0],[5],[63],[171],[267]],0x430310120), ([[0],[5],[63],[171],[579]],0x430310120), ([[0],[5],[63],[171],[658]],0x430310120), ([[0],[5],[63],[171],[388]],0x430310120), ([[0],[5],[63],[171],[208]],0x430310120), ([[0],[5],[63],[88],[171]],0x430410120), ([[0],[5],[63],[121]],0x310120), ([[0],[171],[589],[609]],0x321302), ([[0],[171],[589],[717]],0x321302), ([[0],[155],[250],[261]],0x320310), ([[150],[215],[562],[573]],0x310120), ([[150],[256],[431],[443]],0x321201230), ([[0],[153],[325],[541]],0x320310), ([[0],[155],[226],[543]],0x321201130), ([[210],[252],[427],[580]],0x321301201230), ([[0],[153],[175],[541]],0x320310), ([[0],[153],[159],[541]],0x320210130310), ([[0],[259],[346],[427]],0x321201), ([[0],[158],[213],[259]],0x320210), ([[150],[251],[428],[438]],0x321301), ([[0],[88],[319],[589]],0x320210), ([[0],[88],[170],[258],[261],[690]],0x541401431453534423452), ([[0],[88],[258],[659],[690]],0x432312301), ([[60],[260],[582],[692]],0x321201), ([[0],[88],[170],[355],[690]],0x431401430423), ([[0],[88],[258],[569]],0x320310), ([[0],[12],[258],[659],[690]],0x320312241), ([[0],[246],[598],[708]],0x210130), ([[0],[246],[628],[708]],0x210130), ([[0],[155],[158],[246],[708]],0x421201431130340)]

def co29 : List (List (List ℕ) × ℕ) := [([[0],[12],[170],[415],[690]],0x431401130321241342), ([[0],[12],[170],[355],[690]],0x431401130321241342), ([[0],[158],[246],[708],[732]],0x420410130431230), ([[0],[158],[246],[630],[708]],0x320310341240), ([[0],[246],[539],[708]],0x320210130), ([[0],[180],[246],[708]],0x310120230), ([[0],[158],[246],[534],[708]],0x320310140240), ([[0],[158],[246],[594],[708]],0x320310140240), ([[0],[158],[246],[564],[708]],0x320310140240), ([[0],[158],[246],[624],[708]],0x320310140240), ([[0],[151],[158],[246],[708]],0x310120340), ([[0],[158],[205],[246],[708]],0x320210140340), ([[0],[158],[246],[295],[708]],0x320310140240), ([[0],[158],[235],[246],[708]],0x410120230340), ([[0],[153],[320],[442],[590]],0x420210130340), ([[0],[56],[158],[246],[708]],0x420210130340), ([[0],[33],[320],[442],[590]],0x420210130340), ([[30],[263],[439],[695]],0x321201230), ([[180],[264],[440],[696]],0x321201230), ([[240],[446],[511],[594]],0x310120230), ([[180],[268],[444],[592]],0x321201230130), ([[30],[267],[443],[591]],0x320210130320), ([[0],[5],[254],[430],[578]],0x431401130321342241), ([[30],[265],[319],[441],[589]],0x321302240430310321201240130341), ([[150],[268],[350],[444],[700]],0x421231301320342402210241341), ([[30],[160],[248],[424],[710]],0x432312302240301340410120), ([[0],[80],[213],[308]],0x320210), ([[0],[80],[213],[248]],0x320210), ([[0],[170],[175],[429]],0x320210), ([[0],[249],[611],[702],[711]],0x210130321241320), ([[0],[249],[702],[711],[731]],0x410120241431423240), ([[0],[249],[551],[702],[711]],0x321201130341321320), ([[0],[249],[592],[702],[711]],0x320310321120241), ([[60],[307],[319],[589]],0x320210130), ([[150],[432],[440],[700]],0x321201230), ([[150],[162],[439],[712]],0x321201230310), ([[0],[150],[241],[700]],0x321201), ([[150],[221],[256],[575]],0x320312201130), ([[0],[151],[252],[599]],0x321302310), ([[0],[252],[515],[599]],0x321201230), ([[0],[181],[252],[599]],0x210130320312), ([[0],[32],[252],[599]],0x210130320312), ([[0],[211],[252],[599]],0x210130320312), ([[0],[252],[599],[695]],0x321301320), ([[0],[252],[271],[599]],0x210230), ([[0],[57],[436],[699]],0x310120), ([[30],[155],[443],[695]],0x321302210), ([[150],[204],[438],[690]],0x210231302), ([[30],[241],[319],[599]],0x321301), ([[150],[438],[533],[690]],0x321301), ([[150],[241],[319],[599]],0x321301), ([[150],[402],[438],[690]],0x321302), ([[150],[289],[438],[690]],0x321302), ([[30],[263],[311],[591]],0x321301), ([[150],[355],[438],[690]],0x321301120), ([[150],[155],[443],[695]],0x310120), ([[150],[438],[654],[690]],0x321301), ([[150],[438],[672],[690]],0x321301), ([[150],[222],[438],[690]],0x321302), ([[150],[438],[690],[696]],0x321201)]

def co30 : List (List (List ℕ) × ℕ) := [([[150],[438],[618],[690]],0x320210), ([[150],[438],[690],[726]],0x321201), ([[150],[367],[438],[690]],0x321302), ([[150],[337],[438],[690]],0x321302), ([[150],[397],[438],[690]],0x321302), ([[60],[156],[444],[696]],0x210230312310)]

def co : List (List (List ℕ) × ℕ) := co0 ++ (co1 ++ (co2 ++ (co3 ++ (co4 ++ (co5 ++ (co6 ++ (co7 ++ (co8 ++ (co9 ++ (co10 ++ (co11 ++ (co12 ++ (co13 ++ (co14 ++ (co15 ++ (co16 ++ (co17 ++ (co18 ++ (co19 ++ (co20 ++ (co21 ++ (co22 ++ (co23 ++ (co24 ++ (co25 ++ (co26 ++ (co27 ++ (co28 ++ (co29 ++ (co30))))))))))))))))))))))))))))))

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

lemma co_ok : ∀ r ∈ co, cutOk r = true := by
  intro r h
  simp only [co, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

def qo0 : List (List ℕ × List ℕ) := [([175,235,300,564,629,636,666,684],[570]), ([2,32,122,151,325,624],[570]), ([21,51,141,170,200,230,613,650,680],[570]), ([21,51,111,141,200,230,290,320,650,680],[570]), ([55,145,174,234,318,355,445,617,684],[433]), ([151,300,331,564,624,629,630,636,660,666,702,732],[570]), ([74,104,170,224,253,283,314,374,404,553,613],[325]), ([265,295,332,422,565,643,703,733,745],[433,570]), ([38,68,98,128,187,188,218,247,277,367,368,398,517,547,697,727],[570]), ([74,104,170,224,253,283,314,553,613],[265]), ([295,325,332,422,565,594,624,643,703,733,745],[570]), ([143,262,292,341,382,431,443,573,591,640,712,742],[316]), ([2,32,122,151,331,624,702],[570]), ([161,244,274,341,443,544,573,604,640,712,742],[316]), ([151,235,300,325,564,624,629,636,666],[570]), ([187,247,277,356,367,416,446,516,517,547,576,655,696,697,727,745],[570]), ([31,151,180,210,300,331,629,630,636,660,666],[570]), ([279,309,334,424,524,549,584,633,663,729],[436]), ([9,38,39,68,98,128,129,188,218,368,398],[570]), ([31,151,180,276,306,331,630,636,660,666,726],[433,570]), ([175,235,300,629,636,666,684],[570]), ([151,235,300,564,624,629,636,666],[570]), ([300,564,624,629,636,666,702,732],[570]), ([8,9,38,68,69,128],[11,570]), ([23,82,112,143,292,322,382,412,591,621],[316]), ([288,318,355,445,587,617,636,684,696,726],[433]), ([300,331,421,521,581,629,630,660,666,702,732],[570]), ([154,267,297,334,567,627,633,645,663,705,735],[249]), ([187,217,277,307,367,397,516,547,576,606,643,655,673,696,726,727,745],[570]), ([260,272,302,339,429,650,668,710,722],[177]), ([152,188,218,247,277,332,368,398,517,547,697,727],[265,570]), ([27,86,116,147,296,326,386,416,595,625],[320]), ([300,564,629,630,636,660,666,678,684,732,755],[570]), ([25,55,145,174,204,354,384,617,695],[150]), ([25,84,145,354,384,444,695],[150]), ([235,300,325,564,624],[570]), ([300,564,624,702,732],[570]), ([331,547,559,630,660,727,751],[163,325,570]), ([165,258,345],[6,29]), ([81,242,260,272,351,381,441,650,692,710,722],[177]), ([31,121,180,276,306,331,360,421,521,581,630,660,666,726],[433,570]), ([175,205,235,276,306,606,726],[433,570]), ([56,175,176,205,235,356,565,655,745],[570]), ([205,265,276,295,306,606,726],[433,570]), ([18,48,70,100,138,249,279],[173,214]), ([86,176,206,265,356,386,535,559,619,655,697,715,727],[152]), ([9,38,39,68,69,128,129,188,368],[11,570]), ([152,193,223,283,313,332,373,403,624,702],[265,570]), ([318,533,563,593,617,623,654,672,678,684,755],[25]), ([154,519,543,549,567,621,627,688,699,747,753],[29]), ([32,122,151,325,332,422,624],[570]), ([74,104,170,253,283],[265]), ([44,134,163,223,307,344,434,606,673],[422]), ([25,145,354,384,444,695],[150]), ([175,235,300,564,629],[570]), ([84,245,263,354,384,444,695],[150]), ([235,300,325,564,624,629],[570]), ([84,245,263,275,354,384,444,574,653,695,713,725],[150]), ([2,32,122,325,624],[570]), ([235,300,325,564,624,629,636,666],[570])]

def qo1 : List (List ℕ × List ℕ) := [([175,235,300,564,629,636,666],[570]), ([39,69,159,188,272,302,339,369,638],[11,570]), ([151,300,564,624,629,636,666,702,732],[570]), ([245,263,275,354,384,414,444,515,574,653,695,713,725],[330]), ([331,559,630,660,680,751],[163,325,570]), ([21,51,111,141,200,290,320,650,680],[570]), ([244,262,274,353,383,413,443,514,573,652,694,712,724],[359]), ([154,267,297,334,436,567,596,627,633,705,735],[309]), ([16,75,105,136,285,315,375,405,584,614],[309]), ([4,63,124,243,273,363,572],[327]), ([265,332,422,565,643,703,733,745],[433,570]), ([175,205,235,355,385,415,516,576,606,643,655,673,696,726,745],[570]), ([40,41,100,131,160,220,340,341,400,431],[449]), ([265,295,332,422,565,703,733],[277,570]), ([151,235,276,306,636,666,726],[433,570]), ([151,235,300,629,636,666],[570]), ([4,63,93,124,273,303,363,393,572,602],[327]), ([161,256,286,341,526,556,640,670,706,736],[244]), ([272,302,357,447,517,542,577,656,686,722],[429]), ([18,48,100,138,279,309],[173,214]), ([21,51,141,170,230,314,613,680],[429,570]), ([55,145,234,318,355,445,617,684],[433]), ([79,258,435],[29,175]), ([65,95,161,215,244,274,305,365,395,544,604],[316]), ([184,244,274,443,513,544,573,640,688,742],[316]), ([177,237,331,357,417,630],[11,23,435,570]), ([65,244,256,286,335,365,425,585,634,694,706,736],[161]), ([295,332,422,565,594,624,643,703,733,745],[570]), ([244,286,353,443,585,615,634,682,694,736],[161]), ([38,98,128,187,217,218,277,307,367,397,398,547,727],[570]), ([47,137,166,196,226,310,347,376,437,609,676],[155]), ([22,52,81,142,171,201,351,381,614,692],[177]), ([147,296,326,386,416,447,517,577,595,625,644,662,746],[320]), ([27,86,147,266,296,386,595],[320]), ([235,300,564,624,629,636,666],[570]), ([300,331,564,624,629,630,636,660,666,702,732],[570]), ([152,188,218,332,368,398,517,529,547,559,589,619,638,668,686,697,727,751],[265,570]), ([218,332,398,422,529,547,553,559,668,727,751],[265,570]), ([188,218,247,277,332,368,398,517,547,697,727],[265,570]), ([163,193,223,307,332],[265]), ([152,218,277,307,332,398,547,727],[265,570]), ([28,57,87,117,147,247,447,517,697],[265,325]), ([295,325,332,422,594,624,643,703,733,745],[570]), ([39,69,159,188,272,302,339,369],[11,320,570]), ([154,249,279,519,549,699,729],[88]), ([154,279,309,549,608,645,663,675,729],[88]), ([166,531,549,555,561,603,609,670,711,729,753],[11]), ([262,274,304,341,431,573,603,652,670,712,724],[179]), ([43,44,103,134,163,223,343,344,403,434],[422]), ([44,103,104,134,223,313,344,403,404,434],[422]), ([187,193,217,223,307,367,397,516,606,643,673,696,726],[570]), ([165,248,278,345,447,548,577,608,644,716,746],[320]), ([127,246,276,355,366,427,445,575,587,654,696,726],[300]), ([300,355,445,575,654],[127]), ([249,358,448,590,620,639,687,699,741],[166]), ([300,575,605,654,672],[127]), ([372,534,564,593,594,624,643,655,673,702,732,745],[14,306,570]), ([420,580,702,732],[22,570]), ([175,235,300,564],[570]), ([84,245,275,354,384,444,574,653,695,713,725],[150])]

def qo2 : List (List ℕ × List ℕ) := [([7,66,96,127,276,306,366,396,575,605],[300]), ([25,55,84,145,174,204,354,384,617,695],[150]), ([307,344,434,606,673],[422]), ([45,135,164,344,424],[14,247,436]), ([2,122,331,421,702],[570]), ([152,265,295,332,565,594,625,643,703,733],[247]), ([27,86,116,152,236,326],[247,570]), ([124,164,344,424,643],[14,247]), ([268,298,355,445],[247,436]), ([166,549,603,609,711,729],[11]), ([279,309,424,524,549,584,609,729],[11,316,436]), ([58,148,177,237,321,358,448,620,687],[436]), ([166,261,291,711,741],[70]), ([166,543,603,711,741],[70]), ([309,334,424,524,584,633,663],[436]), ([245,275,330,515,545,659,689,695,725],[263]), ([161,244,274,341,443,544,573,640,742],[316]), ([429,530,560,614,650,710,740],[14,436]), ([72,251,263,293,342,372,432,592,641,701,713,743],[168]), ([71,72,191,250,251,371,520,700],[168]), ([151,331,516,564,624,630,636,696,702,726,732,744],[570]), ([23,236,326],[14,570]), ([151,235,325,415,516,564,624,636,696,726,744],[570]), ([21,141,170,230,613,680,733],[14,570]), ([173,274,353,544,604,694,724],[431]), ([114,233,293,323,413,414,563,623,743],[329]), ([547,559,630,660,678,727,751,755],[163,325,570]), ([274,304,519,544,549,579,609,658,664,676,688,724,753],[431]), ([74,104,170,253,283],[325]), ([34,124,153,327,334,424,626],[572]), ([274,304,359,449,519,544,579,658,688,724],[431]), ([304,359,449,519,579,658,688],[431]), ([230,331,559,630,660,680,751],[163,325,570]), ([230,527,557,559,678,755],[29,163,325,570]), ([21,51,141,170,200,230,613,680],[570]), ([242,260,272,351,381,411,441,692,710],[357]), ([136,255,285,334,375,424,436,584,596,633,705,735],[309]), ([218,260,272,302,339,429,668,710],[357,570]), ([218,260,308,339,398,399,429,529,530,668,710],[357]), ([133,276,306,366,396,433,575,605,617,654,672,684,695,725],[6,293,325,331]), ([15,135,228,318],[6,293]), ([347,437,537,579,597,609,646,658,676,688,717],[329]), ([167,227,347,407,556,646,658,676,688,736],[329]), ([186,276,515,545,575,593,605,623,642,654,660,672,684,755],[325]), ([75,136,255,285,375,424,584],[309]), ([168,323,348,563,647,677,743],[251]), ([8,38,68,128,247,447,517,577],[159,570]), ([4,63,93,124,273,303,363,572,602],[327]), ([177,272,302,668,686],[81]), ([188,424,447,517,577],[81,279,327]), ([124,363,424,572,584,615,651,693,723],[23,327]), ([21,51,111,141,200,230,650,680],[570]), ([21,51,141,170,200,230,650,680],[570]), ([9,38,39,98,128,129,218,398],[570]), ([55,114,145,234,324,355,414,445],[433]), ([154,267,297,334,567,627,705],[279]), ([154,267,297,334,436,567,596,627,633,705,735],[279]), ([175,205,235,344,565,643,655,673,733,745],[433,570]), ([195,196,226,255,285,424,524,525,555,584],[297]), ([177,207,237,536,566,567,633,681,735],[279])]

def qo3 : List (List ℕ × List ℕ) := [([154,267,334,436,567,596,627,633,705,735],[279]), ([57,147,236,320,357,447,619,686],[165]), ([248,290,320,357,447,589,619,638,686,698,740],[165]), ([54,114,144,145,354,414,444,445],[433]), ([8,38,67,97,98,128,187,217,218,277,307,367,397,547],[165,570]), ([57,147,176,206,236,320,357,386,447,619,686],[165]), ([117,147,247,386,416,417,446,447,517],[29,267]), ([40,100,130,131,340,400,430,431],[449]), ([55,145,318,355,445,617,684],[433]), ([175,235,276,306,636,666,684,726],[433,570]), ([201,231,291,321,549,561,729,741],[159]), ([201,220,261,291,400,531,549,561,711,729,741],[159]), ([175,276,306,587,617,636,666,684,726],[433,570]), ([67,187,246,247,277,367,446,516,517,547,576,696],[165,570]), ([15,18,135],[23,165,267]), ([175,288,318,587,617,629,636,666,684],[570]), ([147,182,236,326,447,686],[277,570]), ([57,147,176,206,236,320,357,447,619,686],[165]), ([38,68,98,128,187,188,218,247,367,368,398,517,547,697,727],[570]), ([31,121,180,210,300,331,421,629,630,660,666],[570]), ([177,272,302,638,668,686,722],[81]), ([177,357,554,638,656,686,698,722,728],[81]), ([255,285,424,555,584,615,651,693,723],[327]), ([195,255,285,424,524,555,584,651,669,723],[327]), ([316,531,561,591,615,621,652,670,676,682,753],[23]), ([55,145,234,288,318,355,445,684],[433,586]), ([288,318,355,445,636,684,696,726],[433]), ([18,48,138,167,311,610],[586]), ([177,242,272,512,542,692,722],[81]), ([163,187,193,217,223,307,397,606,643,673],[151,570]), ([182,248,272,447,638,686],[277,570]), ([288,318,355,445,587,617,636,684],[433]), ([6,185,215,275,305,545],[127,433]), ([55,114,145,355,414,445],[433]), ([56,146,175,205,235,355,356,385,415,446,576,655,745],[570]), ([175,205,235,344,355,385,415,576,606,643,655,673,745],[433,570]), ([179,262,292,359,591,622,640,658,688,700,730],[244]), ([161,286,316,341,556,640,670,736],[244]), ([15,135,228,318],[6,173]), ([177,272,302,357,542,656,686,722],[429]), ([38,68,98,128,187,247,367,447,517,697],[7,429,570]), ([18,48,77,138,167,197,347,377,610,718],[173]), ([21,51,111,141,230,320,680],[570]), ([65,244,256,335,365,425,706],[161]), ([265,295,332,422,703],[433,570]), ([288,318,355,445,587,617,636,684,726],[433]), ([281,311,526,551,556,586,611,616,731],[433,438]), ([281,311,336,426,526,551,586,635,665,731],[438]), ([154,513,543,591,621,640,688,742],[29,316]), ([306,307,547,606,607,727],[9,570]), ([244,443,513,573,621,640,688,742],[29,316]), ([256,425,523,553,662,751],[23,295,321,435]), ([44,74,104,134,193,253,283,523,553],[435]), ([247,297,327,446],[29,321,437]), ([56,57,116,147,176,236,356,357,416,447],[435]), ([84,85,263],[151]), ([288,318,355,445,587,617,684],[343]), ([84,85,204,263,264,384,533,713],[151]), ([8,38,68,128,247,447,517],[249,435,570]), ([31,121,180,210,300,331,360,390,421,521,581,629,630,660,666],[570])]

def qo4 : List (List ℕ × List ℕ) := [([8,38,67,97,98,128,187,217,277,307,367,397,547],[435,570]), ([117,147,247,416,417,446,447,517],[29,267]), ([38,128,187,217,277,307,367,397,547,643,655,673,727,745],[570]), ([38,128,187,247,277,367,517,547,655,697,727,745],[570]), ([244,353,413,443,514,568,634,682,694,736],[161]), ([67,97,187,217,246,276,277,307,367,397,516,547,576,606,643,696,726,745],[435,570]), ([246,276,295,385,415,516,576,594,606,643,696,714,726,744,745],[435,570]), ([146,246,355,385,415,445,446,516,576,696,745],[435,570]), ([57,147,176,236,320,357,447,619,686],[435]), ([103,193,223,282,283,312,313,403,672],[151,570]), ([123,212,253,362,392,423,523,583,703],[151]), ([11,70,216,306],[151,570]), ([81,242,260,351,381,441,650,692,710,722],[177]), ([260,339,399,429,530,554,650,668,710,722],[177]), ([152,182,212,248,326,357,447,698],[559,570]), ([27,57,86,116,147,152,326],[559,570]), ([182,212,248,272,302,357,447,542,698],[559,570]), ([45,105,165,194,284,345,607,644,674],[313]), ([192,222,331,372,421,521,581,593,623,630,642,660,672,701],[313]), ([265,295,332,422,535,565,703,715,745],[313,570]), ([280,310,347,437,579,609,658,676,718,730],[155]), ([27,86,116,154,334],[309,320]), ([86,116,265,295,334,424],[309,320]), ([27,86,116,334,424],[309,320]), ([154,267,297,334,436,567,596,627,705,735],[309]), ([147,296,326,447,595,625,632,644,662,746],[320,570]), ([74,253,265,295,344,374,434,594,643,703,715,745],[170]), ([242,260,272,351,381,411,441,512,650,692,710,722],[357]), ([323,348,438,538,598,647,677],[120]), ([11,216,306],[151,570]), ([2,32,122,331,624,702],[570]), ([38,68,128,188,247,368,447,517,697],[249,570]), ([8,38,68,128,247,447],[249,570]), ([166,291,321,346,561,645,675,741],[249]), ([299,329,354,444,514,569,574,653,683,749],[426]), ([165,258,345],[29,426]), ([175,235,300,564,629,666],[570]), ([151,264,294,331,564,593,624,630,642,660,702,732],[246]), ([163,258,288,343,642,672],[246]), ([163,193,223,343,373,403,534,564,594,606,624,642,643,673,702,714,726,732,744],[570]), ([163,193,217,223,307,397,606,643,673,726],[570]), ([152,188,218,332,368,398,517,529,547,559,589,619,638,668,686,697,727,751],[27,265,570]), ([152,193,223,283,313,332,553],[265,570]), ([57,117,147,247,447,517,577,697],[265]), ([332,422,529,553,559,613,650,668,680,751],[265,570]), ([88,149,249,358,388,448,699],[154]), ([52,171,172,201,231,352,561,614,651,681],[436]), ([207,249,267,297,448,578,657,717,747],[59]), ([179,260,290,359,530,622,700],[214,249]), ([290,320,357,447,589,619,638,686,740],[345]), ([16,46,136,165,309,608],[584]), ([118,119,238,297,298,327,328],[249,425]), ([88,118,119,208,238,267,297,298,328],[249]), ([88,89,119,208,267,268,298],[249]), ([88,118,154,238,267,297,328,567,627],[249]), ([28,57,87,117,147,357,447,517,619,686,697],[265,325]), ([163,223,288,318,343,403,587,617,654,672,684],[265,325]), ([248,290,320,357,447,589,619,698],[662]), ([88,118,154,238,267,297,328,567,627],[279]), ([8,38,67,68,128,187,247,248,367,447],[570,662])]

def qo5 : List (List ℕ × List ℕ) := [([28,57,87,117,147,247,368,447,697],[265,325,662]), ([75,105,171,195,225,315,375,405,614],[662]), ([151,152,331,624,630,702],[1,570]), ([152,193,223,307,332],[265,570]), ([57,87,117,147,247,447,517,577,697],[265]), ([54,84,204,263,354,384,433,533,713],[244,265]), ([161,341,520,550,568,628,640,665,689,754],[244]), ([147,266,296,386,447,577,595,644,716,746],[320]), ([39,69,159,272,302,339,369],[11,570]), ([9,38,39,68,69,128,129,368],[11,570]), ([27,57,86,147,176,206,356,386,619,697],[152]), ([44,134,163,223,307,344,434,606,673],[152]), ([309,524,554,584,608,614,645,663,669,675,752],[16]), ([2,177,620],[11,22,570]), ([31,151,180,246,276,331,516,630,636,696,726],[433,570]), ([42,72,102,132,251,421,521,581,701],[433]), ([205,235,276,295,306,325,606,726],[433,570]), ([295,325,332,422,565,643,703,733,745],[570]), ([39,69,159,188,272,302,339,369],[11,570]), ([124,243,273,363,424,442,524,572,584],[327,561]), ([147,187,247,356,367,416,446,447,516,517,696,697],[7,570]), ([33,182,212,333,549,632,662,729],[11,159,315,327]), ([333,543,549,632,644,662,674,729,741,753],[159,315,327]), ([171,549,609,614,729],[11,159]), ([260,272,302,339,369,429,590,710],[11,177,570]), ([172,255,285,352,424,555,584,615,651,693,723],[327]), ([56,146,175,205,355,356,385,446,576,655,745],[570]), ([173,203,233,444,514,532,562,574,616,653,683,694],[143]), ([173,316,444,514,574,616,694],[143]), ([316,341,431,531,591,640,670],[143]), ([154,266,327,536,596,626,716],[88]), ([248,266,357,417,447,518,577,656,698,716,746],[88]), ([154,519,543,549,561,621,688,699,729,753],[88]), ([44,104,134,264,434,534,714],[282]), ([44,134,307,344,434,606,673],[422]), ([420,521,551,580,581,611,701,731,732],[22,570]), ([272,302,357,447,517,577,638,656,686,698,728],[9,170,570]), ([168,261],[9,422]), ([272,302,447,517,577,638,686],[9,570]), ([43,103,133,134,343,403,433,434],[422]), ([300,521,551,581,611,629,630,660,666,678,732,755],[570]), ([272,302,449],[13,570]), ([23,82,168],[13,422]), ([168,261,430],[13,422]), ([168,533,551,557,563,605,611,672,713,731,755],[13]), ([147,266,296,345,386,435,447,577,595,644,716,746],[320]), ([69,99,165,219,248,278,309,369,399,548,608],[320]), ([205,235,295,325,385,415,516,534,564,576,606,655,673,696,714,726,744,745],[570]), ([187,188,218,247,277,367,368,398,516,517,547,696,697,727],[570]), ([170,535,547,559,565,607,674,715,745,751],[253]), ([193,223,373,403,516,534,564,594,606,624,643,673,696,702,714,726,732,744],[570]), ([2,32,62,122,151,325,624],[4,570])]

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
lemma g0 : (K [176,424,22,162,150,14,570] (12 :: 546 :: X1) 24 25 0x1d016c7799ab5268d84e98a64e956f555521ee07efea36879e165e57b2b62280dfc2f5fe9ca01571aff3b99e7427a99360a9ebdbec8cacd4a53544c5599ef2a67552f6064a4e99a1d4e533c1521f3a0ebd2b53d0eca48fb9c5cd8e09fcecd6de9ac42c9bbe840203db416a8f4ce4fbce9302a787dfb0504459396d6a671946db346520eab2b86734e7049ead7cd74d892a466d4d3e85ebeb29d180ce2506c1adaddaa8226be7748d0e99ea2ae4d1460a040f2f9fe8a9acfccba28b74db572fa20bf2fcf10253453f92fafe3ecee06816c7017b3ce37d268bfba722e652bedff77ef4d53522cba78fcc04fb74144f2 2 22 0xa000002130030047000401701d400b6800402980e50048800400da1d301868748061a1d101868740061a1cf01860738060b1cd018000dc060004501800128061a1cc0180019806161cb018687280600065018 1 0x35002 ∧
    K [424,22,162,150,14,570] (176 :: 12 :: 546 :: X1) 360 361 0x132e69f0a751ddd9a2cd4bfe5b05b40b3d526d8b584dc08091fb2643b6e5d5e1e7a5ac734bf02a2d01dfb2f92aadd179c4768fe5d6582605a9b93342a795951543c9872e474743640c9d91ca63d5bc989a964f4acf8046a8948a668af94dbee36f68b373619ab674c94809ce95fdc5be08475bb87d535472b9b4fe95f92af89177db8cfc22b7f56ed474c612b35412120cfd4e33213f8ef164569e095f77937f0cfb6312894e4ee3f21a13571ed9a7e4a24e15a44455c843252d6b7035548915b4853b1b674ab570c0fdd31507b2093c9d9c78a539ecf3abafce24b5bb0b040acaa046cb7502d1e78f7e60ce4fb0076c36956489b3514c2fc94588e2994f772496542fc735309069da61698c07e0e1276737b4e53206e0ffe770b09658b44bdac4e27437bcae4c46d3eea820698a2563ac057fa154d9239308298505aabad52d9b61303a98019bae1b64277b310fa7b28512e88aac6e4215d340ad6329f68d8a5e8ab5fa499e4d4319afa08 2 28 0x14010019404b08de800009a21e103ec40f816aa00008d4c00c2a9c001050a000805f000b0486803c05d61e01685877c5a0e1de168587745a161dc1683876c5a161da168587645a00037168587605a161d7168001145a0004a168587585a00066168387545a00065168 2 0x2105e03504c ∧
    K [334,22,162,150,14,570] (424 :: 12 :: 546 :: X1) 13 14 0xc73e85e753a0125ad05f3dde357b67cbafe9e62fe2dfd59c900e9b52e45043dce32b582af1ff8a8872e678b226c3ef2c24b80eff8eab24740bd8e82d75d9fe89803cd229bb0b50fd197c38c4f4fb7690882f4fdb87d1e8bd14a405cce348b058247d3f67ab945645e89bd4bdef2b0a7b617e906a9e1a700333edfd98b84eade566056715cc3b54ac03cbeaf3f6f0955b2484332631b450a4a8fab8feab46aee74ed8fce695dbc982c449371439ab7b5eb021a281ce403ea4ab4091c94e7b3464c 2 16 0xb8004037103e002387a803561e900d387a0034003700d5879c034e1e600d00114034004a00d58794034e1e400d3878c034006600d00194034e1e200d 1 0x22004 ∧
    K [22,162,150,14,570] (334 :: 424 :: 12 :: 546 :: X1) 40 41 0x130a20751f5b8a1813244fe4ac2f198abe690e12fb5861cebd4aa6fe3a0f7db68b946041e751c6ecde09597d36329eeabce64fd32fa6489576333e31b0632d1d28afcff3f1e57c5f4f3f487831c347387630c7be0b4c676b0ac8fe5f56d444bc8b8516b98c9cf420f638fcf0cb4b6f1a1d06dab51212f87dda374f59157277148da01c3da717d44c59cfa353a422248f3d3eab66ad200ffa26bfe55200fd8a2aafb65b00f46bcfaf083d1e02a6e34ec1a09916db470d2cd0cc819bee8f7d20187ef6c9c3ffa8396b73bf39c1740a9257880cd1bda21fb0ce4f2a6f316030df2ab461bd45028a9fdfc5b8cfb6dc9f24e2efb29ec1da40597bb02498145ed2daa5bd94cd221 2 10 0x1401001050030061005c008c0c50044c00c04c0037028001140a0004a028001980a00065028 3 0x2200f037005036018 ∧
    K [422,4,162,150,14,570] (22 :: 12 :: 546 :: X1) 36 37 0x560b29543bf1dbacbb2502b96da5b155b34e1c90464a6c405686c4f39979ef0b66f2e3a4bdbea7924f7880ade45dac185a86f251a541ef69bbac18663dc5cb500368507d042d82f23c30a27dd3651f9eb9dcf8408228fb57155094540c6d1c993fb319004980645570b1e063623481a5811bc3629d7493361ef16062f99a76783c00bff6a8dfd9714c24ac8acbf105f859b90a7875fcbee4015a13b6aea0351a55a9cf1b5d39c1db578256b04245c41f1eff07248b48df6968b0f514cfb6c550c873a0d3a604ac44773983b51351441ab0ac8009b87b44d89af43690f7c217bef972f168a23819ed66ec30f15bca0789 1 42 0x14010011a00f00668004040000000fe880009041ff024747f80922028024e809c093a026024e8088093a025024e80a4093a021024e8090093a018024107f4090b1fc024007ec09001fa024007e4090e1f8024387dc090e1f6024c47d409001f4024007cc09001f2024607c409191f0024647bc090b1ee024000dc0933006024007b4090412e02400114090004a024007b00900066024007ac0900065024 0 0 ∧
    K [4,162,150,14,570] (422 :: 22 :: 12 :: 546 :: X1) 10 11 0x5b90e40c2da70538711ab238bbaf3f89ac4f20bf60a2641549c2573621c5c3b45c31259db04f85ee061dfc38aa8573b205a8c10a1b892441682555a82bad5bbb91bbf90984a093475cd64a6b07860b5aab56a4d4a69452af5fc5daacb13080071f56beb79a6975792c0cd1a47675ede4cdb7d925a6adf84eb162764d6ee836341416c5443ca6bdae7d9c654b289e2c1e2375001483ab486dad680fbd8c6572feb7466249a0b95da0be55419432b27d0624b6add84eaf32ea 3 21 0x2a000001a0000004000000210830028420b00a10828028420900a000dc028004500a00128028420800a00198028420700a00194028420600a10814028420400a1080c02ba20200a10804028412e00a 1 0x21001 ∧
    K [420,162,150,14,570] (4 :: 22 :: 12 :: 546 :: X1) 40 41 0x42e3df268e75209503b869088908903b3c0d71700afc54cb9fc1b1957984b802257d8012fdf84fde9f27a6851a78357c5e622b6d93ee311e1cede432520b7d127fea91bf167d26de89d4852f08474690f0e0bda4eb5aaaddc5e23574fa188cec10f43739136b7e9b441c355e691886eb4687e8f334293df588734507e946b2768d27ce132c0b0cf047175fb2a285aec9bae82d5609b222a67b74a64bdb3d3a20dad0ee29d21c4da00d5e87b92a86a840cca452f8a86d94349ddd4556ebf905aeb49a9e1f932a35dcd19f5c4d8eeca34efb55890ac5f7f8e27bc7c0df5f54ff6f14c35e61914229e74df49215364eadfbfba879436c8c80561693f1334d5c7455afc241a2a9bb687cad46278b9893d 2 23 0xc02c003a800001280000042802c00c50e6006000000133003003b485c0113004004304bc0a0c216028303140a00215028008500a18213028648480a00211028008400a0020f0281c8380a0720d028001140a0004a028 1 0x21004 ∧
    K [162,150,14,570] (420 :: 4 :: 22 :: 12 :: 546 :: X1) 8 9 0xde312db950e2307a767b5167648808c76774999d74ee385e0785b32b2f856a2a40e2549bb5ba8793955e5e6dd9923d84273447cea9fb400c2103235230102f11213c45e189e8344bb18c87309b6611b2d35820894150ca6b7606d6ec74687d39f6fd46ef091925fa55f4eb60ff199943a4948042859e30a87773c664e4820081ab17adf633637ca09506ae0723e3871120feb5c3aa 5 6 0xe0860010003700800114020004a008001980200065008 2 0x37006038006 ∧
    K [434,26,22,150,14,570] (162 :: 12 :: 546 :: X1) 480 481 0x2eec5b7b4e6c57ab2c1c25cf44644c989e83f8d67489c1dfde7c786b84baf885eed779035ea9288cad7babcbbeef701ac7351f5fd1fd5c6af427779641f29b8e54239ca0da3a5d54efb708640c8c9decbbd0cccd039f3d379b35d5a483934be888d4eadfc53614f730c1ae1945f914686cc81d27b284334a434d09d2235afb9d385ec65b714c681ea633f5b45f41188e30291f517d1674b5f42eaa989436cdd7fecd1afa3a76f29d5b33f35656a83d3613eb9847bf23a626ba10facb2909cf83466d3d9e3a3f19eef4b39283aba81c95c321eb53e09d0ff41a33b9263181ddd41e1cc15d744a1db52fed22d961a8bbe0a917a74b871da4e27f7f9d549632e251950c9bbe13970edcbec1d20992a0a440a2c5619507e2ee7fe6ecca64302eee34bec59426739983dd79ed266c99d9764f7425c37992193d2f9218dba33f553c3499bdeeb1a1e1b52871e3ad7c90c14b8263564eb86a7d5354863cb7c0b228aed648fbe1b99e61911aafc8f66c754f0e7694102e3d357968dc4d84a15e40b800fe37b47 2 11 0x205803a1000004dc0010241800805e8002024680042e3000b01388004075600103ac80040dda00f070 2 0x390a10160dc ∧
    K [26,22,150,14,570] (434 :: 162 :: 12 :: 546 :: X1) 144 145 0x2b78a941c36559531e6cbd0905e273e11168ad35374944de0d9deed36001935e46c2873707c7077a17a9a4714cb478d10f6e581d599ed47535b890cf2e3220a99c044374c43d600c34828f122f234668ed3e9946b3f6f570fa056364e812b9da2e5c450395befa9e115e2d92cd8fbeb6b43b00eed2e3cb98d2aaf3614c8633187c44709b91e8ede499978a420813e0cdd255d9f0c4b5bff83abb1f26b8587e437e9a012d68562bccc38a137643ac0c0e50e8a9333a49b541adb73a324cb38c200e9eeaac7a4a495b82f0493c8c3aabd4c84fad73848d6a03d50615c136413eb575ea1a59d72a3dca20d5a7cdfca584d2149c070098e66d1925dc74be2d59b06be383e15b4ef3235e0154c30cf6777f80129055efaa1b0020a89f78cbc88afe7b5f5b806af334c054dfc86a3ab33b22a4e2818b3968ac112797b36fe8a24834988587d5302ed00330726f66508d989242cb3da5cf140ec94ff13 2 7 0x1404b02fb000001c2058018a400c0544000016680040e22001026 0 0 ∧
    K [166,127,22,150,14,570] (26 :: 162 :: 12 :: 546 :: X1) 240 241 0xa6a991df6cb9b24a25a8801999a566690f770531235089d0c93f97613c6a79312070f931621e37fcc36b04ccffb434ea61edb051156243251323b0a39e319de6b131119db3f8863d2840eb86b7adda2c78edad2ba1df3b11b65792d0a9d09037fc38bb5e27d290f59264952b5b846c0d13613845e5f37397389b339d0ba06ac3e41b5ff11baea3e272b0c8ae7adc435e4bb2aba478372d4a1b73078a6c7f4e127c97db8b5d258aa2df2009205ea0483a644466a0112646fe49b928d5cc6871560259a5d0e74a8c0a0dddceca3d36416418efb92e9b0e7d573175a05361378558e815347ab13f12ccf85d8cf60859d6ec2148ebda75221877995c2cfbd48a97f04eb5080ea0a34c8a7dff5d423bea36fccd0e98059b25d61a4256da457855252a50d5c74c4b9bd7db168c9abe04f3daa3b30d2501b13bde12afa5199b531b782d7b03a27bb28a3d1dee21 2 9 0x500400ee8000091c00b012a8000090500303f8031824520000246800404bc219029 5 0x2201207201207105a024020023017 ∧
    K [127,22,150,14,570] (166 :: 26 :: 162 :: 12 :: 546 :: X1) 19 20 0x162be264cd9493451faf3abd57893a12623dc95c6ac8c13c60806c21540973b2b19da0b40d06e39cecc3bb06303e8683bdd2b7e3d216a09e7d69626d3e55167d11b8089a4064ce99422896139756b94f6d33453670fea425ceffc2cb1f3f78d01c7352909ce3638cdbda649c4375f8e2561ed9e137eacc3f0b0cd867e6c07470980b84736ed42790103ca859404b14b9e82e4409c4ccd2db306af74d6a3253d4eb78cbe18f727334cb486378a9d93d7d9686f1305c29843809f2991fcc662fc89b9416e6a2cb009e2bd06b22d9bd4819f0b4ffc0b138d7 0 2 0x8031802d2000002 4 0x3900207300302400102300f) ∧
  (K [306,22,150,14,570] (127 :: 26 :: 162 :: 12 :: 546 :: X1) 120 121 0x59de463a05ac9c35cf0eba44b04038395580745db672faf578acea31bd51227942c89c05b68e528d9fd9527fd2c5049f844b3340c1c1e6df34bbf082511c19d14b2863d8ef4ba4edbb30c81dfe160c73f2cdc2bebf106c17d1211a2fe5c95b3a62059c47c0be1a20f61206edcd2a733bb8991e5102cfc1bf0ee21db80f60a204fa8e483b8bd02c2b3b0eeeff59b13435b3d252898dbc3c30b87b2104dd1a610ddfa22942a43b5332064b37e39689e728621be8f3e192d90072b60da571522e17a26cdcdccd7f9a1f375afec3b894fb98020c2248571e95cc51986cd4823f98378b681c472d0afecbbd5bf60e5f0945a3c8f288f3c156548fc2a226412af954b83d2575a17c8b81399f41d68786fea785df664eeefb63db8e1a4ea53d058c7a504ba062ff3c7221d3f506cfe1013b12cb385c19b383304 2 7 0x2e0c700f8086809ac000022480000c2900300eb839c021c00100f 4 0x7400403605103800103a030 ∧
    K [28,22,150,14,570] (306 :: 127 :: 26 :: 162 :: 12 :: 546 :: X1) 1000 1001 0x1af74f37294fbce38bb642c1a7bf3138862d5464e8ceb6e5f5e82b980bebc76ce5f0e6f404c4d639bd9d37a7ae3285df6854297be0116b3f8bf953052f1bce07fd98e450b32f5f6df6c9e2470e338f8763e92a5af81c7f56e3aa3edfc022d6d0309ae2afcc12565427f701236e0059b73d87a0b62b86b94866a6728fef1bdff054ca034f3c690a5f3823f934845b4b3a1d9c6d9e734a773987b3c55e078cc558b61d5f772940f0d4aea41fdc9e6dec495fe9c9579b07f301429d0a03d2881f12480728c24ece630123c09efd8229920c2c6810dc41e36855fbe05a1f4bb7ef5c283aacaabad672175c897d4187332203ffda4a78c9017beaf9e3130df73d22bc0164d5788bb912d08d98f77555892235a0773ad6facac863b9c00a9058d7950bce003d997ecec48cde712f2a469bb0ecc8b423599982cf909d3c70cbcd24c91624106e22b2255945cac8967477999058cb67ade519e01c7fe5f0d0c00b47963c8d66599628894466a0759ff0d39f02058b7c8f0c5724bb7dfa6f2f99d7ff3fdcf31cfeb29e0a85cb3ec78366ca72be1bd0a7aa54227e6b679c3846d8909c53e6865d6544d28fcbaf 2 7 0x1404b056e01a01b6a000078e019c365c0010f0e80001e12000078 3 0x3c11201607803b123 ∧
    K [22,150,14,570] (28 :: 306 :: 127 :: 26 :: 162 :: 12 :: 546 :: X1) 1000 1001 0x7b0a9a6361a21f980c4712c19f74befc711a7cdba124505bd02b139b2f15d02d04cb44bd8f7f840b7ff59f5ce7700bfe3a55ca0d3c493887ea09738a09ee1f76b88886944a333c4ff9fec468d768850dda586c11be3b0fa908ad5d876027806d052f92141166292442602ccac580fd089ca09e31179511bbf05aae100b5bbb30229ff614e8653cd9c28e938ff595ad6135d5cd88cc3acdda879f07bee233ce68596baa5a85969e8cbda2356b6108769e8a8103c8619d5cacbce95ef550fcd0eb2fe394ffc5503a86c7cb96e5a56421d40f247bc7113e108f5627e6d4fc479ec25aa0bf242e5484d1e8c61c5d5778a0948f746f879c64cf05666b1848b4eca3410ad7af729c1d7d5f460c8b047dcd826705e18e5f6821ce6a3df5e2d6bd96b909761a14da9291c49b3b4ff5df9ff008c75971fa16bc2cd504fc7326ff4996b310fd12bd6427b54c801ff3d1c6be6dc4be12b5e1b0b947e22c2c5b1f33a66b68787c424520c8ce6db436891e24434fdb1db80817d54ac447670f5a420635c6b3c7b35f9cbaf893dd9749a820e403fc04c827a617e42bde7514d4c8d69475b280003de5ece9c89378ef3d15a15441393def4889273418251d1e3fe322bf6 0 8 0x5012c15b804d081a80000b7806721818008039404c03d480002869003020 3 0x750860160c003b1e6 ∧
    K [263,150,14,570] (22 :: 162 :: 12 :: 546 :: X1) 27 28 0x75ee0ed151695d587f536bd71306d81dbc12f1fa16eba11a0b475971ccdd6d0b383e7e3ff4ba0bda633d0c5a40ab11175c5777f6732a9c161a558b4242d2b86b4958d3803f3936acc67910fc56a413994f4287e44ea776d5c0bb5553ba37e6d5606d642a8afb8e0e9b141683821bf6bf12bf3d8ea0a41040416c392503963fd6c3b9433e1984d6259edac3d0d151d2f2396e90e206ee7c9f6e0edd022c07b88e1a3c0845f3a2d1dca244da989a36b389a8d2b42ec11de2575e1a14ebff63a98af0aae6bb06b77d4ee6bb3f0efd6ac3cb98990e0c55dfc36934e1d764dd4403105c9b0476952114c4b0b2744c 2 44 0x140100059137004e019c01022300022427800a60c90074c00c00b8068002484d804c0000002988bc06ce13501b388b806ce22d01b003a806c005901b384d006ce22c01b988ac06c000601b003a406ce13301b388a806e622901b388a006c002a01b003a006c00c801b384c806ce22701b3889806ce13101b3889406ce13001b3889006ce22301b3888806ce22101b3888006ce21f01b3887806ce21d01b3887006ce21b01b 2 0x3c01903a001 ∧
    K [336,150,14,570] (263 :: 22 :: 162 :: 12 :: 546 :: X1) 144 145 0x237d3e0fd3d66e60bc06ef89c0b3fa26e276577250c6a1cec542c0177dc6a7041c487d0bc1a52142302b5c67ce226ac49395825b7a7fc546ad740dc113845f9460f77b1c60b0d1a9d9fa72b8e1a44de1e1c3641fbdf9a8abae1067ae95c237dc2269662564f212d98946ef15935bab3689efb5cadb61e44827cb4c7ff47f0b0419efb2c7abcef582158d8bb68180e2647a38a1105a05b88e869464d1b0873a747376bf3d0184daea1e13ba3017b58c0f24d4dfee777e7e276e84743d340c6d9293a1d9b3b740decbc76356ce29a87921b539b707ec12762a3bec18f62dc8fccf7a1f97446cffc6456669a4d015d86aeb4eecd1d764d0d1b79db91b98677e4229c4c638de74e4f2000fbdc2527127c0e76e5a0f8e5e80cd6b2f4355c8809b281586ed229257c2f4ef3930c74ac607d25b49c206b275915cf15eb302057fb9a4cee8b01d053ecf59e8ed7a400c9ad 0 8 0x5012c07e109f02a18008019404c018508c405c901a01548000012c000014 3 0x7604302402d02300d ∧
    K [322,150,14,570] (336 :: 263 :: 22 :: 162 :: 12 :: 546 :: X1) 18 19 0x419248d9ff71b412952e536383c510b7c738ce60262ddb4f27c6fa129679f5c99bfd049a9b29992674937d4bad3249c4854e2caa14e29d7b0249fbd5f634f2418f60c2f7dbf6c1b77fc89d638df3210d189ae72b27a7e6952cb66adcb00135cafa649c06c928703b42b4a1d7a35c5c60ef33aa3623b25542d30455ce1d8f8f3f9cbec93ad9418f86f1146fe376d6b8d06f0ebafe492c0f8e4b434b40df28b838fd800855a6f916fad88e18b0910f6beba509d1908e4ff6bd6e9b8a5f9d20acea68bacf336c046b478859fbca728d18b 2 2 0xf00000112000004 1 0x16004 ∧
    K [300,150,14,570] (322 :: 336 :: 263 :: 22 :: 162 :: 12 :: 546 :: X1) 27 28 0x2bb416ef99db56dd605072309ce868987f7dae5b72ae44265f6de673b674eaa9a059465bab8242d75c7f6717671ab213306ce64ac9d86ce0d29f84588e394066a03e20f568338dc7f56f9707b32e6c3489c98c07cc050cc2ec5a11c906377b8adb6cd672f7c44b837ef463eadfc28e83c40e1ac0286e9e56f2b6af3daf9ce6812d04bdee493235e0cca01feb996536ecdcae0b9ba02217ea4ff2a2682dcdb28b61b5b354fffcb2311a52c9a6ec3969b2eb981a26dff14f615c1932a93ce58401190978c521959372db1b3d1b4f436c682cafb9373945062018a129abb0fddd635f9c5ed256f09 2 11 0x5003007e88c80150007008c40f8007802d01be008c06f804e01be006c06d901f01be002006f801e01b 3 0x79001078001077001 ∧
    K [150,14,570] (300 :: 322 :: 336 :: 263 :: 22 :: 162 :: 12 :: 546 :: X1) 480 481 0x1875241f60906fcff7205ea8724de33e989c7b355a00dd4316654e193dbd00f1b95a722b99ee8dceb4244181f10d4c4714616bfb89670889e1a6e9e93a9bd55f18074f7f6cea63dc1019b3856d6fa8a05d7c72e56ae1ceea6cce11b6bd10e5fc6198413f8de7c672e0512a90ab0ba6f95830250c3e2e74af3a05e82f123c24a32e1c17032af5e7ed5df5e2a330e9bc73a7707d644b129815e23fda097393b4a089086ab325a6354f69b7f0140e6039511610f7e5e1ef16e969d74e2f6ef705df6953f9306a0fa2aec2579adbdd1b1e0447f9840c87d934a43ec84128b67f465bcf3d93c82fe470606952d31dfafb75cfad1add3218c0822b3dc04254a96ae363831785e06a31ae112c8e1315fc21b6069f0bd1d0e6822fd666d04fb465ca307a785701f49f459e553cd6e3f2f5d9ab3c2d69d0202c4aeb2339f4 2 3 0x2330113002c0468002076 0 0 ∧
    K [304,264,24,436,14,570] (150 :: 12 :: 546 :: X1) 28 29 0x36a507075a3054e841f424c3133a73cf077e606ba379d30a4c9f9da0c214cfe4610dbb6beb4fb40d9ea4c13dad26d4128bcaa8c523b43c17e7401a616ed3ea62c30e6f4e9e45c5ec22053c53030f6e6ea246ca69fe8f47cf1274c962f6d31f4b713241b0f30dcef51c882114ff0594d4578db58c24f00d0e2ccf003b176693080b1ae47627519dc0435b1594957f2f27e3cbbaa454cff9e76cf2c9c4676430de6c3787458d0fbbb7670f1395f5f44ca6488a917d7c073102700823485b03896f24e4407dd0ee4a665d8b1182b819b38394a7742d96cc1dc57f42c36151940cf6cd6c20b7577bc109ef23e49a9 0 7 0x1404b00250280024205800568004020a0160048800401f0001004 0 0 ∧
    K [264,24,436,14,570] (304 :: 150 :: 12 :: 546 :: X1) 96 97 0x107555281eab30b54bc89c9f651f0ccd4af3312e187a6a4e5727fb0f275ea2da2b34b3c767ff933c51e6442d0a8c01613df4e2a4bdc952030a8bc8bb78c4eb7d63001bbd1f717f9c79b1dcaaa6aad110adbc62b201dc6b309e51a599b4b29cdf477e00b12daf807694ecd89132bc9448e2f4f923a77750124967ee411b1126cf27d7aed6f6308017867275d24052700d3ca12c7751ab78be09de592d60cf7d67873e23789fd1202db635a809f4f8dc0d6a7b8c1ca26087711328b539140d3ec635d9cbdcf66746fcf38f79b21b8dfdddc07076497c327d9ee4473b6cebcf3cfb05037e80ae39f533df9c4b2da185b7b13e22f702fd84a8a339648ebd34967532d2bb6cfcd1899b716284d2ea1aaf0d4474b0f96426fa4e8cd1790e4ab05ff01fd9fa638c2ac36c12f77093a70d07c2d6004fad475afec124f6c7634af060f5a41a7 1 6 0x1401001140a000c68004031a13800788004009404c007 0 0 ∧
    K [246,24,436,14,570] (264 :: 150 :: 12 :: 546 :: X1) 19 20 0x19e8a0c9f781eaa32efbd88bcda8bd022838dc7c0ef40813e57c0405704389c7996da1f95a40f257fa1df1c571decf8e18bf77446eeb690303e02115a146ac82c5626e9f3407ee55836e21bf7b95513c078196a4f0c1656eef797ec3d6a8611b951131ee4d896bcddab7ff2ff6f4fc029defd3b75e3c3dbaf549632a2122e7f96d3ebd9c6f27d44dd087bf43c8fbd691e11df4b855c353ec90f4c7c7c18620d666cf760ddc9a56d0a1e43dbe20da91a1c53995660730b0fea30ddb5a98f503d0080cbde54022b6db3e944fa79349bedf8b86a8a1c2 1 5 0x36139009a805c0082058006008d001b0001006 0 0 ∧
    K [24,436,14,570] (246 :: 264 :: 150 :: 12 :: 546 :: X1) 480 481 0x1492ec3a1a841894ea5c86e247329b62b82d65b66c4e1e27b36de62ee74dab542e85586a70a40cd149f911d32f38de0658c837a374025ad9fc3c7f5518673e639fb2e4f50d7f678ab16f9b9f4ecb88b9e154495e8cb861dc26cae9fa439d443434dafd6e4963384178d18a7b474cc331f660da0079539d4d51f3965cd17137d62bb6c6f56173fc17073e870c7831b1f1427171a7e4ee6c6d77ad76688e5a8be1d07f6840269e42821ce56c35941d4f4fc396e377f38e1bfc0b0f9338c53d677c8fed11c9c876240165dcd311a855717ef1c12aedf52c8104ba0413545cdb4e4e9473cdba2f485a1d998cfa93c9b36a76f83e9aa7cb7555847477dd5d44d06898a253c4067bb09ec1e78c1c0e644238c613c54862ba365735b2a3a0aa67997fdad06ebe72660bf46e3f7d99525f66690945314f09a775fca9d14a0b0fadaf364af1f90eab353f0bcf39e8cab38df381df89c5c734fb474cdf2b8f54ef10342ed5e61ab5cbe2d5afe19adc25b55ac45de2abb 0 9 0x50040320005c0a9b007036d8008172a0170374c0100cda00f00568004014200702b 0 0) ∧
  (K [422,247,436,14,570] (24 :: 150 :: 12 :: 546 :: X1) 20 21 0x189f50fc065973a0933686a748271fa7804a4d2f26fa22c47f46140b2b06e60318d85712ff94e2c3a7fae8525691381c5eb5799efc6a6b4d85c41d58f262462ead7307e51f19bbec090755e948ee7cf0d811e3cfe8635dd84db8e73dfc38735ef64c1c6931d376cbb49632c4cbe09872ed5bc366e44aad9f47934cf603e77cb6fe6f603298f4e8e8115a6958004ab1d11446a6e5a17e00d86dd0646d0ed32d599e4216239027adcb2129e57fda6dff3156981d0cb54c8b1 0 15 0x31083010988e4052a238014a88dc0519236014bc8d4053a027014e8098053a025014e80a4053a024014e80600533006014e00bc050102e014 2 0x7b00807a006 ∧
    K [247,436,14,570] (422 :: 24 :: 150 :: 12 :: 546 :: X1) 23 24 0x154207e7f36737e537a528a906d564a8519fb2387008beca0944b10a3833b0de6d195ddb54b481a05651d411ff7a5038ad737603a76494b8cfb88cb64263d7990517f8d8086251b0251ffcf211867e703facae0aae1aa5cad6ee33ad1cf1d7711fd7293a72fd7fdf095a38fa8e6021d49c5b2aa2144f54ffa2cd40fb7a2bc322e4c88a0db0ee4a69fd6851ae1ea6449df231cf8122d24fa39ec2b900137413956b91216ddf8c2107e0e1abf13d1d4e58c50dcea5dbd12b4f26fbbf3dac9352a00924f562c055795ea34 0 6 0xc48e8004c0c50014801c0065003001e04e80042007004 7 0x8000101100507f00207e00107d00107c002001010 ∧
    K [324,316,436,14,570] (247 :: 24 :: 150 :: 12 :: 546 :: X1) 360 361 0x141cf39bdcac720f66d1553c712bb7f3ef3251d4da9099795994b3cd579a9f20903797f33b97d725ab862dc48854b9b7cd44e054df121d8164b5a40294dac877cdc71a0e4f13a9c6d0080074a62a18224313176790a4688a6cb6de5cba401b54969826ad26fc0a15806943efec69fe7dc65cbaba05b6a56c35a041daac49c680e9d4a0eccca6b0ef20ca588b19811f8cf369784776c348a1833702c532dee82ccbe62b363625507aaf8a33d42d30bdcf79803c2e0c37f059d07b44e78b42dc45edfb179f03c26e39be69505ea875fa32a52459bec3f97c4eae433151e31efa571821025b912bfce0d334678b09e85a235067b2725fbe707d6738b535eb40f5a13443ff40240f4d46cce6a730ef5554b15214db0c6e2b8c24295e97ae9924b30e8e2954e6edc0f53f840ea11d9d4b2357bd3012ed333b70ad6bf6f95c22d7dc2905c7450731c952edb9c632b6975a295bb6a4b4d0e6184300ffb1d8137d8874844da36946b135952ce3d86db7051abac9aaa73f29be2483c9f484e4a895863d82 0 3 0x2900301368004201404c08e 0 0 ∧
    K [11,316,436,14,570] (324 :: 247 :: 24 :: 150 :: 12 :: 546 :: X1) 28 29 0x2ea10c1157f3c24e3d7c5be519687b21570c7d321001fe47b4c115ba284b6b645cde607b5d4232591071d5eeaa0d5068fd256bfbcff8e02c9e7fcc5472bfd0a520fa0096ba7f6b0c845c2076d5a3563b7c05ceda2d3aba27c7cf7131ad5fae95e36143425d435b8190a98a8ddfb01648cc539e7b7f0e3a484e678aad7f037cb1b88a3aca3e28743bc32f426fe3644819a379f4b23e0f7dcc51b4768b244f00084f12cd92e69a30836edc261ff620d25570830b24d77b9d6b78f87c6d6bff883a27051b4a83f2f013f31522c16e0bcee75cb3f80c231 1 14 0x2c1a800710ca002984ec02761390015c8f000a9003001101a402db007001d800801360c900c2c3ac019c0050010801c00a623b01c 10 0x8200801100108100900d01800b00301800301700103d001005001001004 ∧
    K [70,316,436,14,570] (11 :: 324 :: 247 :: 24 :: 150 :: 12 :: 546 :: X1) 16 17 0x468bb3aaa5fb657f8287c41635c99fc40ef5f93d56936b1f0855f09574ad653498984542ff519d09bfcbc95f8063fc224f4c0b0cf55e8453777239a36460ddd9397311fd722e8b21b18a1163517efc21a27ad24e71b849ffe61693af89205a1e720ccdf5149f4fe8fde31836705b80a8b05a0b3c4c9589a5d8f9d2a937dc7e58fb5c53b4cd0c8d4bc7ce4c935dd642fdd08d5c4bafdce8426dbb18732dfdc6cba6a7bc615dd68f00ee9533bfb0c059289df14981496495e8eed033cb01b6da811ffc9da72bc 3 5 0x38067001bc284011c001002980080136002007 9 0x8600500d00300b00408500408400c01800508300200e001001004 ∧
    K [263,316,436,14,570] (70 :: 11 :: 324 :: 247 :: 24 :: 150 :: 12 :: 546 :: X1) 48 49 0x4cfc90f17f45e7fabe4e187f94df18768b0b5da789a87642c80842c4f1163094268e8c89a47d61566507fe66cc5492f9092b480bcba9a2aff90b1f0fd154b749ae12903fe9b73309db492be3059123c1f5f0b1b4a68bcb92ed8739048ced708f3793e4702352b00d5bcbe125f0d46560ea2ebc43d1a5dae0a65c0e97b89f0a0ef9306338fa51a7dc3256750dce2ac0d96251bd4ba8fb0e55f0ab7efb63daa58c74fc0fb0047eb866ef572bc704b81315e099b05aec81da818416c78fe1e2bd532c59514103c32a0ff4551d1d06f270d43af96977914a39c0175c17c6b482524af33e63a9e1fd1cd6db6eaf4d3d 1 16 0x1401002b80670063001401ba00000b5c8f80126002001d800804e500300a0801c050e132030384c40c2623d030384c00c0e135030384d00c0e133030 6 0x8800101800a087005000001005004001020 ∧
    K [448,316,436,14,570] (263 :: 70 :: 11 :: 324 :: 247 :: 24 :: 150 :: 12 :: 546 :: X1) 8 9 0x8c100a68dc80c43831c5f8d52f035b0c40a1a7c4bd2223daaa52f1d7ff6dc0428706f998698c16b7971f7861cefced93ce68dfe36743144515829c8e5725e1de1bb8320b9cc92d691aef6a4357ce4ddc4e3ad555ece1b0a2266b637f96d29d14497cb1d5651db9f33ea26f4783cfa005b01377c569591d7e8d07b5245a3c935af52b297f78cd61485d3f766e662a0c48882733983a65e45bb25a09a2bd6a0d54e947daeb30441f49f07a04f75bff 0 12 0xd8008005c001001e8000009a00f001a00080074244008d090c021b242008d89040236240008d88fc022f0c8008 0 0 ∧
    K [316,436,14,570] (448 :: 263 :: 70 :: 11 :: 324 :: 247 :: 24 :: 150 :: 12 :: 546 :: X1) 180 181 0x3fbf828973ff6cf35fafa333392a1a2bcb672b302ba19b8b965074d3ce690451d3ba0e08755dbab8b3db2fed8c2a1e6fe1642ac17d7236bdf40d97c4273914ac07b1f728eafe194112ba58dafae862e68060e3c4a97965e0da011e22dc2c594edbae5a7ae7f094f56ee43e526bb99367493894e99eae8baec99ca6a4c59dc288201909fc3c7f9efb1ad52f58c5ca228f88a96f4f6083055fca55659df3dc7d4ec236d88b6f89830adca2a0ec0885a4af38d18a04814db258a8b28347a6efc5f1b0483bdceda169034460fb7d018a669d89b4b0e9d9cc7ac17bb0a8e8fc201d39b548d5689803c4932ad20c54feb98070d67acf20f3db7fcdfc96a60106a7e4a8632f52b42d1564c7b0470696b01eb1ec97847b2483f648595665c728d735871f6 0 4 0x501300f3a0000076803c01a8002021 0 0 ∧
    K [324,436,14,570] (316 :: 247 :: 24 :: 150 :: 12 :: 546 :: X1) 8 9 0x54383d84f39619fe50f616797ced7e5fff8b747ec70c722da8b71077a1438e567be7090d66444e6736a49e2cdeba3594f115625a3aa02c6c51acbe938b3da96e3eb93ae03357f9b5d3cbfd4ac05e12a8e1a23e90186843d3484a47587ccf1823b3410aa936f44d958455b247bff3d87a5541a82fbf27513d064c3fdbdb535d4d41f15d162568a08ecd2adee 1 0 0 0 0 ∧
    K [22,436,14,570] (324 :: 316 :: 247 :: 24 :: 150 :: 12 :: 546 :: X1) 360 361 0x39a5b1487625951cc67b92e3d4eee0c57c82df8c5b63b53a5971b0f3c23aff5046b222cb25dd3a5a7f5eff59700ada509ad046d42043ff3d010c37387db9bf09a7e81ed31e66a5d19a0f78f9b69b751d9c233808a7dd7512d1b560aad1b765958651d9d3eb1ab1a91bd1ab41f99cc0af5a47896f6ec7d276a8525931b245a367de31d0f3958d3d8c48eb38176d8936be2be8b8fdb731016d7c5794344d58e136ccf2a396a87e2526d215832e59ea4e51a5a9d28478084a16d668131b429277901ce5b823625f2d77e68040eda5487b1aeb22717bfd14fd93165f8fec2b42b4ea3eba201cabca7458ca487f661b13fa4d2a916bea2edc2b36eaa7f7c9d020006eb494d72b7b9947116da3fcf339be6af2fc43e8f75366bd228b85395d0449793c1220f2bccdd58b7db6fb05815ce5becf23d672654171ef745a6038be42ea88d77134ec42b6289a90573715c36445c1d60790234ddd1d94260583eca1c39ec673d64805155c3a329c8b1e7a1e8d5369de0d2b026a424c 0 17 0x170070171401001780670165032c043a00000f581a8010e00101870004013703f01ea000805a60020046c01c07b60020104801c4cda00f00400168040200701c 2 0x1108300112f ∧
    K [436,14,570] (22 :: 324 :: 316 :: 247 :: 24 :: 150 :: 12 :: 546 :: X1) 720 721 0x74c797113eca77e7b36e6e542b66450120ab5c7c5f844caf91deb591f91fdb240a4bc83fe1e0df946a6a21278dc62d79a5640f73b3dc1a3433668ed85f9d84f12d1d54d6e222cacef69231742d8d6b026ccc04103575e4e0f8200ab52cf335b915a7da08208140092d77c2b50bb4b8c75dc53c0e8b1b886182ffadfea3947bd9a5711f57e1b9b7045fc1fc299c17067fcd02df134b0b55b8efc5f5452b62b66323e9fb7d4faa134d5d5a753926ba12a543dbd83d19f3f4717fbec72e917501be90cd738f55f6ff3602dbabf317b2410178d291ad3ca6b0b8905b22437fb4b9f6c5466e1bc4de4deea270b62cb60d42cc3fe2fb3980f95b938b3a410dd347e482da6264fe495187e3a1932bec32a4a5ff0e8eaf079183a8f13c8a16c9c0c7bb84147bf07275dd19b1a20b6775d9d4d628d04c0b052964 1 6 0x844f40217007020a04f002360020104801cac10084018 3 0x1116408901800116c ∧
    K [248,324,14,570] (436 :: 150 :: 12 :: 546 :: X1) 19 20 0x8069a3d84519424d73920c1be2e25334b58262f74d9bdd90921da2a588915602166eae6637c467298ce6e788f325c354fa73cf8393f7c6f9011b8fae999be78c906438579ab1c8c8beab005f66e54a1c7c22848fed41fc091076a23794198f62b939a2fda33b7e21c192c9c25aaedc4e0043544760b5e745de625e2e56fa1fb46f7f58bcdad4471fd6431522ff755e8b13064e23df69c07b8043e7d8e265838585b5bfc4751730c34048cf846ad8e5d8e86a3a68a049b271523c1693d7dd21a3d5d3d69ee83ae73c136567537267f3a9cff848c7434ba179cacc5cda82 1 5 0x3a247005e891801420580032891402d404c006 0 0) ∧
  (K [324,14,570] (248 :: 436 :: 150 :: 12 :: 546 :: X1) 72 73 0x697d340229aaa032c781feff4dffe67b5dae7e7a03bdba72a505be164dfeb1810bd84a915554863ce55497bfab83d1f3116b66c9e76ef5fca5d14d8b3f70468d9bc7a7765a3f02eeae8c515398014f84e16aecc86becb13d05bb15f23bdd7c19a6ca57a9f6255cc771a495ff853e1512e554639919f2c1dd650bcf4a5d4b3db5a092674791796ae95fa2fd13ffa1786bee32f6648e8043f015d9cf69d19431bb47d7607b954a3532d1499a3e99ce75a26840744e0e9aa5236458096f592187943c1da7a1c368073a4b3c24e154afd82cacb5a8521c16b8cde441f671ee8ee7f0f68bd61eea8e277688dea7d0d51b133e0d0c00af4360178f 2 3 0x3805b00c0828805b813e00a 0 0 ∧
    K [300,168,14,570] (324 :: 436 :: 150 :: 12 :: 546 :: X1) 31 32 0x18c87e3124b4028112f87c485231006c803121083ea9330fdac541408c44020f89281e40f87c042521a7e84df0fb8cfe2d122183e1f1382504043f9907e041304848054f9080847afb86c80403934445f2647c0bff0f8c4044674a2c64222b8fe2889028d98874420140c5f5a8a01a3f0f87cc842008293449410085c5f3798bc4641f87c06363704c163f0fb58fe241bd943e1f108a4922237acefe4336a840c5f1a30c7e451399a7e0c22c7f48c916008fe8f2b7888a5f1a9fcc45024b0804821f9207e6b534b848022500cbe4d158740c054f97c04301c084ca5f490a4989f2d8bc043b4b8fc3e52111680a3f 2 23 0x1404c009e00b407f802301f481ac07f825001fe013807f801b01fe011807d20ec01f6407c07cb24f01fe093807f800801fe007807d204601f4893407f80ec01f4893007d224b01fe092807f802b01f4892407f824801f 0 0 ∧
    K [326,168,14,570] (300 :: 324 :: 436 :: 150 :: 12 :: 546 :: X1) 22 23 0x17152caaa76746f18aa8415ff66de87ad8a44ac547d347574490a662d4c9a53e0a00d3d949b02ae6b1d9eed49e05c8007e2aa70bfd18cfc913ad74f6403cf2a19466b8567e0f490d2eb97d0463a8e716e1344475770d546d390ccebac5478ccc6a409f426e8998c4ecc09443154bc90e8be8f3ffc14a685ce59bb911b9f8977ee7ff48475c39f0a29bc4bd153cb59ce5869fe46b40eef54e46822930ce8a1e4b5dcecf3d381754b9ef13ed210a30c10217223ba66609b1a1fd98fcbfebc 0 2 0x30004006f13f016 0 0 ∧
    K [420,168,14,570] (326 :: 300 :: 324 :: 436 :: 150 :: 12 :: 546 :: X1) 36 37 0xa327d129f980b03d59c771abef3829c0abc802dae77d9730d6754b43a3377121fe3d50aacb4f1eb1b428982b68d859aaedefb3e169dee9b24ae153ada6183f4779eb907c9787ff0208b8a8f882ee8b118bb6e7526dbeb8c0f6c4bcbe38bb59f10a81c5a61cb3a485b9c41f69f72feae3c835805593f1d2f9fdc6fdd1bfee238d2fcf799d1776be4716b7ed99997be46adb91bca517d1bd6a21e7ef919eafd9380592e39e89d722053186b880a0c8089622af494bf8ccf8d112d04dc222cfbb6b0fa83f57f7cbb8e8f299f42cc0b9869b73c9c141c29eb06870d2e0be94fff3f4acd87d62f397844e58c69a21d9fc5fa5296c95e6e5d9a 2 7 0x1c001002a000801921360244813c0912030024480d4093102a024 0 0 ∧
    K [168,14,570] (420 :: 326 :: 300 :: 324 :: 436 :: 150 :: 12 :: 546 :: X1) 480 481 0x318d32444cea8c5fd4410c921381b78e8055a22560ab947691656070069ad3911c3bdc3919b93c3d9a59b93b3f788f2e9d7254adac0e0c5706282b241392ee0fe39223f05fab1964529499bf5479e8953cecda34984aaec72a1dce829b1a4bee3f6e98ea16c699255e87a400564585043bbb940ea1e89555fb4e208d0633226d49bd68ff78c0ed99978098ee6106943ceb9f678fa881978c5ffd863615197eec0819214e5bfe0ce1f500c543c000e781f1a45c43f91be9c8f2fdb9e135fc01cdd57196172935c70d2578f7ffa88bfe16066fbf6b173adeb67a11b7348687b2b71acad48831d10c0e2d681af87c3ab4bfa1f02b5cf1b8ebd10a849cf0882807ceaa136c10e400be6191a72a3e108992e801207a8a267b61577f95a67056d440af88efc0d7843eb1d0fd3b83cffcdb5681b160be97aac2c466e419dc2a223e78c5b60c4f2b4ebef1b63046b158df0d7a59c75c4589ad5bfbb0cd628a57d7b0fd8b5aa8620766600b02f24cd875e714a4a3c4477dd6af1c 0 8 0x5c01c009404b00b1400c02c40070026803c016800205568004094200700b 3 0x1203808b02608a03e ∧
    K [434,330,14,570] (168 :: 324 :: 436 :: 150 :: 12 :: 546 :: X1) 180 181 0x23340c7e75a1be61939059f5c33d572c69c410498d571aeb3a6205955be2c2d1fc621828e7abb80003526b3be4d48a0450a4ff214e0778975fd9338ef3e45752f1eeae4938901a7cd70131962eeb5058e6153737e1ce2d9d851e46b01fed3082315cf95ee063e6d1442c9b64af0ae37658d1217b145d89738dfc475f8a2111487835da74dd1eb2e77f4c48814b61f2311466dc305478504ff449c685e1da7428cb60e63cf3f009e8315361aa47442c987dc8464675c72f1c649c7c77a617e0d5521e9b672c31aeb670b2aabd6b6ea459f78f303e5d73bed722f7536a320c21892b344c85c267bf2aaaad973b3b0edaa8adcc0071518539a8dcabff21a639f80ec5afe8f79b8df3f9b061c2bc4a0749a3cb040dc50b013700aff7c69ebecc4b62529cf2daa9f08ac911adc7e7a9661225dd7181dade7d9659e63021ce393251d8ca92206e 1 3 0x3a005020cc0100223004001 4 0x3f09700006e03e00800e021 ∧
    K [330,14,570] (434 :: 168 :: 324 :: 436 :: 150 :: 12 :: 546 :: X1) 480 481 0xa319d6584498c5e51f8966091fe1a5f806b317f5951a084f336bb79487f455f8332aea1bacc99d963c94b96060fea9ffd3bff1d18af7ff68875b981357efe97543fbaf4bac80d2aa6076b72e030b58a74882faa10c4e82f723b5b7b29ee0f89438fc0dbd9bf847751fe50f46ff932f1d2adc39648ea2eafd2c2ef8e71a70c7dc24072f2cd1ec35d178b3b463042bac62b39cf9fce147fc96b0759acc4d2ce7fefd1e519070b4cbd7f2503ab9583e8cd2766511e365b3d4029c6b4be3e629cdf0982fa0c5e29b33105e9e28c8d36b8fc4bf285992c725d0fb91da0259b4be2bb95ae68bd6474ef5628172a28b3e487ae6223cb87f460c7bb12b7d6544299dd242749dce2f5791b192ea598104a3e68c2e506f89fcf1c30200daee2bcd8148b0ac2f7b33ac8595c28fa6ebc3c8471f8c34e0170e6ece59a38044c3f96ef7cbb497bece7483ff029f20a03e9a98597c2f4d95558ba1a12ab35d356e6a722f6826c9e212b088ad2e610966d070bbfd4908bb1ca4063993bf56d48001ef9fb744501622ccc9fdbc05762430124712fd6bdcab38f35d885dca56830 2 3 0x3805b0840828810e300402d 7 0x3f0c301201b00f03b00008403e04800e00300108b ∧
    K [22,0,14,570] (330 :: 168 :: 324 :: 436 :: 150 :: 12 :: 546 :: X1) 2000 2001 0x495cff983d2d3ed183b29bd43c0ba1df6a0619f222bf91f016fbcaadfc5a473df06a8b969fb963c0046c3ad93885e516ec1563dad7948ff7c0128deab8ec7f94cb6103f9793d25fd58a8f9fc9e10387bab928b4d245dd1a74f4032b909172cc58a85845809d2f5181315c0f10457edf554552b4a7f291a1b21e78e6d290b8ab1ebefbecd360a7f8bc19428a4a905d2b6389ecab1152cf2d94d879b74571603ec76b00b88a46da4a946d8754e4188d7809078119d8c094bcd68a4312b50aaf9902a308d594020aad67c325a13a4a10307e9c88e2ce9a5a3b05779445c435f54763519172a3839769a2b5097aa6d2ca38368cb9266e8094e2bc30b3579c68009df77b8e0c0e4565d75bbb20f2a32288bb4c79fbcf635d2b4be04190b0696696aab4e95f6c8d907e12bc1695feac795199957f0599dd293d895489d1e2aadf8804c3a3bc8b7872f67d24128c7397080444a8bd36399ad52c585c885c50d48a562d92c7d6c2bb158603f540458f5556c7467ddea42c7daef3a51b6d0bfa4daf64ad0dcdf127a5d762b8b513a30e9ab61476a1c97f900a81fe533f7e45ac14ed4162a3171eeafb739865d6dde374dffd4f26b89a12a08f6aae6831d92ba592e7be3d53a278679fb4ce780af3ed9ca2fe4ab5c32f71763c256452559e7c0ba5f5b1 0 5 0x170070143094832b625105b70004053703f05b 2 0x8c076001593 ∧
    K [0,14,570] (22 :: 330 :: 168 :: 324 :: 436 :: 150 :: 12 :: 546 :: X1) 22 23 0x2ea86603419cac0e1d84f577e89260f7e60ecdaa9ebfee5195dd56e0e3b1c62ad0fe1c7a64ad84f77b7f4ddddff4d61b63246f6660b4c54f57d013e274cbb3c680dd67c4508e638f5a3376ff0d88213c4a354ab7f26e3c56a77316b7440b023c91d873ae939da107c82997e7d8b982d6188d4d3d55b91931ce5b7323f37996f988e4ce353ded301b7cd36d7519f7ed408404ee2ddf977ace2ffdd5c91ca9d3e1d78b530b9f04d7f02c10cb7debac06c5bd6 0 1 0x30253001 2 0x8d001001008 ∧
    K [266,14,570] (0 :: 330 :: 168 :: 324 :: 436 :: 150 :: 12 :: 546 :: X1) 84 85 0x2851ec16f04fd1f5b31bde03aa1fc62839aa0b7be2e367f0bf5f83f06362f9fdb1ebee0a07d0426488fe43b56fb6fcb4f3c0c9e081d685630e058c5105fa5b77482d344acb8ca4dd8a36b41514896035b03f7fa305552231731950bee38378049bfc276eb9ee3673ac061a0f260ce263cbc45127b86cab57c2cb2f677bb8a9e062f5ec728c5f08c5f06b9d736b5b80f1380f99a9d80207d4d181bc9430b1fd9015f735e4308bcd9f61ce1ab29b61f5d2b54dd5dbd65bfe8e45fb505148e0bab445bcdadc64a210dd8301bb7a242126100ada6d8f4abcb44d5a4f74a0f64df02a9a5c402fb1bf1f9f3bd7bb920edd4a268f2ec90ebeb5f8 1 2 0xe016c00f813a001 2 0xf01600e00b ∧
    K [14,570] (266 :: 0 :: 330 :: 168 :: 324 :: 436 :: 150 :: 12 :: 546 :: X1) 720 721 0x12bfed3e115f870c17399a45667e5c5e9bfb09de88d26fd57ba61806196befc2800adff562972fb578145bbb2dd4369b4ab62d97722f3444bb97b97cfb0b2d1a50c170994afcadcc633e426462075805ba410a8ef25b476af43fbede9506c716bea6dcfc888c09a2939501e888e2aa38810971b61b721e48cd86b9efa988e31ab7774d126692a5b47775128b6f96e192707d2dbf5d7777e97c581c81ddf8ecdd6b07d7f7c257f62a3a6e4f66a2acabe843a9bcca751fe0e6a6a7eff17e358ed61e9db64910cc0e3187dd416f76f7c840f1dcc282c7c00d2272e467ea3f3fa3928d8fc1d67a9ac0ea8a05697aea567803194a378facd1991de74822a2af84ec8f7474f7ed539c4e39cdbb3304083f8e45fa26eb5302eb6bb629d24e3c76172610a041fbf937f29453efc0a133cf5f6928f0e011963e74761f232596eddd1e701652eb7fe0caf8d3d71ed9bb572b3093851f82d59a4dccdbb990023815b9bebd044d00a7e638c255f564ca0630a77688f2bf587150afb34ee8862bdc1a8df38406544434e9e15985d2d2ff96a5c79d87af10f40222b2ce237e83e1b655d4c6edb4f660c820c1eea64dacca7079ca896c9832e84ab95704fd65aa8734b235ce62964498134718321c152fb3d97dd975b5e096606e284858470d6ce85c7a807bb33968bd507a5902d2c494 2 0 0 7 0x1200a08f01808e0ba00e03d00500400109e010092 ∧
    K [277,163,431,325,29,570] (14 :: 12 :: 546 :: X1) 1 2 0x8cf1585fd58da517d62fad6bbaf270a4e327de78c66dc9de77af6329ca128433487a5a9ce50bca3583e158fa10a537597a179d375c4a557d22fc6f74a5633d7a539ca15a4e33ee618b46b 4 117 0x352aa00174aa4005d2a8001d4a9c00752a6001d4a9400752a4001d42280075089001d4a8c00752a2001d4a8400752a0001d4a7c007529e001d4a74007529c001d404c007529b001d41bc007506e001d42200075032001d4050007529a001d4a640075298001d4a5c0075296001d4a540075294001d4a4c0075292001d4100007300e001d4a44004d29000134a3c007528e001d4a34007528c001cc120007302b001d421c0075047001cc034007528b001d4a280075289001d4a200075287001d4a180075285001d4a100075283001d4a080075281001d4a00005d27f001d4170005d031001d49f8007527d001d49f0007527b001d428c00750ce001d49e80075279001d49e00075277001d49d80075275001d49d00075273001d49c8007c271001749c0004d02b00134218004d085001d49bc007526e001d49b4007526c001d49ac007526a001d49a4005d268001d499c0075266001d49940075264001d498c0075262001d49840075260001d497c0073006001d4334007506d001d4978007525d001d4970005d0cc001d41b0007900c0013496c004d25a001349640075258001e0020007800a001d495c005d256001d4954005d254001 1 0x90001) ∧
  (K [230,163,431,325,29,570] (277 :: 14 :: 12 :: 546 :: X1) 1 2 0x23cac2f47e2517d69abc6748577ca5270856b69df5683f91ce230aded784a1285e34845f8ace549ca35bbe35aca1ad42b2f4270b41f4862beb59f68ee7ca5e10ada14c4a7396e7bbe618c567 0 125 0x3530800174c1c005d306001d4c140075304001d4c0c0075302001d42280075089001d4c040075300001d4bfc00752fe001d4bf400752fc001d4bec00752fa001d404c007508d001d41bc007506e001d4be40075032001d405000752f8001d4bdc00752f6001d4bd400752f4001d4bcc00732f2001ccbc400732f0001ccbbc00732ee001ccbb4004d2ec00160bac0048075001841d00047073001cc1c8004d08c001cc02400732ea001cc03800732e9001ccba000732e7001ccb9800732e5001ccb90004d046001cc0ac00732e3001ccb88007300d001ccb8400732e0001ccb7c00752de001d4b7400752dc001d4b6c00752da001d4b6400752d8001d4b5c00752d600174b54007505c001740c400752d4001d4b4c00752d2001d4b4400732d0001d4b3c00752ce001ccb3400732cc001cc07800752cb001d4b2800752c9001ccb2000732c7001ccb18007c2c500114b1000732c3001ccb0800702c10015cb0000752bf001d4af800752bd001d4af000732bb00174ae800752b9001d4ae000752b7001ccad800732b5001cc01800732b4001201c400750a4001d41b400732b3001341c0007508b001d41b0007900c001ccac800732b1001ccac000732af001e0020007800a001d4ab8005d2ad001d4ab0005d2ab001 0 0 ∧
    K [315,163,431,325,29,570] (230 :: 277 :: 14 :: 12 :: 546 :: X1) 1 2 0xa3e1783e788c3d2ae7b5acfb285314ac717c4abbabe73dee14bd6d1b42158d610c42f18ca129ced2b5735be2f0ad3728465ecca0f85274cc6b9b3f1b9f2939c770f4a548c69986b9485a368d29 0 51 0x3505c001740c400750a3001d4c540075314001d4c4c004d02b00134218004d085001d42280075089001d4c480075311001d4c40007530f001d4c38007530d001d4c30007530b001d404c007508d001d41bc007506e001d42200075032001d40500073006001201c400750a4001d4c28007506d001201d400610740011c1cc0073072001341c0007508b00134230007300900174c24007506c001d4100007300e001e4030004d046001cc0ac0075087001d411c007300d001e0020007800a001 0 0 ∧
    K [662,163,431,325,29,570] (315 :: 230 :: 277 :: 14 :: 12 :: 546 :: X1) 4 5 0x175710c5b1ffe712109cd8235074c714c133b596932d93d0096afdd18021ecebb8abe1049f267f68a14b596ad2daf879f53db9e67dbd6371d24d9eb3ec9492e6d2f1b76953a48e30aed391c8bb2b53b53272932dd06037f679c074684980bf6357fa789478880f3aaeedc2e228b43f4d8a9754d8eb5344776497321c03a5708f027 2 82 0xd4cc0011d32f00474cb8013532d004d4cb0013532b004d4ca8013508a004d42240135157004d43b4013532900474ca00135013004d42340135327004d41bc013506e004d42200135032004d40500135326004d4c940135324004d4c8c0108075004841d001351560041c1cc0133072004cc2940133009004d4100013300e00434118013302b004d421c0135047004cc0340135322004d4c840135320004d4c7c013531e004d4c74013531c004d4c6c013531a004d4c640135155004d4170011d031004d45500135153004d45480135151004d4540013514f004d4538013514d004f0c60010d317004d4530013514b004d45280135149004745200135147004d45180135145004d4c580133006004201c4013a1440047450c0135142004d45040135140004341c0013900c004e0020013800a004 0 0 ∧
    K [329,163,431,325,29,570] (662 :: 315 :: 230 :: 277 :: 14 :: 12 :: 546 :: X1) 84 85 0x513eb9719398dc6f0cd26b6ac0ec656a9ae578e48369ca98481c3834c89ad9a48ac380bed988c657a82f3e250d42b6ef096cb78c672cbfb67651d3e9a07506067756bafc0831336d44f467bb01003dda653f15678b28dec63b296928b68935fc0c2baa95c37857584b9e1754e3b640d4ee89282da0922cdf6da9db25541012486b68bb6c6aa6bca4778a0d378271533c983fe3e4ccd222566cd904d5f39a89c83416c6a68327f491955bfb478e79050fca220eb0375d8e993694b013f2f2a5be6ea2e15bc74c7269f62459159996bbfde5fac35392543aa0f9e40609d41d647133a8d613e613b0c1a5bedc94efb7d8c7e52e746382169922911d855c6b8ff0f98edf8969dedbbf14d386245168a522aecd7532ad112701a42860f93f0f2fc2c60 2 50 0x9c00003a500001f1c00403d900000b7400803cb00000bc4008018b0070031001c0279001006d4cf8153533d054d417015350a3054d4338152233c054d4cec153533a054d4ce41535338054340ac150d08605434214153508a054d42241537337054dccd81537335054dccd01537333054cc018150807105474cc8153506d054201d415210740541c1cc1533072054341c0153508b054342301533009054d41b01535040054cc038153900c05434118153302b054dccc4153800a054 5 0x4100609201302500a04001a091004 ∧
    K [347,163,431,325,29,570] (329 :: 662 :: 315 :: 230 :: 277 :: 14 :: 12 :: 546 :: X1) 15 16 0xf5ff2023f0f1f5f1c20ff140f014f2f00fb0f5f30fb3f311f5f32646f280b9f062f231f5f1200ff24611f1fbf3f354740ffbf347f1f111f363d04022d0f151b4f1f4d0f0f5b3d380f0f27ef82080f121f3f3a5a121f2f5f970342511f7b7b0f0f1b3d4f721c1f1f0f2f2f429f7f4f0f52711f440f2f5f0100f213531f60ff2f5f1353140b0f534f031c2f4d046f180d02148f2a040f440f3f2f1d08621f365b4f171b723f527f0f6f1f2a03454b3b04 0 40 0x6400000bb005004d417003dd03100fd428c03f50ce00f340ac03cd08600f3421403f501300fd423403f506f00fd41b803f508800fd40c803f501400fcc01803c807100fd429003f506d00f201d403e107400f1c1cc03f307200f341c003f508b00f3423003f300900fd41b003f504000fcc03803f900c00f3411803f302b00fd421c03f533f00fd411c03f300d00fe002003f800a00f 1 0x2500b ∧
    K [163,431,325,29,570] (347 :: 329 :: 662 :: 315 :: 230 :: 277 :: 14 :: 12 :: 546 :: X1) 180 181 0x117b4fbd131d59a285e22fe16f10c76dc951d9e102b1edd9f44425743028d68d7ecac4aad1a6a1f85b04bbe202e3be297196fc3426e75e190a4d7bcbf7fe31c5587c5ddf58c5cddd18f1cca0b1b5a45c486e77702986a1fd1c7ad4d0a6f572c350767d4a5ea37f648f8b696a1f0916f7180955b81226e274d8f93add96a802fdb2eba870868f6efca87a5c50df149fbc091baeb6388de7007f04b362352d100158035d994c59e5a525699dda9d438a726a32eb518e159bbacc5e0b1a9fb71086212e56aceac9c5e2581535f07b84e302619d4f3fbe613900123845b09e2fd4869ec4214430418792389ca0d9fd84815fb94d91ca1edfdd82823a9fd55755b8644b49ec6b6a0c21464537f84ebd47a38d5d4ac1fb769dda601810a634 0 40 0x3000c024d02b0b4342182d0d0850b4d42282d350890b4d404c2d3508d0b4d41bc2d3505c0b4d41b82d350880b4740c42d350320b4d40502d330060b4d428c2d350ce0b4201c42d350a40b4d41b42d080750b4841d02d070730b4cc1c82d0d0700b4d422c2d0d08c0b4cc0242d3506c0b4d41002d3300e0b4e40302d0d0460b4cc0ac2d350870b4d411c2d3300d0b4e00202d3800a0b4 4 0x93003041003025052040002 ∧
    K [662,431,325,29,570] (163 :: 14 :: 12 :: 546 :: X1) 84 85 0x7d05b1095bb8518d53cfe71362858f29066822c186217665733562c07c791ccdd81ee45126b59b224c7e3b5bf0b3217e26129c067c73573f6e96e27a37e6dc27a46047e2e44d8fb87133b72787797811ec3c864bfcf6ce8f1b5be9620b0e501e220e75ffb42db70f45bb5c5a028f7d452ac3b428b197485834dfcd04d52cee9e93a5f9f3490db05f405751163d329860982dd17dfefd5d84bb224223cc9961e1fc0b847342b3603aebefd480490355942ad005cb7552d82ef3e5f5292a3f2639b52fa65c3f82c2814b763d7b9bfb25ce2d3881f36caeeba478d557e3835dba63af2ee833a38afefd959c4793ce25b7d956c85aeb57b41581dd60edeae34947adadc75f71fd1d494f10bc9b1c1d768bde62ad0672183a5372430d8c3f3d4ed31960720749bac067824ba2b4313ba 0 56 0xdc00404a50000154000c02d900001174008046b00b00bec02c08ab00100dec004026900100fe403c0379001020d4530153514b054d45281535149054d455c15350ed054d45541535013054745201535147054d45181535145054740c41535032054d40501533006054803401535154054d454c1535152054d454415330cf054cc0441535156054e8510151d143054d45081535141054d450015330a5054cc0241535150054d453c153514e054d45341535040054cc038153900c054f0d001533010054d411c153300d054e0020153800a054 1 0x94009 ∧
    K [263,343,431,325,29,570] (662 :: 163 :: 14 :: 12 :: 546 :: X1) 6 7 0x20eb8029ea79fcbcb6cfe3a01242259a3b797ada8ad6f8c6315164b41e152b7783d654b154d3b0df64ceb63112c3f98ffcf4363f970cc6c62d6cc41b23dd5fd09734d9023015d5252d219c8f00eff31c4be5992abd4ea1f2a708b15f61ef34b5a132d93acbaa9a5fc91149fb4f95056521200c2270c089df425e0674e6200a6ae7bfa34330db4a8349f2e3dd0fedbf625 0 58 0xa400400b5161006940e401b51600065c0e8019d03100638d5801a7355006ccd5001b33530065cd4801b3351006ccd4001b334f006ccd3801b334d006d457c0197038006f0d3001b334b006ccd2801b3349006d4578019703b006d4d2001b5013006d4d1c01b5346006d457401b515c006d456c0197090006940ec01b5345006d4050019d344006d43c401b3006006cc3c001b3009006ccd0c01b300e006e403001b3342006cc23c01b308e006d456801b5159006940e8019703900618d0401b300d006d456001b50ef006d43b801a5038006e002001b800a006 0 0 ∧
    K [177,343,431,325,29,570] (263 :: 662 :: 163 :: 14 :: 12 :: 546 :: X1) 4000 4001 0x660c696649fdfae0e3873de9a3d82d59123bc6f53a89bf19ec7af18d09a2118437b72e28dc320d52a12b3b1af9c91166f689c0f9de07cfceb3200d77a2965af79ea4ac4a34a19c35be4dc8af4868f0948000bd8b1f967276edfbdaf6dc5652316b5566243982a29320608195cb4ccb3c3e5c203d1b67380638bfc962ca9de5bae4287ac69066f71e6485fcc0ef91593173f415e78bfe106464236951b552d4d134701dffb2afb3d8213660ab3aa685a8c5029039fc0c8cf1d4ca5bf70d9e8646e1b79d8c9e35c07fc94f3a2ff9131a5cfb80b8411f49981c1d17705f0aa7c667560cc32054c847574c57560244d18301a47303fb4436e1b0f719e0aae457dabc8a15121cb5fe68073badb582b34b2586e84f0fb294fe54589a9ae4601bafb38223100b97b79765696426e750b3111be580498293cd81e732703d46f3af570d5a84ed04c3a862f698edeac3bd29b521830df4c399b5a0eb4a4f7e74bc234a46edd7ea37d2d8d22b72583a4990a54246bbb2e6c8e316c37287b1d1cca2306a10d138cc89d66382dfa013489110e1371659427911a0a3336469a97b4b6b0957a0b3127cec462c5e12afe6c348b6e6fa1799c71e8daa8a2ad9e75492205fd94b862d835703046d2a9ac13c998325cff15c9be10b9e216932baa352f0ffb75379fcdd3bb42d115faec3f584ce26dd0927ee91e5ab17cd1c72 0 39 0x35000269dc0044d2700026fcc000c7fc1620f194000c7d00031351c004ec5b00013564000c45d00229d00010398b00014f3c00846f10020f4bc008bb2702c00ef4008527900f26ee4004c23335bfa0ccd6be835013fa018d67e835032fa0d4053e833006fa0cc3c3e833009fa06cd63e83300efa0e4033e83308ffa0cc23be8330d1fa06cd5fe83300dfa0e0023e83800afa0 0 0 ∧
    K [343,431,325,29,570] (177 :: 263 :: 662 :: 163 :: 14 :: 12 :: 546 :: X1) 28 29 0x6887403cde11ed9815e6683145f5a89a83ce1694ee51e2dfec3067a94e438c06f3b0ae385ddb5c2694ab5dedfdd17065390cb76abc13ce068ff3727d96e192dad187c86755ca3aed677d6a753190534f0374d95b6fa9ca2bfd57dc682180ca10e4916b00778d127e4d04941cb47dcf399b2fbf903a29cb30f69b4fb8d5b0baacfc385b723b460314ff27c670e40d773104e492f1b545926282b2c6c44d3c1f287ac32667dc2ef21bdf5769f6e4a8a74b4988404252c975f489913fd046b6e36e5c1fdde169828195153b8a2108d80ae9e1c71225 0 25 0x370010021858c0047001002740080067005001e403c06b300601cd4d7c073535e01ccc3c0073300901cccd74073300e01ce4030073308f01cd404c073308e01ccc344071d03101cccd70073300d01ce0020073503201cd4050073800a01c 0 0 ∧
    K [21,431,325,29,570] (343 :: 662 :: 163 :: 14 :: 12 :: 546 :: X1) 8 9 0x8d015e3ff830ec0e4a7f926c418e5619f6907e99a41bfcff29240fb3d74df751b7574c154279b1044873324938ba0059fa8268cbda1ec39d3a08f793b9b96a42912f4a888bdac61000391ddf662ce86f147a2f76b55fb8f0556bcbc2eb0f1ecf61b7f07d88502267c69fbaf3b79496b6c00fd9151b3b2a57eff1aa0355b3ab7f7db1975900db389c5dd3dfb74ab726cde4cad 0 93 0x39001002d4eac02353aa008d4ea40235013008d4ea002353a7008d4e9802353a5008d4e9002353a3008d4e8802353a1008d4e800235032008d4050023539f008d4e7802350d2008d4e740233011008d4e700233009008d4100023300e008d4e6c0233010008d4e680235399008d4e600235397008d4e580235395008d411c023300d008d4e50023539300854e480235391008d4e40021d031008b4e3c022d38e008b4e34023538c008d4e2c023538a008b4e24022d388008d4e1c0235386008d4e14022d384008b4e0c0235382008d4e040235380008d4dfc023537e008d4df4023537c008d4dec023537a008d4de4023c37800854ddc0235376008d4dd40215374008d4dcc0235372008d4dc40235370008d4dbc023536e008b4db4023536c008d4dac0233006008d4da80235369008d4da0021536700854d980215365008e40300235364008d4d8c0235362008d4d840235360008e0020023800a008 0 0 ∧
    K [572,431,325,29,570] (21 :: 343 :: 662 :: 163 :: 14 :: 12 :: 546 :: X1) 36 37 0x4ce45c7a008a91eea4458e9aecf1ad704fdd338cbdad95264b15663b66a5f7333e91f33fd76ec1b71f0b5508926cbe33244bc54bb4cbdea2dd0711a70f7637e7cf1e108d0f973b81af93f232d1ce37d3a3320a55839b44c1eac349152ed4aafb0fe54b0005bd3743d5a6bce1ef0122c3e048ab2184b9338e4d4b6223f3da8e1f5a790115ee74d25cad0afe1b06badfa433c46080e0cbba2fedef5f48ea71d2b357886efd436290a0b92e74d4b17b4776fd3dcd8b91d64ab706d9a8bdac28a344175aef70179e01151679ba64516123e9f3c28506f58e4b483d93046620be75f210ef5980e539ebeb656e569db87c9c 5 32 0x3c05c01a50000058c104029900000674008034b0000053c00801f100200bdc0000239001004cc01809350d2024cc04409353b1024e8ec009353af024cc0240935040024cc038093900c024cc0400935013024d40c80935014024740c40935047024cc0340938008024d4eb809353ad024e002809353ac024 3 0x9600800600c09500c) ∧
  (K [4,263,431,325,29,570] (572 :: 21 :: 343 :: 662 :: 163 :: 14 :: 12 :: 546 :: X1) 3 4 0x570d679b0c25c3ac57df0cb3eb2cd1dcfd75c4fd77cb5d70c755303f13cf40fa378f7c64591d32cf0c30cb8870c968b5e51c30ed8d70c57f315959538fbe346737bad78c17d22f50578cb0e3bf20cb4cb383c4b8cb1cb0da0cb2db3432870cf0774c30c4fcf0c3 3 180 0x7512400dd448003e911c00c4446003e911400fa444003e910c00fa4420035c0ec00c4441003e910000fa43f003d404c00f5166003d459400fa43e003e90f400fa43c003e90ec00c443a0035c24000e503b003d40c800f5014003d459000f50f1003110e400c4438003e90dc00fa436003e90d400f3011003810d000fa433003750c800fa431003e90c000f3009003110bc00c442e003e90b400f300e003e90b000f3010003e90ac00fa42a003e90a400c4428003940e800d70390031109c00f300d003e909800fa4250031109000c44230031108800dd421003e908000fa41f003e907800fa41d003940e400fa41c0037506c00fa41a0035c0e800dd0310031106400c4418003e905c00fa416003e905400fa414003e904c00fa412003e904400fa410003e903c00fa40e0031103400c440c003e902c00fa40a003e902400fa408003e901c00fa406003e901400fa4040037500c00fa4020031100400c4400003e8ffc00dd3fe003e8ff400fa3fc003e8fec00fa3fa003e8fe400fa3f8003e8fdc00fa3f6003e8fd400c43f400310fcc00fa3f2003e8fc400dd3f0003e8fbc00fa3ee0035c0e000fc3ed00310fb000c43eb003e8fa800c43e900310fa000c43e7003e8f9800dd3e5003e8f9000fa3e3003e8f8800c43e100310f8000c43df003e8f7800fa3dd003e8f7000fa3db003e8f6800c43d900310f6000fa3d700310f5800c43d500310f5000fa3d3003e8f4800fa3d1003e8f4000dd3cf00374f3800fa3cd003e8f3000fa3cb00310f2800c43c900310f2000dd3c7003e8f1800fa3c5003e8f1000fa3c3003e8f0800c43c100310f0000c43bf003cc01800c43be00374ef400fa3bc00310eec00dd3ba003e8ee400c43b800310edc00fa3b600310ed400f900c00310ed000fa3b3003e8ec800f50ef003d43b800e5038003e002000f800a003 0 0 ∧
    K [263,431,325,29,570] (4 :: 572 :: 21 :: 343 :: 662 :: 163 :: 14 :: 12 :: 546 :: X1) 84 85 0x6117ea9da7a819e42c49bd1a78f717f419b523b67e052bf84fb01aee46c92e1c15d63d7c55cd192dc4200efdd33bd437c5c732f70db60260a1283ce43a1fad1ebc80bd52ca498c82b690185f75db136f29eacabd535a11f9a29c9afb165744896dcfbd1d89d606894feb5c601f2f3250139320d50131bc66ffbe4ba4660fa354ef94b3c3413588215cc760512edf256009762f866c6e8b0e78a8dcc3efcdaf2321b77ef4372c957b430eaccbf173f7f0490d7eed2aa015ea2b8d7f5ae7684e5a700eda0c64fc2bff4485d0a3e65fa91037c8d93f63cbf1a96f78c1d3025812a2e192bcdd39d208348a82c6908c4628df5287284e078f53ccd1ec9b8c 4 50 0xcd130011d002024cd12c031700000835128031100f008b00680431000008e400403b515e0545c0ec1535161054940e41535013054d45981535165054d457415351600545c0e8153515c054d456c151d0310545c240152503b054d40c81535014054d459015350f1054cc01815350d2054cc0441533009054d4100153300e054e4030153515f0545c0e01533010054d45681535159054940e81517039054d411c153300d054d456015350ef054d43b81525038054e0020153800a054 1 0x97008 ∧
    K [431,325,29,570] (263 :: 572 :: 21 :: 343 :: 662 :: 163 :: 14 :: 12 :: 546 :: X1) 17 18 0xd35130c3a0a31c1f4849049ea7f537c1eaff6bf1e6d9e45dbc82df77acd6f996c9e67fd79273580c0e4f52a4d7dfdf6918e60745fac8465bb3a787113b34e3cf1025ea50f13a1acd0280636226c6e09968968d7902bbf35af9130806a95308d3f113ce729f04b0dac3d49eaab1f66f2ad53ac23dd6f648d296fad85831ad5f917936dbbdceb34de25769007cf9ab9d83cb2d198bca74ad9721c93c0854300eed60af0cb8887362589599a3f632038b0f4d81b6a5cf56029bc63d70dfa50c4 0 23 0x250000021c004005d0020012c00000b900b0021001c017d002001cc01804750d2011cc0440473009011d4100047300e011e40300473010011d404c045d031011d411c047300d011e00200475032011d4050047800a011 0 0 ∧
    K [305,307,359,325,29,570] (431 :: 14 :: 12 :: 546 :: X1) 2000 2001 0x1003faee4e36ed452be5890c0b12fc7560e8260ada7d034ed11135b2fca6ca98b456f951adc9e99944e36da7753db7f344d808b514fdeba2ce056638fd27aa69f92be2927be8303f74bf2ecc0f53e96f13f959e5aa6b4dcdc36b35d2037bd70eb0fdc25dc5defe055e740d2e82a52680e323976827d5fd6a4e0404a880e8da408151ad62295c8b3d950c31481c93711d507b76bfd51ff6e87e5f05fb9fd8493413da648f063839d1dfe973044f3419ffc41855e99d0a50aecd40bed6b67566ebe4f72805b0c34fa59b31f0ed88fc7f9aa6ad537ca221a27bd2d4cb6c2da5d15b5f7f8b2ab7bcb09bbdf615966759f3b486c7deddc0931af7652c8291ef1413616c32f0e30e894396879e92f7d88bf3b75e9f736c4a6c1cdb9097dbfad88f8dd39e579c7cd6be3675c8a5853a5b83bc5b38b6b9004da2c0676553f0c183b3f9f972d4dbc39a50ee5122b9d64eaa891b2d3b393f1c4c914e0c2d69a748ddf52e571e7687e123760d6bd759878fed0826b1ffb3174a91fb0f27433662907a522f811a154ba221a973a780e10af5d981a34ac6a4efe2e284e31de43aaf26dd977d3dd0d5e565342c07d68 2 38 0x9c0042c7700f04cdc00471f500104c641d8132900526c2c05c101d00204cd4014065700004cb8011200900004c8001084c405d04cbc140236c0d3018e403c294f016253d5145f4210377d0d404df4350f47d0d4051f4350f37d0d5141f4330067d0d42a1f4350f27d0d429df4210917d0e4031f4210a67d08513df4380087d0e0029f43544e7d0d5135f43d1677d0 0 0 ∧
    K [343,307,359,325,29,570] (305 :: 431 :: 14 :: 12 :: 546 :: X1) 9 10 0x5a44af8817ac386077ea2ca06a30dddbfcbaeaa4f3d5b45cf8334bbecbfb038184a07e03d7bc36452ffe6183c54498837aff3ab613d9120646ec42b4fb9909278e82e65ae3bd5abab25b02e30ecb0452a8f71c097130d2329e750afed5bd37b16b55a6a418fbfca7c6c54ef99eb01c4cec05a634a83dbe98998244e057f60df6a64e5b285450ff35543dde94c80c4c81f82c2e6771193445f59cfd0eb90f3e516648a87 5 24 0xdc01401a7005006a400400f900f006d404c02750f4009d51500275014009d43cc0273006009d42a002750f2009d429c026103700984244027900c009cc23c027308e009cc3440275453009d5148027300d009e0020027800a009 0 0 ∧
    K [307,359,325,29,570] (343 :: 305 :: 431 :: 14 :: 12 :: 546 :: X1) 84 85 0xd49ad47d8688ca19ec491ea68db12b3b633d69f348b61b98498cba2caa5814576c7fe8465383c474be441101e0a8fe94712e5673e6f96940aafedadd859380b3a2b424f05c9caf08df7d737a2542f0e04e6ba111c5a1c3437f8daf7679a7348a3a4eed7a8a00c7db62f7edde76bf677bfb854ee1b12c51489e2ec7b76cdefb1dc9ea0aa7c72eacb10ec270a1d250858049c42fc81506213b7b7d1d6e5bcc9773de3cdeb32d9330d0c8f1d8cc8b01ec65b70b9f5f739b251ebcc171cc909679e4cd45c5942e6dbf990d48cada61d684e8a442f89ab3bffd9944c9ddeea90e46cc74a52247c14e1a0fd3bcf6f9d8543da148e74f877255545e29ea62c82ade166062b4e6e24cb351d8e107b1768673aece170 5 28 0x9c004026900f0056c05c00f7019003a401409ba01a003181dc027700501c6c00800f3455005bc1400269001020940b000e1037054cc0181521091054e403015210a6054d404c15350f4054d42a015350f2054cc0341538008054d405015350f3054e002815350a7054 1 0x600c ∧
    K [163,359,325,29,570] (307 :: 431 :: 14 :: 12 :: 546 :: X1) 72 73 0xeeb6e5e8f5eaa1598c957345dbbed26e96a0c64d409277ce971019ecaed56ef82a9462482f5dfae337d4b50d453fe6f03d4a371eeaa421a302ad2c07300b21c5d716ba5de919dd4e8537c2ec4ef8db64bbb41b420a4eaba213e02c92fbc4ff208b695fcec9711e5b71e0706b81cea66d9325a3e7d53ba4b916292c9441f92e956decf0568611f581b16a145a63a6dcd0567ef9c34a7785cf194ee297cbf628458c5067cad219b430d35e9fb2fb6cd4a4b72d32ee8d30cf49757608aaa22a95563c8c9d017dbe347f015e5a3c711d020470d4668ef925deb52263a9182ef6ab1487219aa38820f6488abbc3ed56fdb9b676277d6fbfefc3988213753bc409 0 40 0x2c01c009d002004cc00001a50f50021c004012900b0029400000a900501ce439400b3006048340ac120d086048342141208071048d4290123506d048201d412210740481c1cc1233072048341c0123508b048342301233009048d41b0123300e048e4030120d046048d404c123508d048d41bc123302b048d41b8123505c048d421c1235088048cc0341238008048d4050123800a048 2 0x99006098028 ∧
    K [17,359,325,29,570] (163 :: 307 :: 431 :: 14 :: 12 :: 546 :: X1) 40 41 0x2643c7391ed95a12ba7f3567c3c2c0bdb71d335ec0d02d8f5f9b036fd16c4c75fe2664670b223de0db8aebdc17a6f0f74bb85d4650ad62d530d31001ac357a8f2f5f9454efa148b8bb90dd652c20004eaae8afdaff6d9e3f6165ab8fcd2a0a03ef75afea97c1d2f62e3cc40da56ea2e6a9343207945ff08c69b42b11d8132c996902cf4514760726ff92d2a6fcec635415049e422b89a403839d5d929f2c398ab90e62d32a895f4d88184ef654095d3521ec27a5d26f1bd6da1082e898126b51d3e2bf6f079b3bc4bd8bbeaae1b2c3f06272514d5124d4928fba47458c5fe0c5760b68bc13ff5512 1 17 0x1907600ca4014020901200974008031901200cd404c0a35456028d40500a33006028cc0440a33009028cc0380a3900c028cc0400a3300d028e00200a3800a028 2 0x42010006007 ∧
    K [359,325,29,570] (17 :: 163 :: 307 :: 431 :: 14 :: 12 :: 546 :: X1) 60 61 0x450170459a666500c07951c919b033e3b2e9605a0c4ee3d274d987058923336750c39d18558688bc875579f66abc334e20a3a69f5da7e226493a6305c315d0d7b98515e3b4e18424c22e26afbeb5986e4f4e29ad67e5a9715720cda546e65340402e1e75ccaca8e64f2cc868df6df5f17d97de0f9d8eb0ee51a23c4cd9ec265c55d64c95a32446724f3671f48afd6a0d73928b159fcee0fb4711c5e564b505e292f9f296621b994e20b25732585e4952a11d49eea01806fc98d53914b64e94a50f2ef9c3369319b9ac60b8df93ce1b3542354b0fea9dd1365ea1e55fb9657f0c68b134931dd05 5 16 0x3405c022900501a2c05c079d00201e9515c03f300603ccc0380f3900c03ccc0400f3501303ccc0440f3300d03ce00200f3501403ce00280f3300903c 2 0x4202800600d ∧
    K [161,155,357,325,29,570] (359 :: 431 :: 14 :: 12 :: 546 :: X1) 60 61 0xd14830011031b5161b682fdf8acfd985bfe142350e3839368b84f2409c9d24222280a0512e078b3b29b8875ed21090c242ad61dd930871b5613422c6e1907152b7decc39d1d15641a0eccab96e498be3dd50d67808d1728741ec4cca43cf55095f41eed67339b01caa09ee39c35d8b0d2a0c368bab51a08653d9c27140e9a136e141fbd589c0cadff60f99000d90ac14bc89c8c972215a7a49666da10a96aa31cc461bd9cff323f414f35116f1938650959cc610897d53630fb19ea823e189e042c3cab373546b011021644e18fe0076bbfe493b74393acb84681077a5d0338cc6c12cb2cb0f4a1e4332cbc4af51a3788784e413b7dde29aa405891652d603675a695490 4 27 0x2700100ecc000012a01a0093000c081b16900bb800c062e00400424000013900b0045017400540770031403c013900f004d404c0f1d16803cd40500f3300603ccc0440f1d45903cd51600f3300903ccc0380f3900c03ccc0400f3300d03ce00200f3800a03c 0 0 ∧
    K [155,357,325,29,570] (161 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 84 85 0xc83725e65fb019e9788ee5549283498f73037c20de89881cadf5d2745c142a2e4ef9aac4dd9effcc9de2b52538244c618b41b8a7e2988f87e6c0fffe11037cbd63af8158f882cf339a1a00d9aced3ebf66cf06266320db4f07456a81cb63667481ca4b80ff6a4320806e1e15dcbfca37b37d81fff6c3b2ebf983d793a1be895110797634e624e37070687f90574d5208cc0d78e4b43dfc83ea77e6af2494c2223848ea8292f39ce6d6a23b54065a04e44ec5bc41098bc54c2409b14012220d919917dd9a013ae34c23026e3011bea25dbc6811a051dd44094b1163729738e133ad9f9cc2d656e35c2a86c2264b0c95a05884f753066879fbb365924f44763cb6ba21f72609cbaac4adb4 0 24 0x9c00404f3000012a403c0323000006d401407ae00301224000047900b0111c048032f05000ee403c02f9001001cc018153300e054e40301533010054d404c1533011054745a0153300d054e00201535014054e00281533009054 0 0 ∧
    K [331,559,357,325,29,570] (155 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 2 3 0x6b8fc15bbd7ec9c482ebba641cd1de225f69eac01a62eb1b2594919763c2ed7f638b34df7ddf9e6bf46bdcf7f5cd760fa6eb67c5eeda70b97c1244de34fb090417cc89e5bf8fd760e5eff1a34c8a8e05d327e9d03909d3ab58e81cdccf79ad053a34892a1905995e0b54aa5d8 5 36 0xa119800b3465002cd19000b3463002cd18800b3461002cd18000b345f0029d17800b31030024840800ab101002cc40000b30ff0024c3f800b30fd002cc3f000ac0fb002d45b000b30fa002cc3e400ac0f800239174008e45c0029d16c00b30a9002e516800b301b002e85ac008216a002e83dc00b3015002083d800b90d5002cc24800b90d4002 0 0) ∧
  (K [249,559,357,325,29,570] (331 :: 155 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 15 16 0x22f343411410a5f412f0f0a0101690f350a4f412fbf0945131f0f540f5f4f0fe32f153f310f0f712f6f3f3552473f3a050f5f212f1441397f3f0f5f12022f450fbf2355664601011f3f0f5f0f039f8f3d071b1f2512176e9f0f0201a54903117312028502061f0f1602162f5f140e82011f542f3f1f021b341a221144141f3f0f6f74a9062f0f5fa111058f0f331f62ff312f622f15af6f642faf0f412f141a0b5111591f0f4442152307072e06250a141f2f36390a333e4505121f232816980f27254f0f19020d02197504411f 5 39 0x33000006a403c01400030037400801670050048000c007900b006351ac00c905f00f2417803f310300f4840803eb10100fcc40003f30ff00f4c3f803f30fd00fcc3f003ec0fb00f751a803f30fa00fcc3e403ec0f800fcc01803f30a900fcc2a803f301b00fe91a403c946800fe83dc03f301500f2519c03c20f600fcc03803f900c00fcc24803f300d00fe002003f800a00f 0 0 ∧
    K [559,357,325,29,570] (249 :: 331 :: 155 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 11 12 0x35fe38cf19d2d8ce386df38db51ae4fa160e68951df19e8233839fd21a5501e3be017a1fae1024a98ba5aeb0c167f0659206de9ae9728decc70cddd8fdc24a8f165d2188bf6ad6a965bde3ec6f16c5583a5b920838a401e568e6cdfab861d43c61ae131b5c2d7ea0d4ae4e23f4d17df92c411cd8ba91eed7e8e3106f0dda8ab5d71127d11bbee42cf3f59f548f171527f023e8125e64be3a713b470b52d08636e40e8e0e66f62f35a10b3acf7ab71a11a3214096c2a4fa849535372 0 32 0xcc0000207001001e402c00f900f001cc01802f30a900bcc2a802f301b00be85ac02f310300b085a802d210200bac40402fa0f700bcc05402c20f600bcc03802f310000bcc3fc02f900c00b4c3f802f309200bcc3f402f30fc00bb03ec02f516c00bcc03402f800800bcc3e802f30f900be002802ec0f800b 0 0 ∧
    K [307,309,357,325,29,570] (559 :: 155 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 4000 4001 0x4a84c3147b85c5da9ab381457b1993862708c1f89cda9b78e935116724ea72c991c982476be253ba79762dfa86ab8b9197358c35336585058c0fadc2bd1c291c3cfffe72497e26e97f87132989e7cf35909b11d4b4658b4396a0a9b2e7cb17b21770abc3bad99ed6838d5711165f93f018685612e15c00e70ed8d64554f1fbb97f7d71bf5cb076658ebca59e38e80cecbb57fb4dd7bc9f22cc263804fa97c823e817bbd1ca9002ac5b3a4991ae31afb9099e73f2ff29e5400c1d3fb1de8e05817467251b58068dae47a78f52146da8d3e0506f1059e1a36e70ffa1c179bc6926876ec7b35b1fab6ef6d8f493917306ece415b1b369d06adb40e19756a836e389221f2277c0677f7369420b662dfc0cbd7f23eb6cdabde3699fecd5b4bebc92bab32ab1643ca2c7da763ca49a53b32f6b05b8e0a2931933faf7bc012c94384b077c2a03ba1209792ad5ed04624abf39def897922c781aab2c00b6d74bed85fd5c53d44ec0f79082b9c47e811226f02534c16b0053233d3bf443ddc7e0e8a8cefebf3e4cdaa22b73b72d27f3f6e98f066a7c68821d7e3a343699525db577a595bf755de73f7a29b2ee09fd7e5b12a3a7d9baecedfd9 0 35 0x2700108ccc00041b302c02ea403e86a707802e0000caaac060030e80680bb003f11074009db4f00200a5c04877a70053e034008487900b0d82c01ce071033121e403c492308efa08c5bbe82308ffa0851bfe82146efa0d45b7e82146dfa0851b3e833006fa0d42a3e8350a7fa084247e83900cfa08429be83300dfa0e0023e83800afa0 5 0x4400a09c1110430f409b13609a0a0 ∧
    K [309,357,325,29,570] (307 :: 559 :: 155 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 13 14 0xd6c9865817a0e18f682716b370981e5c4c989047c3c375afb1213779dfdb2c6bb32d7f3631c089d7a2c2df7eed4b9d58a061a894f34efbc1d9355bf24776e7a2e7375f0449c2138b7bd6d7b6a8c78240765f476e9ad1633586c94571a2ae6db006c22c4c04771deeef1b7d184491a82a4578509a0230521789d57ab89235ccb6d46b88bc5f685b8ca0f681a4d7492501375f337dcf6a1795bf6a77e4e0fed959141950b68b81d3916ad5f5e9d170d7cd757bdd 0 19 0x2900f0080000c0179005001cc018037301100d8c344036308e00d8c5b8036308f00dcc024037300e00de4030037301000dd404c037516d00dcc034037800800dd4050037800a00d 0 0 ∧
    K [445,357,325,29,570] (309 :: 559 :: 155 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 2000 2001 0x3c8ed4d4e9225ca4c93684165741a6c00e75d6cfcf7564841d1920309222e16b35c5b79f9d80677b91d34ed9808db3b1002746d5c73554d11450ce5df089bdfa8ecef075edb915fee8945cb5ebded8e8f89218063d28b417f76f9b6408a865707875de2c01e7f8f493804093e911fe1ddd4ebf3f0f657d3acc042478cfc3ffde1a17161568ae2718f4ecb52c3e8f552425a8e53b8d48d985d956c2e04fdc9cf70333ae640af2ce7d838735c0898b3fa7176a726c67c3f451909a8bcd1e13ffd10bfccc4639483d8f6082360be71c931d0e59968d85c541fc0574a68d7901c33e085c62d722f0ff31f163ce3c3347fcad5c64b3c4ff3a8391ab81754d870fe9ba1ed53e3abb5c815df0200234692d3fd4271199b893e1b9898ef77ef298212d36b669b0390c0ccfcb3b8912f4baf891c643fbf8ac6a217efbe2d71941d7721036b652b794f981e64a614f7b994c80b83b59a3f35b4af641c926fa90f0124329d7d15bec08329bd05ef7a90cd758ca0658ddd9e9978d002ecca3329726ea4cc3f2f08d90cec09f0644f9a6ef0e7be49a4db2eaf9a905b 0 20 0x9c00466b30002199400019c00031bd1c00407990001b074008496e0040345c048257900b0692c01c52f900f146d45bdf4350147d0cc019f43300e7d0e4031f43300d7d0e0021f43800a7d0 4 0x61b109e06909d146002036 ∧
    K [357,325,29,570] (445 :: 309 :: 559 :: 155 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 480 481 0x1327318102270e1453407770b4a1d43e4c0fd3cf32e7731d0239931d0652e1b7e6e3330d0ea887c126b5ee6987127f034a078b4ca4b8124a6bacfa813b7ab2e1456df6c6856f2cc64d671a0b484f9afb3fa41eeacfd08f7c279703b1d70553fa5d9e613f8d76cb6842c1108d74da8fd19b9dea0c6041ce3b1ec2637ea7e3f6704895dbcd8c099b680a871724a45f0c088b89c13f31041c39c90c3cf98054697bae3af59607cb8055766d945cbaba3ab1214d1d4f27d24a6a707352c97f6000e5355c4635451f9e5c5584ecc552a6a7deffdca2a378d432781a41e6271a2e5e37a457e152faf5efbd25af31a590e9bf229d8aba79dac7af74bd342a252befa3586ce3bb9851be59ca99b2b5686834eeb43e02480b25111bd289423a6596c13fbb4d6316db5cadc6a736054025329acac52dbe620ef7d48b946c95cc6500c73db2b3 5 18 0xcc00024c0003013d401430cb002093cc5c002db104142cc018783300e1e0e403078330101e0d404c78330111e0d45bc783300d1e0e002078350141e0e002878330091e0 0 0 ∧
    K [6,331,293,325,29,570] (357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 19 20 0x256f646d6764a6a91050baad3eda23423f03d1eabf7afa4f446acbb24d23da4aa3d1a6c523e41740bcea2b2c8ddfc0f184bfd750ba57eeadde81dcf6b6c46bcd3bed55cc410e8a28cdd5573f5ed119ea4647e749611c6d9b846684efaea2bcce9efd320faab61baa575a66da4113b84f05358467d4328cfe1c4ec54896c1f0e6717feca26324ea2d7ffb0ed0842c634d0f4f52cc7c32c892f3f035e0ba48f70d52c48c0f218de75df026bfdd04a77f1aced00bfdc1010ef4eeb12621ca8e9194e522b72ede316e9d120ec4814 0 13 0x3c1620070000c0097001002e40140099000002e441c04f9036013e435404fc470013d404c04f9106013e435004f5105013 4 0x2600c0a000209f003006001 ∧
    K [179,331,293,325,29,570] (6 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 144 145 0x26262262709c9db0bc7a1e527fa315c1ae471217415075cc6436a4610c2cd09af04c78006a90e68c049e5b7b44c9abd3905ecbc7314c3698e02f6c6ffec0e330c596867f068944d13c3024ed60ea365e059e8680d00eeadb876da5b44e896d7fdec98bf1cccf3e556e000acafda15df61555a9ec2f5676a76dd112c00a9ce7178d0af5411e25882b6d75429d91efe337a85d38bb13cdf83079b40fe13734fc9d66447c7423a135b8c3d09a63c02ab4d5bb85158451bea40dd43466c69c98a746614da7ace45e09369c213356c1c985eb623f1f063d5c7006fe6537b7194f14bbbbd1034b07c984d45604faec3d766ed6894cf2b47a6e609112781a072bc1b5855d147223048c257d05ac7affd91c6a6f399495caaa2242d07fdaddd4ef5daf4e8166352f737bd32d4b0cae5178cbec12494 0 16 0xcc000070000301c3800c0587001048e401404d90000034001004f900b0031c01400f9107090e40d824390d5090e44182435013090e43502435105090 0 0 ∧
    K [331,293,325,29,570] (179 :: 6 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 40 41 0xd93f72bf13d09bb93f7ff98c9aa73753c8f0bfedb70c0d693930aede5a83815de4259635de769978bc603872da01b09baa1c7ca2c723a5f576a2243dd5745e9970b3d64e306914f32b3a177d2734ccbd05588dcca1c99301d55114b31ba31e08a16b15e47bc51c87d8fb059aeb8cb94ec4a1eb4915bbb7814fec2e951917410c9d2f7b0472aee5641ee8e3b3fbbb3dd65ca6819177c58958e202de9fca1b33be6b6e96ac7f48b98042ac1ffd0077822889aaa2cd64e4a8442543d67a3820149cf3690890211f5219e754969bd38c4a056fbf78830a617b23ff3c3e7e5282de4347f1f28df5e263ada3f29c9679dba4b0015aa91812580c8491a3c 0 14 0xcc000008d0170023800c00870010062400000af002004102ac00b9107028e43540a390d4028d44140a39036028e44180a35013028 1 0x6001 ∧
    K [20,293,325,29,570] (331 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 32 33 0x5f195491c61f5e4668c021a374a937c4316b11c4e024c40529cb7948aadc0b13077347a45c2f481f2128a7faddb1a6260da4eb1f64605b9576d486fc364dd6293f5c9241ce03c47a89396244202c6ad26e5c23ca3671cdac10bdbb2e82d481d625da86d28ddfd0bd4cd423314a4acdeaa6ea80e9f08666cc6ae4265e0e29f67bff1ee9889ea52c4cd7a4b277705c4a9c33077cc57875f122e8742d90044ece184063bf7aa367c565d608d27c2988b4230b8b197c68fe5e13de0d9b7cb827c31072b0d446ccc62a29178e2b847ddf366a5930dde625e14c2b19c689221cc56cff38c5449a 0 16 0xc028e0030071c0040433006020cc0440835472020cc024083300e020d51c4083900c020cc0400835013020cc0340838008020d4050083800a020 0 0 ∧
    K [177,293,325,29,570] (20 :: 331 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x2c05218c4b7d681fbbbb196417bb3a3e033464054023cc367c8ce29ea43da780fbbfdea18d4d72cf8de6476e0673aa4e89d5c6891eb75160b499d7ad4bc59ffc0d2d5bd9729298ad1ad355d4ce08e61526a993614e3c767629a815503d003f5091b0276004c8587b408673f583808f12063080b62daff63fed5612da4bbbb45549e8eea0d01d21b3fd22f9be306ba7a9fa09536ed5b6adfef6da688bf9d13058e3d5ab425aceb45981a797659b9582295cd6011cfb18092a474c011c5b8b154d3cbc7dfe6e99477d8bedcff5e77e76454624e7db38ffc19ea46ff987ce95d99e806d06ed03669487c00b89f32008d55c23b51703df55b6349289094cb60c1aee3f1e4ff56ed23f6966a58619216d0ab4e05fe6ef788637a6822128a5d5903b8472ab4fd07c43012d7a594819e4db4d7955d0db47234c8e8d51f3cc954e6211b3f8d56fc2518633debc3270706965f7e9e7540b373568a70c5f985ad1662fe7ff190e8af18ac 0 19 0x30d46c0cc1b870011f46c0001bb900b0bfbc00803b50120d29c0b003b30063e8cc038fa3900c3e8cc040fa1b4743e8cc044fa3300d3e8e0020fa1b4733e8e0028fa330093e8 1 0x2704f ∧
    K [293,325,29,570] (177 :: 20 :: 331 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 28 29 0x9817f2d659cc03a53793a08eafc23524add0ce445d5cd8b8875719cb35df59f63ba65a40363c24e031f20ff55dd891b65782cce35eee1df383adf7ce639409813552e0fb39640ad9f86ded8c9097c73e3d0422e3cab198d272c4e356900e76459a5098af494b7500d78defc2939832880df3a63085c3f37649c72d2e4bbf88b82890d61489b441936876e57834765c3347951cc433fb3b66af95b37929981fe181753b9772109be9cbf3945a4959986b3d9428bd30483b99030a40dc1598379608c84d4d333a9c50 0 15 0x3501200b3800c01870010060000c01b300601ccc038073900c01ccc040073501301ccc044073300d01ce0020073501401ce0028073300901c 2 0x6001003005) ∧
  (K [662,251,325,29,570] (293 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 7 8 0x10f2e29a47522478701f07b12e4c1bf4e047cf223c380febc391081c3a10e9c4cf0e6c49118f8fa70e1b34f5e1ec7f0e84ceb0e6c787a61d3c42ec809f12537a70f192061f2858f583cf870e3c60a2e2458f2f3d89f36381296c05b871f3c501043cd9b2edd87f6e04b0f16a84ab0e25e5702d298b0eff39b274ce3f32456bf06b879772046c94c1c6620e1c22a5e1cd84065c70a5e70b89 0 46 0xcc00000f548f007d523801f548d007d523001f548b007d522801f50ed007d522401f50130077522001f5487007d521801f54850077521001f50d6007d405001f30060078034001f5483007d520801f5481007d520001f30cf007cc04401f547f007e91f801dd47d007d51f001f547b007d51e801f30a5007cc02401f5479007d51e001f5477007d51d801f3079007cc03801f900c007f11d401f30100071824c01f300d007e002001f800a007 0 0 ∧
    K [329,251,325,29,570] (662 :: 293 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 96 97 0x1e152a86fd180648ae8dc393ab0d9e3f0941831e966a469c641d8ad8982924f50de9a7c479a4c4e3536b751cbb1aec02165af90db63fd8d8b42a5279aebe4d0f2c5864213424425afd428f52ae3ecbd5f269933163be7c579a842b8d980789b8c1656cc960c48f82b2de7d528f6fccf1befad0492aacfb48facfbe03038eefad01e25b446326f033d39d7c7873200f30feaf335975831ff943b9a92a253c14dfd2d13208d180774f008736c667e81c7c450058d4d13b7cb070204593024dae766975b9c87cc8e258ecd5f2ba7b1b18376510ba917ec0bbb3cca68130d578c3551cfa3af039b7397bec449e63e0399dd548881a4564db7c4fa3b89d77d9be6cefede342b4b12240a6e1332704d21eb4282f1096680997d33ca83 4 30 0xf021000f30000069400000c00030064000c0065050002e401400dd002028e402c00f317000c1001c037900f008cc0181820095060cc0441835491060d52401833009060cc1e4183300e060e40301833010060d404c183707c060dc1ec183707a060dc2501837061060dc420183800a060 3 0xa20040a1007006009 ∧
    K [17,251,325,29,570] (329 :: 662 :: 293 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 120 121 0x51d7a0c119ec9518abbcaeeb71cc1610d86486393014a052f465b94bf7e85be7065ab7f31af88ac864438ad00bec8a243c928186636ca5cfbd70cf3f283ed0311b1cbb19b3439a6c7de9da965bf0cf77db56e629968a8a7c3e5edc5012ab6c1a8883cf1191f6c55662a6c06945d737141beaba93c38e785415ca0dc1add8be2f969526d4ce662c37676ae6c2d952898907d899b323f81c29b16d16c9d35b7d7c9123c5711a5338895cbdc5615a3894e47adc0f25e723242a1ff9677d6758336655d654e98b43d6be71e6f639bc9cb1e5dddd7e55e1a42614aa84c58af9d8120d68122b4045f4cae5a350c8ba720960570aa9df980456ce7866f70310c4cfa28c8bc8f6d9d903e4e51895045fa9c6809b559b17ede024004bd1588b 0 31 0xf017002cc0000080003002e401400b7016013740080481171004e402c0084007002e403c0135013078d525c1e35496078d52541e35494078d524c1e35492078d43581e35014078cc0181e20095078cc0441e33009078cc1e41e3300e078e40301e330100781824c1e3300d078e00201e3800a078 3 0x603d00200f0a3002 ∧
    K [309,251,325,29,570] (17 :: 329 :: 662 :: 293 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 2000 2001 0x316f0ad91dd2dff016bd0f575ca868c72f90703696dfa44a8cb6e600b223a933a86331282be6698b50e6e46cb4600b6c3e7586f54927501b7b56d0d8aff4a3b6b27f569837672a72fcea09aa3cb40cf5a6ffe884e36e69f56851e6c18346b03fef35c8e2b44be5a8fcd6afe62c22914e68945cfc5d2740a2641ad74f3e6719225f67211015380898ab29da81ad57ab9353b1ae84b610d0dbff659376b4c1b5149fdb81944c3f98126cc127dca40440267041ef23b2e8d2718835d98131973144b5c00c69e419680656546b2240f2098e1b1f8ebdf8465ccf68816f1f694a273affb070f5edeb3c29a2f97d3971397734a914500af352798863593466ff22b6dcc3b892b10b2a42271f8060cc1f7de96d099f7f6f1745d5aca6e07dbaac36d35ae76a9dc122e739c515a631b6b23b6b221cfd07d0cf3ecf856abeee4db41f79a8fb5ba266b8866fa7d40dc9a11c4f86a97c4718ab75ea44a5dda05d1d7aaa6bce2c08d2c1fd75083087fb28588559e275fef5bd52198498b8426bd234e2cedb2d769234b0eefc49cb21709d2f67d4f945 0 24 0x74008b59d05108e3c00807170000320000c07310000b93400823b900b08ee401423b30067d0cc1e5f43300e7d0e4031f4200957d0cc041f4350137d0cc045f4060937d0cc035f4380087d0d4359f4350147d0e0029f4330097d0 5 0xa50390a4072044024043139006297 ∧
    K [251,325,29,570] (309 :: 17 :: 329 :: 662 :: 293 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 3 4 0x753c18c3044fc15460c519a0d104715f5d123f5d713fa4d3c12d7d81752087c5103e83fbe63c14591d31c93452d30cf44528ba631851c32c718b3472dd1eb5c50458a319e1cafd3a48fd7244f567460c533f7dd4cfd8e7f17c12531831571516833c53650f30d21c724718b3d3 0 15 0x33006003cc1e400f300e003e403000e0095003cc04000f5013003cc04400c6093003cc03400f8008003d435800f5014003e002800f3009003 0 0 ∧
    K [159,325,29,570] (251 :: 293 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 19 20 0x70329dd07e8f72c819140f2af1c4842317c238d4e593c8747aa23aa3503e7c6d5e0f9c1b01633570509498e15cc2346195ecd6dcbf481a872cf607194f96d65a2bf26e0bf141dab8bec1e041e143ecf4fc56a68396c02c1b9307278789debaffab35cb361f1a88ae450eb72b0a101e9e225949fd1a16b16a0b099e2b397e06e551c8c130404448a2701e56556bedcd8ff5ecd094aa77206aba3870017c1ab540b2b1b1faa681 4 13 0x37001001cc01804f300e013e403004e0498013cc04004f5013013cc04404f300d013e002004f5014013e002804f3009013 1 0xa6004 ∧
    K [325,29,570] (159 :: 251 :: 293 :: 357 :: 359 :: 431 :: 14 :: 12 :: 546 :: X1) 14 15 0xd781fe9adbfff480fb8af6fb2c0083b3a6256a738ad61ab16fe2f6eeb925865a7581ea0ff3ac23e2f7dace268de236de6f185caf6d0211e95599c9c92d9c819700ba1be8d1362d3704436752ce9ebb27fcb35a13aff2ea582ff4c8e4968c871a895c32dcce6aa2595b0c7fe91e94998f886a48469e9825db8be3a7b47de9897bc11dc014eba862e34438dcd637136b7bbb838eb 5 12 0x642b000f301100ed404c03b501400ecc01803b300900ecc03803b900c00ecc04003b300d00ee002003b800a00e 0 0 ∧
    K [81,327,279,23,433,29,570] (325 :: 14 :: 12 :: 546 :: X1) 180 181 0xf90266c4dd8fcfc1393000417a64e0c0862726e49d353c91250fad61d6a96c0b5b3e0aeee2a637b9bc038674dd4c4c8bbe8a013ecf8fc650af506c4c9d6cc658bf0aa41ca29f640d52ca297dd82e93706effbd981145279f15f3852dd47341820045b30770cf7c1285909a87772b0f7d2ef0747336b867e6923f908d3c0c9a8f7941662773f0ff1f38ff5850b992964a0eee08cb04cddb005f18b6453b8445e5c183a6e897d49ff20e65ed13ae57cdb5491b59d21825da110337c5dc2a76f1e1983c974878d64a8c5cd22ed71e8d30579d0d1f49ebefd31388e846ed2704dcc6225de5a6d1b82cff5352b2b6f85366e3192baf1a0770a2a46d51c4e402ec7cb2be1947e680405b0eebf581fb69e2ad7ee96f867679bac9e21c28d5a5cab6dfdfcc7ec12d607916ab7cb5f9ba1d64861ab6ccd839fe94ab039f096ac3e11e5de4f17 2 24 0xd400005d700b011240040d9700105a9c1d806000040364001005db02c020c40080dd70780107527c2d1d49e0b4752742d121750b45d2702d1d49b0b4752682d1d4990b4d45d02d350480b4d435c2d351730b4d44242d171720b4 5 0xaa0160a90200a80150450030a702e ∧
    K [177,295,327,279,23,433,29,570] (81 :: 325 :: 14 :: 12 :: 546 :: X1) 96 97 0x2f7e78cd1ab00575d61c2fca7506f76e60c0130ef90d425118a971237093892adfb9578a852e5f89c326ffe3ea0d85e808698fb8ca91ee31fae04dc4698a1e2a33f4dcc813dfed85848f66c61179631ecbb88b1e9383aedd8697e0be55c2b76c4945959078dd1654baca91c8e39604952e4bc841ba18a75c4169d69dafd4fafc6700a9e7b27b55d9fd64f83fdd29e75f73e8fe737492a6fbf69651207259749a7e9a648b264f039309627545952f8cc5d4bf0d2fd9efe9a70cb7c39bad4ebf3009972f1de15954e28f42fc1f9c0b3b70ae2cde5729c54068e06772f4648d3ce71997100dc5cabf470f255e5d1b128a63dc1ebcb43ed87df7dacd2cd66e79dafc20033664c4f6265db55ff7a2db0e4d41bd29cfaeefbe587c585d37f33e3f756b021f0e6e2d1d5a0f6f30192cc9f0d050 0 28 0x5c0140a550010012401409800040051c16801d70190016d294019500f0169c0000bc24a4015bc058005000301ff4058009b4a300be528802f14a100a5c00408290420021c00400424a00055c5dc1817176060e806018200ad0609c17c182705e060181f41819036060 1 8229 ∧
    K [295,327,279,23,433,29,570] (177 :: 81 :: 325 :: 14 :: 12 :: 546 :: X1) 7 8 0x1c39942bc099141c3a70f057bf5e1ce0704888877e7c79cbefcf8f5e123a62e041019a3cd012e7c7b922f4c9c1ee58a8fc48588ffbe8ed1a3c9170e8c7a7043c387190c3b92a7c2970e3cd1504fc4973e1c3ea0e1c1375c0e53b1e4c101427db8424b538f7219b9c124cb8f5edcbb16ffc5df5e881872e263991eb4b82c21c78a1e844950204919125c38f083c49102dc919163cb9714577270e9c3841e4429c3a3cb0c 0 14 0x240140167012002400100040003001d412001f50d7007d42b801f510a007e806001e00ad0079c17c01e705e007181f401d9036007 1 0x8001 ∧
    K [253,327,279,23,433,29,570] (295 :: 81 :: 325 :: 14 :: 12 :: 546 :: X1) 144 145 0x1cbc8baf40214b7598bc33bb044eca952926c39d8b1387bc0249ac84601713fee695d2797dee7e4a79f04514c86bd8a35baef88ba1685826613a99fea7e0ccc9814dd2f71399e222503345216dbd05afe37c5b6d3207966a5cac804607bba6830aa726bb382720beec935c5e19f57499e007b3a9042f406c3b78c4cd9eee7c7e9a4af63edcb11ac4c7bb0276da4b55ffb3f2874425c48fc03cb2b5e18921b4f643e4d55b841c9d5185531ba0878327fb40d07318d4698fcac580015b0a295120d2a5cb95d99b643fe3023678055fc0ab93922a56d45f8908269fa9665706eab47bf3c6ae2421a5849de5e500ba8f63b87ccb681e09a92b65fbfd043b8c776777722d92233ea9740d2bd04bf0b2e58276522bdcc563ccac890293865eb726c836bccc0acdeb523a6c2806bef1 0 32 0x9c0000c8700100d5c0040a27076032000100c900040285c01405670120125d2dc24174b6090bd2d424354b4090d412024350d7090d42b8243510a090bd2cc24354b2090bd2c424354b0090d52bc242f4ae090d52b4242f4ac090d442424354ab090d52a824354a9090d52a0241d4a70905c5e024354a6090 3 0xad0220ac02c0ab020 ∧
    K [327,279,23,433,29,570] (253 :: 295 :: 81 :: 325 :: 14 :: 12 :: 546 :: X1) 16 17 0x5c203e53b81f956ab9d6c532f9ce93322e7f183982e6dd2a0926cad0772f19fe0a26568afdfa4b1939634a091ac54f035691c01feb2c385845aad4ca8d3948baa06caf615b8d90097e34bd0754a7afacec50e8f00552e9e5605fd589a8bd297dbd07eac7d88b2bd296738627b5477e410a0648b272e07bb0df56df5c1c64e4180d4418b0209962d08104cb5fe6d38049a1ed589a9cf0ab1c4c7c6d43ef1574a84b74efbc84a20cf6c456de62739d1cd2e31b2af786a9216c4c9d13c053cfbae3ec6dbb55e45fb2a71 1 13 0x4002741f801ce004003bc008005500f0049c04800d5078001d412004350d7010d42b8043510a010d45cc0435109010 2 0x46005002005) ∧
  (K [315,295,279,23,433,29,570] (327 :: 325 :: 14 :: 12 :: 546 :: X1) 28 29 0xe310517721b84ff61c560fc3f3c1a13c9e5483102718e951b454ac906da2bedab55d91a6f86e8d1fc0dcafdaff63be49204b3549d2cc4124840ae0f519e9af467ac9a018257a6f336558a6ea6eda42b9075850794cadc411caba3384a6e9e96e1a4a3dc3d26f272d2f04cdb354ec1f16910730f62c33906bb7fc3874610746b90eba3efe1321c2424aaf2a5c3010432fe509b58c2c47f356a6ad2498b04139ee901282ba3e7e1dd23a4de51afa943d0b30a45f4f0d4697a6a8377d92551290e32681f58fcb78b9121d110c97afec83847f88b4 1 22 0xa410801bd0160065c00401120040022401404110f5002640140497005004242bc01270120085c42c07354bc01c5d2ec07124ba01cd52e407354b801ce806007200ad01c9c17c072705e01c181f4071903601c 2 0xaf0100ae002 ∧
    K [295,279,23,433,29,570] (315 :: 327 :: 325 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x9862029839c5bde469a365222e61077d9d4fcb32621e7d04a1af48ecb5beecf04e4341871f97d1985662409fee273d968eb03c5f1379d3bb26e45af6afb11593652cedee6cff32f9105ea35dd64567969e3ce1b0c22acdbc551b227c7c5901468d7bb991f9ed28bc564bf4448bcd33a03cbb472e22961435791abc8d1a4199cdcc61a5f1485ecb07e11330e07891979b4ad5f4ce53b6351448de2e630e776c28a53d5fe0ce2642613bbc0746fe16c89fd313e3e6faedc83b3b2c3863bd76e26f823b387ee4830cca1364f9a53356bf93150aae4f8fbfa6bcddaee2d571b72d689c0c55ba809bbdf88d674f7edbe39a83fd4c13d2c2ecb834a6e6d5d1c593f65da05057ed144ae2b8029d309e26a2c5812a58a9051723c797b69237ee3cd14d4697ce27fe546c09b0dd2f17c22d4d1c3be2680735fe374ca420bee5bae59abbf4a 2 19 0x29042098340cc302f016098f405856311790b07401c04090051f85c03c08190052005c01444090af0989c0480a1710b3e8e8060fa200ad3e89c17cfa2705e3e8181f4fa190363e8 2 0xb01f0010008 ∧
    K [297,279,23,433,29,570] (295 :: 327 :: 325 :: 14 :: 12 :: 546 :: X1) 48 49 0x75ef00ed71cea444a171cda7e51161148d26a1f33fe9b3744980f5dc688b2d23800316fffd99c752d97b93cd61c7c3613bbabaa692e32600e17ef5ed7a9a157257584e8d2494ff11d42d2dba298e57d93c32cb6107d14b07034d326e7ab837b60f623df7ce249640e3e5cca1c68321a42472b54596adf8f4ea54026536a203a3a074036efe50ae0c74c2c98a621a061c9e7ce018f169a135ca70d319e5001a583bd712b20fe91200ee22153c37ad75fadffa02ad11bc20ec5594895889983d9ed13cb9f5923da37ed413ad31d726530c4075b73e4c0d310e180f8409550a0b5a24e72a0a4611bdf2ca8a011be367b0458afd71ff4d1079c0f2682 0 10 0x5c01401ce003003cc00000e70120011c004019700f0088405802e707600b2c01400d74bd030 5 0x1900d0040090b20040b1001047008 ∧
    K [279,23,433,29,570] (297 :: 295 :: 327 :: 325 :: 14 :: 12 :: 546 :: X1) 15 16 0xf532b5f1c4f0f0f5fef125f1f4f370f02235f7f50ff7fbf05641f422fa13f34032f72540211fa30f0f2110f4a728b87133f062ca2513c3f2e1e0f0f0401132e2f2259810e198c611f5a212f5a132f8cbf0f01124f2d210a820d14031312052f1402058f6f016110fe6f364b14215f213f2f0521d241114f25038e6f6f2faf331f8f04bd1f27021fa4388f321f4a52050f071d23221f381f1f252d396c4f0f010e2f0f2f2f110b47021f2f 2 3 0x170050039c048005d007007 3 0x40050b40010b3001 ∧
    K [20,165,23,433,29,570] (279 :: 325 :: 14 :: 12 :: 546 :: X1) 180 181 0x2cf7738e8006009a42da106c7f526f7c8c8e0bf4fae4895b6c2f780054f1121e88e33dbf617c6fc7f48cdba9278ef3739f7b835bc932508f1ecb1dcfabb7ea170c23138cbc6413dde7360cd52eb68847bc6b9250bded37d47163800283a8a909999a13b76112c2b8f5e441e94b6560d84ae7db0709d7fea4413c898cc0fa081d889e7351cc9a1e0c0f564b12f8ac0c154ffefbd49971be2e1aacd865ae9fc613274315460c63590f6774a9e46b97ad72aa656a13149d6e7356c433ac29ae940ca2cdec6d621f5893c85afba9ce6bc29c1da1e611ca19218214f2ccba4badc68f5a0cc14c4fffe2c3d3157852881ac84480c82bb5e8a073a9ccac19957181b8fbfce25b2f8874beb4ffe2a2eac297394b15f7bb4ef6cc1654187cd4b56d9c9fbe8746d643a29f82d7c031d180978f10d6ec04391d6 0 37 0x2500000c6c1881e8e00302d500681e94060021400100b710020342c5f80b4700f00cd45f42d140e60b4513442d3517c0b4513402d144cf0b4513382d144cd0b4513302d144cb0b4513282d144c90b4513202d144c70b4513182d144c50b4d43242d144c40b4d530c2d1417b0b4513082d1417a0b4513042d1413f0b4503602d144c00b4512fc2d144be0b4 6 0xb702e0b600e0b504100802201300e02800c ∧
    K [65,449,267,165,23,433,29,570] (20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 48 49 0x10729165d6a5190767674adca861939e6c212236fe93d92c26ae72700db3fd4b123168101b2ba4e88ef6ccc7a1b92f06fca71adfacb4cf2e395a8e9cefa68086ebba3aa4ad6bd5b29a21f0a5b8020e877a687cdd09d0722611b1ffea3d9fca0c061d08153338ec1dcbdb34f1666b41c41a64aeaa9b7737b82bbbf7eec0510f181c21f50285c42010d9627591d77cb3ddc005c540febac9e63003c0fa9e95c719bb9dc62ab3860b448e96c080ba74438b6f0f151a83434305f8d8f43f20d5c9afd06ef2a853111ff53bbe6f7b067b73b970030a796fe779133f9b823c6edbd777a022ec416463b66193 1 23 0x250b00184818004c700101a741f801d307f0183c0f40c0f0440303c10c0c0f0540303c14c0c0f0520303c18c0c0f03c0305d3680c1717f0305d3640c174d80305d35c0c174d6030153540c054d40301534c0c054d2030 3 0x401804801b029001 ∧
    K [293,449,267,165,23,433,29,570] (65 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x1825eaa791857f0d4cc0b88a52a8f407f5c508b16546b2e5baa3474fa76889fe6fa404e257829ed6056942b9105ecc82c8e61896029d62684df96f090f04ae3e3b4796ec47f3d4982c7a7366b60efbf3f9a8daf452c3e09d3e5f967ff87c3aa3d871082620de74fd3c99de1dab61aeffe6953f42c33989e65548035388434214e3db0a11da564c3dbd5c29ee0254f058e576e4a230dd00e464abc29ea42f5c103f4275d556a8efdedc447e10a329f2a5417331a376bbbbf5061c908a757a5ea916a9804f142a71d4c7798bc37690f54eb0fe5c4f8795c812960c89cc5d8ec014b38ff0e1ed209b734d55aef8fc733358063eaccc734e31ee784ebf19fb2614310ea8ab4ed78e8cb693a180a9fbf70cb01db21a23b856dafef6de155e480c792010653b1e91ee6023981fc60e00edd830b1c425759e969c9f15c72d59d34c666297d934ea1989cfab6abb6f7cb9e3bcf566e1f03bf1701f9d5e817bb97c0090ade4620e9d1d41ed69a67ab10f21f05c1f59ed8ead8570a8d6ba18df54fc410b41e05aab68f1543d73a5655a74 1 26 0xd400000a50b02d69c00003000030146c188020e0030ca1c004c4120d30043c600429d07e02cc4008008e004008bc00800b50120061403c341307f0043c0f4fa0f0443e83c10cfa0f0543e83c14cfa0f0523e83c18cfa0f03c3e85d370fa2f4db3e8 10 0x1302e0bc0f00481e80bb1160ba08600f0520b900a00721a0b8006003006 ∧
    K [159,449,267,165,23,433,29,570] (293 :: 65 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 360 361 0xa9291095af1ff5c0246b134d684d06c5073f5d972201cde6d93839f2b7a03485dc208af78285e6763a9005175a8c8fb9bcb2fb2c972854cb7ff7ce65b711a7aa2dceae69d91de972299a5baa0c3b085619b2f3777d3cc08f3e1b8dffcaf3b226ab0718e9c43898aa9a00a062292686998c545c463194fcd5edf6d74198e3d0c8620f4661de98a748807be5bcc225f67ace2b96b9d259f29d39163d394712b0aa71c0b5871f02e94d63256ec5db73a23fe7b3bd2c8d3e9036d2000c88b0f6eaa0ce21c80dcc4b65692f76f0a24e1ddde36c02966d7d92a4038188ea0c7fc2cb9bd714156b7018c1358ddb1a22e7a004e4151d14e25ce69d0a14d068a29f9194be743ce7ca8daad1ca848e129349fac89bd1ab331c4251ee4683e1af89d478ebee2c1159949373ae4a0d204550f9f580d0ee80d2b911ba443eec007678162f7c26671138a9f60169bfa5da0695c85a0d033e4966b6 2 17 0x2700002314004073100201b3415406d74df03b1c06409d307f00b3c0f45a0f0441683c10c5a0f0541683c14c5a0f0521683c18c5a0f03c1685d3785a174dd168 7 0xc00180bf0940be01800701800f02c0bd01c013011 ∧
    K [449,267,165,23,433,29,570] (159 :: 293 :: 65 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 240 241 0x11cc34a1136d576889e2d24907dcd67ae9b9131606ff4ca2f8fc17290cf2b705df44d97c23c03b040206813dbece961ed8d4133c1e930b5392e184ca6f20a82ef8f55b71de0ed385804fcd2f55f338f8cac0026dfa0c520ced8621b312ace760565740c783ae19b45a54c044d4af48f6452903c8dd202e03b2d892820c4a49b7265fde3812663a1fd1ad1eabb5da01ff97ba33b25cecb0a5fea3c69cf085fbe4588ca11647ec1f748b92125f903f0b6f968baf1f357cd1f6a9246fed4e8f11d8cd0b06b147afb9b672f8c990d5c41080d90f4b1764fb4fec266f5b3ae3b112b5d1e76896c5356eaf05e802332c1290b61573e02e5726ffd3adf35c1ab51587d05e68def1401249c3e12cb9c0f35340ed53bcd4cfca0989ca201ab1e5e323c85c3adf19e8166f9983d827c419cf49c2026c2b613e4d7bea081 2 13 0x250b00cd9c00013570010153c6000a4f03c0f03c0f43c1717f0f03c1103c0f0430f03c1503c0f0530f03c1483c0f0630f0 7 0xc301e0c20150070620020330080330c1033013005 ∧
    K [277,267,165,23,433,29,570] (449 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 360 361 0x5802ebb7735aa46276782c7d91fea5e691f5584f35eee0c8475992042b14872bf21ded22763bd6f0938b013c406de8c53f0c85b335236331c8b46a764f57fa19495d410a6bcbe88bf72c65a8b12f68ba2744fbbe7d794d1a4bacdc15673ccd4b5a0900bb39bb047902e98e036363610e2c055a2b1220e916f42aa32a813600bef7cb8b5e3cab32690900bbfe11495bbeec60e761f8e669bb3d1cc16cebbb9cdc451dd91ee8ad2f21fc2634abe77b784d8635be5190bce72cfd9bfaa458a27b36475a17628875b5789a5da9ae17381f93fe89465fbafa00d242636f6630b6a942af1b0e0d3f4283fcf2595de925591c1f1cd7b19b61f29c71ebf0a77d645860171008814f41f6e128cfa4af689c6959c974904b0339ba2e2d4e7e41d12d04efac429f57ff9afef93b70b2e8c55678e62eb77c7806a98d15fe7d332e382c1e68949a53aebbf99daf226f34534029756d56bd039c45e3cda893104f1b84e4963f5a81603313b1f7ec90addca8124afcffdb 0 29 0x350000109c00006af01602e9400004000030043800c071500101e74008042100201c5c2580500004001dc04823ef002008d40481e0900b010a40041b5307f01c3c0f45a0f0441683c10c5a0f0541683c14c5a0f0521683c18c5a0f03c1685c6045a350cd168743305a1d0b1168 4 0x40200c501204901a0c4001 ∧
    K [161,267,165,23,433,29,570] (277 :: 449 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0x86a02aee4f4df6e076251562a5f756b79c59e4c50d125c8ddb1590c9a0f0ed850e87b3181b9c13a0211f9f4a6b34624f132d15d2cb14b145489c2a8908d9707184c74dc56860b7b1a8b17478f8820d0aecaf8d5c97f3cf402111ae2a2da1e7060978164a1765804b36d179b3ce94135d7d178a95d24ad425926c25408ece5e794c020f2e7b1031775da219e9ab8ca21d7a0096afcc5fa51adae2fd7edfbdc97034da6a610e5585c86ab5235291c98f2a73558d66c8b46a65f6f798801e22553562e1d020dba51dd22dddfff36c0563ccb5f9fd4e1dbc0d789721f154a1ab81abc161a882f082c90a4397acf8cc51399940df3f29df989e5405dd45c880c6704351a1a14196a35f13426ce59c4f54d1d2814ac7cb471ea59f6da42a854d1346284d465522068f361101fd6c9e4e3efc6ecb57c24e395555a6119a59aa2b0892c2bd1dabc92941461245e0e11e1be90900c288459cd107e4cab1489e035afabd905f14dfb1 2 24 0x9c0040ff500003f9c0002d73000010940000fc700b0083800c0dc700103f740080ff70120371c03c0bd90b203f3c0f4780b4e21e03c110780f0431e02d384780f0541e03c14c780f0521e03c18c780f03c1e02d38078170d91e0 3 0x404f0070b500203f ∧
    K [267,165,23,433,29,570] (161 :: 277 :: 449 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 120 121 0x41896c7dba5e6d6fef1fc41c0699d7276e75b8975f6b210604df086f77b2844f680a69acafbab7a79c218581469b0dc0eb8a0ec9a5af5595b6b106ba526f18e94707614683cb7f30135182caf95e3ab8203a9f3957354fd08709f2a716013798dc4f95ff295d4a95b1529fc70c1748048135a09c027118d3cc1af86aca42ce53703956702a944141c12c2ebf94b200c8d2411c70cbdef85f89261356437699e71127dc734bf9ddc3568caa4d254f6c00bee3668f442f0b47b4cd165921017d447ddea4d66ad974985f1305a49a064d78ec3488caad98b6d8ca1ff27ecf26d9ae1d41a075eb410f5759ea563a70130328ce6a6495db8ff15c22443e80a0f1072dea459660516 0 14 0x9c0040447001002c000c00b701200284104044f03c0783c0f41e0f0440783c10c1e0f0540783c14c1e0f0520783c18c1e17181078 4 0x190040070020030060c6008) ∧
  (K [295,173,165,23,433,29,570] (267 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 40 41 0x1b218f7fa15f079afdde2dff4f6f98d2310d75a312ef22ef25edb3e9bce8b8dd85b51c4057146acdf215883a6bda1b8ab2e55e9ce1b923534242b8f243af48d2e32734e96d279a442533a9f3c22d8161a2eba7922583444f287f8f06bd3882fe5c5481958432bb6e69aafd2b4c23a3bee8fcdda380763d5185fcadceac946073661efc94fdcb2d8f8c6cf880e83b279ced1b024c3e7204bcbfebafcbc80be9e5c2fae06d2d349348f58358f0e36ed41296ce1a1b580d0c20668edb3f88745381a6542491cefa683ab7928ffafffeff57c3fb03ce07064bfc592348a72bc700d96e12dd6907f1718 1 21 0x2f0160123800c009d0550025c06400590050141c03c005300f0025c42c0a171830285c16c0a170960285c2c80a124e30285c6080a170da028e80600a200ad0289c17c0a2705e028181f40a19036028 0 0 ∧
    K [173,165,23,433,29,570] (295 :: 267 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 84 85 0x1fe2899f56e6f2b7aca95c4dc2a777186d8ada3d0364620ac1ec1b34d7c8b2d9f38e61b68efc3e5060686544b40e795258715dfb58347bd806af4e82a8824900a59f94bf976c7b15208f10879dc9532d129124d16cd802532b32ba71c5efb3fea97542b9297d7f4e8f09b5f8ed701f85de7884726ecc6036479216a40622e3390b509b129c044cfaf5a90c6ebd12a841c2a7b51fe7aac453dd137fc808df14cd36c339db0acbda5da2bb1c8f0bc07fb046a5a803b476ee6681db813afbce88238fe65e960031596f3866dcb5d01f9ce4bc5e7f15759e308dca09de204aef07d37a74a2bcb2c1767af096522629955004ccb14b97253cb0c4ee90a98517a01b3e82fe8bf71ac6f5c0d80fd85058b35b7e04f496ef475186f6a0cbd9009a8f8f21e4b684 2 16 0x742000fe70000027415400af04902e9400000a9001002dc00000b100200284058008e00400b5c25815170b20545c60815170da0545c60c151705b054 3 0x300302a002047005 ∧
    K [281,165,23,433,29,570] (173 :: 267 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 8 9 0x4d775e102e548f978565cdd06743c42917dba571db26ffcc6ffe0c4dfbe5426c8b8d3dee7249d3c9746885b9161b57f9c00429d27f9570c45905660b814462863f3c4d7662b02bec462d9f649846e1a52b70f0e955dc666cab1abd669aef41af9f1b26412312c46eb573b1cf2fcb0b611ff0b4f22282c7334575eed23cbcd534cd643883579f3a0405bd96e156a475f599024be 0 3 0x20030015c03c0089019001 2 0x4a0030c7003 ∧
    K [165,23,433,29,570] (281 :: 173 :: 267 :: 20 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 23 24 0x22d68d3cb583f99957a0fa9eb0ead2342c4efa23d40f14cb3d93c4e3886ca8591a3fa17efce3e8612afbc9c11bc8fa8e958c1c4f5997a1b3135abc2566d09f45ab18cc9cb13aeb3fac69daefe67ee51280a5faae48baa8a8f334d8369e9406da5e7cc08d473cb1e4b50c90c149e8747ed95d4eb07053593ffb8b61d74d55bacbd2a1e7ef919e922c29ebaa1fc98fdd0efb12e7c5986a89bdd42354d0f6ea277d0e615d0455d1a8077b051ef352a463de62e43af48ee04b9a55bbdda2af866c07a24747de86fe61d8f070b8c5e246513e81a9 2 0 0 1 0x8005 ∧
    K [327,81,23,433,29,570] (165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 360 361 0x1ded4fa67c6d4e985520092722ad515042f7dfdac3c5a1d6142827060ea8cf1d2c943ac353055603711bb8b3091d33a14de96e04913e34ce85e25411fc32bb441e2472f4baaf712937517d071e9d76ddbf1cd65037e2ea5b9d6b90c5e22de939edca9c181a4b00fb32869b696459202dd2a89d1873b13b62d4700f3db7d2817418e370dae91ff3d9257f286adad1dd6acf259f2d615c1fc44a6d1b24b9ca803fdf0447aef83e7416833765d8c9db50f8818beca137e901db3b11c62451866ddc25bd2bb37573d747a257cc4b818652e4d0200249aa107bf829e1acc1fc09eaa4b6958e06caa0c96561767d279c4551f4d27259117a10469689ee01d8fe48ec8298cb34270683f361313d38234bb19c382c91a798d2d888dc8a4e825f11cff15590b0a71152bb7b20718c12475c8bbf99e2725509005dbd1033d8813c8f3ddd1e5d4dde5e9ca46e71570c64d2647f4b367082c56da2cb5f1b991530a6639d83e67947fc7 2 12 0xd4000020e00310ce4168060b00001894000063700002e842cc02171721685d3945a12175168d45d05a174e4168 12 0x40890cc0420cb0960ca05702b05c0c90960070180c805c0450a404c05101402404b008 ∧
    K [586,81,23,433,29,570] (327 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0x121dbd1d04a09fc1ab1bda5688727ae29544e6f18501472fe8144278188e9d099003dd354544574ba78d513bbfd5029f3a707150a7144643f0823b68bebe9a8e45f615428d0481702e1d270d2100d05d5eb657676571e820f11b95acc7496c620b5f759d9da3b57ffaac33915777a94c30958f5e5e62ed736e4af728253619d5015fd98a204354f7b2971ac4a55863b8ca587132f1ad08b72db2c8d0b7fc72917cb120c4ee43083b7a84438988e0753aea848f6d57a7b353fe3696c6e89e3b6a2a16f5db06ae4539850b323e5e17bcaf1431c6c79b3ec741281c01987c21a572b1587bd0e21e95f696afd18ebada11506c7d7828339fe2a1a8e20917206c039de7a186ecc5c45af9fdeb9ea5b3297de45e3ce9699ea06f0e953f36fb205bbe825e04799b7c7e9e0222c6334b6029ae21ab915bed5051d3a8ec5c0f4e055665ee0fb7f 1 13 0x10550993800c144f002051a404803370000f05d3b4782f4ec1e0bd3ac78174ea1e0bd3a4782f4e81e05d39c78174e61e0 7 0xcf0510ce1c80cd00c02b09f02900c01305d028039 ∧
    K [81,23,433,29,570] (586 :: 327 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 96 97 0xbc68c5aa86c704ae3831a6b2e5549b2d05100bef00d0462a8b58db6b36cb31369650bac3b91993f4e026b599fdd868022795e5952f1f93f64f6e7f855c010c8588df0aa9d7b2a09755266d82124acfdd483a0133e3ba1122baa8c64ab864820aa8dac90e3f49500c3653f117a9345c105433aa96c3958d3ab23d7dd6f680c60a13d03a72146846afb71a25b474348e5ec05f1c99fa1ca955068e660b07680bca03bc81a226b19dfed6943f7bd165625c4dc199ee1e4ffa210219612ed3404e8532dd4bd22f58c7ef41e8c75ec923eddab811adbe7165bc872ecef6550e092d640e37b70387189c56bc755979ab0045e7b8759c979130da3c8022329478caf1269d1fc1877baacc33bcaf7a4af 0 8 0xbc05800a50000026c18813ce0030027401c01e20030021001c02e104100f 4 0x404d02b00f0d000201400f ∧
    K [244,151,23,433,29,570] (81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0xe99fe8be818aaf6b498ad73b404693d36291ffc3181ee6085642866f7420e28a77df55672ec1f5e50766033a513c7a2cf59ede1f87d2dfa33dc3f5ee6b4e79e772d72f1432a1834a3884f66f67738a7fee05b56ac4b5687358e74cdf90c81936550b62d5f83973e2aec452d8249f2083cb814283c99d3760682e14f20eb55b5c761d16824048e78b3ac3606bb650a1110f0ec6a5cf03863a57da9e214c818505435191e47b3918aa75dc9de8eacebb541ff4c367cf0beed46ab405d1d697cad44e0a6bf40892a2b038516f60007c269f93cbd38461eaf1c49a863cd2f8e930a1720065494343196335cf25348afac4c6be3bbb866c61b43a9f8190b9da292fd0d1808898741a0c03cc92ae904cf99e2bb57279e8db05eac047713feb040dbb83af65779df2a618711e79481eaf3903c4a6ff7cba254944f1ff12e93641594c931ef237c2265ebd3f0f6e55ea026610acebff7ab74ae9ed5927e63d3379b9b9f18acc8b027bf207d599ac8bcc934667a10ffc49b8210c0f20f953105dcac5447560 0 34 0x8c05c011406a0089c0001d8f033028f13e00a5b00000418610011500102d1836c0e290120291827c42550780045c204782002a1e0040d478010301e00426078010091e05d3dc782f4f61e00405478174f51e05d3d078174f31e004070781d4f21e05d3c478174f01e05c25c78174ef1e004074781d4ee1e074080782f0491e0 2 0x31370d1097 ∧
    K [545,267,327,151,23,433,29,570] (244 :: 81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 2000 2001 0x47986066037ac978dfc0a4478fc706c5d04231e308b507fb273cdd0929be2fb76997bff6b5edce621fe4dca10202a852544061d3461f5e9797170ed14ac32431cd6e8636aeed3523b89e8138454779931b630b8198448dd5c0b626b435db07447b5990bde3ecbe35847f41e4d29b6146ead02b1eaf2fc856a21f6da294e04297ec8d39727c73465b5ffa7539a89a39954bdb57e01c814b4f7de1681e82e17ce201ad21ff0f3aaf8792749d22393c8068b9713c4a29aa58c201d8f1c3a9dbf8c57ba97442436aae8924fa773e31afc993fc46220e81f73781c32a9f086ec2990222f47d2d890fd5de727418a45222efc5fe080473240de9e4a107713179619b3afd27425a06bd89cdb420e50ceccbee9f09331a13822b0c187cbaea684cef0c2b26386330dc3baadaa76eb7198e5c0561597f541bf0d0677f3ac1b0e89988775614fe87a832a7c52280696a192972a755852363d4bc73de070ee5bb3ae79ad7c14a316dbda7d7ef415ef94e908be793ba651c16caf19e684c9822c5ed80c50045751beaf9f1fd5b251cd88ce31c1f2c81ef261d07b72c3d1ee4e469ebccf6f2471d76a589dd8fef169ab353d2907ccf5bf54a2d33ee1 0 24 0x5c02c59270002b3cc0007ea50000223800c5c550010225c258044b000022a402c04570190203801021c9019002bc008044700f168a400459390011885c43df43510e7d0d4435f43510c7d0bc125f4170817d004261f4010097d0 1 0x30a9 ∧
    K [177,267,327,151,23,433,29,570] (545 :: 244 :: 81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 30 31 0x2280613f4dabde08c2c45079ff4e1de7180481331a3de05f02299ee9ebd5b8cb4c9851faf85830c1ac45d5f019069a998bd3d283e185ea2165139fb625d761707b0bc1d3e8894bd573723096b51845eebca2a84943c8945edbf98cdb8fe78012c1bb7dee929844d885427e353f656a9d3d8b2bac32d2f62327be6de0e26d978738d973c4fa19784c25d85db14407524e4ec8cd26ed307dc9a2bf0af25639590738ba726d71647438c46b766fdaebbc1e0770194a3a486859d7974991fa759e8f34868fc1ee5be003cbe6772dc5deb327cc34e745ed93dada16321a8d6ba991bb3be563f635646ffb7b3f29332a0600a6d 5 32 0x540140067000012cc000012f016007a061401010b3002bc00801390010075d408079750101e5c5dc07af50001e5d3fc07974fe01e5d3f4079717601e5c25c07974fc01e5d3ec079d02001e5d3e807974f901ebc124079708101e800a8078103501e040c0078109801e04024078101501e04070078101d01e 1 8204 ∧
    K [267,327,151,23,433,29,570] (177 :: 545 :: 244 :: 81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 25 26 0x7e421c21404cabd0904aa8ff6b576cd8672d8fe8e41cfe3ab1aba224a59dd979255c261360ed30b4d85699f2fee8389e33545c2ca34367ee2fc37b4cbb4d03475f3885794be2e2ecd5611d2352714223f3eeb3bf9525861762be5fc820538ec6e513b4748be77e678c6764bc5b209ac3c2e4547cad63ee87cfea33cbb4782bac4e3fb4c2d57b4900d6e9836586895ead43664547b34b0422b46515ed9231955ea009c7342e91022bac80e77a050824022733b5a429c7bc26d8fe7d8cbe478d1ed74d2e201781325871f99a9f1bae0e153407c13f8aeece048fea8218df78beb5c20663d33bb62c337c 3 20 0xcc00000e8185002042cc01230000025c204066002a019040d4064103001904260064100901904054064101c0195c25c064101d01974080065710f019d4438067510d019d4430066f049019 0 0 ∧
    K [327,151,23,433,29,570] (267 :: 244 :: 81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 144 145 0x98ea8d1ecc114b5ab83a4f3a7c560eec31fdd834215449aae11aa68ab7b48b032f7de64db87d9983aef05dc58de7eca3cceed1c281cdbf2fcf40700f191ffd53f94c9ea8b418b98367846fd526ef5f66fef4243b09d9a3eab07d2978eb8340d5035803ec28f696623c347d29c8add7c435a281399261d67929dcf5e8886d943f7895521f7c3a8eb1cb5597927a263a84200dcbcf90ead6a30501211ad8b93f532a94cd54ee1cff06dcb2917f03dbf2e9c4ce5bac267192d37824284fa157816a7d65f50878d64450a307c929561495004a1045c3cf51fb4621aa1d629e46b9b7a206206b8054dac485c7dc653704c9ef8240144c93de62faf3208a2a787b56a0f9427d37e6cfb0d3e0d1fcdfc11ff320ce51672b8b0af3e527582417455ada87efda11884e01 5 21 0x2700001ccc0000ece00301b54004072901200a5c204242002a090040d4240103009004260240100909004054240101c0905c25c240101d09074080241710f090d4438243510d090d4430242f049090 1 8220) ∧
  (K [277,151,23,433,29,570] (327 :: 244 :: 81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 25 26 0x1144d01436a4f2cbe12882270d471df1a8eb9b1ea10354d182dc85c2ac3eff9a02e5244675a3542d447add501eb340cd90748b0ff8090e6370915ec20665d81907087af097be1f688f8cdba4ece367e847a8e755e5ea426c239a620a252aacbbf4d3cd40e9b9533344a722efe8be1ac5505de3bab5b635ba21879f2df422207fd53527d2ea54cb8f4f1672dce74c9ec7ded9110748c68a0cba7ee7d28ee5050e4e5d80e37df2b115fd25f16186a1742346e03327ea5dfe280b0b8d9809f7b7c581a45cd21e74800c7d3e6fa7 5 16 0xcc000008e0030025400404ce0040022406400840070085c20406410150190459c064101c0195c25c06750cd01904074065d02001974330066f049019 0 0 ∧
    K [151,23,433,29,570] (277 :: 327 :: 244 :: 81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 6 7 0x17c7abb4a25027d76b883a1d1c1fb503897dcf846a50f02dc06c90e120ebe342985620f7e24346933bff38235a1d928c74952499a3a126890e9df88882c46e76ab2a41efc4206b4a143904689a58d35bf44abb70322e96ec71c96fa361e66a1cdc879d28ea9baecdbd088f4541ab0a69e286422f0e3ab5705463a65361 0 13 0x290120015c25c019d020006bc1240197081006800a80181035006040c0018109800604024018101500604070018101d006 1 0x3006 ∧
    K [277,23,433,29,570] (151 :: 81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0xf6bdb8f874ef9c1c1d18fb786a0be66d67647202eaaa75c89978f6075cad9578b93787ceced2dc7223287609e913fec34778849ffed1904cd19f12ca6abc7e579267538fa6df73e6c4ad8e85a592596c05d1e5ea68e704ef6b6a4e6020e53e2432e38c259824b62eb0e408ee322f7752219aab19ca937b75880ec226490750b2a73a7e2173946f6ffafd84bccb23a80cf883b90f731c1e8fa20c653256c9ed0bf9aeabdfd212897b3dae91901a551fbc0584957127a71321b49c37334d15ba4e71fa0a74a50f5b19baf7d0c94e6cf9e88510df0860baecf513d1fd875dd712106c818b646367bd8d49098aed4d69df27cc84dc2f521acb1950447ba9cffa3a6cbe0ba4e50dd3ccd33e27939a4a83e55044450eda778b0472c8cc3972b59313732055a351147401b9711e08a3d938d155d7589ed45f42fc02242afbab4dd5bd14a311c0aa6b5a3c16f65f930d59349f3f4a893021ff8604a1d4679fa7dedfc1c9dea505e24c4a79bb5c69a6cf9434cffe46c7bfbeaf17bb2c74f6d3d866f 2 15 0x3502c0099c0001425000002042cc00950011a76400004e10020102c000050e004010102ac041702c009a400400b50cd1e074330781d0b11e0 5 0xd300200407b04907200201b0d2011 ∧
    K [157,23,433,29,570] (277 :: 151 :: 81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 144 145 0x762b6b6198f26cd8fceba38e408602df6db8d1a14fbef4ed4ea318744bc4b67abb4705ff1f1abe341f239ef7abc72917ad9d98a350187c25168a9f427d284c46ad461e9b825564c232676ce196b177fb145547c50d4a751628c8edd688b43c2636e46e6bf901e9de1247b4229d68e5384da6f4f9477d1535a13c97ee262c446be569921460a1f03c339b323634a1473884f756fee7a90e48bb27528f949476d30b721622677342d126948ce085b436569536336762e6cbfed947bf8352705aa3847307e1d56d257faf9c42aebca2d4126022b46744aa72b699074936d9938995b6aa340a66a52035d97a13b3130a5642c75399fcc017d29f183ce8d00b57cbb8f3d2cde5030e38ef83f81d3d22d44148823361c43b849303a68ba7fb3591d05e0e3b588d60413abbeb7c13e14bfa8078cd6b59c05683f43e558 2 19 0x27001004d40b0012900f0109400000590000095c25801000040012c000014f0020025c000006900b0045c5e00157019001bc008011200700f74200241d05109074158241d110090 3 0x400500700f003083 ∧
    K [23,433,29,570] (157 :: 277 :: 151 :: 81 :: 165 :: 279 :: 325 :: 14 :: 12 :: 546 :: X1) 30 31 0x6906c3b6969afbd8721b39c0669c1c324339cc98191ffe8155c90f2c10a37c9734f5a4ed37f59d2b20b0b4d979184862628838ae487ecd51e7bc273fc7bdc105eeb820648cb16ecdfa23f933f7ca40cc4fb2f82116b197b7cf74a08511ef78c186d2a7fee7a35fe055d946c3f2c71501875c1c7ac4dabd511e426f3d25d6ef37acba3de2c66b5497b4996e42f8b2b445cf61cbc26138ae18c255f39dd812585bb61f6ba86a6b99c495b9d59750304593e69d246eb30b985663c56d845855c265b29456e297bbe96f64 0 2 0x6c18803e7503002 2 0x301001400f ∧
    K [127,173,678,433,29,570] (23 :: 325 :: 14 :: 12 :: 546 :: X1) 30 31 0x1eafe09b08ecd537f790c49e3383e3c4165c6e61807cbf9907e6290d77a87296c4350dc87934c39b03f787ae7f4c9715e91a23a137792923bf994afbd55a23845612f7ac961c0ff0e926188627e1b80b7b86e882ff3b25b449cc411e340d16faa1a2894909fb70c62c19bc5fd0a019d0b8c55528e874df799efde1271ad80e4d008db786c3064f94b5dc79c25fbc862e0d07fbf3d376ed9aabe3154db2a4c28b39c3729959d958d425e60cd786ff42b30face7a3c59b8b4398a43cc8e8ada7752e0de0f65acc94f8a517b3a4e0f7f5801c5e402c7b9a4f91785e4a4aaefd4dd2dfca10e5610448879976bf76c6f20655a489c43401 2 11 0x2904200c6c0cc028e0030101c004013c18700a0001001900040066401400bc50500a81410079d18601e 1 0xd4008 ∧
    K [108,295,173,678,433,29,570] (127 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 360 361 0x407502022e023c57d307a1e7b78b39488db966a1a1a68267926475c040af7d7b52eeaf78878e54260b7fb4379ddd7348f228ce8f48b1380aa069558e2c51d0322774bd7a357573d2dd4207506cb3f2b228c116c306c9af4d222426b60e61f327e8171f6b75caf4fc0785a4d76dd999eea04658ca74c1536d75df2ec97b83a2f6b69b291d561b8390a86f0e1abf70fcf815f8c7a9fab32957566031dd795522c613b5a14f787d8b313ae116d3e07c815c08ce4ec197e5266574aa998e1e817e82bbaf79d8940f57f31d1075156270fa8e2edc984ebb1dbc7f5bc02f74c718d1cbe71f940e57ae9618ca35d671a36f587620e04d74cf1f8116ee8589b8c4d58f835a05f990887edb05f4ca7754ee3fd3a8bb1c175d2138f79548e7aedc9d55cca58c5b424cd63a51ea465d2454b545401d26240d2da248ffe413fcb3348a18a7a13b28adc28d238aed1c326d7b8ab224f5b8b2867657ee91e42ca7413ce446c1f95de4d4edf1e5d2bb7c3c0c72e2059d99e295b4a 0 27 0x290420219c00002a50000057405c015b03300e4000c0c090010233800c099d05507150068118700100508010272c509012000100d270490129d420013950700a64014161500f00e2402c062b001092e80605a200591689c17c5a2b506168181f45a19036168 1 0xd50a9 ∧
    K [295,173,678,433,29,570] (108 :: 127 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 4000 4001 0xf5f1456cc4bb48e3fd7494ce131259584dfd8f8fcf3100729aeac0852b100d99410fc224d68bdc0906daa32c71677ab4f937c5ffc072fc2a04aff88c90e8464509195ca8f718937cfbc6f0b175a6555ae4e708f6cb7d8842c4001b8d934bffd1cad880f29269fafedc601ad37a553e426ff9db81e441aea0cd75ca0fc842413644d50d50c33901c8c5db4ec1d9623fe8f197661b1f4f77c52b6946e057c7fb1ec1e0e32e79bc42d7779978290a9ad6e54f66c41673d6ea34d7cd25bb48244a15c20e4932c104cb4d568a622e9dbc20b9c90167dc192dc1ae0c77df8fd33e6a008a778dab68b996b8d45a667d3dc3c0cd7b746318449ba9dd21eec10e2144374174c14f3bd48c5c9f8062dbef986fb970f71c2c174c75d884b43b1f0365b8fa56c2ee31d2fb6ef97495ad8fa8a107b653b87a95facab45f7c48b68dd6599b9f292631ead5494eedcb39c44a279896f8fc6f812c25c2f6370a0615ed9aa83fbde7e19f5065b21af31f109d29fe0a77ccdd7ee0f30ae2af5cc239a7debb38c3b10034b720cabb516d38a7f5828075518b5b6b316621cc42047b338652ecfb0998255b0f16820a7b5de0284313264495594fb07e56c711d08e5134dfdcc29442ccd39121c76062f6a3213938db2aa40a1d0d52053ceb515a2fc196190 0 21 0x35000014100fc28a904210f9c00109400034966c0cc14500033d03800d0d470011ea080106b6100205100010684b00008a400107159005301e8063e820059fa09c17fe81650afa0181f7e819036fa0 0 0 ∧
    K [173,678,433,29,570] (295 :: 127 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 144 145 0x3d1edd3a98f216c5e30fec56494b6974062a42d8c7b38976955dd4e26cfa0ed822fa64c270f906703e8b71a057cbabf728606c1249563e73d07aaa2a00919ee1208c89bfc9e287a7435ef6605233b0b0e0cdbce9ae8a0f2dbfa168b9a84c293aa6a1e1c2d4fda05ccb8631556cdf31bccc70381b21738237affc6578932ec67d94421094514bf606eba8f6a972442fe7ee85ab48e2adc3fd43675ec7ab61a849bd850b6cd1339c7ba6cd8a3fa946b2e1581ea3c6b7b8812ea7b7ff403d00cc840c781c6281990f11ff852847a2d17a1a854dd0f932592b74f516abe2edb2b0b3dc717e4417ba5279ec88a255530ce2a129f03dba48aaa0f271badbe71633026e60645abafc32e73360f11c39924823843cd8e710d94f345e636c68c209669fee2a6ba761ca13a107dc4c3fcd058cbaf293897454c798 0 16 0xd400000a70000040000c010700100184008008b0b2001c4008008e004002241680079001007746182427114090801642427113090b44482434111090 4 0x300402a0040d70040d6086 ∧
    K [244,678,433,29,570] (173 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 25 26 0xd779e5a5fe09308b8da8d0948fbe730b5b282c599b2976e2af2084f9c5ba7b3e7f7d44b26ad7f684ff574abc1aed0d81a333ab6da9115a002ba94cd0a5ce679778a48754c337e6b82e0b420870d6850f3e2de40f475a84084e8f2dfb9891be46e0dd9fe4e66ff8d1a51b3775787ffdf8b021e463eb2e234ed2fb1ee488abe0ebcad59e8d5a881023a6b2384f78e7afd11f52d96ad5de9e896c4c628fb129e49d853db20443cb4e734f2f93a161391f66de43ff65b327225613df5b7375f2964c65ac6b81d2959a3a478d2f3a6e0508af762c1eed1a66c4ea5129e15dfdd5c4f966a5f419d2 6 39 0x35000001a410804e7000002f020c005d0dc0011d48000650000024000c008f0330023800c00d60ca001740cc006751f003dc00000c451e0198016406671140199c44c066d112019d0444066751d0199d470066051b0199d46806675190195d46006445170197545806675150199d45006585130199d448066751101911440066750f0199d438066750d019c5430066750b019 3 0xd900704d0030d8003 ∧
    K [678,433,29,570] (244 :: 173 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 240 241 0x1936f9fa81993655dfc6ae55a0d2703de85d2b5aab30b39c0657d47f162adc06ade9071a2782690fd65b64cc56b97e9de41546b37e03265ccc414afcdd43499ed1731c26595539aff46b43204f02ed93d773ffe3189ea3736933401680972336720cca297424a71099344b46e6b85912d2a54ce240da1451fa8270032169cbd71fcc3c0093138b10556f5808dbd9c77025b6d83a6d033c69b18e4a422a352b214482b8f2f3f88f69915a7fa1e928a82988e044e470723a18453a0065b7dc694f0c4fc20189d5dbe2cc50cb4d086f212202adfe236d4d1d626890b552af103498ebf45c22997d9057490e525d41a48ffa82bb946b36235c047e32f33beeaf8ce172636fff400843a1d55428220426913b2feb252f64f0f1991720e5f146ebcc6fd128926e20960bc1a801e0283741dab69516ba76dd1136503bd6414fe000b0bfd0083a5ede3e3c19630e1 0 12 0xd400002270000250800c0d740030086c000021b02c003dc00000e71140f0801643c271130f0b44483c341110f0 1 8212 ∧
    K [253,6,173,433,29,570] (678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 48 49 0x208c144d412f66ca9f4b221999aae97bbd294dc16584b1e1f913540df38c17da38530d8d3372d726386c35e23549344f123d06e5e367b4e27cf0c89b4b48255c87c417fe310d6645ef4f412378a18c711bca30e50e34a94d03314e48efbd9a538632698f21cfe04e42c32345936b3480050913c08137f543a146fe32b1aea215cfe577a8b07f5ca11d88e46e0ce990d68fa251313ad13ba05fc428b4556bccd189a2c257c2cc13e7b620743a108dc23dcfd4e77ad3b0850cbb4e373c2a63f5a5c3cb09b11607399c8cb46e1ed5034cab4c1eafbf589704961318ef8af8665cff0d54e379ad5d8b3348e27935c9063d474d592 2 12 0x3c1f803bc08300ead4940392188006f061c089700100618068029b104018754900c1d523030754880c1d521030 1 0xda022) ∧
  (K [6,173,433,29,570] (253 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 7 8 0x71a5fe850a9c3af241d2ef443d3f52fa3f8a9f9538a0a9fb9a3adf47f91e83971a88b95aabcfe2de3c9170e3407a6e2838f741e3b7145c7aa2ea3d3f6e1c07d1ae879f2a7c1479ea3fd76eaa69fe549ba51ea9faf8e28d0f4e3ca8f3e3cb953a3c5271e357bd0a1cbb7fedc6a70e48fa7547c397 2 2 0x19498007c189001 2 0x26007007007 ∧
    K [214,429,7,173,433,29,570] (6 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 20 21 0x5911a9f7e2f1b83b86a5dc69644a850a5c4984dda7f881296ba4df89f2373c44e21b6370c0d8c65fea99da2029b90234b8a1000d526b3f4ca4b2f01e1894338fc5b2b4b7070f628d3ea6f6de6461d7844e5ebfd4ad0a763bee5eb53711fece7b60112f3a6d5a0b36e26f24f4fcc3efcd6f2a42700ed671b43fc83c8d68f966df1dd6f8736369befd8b04b56b895f2bc0afadc0021738cc64812e084a969d4b340ba3e8d5fefe3f1388dfe9465a921c1dec75877d9911bd7cdcfbd2174419a1c24ddf452cb1fbf200f50108134366353dd3196c36d8d2085c0910bcd6230714154592 2 7 0x270000023800c00870010038400800dd52700c1c014009d099014 5 0x4f00302c00e00700404e0040db00c ∧
    K [295,429,7,173,433,29,570] (214 :: 6 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 720 721 0x7f3136df31e7060ff2affa60969717759e74b973479a2405d60700d77d2c2fd4fedb8576ff939f1a19949e32ceb58ab62eb5e2cb1024c1ca11b8e034cd61e48be43756c4d62ece0860a270dcd17a056824fad63a07124889541c2c9714f21271b59813cfbae3165cfdaa58737b2340f00ae4986467f33c99b8a1b953ea03478a42151a93ba5e7928477c49c313cb259db7df15c5828bf7f41334a65a6415a666a8de35456ef990a5fc3b534c8b433e0b5a8e6e42e8cae5d044bf8ffc1726baa594b2c79f2939925c1751ad161b59974cc3b2e8d82a627b1f4634a0a11b3b3e16581abeb32851826fe65d1af32cb83cc29a92f1ebccf25ec3f18c72499ff31bde0d148d341427c035876af2333bbdac4cb22e09a8fd1ef8d49f9241b302f126836d54b2099a3deccd7a4d62ae1589e18ad72d0f55d8b45870214db0c3ccd2e38a5a5256eddbc81f81155fcdae3ecd6649768c28bb1e78e66a34c65f7fbccc632fc037205ff45dbe4761a44801c1c442f5de1bc33321abb36f5813ffb46c095e2ca522c25ee4121522812e9f70de3f263309463 0 25 0x35000014100fc0b670000786c0cc0dc900101fc45e4050e003078741540ddd0510331c0041e1b0000155400410610020372401412000040af400100f9900504bdc048159500f00d1c03c105d0992d0f4628b43a0182d09c178b4190362d0 3 0xdd05e0500190dc0be ∧
    K [429,7,173,433,29,570] (295 :: 214 :: 6 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 60 61 0x50840f8bf33ad033c78e18a63e4a815fd58c6bffbce34d813c04020a9759ca402cfb29179250afb2fab304303ae106e3cecc87b737eaa325b064e5737009d49a781250bb6a1acdca478f8a8c1df1816f31653223575a259455662a83fb2642f091b4659e2b2b4b7e8b0bd260514409d49098649d323f09b460e29d7f349119dfaa418f662abaf790a06262f22b9e56d99b12cbe1a9a884665a03ecd44340cbfd5ac144ccbce538b0963b1e7ec3692a08d2913eaa924c1585363f23c20b236b9ae5c1d57a73fe9ba64d035ac22590aab427bdb3f4094df5f3170b05c7fe2020000d811b997f3cab75f5d0e452b89294344adeeb124f01c61aa7981f6663e855d5b11d64c432111490dbe28c8d1c76296aa 2 10 0xd400000670000051c02c008500b0015402c0047001001c001000400040083801001dd09903c 6 0x1900c05100104600504e00a0500050de001 ∧
    K [214,7,173,433,29,570] (429 :: 6 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 13 14 0xd159346a32eb42f6f48a0f7751f2bc83e7368d1fbc2dbc97f16fab90de7530ad4ac17a7d40d78a5897769699ca365c07ee5e35879a16f936a64a9f204930472b5cf22d4bc9be97728fcd7e2f9cf65f7f9bf2c5f7954d513e22bc04ac0151504713b65b9eb1a25629a56104efbe773238c4c3f815c38ab2e9f8d83623419dabca921bfa6f199a104e84e59e641edb10d07a2bc47e59f1bac5a4cae9efb7dc692503f1e33388d4538183b5b117046a9e0fd8b1c6c19b3797 2 3 0x7001004d4000005d09900d 3 0x4f00502c004007004 ∧
    K [295,7,173,433,29,570] (214 :: 429 :: 6 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 16 17 0x41596a968f00bfcae0c4c43670ec686d343fd28c1ce4bd14cc6918644137b2d8bd9515f1ce46860583e415e245c0e0d1a55804f4609aa18a831d2b6ccdf83465e6af771def311ef054a3bea60a786254997fba58da0ba823e8850ca7fb16bc3e514fede68b9f4b39d78dc51d866b598d49f614d5821c95919fd37bc22fe115bdebd0ee59667f85ebfeab2f8b60b7cbabf6b18f3fe80512c1a7233f7891f929dee3431b79b422c899c5fa824fb4c082bd110b41a03810cc8269ab9987e2fc0415abd52062c67f6213447f73db241 2 9 0xe0030025827c018900500400010009d099010f4628043a0180109c1780419036010 0 0 ∧
    K [7,173,433,29,570] (295 :: 214 :: 429 :: 6 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 96 97 0x1bee0a34ce1522b81262b2be4d140884b8fb2eadefc73a0e23b43974d53182af35e7a9d5d9b4d3b5b788b08086a467db28594eb9443ebe30ab9c4bbaad0669ffbf772a4dfd4aef0bb338ea793f8c7e7f67f76d00ab1bc7f658d77679d1aa81624a34fb2d2e5d0191d4d71cc6f3d350d3b78ddb6d7e644ebdba64d8e01c0f564a0ef44d08bee1f2d39fbdb81fe8118ebee47684e8dc836c60d0fdab21efbc7bdf47de4f89c2af074e4037f6febfc635fed97026e0ec8ace92522841ab23ee4af1f6b43e18afb1aacb3278aa677251c3ca5119731cd8f6a13ee1637623727c583f5debfb0c1ff500559af1 0 1 0x1d099060 2 0x1902502a030 ∧
    K [161,173,433,29,570] (7 :: 6 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 72 73 0x207165261fca9057b6fb094669b6f8b5e7dfbf539eb990f2268e41221743c7a913b78d3e0917fa4175b4a9356c36a74a9b395e590982b03e7bcb8636d926a0cfba12ffd577c198c3202a536134af27767d7beb0363cb7f9a694f204c350152e552c3134a41edc0a21e80a9a0e0955863387d1efa38564cbf050224848852169c5571c668e09359971ecc1bbe55dbbbd269018f0d9bfb4957708eba2379290abe84a95954c8828f80cd45fa27e07fbda08f674fd293ab3370b3c05852452c8a0aa89e74691f3a21f6f47be3dbfdc1c04c1c48a6dae742b342d4e24497915b0b0426b4436bf2a447c1db6ce9d5a2cd17625cb27a7fa572fef81d60b7864e0f1d84ead9290addce93467e24bde4688c703e78e1e855 0 22 0xd4000015700b005a41080ee70000080000c01db06201f4000c018e00300b6c00000550010013c008012c0830022c244120b52c048754ac120b0a60482c0dc120b0450482d4a8120b5290482c128120b528048 3 0xdf001007009002002 ∧
    K [173,433,29,570] (161 :: 7 :: 6 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 18 19 0x1a533c6338b267dae83f5f0a742a5d62f65b27606a5f5953fec1d9abb2a49a95d0570b1077bb6c4a04aafc5a2bab0349bbd351611dccb1290c4dedc62a1a5ed594b96311a4ee21efcae86e2fc7acdf981c752ab3b75e701fd00ba76a863182bc4056b7d17e43e1e29685e20cc75b23a2b59b98f10b379c8fefc47f58f504179336c5db775c5afc949ad111960d4a25eccecfd9481c07d1b4d237cc992f738090442b480b80c7ef3c13d7c2b1ae10429f61ce2beafaabcfd7df0e768b99fb239e29563 0 7 0x1b083003a4108004e0030027401c008000400240010009d52d003 1 0x51001 ∧
    K [244,175,433,29,570] (173 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 21 22 0x39d12920ad14936d3f81961c65a15486e25d8bf2eb3495cfea562ef3d483ad854019892face0071d30429115b971fc6bd4a9f7399047aeeb68a3c32634dedbe2068de7300d6d6e6e80e372474c96f5572aa6ae5bdadaa8ef45826d2d0fbc37f69d9299a2071a9633a8a90a4209c86ac228c7cff09c4ecc67c8e12bc03b9035107d38c8216e5ae7e82a201f5330ecbcde1f24c27dd2c081738649d4d59c9e8fa0862904f0f2ca1fc7b65233084cc94185dc2a315e7d5bdb979955ee319ef6b42dafbf6535e9 0 21 0x350000019c00000650000026c188045c0030016c01c01191900156463c055918e015641f0056018d015641e80559530015641ec0559061015654bc055852e01564630055901f0157462c05590ac015 1 0x52015 ∧
    K [175,433,29,570] (244 :: 173 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 120 121 0x286012fe4db7eff7d41b97ad7bfb5728f733989f896a367909785a36a8037f3745d21a4146bb33085a13d8e020fb0024808b6e164cb4d14b656e2246fe987289b2a644111c798ae0ae12d55ac0be4bf1eb27a59efdd96e6eff4a2b074a2545742ead718aa4996bf4c2a1cca2def8f362f092c39692c78cce847d2122a55125d7e5eea4e10ee5780cc69ad1bdac0301614f5b2c5d5c4e88fb9c698acaea15bc338d670d387a5db171edfb2c433896e96223a187e181f5b9495393860c5bc35cba7529098265a471bb7e10c74a8fe7e4acd2d794fbc0d1a4b6447d3df903cd1712b9a69c83e2d7fe79d5f3b3e782d05dac76d16b7e19ce83739a716b33585b5500cedea28257c345ca2a55654f0ecdc4bfeb57aab8e77b1eb2b37af1 0 17 0x270000036c1880147001001094c40149005002646401e1918f078646381e1907c078806341e1907a078641ec1e19061078646301e1901f0787462c1e190ac078 2 0x520050e0003 ∧
    K [300,433,29,570] (175 :: 173 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 48 49 0x491fcd0773525cefbd80d5a71e01a78a7630d714b3a54f3d93bac21a0b04cbfcafdb65cb955b931f7243911d4ee155e6aa6d3279889b76a3596e10dc041668460ec8d7426db47c60215b3569fb89f1b2568f9ae43d6eb14d1fe064401ff284aabb4984e1f3dfdbd4e568b6eba8d39828faf15b7a9880d0b1675ae58d2d9c0d43615df20bb54a47d8db442e515c14ab2ed76a052054ed56824a1966a7b7ba16e1cba8394a915aea410224adf1f814523f31f8aec78dff0593fcaabbc4a36622ebbc6acfd2e9b5da6d941dfe97a25d244dd544ee0995afd6e435cfb8317d4b71a16f0af35549884cadcc9d79477f3d9c0906ab542b78e8b7471b72e 2 14 0x942c001f506002b6c18800cf077004754d800dd5350017417400ba191002d42d0021d534004841040075533030e00780c35532030 0 0) ∧
  (K [159,157,433,29,570] (300 :: 175 :: 173 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 15 16 0x3231f1a1b3c0361233f0f5f00fb1c3f6f340f3c41512fc300ff782b0feb2fa11c130b5f0f0f714c2aa10f1f1c90ff1f9f04a111230f1f13539f9f1f8b581f2f2f0f5a3f1f2fc10e131a6f1f1c2c1f557d671f83436114213f1a6341011e1e1f0f0f0f3f1faf6f2f1fb8136e7f1fa4232f6f00f3032c615f1fd42f6f715f031c17177f0a0445024f1fc10115011f0b0f8f36035c0153644f973e9c084f0f0c0319280708031e4c142a131f 2 5 0x170050011836c00dd11000f7414403dd05600f 0 0 ∧
    K [157,433,29,570] (159 :: 300 :: 175 :: 173 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 10 11 0x440a1d9fc2837608dfda4f869f1d07d61718033bd787aa5c3b3f39a612726a7f3175d541d3c6948996bac6cee2317fecfc5660798a68631789e3c77fe008d7955a69abd1d4cda9dd0f9ebd8d0cd4daf58fa381236e9c4dc04b9938dfe9e872e6d3e64e174895d157976626981f08b61399d1a45a139fa365898978b8a3d495e54ac7226f77b5 2 6 0x194dc00460db00174158029d08000a74440029d05100a 0 0 ∧
    K [313,438,433,29,570] (157 :: 300 :: 175 :: 173 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 13 14 0x60f90298dd5e19470e29f2e22b374126e932e90bad7efa9f0c4b92d472613456a100579162fa6118aedc990c59c126d57bd04c3614e5a0c7e5666a002c47a3de9a4b79d1d8d5e9fb945098185a8750530f51b9540bd564fd953cab7e04465f839d904fa5a12e29f74a89ff4d7632ec483fb4b1557677772874304a279bb57d9a78021a9f9f633229bdce6e6d6c18ae3bda75d50a70a5d0c9aa8fb2478ff89666d8677cda86f171abb 2 8 0xd54fc037553e00dd54f4037553c00d9d4ec037553a00dd54e4035d53800d 4 0xe30070e20030e1001004009 ∧
    K [438,433,29,570] (313 :: 157 :: 300 :: 175 :: 173 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 84 85 0x1353bb2d05f385c2b09637ab419e283140d54682390a340a8953ea9a54550470cbfc22af924bc6bc15a00574147d2164f7ff65295873a25cecfde6a7a02947a2044328422aed7e806c9fe4217593a52db6629baaf80e0a5fced81167eacbab1422bc43d2fc2d26fd62a2e98a20b73a6620c4f4342fccc2d0f6da10f0663d314126f233f26ba235ba1aa1e224c1020856614bd246bd5db1494b6aca20dd7e2981ef0e52bc49748ac9d26065e7f9b3b24c4b9a2343a6bc630d11984773e15ad3294037befabbc2be28bd2e20d3bb1137ec4471f1ed5bc0a0a59a2c438f245b9e1a038b2f2b2a338e431cf4d738022afe252892382d880149dbc1b4af39447466f5fe9a58e2694 2 13 0x1d09e002f000000c054300174370114d1930035000000c40000023c01c07e400b00104648005d542001b15041535540054 3 0x400704a002028002 ∧
    K [316,433,29,570] (438 :: 157 :: 300 :: 175 :: 173 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 9 10 0xe3ff174165796c7c870e0cbed3b83c3c8be89658dedd9cd9879447eaf3c800fb29a7635f6ede0b44bb0d82e3e1de77c3533563cd566e579c6bc99b62a4bee521c0cec91fd583de632b707f76ab95dd9939f65b51463fbdbd93b2965d5da500b524b9b62480b94e1b26d2bf5dcf008c648a2df22f9e8864d40f980caeff71ba7a18fc20defb6805d49cc0ca7de1 0 3 0x250b0003dc65000c1192002 3 0x400205300200b008 ∧
    K [433,29,570] (316 :: 438 :: 157 :: 300 :: 175 :: 173 :: 678 :: 23 :: 325 :: 14 :: 12 :: 546 :: X1) 15 16 0xb4f1f5e0d626f0f5f60ff6f4f10ffab16dd2fa20fa217112fa11f226f12149680f0f0f4d41f20f12f3b826f0d1f3e1f2f2f0f2f21111f1f2bc10eaf6f1f5a2199111f126d3301116b164f120b5d4f2b7b2f1faf6f00ff1921af41a6210f6f527d61626223ef6fdf4f9f0f420a5f1fd46b8fae20ff6121012b3f22240e4f0f0f1f3e010e2f6f250a011f 2 1 0x27544004 0 0 ∧
    K [26,22,316,29,570] (433 :: 325 :: 14 :: 12 :: 546 :: X1) 31 32 0x2234a0ed2a124627f0f824784b20911c8870597c56237f86d24a73601c3e2ccff7e02290f97e42461f89d7f274f81cb08c12840643f2398908232391d81eae68fed99a07a1c7f0700788befd141fc6657762fc3e2c1b8fc94470241c4430938085e4b1287e8c7f0392112061317dfe88360083a422609c303fafa1c8426607fc98a0f10fcbe3353abc5080f080cc2ff238907e85e407cbe270587dbf2c0827cbe7f5ea9c701305b7cbe270587d3ec30c0940402079207e5f188fcfe222f8fc2a4700b7c3e3f0f97c3e3fa3944be37 0 3 0x1404b013d4180023a191007 0 0 ∧
    K [152,22,316,29,570] (26 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 21 22 0x162b746bf87abb0b5f39db39b9c87c0561f6a09907a856801e77c7387be138607e595c4be26c41f7d2da67967d31dd0e07e710bdbfc7c6aa97243f52e79e93b184203a96fd544588e567db2ec0b78ad373ae4fc4498055eb7daa86dc8687761c572949b148907631ffed34d61b25c556370b987c318c7c973cc8948eea3fab1bc2370080f505daaca225a94071a82b3f751384ea630b66152ae673b1b1fb7fb04dc65b00fddd1ba9f60c1c91a631f3455176bc1424f56840bcedf07366173bf2801bcf718a8c8404896176cca8df8ef96a5588918a7cc294acc57872c6d7a4de9dfe97 4 33 0x1b064003d418000940cb006d437801940a00026c2fc01750b400a3401c01560020056c01c0142195006082f805420bd015080b405420bc01574468055d0dd0157446405420bb015082e805420b901574460055d0b10157445c055d1160150826c055d056015082e005420b7015082d8055d0b501504268055d115015 3 0xb00a02d008000007 ∧
    K [22,316,29,570] (152 :: 26 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 120 121 0x7b7ff436826ef8aa2d0cbed4fd5e3b89a8651367c0de3fc58e876a6ae1b431f0de3770b1eb970238e88e934ff8fcfa7162b4bcfb7651b65744a521bf163412d2919b4330aa409496e538fde90ce1613a9c8bb257991a8332179b1f4463f20fd5d4c761a8cb34c2be756d1938bc67ec14d6912d6298e97d670dad7a0ec50d22a357bcbae7bae8b167752883360a64d06724ba03bd517ce5a8dba0285caa9582c387c1bffd2c2492b1a4a2fe6d8b4f7f592d8576844a8db3d8a55292f0ea0a5ae1d0baf97eb995020880179d5f28e287b916a6984ebf848ade1942e9f81bb053ba077ab7fa45845b03764eaf7118b01054dedfa895826ad9ca7d454e8bafb684b1f19c0cc7a310306af968b6e8093635aa0e7794 0 6 0x7427802f506000bf01a4039d05d0023c1740356002031 4 0xb0470e400700002201a014 ∧
    K [644,9,316,29,570] (22 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 5 6 0x51eaa8ff3530ccee2e2b20308af49d191b9b686601ee239f5863879b6b0fbfee26f8ba6327de2cfc7e260009a2506ad7bc7e61245c91f807201936924dc9948ef866324ccbb92f5ccf859edcd7dafbccd0a11268d70dec0ab450d571f68833c9429bfbf4e00b058be52a4426026b7b7ad942879b58aa6b43831 2 4 0x8446c009b197001086580061041005 1 0xd003 ∧
    K [9,316,29,570] (644 :: 22 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x1b7fbe83cb3650eab75935f16bf9cd8cd6dde818a36bd6bdbbd548a1b496d77ca47e2da55aee9049dde51f6f047995474445b3424749ef31c8cb03a1ba15f69f238dace9d947b36c4147a2ff5b0c82ecec0106bda11701b0954cf0ff894cfa20524bfa92f7cbd71e072782de1d6858205045628a684312b1931b7ff73bc1dd5238541ae6a99bb9ded73a8bb8d3cc9f2bad5832216d6012d3d0755c33e90d6e005674dfcac9584b7e667620362550f65082b4a81331800e122411a9630551f8fb326fdfe482c566800a48506252bac039de3a189015971d0770e43cf599ff7bf59a6f28c754e388bccd3697427a3028b0d3d8a766b566dd0b990622f39931f4010346ae4a04cb267ccbdeee843d97354305306311ec31d2cfef6e39e4807f61e017e0ee468314acf7358d1aa746cf3612e069fe96bf0643950ca4fb5faf55559a82085ce0e0a5c2e4fdd48c71dbf4ee2a09b4c0677adfeb7cf3f760ac1aa099d352b55ff76ba1c13b3f008826c0a5ed1af8a543f24b78f314e7fccdf686b91bc840d124 2 6 0xc43280e2111b085380fc3c7003f0851032481e10413e8 11 0x530f100d06f00b2070e615505401d0180670e503b00016d01a03000506f00c030 ∧
    K [320,316,29,570] (9 :: 22 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 9 10 0x48fd9eb7810910a9a70c74700ba164c9825c1ebf65e587f7d5739d32bc329a682baa7be09e4f1861b1254aa2dad4163211af386957f886553e6048b211804d7d8f8b68954732ab9ac1eb7ae3204783d6f3e4cc57e5a32673557797995484a478eaba6c027d9a2e6288549798a7291adf38005121b1cde34e0d32d7d3fa193e0f312e8c0831df4d684428ed8cc8b1ded8a5a7728e589c3e5774d795d7215e49666b0008a13d6ff2afa38a747eb8c 0 4 0x7417400b3082004743ac01350b4005 0 0) ∧
  (K [316,29,570] (320 :: 9 :: 22 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 21 22 0x7c7d6dd0f6b4b8c5ffb9d3c9a663513cc60ea3164c94c3bdb50790faeca43c293e6d384682c40a66e86f4a817bf549b1fa8d624380c55abf1f85f6f0b593a97b59468cd536d35fe91b8b75e68f14d9d20b384aad7e36c20382e3d6ed6bd6e4e2500888fa45e707d9a493f8e6859bc24ddfc8bdc08c1bc2e7927332998820923bca63b4b7b91e7e728dab30e755423e5c1f35d0b8b04be96630f0725cd62028827110fb12c84bebfb77fd691438e69245c1848dbfdc91fb602df7d734601b84674829cc9baad5769663f1265802466088888e8f7c34 2 3 0x1d08000ed42d0019d056001 5 0xd00100000c01a00100500500c001 ∧
    K [295,23,321,249,11,435,29,570] (316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 26 27 0x19a8556f96cbdab543fee6b02dd6947ab3cad89f7e3ed00ab7cef7e70394823bcdc47b15d1e7492c4b5904bfb31b7a7c6da83d80bf529a8df98b906c04f85b95e7fa4a98f5d0a7b6f7ef439902e7d95d42f259fa0ef1f7353ec23f606f1e825dfde993362cb49a0f2b76c6b84d85bbfcee01417322db8e07d608de664fa4419e8fc1baf2dcd0e91e9f02c7bd346c326443fdfbe746479de391495e5ec1b05cfe326d0e3f818b8272141b0e982af0773d70c6a3f1d65d2d707e0cf0da0de12a8e70d279318972aa6fa51f3db51f876ba45181d47c2b28eacc82c17a05007a473cf668de5114974fb4b27d2a00a7a3d908321 0 47 0x27001008dc00402b30000020800c0087057002d40040089001002740080120004004a400400b555e01abd57406af03001ad557006b511e01ad556c06af55a01abc13c06b555901a400a806af03501a5047406b555801a7555c069755601abd55406ba01801abc47006b555401a8154c06b555201aa5544069955001a7553c06b50e001ad553806af0df01a8153406b554c01ae952c069d54a01ad5524069d54801a7551c068654601a640d8069d54501a 2 0xe80040e7004 ∧
    K [437,23,321,249,11,435,29,570] (295 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 7 8 0x1438f940d287462c3871e3ea2f129038a0e3dbcf445e7ea225e78fc428b821e4b09f365cf8348475222943e8f2615093960bb98fe7d38f0e1c3815408297ae1c91f2a30a171a5c79fbe1c1379f0c7945e5d59a3251217827cb8f0c2cc825f1f8e21e3cb8f5fb4201cf9499f2e3ca0f22fc69f4e1c3a71efc7af7a7ccbf245c3879f7cc8f3c1538f0e485074e1ca810e1c8bf0e68297 2 27 0x27001002bc0c001f511e007bc13c01dd5710075d5c001d411d007755bc01f556e007d55b401f556c007d55ac01f556a007755a401f5568007d559c01f55660077559401ef564007d558c01f5562007bc47001f50e0007bc37c01dd561007d558001dd55f007 1 0xe9004 ∧
    K [23,321,249,11,435,29,570] (437 :: 295 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 11 12 0xa32166a6104728b8a147f57cd1582c0bc5225d9ad2553248e5d26bdf3bc4591279276db3ebcce9175921356bdf5980d35bde6fae7cf72631b6c5a6fbff2b1225e7aad4333855e2469e070d327cacb20cad3d931e269af22f1e603f0549477de345eed56744ebb822d3e7ce1924db4c7da4559c9447de688a25a28af935c5666cb7a96b601fb3debbb01b4437175eacceb25788fb3b40b1bc2f79ab804ddc49ae13a407a3970ce507ca50 0 10 0x9c00400af11c00b400a802ef03500bbc0c002f50e000bbc37c02ef04f00b5047402f511e00b 1 0xea001 ∧
    K [321,249,11,435,29,570] (23 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 240 241 0x3c245206dc42a8840c07a0f66da1f93f954b44b67251c08a53c19d8c86fdc7032d9f1e7dab3c541eb5c48d77dcdba949af72562ec43958c6430ccf899abebd519a4d672ffebfd1750375283bc09a97b2853545f47a72a9beeac18e8d3e6ccb7affd018c111209a408642669bce79a019760f6492d8a67152c60a8ed816fc90c803a88f76e14c7926c9637339e34054f167799c431a4a1a4bd9a99f63ce94d059d03377945d23209cfe0e48d1da1868d7d4e5f9f50fda7b2ae4f28123674e706a90c58305601ff224517f13ce448264db2746f19147e222ea66a2a7f7a8aa1b7360143615c4ab8f600857608618f53cbc91de19fd32d61a1e7d4dc831353f88ac4b532dd91030620b32c1172fa6963029aa91b50cad1580631c26192ac6e1a90443f2 2 10 0x7427813e70050595017407e9001033bc0c03c350e00f0bc37c3c1002a0f0bc13c3c2f0350f0 0 0 ∧
    K [329,343,151,249,11,435,29,570] (321 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 9 10 0x332b24451880e5cffc74664edaa24b8eeed0cc99d12838bbac0840e58af50b01bc94b6c998852d61ced5b1ce570abebb91691fcf1b6df55cf6d45086a13273ad7c64d329ebf3135182b060bc23c3ec18c1433c45bbc1d881d9085f738d8dfac60ad514354f59b7bc3dc1ec775b555256c6ef1b51372653bde3fbde8eeed56d99f032480d53d833ff0238f09e8372ce279631d17a5b74ab0629551815a92185a2618d0e553c723e1c4449abed6161e5d 2 31 0x37001003cc0080042004001dc014009d0020012c000005701900224064007700b001a400400f557d009755f0025d57b009d55e80248579009d55e0027519c0097466c0260577009855d80247575009055d0024157300974668024119900904024025d57200974660024b0c000904054024101c009 0 0 ∧
    K [343,151,249,11,435,29,570] (329 :: 321 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0x685a5d5176f8751bec8d1c792e8c363fcdb4a8aeb72dcc3c3561dd2ae147e904e17b76f8765c60707c3798193e1282834af8372169afda7e2699874be6b4e549bb26154875ebef994f8d512bbfe98df4646e6c06b5a8fce5497d3296aa59da030cc174188cf5d68cee4b9f38f215fd0d4a6183214842cc38eb4841f589f112cb96fd12950e157d2d5b5b4b2275c9b735b1a72175c41b78e44a5cfbbf00de77fa6ce201179a79c666ad6176c1740dd4beca3961556e7c26c4926ebb439739425acdb88e5aff594857da451d45d3704a1b193b47a0057165506328fc6ec10503bfe573375cd15fbbda6071ac1765019f2ac94e00cc5c09b4179c2d37fc14db9ae938bb1c884d1212087ec6df1a04adb252150824cebe4516b8a9c563d7f352c0563f398496f732d9dccb8b04081f5c29661c6180af468204d58a8de15ec93aa71c8bc2198e33d5e8f842c65d5e58c63fb8053d5bc5b921c45a45a492ab41892589a67eb4eebf4c10a80cba688302e6574c9a 0 33 0x3700106bcc0000dd60770162400407d401a05f3000c2f890120601861007c2004042dc01417d701905f1047c0f2900104b74674781d0201e075610781d5831e0d4670781d19b1e07560878355811e075600781d57f1e0755f8781d19a1e00466478010091e074660780b0c01e004054780101c1e02c384780101d1e0 2 0xec0430eb001 ∧
    K [311,151,249,11,435,29,570] (343 :: 321 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 84 85 0x115e7fcd201189d5c39fe320df40c41bb4dbf4e7017151c8a07bdca681a13c00bf051d8635dcd15d7cfb41e96f5d3ef3c3363419b18f7f4457b09311d0ee6b39ff9f5a44abe61c09585fb8516cab2cb4f05d754be39a892b2f043bb060cb1361acd18409bf8fe09a2d59ffefed2f5f775f66fe3247456b9a36bece578ef572ba7df1b6d07ae88026afaac7b98533ebea669ce86131573e390bc992f44604047f854ca9e7560edff9e8f94316a96e1e1596cb9bcd718ee8a4c2df7aa22e5c32750059f1cc7fcbd6ea0f2f5eede6db7920f039c1dcd86592df085859c0c0d03d02b880584f2ba0d70b482cf6cc016533b7a33034b92a7f67f5e8c339cdc4f9f3f3f339f7f7c15c8e9fd3136e3e70c68cb1f2fcd4b6cb83b8724da0b01c3ab9e325ab7aab2a739b425f7f747d71b 2 29 0x35000004cc0000282003002b834c011500b00474154011401a01005614045d0020022c0000117019002740cc05ef00200424168023700b0061c03c087d002002a4004084f01600874684151d02005494680150103405404024150119f05404054150101c05404678150101d054 2 0x1b0080ed008 ∧
    K [167,151,249,11,435,29,570] (311 :: 343 :: 321 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 120 121 0xbbb94b4cc8494cc787d87a75637c80099e5d259006c1e0dabce252c2aa015c434b9cb9c2c52da8f7b8b7881c56ae35d0d0afd40852b194a81f3399142805dd743df75affd43fd2aedb20645d9e817c03c8e2e56fe72b81236d8597dbab929468bdbd53f968067c5861d6e499c4c93b054713ad6d10c3d2d565016cf5bf29e976ea339123944496b55b1a8c10a8e0412931b3804083cee085c8a58c8fd73fa27c864e01a0aa60007f0d7abf81c0f8a3e256c83b44a12692b2ca981f7b71c47fde3f8db0ecfe233ff7407611e3fd32e9e1c569fe546f0f85b1b7acb7f24e7cc6210530d24bd8d70bca275e192d4a96c7df02f14 0 17 0x160d801c581dc008e003016a40480f0700f009a4004079158a078756241e1d020078456201e01034078040241e11587078040541e0101c078056181e0101d078 0 0 ∧
    K [151,249,11,435,29,570] (167 :: 311 :: 343 :: 321 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 21 22 0xf68fc80ac74b9883e5790fc4fdefc988470ba939dfc523e6fdcf21575cc27148edbb26edcd6fe802ffb04b8747e1900fe988dd741a84a390dbc40fa8976a68917a6eb1dbeeba4e7ce687a040213c551a3030ffb244d462fb2febe3036a152c9b94aae975cdd34dd61d3a9342964ad1e36ec5157da6f6cf0669571e4509292ed59e87cb706b6a8cd2628dd0d39902b242949f4e890c03e0ad1ca4137106632244ea236eef1653a8f6aeb71fd4060a191b299499b5ede259a55df014d0065ab754a76786b653426f08d943297951a3b14803e07e7cfe300a6b0f85d469192 5 20 0xd40000049001001740080117019001a4048018411f0021c03c0292007002a4004010f01600174674055d0200158c480054103401504024054b0c001504054054101c0152c384054101d015 1 0x1b00c ∧
    K [155,9,249,11,435,29,570] (151 :: 321 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 24 25 0x25ea4ee5fd978d5706c5f9ba509ffde8364d0e7e37e07247b7bdb01525ebc10c5c52ed8638e4dfcce1efe6c78ed70c5d9a68ed50bc78b6ff0804f60a71a4131f8a50e5c3f50e49b9ff5602537df11770f7cc713706142dddd8ce90a91fa56b134f11e172556673221268d29b5618ddc0c450b54f55c7fa20a4fed5bf411f6a3c3c650e706b1e3cf16662a72c11cf010658d64b3261ea7af9b70bf46b95e04ecb0bdc072bc342dc2058567bfa6eb53522d4ec40406a2683f15e57ae0c91807390de54169c5e3ef4647195c94d1f1ea73d680ab3d9f04fdb8aa650e8cd40cfef722d024f9 2 8 0xd400000c50010076400000d70000035c06400e900100a7562c0621041018 0 0 ∧
    K [9,249,11,435,29,570] (155 :: 151 :: 321 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 84 85 0x1bcef2802bff863df277eb147c43016b9d6acdea48c8a0951140c723d59e294ed683a813f373730271fbe39a241d36b940c09adff90d21cdc4be52d6da5d6134ee0b8a8f9c963cb0eb30d067c13a2f1006f16b3f36bb02a3ab8b09accc254de32d581bffa69321a2ff1b773c1bbdca5804caed22bdb691c1513ee8cf29887d2abeb10b5da155987e8a3cf6029a996e52dc8e9995f9148372f1cedbb10af491446e41e05d25ddbcc482f93c4f91fd7018672ac8b17b02158913dfa9eddd1284e5feb15b5c665d2f5c27208ca6498ace56c1f2347e301d33c264ce631f5d3aad4f5dad7cfa6f1a90cc82cd6e7c20774d0b574b2925d66c6ea8158d9b03dd0a46eb3b0f6eb5 0 9 0x2500000450068058500100264000021d0020282c0000117019004a40040a21041054 2 0x1b00200000c) ∧
  (K [249,11,435,29,570] (9 :: 151 :: 321 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 144 145 0x34e228447487e7cc27a320b7a00cb05888644bd775491d6a92799dc14c8d5c96faeff5775561f066947da2640274c0911f551448e6a32ee3a2971ae8503ef945a0716bcb7706350d17a5bb88bb6af75606ba12e7244767f1783bf72d82db520c3f04b79b37633d986f3e559595f6550290bed7fd8c20d3502fa5b66587751f92ab0f1006baf10fe54fa1463fe89ce09c02ac900c7e49dc3bf5f5fe124ef5b0c03142ee187f36fcc3423a5f2cb0334cb8e6a74eb3ab76250619c4d85bf1e4465dd6892f8f7f937e4c01a8ee8ddbf740fbae0626199b765c2ef0561fbe6695cd2ec1165d52d652a227b2ee053ed447744ff8c413d71de79abee07336f81937732aafd32a4478199b8f651bdcc5eace91f255c2eefef8b85b635075049449c67e4ead9fe6e54ad5dfcd5405b4e2eb9889ae5fd54551fd1d5da937a826d505bbe3a2b4 0 10 0xd4000012500000474154011401a00f3000c0159000005740080eb50500245c064015d033044 2 0x1b0310ee001 ∧
    K [263,267,161,23,11,435,29,570] (249 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 240 241 0x144a7a0fec7262f8230e326779492f364d16d6285a484c6f687029878737eaa5b12690cf9faf198293ebdf70b1c38872d6f1cf9084a62795da89c3ef642d3a6bfdd60bb44f69ee69b1718935d8dfb2026416adcbdb53057bf9e2c70af9e86ace2ab0a7ce4785ff54fae35ff4d3f7db3c320dbdfb72667e42162229e0073dc119d6d30e7929311b4050912b19e4836037e1fdd7702d2340b0697deb5417a0c3cccdca3d06c47d3d85d2d28139b5d5f87c7d6d02b52bd9ac42561a8a861b7e205e5a5a0928c3abf55704c673592548abf53eb797ace35c8af7acff8c6a6939bfd7c070dd8b0c26ad6d8f3ccae93506e5c1dd4a75355bb6ffe95b28f8a105e4ef863a8d1bf3f5ddab04bb5d15c3d9c46638f5ee4addb85b98a3b9a198a72dca7d02b6fd728c1c6b71e8ee5c8acdbdbf37b4697949903c7cc9462b1b77ba89eaf8bc5b3045e9bf8ee307fe7fc2083d3bf9704b6c23c4a4ca29e5fd39cbf69a960f 2 87 0x35000018f45a4063700100ecc00003c20030059400007530af0024000c098500b01d9c00407fd0160012400403d700103424014048b00001d5c06404ec5b600c8000c01770120382406402af002018f4008011307f0572d6d43c0b5b40f08d6cc3c0b5b20f02d6c43c0b5b00f06c0e03c1b03a0f0a40e43c2903a0f06c2403c1b03b0f0a40e03c1b0390f0a40ec3c065af0f0496b83c0b5ad0f0bd6b03c0b5ab0f02d6a83c0b5a90f02d6a03c0b5a70f0496983c135a50f02c6983c2c5a40f02d68c3c0b5a20f05c3643c0b0430f02c6943c0b0520f02d6843c0b5a00f02d67c3c0b59e0f08d6743c2e59c0f06966c3c1a59a0f02c0f03c0b1a40f02d6643c0b5980f0e965c3c0b5960f02d6543c035940f02d64c3c025920f02c0f43c0b1a30f02d6443c0b5900f02c1103c0b1a20f02c14c3c0b58f0f0e16383c0b58d0f02c1503c0b58c0f0 1 0x55001 ∧
    K [1,267,161,23,11,435,29,570] (263 :: 249 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 120 121 0xad05b83f6e5cbdf6738535f97c50b41103e9a9a4a3fc94a85e81501450867cdcb50d3a740181d522be7c1e8b82b390b787a83706a59b2b75b85846e6e9d081efed7b84a9e60f58b7b0e08b6a9ae6245cfdcdf8fb57b729117ce4f42ec8d15a5b18688265c1890d29d12b9df9b290f895890d5e308a10d3c69fc42f4d24084e8b66f230818a9126742fcd4f169d6be5f0eb4fd849f9ad96889b1962cae4694664f6c40f8b1c7ef32ad838cce6277865aeed4d86ecb070d4570dfb528b754c9ff6da07c399ebe1fb0516c98c18130ccc5cc9fad7f8febe7f3316f33b526cfaa02747df5bff1d7d0f077f31b71b0e9493e998d44c1ef8c023b51752ea008e45e4d382dd8a3c2e850868e94876d3d1a37e188b94011754ab053ac82a2c285d54e68eef0ee226c0e1ff3695977aa2c2334b2223098a5bdc4ceacbbf421627c3d4c09167571f4a3338fa108 0 44 0xdc0040467000009cc00000a50000020000c016300000224004008e00300250068038700102e5c00410210020052c0000097019003dc048015307f0075d70c1e175c20786c0e01e1b03a078a40e41e2903a0786c2401e1b03b078a40e01e1b039078a40ec1e171220785c3641e375c10785c4841e375c0078756fc1e1d5be0785d6f41e175bc0788d6ec1e235ba0782c6a01e175b90782c69c1e175b8078056dc1e010e2078 1 0x56003 ∧
    K [267,161,23,11,435,29,570] (1 :: 263 :: 249 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 720 721 0xfa68205f6d155b81941b5627c7ab310885bc881218c8b2db9b4623a565b3ccbe55e3c9628f83074617d7042e0759511a9e199cb1477cd404cd4a7a3c8afe39bb8b5b19100a43871bc4086777dd3294b25d980d47f54f9a86d4d4710b5642b7e91d8a44e9579273e4c700c0f83d8a18df5fbbe5a3e658cda62159331f6a03a6783e580d99df7f745c1590f4296d57d6fe46fbdf5e1a933ef0d018415488fd7cad3b6c2c58a68b74d1ebb3131f0f25c93c520cceb50cc91eba2fb29e8fcb8a98086221883e4c51be20f18deb7a5135772757ea15c12f7c895487a162ad93a10aed807c95ae20172fb50fa568e917f261ac3c7071ef37cb1d7acb77a1c907fffa18ad2106512eac316556438122813a543f8000f673e52c067b5494dae2396f849ec1357aa16cf562f625a2f748524196834fae1774b327b32a25080cc851bc4fde4e5fe0901a57c8c27d019b78147d709c05f1f64388c18e2b36773a1fbd58dbeb0b7b0ac1006840c5f4ba324982d456c27f604619a8541d9aad8a000078c1f167307ac437fb43367fab33e40673af86c8af5c2ffadcb1952412df45a79bd447119a518ab 2 35 0x350000535c02c0cf70010439c00014e50000160000c19a30000534000c197d0160047414404d401a0d81c00438d20d30b32401414cb00000b4001004e0003056bc00804d307f05a8410428171222d05c364b4171212d02d710b41b0382d06c0e8b4290392d0a40e8b41b0902d06c0ecb4290382d06c0e4b42903b2d02c6a0b40b1a72d0 9 0x5605305804f0f104005713601704300201a0f00a301013b0ef016 ∧
    K [161,23,11,435,29,570] (267 :: 249 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 4000 4001 0x111f20311ee4b06c8e5fd4fddac79476b7c9d30ca168470858dba4d37c5b5030569b89b006ccd121396d9738201cc7223574d28f9c7cf36235f781a31955d59b8a89a8efacf219e14fb136d237cafb3e1bd30b125e6de4e33557ca228b311dcf37ff332adbd0a844434755f26725d24354b92f553df6f77a4e81b87b54923c4132406b10dc50382b9922a00e7528a72c1031b86ef85c0f21e1bdde6f96c7452f88dd9a92bf83f2fbe93ff2c39f98309715a47c7ab3c3b54582d755c815c8e86c1f080a853ad96d71107558e9d396419c1db284810c63b70f990583e898594c229766fae3c383d4bca0375bafae6acc119acd1f00f0cd74a50122460ba70d99c53ddcd6edd53ce4d5dc022a341022580e9d8bab110f6e76987436c8d5f9352e2d992e9d5f8e8a0956131aef7c9fe8043b1a2b685fd31368166d262d2250561df5c1858e49880dbb6d36ea0879331f7183ba7f642109d4889a94da0b77fdafd9ab37773042424df54555f5cfb179dbdd880dee8d061332e62b4ae2e71874cc8cfd91df75c12c04290b8071cbe2a3 0 15 0x700f0b6dc04928b10160310800d51fd0160e4dc00466b30002205c0040c5d0330e42406478575c7fa05c48be8175c6fa05c487e8355c5fa0 11 0x581570f40c901717a0080670590310f306f0f201401c21f00f00e0551b9010131 ∧
    K [327,341,23,11,435,29,570] (161 :: 249 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 96 97 0x325aa788f7865269deebcc5a1b1dee3e933cb18a7445df75091f94de6e0560aed194bf305638695e4ca88c7cc353854d771b1d16f2b7f03d8cb6ecbd7b3a34bd03e7d2b7e118d053f6a1277f368ea9895034d6f72fb68add163cdedf8d0be0bcb34f42ac32250528b1b6840852e9d3e9a518907b5f8c67b9e3cb682fbc91fa393d10116152a37199766e7706dbd2af6569ac86ed35cde0893257dbb92416ce3a1acae3f71a89e08eed5df5b9a1d4739c757192e84a4c5c4795698e219fd9ca99b44e2facc931f2e5df3c5df092d55869cd0b14a92896f1ea8ed451aac04b93920884cc99f118af0e3bd60207fddb7a4c16152f76db4fc734dfadb8420e10dfbb759c17c1753b357a4beab6032 2 20 0xdc00404c70570025415c018900502c8001007c7012006d418c1835044060d46881835043060d4694183503d060d468c18351a6060d40f018351a4060d41401835054060d414c1835052060 3 0x201f0f500f010004 ∧
    K [341,23,11,435,29,570] (327 :: 161 :: 249 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 2000 2001 0x1386e61a7cc14269bc98bcc8ceebef839a7c439feb2f778f30717750367b6cc4be39c5eaf75ca93f25dd71fa2e837001a1e7bc20af2d02dffdef089ab382e3e33d15341467f6043f66164dfb0c51aacf41f88d778d2ad57f67666a712a493ed6e7faf61174b7608470c81b65a04ddfba1a4aec20e349215b8dda5cbacbc176569e3e5a4c134a93834f3425dec33370869c688584d794af84b5e8df9870d5ea87b397093d06e178b0a504a4b11af0dc83b3b2d56d9323171635fd225b663097c5fd3d6b67015f22c4016b50622028baabbf508ffee0fbb785e1d298910bb514b815c3dd2c900fc82d7c1f2d1f8491d20b7f244945542b70d4570f2da6f18350619307612115cd18ffffeec67c09236acf215a0d9624ff6aac9ed2498f8ed66f2d812ea4ddae866f7b618857d6e92b50d51e8aa05f96919674aa722ebab20240dc50fbf41e5dad41be72485474077516b7b7578cb5f48caca41376132c209427553fc8f26164741f9341a349b7ba337a70d2af3a6a268a8476ea784d79dbd5c85c3f6a65a64911a8e69228c768cf088d2b4987a37a6bbe556d5a980fdf395af9c99ef6e7285eac629b2fb144d7791b 2 9 0x2700115fdc0041c470571492c0146289005280e40480c59005051dc04810540d815f 2 0x1c1f400f093 ∧
    K [23,11,435,29,570] (341 :: 161 :: 249 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 4000 4001 0x5ae49dff43cc7272382ffae7063db5f0cd87952edfdec9495ee3847399b69a7e03c26ca601fe185caad8e317fa2b3e87b4e6a50a489c5cdc70147293158f62233ac4316294aaf1e49ddeaf40e01f0fd63f12bcd66418c84e15b2459a7a4c4e76001859448e5202acdf55d58e8364167397029d40b35686ccec945fd2d7bff796831b8853d8c10d31fef878db36e6e359abcc6b4d6d2b5afeb9fb49dcd6f63582fec3bf13d35f2d0ae577c25517f4b52685d795a3a3d7729db7d9f3dc1f61b9ffb2a32e98577d449f12c8bcddafb16c977db0aebbe70a6b53fedb63ea084b7d17c5d713ea3f364404780bf91b097da58d5baa6d69979ffbd89117ee19fae864fdef8684f5a6262b5e5359edd2ff7dba0332521b2d222b6b01f5cf23a939b469c80f806cc0651012d9fb17f15a8e6f35722131528e9b592752c38bf0b95706772005ce67a31b4e0efd172edb4d3b73c31eb3e61e770e7b23e85663e3217ef3988d9d4da80b818db812a3594bd7970e997b30d1dfd85d5dcebd2dd1a180963eb904c7307dfe2f3aed0d668d5ae897dbaf07cb355fe453c902e9c35c648ac0b3e14bc5911a896b88c844b0079d4ba0197 0 13 0xf07e006dc00402fd01600b2400407d401a011300fc01970010173401c027701208bd405c019d0800da4801c0c27012030 2 0x3d01101c44a ∧
    K [6,11,435,29,570] (23 :: 249 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 7 8 0x62e4408d48a49a70e04b82448951a3e9db99426c517a243f8b32bd5314e49d950294b8b46890d951e447a7458922046426c0ea84a212d8a8f1e5c3877414b8a0828593088d0920428a373d36b9c26c9c816e442010208629280511c1208daf4e06879888c5917e04f95e4281896284c7f4ee5fe708287941e84107320812d5e4c7a41f64582121c497443c48d6a9478d2e3d3871c0468f1e084a70e7c397 2 5 0x607700124014005d09e007f04f001fc069007 0 0 ∧
    K [11,435,29,570] (6 :: 23 :: 249 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 2000 2001 0x1dd94a01c73754e8b7cea6f2275f9a7801c77f22d69e4e4623e888bd6c547e4b848f8f17540e3567ba7de123f7131da0955c1b4c5d1d891b8642b95bf566f534916870dd0928fab547b300a96d25c3133c0cdab5dc08a8952405b97f64e4f648dbc117361a8f8b4934aabd7dc27f2509554b174b699cc0dd7d3b0f07f1bd5aea55e3f7677f7b7c57743108ca07d593e1ae69763904d2fed3a013efc5660238e88d9b17034ec58358d77903993f81a904ad16c140fe950196b625d32d42da6830014bebe9e2324225e0905f32329cb00d24c0b3b0e0512a4fa348e5a1d500a8edd0f06eb052cff82ca9b46471a2a0bf9c387757be200516010da4e98dfd80c3b7e4661374b92a1c062cfc42b562875d10880163a19dc3362b5895c97854d0cd6a352f7f766f1f6ee1d34da4a914b670854ad77854d0130983c91606f7a093384c2ce63936c6b3cb25f7b83d03de0789cc275427ff8c80a8e7023c555572558af81a62ef4d7498f0521d4ee08d7b1663ced604a2c600d53fae8ee25e12034cb2c9b672192148d4f3faf10376e92d44b5af 2 5 0x1000302224004045d0550112c0000477012045 5 0x2e0560590cc0f70120f612e010268 ∧
    K [214,173,435,29,570] (11 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 11 12 0x95f233de68e64091e4627a7d49b97c6ab624745ab9294b3d6f656111b91e99a2c0433b77c1ec6970c8a48198830f17fe3d79686dc5a5532fcfdfc5e3b925e610cd0ce8db09a0dbbfad41e5683609734ed24746e377ca2168be20f18449bb8f47aea9e764c5e8e13d3ec1a0751e49bcf6509abdddd17e46a777ed73348ffb48d39d68c99103d890ceea84db8f8cd075e04cae7b87838a396cb3990fb0dcd77d57e2f25225a9a161dff4abf53e2707fdeb5712b93 0 2 0x800c0065000001 1 0x2c001 ∧
    K [177,173,435,29,570] (214 :: 11 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 40 41 0x342df29cf5b8982745544f5e8a95cba3f72ab3d8307d61ab921964acb8d151898042da84fe780bbf4d75df617f67791b6cd09bbec59f98b3ec70ab520202b795eb4053711bc41c54f4712bf682681f02bc1c73b1832cab681ebaf77baf3df8f74c40d37d540b896e4c6013e93d6a6f1d8a86d59a7b43ae78abd944ff5fe2d72eac895ab98990cf3dbd9779a80bc89b39e675302b83d35bf001899ef9304b5d495d8bb1a30da4e65440290dcd4d334267e102816c31797e5be23dd2a4459a1f590de01c773e1cfc2a99d4055ec2b271bfa2e5ff162e459c4f19a69c962c729d8629f0e411cdd80f0645b39b13eb72f28 2 17 0x2003001f572000490010035402c0077076002a46a400590000015c064005d033005bc00800690010036c1e80a1b07b0286c1840a1b1080286c1f00a1b094028 0 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g1 : (K [173,435,29,570] (177 :: 214 :: 11 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 7 8 0x18b8b0e85e8b04903873eb133a5e24bb7831e4ea5e71f8101fcb161e588bb0e648a62f857572343f8d2c4452bde7d4fa463cb870e7cb0f2e440df4258b4f5684baf1e5cd0bb37cc970e0531202393172ebcfa751fc0794d5d388f2247c91232cb74ffd6370c28cbe1e9c1af7d3c987ccfc88f171dfd70e3138f5abc797 2 2 0x9c014005d080004 0 0 ∧
    K [584,435,29,570] (173 :: 11 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 32 33 0x9d90e75f7b9d039de2fbeca4b4b9be1fd32d6d8132acc1dcae701ac0f1824631b7c354878b377956ce5924c8cb36e1f9b7e5838ff968dfa792c8dfbccbd4b9340c53304278b0bd6ffd39ec86e49026bb8f4b342a953a5a0ae51cc21cc90decbfe3631e126fe12972a548afe9744e6a8552b0c66cb601dc2d195a26d81f86094a3d010dcb5be4bf41663e76b5961d4905d2cef7da12a1ef87da651fa0044b9bb030788f90ecf1947541d50f20996af51a4aa30ccca768112b587280a4efdfab7b493b6013bf77d5a99a7662665a479cdd6136b9f75f1af04230ec1aadca0847c5804acc6032a31287d416202 2 2 0xa572808295c9020 1 0xf8006 ∧
    K [26,435,29,570] (584 :: 173 :: 11 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 10 11 0x94d517096d9cb6811ae6426b8ea0f1ab01ff4b31a268e724b2ee89db0b4ec53c52866d8506c12db1d25a6dcffcc609811ba78ef308e1969b60090211d3ebb9a468e5f08e77f5b1497df531671736b10de90511f9506d021ab9b8d3dcfb1077a1e0904c845e1b9d8434cd16ed12af2b063939dd3df2ea9d514c6dc5a0611a26932994d4951885aab7df94a4242129a502d6f9c25be70ae5b83 0 11 0x351aa00a6974402b55d000ad573c02b55ce00a681a8029a13b00a6973402b55cc00a6972c02b505000a 0 0 ∧
    K [20,435,29,570] (26 :: 584 :: 173 :: 11 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 27 28 0x4937a57b6792050326ea6c5616962615ab46ed2869a5b7506efad6f836d9dcd99e21c296f7078df1939af9dd081212f148dacb8ef5dc290f3e2c2f4090954eaae7473f9ba3ec9afe7de4a19556797737143312e85bb25dd62c2bb64852951d39f0678eea4f1dff276b324ac52eff474d1c6534f4aa48c586e23b6769443f34f922a28807ab155653e78c1fb6666d96b82b5e53b8283e25bcae4fc9c9e7469c26840d8f10a6863b74771c1f83e571aa65f0323c43b68a0de77656805f3eaad85e7c9173e17cc1cdd7e05b1ebc666b0ff11c2cc9ed37 2 2 0x5037806d45d201b 0 0 ∧
    K [435,29,570] (20 :: 26 :: 584 :: 173 :: 11 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 18 19 0x11db1bcb3c89f12b0bbdd10bf19e2f0913f9dd6667998cd8a76800d8b5d9c097b40e8da57a8acdac102225cee9f6589f6554968253310146d140e603b856746d066362ca191e284e3532ae782b6d62b556888ef046c73f88babe319faab614db2c4577662a054f3105ae6ac2f798d93d0559beed55767e4863b687859fde6c6f9096b67f3cd16970735c325f441479e5924db4f796fdc45ece001157db34963fea3c22b604b8f8635df5a02d63880cdaed26792b3afcab65836d5eee8daaaaf70b36062269cff46d530c7a6ac0b871f3354beaf4c8a151e5 2 0 0 1 0x3001 ∧
    K [341,345,151,305,29,570] (435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 2 3 0x38605f6fba5a11bf70106de945dfec158b6ae892d30b51f728607c595b4aed3cf6b8218a7bcb1e9e4327626cf4e8ee718cf54515d871e45486ae15871cbaa47f51e5c90106958cc91d2187ca25399b208f7ca05bec40ace8ab8fc730c2a52df4568834a22aa2bba237cdce627982d555 0 11 0x39001001d5758009d02000275754009d5d4002040d0008100900204054008101c00204074009d5d3002 0 0 ∧
    K [345,151,305,29,570] (341 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 18 19 0xc0f665977bd76dd6a19a5b821e6f70463d526c420d9060f26df92364a96aadccc1dea1365f715f1ce99199c35111604525fe7bb7789953a459018780a40d3c7a235fb41cc2b7a4edef50cbfc35bb996985275e40faad5d368ef7d830274f872c67901ed06d03657068c8cdd26a6d84f9727ab67425c7469832f460bfe48f95b8b429aea27517ff0841f3545693b24c40376b9d2095ee7d5e1e53acea5ff3c0ff758f80e8dd23b98673dd950d0d6263528a3f653ea1 2 9 0xf0490026c05c00a9005001040d0048101501204074049d02001204024048101c012 0 0 ∧
    K [151,305,29,570] (345 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 36 37 0x1b2610a9e0556999a32d098269136c2686f9d8b8b52ad192e11c0bdb11438553c0dea20e06855c9776fbc39505aa129c33daeff57e6c9bc64023c59accfcf175aba1e583d86d92f0c3d79c0773877c9db1275c1b1b93673752bdfa97c8f9004ebc0c1d1655d0a45f19d64c16ef3e6f8382fd0a5a2f2501eb065463742dab3066ee7c3ae507712f90e13d1e82237c45f5ee025f23d8d596b2ddd8570e5140ac4dcbb07b75837e2390f32f09c929c4f2f6fa80c9ee244ac73d9d9a1250e2abfcf48f6483bce556cd881cee5748bc4c9b01a1c3338e2e9ca7dba2426c6dfdcf2836d7f20d90698264 7 9 0x37001005b8010014b01700274080090103402404024090101502404070090101d024 1 0xf9001 ∧
    K [357,305,29,570] (151 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0xf56895e3ea9ba9aa66d450c3dd6c778303e78b21ed84bb27f34718833b20b3269c6276029258c3d2587b79e9de9351a464f49011c03d85dbb89b72e01584fdc76a80d34e2c0ed7dfc138a97c28a5cc7335ad92a75f6604385ac4415e9f2e94f72470af54cd00c80e93a95a53a09bbb5d73d7b4ca213adbdcf47d1ecdd540145b7170d56392c7673186e7ffdb89987e2dece778995515dace99dd89e62f4388bb663916a5e4d60156d6ad39878e03743947b22d9b6727b142d64d123a164fd66a1e93fb81c7a481e7a67e27af312a772b2d4eddd5f8d564809010952a1abf2b795696b24548c9f98d8fb0c2640f519f4fae2d7b670bb576c1474ac4ff85a0cfcbf58c2fe119f3f19bc747dadea492e404ba924903850b7c06e58d15ed71e72c96f8829ecfec1b553adb11b08a3807c69186034fb30c55ab124b08e06742e63190d779e26f76af362eee828b5fdaae2f66393f86b35f6b6841a56a22035a8d656f84f75a92ec675409c0e14b9f8c569232fcdd354a19cc2cb2f7ed8351877ae47f01 1 13 0x2700106ea8068005d051001bc1f801c71ab001d40142a2700500180010349d0b50094801c2a2f0500647415800cf016001 0 0 ∧
    K [155,305,29,570] (357 :: 151 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 120 121 0x9c3f45bf8dabcb34867c13f4ce1464951f2a78d615187130dba414dac665c3f43c1024f6c09f900a425c37099aa28cc97d4e4c6b1eb3e62d8ab881c1e82fa66db7c5ab9f7a2ae19c5ac12d01bf6614e311cc0434a9236641371e8638c33481ba555272310dd7141b57ea4e4837a229daabda4077d7204043bb3f3e779490ec5730e805a03381a4e30ccd70d1a566d9ec1a2af82f028a836bfcbdb22c5e06b4a6fc331d87d05369b619e6c97537979d8af68f174e0e584f8b3365947c56e3b80c56c2e60f5fd2b775f89959916ac701055135176093f7ef7836a5484887c7b8c0e732795cec97ed1e07bcc59f4d279863d9eb1ef21a4a584ac8bd39ac59b28f9828bf623778bed6add5934 2 7 0x3700f00174144009700000374200006f0020017415800e1041001 1 0x5a03e ∧
    K [307,305,29,570] (155 :: 357 :: 151 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 30 31 0x1ed1e77ec35603b0347663b9533f5d567a0478656f8e0dafda6d3fb8d9a8dcbfe7924726ff5f73beb7f3bb724debbea477750d62165ee30f26b1ff167b7f4b4bc7253814a3e9647ab8dc0e062544b5051aa0ecf8ae38cc83b27191e9c8106f5e4a6b26485d167a0a7135367820a36aad5888df528295e1981ef117b965f2e6eb6bdd8992e021757d50ab093475acf16494c43cf4b821f6de44b1ecdf886f267e3d9dfec85127d71ea27e37b7d254e860dc7b51c7d2f27416b363676701ed454c5b528431a52c2bf7fde5445c86640f383ab6e6c38ae5260138782417ab4c9 0 6 0xdc03c01370010047400801b50a801ed429c079d0dd01e 0 0 ∧
    K [305,29,570] (307 :: 155 :: 357 :: 151 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 72 73 0x159ba12cb828100690f6945a31ef5255b8d7e7d548af89688f6b1a698ab700ebcc4353abadd50edf7138d55ac26abd8397c4f7f030a24e6033927ee1ff2c2cbb997d56249009f1cd65918eb55ca2a00922e9514b3aeae2f13ef3155d34234510b383375c0b31057f791d5474bc649d586531d1fbb07864484c43bb76576781a73421ad2c3a03d068fd40921e21c2b4badecda51b19b0278278052623fa390de2e560c25ed9b2cb78e0af21a7d3b7aa6693149627c11078afcc2dc833080affe4d313a2cdea927af163770f7e74dd72052ddc6e74b503e881da585e12cb08787327859ee5c7fd83f9f3e1ac00cd7bd90022a554dfb5052626979f826640fb319854e668dfab86996 0 1 0x1d00200b 0 0) ∧
  (K [291,151,177,25,29,570] (305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 2000 2001 0x5fcdc1716f1063eec482b4f00b158141c6b3c66d7600263c9a9c2910c31373c175e66a6d610564948b941c47e2f2b6a69d6b000f25fcb74534b8b68b04c3528f6a3394ca12540f070b81023fbe64287381b064cbcef6bb1141b26e8af983ef397409bfa955cb13e8a58afc2d5e9fa1b85de9d83e44c0b46ea49616d9e091df9430b434a70f9693b1a05d36b89b88cec733fe79c805bc61dd4a48ad610b15f52660e62e8c2f40fb0236cecf5ed5cb195c836de7d855c4f3e5857093843b289abd317b02ffe3ea1ee46caa9a6a43ffe80a1adfdb8c9f881f0dcfc7a343d9d39e9b0010868fa515cb197d021940c2b199b8d2f613b0d91c54577c7d1255859c4bc14e86a96cab6b7708095472b932d2bb5feec56c09ec48a0464dc9349860810fa38e1fc634d8c2320d3bc595b0a651f6a89a76efdb30ad42facd3809f7e5e61f56f165851e04788affa44855ca96c68de34557a6ecb2eb40c0067c4b0d0c80298dddef6f94d3f95f30dd1dba4f52fb1e2b5407326ccd1c1ed98e42fe6bda1b35259960ecfb47ac0adab8eb9f0ac87084c3a3767fe79736e2e6506b8a5ae0332730e130bbddd9964c9bedb5a968107ec55 0 20 0x9c00014730000a79400029e50020ef14004531500104d7400816cb0000a73c0083be000409e2406429ef0023d0a4004b2390011df040d1f4010157d004075f41d0207d004025f40101c7d0 0 0 ∧
    K [429,151,177,25,29,570] (291 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 2000 2001 0xc5c20a282dce3a16f459856ddc3c3ee6da22e54a59308ad58ba3e1508d859a809546bd0e6f5f13cda6d657a03f1ca7d0302640011a6e899aa647e375ff2a4045f8bd78924971c716eb519b7d55a0a207a39dae69c9d40f1caf78033024e74ccef6f5826f83e0d64766190d39c0e89d507bf7d7f076fd22b482efb8ea4224e4810b202a9ec7ecd6b6b2487653f09323b7f0af7d23aca760daa51012bb7178e01d0c1e6cbd37c3394b890db7e396cb6ea968f4c9ca00f565c48ee1073b019772b37f8964e703158563ce9e02a0639106505d766a2b1ee22599018c2d35ae3d67dacc94f3757ee434ce780f7d3f1af2e1fbf17ccd681ac3678a70c7aaf4337c75c39c78b96d9d53692b69378fb9f48f12ef57911d1653c3cdaf04f4543bf9fedef4e517f2cf474ec4f41db85a30a479a0f832b1f1d5351e17521fd0339e72248b91cec5b336e5f37c80a6bd3dc3106734215a71da7a5f887ed68e0527311f92fe5616e75633d721d306e96e26e4e507b3618c8aa3f63460aaaf825861cd38381ec0f48d070f40a01d926b2438c0b9862db2150a4989657158f3b70b5c 0 26 0x5c01c2af50000d8cc00051a50000be6d75c361500b0bbc000c221d0021732c000270f0020d83401c3009019146bc008363d0020d8a400452790011da6c0c1f41d0207d06c13df4010347d0e80a9f41b0357d004025f4010157d004071f40101d7d0 2 0xfb22e0fa01d ∧
    K [151,177,25,29,570] (429 :: 291 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0xa11c78af64b6e9868db88341ba971c606e68bb68aeb97cc3303cb4ce08e5e07a5d028c9548280f457df05e0a21fa2a85cc48d17e7cc05858aa990e65feb17c7d3d7004da73f3c615769d90fcfda0ddc64a5391077c7ed7aa300795e72160ced8b10c567bcbaa42e04c5364b66db6328f9e746885ac8fedf9e100ec36aa6d24233888b0c767c075f17e70bcba24fdf75f04ac38d1a9ca677f61f9215e1801e9e77996f0ca0a059d3181f633f5743f3fb5721c5d39da8a11b549dc7b504d923bf414ea710f3bf5f0b38a4646457ab226812db7f534f6cd30abffb9d6c9e06f67205a74d57d55aabe1b78e010421c8b9a8bd58f2e1f889113ef491075d161aa272a580c0302493755a552d20bcc5b89eedae2ca89bada19a46c24d487f504c9decd226fdb039bfc8e88a6de6d9204c53e139a022ab4afde7a0e4 5 11 0x311aa0236c00005f000308c8800c201605d0d3040d078010091e004054780101c1e004074781d0201e0 1 0x2702f ∧
    K [155,177,25,29,570] (151 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 180 181 0x8b1491314ec5178b427d3ddc7619f6083efef841b097d34b9ab96a2c5df5b3b3650732e17fbf35213869b9fd46f3fbf14e76c7488137a2a81fc255b0b6b3eb3ff587fc585b5ae6c9e313cbb74270fce3f00779aaeefa09cd4c7dae70428670f62055685b0aaba979f04d2d50f092fd64b3e7f9db3c1423b343ff6422c246d97961d831f1ab1b7cefcc133ccebdf23cdf2656e121f048efd9b5971714305a91cf7964c77105f26f7084650349b3dbcfff2437c06b048d24635df63c45eb28d317e5b6f507a6830234760e65660eaf8ee906b7d2fb29641f0ca37e157c521c4cae295e5672706efef454315d788f4be97ba7f1c7627730b9171394ade734cf819871233943e4b857f2b53145bc91281d1ee8bd1021f42fb68ddee8cd86c710e2 2 7 0x350000203000c040500103aa402c080d007014bc0080f69001010 0 0 ∧
    K [269,177,25,29,570] (155 :: 151 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0x31a03e0186becff7cf3af0875ec50127c5dbaa2320d4d6b3c06733690839eab1c0caebdc87a98815059ee3a8338fa9d68fbd2612a8a3d8b9a6dd5cd524a7d68a9b00e6c6c2f0fd0f22049fab7a39aba9671f456e2bde2e49d8f47d14ea37d15aab56c78a133d31f31a5e655882a1b575db42a8bb7042fe123b69b28aa6c53eba92a5b22e8e2a9aba275ec1a5a92d4947cab3e765461de3660a7a1beefe23319707a768346b08704c495a2def59929856f3692f67968ec6be61b8d9900c9108890e269e376e8d12c1b42667f6f2254ed78827210f16be8db24719bce89c36692c97d98878ae5d2e7c787904692302abfdf8ddd435f7b94fcac25a620776cddf679fb3a74b3382050c903c694589a6bf2a00d2f28824461d46fc46732ab04da2293d58579b9a1133530bd8e788d2eba2b4dee04c72d375498a0ac28421bbe164f9992da79384b58375660adbd5db615e5e56f24ae096fe853eb934b8be6a6bc2e4766f92e4b97790db0181fa404 0 14 0xd400002b70010039c00002650000107000c039b00000264000031d0021c42c000040f00201c3401c1320004006bc00804375d801c 3 0x5b01001d045002008 ∧
    K [253,177,25,29,570] (269 :: 155 :: 151 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 180 181 0x665642d26e2115e9593eb9a9ef444ee08a9cf81464a1a51890d5179228c5be3e2d0846243717f7c4666c587f7cacdcd6983ad9736a5e7fb6e5be593d05fdc656c82d0c993ab5ce11da931c83d1d45c5a732d59edb0b7e6f9bb960da49c4a9035d4f574e6dcad8de11f96722328ea38587f633e90429b2832538f3bd231a60304be14f809edb13296c281a9be31d4f807131bcd1034ed1c19a8582fc807e4d4b785e30d640cb1f3ed944dfafd3291c3001c6ea9cdc52eb3fb5c8547055162703e4654b203e73619496922d7832df9e35f5d88b984502ff9a8b3b24e5d6966fe40c7dac9fadb055927713d118cea60ea4cbebbb4a037d7b01be5a517524179a8d682dab63b899a294af8bc7ad8a06e2b4e633855fd142c01d229127eb278d18cf821624e 2 17 0x250000037000c005500b002740082b4f0020053401c00ef002004a400400995e10b4657802d1b5df0b4c57782d1b5dd0b46d7702d195db0b46d7682d1b5d90b4 3 0xfd00c0fc0020140a7 ∧
    K [265,177,25,29,570] (253 :: 269 :: 155 :: 151 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 29 30 0x1fac65bc4706ed524d14d2ac4f128b868b6eddf92a63890bcd3003e387815e9260a75e6a43e14e34008e506a75872ead670b2c9da29beecdea9bf67bb52dfd7066764d679a59f5f2ff9bda00a7f4b20adeb9ba86c107ff4af07c7728b54665ec4a7454a141fc72fac9468f895f1c3a927fa95f876c26a05d62693c2e84c25cabb97d50e608b41ab603c8e47f5fd53ec5882a63173435c7877688bb67bfbe699e8aada148e702fd3487d5981d6df2a0748ea9b6ef6d7c13b22fcbac1bba6b00dda9eea 2 5 0x1d06a0077400802c90e300e6578c07595e201d 3 0x1d00b02f009000006 ∧
    K [177,25,29,570] (265 :: 253 :: 269 :: 155 :: 151 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 17 18 0x271a96cb4358db7759e1f8e9434e2df00e7e73ae3962f287b502356051a493ec40d56d92f5af9c360107445b8eab67df0a2355622802f161bc671dd52c46fad6c608a083e344f52a6f84d36ebdb40b279cc7fc82b7e173f68d6ecf73835fd9f2bbb1aebb8544c178a3c314eac254dac10a59962317b5ad34123d35f7ee06d5c6dbf358e82fd5271f5391bd1ed60ed5f100620feb62d95ab46a4b3c7bac7ebf5a69c1d0740d1f617d82db7f34c2bbba7816fcc84e08f90 2 2 0x741a8015d002003 2 0x5700c01d007 ∧
    K [559,311,313,25,29,570] (177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 2000 2001 0x14924df43144b394b8350c38b7872090cf8eb171fd9a20358f839f2c4918b6c9cb4f7f4f3ef545b6fb87ada8a9fe2c891815c6735a8a6d6e701f67e77ddc2ad1df7992db3bf7090b9cda1d88e26e45f32173179dedc998c8035678134811b8a7c811f35d273d5797ab6322ef4d96c6a1ac929bf30b81d0613534a8a96f0781fec55f68507aede612a2edbf4732ae3b4146e6b860ec8f0bda49d45a35c7e24c0994eba2556ac8481df2b6f79e5fc1121a9f5e2bf46b7d84843f0602af5a4651dcc44aeaec7ecf7efe9434ab9e113c6ac3c34d0097c56dd6a07cda00d918372e2fc6a82e3a6aa137ebce3ed493f3b3f0df3488a7f97d143c90e16eb0cff11e6535b222220c37cbd1cf437e4d22e99af4e0d8e26a48a3f0888331bc794e84af6217040fd7cb9417c83a6f4ecb03a74aa4240891dbd9baadf5f73f37df01bb66cf4103f448aa79a898c0ebb86012b73433a02a3286893482ddfeb35068902b9a4a043af17e2e0ec8b463125529837a4cea133298e92fd731247a22405b4d516009bef1690a722e08facfd3c557e1e2f4a227a3dcb46b3777d3d1cf0252a593f029956ac13bf7cf40e467c865c 0 18 0x9c00406b5000005cc000258616303394368016500001a6c05c07c607704e6400025b00030057400806871ab01a3c0081de900b03980011c04400701aa400420595e47d0 3 0x10012c0ff0340fe184 ∧
    K [151,311,313,25,29,570] (559 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0x77df5babcf6a300c7b21048f082d3ce192660f53c08c0260d7e0b9c542c4aeccad18de587bb46242843ba6af6729b144a61cc9e32c6840b842f939f1f3cd9d5e17df990080561b012e222b2a8938e860b16574e1ed4810a10d90dddd3e74d3de340e53d0ca45cfe5b117c4c1bfeff173bf6523405cb857b52c914929d3e3919c04ff9eb76037db77513667953d46626f5c560a1c360ba0d935940e6eb17bdfcc6d940886529393af336c2dde7fdc7d5579223ff3ef3e799cb27b2c578f58e2d275273899a522fa76124bf1f93b4843ee7d0497a8825146c3dd5b637ba8e86437bbb94c3c85b533749a7c8f10283f5c323db241bf53d2c92510e46afe08adcba0a7230bf6a15eae8664673845d9b0f55bf8e0562b6a4e65c7ae5e8a33eb0a5027c1d656ab0d12e9a87eb7e4e0d5ae7acfd73f312cbe7cbaa502f558654b7ede9558baaa6974551697745f156c2670bee0d5567f17845662653f80be45d2d799f2a19e9a8683ae303806b7de60f18c0aea4236ca43 0 29 0x3502c0053c05c02e905a010dc02c02c411f0213c00808690050c2a402c086500000b1001c02e90010059c01431d70010103400811c90120060467c78010151e09468078275e61e09c0ac780101c1e06579478270ec1e004118780119e1e004074781d1a11e07408078010091e0 1 0x101006 ∧
    K [171,311,313,25,29,570] (151 :: 559 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 11 12 0x6c3e3abac0ef288d809f0b8bb9747c8efbb1750c505773ebad0abf4e2f72ba62a696fa9b43d4f26808e94c5b595cd2c4eb55a1e79414fd9af398d8ce4c940f332f597e562e529f33d420deef5040296a747fa02c5d9ac820ef27045ab34c4d88f1106b374a7f0c2f680b757e6906e280ebb4b0b6fac60c5fee1b8388c844c179a0a3ab55ab3f969f0d6493ca01885dbaea113ffe885aae72901ade3910b9eb53b2016700c21e027b43fdf82d97b4cdab80187be0fb4b47fc1ff46a3ace1bf1556f3e74d 0 15 0x270010026c05c00fa01a00264000009d0020029c014004d002004d57b802f55ed00bd57b002f55eb00bd57a802f55e900bd57a002f55e700b 0 0 ∧
    K [311,313,25,29,570] (171 :: 151 :: 559 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 360 361 0xe48f313cd5675251e31adb0aa2cdd411b938581016aa94a7cf3bebd6917709919abe6d2995ad6b099a73d5b071133132c3eaf3627a906374322434821a55032042636acf6bef77727d9b07a88ed06c3e8fb4d510ca803fdf058add2aa39b47f413722f8eb2fdc978068920f2acc6c9a70efc4a15f8e870187149d3fc1d127930ce589b762a6becac2ba71d830880fc6c11c495a7531833f31164753d68bf94ccb42351ef9f213b3ae2a3f5719db0c6fe5a30dfec597a84ec5fa18e6ca2b8423c3616dab312178156db1b30cdde1394105f8ba98d886dedf497564a3db35a5dfdc3ae67a9a11ff2c65d8ac8b8dc82ee0479e6b6300e45447e742acd6fbc4a5c3de5c13e2d67e675ed1e8e554a5250d4182abd620412b287a911751a0522bb896b38567c30b1023f7726cb72d55e3fdf928d76a485f7bb8c52d8ff3826073576b2b52ef0af60cba7d7980ac3fb1e7a020c20c6f8a12855ca251d0e4ad 0 11 0x2700101194000055b123121e80680819000036740081f220030423c0082227005005800100c7700b020 1 0x3008) ∧
  (K [167,313,25,29,570] (311 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 480 481 0xd09448b4cd4e2a92237f3c8fe3b7c0a60a26cb4e7e81dee56f34c1d4bf54c452dc073369f117f4a91ee215d246c0424f2e8ffeca3cfe75b03ed7557052281b38a7dc3e0bcc0f03d6ec9d68a7d80fe07774318ccf9e4150383a788ee0843d4e7d590e5be117a9ab4c548135e9b3c2815e0a586fb8dd9f58cd1c5dcdbbf2d5aad0081e6e9edb38574c0e672689c84ef2382b804a889d061115575f2c1a471d93b5206d2b7f409e7bf00fac7ab64d7e913f800e1f6f4643792ba5a4ca2990e22b060661cd4a489e58606a84f622802cc1bb9593f99d4850d68f4747b52b03f29a6524d1d1928150baa3e907e74b7f4926061cbffdb040927fd1096d9813387cd81789751d1f15b16a7d5f7340db028abb8d04b5f7b6709560ed3f89e20584d5ee8c73d53a00f5baa5df53bca47dcfeaed0bd6baac7620424edb4270e8c959b8d8634b8a5ecc719c25f613d024fff204cbdf0f4493848a7 1 11 0x160d80bfcc00014c90120235c15c0b0f0070539c0142260004013a40480c41016013a40041b39001029 2 0x30130140cc ∧
    K [155,313,25,29,570] (167 :: 311 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 360 361 0x3a652d7dd5aac2871e56283bba93b0e9708745a451862fdb26d44931ffaa384fcca6f95a869c84a65ddd02e098e75d3a9871936a584da797a082658de27241a7423c4e935de50a6514adc5ed91460e5428663bdf397b2c13ac73468b5281b3e73143542de95c3bd7ce35852c763bda21f6d13b16861990b812a2a5a39106532c75d115070b7f9f856756a0ff0e70843f4a0e9e17c0d7e3839160724fc23501f75803cd3d48f6da0bcc4e8fc2fc24c54bd34cdee7c5cc50f9aa5d42105f054166300ce0e86ea1717482f0f9d44e595db9c8e01dfee86ac3f99feddc04959ed314ca0ad0bab194d0f59ceee22d3bad4df8cc3cabadc4d8fcf4413efb4c05e954668a2c9a6c104f95695520a2b884e98238d054a6e3f4da3f8f64ac855a811c22bd52d3e6895d4ab8b9aa4642e461c09c509e2c238596eb93f7c56a807506bcc9d0fc0c805a428c79992e1d42064efcfe468f95b369313c0839c18c1888131a3225d67fc5eb35 2 19 0x27001033cc000015b1230156c05c09dd051005a4014043a01a0393000c01710000052c05c063d0f5006b8010016900b00b3401c172700501e3400801600040984801c24a9001033 5 0x5a0f110402d10301103000510201e ∧
    K [6,313,25,29,570] (155 :: 167 :: 311 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 12 13 0x2d22daec46bd8288ced07d279a7644e2b821e9b54e5b75630500791b70a3b5caf26a65d63034ed1cde2da77061401128ee85dae9eb149bd786571247f205b508b105119b5318525265f5662465bcfb4b2f38dc4cd8154eda518f4e05c894a161d2e28b9af07ab79e6ced84a395a8ae0ad01ada0a459bf565e70f63c92690d35222fcb0a191d457c78a96417402a632a797c55add01ea7397b6f51426667307083750df2cb1c89fe3 2 3 0x1d0020083401c023c0de004 2 0x2600304b003 ∧
    K [281,313,25,29,570] (6 :: 155 :: 167 :: 311 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 30 31 0xd0b207a06f1cc1ea748295de29423238841ec384a47e757a96448aeae01d47da01fcc81bf14309a815d652da50948ca9d5fe8d42afec42ef29af3c86927498222351d5f36d6a2c8a220ebfe1fd39a39e54428b95be15ae85f56ca5e3a3b33a6bab7aecfa270107e744a6dff39b9e5777886ba87db34a41823dd069198b1f61d5dca68533d8cfd3462231f5aff6f012f7d4a322b775eb406bd513e35cfa41366b6e58eb55e382eee785ca221a1a6e14472e21e229c5af466f946fcafce903dc6903e7773ddc6ed02840f2b1f9ef2430eabad7c2f2 0 4 0xdc004009705700b740080469001002 0 0 ∧
    K [313,25,29,570] (281 :: 6 :: 155 :: 167 :: 311 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 9 10 0x897c6289949ba20a579cb3d32f9910820f9ce8b68881ffe54fc4eba2c12b672bf86cfe3690f4a0c133e8317f4ed4c338ab649c90fd086da513d17784368f97033907180866b60664522c26852091d0f8988cc80e03cd82f07034b966eb9dd40f61f16e27d1f95fbb08913e48be3d02682b6306c4ea1c23cf8be82c8fb2407cf2c2351634caa54d64ad8557633 0 7 0x1b123003bc6b0008f0020013401c01e00040011001c00e1041001 0 0 ∧
    K [309,320,25,29,570] (313 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 23 24 0x140b4a37fd6a9bbaec676067153dc1a833f994fe151c1b1c47abac8b96bb72e580b4e3a73a74e507754ba69512a6350c4a8e803b18a74da58b34967cac1526b8b30fc562540d83beea99fc33d9493e19a249eaa447aca1f2bb113eb0b1353b01d8155e1dde4a9f6943df3aca60b6e7f4522052fb762c407cce02dd1739531f0882d5e28d61a423806f259ec8ed439ce89ede6745f60018531d1202602f302252cb99f42ef59a7a7fddfe2ebb4579e9ad5d3708561540e307dd3efc94b83751c1e4127d33c9dec459a1177011ad8382c5bd5c51d8f94d52772dc9f88e8b6ea200a6 0 7 0x371ad0047400802711ac009c57c805f15f1017c57c005f15ef017 4 0x108007107010106007105004 ∧
    K [4,320,25,29,570] (309 :: 313 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 84 85 0x4283aa3c3064d7410ce84ba25863780f3212b89e1aed2a1da5f6a57d739ebce3dfa55bddbf8c5d37a21aa1aebb82dd7c80d4e4421c437e021577c0f1568cfca469a08241fffaeb33f8e8b09e0a2f5bd5357e07f370dbf62e6cbd284a7f64850276e26c9805eaa1372f623aa45a84b34bed127494e0b40ded4ffd15559c0329413a1e2157e6e749ec180afe126a484ed99ab741b8719279b35785bee9f6c937be760bb8a0e0f53de8035eacd9d20f9362c24a374160757d82a310f7e7eba0e380723c7ea08f1c6ad9214f0201a42dd4355373af2b484911f14421868f0a6618882f6bcc417f2f2cd8d3a48669694b389d73ffd70b992560e73cb61ce7cec3c3aa85b1e17b79d234dee93b4d4 3 21 0x1d00202bcc208135200700be980c153a602054e9804153a600054e97fc153a5fe054e97f4153a5fc054e97ec153a17e054657e815195f9054657e015195f7054657d815195f5054657d015195f3054 6 0x3101610900705c00a03001800001101501b ∧
    K [320,25,29,570] (4 :: 309 :: 313 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 36 37 0x7d49307947b87f5c7a7e4ce4018e48ebaaa2fc1c91d08fd611005d4958736d769f5bbca8e4889da3befe73c86700da231f9e00f9994ea80b7e8f687581115bce907512fd7a41ee86d1eaa823426b81887e0bf49440495d49d2adfd12156500b95b6948134816e95e3e345820e30a1a9b05d17d54358f1cdcd1f6f6941cdef0768535aa22157bd341121bd27cd4a5cf126c6b9100f0861c0dc50b394486384995f5d5417db13a2d7c487c404f67edb8e9d756b067f73642a9b4991761f2382ce782a853cd3f280ae1fcbbb333d6a70545b0b6 0 6 0x6c65c00b203f0017401c039d0020084801c0201604006 2 0x5d00c01500b ∧
    K [151,170,25,29,570] (320 :: 313 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 7 8 0x23112890a2045c383883388f5224f8124b04952ee7caf1425ffa1e245261e455974a3c6471e242542f5fc97ae43f898e1cd214408ba25e595023a08f014ef408f5c3408d124488a444438916386a7389694f5e7c39656949070e246a40e1d085bf7c87f24fcc812a2e892245d95f124c61f41fc50f154888a7e7cfa1242c10e049c08f3e2839a8228e9f163da821434ca74e1c10f0e0cf95020898108247a6 0 10 0xe400400996070077408001d9606007040d001d46050070402401c10150070407001c101d007 0 0 ∧
    K [170,25,29,570] (151 :: 320 :: 313 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 26 27 0x9b936f72a4eb37c9b9f04ae160335c15676651c5b84f16d50a06e39ac77cdd5b384730531b2a7d711f4340ffebc360c902f4d4cd6dd2362d0970c5a1803b51626003d9efb6f43d0059c76c88825810f020c50fc5684c9d6e3045db8d55ce786817fbb7339bdd372e3c8d89ba2e3b985aee6ad228ac271670f108e2dd9423b005bcf229f4f1531bb2edbafe3058ddf102c20d7a57d8fc4eadba15c0f02253daed39c957e62a82b5e30fd2d7ce2fe7e1a393a865b7a71ce18e088916c005f9b3ede92cd7a39675ca8c1 1 5 0x1b06400fe8068025d00200e1001c03d2069001 2 0x10a00105e005 ∧
    K [153,357,25,29,570] (170 :: 320 :: 313 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 20 21 0x373be3ce308ae338e78423513f30a06c7ea1292b2306dfb49e6eecd8affbf674cda991095a40a567ba64da45dbc0a84dc34b26f001ca1829b9c327c1fc7cfa477d2008e727e95fe9d45dcf52ba25e4c9500cc78717530492d393331b7e86b0eeb70d9885e566f481760fcb5f7e53da2fd5eecc4c1bb985dbbd973cd30ebf65cb456678672875d3379baf81fe531b4e13e4481ee2fc03d0deb289a82f054989bc7d8c83dbf97298a5606bbba951a79f5a137ddfe4624d4c36fb805497c8d2428287d0dce4950ea73511272f9c878eccba5d16ea222b2 0 7 0x270010075c15c011d0020034801001270050082415c00b9001004 1 0x5008 ∧
    K [357,25,29,570] (153 :: 170 :: 320 :: 313 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 84 85 0x7ad5143fa1fed13bc657769ffca7bfdb5d2c509760697a57ed6d765eb0805f696588f91eeaf98af87849df6093590e2e5f7576c746b58af8e0bea4e38a2ffdf28bc4e635818e9a96abda0f714d1e37509066e9c0f282ca9b2dc979547f8d7ef6ec911115f5e1d0bde5c3f1425536a6b0b96b8d580f7cdc0b6c39a82d8f9fd03173246eb92693a6dece2ef99ef5a59dd79e0abc0ec7ef9bf4c03bf37a048fa3dce850ae78da40b0e64759bc759265a19d740e0cd267b62fdbe207b92d5952b83b353a5224ac0eb7e6844ae94a57c20c562bb84bd58fab063b52b844377c99083d43d6e5f9a8b7178443f85d232abb1bbc82b3ba5a6052c80dd48d5ac6b35caf3e1a11ee2c6aece20e4ac0994d2610bdd 0 6 0x5c01c015b60900b75820015d0020069c0140329001001 2 0x10b00100000b) ∧
  (K [151,25,29,570] (357 :: 170 :: 320 :: 313 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 21 22 0x1c75e73dd094345be8ccf3604f1a403b3da0b9ddd2e4370ced6795ef48cc806fd824e6d03437b5244f92e6ab2836678c4d9623219f938d5172b00e752ff64f22ead6f4ad8c79816bb6dae9c5326a5a53afd9df162e338b938d8e8f7df090f5e1c6388a5f7eaaaadb5431736fd95fbe13ea47be7ab957a47886ca3b5a164e0e26401f7ac246862d42f2d5de5a8b9513065796eba6abb79e80bb6f05035602a617c9fe19167ec45f90c8e735ace2473d37e07102a05ee8f7beb120956a5b9f94f0a55ef37 5 10 0x2c368005b0170012c4e00079001001040d0054101501504074055d02001504024054101c015 0 0 ∧
    K [25,29,570] (151 :: 357 :: 170 :: 320 :: 313 :: 177 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x7ce99bc865e96ee76abd9d7d742b7a9db4273e62788d05c29d6ea433e9d6b4b1ac72372ca66b30db563a637f3ee02d011bee1fa4ca01410286fff7491cd8750d6f2c8009c973ef950d7b42bd2ee1090173ceb367b9d854e12219ec517762d675da022d71d6f5275a18b45ee83ec3f0787bc47da3a1508505e83b333d8c61e8049fbda0742e5de0d43489bdb4f7b501ed193fb7a54d5dec245e937a395c8af2d0785205d1912efa58bc47aaf1833a7dbe14e85397ab251299d240425833032c283fb7a24710d76d304a507bdda801bac0aa8293505abe830ab954a85d62ab064f57e9470dafbf34ac96d828f33ef17d8cd32ad5460e7d1a1f3d0a244bb170e991b2d4afa91bf1ed9985ebfa5c383a26b955fdf2670a801a2d64281f85e9dac2309634751cc751c4f330c6690566d298f2cae30130c0b1bcbcaacfe721f1313e5abe143b9e339018a674b23649c530e477d687c11bdd5d2ac 0 3 0x1d0b50c84801c23040070c8 4 0x3010e00003c05e01405f01e ∧
    K [120,249,29,570] (25 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 3 4 0x47bd77c3063adfbcb24f7f2dcbbc103f03f5c8f3cfd0feb93f5b71c60c71c0f450df7c758b78b3d10870df447dcd4db1c4fc11429cb4d728b03dbab33f2c0fcbb534d39c3d770c32b15db0c58e38c313f0d73c30c104b1c72c609f2c7 0 8 0x7584000f50b4003d583c00f560e0038183400f560c003d582c00f560a003 2 0x10c001000001 ∧
    K [151,249,29,570] (120 :: 25 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 120 121 0xf37a2bedc7eaf385a89d26347a14aa92c9f20e378a154d8f8dfdf6aa22ecf60a5306e4fe9254046cddf93dddf8f2d6933fbf3a8bfc99953ee9fc8b18a822f8cd44b1dba9be7fa541d7cc0cee80d820564776b12d0aa02cf34e4070a27124af60d5ac4870ff4b0432f83294d729dfdcb04a8bec6166368f5040376f71802019702a7fc74eae29301b34b832142b5d9fb52b9f432bb8b10ec0bf88f8418c1d46fc9bd8868f04345aa0daa3290e951a4d0bb7c0dd5f05578672f435deb06dea0670c3965df4301f6375d4ff9e9367ab55840719061656811a78863888d304ac57142adf37497cf1970916faaa0a9ff07ecf5e772604145eca5f0c9cdc5a0efc73fdedcb45c92f1aef6b06bb7da553913cd6d700e810af9ca674f5a356d3947818ae868b06823cf846bd36eb 1 11 0x2900502fc000c00d50e500b8800c018601a00b040d01e01015078040741e1d020078040241e0101c078 1 0x10d003 ∧
    K [249,29,570] (151 :: 120 :: 25 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x23d1b6ff2221278b444436bdb69c4aca0be836c8bf582a78e1b302949f2d4f4f3ea05f91defb2db6f60d752339b91066ee7534a9b7f0f43d26a8b708f106e36ecb9dc5ecc898b07536ee3d094420bdd06d0c86cbbf2ee2a7c44cfcda4f997810a66cf8b38a3ce596a1a005799e4434c3af53977322a88261b0295edd763477fb54b3341be8cf94f9a405fe37c24f6299b1a61f45af019683f4a2ec5f0eac7d7da4d0bbbe03ac685f09e1f6e4be79abc419fb43c0ba49987b31a8993df69adc2d127d2c69dd850722e48c604871d120cad2f4373c5686f633a4f900765e963c380b6fe968b9eddcade0ecc55f08c4f913122e7e65649ed7941818e8f7a2252b3e06c27dcf3d0e63fb46784e434b84883fe9d5e1a50873155a04c3d56b30603639b99ba1f61a51fd1ecf7230c895dc8ffb214d4295b9eaaa707c12efd1594d0f5370da277b2b0b1e77f4f4d0a74b996f98da2663eab7979b6ada44bba84f4ac46a5e86ee74 2 9 0x35000006a401400dd002064a402c019b6110998001001920070421001c024200702c 7 0x11100611004810f03900304200006105f30b10e006 ∧
    K [426,152,29,570] (249 :: 25 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 15 16 0x1223f11418f0f85210f6132112f1e9f1f171f238fa820ff11117f07464117162f77d60f371f77d7412f2ca0ff214121a1373f4e7f58811f5617171f011f1826172f0f771f21024716081f111811282857184f1729141837081f671240ff4811184e38068f0f0816710f4629113f2f17651641677f723f410131062f911188774f47174fdf6f22311846412f084f1f272271684f0f2f460407062776574f1877571bbf0f26191707181f18081418072708 4 32 0x6c190019d0070016c2fc005b007001d420c0182195007082f803c20bd00f080b403c20bc00f7446803dd0dd00f7446403dd61200f082ec03c20ba00f082e403dd1b000f746bc03dd11800f742c403dd11700f7445803c209b00f7415803c20b800f082dc03c20b600f746b803dd0b500f0426803dd11500f 3 0x11300711200602d006 ∧
    K [152,29,570] (426 :: 249 :: 25 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 24 25 0x10a757b5963c63c817e6fa21adb01e5a2fd12a000459ec1b03967bbb8ee63a91ccffbc117c86a6f69208b43e6e27a8ea60a620f0366e27b41250573aa6761f6c790744c12bd1f04b57eac65d51d134329b77aba8cb4e092f760fd26f30c4145a360eed2fc051ff232af81e6ab8856b6bf6ed94a780ec3905fa2fb68e3da6e9bf8c4b88beea24b36cfc2cca2b60faeb42d0e55ac54713a303b64abba931fea4766d54366c8dafec3c781f0a68e13f02a9691d342e34e7e1d8fcdfa4e62081648ccc11a512d9f610f2c1a80a4e 4 29 0x1b064002d418000f50840028049000820be018082f406020bc01874374061d119018082ec06020ba018082e4061d1af018742c4061d116018082e006020b7018082d8061d1ae018742d4061d115018080b4061d11a018746c0061d1180187445c060209b01874158060109a018 1 0x2d002 ∧
    K [246,29,570] (152 :: 249 :: 25 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 9 10 0x141afd527c4c196cf831714ac98ca10ea7f595386b7deb9457975ffd7d3f281ae895ee728ccacfc8fff3fb7b59472c77fe06021d44aaecf9ddf3472ed81075b606b1fdb4f2bab0286282a69ac9a60e772b52f239e53e617ea8566cd0b336123f23b7a7754334f3b57ec5f5aefb34c0adf124becfbcd9dcefa4a82fe9cd6bee8bd5d4c9529f6b67c59f85fe812184d1300888534f 0 0 0 4 0x31008116008115004114001 ∧
    K [145,29,570] (246 :: 152 :: 249 :: 25 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 4 5 0x1dbc7221c697d5262356e901bbbc8d57a8c5ab60ef0a2535cef8e872446225eb1f87440343abfa80271baaf24d28cd94e0480e6fcd15a814c0c204f8bd784e84a36e22c864c8011475c7d995f2e06f127099335d7e33d577a8fa39b7fe 2 0 0 0 0 ∧
    K [29,570] (145 :: 246 :: 152 :: 249 :: 25 :: 305 :: 435 :: 316 :: 433 :: 325 :: 14 :: 12 :: 546 :: X1) 360 361 0x14659d4f6a3b5745f5de38049b539decd1c829710b021901e2125d3d95931e0d72762b87cd3d8983f8769c96df205fab527f5ed20c76a7fcc80e416168f7439bb27574667bfabd234fee9eb8f1f113c4afb68c49bbd925da3d50209873c8f113803d7cb2131057f901574a7e704ef78e0bf802d127186608a362b1f310e006289e630b125def4c36847228dd2422749462a9f1a4c8ef616e14046cf602dcbc4453b9a0466cbaa95c98249d85ef1190fff6d0c9e59e52849a927a84ed0b4860cdbc4d0e4d47cfc030ca13f891f43d3fcf950c949ad1a055247588bbfc0787dcee336ceff83ceff3c629d239ea20c444ecd821a4567958c63078f212364e400f95a7c2afeb68004ab34b52d675eb5c81e67ed8ec9f3c2f8c86dadac57e707148e1265715179ddd187d418a6586d1187064284b72d 0 0 0 11 0x3102c11803c11701d01203600200200802f01c03700001a01501d00501d00c01a ∧
    K [27,300,436,265,570] (29 :: 14 :: 12 :: 546 :: X1) 12 13 0x59d4f802b2e82313802eef636147db0b7a29522ecfef551d937a8f26f18520af26e40ef45af00527ea68560301e900b01e52fefa04c49b58838a9954dc669c0dd2760145848ad0eab355c085c4539ee35c70c44cdac8da74df4aa5b389f5cf4663a4bbc0961da17e7c116bc479a4bf8d966b710bcaa270d94759ff37ea0c61d7ed5a0dd528d012860ab1ad45ecd6621b48d5f5957a69c0cac6e28e943c5bfb965abaa1f0630b5132dd0a135fb30b6bee189d8d51ae0fb5008b2527588ce6a54c67516a3ad1 1 29 0x1b064002cc208021901f00c8d898033362500ccd890033362300ccd888033362100cf5880031b61f00ccd878033361d00c6d870033361b00ccd868031b61900ccd860033361700ccd858031b61500ccd850033361300ce00b4033802300ce0138033801b00ce0020033801e00c 1 0x119002 ∧
    K [300,436,265,570] (27 :: 29 :: 14 :: 12 :: 546 :: X1) 360 361 0xd1f8a340e7ba41c044d2150e68269a66a89514da99da78337f33c5360ccfede2c0501c65ada60c49e9090247174a1eb65c947cb2ef6ae7dd252427e057a42a9bb7c88a9acf1f1205c2c5466d350d6cf2b3440861a86b4c9bea7ee3541105b5a15d609a4419117333ffafd02c002442772da5734157da37ec2238b074fbfd830af71c27057a6a5f433095a2f6146e9af83cfa79ed5821fd725dce86562caa9340d193bf0548d1a770e7bdc6abbb8b4f5186a858fdb3ab824d78e4c3f1c321896497efe8fca72208f31ba523de435c3c54d4bb0a9556bddc449bf4789daacd93d75256c488bfad50e3cf5d4a412e1d581fc784ac34a26515156eed7d8d46b033d13a1b55a610199a36a2ac56495f924d8ac2092b1a44018771922c07546fa80e6602c7bf266cfb1299df9b419d6ed5cbf261abeec85a1587e02929bd97ad463f4195987ecc4d5c756a05d62991dfac1b779e3637c339d6e3bb7519c8f9f47d503b2ec05341e7 0 10 0xe0134271206b09ba000803b802d168e008c5a3804e168e006c5a1901f168e00205a3801e168 5 0x11b05106101511a05401e0690600ab) ∧
  (K [152,436,265,570] (300 :: 29 :: 14 :: 12 :: 546 :: X1) 48 49 0x32e0cf5d5b6b06cb91e2618feafa68c522548835924e62eef6ca1b98708de73f505f0a222034d70d45331d9ce399318c8afc9354201c3a73887b40b2abe496b2cf7a9a9bffcdf1048cb98b7e69b5fd4626b3a62bdf673a8f74fecf110233cfd93b3e41be5e381bb9937743bcd223a503364a2ebecc259d88fbf0b1e4c9ac29674d39e5c55fa8b4b8725a7e82d0fa90e33193dcdf0c92766318341e6012b4b0d02c632f1282a7e2323563feba75b3fd6d317debe0f022429b0ae7dfb0cfea2a178f2b1fa5822dde4666f09dff0615c53ec07ddd4f4aa363f1a7fcd00edd9c7758449cf04dea4e6f580d67eec9e7cd7954617aec56e59352c793f4e3bd7f6ea10004902794d4508d673fde61ec00 0 46 0x6c19002b80670097002c00ee63a0038446c00db0bf020958e4041c005003098e00c020be030098dc0c02636030082f40c02125030098d40c020bc030098d00c02633030080a80c21632030082ec0c02631030082e80c02630030098bc0c020b9030098b80c0262d030083a00c020ea030081640c0862c030082e00c0262b030082dc0c0262a030098a40c020b6030098a00c02627030083200c02006030083a40c0202d0300826c0c0109a030 0 0 ∧
    K [154,436,265,570] (152 :: 300 :: 29 :: 14 :: 12 :: 546 :: X1) 40 41 0xefe08cf79ac7ff9571199c57eab32e2c0380a1752518a86519ab7d1945e6e9e66963093f1f87f1af738af79f91885d2e355008d6ad45d4380aec730a5ce7f6e70fa5fdc8210baf3eb198a5591b90f573e51b89bc14ffcf0cc241a75c63bb2cd7fb915cee5bf8113deda12014c5c70b64251104eb15eb9010467895ecc38cc3972504958ebfccc90498778c06dcac94ef05b91290f0ef95d52a758292367effbfd3536501f1935f082ac6107c63a27c17fa12d53ace37f3981c7d4d415e5eee1259507e77ac2882e366eb70a7979e899613de6078f5e967a67779c1 0 7 0x191370019c30400ba0000058c0a80a04035028100c00a0404f028 5 0x11d00106300111c005062001001006 ∧
    K [436,265,570] (154 :: 152 :: 300 :: 29 :: 14 :: 12 :: 546 :: X1) 18 19 0xbda30265c0425c3af292bc3d5d8588bc1be5480b5927c6af33fe7a9d64aacbc1edaf63a492c60564ca86a757ec90d6487ea5fba969ea474306e65b6aea0e5c9aaac89453c3152d834715438791d2a72d105141660d93d8be63cdafac8a4b7da5d429369a30e4687d9a7d784969f18b8df834253476c38b7d5cf481fa26e1ce3c37e6aa030c65b2db0504862721c7070bf4302d920744a4bd2c04b4509d38ac844758d7916af2a92e6b116cd6ab54d6312dae464320 0 3 0x1b06a002bc0080090189001 7 0x1101211e00206300206200206100203200400100e ∧
    K [59,265,570] (436 :: 29 :: 14 :: 12 :: 546 :: X1) 2000 2001 0x21f718d8e0e77301b2e5ea07d65a1b23cc228bd89f42ef4104c60d3c2b38ff8ac92a04c15c429c48344b76b98c53c0ae520911e2d96910c7c46a81fa243e78c9c63204e447ba210880004b966e7a05366c0755d7a21815979aa7ed918394baf7f4d9b97f83057a527b0f951306e8314dbe998633f183fb645d54a5629244d2f8410ee50a785735ecb7fc5d17f2293f29f131ba5efde74a47e41bf6c5d4ddc331c1e9c9bb0ea2dc6916f78eaf3b3ba78393c77d7e935d6bcf78b66d19521b2c7c3d029b5d006536ee5a878ae4a501343cac85bf58dd6e9c04957eb898d3743300d7cc576667f5c24e9ddf733a60a9841ed84e6699df65177dddac1b876a8d6637e07da84be1e368881bce1c4ec262446a4298526f0738d3fe338e929d2982f2031eab0b754631cf87f85faf2dbab590b94d4d15d0d1f2824641890fe2165442d71b8747ae0dcb5f830ac6754fb3acb79cf8c5f5becce9e98e137f095180e308d1da2ff11a78698d3f04e0790b97ac7eac0d4cbb17ae8a2881625d9a86e32c371375287a47e4ecc0dfefa5dee6f9feae1cfee5312eb1245fff36662b50810ed1aa73c81bd86f2337675 2 10 0x2c5f003e712400fdc00407b300002e3405c07a500000f4000c03ce00302d2c00003ee00300f 4 0x11f7c106402802f01e00100f ∧
    K [345,214,249,325,265,570] (59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 16 17 0xc714046225363408dce5ca5ad6e5a3095a4236a90bcf909b5016d24252b9405113f9899a99e39e0ed052a3f0e75e96cff50f2dea9fef763e3f2d1bbfac44122aac4fad6403e6b51485b175cc11a1f0dbf75f13dc094532684ed42ba1e5e451e8786a7a72f7bec67c7763de721385a459b5f0e420318c6ea0ae6c872b977506709beb3cb554a83fd954ba68d384a3998517247e0ae6bc23d3d58eed12b55325e2cf2a9a46b8fe920fa1e6e70162abf07caf62 0 18 0xcc00000b9078005940000179005005ad8f401571b2001486c4014463c010118ec0433006010cc0440433009010cc038043900c010cc040043300d010e0020043800a010 1 0x120002 ∧
    K [214,249,325,265,570] (345 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 20 21 0x19c2e0b3c3d46d51645fcbcf391e25975dee4a4f96af31db664ab24a54cd0702b6413c44ed706fb0ec960f5b3f5e60a7f3936db156d28789687e3e10bad1352be98f6625752d59dd39bf606dcd533effb96ee283c8a8f31d06b28df1e7552abc362c4154854e8c9b768461f9d16980da87ed5734f50c00617366d5837a1843a46b23f43bf8411b4ae658083d1fcb912e7db21edf81adb2cc6d90443c7d16bdb4d0fb33e6c64541a371bb8d53055915bb5144ce54da255908bf1c0618f3d2c10571c19a 0 14 0xb0210007502c002486c400a50000035c6c801b3006014cc038053900c014cc0400533011014cc0340538008014e00280533009014 0 0 ∧
    K [177,251,345,249,325,265,570] (214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 480 481 0xdf7c4d7df3aef05242c78a55f69a31af38fc45d2ced99abb7c4f717ec208d2477dad135c53c2c91e8a398de9c8ee998c9181933d078ff2b3112156119aa9c6c326306a0c60f7f5ccceb20a0cd173bdd420218ce846829708841b2328500d4ab74c09fc4b4352435bd52558dbb413b9bc746be2a93acf2b6ec91d874fcdf8c278e4d1e427a0abef06adb137946c5ba8e6d9ea2b49d33bd01a29ca33beb4c84094beba1882684a80d85d04184885c6f5bfd127b2c8bc22a53343cb5dccf3152e1879de2353b91753ee08a06b0bf203c1488540552558e0e0803ef0d33263c9d4c7f9d263657c9f2c0489d9d9f771cf4d0df12edb47b7585bf9e746756398c081b13714c6675d8f17b694093f2de27eb1ccb1589aab776673798f2562a1df2cb48b29368adfcb9b5105164c624c0173be48973047e39f0a5de0d1588d5ea196ad1d8 0 35 0x390780343405c0a1500b006e401446190000728800c0f7900b072bc00828db6481e06c120781b03d1e01991c781b03c1e06d918781b0ae1e06d914782a6441e06d90c781b6421e06d904781b6401e0cc01878200951e0cc044781b63f1e06d8f878330091e0cc1e4783300e1e0e403078330101e01824c783300d1e0e0020783800a1e0 0 0 ∧
    K [251,345,249,325,265,570] (177 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 8 9 0x3ed1a99090a2ecd191306947294cd78f3378fb1b82f1127bcbc7ced349cda14ca0d04904689476c74e5c106115f70616ae83325cd8bf8ec1eafbf93be9b50359f9ec078a0fa45f66473ebac7243597f9a069d44c7febc76854be0a7768fc2f2448e215f5420374b8fc330d641680f2fd7b8046389073e8ff22e6af534d251e3700b9d54b9624ae2750aff9332ad6 0 15 0xd0170029c014007900f006cc0180220095008cc0440233009008cc1e4023300e008e403002330100081824c023300d008e0020023800a008 1 0x121006 ∧
    K [345,249,325,265,570] (251 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 720 721 0xc2179f21618329fd485a02646604fcd8ea7450f3f15b4081b5f6067af6d4fef8ac381afeade76dd0a512f4dbbd73f8888ff0c4036ee81e3b687db7b265be07038be776a0a5f8038e6d017b685b78dd9109af7c7f421e355c53b7aded75c99c019f7299467726d7d43712f5788f64e304593f0b4c7ceca45c3d782ed7c93040593d55badeb593179f82108c6a24ad9c629e47a7bc77a4a94a07b158746faae663e8d6274a81af14f528f35347b62c03e6e03641e202f88836a68414f39e0b6218dd979aa8ba1751daa28a6b09cd4abdd2e5d037d9831a386ac9deaf1f749f8fd24863e4d9b94d709bd88a05b8943111763c23324dc92830978b591faf47007fd13e16c2eb9207d0a8ba81636559a78a19b3030105af46e246fb7b9b22bbeeeb2e0b698a71c2d0a91933ae626ae91baa1521d37728d48feae12d359c675f54b62e1575495dc6609e68a01fdd0ba013ab85df1359a325d7d6a329b419eeca6800e2b6b175a66799bf77 0 19 0x3300002ee41e0018e003016e46cc01b00030059c01401b900b006bc00800971a9005f400801330062d0cc038b43900c2d0cc040b4330112d0cc034b4380082d0e0028b4330092d0 0 0 ∧
    K [359,263,249,325,265,570] (345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 84 85 0xdbb0b6aa78be771af19f3f1b2d2ff40caf51d40b024200903fde11dc34ba85195321431ccd6adde73425c3405fb59b96d8c22eac22ace57d79b9afe6d58e336d576d7ac268c33fbaa0a9d1787fc064500de6f0ddd692c9ae9d53c37c54d2c036db3673b868185587fc721df4062e4b19480d6c6c2c04dac346169948ae99708ad97ad558471321971e90e5e321d15c1dd7a56b53bd0ef0fee7d3a1bbf9f639bf59a7335423ae6f67e8f4b7f3502735f7cfe26373d0093e7fb4b4b04616bb0a03a2c4e745c6f4d90a67cc743875013e896af52ed2d0d6b6e8bbc4fecf4d9da818f44ef16dd3b0cec72f578edcb2ef896fae07699cad7d2b847fa6518cffeb095f38710fe6c911598553202b87cf3b625e8335aa0ff73ee4deea4c0c9f627c3617d3b8fe3ef1b735bf9a95f28b77e544aabc6c7c69af490 5 27 0x2f002002dc02c00b700500364000005d002001102ac0121002001cc000014b0000013405c00a702c004a402c0079005001940b0007900f0015c31015330c3054b03081533006054cc0441533009054cc038153900c054cc040153300d054e0020153800a054 0 0 ∧
    K [584,425,263,249,325,265,570] (359 :: 345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 1 2 0x11b4214b42148da15bd633942b58d73dad67b8de14acab29bef2cea6f7d2d4d4e31a523685650cfe11842109c69085e9084ab1962bbd6fd09526fcca5a9c2d08f7b19e690dbfd393e30b5213a5611cca12f4a769c25 0 29 0x33659001519600073657001cd9580073655001cd9500073653001cd948006c651001cd94000570c4001cc30c006c0c2001cd93c007364e001cd934007364c001cd92c0073006001cc044007a64a001cd9240073009001cc038007900c001cc040007300d001e0020007800a001 1 0x122001 ∧
    K [425,263,249,325,265,570] (584 :: 359 :: 345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 31 32 0xf8fc8c7f6fa24be1f019fc7edf14a7dfe250097c7e7f2f9ec103f7f920bf42869fd7e482f98b7e50048e890892fafd281f13816e6f47f903c1ec5888803ff22290043f0bd388c9f5504c7e2f1887c7e493f87d5a5f0f8ac0c86210080c47273ac7e1f0f87c36042a8fc5a031987c3e1f1f9883e6a0f87c3fbf608fcd425130290218288cc026e110fc46c31507c4204738907ea7028fc8d2d30d247ebf13889907f8f8fc94e12fb25be3f0397d48440fa7de26213bdcc25f742084462441c41ab54f8688a6e078280219040fc5ebf130105c3f1f908540921008feb53b934ce10050282a280104d9e0e020541464 0 21 0x3765b002cc000005765a0055c000012e0040044403c0131000005e402c004f00f0095c31007f30c301fb030807f300601fcc04407f300901fcc03807f900c01fcc04007f300d01fe002007f800a01f 3 0x125004124002123001) ∧
  (K [136,263,249,325,265,570] (425 :: 359 :: 345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 1 2 0x9c6f5a4a148d274bd633cdeb493eb58bfd7ac79d8d5efa7212dcdf68ce1194f3095eb1cc21086a1084694843b8acb50bee727c3afaca1e8ca3a976339d6cf8423f93e1a876f48c6b7aea31cce9 0 18 0xa59840069660001a597c006965e0015c31000730c3001b0308006965d001a59700073006001cc0440073009001cc038007900c001cc040007300d001e0020007800a001 0 0 ∧
    K [559,263,249,325,265,570] (136 :: 425 :: 359 :: 345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 10 11 0xcf095eaaa1c854860806bbb6deabe4ea731222f564ae844a5b7477ab44d137ac444305ffb74cc4a2660bef9540e19d175370767f1a68911f2f4f8140ae9eb832bc00de643f46f7a54fea2940f3d2fb825ab50e778f7d6a8c0060cb15eaa3b363e99a29d2dd533300009f548501e0de04256bbecaea5b79cac822557030b24169c6278d36ab8e7f41fa34abd90a0b2bb6b7f772ddae583661412902f0c9c417493e8ee48d7c2 0 13 0x3900b002cd99002b366300ab198802b300600acc2a802b301500acc03802b900c00acc24802b300d00ae002002b800a00a 0 0 ∧
    K [263,249,325,265,570] (559 :: 136 :: 425 :: 359 :: 345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 25 26 0x8de52155b8551af23b4c5479ac38166e21c9e0c93e03965898185c61cf0f6dd16ee590e048f86766fb8865c7c026c9d086c76568adeee83ee3bd69f43354588cea40420ac8ba258540e02f2c13050e3794d6c34620eaaac3d949b570fe75b297890ca395cd55b0ddb5737628abe3387192ff551f8019e9deec3ecd46f5684f1dde13018c7e87a6d7869c740bd417f40a47f1a12479d68ce5af547bef376d556f4467489c94ce43cbc45d49fc91f681bf8396962fc8b8770689502cd70393b76021c1eec2caead5aa1f9abb8a887761d6e1157beefad7ad62ed7af3 0 14 0xbc008013900f0045c31006730c3019b03080673006019cc0440673009019cc038067900c019cc040067300d019e0020067800a019 0 0 ∧
    K [277,249,325,265,570] (263 :: 345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 40 41 0x1f5a17afa5b1b427bcfe221956f8905c392bd57193eb609d59368b218c07b01d663e1dde2cd6101a0f60d0a69b87cc0fb182bc0470a0d623acd1d86b06f2f3a17cf32f9d6e5a80d97be32117f09f8b7fe620ce6550c45863eeb8c688ee9c593513f77b8cc72867fc464d44ad4d28e9b1558fe71b7972551c007e7b7affef517f49280f5c1340921ada562d28c2c1fbdedfe963b8c0560c8a9926643050ed7dbee1a365925dbb7eca319f26cc4ef77c14c24585e091a67503819220c81a8eb490a4d728617b2c1fc99829500fb39d8f4c158b0ad824e491a8ef764419b32b3c1995266a59409b50a10df5dca9281cca43597f8cef89378cc1f 0 15 0x330000037000c00ce003009bc008020609f003cc4a00a33127028cc0180a20126028cc0380a3900c028cc1200a3300d028e00200a3800a028 1 0x126001 ∧
    K [561,443,249,325,265,570] (277 :: 263 :: 345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 7 8 0xefc907231d38a0e1c11f2a1d90d2e9cbaf461c904363d3975e5c38121fc51f2e5cda712dcbf90c5d79f461cc91de5d7af187d4854e25cc312bcb824e5c2ae1e8578d141c3851e9e58d143408f0e107b40a56e821e1da3f0e54797361c397be29b9c1e6930f82087bc0e5dc8c1a4911f3e04c7a223c5872ee97018e7ef91941cb972a481021e0ae0f0e0d51504a60ca01ec29f7894ea70e28a8f4844a9f0e464a4063ca8264147a2 0 21 0x33000002c59bc01f166e007c59b401f166c007c59ac01ef66a007c59a401f1668007cc01801e0667007cc04401f3009007cd99801f300e007e403001f3010007cd99401f300d007e002001f800a007 0 0 ∧
    K [443,249,325,265,570] (561 :: 277 :: 263 :: 345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 240 241 0xece0a6873d9572c32159a989dab1974e23009cba1a70eb1fe1905463713b206fe65bab9e9673a2bd89dc2e744daf1d5370b5a37b0f8d73be951db3c79367ae516d2b07b7639a52e01dc720551afc21b88b684be093f7d82fccc80f54a709ff12abf80d353240685166d09b765626b0829de68249cc9e74027fa448fe0072056ee4f382f0d71f5a1a706dd3e9dc8f524237e5edaf7a1cafdad2ae1848a420cf8722e6736fc49a336fc7a35c5c66bc9e2b9d3cb875e9a930d3ac3fd425ae145c32e87bfd1dc49dc94ac41b6ce75f8992e258bc20f592e635bd523f3d360384ac3301afeaceeda71a0bd2d143f9cda66f9c4f14a3b1acfc64bf5dbd78e9abbc6d4c1a709ca8814763097f9b7bcc331a6d632fb3180b71d59608053ec3541d64c0b603f1506de2d7cfcc615017de2a8a60b5ad7cbbd68ffbb22abde0bcd7f9bc841cc032c 0 13 0x17007020bc0081e0e003002cc00000b30060f0cc0443c330090f0cc0383c3900c0f0cc0403c3300d0f0e00203c3800a0f0 0 0 ∧
    K [249,325,265,570] (443 :: 277 :: 263 :: 345 :: 214 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 12 13 0x1401a0f24caeffd71d2fee2fc8b70c3d80e7a0716604f8d2d7f06d4af3e5826df8cb3c0acb4808e920817e2238c4ddde0a5c642c66a4e2472d25482db27576e6151c6675b7eb22942f9d22c5be669667207fa451b9da807d9c3d62ab4b42a1345b3fd282402b7886a836e58f8c3fa23a5584a8ce562b34a5e074b1420e9e03b4cc68bda449107fb2fb1af268e255ef5ceb977b1a4a01d5f8dd 0 11 0x3c0e6003f037800b300600ccc038033900c00ccc040033301100ccc034033800800ce0028033300900c 0 0 ∧
    K [260,325,265,570] (249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 120 121 0x75d5d68c98d898bba01ce34e5ffb72ab7fadf347c4a1646afc82d98c7a14618dfaf884e57913a06adce04367922bd786df001a222210f42661c104a1320617f6d7c122a1d3a23b8e0f6069bb76f4160ec2d02c57be685811521993133a68d432c493cf6d780c32557ce1e7c308caed742aca0b618442798f0bbb4b7a6589d61b7b7d2221b21f15b7eb5fa6da27c565f5b7947b92d9f0ec018edd13155f3807e71c4add531e14f7d0d7e5889b5286d3072e650f658a052c1c711b5c60bee45f81f8f2c03078ac49896a35ecf9a5dff7a108b217dbe2a21a6fe06d759385e858f985114d10f2353c42f6ae9211919efe7db11097fdc6d0385d0ab3cf7368d6a10e88a9a095e6a80bae9947288710654bab543d21c178a1687cf835bc7e16cf9e2566311ff3d0140b2afc9fbb1dd03c4d753e516 0 17 0x3c0840041062004c60db01cb80680831002037e8370036e67100bcc0181e3300e078e40301e33010078cc0441e3300d078e00201e33670078e00281e33009078 0 0 ∧
    K [138,124,325,265,570] (260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 11 12 0x11eb5d0ac8c5a0e9bf00af17dda87d7f39e19d46b3f4a8f05fddeb07edba3b812f78efc5167291d2e076bf7852013ac715f43e536a040fb8beb8767b34b64166dd712eaa4d0774915f37222d71444277fe738af83548e95c359e46a727e4c9749eef895cc86546c1da564ffd10ba40a5ffe475e723c091d5c5e59f432557910c74cf182daedd9cf1003a2735815c9180155fefbc46cf013e4204acff2999ce0c94078a851e9b63c3315febf55a05f79d25d4ef5c0aeabea5d4b11f6199210870b6f1b365 0 21 0x3b672001cc00000c00030066400000a100200200010007900b001ec6e002fb1b700bcc01802fb1b600bcc04402fb1b500bcc02402fb1b400bcc03802f900c00bcc04002f300d00be002002f800a00b 3 0x9006065001127001 ∧
    K [124,325,265,570] (138 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 120 121 0x30685709cb5fa5531a920de469b52bb82683882476bd48783bf82fec71348cedc50a340a165c677ac3414031c392ad514637137027acbcbfbc08615596f78bf910eda3d4b684d7d58697be0de1feb8820fdec9883755455de00671462d3ac1593249f4308cbc3e47802d67032186d967bc5fa72c42b0dfb532df32877a6607cc008d809eea21742f37d2eda8fb38b9431627231161a6b6663854be3e8eea891049d2f86fe0570e339d1a7108051531aac5283b563b8801f5141d052e934ecc6b01ee29ef7a24c6c8fd713c5cbbaad6107ef1c1ae5d2328f40df139315e1845a94ef6e2306967c4dd3866dcf3d2d4b7f56207cc503d76ae97253df21209907a2320779fb77c9834d80558460b7c6da642c75d4da9e3327bb0f14b89db4d1e30df1239f0500c563a927e680eee3365e5b292dbdccf56e3ebccf68e0ab31d3fe7588f5bbb604037 0 18 0xcc0000dd900000b38010092b001017cc0181e3300e078e40301e3b1b6078ec6e01e33010078cc0441e3b1b5078cc0341e38008078e00281e33009078ec6d01e3b1b7078 3 0x128001009045065008 ∧
    K [311,586,325,265,570] (124 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 22 23 0x16059f07f198cd54e2e712bada6dfab930a0dfc066d64cb28e76a13c64fd44772ee7d8153b384b24fff08787ffce213098e609c4c8be053450e30489770de8d6e5bd4f50b7e4fccf44a8e0d6c598c20ce4ae1e3da6a6305f26ec7c3fb903445f415537e1a7c21a15dc32b77345a2252f8b3c365471979f2484832f10348be5914422bc4ded436259a9b03c520e2defc46d67cddf5b633e110bbd3ccdb77aa053578e1800e7be31e5319fc8312bcd751066556bddd51fe4a977946c6a4d0caa63942a648af8ceabdd321354ff1 2 24 0xcc0000259000006ac00402e5006016cc01805a5675016a802805aa0080169403405b30110169404005b3009016ac03005a500e016cd9d005b300e016e403005a5009016cc04005a5011016cd9cc05b300d016e002005b800a016 0 0 ∧
    K [586,325,265,570] (311 :: 124 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 20 21 0x1b40b46182bb10b9b3f1f891b2823d2d0f3a354c93fab97b6695bec1dfdb230d62de4caa56927858d8ac998a4a845f33e35f4bbf5fdf959819e17507501423ef121643bd025c07950d515c8be452d562bfb5acde0306e8c3db0114fd31a33818caf68b64a09814a28f4878ea245ab75b97f00f0b75e8e225eb073c3cd6a9ca99b56f3c8412d13633d06d388bd10f69a9d0a4285c54c1b56c57f71c8b8e2c9609e00fd9d0a5e705c251ac75a78fb3467817f8c1879e52cb0663c40d60d5a330359fd8de 5 12 0x9c000008e0040021c16800b3006014cc038053900c014cc0400533011014cc0340538008014e00280533009014 1 0x9002) ∧
  (K [277,662,325,265,570] (586 :: 124 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 21 22 0x2c88d8afc4f73804e51eb47fa7fb4fbf55438a1c0830ded2dafb7b0c1e64ea9c45513d4ca1034ba3d395316dbff6578795808d830f254e0a3db868af63c021ecc75baa062c37b68cfad93b92ea6d39305cc62163abb695d76dcac743481b5ee941d04a6ede342bbff31b0cfa41f5bf9cc33b83ba98bbbd2ffcf156937c947da18f79b6aac643d74194e75d8db42870dbcdb676e628a50bc86c2005728a2d0d875b32e8fadb656e202c5cbd725e03f83dd0b71dc1e34c881770235e1b3c8704794e35436fdd5c6b0707239d0384aa5e5ca1874a06557b894a6b758134046d51f764c61fc452292c35d5d 0 17 0x33000005e401400d90000050001001500040031827c014700500acc0180560126015cc038057900c015cc1200573128015cc49c057300d015e0020057800a015 2 0x33007129003 ∧
    K [279,662,325,265,570] (277 :: 586 :: 124 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 20 21 0x4cc3c1e7a48a286eca0d52633243f187c3cfc6c4e10e0b0e3bc19c9420292abd137d90ba2791e63074b6090b79a6ab62fdaa545be7d5ac2e8453654ebbf7c5fbb6232a001f740c45d49f4a6ffac76e742e52ac0deb5097971566f733b0375f96a125640ad7a890dd56bb62e8717ef5708f5f9801b0e156a2e80618dc0ee60edcae3e5d62d1571fc3cb6273ffde98accbfd7a5446db2ca57c38acc43d8acb63af2b68fd084dceb9efd9c08bf97c5b06f60e 2 17 0x330000080000c020e03f001e402c023a1b9006cc018053300e014e403005200d0014cc04005330cf014cc044053300d014e0020053800a014cc2940533009014 2 0x12a00603300c ∧
    K [662,325,265,570] (279 :: 277 :: 586 :: 124 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 480 481 0x26a920cdf13b5c65888cc634f32d7f201a046741b786f851190ae1d180e3eae53206163d420c9e51d2cc813d3cd50fdbf4d896c47a1a8d43616c8659105d57424c981e0cf21066c66aa06aad85ce92be641f1a7c048eca1a61af59ad437a814bd1a6a0ddbc9bef6574a35313bdcdd54b61931124d901fa990f9c5137f36ae16a48a7da66ea52de86698cbcc526a6b12f2a3b59dd5696d1ddd5b72b2fdb000162821163454af49785edb160ff9b975296abdd314e95850e8de801f99a805c29fcc6358394ac92ba1ba81fa7012cd254e0fe1da369d6e8a3850946c7b03d049ad3e8420b32514cdf4d77c79aefede961e74783379aa825c0ae31628abfdebd1df2edad2e6c4127de83e3197013b43acefc55b417e22686b3f079e8770f756621c4ea026b3035239402390a44d7382f360a602c22475b907da5d027c0ee046fc682798c14a510c4cbebe2889a0f1ea86b48bc4b3226b5b000b69f9b2b3702c7d6f9c21226399cddda32844f27c0959fddaf259719 0 22 0x9c00005f30000690000c1a4e03f070e40141a5b0000170001005e900b01ee402c1a7a1b904ecc018783300e1e0e403078200d01e0cc04078330cf1e0cc044783300d1e0e0020783800a1e0cc29478330091e0 4 0x12d02803306512c05012b013 ∧
    K [165,315,325,265,570] (662 :: 586 :: 124 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x72a2db6719e558ad72e0cbbfbd70595b3b248b11f483d5ea47f8788983e6087f033713423a99762ac9f8f871a1eb1e6ee3a5987aa280bce3bcbc1f842102a75e48ce687a6f5e12f9945d47b5d1ba3d562e330d023047cfc8e7bd954eff2d5c0ef2ac8707761c72b34bbbfb773d5895408adad2a9337696ee3661302e20b076a242d1cec8243c00b1febf0de2e108e139f290652f478966fff4f1af59a05de74ba579fe6bc2b1b0e4b75a5dfdfd09efe42c25637b587025c065b837d51bdf0d82c7bc21803ba89b45febcbfcbd75a1333f751c799c0ba78530f2f16b26cf68c7b5e1f691c8ce46572605de9577355864bae0b8afeb8cdc2a037bd04dd7e8484a8523b2d24690c8dd0888a1b0e8b1ae7858fa4e1e9097c04e5ca22a17710976a1ad56177cd3a3749f51d02be4c9c25f5938a15d346b095d226ad4c67a4314427b6d69176da322defe116f9a2773f6e2d7062b1f6c46472ebf930c7dde3d9dec6e5f866b9d257fd6ba3d6edec1fca21fe364dba86c442a0dd1516f7c0532bc16da097030bc6e8f675c1524a10477a0bb1a9577b1f188e59f5dab4d29eaaac4c51b6c0af84286128392a129 4 20 0x5c2bc043d01603964000140f07e067102ac3767000050cc0003747005050c4008264000312d5c0041bf30063e8cc044fa330093e8cc038fa3900c3e8cc040fa3300d3e8e0020fa3800a3e8 0 0 ∧
    K [315,325,265,570] (165 :: 662 :: 586 :: 124 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 720 721 0x302456ffb37cfcbf3d703e350e28ee10039d01f7a7f84d6463d73e6cd087d5db0009457e110adb7b02047882cf3edeac4eb82ba5ea2b7fb07b9899c416a2fe6cf5076578e159580c440a33ab2b24c3dd2db6886a171e39f68d0124f0835fa34a8c6df310cc5894d6a7499ebc2932a5d68bbc46e0b15a91ee5203f75ede76698d9b286f6aa0fa57afb311324bbece67f29f2b02ad8428d985e702fc20069f9b52b0f0cb372182b61dfb7162acec247a5db03364be459d98ec20e1a6fd35eec3ee11505741c2c50beed5d2e18e0259fed87826750564336fb064dc6a59d17dd028feb289822d05059ca7e801552dca89fa10819a31c8c249e673d52f53edcee165113f57c8ac4db04a226047ec76a420c5c1475ca76d2c0597eeb5d2b91343acb9bd036c28dc58f2f5a0cf8c807871202762ec4bd7984c1b12d9eae5a7eea75b3b7a656f8b1d9223ce22086ade222f6aa3d2d87830693047fd3fd60d189cf07f12b22a48d604f611f546190dc6ac9acd1 0 16 0x6400008b30000a21c01408b100206e0000c3fb90050a2e402c1bb30062d0cc038b43900c2d0cc040b4330112d0cc034b4380082d0e0028b4330092d0 0 0 ∧
    K [277,325,265,570] (315 :: 662 :: 586 :: 124 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 84 85 0x5d2a005bfeb46771a48d76de144c4c5651b1925c02e0c7819f8b4cef63db611d2674d73509eae4b2e673a1993600c3216e943ac53b06586255927c58da0bf2a6bc62c34191a830f329cd03d8584782dde5e5b4daedcd13496bfc6113b5b584ab5017e3766a478b232e72f8986abf8a56d12c429ab74eb02cb37a17d889af4afe732866de491927e64e604059bd43411eec0f7e55012e3dffe1a0f50cce9264b91f2c3e0ac69acdf0973fd5f9295c62dd1cbb864011e072a8526c9533923e4a8e8d416821d5601c34d188fe28bd09e80d559ff93fffaf535072dede7ccbe6ac97636c88dc84fcb29d282fadbd30aa6a8e69f3c51e09b7b0b684e8c36a67c3a72a2879830d3ccb1fe7d679f9c9632dfd6a0a04aeb4b70210021a3dadc5910a7f 0 18 0xb99dc013300000dd19d801800040104400400ce00400d1403c034700501dcc018153300e054e40301520126054cc1201533128054cc49c153300d054e0020153800a054 0 0 ∧
    K [325,265,570] (277 :: 315 :: 662 :: 586 :: 124 :: 260 :: 249 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 96 97 0xcf4904298568acc3c4bc63280922a98bc84e43e6c7cb1bbe01e8fbf805594c2af5e64a77a03624f64912f158b8ddab4ac913a3f7a03381d666f3fee741ca6b7ac5c2d3ccc73dc2ee58ff0c921d709e9b45fdc25402fbe9b351e016325c223555c6dc92dfbdbc418e5e12939cf340cae19b71674f95a0e4c53a3f32974ac0be0f981f2b03d0841cebe5f1aed586609fa6230d8f9db4b89355486a7a936029e56ed84b19429152773573dc92e6b1a1d962ade9d802c9fde14d6fd084c7c0c927b65b2ac8771f0edcb6c2ec659e30744b46216554c657fbeae767bf266a47c696590cccc6e3466e28353b3588b6dbe3549d1bb9478e0a630fb431e58980ef1f90af06f323ea0697aa2b073a23b30e3c299c5b38722f626be7348499a056403 0 13 0x27000001cc0000100004001102ac0073011060cc0181833009060cc038183900c060cc040183300d060e0020183800a060 0 0 ∧
    K [311,173,265,570] (325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x55970b734fdbe8e571ba71feaad73ae6bee8e093ec9f0350520d5373bd30c72286c80054e2e4ebfd94cffb053acf97d70f6dcfe912051b2269051826e7b53c5ed2327b58bff31d8a7d50aacc60c2359611b8b3fefa6a33a118a43ebbb8caba265f6489d1b1859c1f7fa13086509b023ef3d1905aa76a1e222576baa21ae112651cfafbfbb46700c784c31f1e2502fd4d165a496841b7a16499832346a08142273ceaad8fbb2f6fc649d4df41b5eb15cda7f7e9db4569a75e6d34f588ad7fd12580b92ad17f5ff3cb15d16dc87c86c61e9707e7aa6c2e6e45c995ceaad3471f8230c06bb767eb613d132209d41d4b4a3305e3e27a7560dc2eb4fcefee742c5d260cd4815008fb24bc137961ae911a22c0203fcb53481fdbef750bb5be35dd4096396373ac37dfb4e58cec242944bca9cd453fc0a77d4e6a307ed150d54b9826d72606ea39e6bfd7ce5eaa795cb77b1f49c8b4e58c7172e2da8e6fb9a90c1e7112b1c226646481ec468cf847c6ff38d9084399174229b2c0cdc5a0ebc1dd9e133487ee2ad62083 0 22 0x9c490013700100c94000018000300a4000c028267b0393800c03070010041d9e801a90050026c00001270c10b92c00001ae004008a402c010219603980010022f002004a4168010367902fb59e0013900100c 1 0x2f067 ∧
    K [1,313,173,265,570] (311 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 6 7 0x9d297176ef34c1c9d9f84e92f2de64b8595b39d4dfc84ee56254c6d110b4e17f5273eb24fee2c9fba1f0f6bbe1e83fbe381888f4ff6b96e316638e6adfde780a8b1e5c4e3e27bf17b29f79f5e9bccf9a38d70d4120d1054d51939aa0bd0e3915f1bf78b3e3f716da93b7ae820fc258bdc4ca0acdd6 0 14 0xa40480052007003059f801a70c10069c4a801a71290069c18401a707a0069c25001a707c0069c1ec01810e2006dd9f401b767c006 0 0 ∧
    K [313,173,265,570] (1 :: 311 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 14 15 0x77774c4f4f3a295964f97a9d56891a176fe72b2f41609393f4a67be1456e9944f7e1e06c27a7564e74d34d4977a6bb023e1887f6aea95e204a99acae79eee4c6280e361e0c93a239d6092f6c651e137d85bd63c48ce40559b83ab8c4a8387d9dcca209861016c6c98ac87c31f0b4e470e22629c3a9df3d8c90d9bd7e248c48d743431d68eb9c7b8416e4948c79140f9c6cecf532634e4f388b6d653d3a2b1bfb27e1d051f5a56bf6126c7a3f7dd8b38cc9c3fde5a 2 13 0x290120014801c01270c100e9c4a803a712900e9c18403a709400e9c1e803a707c00e9c1ec03a71bb00e9c6e8038212500e 0 0 ∧
    K [4,173,265,570] (313 :: 311 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 32 33 0x4d83d723f2d28f910d546bf123e00f447b28fbb3d619901992faec2c877d4053b9d3f04d13adb46558e54e6e173c3001161a39ced597c0d8fb019e1005064423e252b3090eb988fd2462dd6e3986610e1b23de79ab542c5ebd4ee959fde760abc1c3997f98e1bff240f876024c65ed2569792ca48fa54deed8f47a538cbf99b6b5ff4c295643a2d3fa37e4c19e5b5cf0d2b9a125d1b2eed82502be2f340cf3ede7f297ecc5e112ecffcb9e5092d659c98e4c258a93fd4f2e5428ffd24c2c5eda327077eb25d46a6694311215c393e41a080dbf98a761f3206832210e4c283a83e11c0cd9c7a67b9fad45b 0 4 0x101a4005200700c11a00046167f001 5 0x900106400801e003000005005007 ∧
    K [1,159,173,265,570] (4 :: 313 :: 311 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 72 73 0x558bfbaba1500f08fa490bab3d50583731e48614a33c7a4871fb710f2afdb988e480d17150c780743e5409ae62268d1426becbe54de039845f409edde5bb3ee23b2066dda3b96c82ad89dd5a75f2f2677cc9bf4e280382b9a2f5f7159050e6cf43277249132742a060ebf6430f84e850c0a65926efe06ca42f73c94ad472974ffe7c97e0a1372f4b03234b253df63de64d3c97509b246214ae822174d04a8b181c735035579d11ec1127618c34cea220e51efe93bb145306b4a700c4d61ad9a22a7d651b5645c6129f81589ab4fdf83d0ab4cac4957d8692c8f50a141635eb6aef74e6d7b1489f84e20183f80231b3524562da96517907e843d392b251575956f52c8d0198d75f4a3c51016d5261c8 0 6 0xd5a0400791b30026415c00490e3048246f012010e2048 2 0x900b12e001) ∧
  (K [159,173,265,570] (1 :: 4 :: 313 :: 311 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 10 11 0x2aad1957c18e82359ccd61d1f08d13625bfa590e3ecfee4ca5b8a9fc8704093d7e9d407bdee2c6f5a699780de583921d48017904689846a8742cd2c01af3872ce52114fb5e67076426386efe94387c1f95b3f464c4d5a7558be0914b66cc112190193730cdbc79449dca81ba7abd4b22cacefb52319fcae01b390a2e16eb88339f791856cad06a60cb81a098f15c03ed8aa2f71f3b 2 3 0x120070022438c02891bc00a 1 0x9004 ∧
    K [173,265,570] (159 :: 4 :: 313 :: 311 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 18 19 0xfc9058ae6b19d45194af93eb12640330728786502aff7fcdb45f22645977ca5ac9f33b81594ce7baf34e2879f907d13ab774ab22ea16d4f48a6e9efbce31d29f5c997d49ea2f726948c58d292513f6816fb48d0b28a460ed64743ffd277563276820850758d2a790314b4ede94aa8b111666907b1981796c05e520c0410621d8c1d797f21f3310d81fdcae9ad5122d2bde77603998614e89ca2162a5a23f5fe8e47717829d02bba9c9b5df8062d8658377b8be1378c0cd764f2da06d 0 0 0 1 0x9002 ∧
    K [316,265,570] (173 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 18 19 0x9f52842a374afc9c47d9c0849e9d046035c9fcb7c9beaeb564437ddce6fab031f072dd464f9c2cdd434ab54f392b8b168d7b8858c312282bd2cc24bb4ca444e611f568875db58508baa09704f1a97db664a225a013add3d2b6507be4fe238576e46ff34994d1e7e4e1f50545397ae4855fad44fba351de6669fce9070be95b521fd8e09cd27966250be104da52efb428cd2b92abd98691da94f01eee640da7f0226129e2e0c34d6ca5f6165027b8d4e 0 5 0x380680018da0800f30820046c19000b103e002 10 0xd00300b00305400200900313000212f00201e00a06000400000700c010 ∧
    K [244,265,570] (316 :: 173 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 480 481 0xbe6cc768e1525bd13b01fb8934bad05021fbfc05bc4c2be0668fd8dd68495d1ea37202bdedf649f72a426eceb832e6c05ec21e921f535ff11b42d75c6a56d6d65a67c3401a69e8ccb73ff1c9aa3f3ca08edd4e81fdad4e3b06956eabca05e4f896e844423028d66a7028fc75f320927fbf25bf46fdf08dd2c45b3fbefa30891bfd5130a70138372b1ccaa663259d9f4c9bc4ea283375a249cf2a9707e4dd9fae5abb5dc2da3313b3f872d34f3102e1763d8f16d9c961113e4e331ec44eeb7b1b6c81b86d54ee4c1245e561827e6eef45dc02587d0908df197ac559d538e7a70ab4c5ae0b3c2453a54b94b843b7e293b46edae24ca180804f1468e6f7e9e9fb20e10d813c265489ea6abb5c5231fa881ecc6d65f3010e767a925f911c433453acbe23ee01406797495c87c9ab17931c592b78c244c3c829e9cdddfc3cadbd3403ddde0fb3032158946859feb4854bdff2333a6e573f587cc9b1c165e665d 0 2 0xc40f800c90e3006 8 0x4d05913200c13108401e0060000450150e900501700c087 ∧
    K [313,265,570] (244 :: 316 :: 173 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 18 19 0x5a176370a1fb86ea0601527c4907d52335a5c30f10293619f30468a82a5e0e5dc6eda410dd1cccd89b0f0559ef8614e897c15d0b1be8591c147ffe947965d32d4fc627e3abc4fc445561a3365b9613f87ede8f9a74b615bb3ed4bbdd75919b0dd392f08b7c86a7495996c44b581ba2b7cbaf986761283fac6c77f13031e37b2a6210d986282b28a594a784a8e1a7431a82fdad82064372b7d35c8e64b75d7dae55455d1f07a2b4e7eb2597d1d08e93f9015136df74770b7affc2419378df620382ebbd59591c87f 0 11 0x21250129c30404a712a0129c4a404a70610129c1e804a70940129c1f004a707b0129c6ec04a71ba012 0 0 ∧
    K [265,570] (313 :: 244 :: 316 :: 173 :: 325 :: 59 :: 436 :: 29 :: 14 :: 12 :: 546 :: X1) 720 721 0x544ac17579bb0ccdf8f9c47607f71eb97e685e695b1b8d1877ece339aa3765bee16ae859ebf913c20dce6335a1c7c6c50dd4402db4ba66e7c02458412b81653f08c9e5453650b2430df8e9dfa68e75d6646ebab1ca6c56c51d1da9d6822975bae7a426108666b7e2ada9a9523ec52249a4335470c866c50e600341e37663d417e4af972f35a850adb5b220d4ebb8d79e747b72e7fff7b2545a968040c840618c5e4140a8681b6e7d3b3b468243df75ff7d207fbb098518d958ed6d201342ab75f300298942ef8880389bbc5705d5de2f0436ea40ac8265eb8320edf82826be37e9042e97e048572a4ee2b57a42c475d953383acdc15ff504c0201883f3913fc7cc73fde75d05b54b1ad2b40d3f70aed7b85edde8dd5e4ed9d2165a2b5fbfbaa659473bba7fd62cb28962bba9eef5aa83b5d88b9e6c6926bf10ea0a3995e3231b2a81c46d49a223f7ce08c4df6ec76b4ec83f501f09fc0361ccdb9f5ac82afc9bd43970310dde287b655f34ade5f19ba3d629059be1e08a386ac9e6fa1395474c1d3d5c85ad 0 1 0x1206b00d 2 0x1501b005064 ∧
    K [150,263,16,11,570] (265 :: 29 :: 14 :: 12 :: 546 :: X1) 4 5 0x2a1c8ca1d0837667f1d82833542f148063f7fa291a09ca6f31c07371d48fe1494ee563a18c9cc71356a9c12232f0e9bf2d6da8b82c2d81a48d440780662b00b284fb6b7d3c1ff642cc60ed9f9bf01db43ab78754b2f4d5890f3a8dcdd26694960b144e73035661adcf15fb9a89b8db8e 2 11 0x3103e002003a80100059004000a801000e8004003200100006004003a401281bf0042c6f8010b1bd004 0 0 ∧
    K [263,16,11,570] (150 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 3 4 0x343f0c36cb23f7cf48a64bd3f0525f92cb28544f28b4722a8f3e76b9e55c215103d3c93c728744d3d10897ca3c62c344d08f0c714b34ba6f384f51bc728cf77de35726f4fcf580feb2c713f4474cb0cf0ff4c74675874da5cb3c72c33c34d3 0 3 0x281bf0032c6f800cb1bd003 1 0xa001 ∧
    K [88,320,16,11,570] (263 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 14 15 0x1974ab0df80cd79f7dc9146d6ac765794aec39ce208172f5013659b8ab940bd6abe4b1fabb8d58672fb8b40b8e83094c3c5d6bb538b70adb7b252b28aaa65299ba8b0db63d0014c722c5f0c75c9524c865e93ad55fe9c69466bca84fee9ee4b951c4096d2974e101b8077130f03ccb3b4c76ad4d57c70239789aaabeb6511b762d4f5269bf54781b6a0140b8a6466f7e7f7f3fa726dab72a462ee3c739d01d9f76ff057b2233d060c7cdfed5e168b267829e488b03780d953a61beca3c8499b36167117f29ac7e289c34893bf7b6854a1467d1a532fe55cd56e9 0 5 0x2e683008cc20800db0bf001bc284011c0c6004 10 0x6900806800205d00201f007067001066006032002000004005001001002 ∧
    K [320,16,11,570] (88 :: 263 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 1000 1001 0xb69e54502d3e6746994e7514b0ff4c9bfb4fc57a7dc3878ea1edb12cd505082e295c155075b3c5c489f21523f9523ab89b10f74e6410ec38e551fb138d38222b0d90499a1fa097206aa383125dfc947a50a20bf553b30294dfcc29329f85d31b4ab37c2b4ca2c6262f0644a677c8c302dff9104394e083a85edbc96b0fd57bf9f562e5ac475b881b3bf7af52086902d8acfdf9781034803d4fc205d2dadf2bc0114e61fef35b47c3f401ba1769781ae679653d01ea08e3df2f7977ddb120689d4b46d38e068a5fe44de5932309b92065b18fcacbd830fa2997890eda750dfa196e6617acb5ba4dd7a60f4944c43e930a784a78a839a3ddd3b75fd20756f3ff5a80e0c1ab4d81ed48ffee9944a96e31c27ad74f79c668f2c061e5e0ef44bfcf3290ec9d3b2272c39043675b1a90de10a463869ac766ef5865fc05b9badf95a1f2775a14ba1f2a5dcc4fbf0a38a6f7d31c46b7b69b5688757c507556d21118e828477f6358cc45ffe3b2c83540cdc6ed2bf813e678c2bae21155182c44cf2579bdfc8b3ad39978cabf0fcf20d1aab3cd6f51 0 10 0x8da1400636840011400c0def0a11047401c21b308204970004411b0bf1182c70018440070c6 10 0x13310501f07e0670e006604603202c00010d00e05401a00800507e0010e1 ∧
    K [74,152,16,11,570] (320 :: 263 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 6 7 0x128ff0a9683532d92abcbc2c9b9539bba0ee468b086b9a5935641c6d37b07077428d360c2ccb3ee6e7822f85bfece3888802443a03c35d780f7275c6d7111b325f33e30425e42d5d2329a9ebb0971ad3d59219b2dc2970fa5cd943c1fd94464c3798f3549788c5776cf9a588e6ff171dce8aae3d113c62cae9813511933faa0a8137bf2d342cd27384a43a16937f4a18ebbe859705575c2a95315814e762959b664 0 50 0x2dad0018b6b30062dac8018b6b10062dac0018b6af0062dab8018b6ad0062dab0018b6ab0062daa8018b6a90062daa0018b6a70062da98018b6a50062da90018b6a3006a1a88018b6a10062da80018b69f0062da78018b69d0062da7001a869b0062da68018b6990062da60018b6970062da58018b6950062da50018b6930062da48018b6910062da40018b68f0062da38018b68d0062da30018b68b0062da28018b6890062da20018b6870062da18018202d0060826c018109a006 0 0 ∧
    K [152,16,11,570] (74 :: 320 :: 263 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 96 97 0x4068bc4afe6464168b1eef9d62dbfeac9dc63b48425373a3cd93b6ce03dea265c9aa0b6d9f338be6e52fc2f7972059be7d77ed7fb48d893bf60c56751fdf17598dfb32f3d8c4573da1ee78457176e086a93768fe83a52df85a927bda3139eafca82584830f7f6a801ab64accc9f0bec03722a92657275969b877959f03e7b8dc2bfecec5d206b5fb9449508d86ab245d494fd8d72a4b708d3cd3e71a9491df5614a297d310f58f61724a89b943c7e9fb4519fd973886daa4e25181e621eac1d46f8ae2c6321c52c71598c0342e602febb700df3aca7933fce29dd14f97a0548eff357cdc47a7aa5d280187c34ad86964c2c8573f141ccebdb98ed56928ffd4a7525e7a5e81d4758ebfad094f01e02518287a0ba65356a99075e 0 19 0x5004005a8000014b6b70012c3ac01020be060082f4180202d060082f0180209b060082e018020b7060082d818020bb060082e818020b90602c700180b6b60602dad4180109a060 6 0x6a00513700f13601813500c134034020018) ∧
  (K [173,16,11,570] (152 :: 320 :: 263 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 96 97 0x3ed5c551b85300e8bc757dcd104fa0e1048bd9dba7fb18b24260dc0505e941d3ed7b541a81c167c9b9cb323b9e2e0ea546269ae01af152767c089e69466840f5c4b23702cb4fb347483483a7816451cba1aa6ed178f151a64976826903673ac49efc8c994297af80caeee9910290579c91cd7acbb740d0a68d7576cbb63ccfa545ebad199b4bcb542bf47766d2437a69f6895624df88b215b1dec8ff0c537fe2df33cdd960fb2da19b1fb96fcac26e6657c3f8d50e6839ed3ea09da65eeabfbbabedcb7c14aa782b633fa68383ae613f028d5edaf9dc57552781589e6400232df26a80d2356792ac5d241d51453bb8cabfe81b5e41ccefd5848712ae0fbbd1d4b10156aedf2dc7 0 3 0x176b90046dae0010e004009 3 0x13800500a05c00c00f ∧
    K [22,16,11,570] (173 :: 152 :: 320 :: 263 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 25 26 0xd315cf43865c4961d6f8d2853df6a8166876ba4ada660e33ade96b947914a3b1b499b015a34c49de50b8423129c699871d419ea54d4f3bbb69ffe2913b151641f9f7b8205981f025b815c419fecb7dbe95572c1329cbb2f55ef77cfc0b33e91e13412956a546e79e532946eacf4ae8227cca22cdc147f80b635b5e0d7061efb6da1cb1e5505c09fbe0759f23d6eb7f08461e7220ed651592309e2e8185d205b9f46cf563e4246f86edb553d37ab67704fd1ef1fdb4df8e51e93b6c7b1318ed38a1b2a1a16d36e8502458e7c352637ad8f21866c885da830681a613f510b9f8ab4 0 0 0 2 0xa00f139009 ∧
    K [16,11,570] (22 :: 173 :: 152 :: 320 :: 263 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 96 97 0x26055995e57494c981c6395517fc01cacd22fe66add35615e437bce345f54c2d70a320bd329bb29722bb1c71047c9111d5f08a839deb6ecc335a6a741fa193088770a344b942d4c7e2fc2e8c92294e369491be136f0b3d7360e047113e593cbe83d33f1f2c24aeafdb49769b9b811e1b76927bca55a3f6e5c2b5788269c0a813901721436a724af01b61254ab22748bb5cd33e7d5a0392b733e22141df92595a1d2b2fab75ea2e0f8e0b001b8ee333e1277cd28fa9801cc785476123bf5ad54814e5a4c81e4d9f1ec8f71b7c5a513854d634f9705700a201f6f333b3c3b133e43a0593f03d46e1380c201b443d5b0d184aa186100e461b195fafcf8d43e04a472d502b0cdb9d432b969ca4633a81f8fe5bdbb4 0 0 0 2 0xa042000003 ∧
    K [433,561,327,11,570] (16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 4000 4001 0x1660c8775dfa6892119704f4c9d803b20512c2577d76b5626858530f1fa47afbfd8c0fbf1e5d410b005b2988c679d9979c9632dbdf1ed4c16274e10f51b98f2114618e8ff8b23f6387360ecb1aaec05d10bc32976b91f3738242b4193da5f272dd2c3805e304a8dab23db72ea3106a788d025919992b88581885f661fd9ed13bf4293a8abdf9afdae05d74290ac349046ea136742eeaf1041cecc32e6d6c78b19388587635d8342e1118366dd44a58f4fdd062b0f83931e0717b3b870ea34532c3c8f659b9d1b3fb4ef3c93b17456e0e75df33b99b4fd41407842b47285c427d1da3cf350036908b4f17fc556c2d154613b61dceff357ad4e52554630b6448ba0cd4358671bf770c82eaa30ed69b00677e02716d6538cb94e5dba3bc2b9382a08f0a0857c8182e48162e949e6802f04836575180677bde3644ecbe9dd70ded01c1d4857fdb426df053bfa7e50c3c3af3fbeb8f018bfcbd9eee670cb9bac32e12710396686e6fdda74983125d540428266409ef5a998f81050462f3118ee72be93a0a930314cdedbe7e99aff61864a4e9b1a7a8bde02f6240353d14e425b2978a1aeea85365f9020c89f8a6a702c6d5f894f81a7bff133b9933466f 0 34 0xdc710135700b10aa41087e2700025051af834546bd098940002580003201f40587e0e0035099c71025546bc0dd642b08ce1002168000106c526bb0ee400102717019096c400837446ba0952402c270700f0966c01c25590b21681c0144877000183d42a7e83501bfa0d424be8351c3fa0d470be8351c1fa0d42abe835015fa0 13 0x41fe13f09502e15301213713e14104c1c600308200809913d2500290ce13c16813b01913a25a ∧
    K [561,327,11,570] (433 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 14 15 0x4b0dc300b537628bf9298f221376041fc425f56822097d93f8c0cacbacd93b3fdb90e151cb6dcd4055e63acc9530b8df6c82777c160d5083ddeea07ff401cac157304b60daec8345fec6968a3d41f820e30fbb05b481db06977801889c0d6f0a6793efaa4c7b1f04dd5f790cf7112d48fad3c890f41b4ff75bb280693bccd65aec80af5b2269d42e8ba33c5e02746971e436ca809a945643e4a96651002706bb4dca7f472c38111b06862c88a61b2af471a40ca0eeca9d82b822475 0 13 0x300040020800c008b000002940000097019002d406c03b51c100ed42a403b509200ed470c03b51c200ed405403b50aa00e 0 0 ∧
    K [7,435,279,327,11,570] (561 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 180 181 0x29429a9c508979312b221b940e57adf1bb2f2d75d5b72726729a59824a6945d75c953aa793483d3fcff82c1ab1f7e0f16222bd31475fbed44a8a93ed1d2c673f25fe449ba1f06441cc81d4300aa57829a65aaeaa68e1387bcf3aca6afaa433e2b01e4cef2adc180da8cdb444c4fb5331cd7f065e75a7fb4f45a03b207acae68ffd6f98dfba664d07eb00eb94362724940dee14d1d9baa9afdfd3ea9d01a3292c0979fc2181e331c5f8ed81ee03bc7df5b629049d7ee094364fe14faaf54da61e44e5161e093fae5becaff1794a941eb0402d5585f8a398ac10d273f0b33490515b9388973fba9fef49348a67bf959396b3097aa0bb92480956eda7f94c6f68cd8c95d84085eb27b00970bae1669b858b3918fed96df5f8970c5793e9a1df990d56cafbc9b09c81c046655d4d 0 10 0xcc000020000302a4000c0abd01605a3800c0ab7012008d41102d350430b4d40f42d3503c0b4 1 0x140006 ∧
    K [435,279,327,11,570] (7 :: 561 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 120 121 0xf505cae3c112fc8d2fad80eace2e32ac28ab4aeaecb1c944b8a2f3d263fda25ad63f121ff3e41cbc46e08d14667d005974082349887d7ad522ae956466c4b8d91a1ea7e8e4ce18dc2229750273f5815dafc5fc228ff04839325bf16fe444cc0d1af2f4f3c97a6d7d1639b9146c7b586501b3654da43c4ad3f274239f1dc59472a1f6af996c425ad9608ee59250d8c3efe7fa0b1fa00b09e04181fedf5d04be48be156261e1f553fa44b0dee157e0b7dc65ed1bde1c564bf31b0cb6a7489026160b9f746d656b86d28f59be0ecde737bb22c8cfce6d75c9bd563b0c7fc508cc36bd04c0671703a2283cb3fc1b40add03d0f7637cf1ba79d4cf1a1e84c3ee77bf0b7e20483d5806fe4 0 12 0xa410800c000300c642581950003006cdafc009700100c24014019b104001d41101e35043078d40f41e3503c078 2 0xa001001006 ∧
    K [279,327,11,570] (435 :: 561 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 720 721 0x8c0b36f5d42bce0d2702a3de1f4faa7a2d1b116f5f95231d819bb81da8259b902b26079ed87cfac1bff46b22a1979c86cd8dd318886c50f5b0607c1dd8a0c4e4d0cf808b1157922aefbe92856eb2c8a274b2a748f049a69553adec3399cbcf74ffcc7e143c0fcd84b857134ed65d4f68fc62ea5aa0f54cb96f85ecbf650c8d498ad365ee86f3b012ff2fcbd6c83bf72285d5931c74681eb904d46c4e9dee068d45c46f70780111a6cd75ba93175ed97f531ba3263629bf2aae3da811206f6590da313b1d5d1c231331c8aa2ce297226d5c59584970a028e2062afb402efd56cb8a63d0848df8792626f36814b8b5dda3814c6092fd07ab2450f8bbf6100409231e94fef485489a5a886865d92dba85c84f6d7c07d4a5822ed851fa4d93c39333b6ead71f39b196cd1d1702dce0ad2a2c4df2ef39e6c550038e260f623c3eccd7efc71d7b595929c80a5cc831959434ac0910e083f5aab35b0590024b27a032ea917cb1274dc02ea2dd9a 0 6 0xc3d0e00303e640000a8e00408cd4120b4350ae2d0 1 4334 ∧
    K [315,159,327,11,570] (279 :: 561 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 240 241 0x51b6987287140e040713159ced92cd96cab367d3316ca8b8c44ee791dd945e30c94658c94bfceb6720977f7b0401e095f994576b07bca0b41832cffc8da5073650de9313d240263e109f43b33a0336d2d08423826b74877f899fc068cc4fc78b28ee39c6e307b5017b4c925a2045ac8e89a5a24d49185056123255e053eb6cf6165991f7665404c795eaa035746ed1f7798c4ffdefc549560cf930bc70ca5550123423e2c6b05269e3220553289bf85110742a6c708c39ddee51a964b9bc2d657f6820eda2937853ad397074b19c7e949a1ae9f141b6c9e369f712df17cb8130dc5979eb2b6e48c21e675b29c641e9f9986bac27091063a2b1e2a39e2a44707f4f4c1f5586b0503e2e4e954050e369fff87151ad41b1da9ab7d1f76c35afa44309baf80b67fc3de95a47cacd3454b53a5b26c6d7ea4dd673b6200662b050394ceb561f1f3d06c32f62515c161491496c39194bb90335748702679613 0 16 0xdc00401020030019400000c90010013800c009b0000076400000a10020033db0000d90050018000c01ef0b3005d42983c350450f0d42443c350370f0 4 0x14200814103b00a00c001003 ∧
    K [159,327,11,570] (315 :: 279 :: 561 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 96 97 0x1c8cf6e3c791c3cc228f0de9bbbd373392190ab87356015bca4d1a92c08f75797d203caeb566ecd3865d4a5c9c4f311971a64979caee8c6e798f8a888b977eb8b49bf6ddb7595956c985e8863f5a0a682cf1561fd1758fcb35fceacc80ce86b4423a1f8fb2f9b52bca45767b29f7635a5c4994ee285da7cc5e193d4206e099ea03f5ad4a2c2b3834c32f218a3a85cdf6a0d2212d270760c47db815d001213002111ce6c9beae3b68961f1d621ef9051169b315837b64e154b2a91776aea4254df9ee3bde4e77b8208414730bd29518c1f5f7e4acc2b18f507bdaeb2a1b1fee775bb3beb92219decb01780e02d776b7945d6af1b3028a7d17ee175686b63fe1 0 6 0x9c00400e00030035001c022f00200ab006800d9007011 2 0x14303400a003 ∧
    K [177,327,11,570] (159 :: 279 :: 561 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 30 31 0x30b172f9e26e25dd3440fb6e17082fe7d85fc97b5b46b23e12b75a0ded54b02206999eba5d52a5f0ad4cba95a7b3c469ec66155759af473825707584c35ce1aac763e31fae08460c30c10987d53a4e4847b19bcf40c3e26c84e1a0bc9145db1ee3b5b2eb6b132fa6afbf68848980a90887e53b3e0d2a412886d5d49716474940009fbaceb87bffef6efe783136c7a079c62f7a44385f18e37b234213b66169ad526b41cd58a383010f291e9c1567fe6bc8e3aa860e069b70df1a8845b14c880a09ffe1550e219674eeaac5383642b11143d8721bf06e450ae78fa0ff74 0 2 0x9c000012f002002 7 0x14500305b00214400700200200800100a004000003 ∧
    K [327,11,570] (177 :: 159 :: 279 :: 561 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 23 24 0x24d631e7c475e37e60d1bfe557fb17bffc2b028206c6a93e07f2f1592091d662183db8a1e507017f6748d95711036b41c18025854e171c8070554964acfd886d4ddc5b43669520d83698a4add60f083e93ab5a4fd0b49320e83add281e99f6625240ea947ed96c466fcf94b4529487e4e7fe4184da82339360aaf62fb2398a6a3e29cd87fbd41cf1dcdca5a086dcec4b958d4a57bcb9281f6f9dc4f8dc194816a936fe164f2548e77d6d9c25758cf3ba8a4ab2932a2aac 0 0 0 0 0) ∧
  (K [23,151,179,11,570] (327 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 24 25 0x1cff517f1d71c2db9b9541cca1caa37d60de1fd4effee9f21a6ef19f412ea37fa81602b13a8223d1a748728e23bf52e116109e66a5afca124d00609087fa8e81c7cd1df85b584f4c3fec6fd916e1865e9885c4ff11d32c0803d885a964ec4c125c5bb5d68c4fc1aa193227f2c511b3473c43cce75085db966e55258c3f3fdcbf37a816f26674510ead4f0d4ce74cca5cd1f03c3dcdd350b5278713adab403691e005dcd755725e57a3219751530eaf9e698bde0b4177ec0c6dcb11b5ce20e4e5f1 5 14 0xbc058008200400424014021700f004dc04801090af0048c480060103401804024060b0c001804054060101c0182c384060101d018 1 0x146004 ∧
    K [151,179,11,570] (23 :: 327 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 360 361 0xc2c27ab8ff4f1f3f53db3de1a012d359ae085c35f70c3ee9c42b57a70482cd2805a6a73c5124af2277b749dc6d9dfe27d52731d1b645d4cf4add94d7193d1836ec5c14d4963e0916e9fdc567c19075b8dbe207f625a762c1fab508fd8aaf3b3157d695523d6b4dae71f96ade1640082f99934a58873facf15576d2b007c2ed2dc6ff468ef90930131d7d36189b663c60f58a07af7e2c0796bf71f652cb1082ed7d804adfd513d3101e4164769e4f6c57a03ec750e12b70786a1c3eea144d8d5330741ad38f0b436a54798ed4dc4c2f11001e4e3422beba30bb5cef9c19e5cb0938325a975baf8b674a4323419bb86d900fe7fa5b372a6b3b5b8ace59d5a83e21277062296f6f139e060a2794d7368bf3aede0accc6f11dd2dba0354cc6fd15d9703d12f460a20e23e921729726291c98cc1fc6a8f9c140d36aa597e62be76144e8f8b7c5 5 14 0x3c1a40b820040782401409876c10535c03c01c700f0788c4805a01034168040245a0b0c0168040545a0101c168040745a0b0e1168 1 0x6b02e ∧
    K [179,11,570] (151 :: 327 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 29 30 0xb7c80f5672992a23d20fc12138fddf40b89d9c0ffe3c11afafd997ad3dc6ca5434f1fd8b17b651c4464f814404ffee8f8953c4c043e75287086878edf051ccdfe5dab9ab162c82680a52dc4a6e3777adde8dced177c8f0bdfd82275be04f13c7df7b3ec0361c27a0a9862b7e7aa974dfb6c7e0c4a632d93914cca4f24464d62dbd0d168c8397c67e5d7a0b0d4619c110d1dd23c04ce12ae349eb1ac72952e851a2890c9e40e6517af174192d00c292a0260ed3404dcaaecccdb1e65423bf4893f5ed65af10c51c8e443100fbc19d882903be4b50c2b818bf2bd70d15 2 3 0x40041c02c008e004002 2 0x6b00c02e004 ∧
    K [167,11,570] (179 :: 327 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 480 481 0x8f9970c1b6da6816e560ed48581fcbb88dddacc59b012a03859ba0801132f4c5c765ff78adb28e5a06cf5ff27e6c4af8144a9c85cd7d5348c01cf8591a111520386b77ec069f28db2e27fb1dd98df62c490e876a7d20426292370d1664965b5bd96c316c66f261181ba5f04360297b4b084e24ab21ce64fb0ba1819189e432cabf40f595045992ee76776f0114715c077920dec414afd44cdd919854276bddf1f26650ae644b63d352d2745b497cd14425c1efaea9154e172446bad5762cdb73e6eaef42e52cbb9f75ec2e08a67d25d65b011dfbcb11b43cace7fae96f9c412336d2f8d565c3bb0b18aa2d2e3490e8beb8fca8746a0d306e86302c763918cd88ca8ab4b88a08a0a1420d72035233ba75dffbebef5815efb4b552ea29d97993494e282aa39e64336c05a7585759dc9b000394db6d7ec08dc216ac08e8a7c66498009fb25c3d56b179ab3b6c80f36 0 1 0x29012009 0 0 ∧
    K [300,11,570] (167 :: 179 :: 327 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 28 29 0x34b6c08ca47925356b5f912721de660a50285acba0e3e09936121315f2a5768e2fef57c513d20b5c12226461926bb338da996535b5bfa0275c423821e68ffea77c98facf2409b2a3b33bd95bc6b10372820e2c16888784f35cfc43bd154986049c79c9907aa219db643e2b57be82cb082976f298c39e572ab18f4d3f79705cebedeec9cb68842a4eac9a7aff0434c3ad0c581cb6ee851e52c4ef646d231fe235d8197693be3f0c26c1dce34bde396ab6b5346024b2846818823614819c366e1de7a26dfbb8242fd662603d966312a2d27e5549a90c8af6f20e12c3c725d52b73ebf01d848962bb2121a3e5ee786 2 12 0xe0134017103e005a400c016a0690052db08073802d01ce008c073804e01ce006c071901f01ce0020073801e01c 1 0x6a005 ∧
    K [11,570] (300 :: 167 :: 179 :: 327 :: 16 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 480 481 0x9d6c4a0c26a6d40d236e5af425569c00e16908410faf4615998d2e69d6b5274dc76fc067882c3a0644836addc47338a9f418558cab086ad3ac9df344fb605ad66b2cb6735a085ad5ef6c0d341062a97e68eb0ea30df369ffc392a80137c7df77ea4180d449546cf92cece7f252859e22569f27cae880076aba333b0ca37d1c43a4de012ae884ad723112b887d3af7fc19af2b5cff0ba8ad6daee308c9dd7e8c983b60f7c47b41b540de697b57af656358d39298ad4c4dc8d7c22180be22f728302e2dafdedc12f2858bdbf25ab1cf8ea1dc7bf9e2debda70764d3e5731aed654581ac8b3fe4439976bc8dc4b8870e8bbfb161e8f625ad9ea5f252a035cc0534bd6b476f9543f5e30d9542f609c9cbcf9f0ba1146447dfe50c95ff2a66de75ed06645bf16ae3a8bfc4348976021a3fb437a2d2f0ab69a160ddac1a27d6f040e15a0b0e0409f632089d7797b4ac5406fbe310906e9d74d5c1bc1cbee5151a78b95ff9bc608e95 0 0 0 1 0x17030 ∧
    K [143,300,22,422,570] (11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 180 181 0x51f1aaca6b1e3b0589c2a4f703b6f376d314b0bd98960569d6aa6df9b37e7a8bad2d0e3c600d663356a43aa7b86f2a7aaff506ad9b5668b3072bc6ec143d37fcbd8b9d36b1cd673a4804cfc4a003fbc7e9a9c3866b49af471fcff17f46830ab3177ab556c982b86e3e94e671772149402e22fc76e04ecf734e8a7d4f53fbbec3639968b89beaeb615b92773bda784fd2f71213258620818f7fb5e8e2a7c5d928550c12cafdd24b7ac04136837b2ed2f5fbc1ea1c75522eace2d1027d1401dfc492731eab925b8f38b11ef880ffdded7a2f1742a45d77db039379111c4ada24a058717992199f16630a2899143881427e31ed012ec174be477d22cadc5fd2bfdf298e7c47797f7e7428372452e2f2ed46a21e7e5c57a340a21901981ad6fa3416ef7e24ae6c19ded02a538aa0d246b099268675a03d36361bf1b23c425c209f9abe992f7183ae544547c96a2db3990ffb7637cba4c1724eedee738cd4c70b97aa17b59 1 24 0xe0134221206b003c40f80985003029880a02d3a0270b4e80982d3a0220b4e80942d2e6c70b4e80842d3a0240b4b9b182d091c50b4c1b142d2e6c40b4e008c2d3801b0b46407c2d0b09d0b4e00202d3801e0b4e02702d2e6c30b4 3 0x149022148006147002 ∧
    K [10,300,22,422,570] (143 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 240 241 0xb9b6255f94bb067fda9c2319e3fa76e6041e1d53008d81828b4bed80a042c188e3382b62b0f2d960291db6bccbb7586e7390122fbbbf17b9d9a0deac9eee189e4597f3504cc88fce7e3954d1319241882a9a87247f1ccd0114304a316a30ce5273ed19e7a4d2346406c215d9addeac98630a60c67c9e6a3edef4fcfe0569bbc434a64b02578b66daeef4c733af9f8d2a644d63dff90dabd8d87c086b1261bddfc74092693b5aafa8047616cd0d3ecf1840b27ff219a0dacae0d8a21aad4fc0bf7af144ee04487201432ea430fd8f5489f7cf759fbe989bce4320381d1e1e3b171f4a554320ccf996fc525cacc4e69df555b59f545eaffdac1c0b9a683933da03eb3f346c4221449dea792fdf9c06fa36c07e04ec12cfa403f32ed28f85c1eb64ef73c7707d4bb3785af428629363dd6a7302c17b77b334a6d398648dad37cb83e5c8f38d5c1aeb6a2a66b36e4b222efc4bc9734f091a0e203c209fb 1 38 0x880041a5c00102d6407c3c0b09d0f0e02703c0a6dc0f089b6c3c0a6da0f089b643c226d80f089b5c3c226d60f089b543c226d40f089b4c3c226d20f0880a03c226d10f0e809c3c226d00f0e80983c3a0220f089b3c3c3a0250f0e80a43c3a0210f089b383c3a0240f0b9b343c2e6cc0f089b2c3c226ca0f089b243c2e6c80f0e008c3c3801b0f0e00203c3801e0f0 0 0 ∧
    K [246,300,22,422,570] (10 :: 143 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 21 22 0x8500cc9766e39e5776ee3e373ff53030e704261abc5c88690766f845e417c01985780272390d99ea87a21a1191a1c9d6a14599e5ba46d95a6af2f2beae7d667323bbae55c025f62578d5e9d609931bff5704124f6aabf3bd6d0c57d907d616a8d22b8950b2578476b7a4f22256dc169b98b6330b09424bf60f5ececf645c4968641cc903ab2e7c20590526365ab4e7b9f8670fcc24f0122b25ef26ca822953830b8cac8943c6d87d456010db63b5bae1d5bb731b88a69b0700044f0e64b810680c0237dcbe2864716a90da12ab74d3d94d2ac76c1a27b16914965bd9fc6a60632f3398c61d98b3bc2556df2930ca0d913c924e52244af0cf6b56156ac88965 0 28 0x61b9c00586e6001c000401a46e5015e1b90055901f0152c274057809c0152db8c05566e2015880a0057a027015e8098057a022015e8094057a029015e8084057a024015e806005496e101521b8005466df015d1b7805736dd015e008c057801b015e0020057801e015 0 0 ∧
    K [300,22,422,570] (246 :: 10 :: 143 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x76dc96f8ed395e3d1a69d9eaf893046188c2f9008014076a186c04d96b38bb4d5689453a9f91bb9ee9c9f51b49e1b18915b0c15043a0a42b9b75af67b3c0769551b7715d615d3fde18b261f8e71d082b9c090b8b3570a171086e6de94dce693e157d156bbb1c1e4c1fada1ed8607a12b42a8cee971d2cc9c98c7adfdbbe76f67a7f7b6caea4f7078ed0badb04aa4da53c607f760ef923dd571c15f0f6f349770801066dc2ca2605ce43614200901c0ab5c27212a84ed3531d3ad8715b59316bdea915c6885bcd060ea8fe95417401e0403fd6ac73a6ebfb8348794f2bb91ea4f126c95819a3b2628da3f5f7751e9a178fca0e62e7c86bab7143db9747d8f0899daf65a777f3271d527bd6d0011e2159249cd9784a8a043efdcea7f914630525ff806bcf2eea00fb670bf01c7781c002279d9b753261b75e1b590e376668ec3c8e4cd3ca51f918514870ba1e83aa0775e034ccea79660269a6a3e10b5d5faa06428591cce0a769990b819af290ed2266db01b1c1f71b1512c8c514622cb4999f97cd810d53a6ef3d3010d37874652774a9ac739b34304dbc984d8750a77881f2c9d4eb6ca48c168f3c29f6d9e63283a54936a20fbb41bb3bf329d99ac4821 1 25 0x3804d1ed6c01c1b0500306c6c1902cd40cb0a45801c0d2900418bc40f843380233e8e006cfa220283e8e809cfa3a0263e8e8088fa3a0253e8e80a4fa1901f3e8e8084fa0b09d3e8e8090fa380083e8e0078fa3a0183e824714fa3809c3e8 0 0 ∧
    K [88,22,422,570] (300 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 20 21 0x18cb521c797e3e02d10954255137ee54c37dcf326ac7dc633718dfd2a5d5cde9eceaa142287459c587e44de85ec2b9002e01d85ca72fcb274b0509246d90fb94199277d1373060aa6e2996ab13c042364a538b7be7b84233592016da2269fdebe2c6e9807a0c4f990049de8c347ac270a70113442f08d59c257063d659ec1233047a312f203c3ffff47db87a1db55cb60bcbbb3e686627671ea6a5304b94376a489193f643a54bab1079290b71732c3bb7c81b84dfddd77eda5827c51d21342abe4ff0481f8ae123 0 18 0x5032c00ac000001502800042058001703180056007004e8084053a024014cc018053a018014880a0053a027014e00bc053a026014e8088050102e014e8094053a029014 6 0x6900306800214c00114b00214a008034005 ∧
    K [282,22,422,570] (88 :: 300 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x1116042d99b09d528b45abc1607fb3ad37d8bb232621dcdc3799c9a232458d2a5347ff039c8cfe904c5b3923f48aa568c872ae1bb4377f1ea70c703c160a9f86b06642f630cbb2272ad89ea607420b195e8191d9abfd6d210c31d08a25444009ab94534147ad9bfe5b1b22ab78202d15fa561baf576c2586aab039b214fefd06d03d1a9a5228ea3c1443026cc982b8030328252054c372c438a19977a3de411b78bb2d4bf9422de1ec8e7e2d807fe91105827fdebbd820e338e6e88d9c3f8a37dfa1931612f00b21c159aceaf1a8a0c09b89dc7e42e57fa5d6af9dcdde4576a8262866f470f7ec987a72d0009a39fe152994b11ed0bc45781d6afd24b677c03bb2e538dfb03f586493532e842ff162cc8f21262245948dc8102477fc2311a4554f947da6a0e4ac76595821075baa00a0273070705bfad2d820c58ee86525025ce280d059f801d9e2d3f604696a47dffbda0729d6de9e6386d6e892a4866544b4d7295c6679a13b3b00e2c3e110e9412917af10a77e75aeda25e24969c582509bd220ad8b52d0648f32385b3a066de0e6a984106bc85fce527908e0b5e8201fd8daa858e39c144b4aeadceb39bdbe4e21ef5bf237018ff29dacecd786efa4f36a9aed54e196f04579c119091ef096db85206 1 23 0x2201602d30004088c00503ad8008079200703970004405404c0225028008850040da081602a9c00b01de8084fa3a0243e8cc018fa3a0183e8880a0fa3a0273e8e00bcfa3a0263e8e8088fa0102e3e8e8094fa3a0293e8 2 0x14e0f714d0ef) ∧
  (K [127,22,422,570] (282 :: 88 :: 300 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 48 49 0x464f0268dbb55387ec037ed36441dda9ca267c9ae8a6d65db9a7c154cefba627e6d2e76bd5feb1a3fb1f93059eb7b618a03a6249a437d1b82fa305e6defdf01a459cf05f1d8f27517a66b902949848a17413c35b2f8119efc45a3ba7645f265f8901c77661366124d14400c4e23026140acb44d49bb85a324454f8d1944437a3df3c16abd38ee3beccc0ef0876ad70b15959af9f73c474d9ef55c5924245502b8db8175045b8b3bc5d845be8877cbe39163c28081608d71e3ca133594e2c9b6cb9eb9ccd8323bc86a20f26642be397e67eace327e5ecc91abd96f38a9463c04cd181ef8740de3191c15a1633062ffec275eb893e54abc4a88ee7383edadebb498f2 0 16 0x140100082193001e0370005c001001e80840c3a024030cc0180c3a018030880a00c3a027030e00bc0c3a026030e80880c0102e030e80940c3a029030 3 0x6c00703400614f002 ∧
    K [22,422,570] (127 :: 282 :: 88 :: 300 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 28 29 0x6e70375e8a84168bdd2595ae9954b8ef2ee1bc93f1db8b78960bc85543c1dd418342ed3a05743c86fc0f1e896a9c2e071c432f025eed83e489c4dc4bb402a674d4ee7362e30a4bd81a5fe0fbbc667f9fd4e7269f61cc57a4267911c112fae6981151b0fc774f5befc1d8cf7d5e40a8d02de0e30be26ee420e4f650fd0558a2398d74389121b620249924bce36b03516c227070d0b455e45cd0001c08ae952937f6eafdcf52b502d09caa32bc8593b64c391a20a528440719ff3b88f7d76618861aa05898d93c591fa71b9c9bbf5dbfc15d977d4848a0a9e2578e079b2c2fbc498d77a6717226da 0 14 0x500000042058003880a0073a02701ce8098073a02201ce8094073a02901ce8084073a02401ce8060073300601ce00bc070102e01c 2 0x6d00106c001 ∧
    K [170,300,9,422,570] (22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 360 361 0x4ab93f547173f061c675a36cbaf5c75d72faff866abf4b40fd873d7fc936ba845e70a47796b0f477377525fd7a8f3baeb0f4f63d6953492c73f5a8cc2640017e60010c78aea39a7f53baf8effa3b4a052fa4c647f270e3f491f8e728797a570c7f4545e70ccf5d23bed212e52000b52994993d8e44c1e1c40d48ab8c054f7dfacc4d96366ff8372719d680514f251ca484b891327abeb482605640b59ee71864087469adbac06188e95e5ad28fc96cff11f598148fe282494a7781a8a0e71418161694ae8abecc7098e4de05f46fa214685af9b1b62ecaca382db50130aedf87ccc4b17a3eeaa9e9b251ad5463b6d642bb0c0a34f78930a2ada4616cf2fec211153ec0f1ccc607628af6217a29b036751320f76eb6c65558136e0574595acc522b06ae113893c2fa6fc33c284e0a1f42637b1c4c6fca2c81ce212dccca056675cbcdbf54ebdecc91ee875b7df20fff2f98001528e1a99f513dcda0327e88b15bc8474157abaa8b8da5bd049431ed28914d60fa 1 18 0xe0134129206b100c40f804c500300fa0000011913d00b5013c5a14030168500d45a38023168247185a3801b168843905a1901f1682c2745a3302a168e00785a3809c168 2 0x15100f1500ac ∧
    K [300,9,422,570] (170 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 60 61 0x13f4a93bae25712ed84c5bab4ebe4bdbe28ae2b21b90d4a0865932e21eb95fea25e12db651dab16ba191626d1907291b6b58ea0f639dcf6f59ae563b62a2d8ab18d3fd8e235ac54e13876bbe7c197099aaa2ee2e664065887eccd6f6dd8bc77dfd346dab626f98c284c715fdd59e38b9dbdccc0bb2a0ac3ab423aee6dc4db914ee6e9b99ac00c08f076cd6ebb8156a609927719d8743278109cc40bf00fc6d1342e7a93fa95d4450aaf3334e01555591a31a8557e39be4a5c31d38b7bb9752e7eda844d3c865b30ed3bc4987d167a143a08a7bf457264c255061c7b3f26c7b3c62d408c7008de436cfd49a51ff5abf2d3 1 18 0x30314023802303c8471c0f3801b03c843900f3a02703ce80980f3a02203ce80940f3a02903c6407c0f3a02103c2c2740f3a02403ce00200f3801e03ce80600f3809c03c 1 0x15200f ∧
    K [170,9,422,570] (300 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 72 73 0xae19b3fb79fcc537ce1e7b661cd868958db5570f35c2f61070bf4745ac95afe2a19e4c03637032b835b72c7226ccb9340fa933a95df4f07ebbf508c7f39e3e0b8abdd58a7b329497b14dbf8cf5e1317b899bf193d32d7b63ffb5a8e0ab9a54ef247eb555e709a7abd2187eff76208b9bc85a8d2c848ffce831abe7221d025d11a90b5af9790549c8f415a27fb0784a04d16859dddfe3c838e303c05ab8866cbf727ed26868bfc8546bbab405aad7c738280e04210a8631b6dbc98e7ffc4c29a5b85ba6c7d97c8aa084e470611cadf2ffa5e67cb85aacad59d382d8dfbe8505bf5d0a5208adf19b906761400576580cf193a7e43da240a 1 15 0x5004001245ec03c96e80161400c0149084005245e800aa17d005500c0123302a048500d412091c604884390123802f0485013c120102e048 2 0x15300603400b ∧
    K [9,422,570] (170 :: 300 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 4 5 0x64c33f39792003b9d2158f84d5cadc09236fbcbd87f306caa8cd7863831809f8fe0bacdc0934011b1f3e0d2f61251e7329cc70ad8617c961a457a45736c3f90d909a1074c03f9c4936e6073d7269ae30eb5f465b82b03cab2155379109c6312e3f6fc873 1 13 0x211c700484390013a027004e8098013a022004e8094013a029004e8084013a024004e80600133006004e00bc010102e004 0 0 ∧
    K [579,13,422,570] (9 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 17 18 0x94396ce6289faab70948f1b25d27661c5aae989a5119bc8938e64d85f7b4925b5409adabc72044a1e00603517de06217976b6da5a6bf7fe7c74318ea858998cf138bb891719a470fe02d9ed434c25cf4c504e49fd6b1a6d3039a8d2d90ea5bb275e857882d8f990130414b606810117ab2d234ffa1a47dd50835b60a263d05ff0ac89c0fc08a50c13fd0118a2122762e5178b427ba82e6e2dab188f1084f11b40c66fce36c7346c63450147afc8423 1 19 0x300010029472404651c8011880a0047a027011e8098047a022011e8094047a029011e8084047a024011cc018047a01801195bb004656eb01195ba8047802f01195ba4044102e011 0 0 ∧
    K [13,422,570] (579 :: 9 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x61ef1ded41828b24faa64fe894946377796288d1e16ef3f9094bfbdd634ffbe780fe99a3dd135895f474df28a897b23989147ea6c8a2bf44d818733c27b91784cea6db0a4f841d7fe0f8c18524cc457ca176db697d43f58aa54187e3e580ab6e759499271bde7ce864a23a8a7135dafcb255359ab5cfa6543c9c735bbd756d23e4518df7747118d17da0bf8ed5f248fcbd31b9df94ca82da2b06dedc3095eb2a613031ea3d9b85c1abc69133fa40745aa5ae490ab75ca0c4c9d995d50568a39840357cf2d1cfcbc74a18f203d3bcc832668da43b6cbf6c926fd3f095864209445b11c2cb5720595b73a36ea8133c90a71262cf6fa6bfce196763ca85bb40fbb04c7ba7a8dfdf3d97ff1daf75d067694c73edf2dcf9512910921bfa61989f515a7ac44030750fc3bcba12c2debbf5cb8dff39679ebc15974956ef7bedcab7ff2698aab5179f37ab5ac3eaac5b661515ac5b02de85ac0e2d929ed1a8b7c5291054620f763715ca76d3764a856429a14d92e65476b68aa15e2bf8b4768528c813359a52cb048ed4d33c8aa089d27c594d46b06712a7b9c96511 1 14 0x94724fa251c83e8880a0fa3a0273e8e8098fa3a0223e8e8094fa3a0293e8e8084fa3a0243e8e8060fa330063e8e00bcfa0102e3e8 6 0x1580101570821560191550ee0001961540a2 ∧
    K [26,320,422,570] (13 :: 9 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 26 27 0x3d8c9d0d20386042617a90bc93d27e29c188ad1644229cdc8021258c99354783d83f92ad0e2521b4e67db94df62bb985f6a01813cc4bccc3e2a17a3ba1d4c68d016f23e2a815ee82d9f79aa11ed48fa2d16a7a11e517fec7c927fef4b1487e303de2f2ff868075e6d242adc31e688b76321cf92052983db2693df412720f98ace260b1cd4c275bd3e30097a950c27fa73884d17801e073cb400d378adca26865449bcc088811bdc3b6cbe7203c5af66dbae30e0c7c324f0c3e2f0c038f86a748808a033da331185f70cc4cb607432bc823418bf8cf40a5b389e565ab176738ef3bce839b97bc73fb1b8f0799e9ae5bb147e86042c6d9bc1f7a9f92999cb88 0 9 0x1404b003e84ac005404c002a81d800a202801ae808806ba02101ae00bc068102e01a 4 0x15a00815900b06d00202000d ∧
    K [88,320,422,570] (26 :: 13 :: 9 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 25 26 0x34dd5250fc988dff014aa64256394659975d304f31db932eb22af436f3de1c30e9f5ac3a219cee9ec5433a742c540981c55d050e388315c13e5909e33239fcf86f979d0e3185665cdd11415466f31c5eba2f0fde9e43bd92e0b70abc63ab952bb8c28cf8422c32cfaafff9335c8dce6ccf82282a303afd78d4dbcb1666db3458f3c8b4c6f8fba8db581c1bd30f6f90a3436f8ef91fd4b8d11689791792924fa86acab44030f41e43362c5d37c902fa4dc324f1900c3c3ab663ebb3c598459ae61059a473d797613f293cb89934869c4c51ba7a79fad00b0539b12122cc91cb64493fc23ecdb32561175ed 1 9 0x3000b004c000400a2028019e8088067a021019e80600673006019e00bc064102e019 1 0x1f004 ∧
    K [320,422,570] (88 :: 26 :: 13 :: 9 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 48 49 0x2213bbab0180dd8008b7ce03f2dd82fcddf691ff057686837975a42fed1c5a002636d2f01e780b73e02384fe08e6bb2f8786aa138d398f4a0847f4d3dbd03c2072cdec7c47462d39f31ceff363044560dcd6c0bac2cc46c6a189041e6881aa2cb0b9b5212114b7e12e4d920455022105982e0e61bf9c9a83c69915aae13d9b3d77ff078841d2f79d9e6146701da05c4508afe5224fb5f125f5509a2a8d13ea07a24d4a5721c0f352cea30e219e9e3c6eec6ca00183963f397b3d9e65a69bbe4a2ebc2689bdc29ba21d2bbf401fd1340fd6951f428e32639f7a4a295b956fe99158d0d496a6df6ab290ed2bc80a94f32743a3e5ef1338a8eaec13412719ee751a9d24b4ab1c882523 1 9 0x1206b007e01a002fa021030cc0180c3a018030880a00c3802f030e80880c0102e030 2 0xf020006 ∧
    K [26,422,570] (320 :: 13 :: 9 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 240 241 0x1d63be0f0a253eef52b3661b655890273c669ee911651cea50ee49276f90f376ab908e107dc53ca3e97ab71d95a5b59e84c888c8b7d747d7e6f760c71f54a7226b58a2af96acb88a451cd494c0a6ab41cce61f12f32a0f7a9a2bd3a5fc6f8083d2735682020f371d41869ec18cc2a9e6734bea8e2e92bc2583aef4b79cb94bd8adb4d807ab305312b577f91f40b1ac4274a829f36d30233654891e4b2c1e75d7fa6ef6dfac78db0899a8f5b2c1f039f470bd6fbb0677f520acab8ad8b021c683d2582447ae6c05d57761c64090d83678ead66b931658a7d733104a66b67bee9e248d3a33a513fe7d5a58ec770c148687df861b7d4782a70f1f0228140d2fb5fbdde841011dee66c385d3948f65ab96fc4ec5e1d0b995e59ec23ac90e9b60cb1f901f6a8805ca378deab5b846ba926eb0a1 1 11 0x28000007880a03c3a0270f0e80983c3a0220f0e80943c3a0290f0e80843c3a0240f0e00bc3c0102e0f0 1 0x2005f) ∧
  (K [88,422,570] (26 :: 320 :: 13 :: 9 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 18 19 0xeab0fa0b2c3b32e85768533ddd3e35bb5d9aace6753f2b0602f3ccf94e7878e8343b1d413c1a0c081e288d3fcd6cf7d19a3f0b13feba3093a4982f2f940c3de01bc0c4ba96aa612e802c1ee05e46ce18300470c238e5de64a5cece661cba0bc303feeb90fec5ff2c58779d1c83550ce3c2f12a1b7e9f8a4799a02493a5265c658dfca0c1d403edccdfd102682776c9cc86a7fcd53ef9d0ef5b989ee18d69cf3208d3bee19f34ba87517f4c6427b4fba0f6ad17bb774d1e2a64d8d11d224c81bc7bbad6321fbdd83a7b1a9ac 0 12 0x880a004ba027012e809804ba022012e809404ba029012e808404ba024012e806004b3006012e00bc048102e012 0 0 ∧
    K [422,570] (88 :: 26 :: 320 :: 13 :: 9 :: 22 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 48 49 0x808893616cd12f3486a24a9b22e604f3c0e29cdd905286698854e945a0c197b98f8c39f99da82cf7dc08a0332140a49b689a0c13f92d4f9cda6107cc6903a67fa4bbfc50379b383414a280945e7b8e88dc0c463473f21463929ca328802966ad1ee9790e6ba53fff65c01a70038b442cee0a84a585904a23ad661d2d0f662c92d4d4723074e897be9610bef44e497c9956df9b78b45947b30a56df70fce9a287d3754b9519d2792c885bf2793d8714949c6006e708912382de46b3bcb330a08b4d7d084aa4d82006d3fe37077637efed7791c1a485a3e838c101f1bb2472ac59bc4fd850809b8afa6cd1675fca0fb4579b96d986fe4dfa7d 0 14 0xe0134009206b00c880a00c3a027030e80980c3a022030e80940c3a029030e80840c3a024030e80600c33006030e00bc0c0102e030 0 0 ∧
    K [266,320,300,570] (422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 6 7 0xe73876c0b28f45d7a88a9335586f36ad54a51339762ca32e3a0c32bb365a82de5d8130ee9fcbdfe09aed34a40b3242d905dd791646e4a239606cef0f2004f28bbed0ea3e241edebade80a4d9c66425ad747e50d5f84e4fc5a1100572a6b87727da76fffbb23088e6087d534d9f3e5331f6e841780f044f66a2de2b461484525e1a4ed732afae9b77122e1f4514a6046472 2 10 0xe84ac00ee0c7002e01a000f802d006e008c01b804e006e006c019901f006e002001b801e006 0 0 ∧
    K [320,300,570] (266 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 4000 4001 0xa9b882b07f8db1277ab0714a70475f90947ff81f43b6f8992b5c8a9634994a3bb995f0f4e897ddfca29251599c336539a8d658bb6584b59623101318255f235c752a87c7bb60fd205e00d80d486673eaeb07634703b56224d3e16e6652ea34932506f6e44bc70ab644d03732e7f814aad0a2b852d47575ad5ad7ad320908aca3e48dd5e957aa931a73088dce3ce324b127dc55749b4bbcd80edaeba65d8e1b5b38c36922dc21a947bc011adc4f1e7d66198345f339807f7f01e7d6bb93609d02ede21810f1515ae06c93f53cfdbc85ae2b9180fe76fed8e184e378df069a94e61bf6fc849a14088b5fe1281e62584f4878b8954df00927372715d1968e7b11fe671028fb247d61010fd13b196818c1aad0a59adc06791a749907bb653027689dc857674b04a8e7771afb47391d05959fb78cbc073232966db4aee75b961484f336aa0614b950665535369af0b10fe52f3c0512f81bffb2688d74346c2857719e5a4d90faf69fa41ce7879d16ff731db55097456ae36f060fb839d20b028c1236fcbee05231c476b573c0c60d123bd15d24714e8633ace46da60a044c1db6383856cd4bf0afd00a9d227cffc2f8dfb1abecf8a87f3db76d18d5ae817b8c0c415bedb129e9a067617998fd5bf25f937a4b4d7949fb68fd95a60f6a1362a4ce731e10eef1c08946066fdbc4794a8329b37422743b40c6820acc 2 20 0xb839c1f380687d6100004bba12b3a9800b03d2e0c7387e1bb83d2f0a12c9a40109f520001d5a400cab7813e04e2dbb450b804efa0e006fe838008fa0e007be83802dfa0e008fe81901ffa0 3 0x6f03a05c0b906e0c4 ∧
    K [304,0,2,300,570] (320 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 25 26 0x272bca3dc12a543c69885ccfe5b8718550756137f58b748df67a6459aaccd7dcc134083a2a44f9706b110c44a06d8917aeaa62704f714a02104ff5a7230d2dea77c4673efc0291f111776ea0246c08132a9f22bb9ee590b29ac0e2322df06afc0725b0b10ae222668e3f6511290a9283b81ee44e50c5d6f664f309f83b7e723a06b9869e5997e211a9b463f1fcefca76cd6ef6b32eba8426a72084c66319cfa3af5dd1c4b1718a3c43cc0c8d8c2b714e17894688fdea67f0247a6d7b3b937783480b7df45d7d55873c7af3bb8a3d79320ee4efa8b134923cc65dcd5247626c13844cb9 0 12 0xc40f804a90030051800801020a2019e0028067801e019084b40678023019084b0067801b019e016c065901f019 0 0 ∧
    K [0,2,300,570] (304 :: 320 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 120 121 0x1c7250a4303234e999d9bde66ceb2f8990b5ab1095b925c3182c4340627c098f2d5b3336ca7e8309ca26643602cb0dcf6138f600497e0ba13fe1302824692d4c3b8f5cac0d1eeb5a7e38c3dea0cb8b8442bf70fd164c9f8a04c523322e3b759c24c228c7fc7188c26524d2032549fba53e9fd76eb2f2153763b644ef9be11920157c37f37260c7e7b45f3e94b8eb929304509ec01d4e454686e9ac8390e0120ee893d93f9a0f9151ab9cee94da9434d704dcd4357f31c98f02909744f56ab5c5136428d22eabb06911c99bd27073b89396ccf1846462ef4fcc3e5dd611844eb30c1b03a48aa6f90a5f9c0f6cbb85e0a290b41f27ca51f9ca329ebcc4aa0892b31ad8121c6463494c87f8f92835c0302f6286db1d97a38e54c2388c625ee9f1023022ffb0173f8 0 14 0x2c01c04b804d0076c01c106900400399bbc01f805b078084b41e38023078084b01e3801b0786407c1e020a2078e00281e3801e078 0 0 ∧
    K [2,300,570] (0 :: 320 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 480 481 0x1f8400d91f411cc7a05f247ce18c8b294b3c96006595fa6fb8e3257077a084e434a610c09ca497b5fe17685cb4bc22c26308cb00075fea9a6ded455d2d3d3dbd28adac636ff3d36c741a7b4c61ac4548e3756b1a3704b18e89c46bd8e1e0077873a4374347baca472623cf3530516a9e0694e82d5d4b22b8a8de0aba55ec166e8e4ca7caa668a0267207e87295651d39c640f170cb6fa633e4820a0816a5295ac589c2e0eb16be6c2ce350f3a7530dc08f7ef9cc58ff30dd0603bde6df5b19c83b042a110a91dc0f5848228c9c4dd08f0c0d6f52fe618cb381e04517a16148b8cadff404e30cec99e8409500be273f376eb2b90eaac2fc6db83e61f1a011699002c9463e0ce76debbd4cb307295fe1d517edf03dd40b73f57ba84c47882e3a188e3e2b09a149afd609881feb860084a046a372b5d46071baa93af742cc92c4b9403e486a7e2d2f5585dc910a8a80806370476a15826cf07d48f62285cde4372a569760c4822c81674d72b9175fe0 1 11 0x2a050033e016c780212d1e0e008c780212c1e0e006c781901f1e008288783800a1e0e007878386f01e0 1 0x7002c ∧
    K [22,300,570] (2 :: 320 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 240 241 0x62458f3980649de50d28803296edeb3d0aa75c88097c0de8b410a14e15590b5c10a453826972a0a031b0933e264fa6e7ba67d684ce636cc76198727abe4df430d5af4ea31c00c9822031502c71137666ea249562a45fb21c57bfa00e3f86ccb89f272b19c6c776dc3e350cc0540044a3b105d48fdf3795bd1379d64a7906f8b2a3d170066c3b0b088f6a6fb14a39cd729bc9724fd74c98bc5225ede07a800368d1f34e9eaf7f4be7f700158fe52c0f485e67df10006b1758c3ed53f6cdda37c986f0f986eaebb96f95ecf1441444b0fec039b080f7ea735f2ff80bc63f23072d9fe9d4cdc88141ec9d311193045bb83e146f850492c8a91707cde5d718c5c029dcc1bb3352cfb667791ed49f1b2c02958425387812a755c230f2905b59505cbe08d83e3a9dabd756b429d7860e98a361aa78c41b3d898afa24ca473069693df4eceda4f942f5085ec46eebe5cdb7b82ff574dd7d35ea3ecca4b34252eb9d1e534688c81 4 12 0xa400c03b806803f1800801290040266c01c0ff802d0f0e008c3c3804e0f0e006c3c1901f0f0e00203c3801e0f0 2 0x7001d06e004 ∧
    K [300,570] (22 :: 2 :: 320 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 96 97 0x26fed9f18a9c1727d1e39e0c6986f65eb8cad85c65dab40f4b79a305ece11aff936304409a704a4dc56ebd9719e77707c030e4b847bccba3f92373e6bb4cd42ccfbe2ca1b56f913746389b0ed97719d25d882786a4035abd82cd03a3be3ba05006c3dfae772ca587fdb5ecc5f96466a242d5c749fed59224afeb71f2232de9716d7b302b55bb2b5aa8023e296a8bb53d08829abdcdedf01279f9da3128f0130f207bd4376b9025c0a7598b30b80e8c882849ca3b6271a3836621324b9e58f50022f2baf81480a678728e2e265c25768b7c21d6b4f89215f1924356e46484e6a81caf7d351ccfb0793fe6d52265b24853ff23af8f9b89790b6687332295e5710c3763334dc264b53a8c47cccfc971e1a22379ff43821d2d37cf3f9213549ecdea947fbc68acc865e44ebb39fd5db710bb000a70 3 10 0xe013406a800000864328007802d060e008c183804e060e006c181901f060e0020183801e060 0 0 ∧
    K [251,177,570] (300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 72 73 0xb7fdb8ed4053d4b90aa3e1c9c47ad457c16d7d6e20bdc6a7f34fcbb5e837cdf863c14f691a801d06cecfca369c2ecfde1f40f76a8c43f37eb731af76ba01a653c8c7a04e96606e33daa0acf322b2f76d0294ce9c4b9853dbbe7dbefa3e0c069586cf3cbe47fb061cbc3c17a5e49881aa0da933bf4ef2bea3e3396f219f8c50f15a7d9477281ddec5c278a5d97ce95e9b9216284fd135cd714b3016f2af3bd94c9d1efcec2f6ae2c9f4f86b6475ec207ae129d75616b695b8dade6ca8a8256f6d6097b7004a67789cbfe5cb9f1342b2ff19f0339e52a9de1c2c22c506ea0637be2acaba00f940b2588608789d9be2064656 0 4 0xc00ce003003642b002996f100a 0 0 ∧
    K [177,570] (251 :: 300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 480 481 0x99dd5b13e1b84b582c48b86e2bd62a52b1e72a9eef10d43e158907a33b9699adc37f9cdb7590c510ee3983fae5a7be47dd401792815a8624e438c58cb6a6112b1e15e3634566f3e494002ea6df3d3f7bc4922375364741a969064f4ee99f509c1f44be7cbade7f2157b6604f7857425729ae1f31992ba586b51a8948bd8ed7ae5751d41271bfb01b38b97bd2b584a3ffbff3059f459499e42f2c128e00430bcb855f375bfa3829d35aed8ef8fba95222375391059022876ae3cb2d11d523efb17472ec6f130c053f57138c8399f74775da2f7fc1ad67bb94f4c018bb4e696cf0cb2f616aa1e6cc8929fab4266c80ff2b060cd0d3941d1609205f26e6c0df08ec7cbea22ce7efd3a4c6916993cae51ab48d22895131089d2a983c281451302b8ce67b790d2a7caa19a182d62ab2e24d637f26c42c9e5a15234574e22e32bb72c820362124c70c22e5c2f33da6e9f7a1c703d5b7efe80 0 5 0x200400a5c02c028900b0011c03c02f1002001 4 0x1d04a02700100115e00c00a ∧
    K [1,253,570] (177 :: 300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 10 11 0x1f9039e7cc68078b0769356406734b15354f1c2c21b9905d8f4aa13507b681d1974b746a51a01e1457ba547bfcb82d7ea94c2094aa52198972498d0bdbd2ed818d885d0e685102a54b6e8a6f4bcc64b9ca276a68a6b971312ceeac1e6da1b7e16bf7a19dd6bb27e2dcc8fb5b352b8d92061a3cbed880f2c43596b8d9633c79374e154e81c9b29af38b7c65e7e03076ea 0 11 0x3719400addbe402816f800a045c402816f700a05bd802816f500a05bd002816f300a05bc802810e200a 0 0) ∧
  (K [253,570] (1 :: 177 :: 300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 1000 1001 0x14f5763806f433b3f4eb2acfe10a5d088385e3d7cbac80a3327fa5e1e000cb06681d35df364f8bc9536056e7f374e1c14e6eb8ce46a0405dfc2aad791423430065a60bae3bb67844a99a49d2f7f7d7353a4d4d3627b4fec7886dbd09f203531070d9d59da6c52c78e13bb81deb2b8d0c5a52400618e9224b64cba8ef77cde2ae951d0b8d74570860832b37612f779b7530628e33d838ae8be1d2b2e23cac1644a7bc37f4bd07fb9adab82bea7f94400b79c9a7d75cfa2a978562e5b6ad89c8a900017f58f596a73638c9fbc4dde169b9493b9cb8f0b01b71ec97e9b09669b0f51f5e5b10c270b4923225af75b04a1aa8dba591540174b94f341bd32e81713e27a5560813e7a5216e5f12de95ea5bda69541fcc6dcd40c570eea87cd8b410de356c4b9a4fc88b6699b228e9dda22d9aa15f59d418c63472ef00bc5c16492436b65acf60e92d55fc8cc982dbb9cafba9f70419964c7c4927fe0486010fa37935e806596847979da6a2706f99dbc809a 2 0 0 3 0x15d06f15c02615b0e5 ∧
    K [242,320,570] (253 :: 177 :: 300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 12 13 0x54ba2fbecb0c51a19490c886dceebf09dd04ae448ea8c24e79742124b76f42eb35357da761e123c626ee5cbf15e8dcea6f70e50bdcf4165ac09dc31eb9eb18f12570f723be16c345197bca270a4f93c7aa5a2e143a4ba6c16a4e9b96a9a424f27e7d4ebc229f9389f1018635944f4f8484c57302c6717fa274d1f53d5d26cfd57b2f0412590d723fd4fdb1a7e5d3c6f09920c646e0f5a56aa74b97e7afa66101d9c505b839863800a63bac993645b47bee4a3f07dbe5392e923d7f1189e2129f09b1 0 29 0x3470d00ccc208032e70c00cb9c2c032e12f00cb9c28032e10800cb9c24032e09400cb9c20032e70700cb9c18032e70500cb9c10033370300cb9c08030970100cb8184032e70000cbc284032e6ff00c05bf8032e6fd00cb831c03016fc00cb9bec032e0e700cdc6b403336fa00c 0 0 ∧
    K [320,570] (242 :: 253 :: 177 :: 300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 180 181 0x246380a3d0f8eec4bf9c658c9659b6cbe27ea2cfd4edea46124a694d19af58340abc46f7e797e33fab8cb5e2179aeefc492b05007c8a91bcf4c56fba250a7dda54cc0c8b8be6b5d63ac3bc7aa12ea6c456541927a42d00307c22bbe2a1f3b6803757814465606a45ed2ec1961988d6f6a3c3453eab1766737e76f7ede5b20f535db363cf47e7a73f06c6bf8a020468c94cb1728625375c5e3fe402ab219f2a61b2088e64966568596ff18f6c9ab63794b34cb57af71f5705b1de030fb1632f746a35c0a407dffd08aa8aae28137816f115052b556b51d8f6339ce8eec827e6c94a9a460e0052864412f87c80e6a70dbc1e4c6d0490edaa911b82e69554378bdd0a3dc87043ea0400fcf39870ed07884cda79aa0442dc8e0753c37c2949465dcdf164c0475b24bb86f84fadbfd18c8233a190fcf4de79dd6af524d1ec64066eb174c9f456da028efee5 0 0 0 4 0x6f01801f03215e01400100f ∧
    K [304,4,570] (320 :: 253 :: 177 :: 300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 360 361 0x447ddd77e5ce127a4cea692d84c1794e8fac4f613db07400f9c8ac54da68afeff2c86158519f178ad255be75ab8fa1c45153fde929bff4e557f74f4582cdb723b6bee64f88061290efd2cb76220ab7f72665ab72fe0458a1079d4983384e4f70794172189bfdaccd63c105cfd336cb3634584d1d55f4da11e010c8dfcdf9f00eba2575424cd6af8b980473bbbe408363c3fab5fc6afb63ea72bce0bb5072ca8a78e92e66eb975ded87945928b9e8b729dd0a0c6898ef70f9952aed69fc902bb8ab4585a21d2f0a33505d8487c869f30a86e3d8e694bfcd627f2b7cd5aba071dec4bfec21cc413e021044603d2ada7131b65f0f163fd04f4c9e9172716723f5e938a7e338cc633bdc76b17e47e108986557a9c464aba76de5a3dd2b3b320e10eef80a1a54a82fbbf0eba26e8736c2dd4762ce79ad00bc7488ad1dc140d1cdb826fb348fce6c8a74e83e3347a98595aaebaae1db3063c291e6654f3a2f30880 0 0 0 0 0 ∧
    K [4,570] (304 :: 320 :: 253 :: 177 :: 300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 480 481 0x36f1421e7c925084f98c94ee8f225ad1d34ddb4b70be1f91682e3e9f472020464688de5dbe299a81dde1d801338e56f51f669328327311cfc40b528fdf5dfb61d99e4814bfd7b4f222068fc9d17cd51872a385750b724a1e0a4b253ff8909fe91b17a6da72e0dea563c91627a1faf60f136a109d906f52d83a93c36f85c60135c5b242de7be2827506763d3f98a2003e82c01db120a93683bf2ad7c6d5a5d0be302b30279a4142ef02d73c487efae01833611267081a3648c9e333d1539cdaf231f7c61ac231f47aeaba13e9e47a267d4c7024ff21eb680d34ef864a8f83ad445a8e2bfe656c383da20548db360bc064b8cfaaa9949889069461572850bec3bbaa78f042be2d4665e231b723c865ce30c9dbed07c38d887f17402016eea3fa904449d99de82a6240c98c92dad7dd81af9df25e777b68a907609cff09b9aa4849518d07cb6b2e080578df3c8ac2d5caacf9e6006a10ff643a46ace1501924aac6d84f2b168402452069dd61d4f9f85c8884cad3673 0 0 0 1 0x15f03b ∧
    K [25,570] (4 :: 320 :: 253 :: 177 :: 300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 17 18 0x27aa7830b32435ce689b1d529f3576a6b843a9008569a0f3e52a9b3e45a4ee728f16a8ad78edd2468d16e559888b0bfaa865a007820870ea4e0fb154ee6beabad58900b31ed588a268be41682cdca4e2ba3b49de2b83ff9cbcb314be6a66e5df179225f1fe9930007583a88db3614903bae54c3cadffdeb3a5125bf6515b54b185a7173272845bc9dbddb148f8e126a96796567d4e26a76ed612cb35a2e17145a90162113a52059e1102 0 0 0 0 0 ∧
    K [570] (25 :: 4 :: 320 :: 253 :: 177 :: 300 :: 422 :: 11 :: 265 :: 29 :: 14 :: 12 :: 546 :: X1) 720 721 0x1fcc91c9db7dd74eb3df8255227a5494235bdfe26c90b0b783e79a1020d87dfdf38226c9588f3ef0c7970600ef83ec236609095b6247370590c8444f50480a6a18c19b9f236fcd224b1da7964ad0d849d4b110dde94bcb1e8ad659b8510eeb44d217be7ed8d212e3fb2cd6fe250e71d44e1b807e2ca075db3e1630127e225fc66b83dd72fff5ff99a29d43879e7d05939414f73602da427fb8ec55e9cb314fe59f83f13a32b8a0cc6afaa1d288c6c03a3a652c6dfebbd8d898cf0cf8db7eb43b40783a360cf73c749322da2bf622f3e673d54fc8b42e8a9e1ffcf0437a9b20abfac3c3d8f2cdb62da4fede797789a6b9aa7a7693f6c3fa96983bb442da4408f22dc17d2af6ef7919307c0ec85e15dc9da77e22ad9d38d16e88a26d9f7163daebabf713918adbd29f06c847ac8765744d429b1f7e0bdbb0b98ac21dd6f82ee6961108e1929b1a304a99a8e72cd1c46d83d4175f4e5f1047a7d286c6c7f947dbb6fb659db452e3b2524661b65aaa124d552704bcca5886da607ff79e65c0470b952c67217331ee9e95eca0beabf4f28b77bd6dec7b1d8501bf6997dea3f81dbbfd6e47b4d95611488893f7e8620c9aeebfa8732d23525c02421141ebc1b87ccc4268108d3270abdb7c8b4fb4478080bfddd62fcbb7aafe39eec0973c30787d449823ed2c5d5c7cb225d7fd344023e0 0 0 0 0 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem root8 : Claim [14, 570] (12 :: 546 :: X1) :=
  (branch 150 (branch 162 (branch 22 (branch 424 (branch 176 (E g0.1.1)
 (E g0.1.2.1))
 (branch 334 (E g0.1.2.2.1)
 (E g0.1.2.2.2.1)))
 (branch 4 (branch 422 (E g0.1.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.1))
 (branch 420 (E g0.1.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.1))))
 (branch 22 (branch 26 (branch 434 (E g0.1.2.2.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.2.2.1))
 (branch 127 (branch 166 (E g0.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 306 (E g0.2.1.1)
 (branch 28 (E g0.2.1.2.1)
 (E g0.2.1.2.2.1)))))
 (branch 263 (E g0.2.1.2.2.2.1)
 (branch 336 (E g0.2.1.2.2.2.2.1)
 (branch 322 (E g0.2.1.2.2.2.2.2.1)
 (branch 300 (E g0.2.1.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.1)))))))
 (branch 436 (branch 24 (branch 264 (branch 304 (E g0.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 246 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 247 (branch 422 (E g0.2.2.1.1)
 (E g0.2.2.1.2.1))
 (branch 316 (branch 324 (E g0.2.2.1.2.2.1)
 (branch 11 (E g0.2.2.1.2.2.2.1)
 (branch 70 (E g0.2.2.1.2.2.2.2.1)
 (branch 263 (E g0.2.2.1.2.2.2.2.2.1)
 (branch 448 (E g0.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.1))))))
 (branch 324 (E g0.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 22 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.1))))))
 (branch 324 (branch 248 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.1.1))
 (branch 168 (branch 300 (E g0.2.2.2.1.2.1)
 (branch 326 (E g0.2.2.2.1.2.2.1)
 (branch 420 (E g0.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.1))))
 (branch 330 (branch 434 (E g0.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.1))
 (branch 0 (branch 22 (E g0.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 266 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))))))))

theorem root9 : Claim [570] (14 :: 12 :: 546 :: X1) :=
  (branch 29 (branch 325 (branch 431 (branch 163 (branch 277 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 230 (E g0.2.2.2.2.1.1)
 (branch 315 (E g0.2.2.2.2.1.2.1)
 (branch 662 (E g0.2.2.2.2.1.2.2.1)
 (branch 329 (E g0.2.2.2.2.1.2.2.2.1)
 (branch 347 (E g0.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.1)))))))
 (branch 662 (E g0.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 343 (branch 263 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 177 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))
 (branch 21 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 572 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 263 (branch 4 (E g0.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.1.2.1))
 (E g0.2.2.2.2.2.1.2.2.1)))))))
 (branch 359 (branch 307 (branch 305 (E g0.2.2.2.2.2.1.2.2.2.1)
 (branch 343 (E g0.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.1)))
 (branch 163 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 17 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))))
 (branch 357 (branch 155 (branch 161 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 559 (branch 331 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 249 (E g0.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.1.2.1)))
 (branch 309 (branch 307 (E g0.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.1))
 (branch 445 (E g0.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.1)))))
 (branch 293 (branch 331 (branch 6 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 179 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (branch 20 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 177 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 251 (branch 662 (E g0.2.2.2.2.2.2.2.1.1)
 (branch 329 (E g0.2.2.2.2.2.2.2.1.2.1)
 (branch 17 (E g0.2.2.2.2.2.2.2.1.2.2.1)
 (branch 309 (E g0.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.1)))))
 (branch 159 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))))))
 (branch 433 (branch 23 (branch 279 (branch 327 (branch 81 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 295 (branch 177 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 253 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 295 (branch 315 (E g0.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.1))
 (branch 297 (E g0.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.1))))
 (branch 165 (branch 20 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 267 (branch 449 (branch 65 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 293 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 159 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))))
 (branch 277 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 161 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 173 (branch 295 (E g0.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.1))
 (branch 281 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))))
 (branch 81 (branch 327 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 586 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
 (branch 151 (branch 244 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 327 (branch 267 (branch 545 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 177 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 277 (E g0.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.1))))
 (branch 277 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 157 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))))))
 (branch 678 (branch 173 (branch 127 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 295 (branch 108 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (branch 244 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 173 (branch 6 (branch 253 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.1))
 (branch 7 (branch 429 (branch 214 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 295 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
 (branch 214 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 295 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))
 (branch 161 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))))
 (branch 175 (branch 244 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 300 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 157 (branch 159 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1))
 (branch 438 (branch 313 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
 (branch 316 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))))))))
 (branch 316 (branch 22 (branch 26 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 152 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (branch 9 (branch 644 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 320 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1))))
 (branch 435 (branch 11 (branch 249 (branch 321 (branch 23 (branch 295 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 437 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 151 (branch 343 (branch 329 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 311 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 167 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 9 (branch 155 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))
 (branch 23 (branch 161 (branch 267 (branch 263 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 1 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 341 (branch 327 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 6 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))
 (branch 173 (branch 214 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 177 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.1.1)))
 (branch 584 (E g1.1.2.1)
 (branch 26 (E g1.1.2.2.1)
 (branch 20 (E g1.1.2.2.2.1)
 (E g1.1.2.2.2.2.1))))))
 (branch 305 (branch 151 (branch 345 (branch 341 (E g1.1.2.2.2.2.2.1)
 (E g1.1.2.2.2.2.2.2.1))
 (E g1.1.2.2.2.2.2.2.2.1))
 (branch 357 (E g1.1.2.2.2.2.2.2.2.2.1)
 (branch 155 (E g1.1.2.2.2.2.2.2.2.2.2.1)
 (branch 307 (E g1.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.1.2.2.2.2.2.2.2.2.2.2.2)))))
 (branch 25 (branch 177 (branch 151 (branch 291 (E g1.2.1.1)
 (branch 429 (E g1.2.1.2.1)
 (E g1.2.1.2.2.1)))
 (branch 155 (E g1.2.1.2.2.2.1)
 (branch 269 (E g1.2.1.2.2.2.2.1)
 (branch 253 (E g1.2.1.2.2.2.2.2.1)
 (branch 265 (E g1.2.1.2.2.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.2.2.1))))))
 (branch 313 (branch 311 (branch 559 (E g1.2.1.2.2.2.2.2.2.2.2.1)
 (branch 151 (E g1.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 171 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 167 (E g1.2.2.1.1)
 (branch 155 (E g1.2.2.1.2.1)
 (branch 6 (E g1.2.2.1.2.2.1)
 (branch 281 (E g1.2.2.1.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.1))))))
 (branch 320 (branch 309 (E g1.2.2.1.2.2.2.2.2.1)
 (branch 4 (E g1.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.1)))
 (branch 170 (branch 151 (E g1.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 357 (branch 153 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 151 (E g1.2.2.2.1.1)
 (E g1.2.2.2.1.2.1)))))))
 (branch 249 (branch 120 (E g1.2.2.2.1.2.2.1)
 (branch 151 (E g1.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.1)))
 (branch 152 (branch 426 (E g1.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.1))
 (branch 246 (E g1.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 145 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))))))))))
 (branch 265 (branch 436 (branch 300 (branch 27 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 152 (E g1.2.2.2.2.1.1)
 (branch 154 (E g1.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.1.2.2.1))))
 (branch 59 (E g1.2.2.2.2.1.2.2.2.1)
 (branch 325 (branch 249 (branch 214 (branch 345 (E g1.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.1))
 (branch 345 (branch 251 (branch 177 (E g1.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (branch 263 (branch 359 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 425 (branch 584 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 136 (E g1.2.2.2.2.2.1.1)
 (branch 559 (E g1.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.1.2.2.1)))))
 (branch 277 (E g1.2.2.2.2.2.1.2.2.2.1)
 (branch 443 (branch 561 (E g1.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.1))))))
 (branch 260 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 124 (branch 138 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 586 (branch 311 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 662 (branch 277 (E g1.2.2.2.2.2.2.1.1)
 (branch 279 (E g1.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.1)))
 (branch 315 (branch 165 (E g1.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 277 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))))))
 (branch 173 (branch 311 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 313 (branch 1 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 4 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 159 (branch 1 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.1.1))
 (E g1.2.2.2.2.2.2.2.1.2.1)))))
 (branch 316 (E g1.2.2.2.2.2.2.2.1.2.2.1)
 (branch 244 (E g1.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 313 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.1))))))))
 (branch 11 (branch 16 (branch 263 (branch 150 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 320 (branch 88 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 152 (branch 74 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 173 (E g1.2.2.2.2.2.2.2.2.1.1)
 (branch 22 (E g1.2.2.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.1))))))
 (branch 327 (branch 561 (branch 433 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 279 (branch 435 (branch 7 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 159 (branch 315 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 177 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))))
 (branch 179 (branch 151 (branch 23 (E g1.2.2.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.1))
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.1))
 (branch 167 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 300 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))))))
 (branch 422 (branch 22 (branch 300 (branch 143 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 10 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 246 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 88 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 282 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 127 (E g1.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.1)))))
 (branch 9 (branch 300 (branch 170 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
 (branch 170 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)))
 (branch 13 (branch 579 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 320 (branch 26 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 88 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 26 (E g1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 88 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.1)))))))
 (branch 300 (branch 320 (branch 266 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
 (branch 2 (branch 0 (branch 304 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 22 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))))
 (branch 177 (branch 251 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 253 (branch 1 (E g1.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 320 (branch 242 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 4 (branch 304 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
 (branch 25 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H4

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H4 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2.H4 := by
  intro N d b bd rev tri anti isl fit gr pat av ex
  have h : Hyp d b := by
    refine ⟨bd, ?_, tri, anti, isl, fit, fun x => (gr x).trans (by decide +kernel)⟩
    intro x y hxy
    have h1 := rev x y hxy
    have h2 := bd x y hxy
    have h3 := bd y x hxy.symm
    omega
  obtain ⟨c, hc⟩ := conf h
  have n5 : ¬ Oc c [450] :=
    noc h hc av _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n6 : ¬ Oc c [570, 546] :=
    noc h hc av _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n7 : ¬ Oc c [570, 12] :=
    noc h hc av _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a1 : ∀ v ∈ X1, ∀ x, c.ix x ≠ v := orb n5 (by decide +kernel)
  have a0 : ∀ v ∈ X0, ∀ x, c.ix x ≠ v := fun v hv => absurd hv List.not_mem_nil
  have key : N < LIM := by
    by_cases n8 : Oc c [570, 14]
    · refine normP (Y := [12, 546]) root8 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n8 a1 ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨_, by decide +kernel, n7⟩
      · exact ⟨_, by decide +kernel, n6⟩
    by_cases n9 : Oc c [570]
    · refine normP (Y := [14, 12, 546]) root9 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n9 a1 ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨_, by decide +kernel, n8⟩
      · exact ⟨_, by decide +kernel, n7⟩
      · exact ⟨_, by decide +kernel, n6⟩
    exfalso
    obtain ⟨F, hF, o⟩ := oc_of h hc ex [[570, 14], [570]] (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact n8 o
    · exact n9 o
  rw [show LIM = 58 by decide +kernel] at key
  omega
