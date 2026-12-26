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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H1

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

def co0 : List (List (List ℕ) × ℕ) := [([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,128],[18,77,138,377],[47,107,137,196,286,376],[158,338,457,487,637,667],[200,260,290,429,529,589]],0x520540534564634624614514431), ([[0,30,89,90,120,209,299,389],[4,33,63,93,124,333,363,393],[6,126],[22,142],[34,183,334,633],[172,285,315,352,471,501,555,584,614,615,651,681,693,723,735],[194,224,314,464,470,488,494,500,553,583,613,644,650,668,674,680,751],[241,350,440,691],[254,284,423,523,524,554,632,662,704,722,734]],0x650530360650580870740764640674847714724732342683452412840450645684786845864543514), ([[0,30,60,90,120],[2,61],[14,73,103,134,373,403],[18,77,107,138,377,407],[20,49,79,109,349,379,409],[24,83,144,383],[26,56,85,115,146,205,235,385,415],[32,62,92,122,181,241,271,332,361,362,392,422,582,631,691,721],[50,140,169,199,229,350,440,510,570,612,649,679,690],[168,228,348,408,467,473,497,503,557,647,677,737],[192,252,331,421,581,630,702,732],[222,282,312,372,402,498,521,533,551,563,593,611,623,642,660,672,678,701,731,755]],0xa80a78a07790a909606808b0b688368038707a0a60790950843b484936939a6a96a799759479b4b244525727828424a27627959b5b255a2a12a71a677969377139b7947482321b94a14a48ab7ab69b6b265125717853922a19b0936b92ab19b3ba9847), ([[60],[268],[485]],0x210), ([[0],[153],[339],[457]],0x310120230), ([[240],[252],[456]],0x210), ([[150],[312],[456]],0x210), ([[150],[162],[456]],0x210), ([[150],[252],[456]],0x210), ([[150],[282],[456]],0x210), ([[240],[282],[456]],0x210), ([[150],[192],[456]],0x210), ([[60],[250],[268]],0x210), ([[150],[222],[456]],0x210), ([[240],[252],[731]],0x210), ([[0],[153],[429],[457]],0x310120230), ([[30,179,209,239,323,479,509,622,659],[150,210,330,390,455,461,485,521,545,551,563,569,623,641,660,689,701,731,743,749,755],[156,629],[355,445,515,575,617,654,684,695]],0x310320312301120), ([[0],[153],[248],[505]],0x310120), ([[240],[252],[563]],0x210), ([[150],[432],[491]],0x210), ([[240],[252],[281]],0x210), ([[0],[4],[170],[181],[474]],0x321301320240432), ([[0],[4],[170],[271],[474]],0x321301320240432), ([[0],[4],[151],[170],[474]],0x430420210), ([[240],[474],[497]],0x210), ([[0],[4],[170],[361],[474]],0x321301320240432), ([[30],[421],[439]],0x210), ([[30],[250],[268]],0x210), ([[150],[245],[263]],0x210), ([[240],[252],[551]],0x210), ([[0],[180],[420],[440]],0x321301), ([[0],[248],[260],[483]],0x320310), ([[240],[252],[480]],0x210), ([[240],[252],[684]],0x210), ([[0],[9,39,68,98,99,129,188,218,278,308,368,398],[14,43,73,103],[69,248,369,698],[164,277,307,344,463,493,547,576,606,607,643,673,715],[176,236,356,416,475,517,559,565,655,697,727,745],[230,320,476,500,506,619,656,674,680,686,751]],0x650630613341401420450530350543452651560564), ([[60],[317],[381],[498]],0x210231302), ([[150],[204],[256],[444]],0x210231302310), ([[0],[9],[162],[466]],0x321201), ([[0],[154],[295],[440],[458]],0x320210241), ([[0],[5],[153],[445],[447]],0x320310120240), ([[150],[155],[261],[449]],0x320210), ([[150],[256],[444],[474]],0x321301201230), ([[150],[256],[444],[498]],0x310321201230), ([[30],[155],[261],[449]],0x320210), ([[180],[258],[446],[474]],0x310120231), ([[150],[256],[355],[444]],0x321201), ([[0],[153],[259],[447]],0x310120), ([[150],[154],[254],[256],[444]],0x310140430413421), ([[0],[56],[246],[248],[436]],0x421401130), ([[0],[4],[151],[440]],0x320210), ([[60],[281],[455]],0x210), ([[150],[468],[695]],0x210), ([[240],[252],[337]],0x210), ([[240],[252],[636]],0x210), ([[240],[252],[755]],0x210), ([[0,30,89,90,120,209,299,389],[14,43,73,103],[158,338,457,487,541,601,637,649,667,709,721,739],[170,200,230,469,529,553,559,613,650,668,680,751],[172,232,471,477,501,561,567,615,682,735,753],[196,226,286,316,525,555,585],[255,285,424,584]],0x621652251542462532502651641560540652632561654), ([[150],[162],[186]],0x210), ([[150],[246],[444],[624]],0x321302), ([[150],[252],[444],[468]],0x321302210), ([[0],[80],[176],[436]],0x321301)]

def co1 : List (List (List ℕ) × ℕ) := [([[150,330,479,509,563,623,641,659,689,701,731],[263,293,342,432,592,713],[275,305,461,491,545,574,604,653,671,725,743]],0x210), ([[150],[258],[446],[474]],0x320210231130), ([[210],[244],[432],[491]],0x320210231), ([[0],[5],[158],[462]],0x321201), ([[240],[438],[636]],0x210), ([[240],[281],[438]],0x210), ([[240],[438],[551]],0x210), ([[150],[468],[725]],0x210), ([[150],[162],[738]],0x210), ([[150],[384],[604]],0x210), ([[0],[11],[166],[428]],0x320312), ([[0],[3],[150],[158]],0x310120), ([[60],[268],[509]],0x210), ([[360],[456],[612]],0x210), ([[150],[618],[695]],0x210), ([[0],[9],[175],[241]],0x320210), ([[0],[360],[461],[628]],0x320210), ([[150],[354],[474]],0x210), ([[150],[474],[695]],0x210), ([[150],[162],[648]],0x210), ([[150],[162],[720]],0x210), ([[150],[162],[540]],0x210), ([[60],[156],[610]],0x210), ([[150],[256],[444],[533]],0x320210231), ([[150],[256],[444],[654]],0x310321201230), ([[150],[256],[444],[672]],0x320210231), ([[60],[324],[428],[690]],0x320210), ([[0],[8],[600],[628]],0x310120), ([[150],[371],[467]],0x210), ([[0],[151],[158],[306],[322]],0x431401120), ([[0,89,120,389],[150,180,210,330,360,390,479,521,539,551,563,569,611,623,630,659,678,701,719,731,749,755],[240,349,439,690],[241,350,380,410,440,511,571,691],[252,282,331,421,581,702,732],[324,450,480,660]],0x310321352513150140351421452251542), ([[150],[312],[540]],0x210), ([[240],[252],[666]],0x210), ([[0],[246],[258],[539]],0x320310120230), ([[150],[162],[636]],0x210), ([[150],[241],[325],[439]],0x321302210130), ([[0],[153],[289],[447]],0x310120), ([[150],[186],[491]],0x210), ([[150],[211],[252]],0x210), ([[240],[251],[362],[487]],0x321201130), ([[60],[259],[381],[506]],0x320310), ([[240],[362],[371],[487]],0x321302), ([[240],[281],[362],[487]],0x321201130), ([[0],[33],[164],[252],[440],[442]],0x531521502510301140), ([[150],[155],[261],[579]],0x320210), ([[30],[155],[261],[579]],0x320210), ([[150],[204],[256],[574]],0x210231302310), ([[150],[256],[533],[574]],0x321301320), ([[150],[256],[402],[574]],0x321301320), ([[150],[256],[355],[574]],0x321201), ([[150],[256],[445],[574]],0x321201), ([[0],[153],[259],[577]],0x310120), ([[150],[184],[256],[574]],0x321302310), ([[30],[175],[251],[599]],0x321302301), ([[0],[5],[246],[248],[270]],0x431301140421), ([[0,30,89,90,120,209,299,389],[36,155,156,185,215,329,455,485,628,665],[60,180,269,270,360,599,719],[77,107,256,286,377,407,706,736],[178,208,238,322,478,508,621,658,688],[197,257,287,336,426,526,586,635,707,737],[348,408,438,539,569,598,647,749]],0x432462634423362352302412463453251653513561625), ([[450],[606],[649]],0x210), ([[450],[606],[721]],0x210), ([[0],[248],[290],[483]],0x320310), ([[240],[288],[299]],0x210)]

def co2 : List (List (List ℕ) × ℕ) := [([[0],[64],[248],[483]],0x320310), ([[0],[153],[172],[246],[278],[402]],0x531521231302310352542514501301140), ([[240],[251],[350],[468]],0x210130321), ([[150],[204],[434],[444]],0x321302), ([[240],[337],[481]],0x210), ([[240],[481],[636]],0x210), ([[240],[481],[684]],0x210), ([[0],[176],[424],[450],[487]],0x321241402430341), ([[360],[456],[582]],0x210), ([[150],[377],[386],[454]],0x210230312), ([[150],[288],[428],[454],[725]],0x431321342402210), ([[0],[152],[164],[468],[602]],0x432302210140420412), ([[0],[49],[314],[495],[618]],0x432302240412), ([[0],[5],[248],[454],[505]],0x410120421231302), ([[150],[164],[275],[468]],0x210231), ([[150],[164],[245],[468]],0x210231), ([[0],[153],[457],[511]],0x310120), ([[150],[281],[538]],0x210), ([[150],[434],[444],[474]],0x321201), ([[150],[312],[653]],0x210), ([[150],[312],[636]],0x210), ([[0],[246],[258],[598]],0x210130321), ([[150],[162],[440],[700]],0x321201230), ([[150],[624],[738]],0x210), ([[150],[624],[648]],0x210), ([[150],[624],[636]],0x210), ([[150],[624],[666]],0x210), ([[0],[158],[440],[450]],0x320310), ([[0],[56],[246],[248],[300],[322]],0x540514521520501210130), ([[0],[33],[156],[178],[440],[442]],0x432352512201140), ([[150],[204],[671]],0x210), ([[150],[204],[497]],0x210), ([[150],[252],[306],[604]],0x321301), ([[150],[252],[666]],0x210), ([[150],[252],[281]],0x210), ([[150],[252],[540]],0x210), ([[150],[252],[738]],0x210), ([[150],[252],[648]],0x210), ([[150],[252],[349]],0x210), ([[150],[256],[474],[574]],0x321201301320), ([[150],[256],[498],[574]],0x210231301320), ([[150],[256],[312],[574]],0x210231301320), ([[150],[256],[574],[654]],0x310321201230), ([[150],[256],[574],[672]],0x321201230), ([[150],[222],[256],[574]],0x321302310), ([[0],[56],[246],[248],[596]],0x420410421130), ([[0],[5],[164],[246],[270]],0x410120241431), ([[0],[176],[259],[436]],0x321302), ([[0],[241],[421],[479]],0x321301), ([[150],[575],[604]],0x210), ([[240],[337],[498]],0x210), ([[0],[187],[440],[450]],0x320310), ([[0],[38],[440],[450]],0x320310), ([[180],[342],[420],[440]],0x321301320), ([[240],[288],[749]],0x210), ([[240],[288],[551]],0x210), ([[0],[175],[241],[429]],0x310120), ([[0],[153],[259],[457]],0x310120), ([[0],[260],[289],[487]],0x320210), ([[0],[159],[428],[476]],0x320312)]

def co3 : List (List (List ℕ) × ℕ) := [([[0],[176],[424],[450],[721]],0x321241402430341), ([[150],[246],[454],[491]],0x320210130), ([[360],[456],[593]],0x210), ([[0],[33],[314],[602]],0x321302310), ([[0],[246],[356],[387],[495]],0x310140430320312), ([[0],[181],[272],[442],[468]],0x310320240432403410120), ([[150],[454],[618],[725]],0x310120230), ([[150],[454],[491],[618]],0x310120320), ([[0],[164],[212],[468],[602]],0x431301120240410421), ([[0],[164],[468],[541],[602]],0x421201431130340), ([[0],[164],[451],[468],[602]],0x431301140421), ([[0],[33],[164],[602]],0x321302310), ([[0],[9],[19],[312]],0x321301), ([[180],[461],[617]],0x210), ([[450],[509],[587]],0x210), ([[0],[7],[65],[485]],0x321301), ([[0],[7],[259],[436]],0x321302), ([[150],[342],[444],[474]],0x320210), ([[150],[245],[342],[474]],0x310120), ([[150],[246],[256],[396]],0x321201), ([[0],[175],[241],[439]],0x321201230), ([[150],[246],[444],[702]],0x321302), ([[150],[246],[305],[444]],0x310120), ([[150],[162],[246],[444],[454]],0x432412402430310), ([[150],[246],[444],[491]],0x210130), ([[150],[192],[246],[444],[454]],0x432412402430310321), ([[30],[167],[263],[431],[471]],0x432412402431301320), ([[150],[222],[246],[444],[454]],0x432412402430310321), ([[150],[246],[444],[598]],0x321301), ([[150],[246],[444],[647]],0x321301120), ([[150],[246],[444],[467]],0x210130), ([[150],[246],[377],[444],[454]],0x321201130240430320312), ([[150],[197],[246],[444],[454]],0x321201230140430310321), ([[0],[5],[247],[445]],0x320210130320), ([[0],[248],[454],[719]],0x210231301), ([[0],[248],[454],[749]],0x210231301), ([[0],[156],[172],[260],[483]],0x421401120240430), ([[150],[191],[538]],0x210), ([[150],[371],[538]],0x210), ([[0],[249],[261],[267]],0x320210130), ([[0],[155],[421],[439]],0x321201130320), ([[0],[164],[430],[448],[468],[525]],0x540514401150521231430534413523), ([[0],[164],[394],[430],[448],[468]],0x520512501120231341540542514432), ([[0],[55],[240],[258],[314],[495]],0x541501140431423520542), ([[240],[246],[258],[467]],0x210130320), ([[240],[246],[258],[521]],0x321302), ([[240],[246],[258],[647]],0x321301120320), ([[240],[246],[258],[598]],0x321301320), ([[150],[349],[624]],0x210), ([[0],[153],[175],[429],[447]],0x410120230), ([[150],[204],[532]],0x210), ([[0],[206],[248],[370],[436],[495]],0x321301320210150140352), ([[0],[248],[296],[370],[436],[495]],0x321302310120250240540351), ([[0],[164],[212],[252],[306],[440],[442]],0x651645614621632302250), ([[150],[162],[250],[304],[438],[440]],0x541534513501520), ([[240],[362],[428],[517]],0x310120230), ([[150],[191],[268],[444],[454]],0x432312302340410), ([[150],[162],[268],[428],[444],[454]],0x542412231351543403410), ([[60],[169],[257],[433],[473]],0x432312302341401420), ([[150],[154],[254],[256],[574]],0x310140430413421)]

def co4 : List (List (List ℕ) × ℕ) := [([[0],[33],[164],[440],[442],[702]],0x541501530421452201130), ([[150],[262],[359]],0x210), ([[240],[250],[330],[480]],0x320210), ([[240],[250],[330],[515]],0x320210), ([[240],[250],[330],[684]],0x320210), ([[0],[243],[248],[483]],0x320310), ([[0],[248],[381],[483]],0x320310), ([[0],[81],[248],[483]],0x320310), ([[0],[180],[384],[440]],0x321301201130), ([[0],[164],[196],[350],[442],[468],[704]],0x520512231352542504460610261), ([[0],[164],[196],[306],[333],[350],[442]],0x630623652352512640502540410241), ([[60],[257],[289],[381],[492],[506]],0x430413321201302250530), ([[240],[272],[364],[373],[489],[505]],0x532502210130231341423), ([[150],[364],[428],[468],[594]],0x410120231341), ([[150],[364],[373],[428],[468]],0x210130341421), ([[60],[167],[381],[445],[455]],0x210231342402), ([[0],[153],[289],[457]],0x310120), ([[0],[164],[196],[306],[350],[353],[442]],0x531563361623342452564504560520652), ([[180],[509],[707]],0x210), ([[150],[445],[454],[491]],0x320210130), ([[150],[384],[491]],0x210), ([[60],[311],[455]],0x210), ([[150],[468],[491]],0x210), ([[150],[204],[491]],0x210), ([[150],[445],[540]],0x210), ([[150],[445],[738]],0x210), ([[360],[456],[713]],0x210), ([[360],[456],[533]],0x210), ([[360],[456],[743]],0x210), ([[360],[456],[509]],0x210), ([[0],[155],[248],[378]],0x321201), ([[150],[377],[386],[604]],0x210230312), ([[0],[159],[164],[370],[468],[618]],0x320240210412231352513), ([[60],[317],[381],[605]],0x210231302), ([[0,89,120,389],[31,121,150,180,210,330,360,390],[50,140,350,440],[151,324,331,450,480,623,630,660],[158,301,338,457,487,600,637,667],[240,690]],0x321201251541431524130), ([[0],[155],[321],[502]],0x320210), ([[150],[263],[305]],0x210), ([[150],[252],[636]],0x210), ([[150],[281],[438]],0x210), ([[150],[349],[438]],0x210), ([[0],[9],[175],[691]],0x320210), ([[0],[4],[154],[170],[188],[448],[474]],0x654614631534513521542421402), ([[0],[4],[154],[170],[448],[474],[517]],0x654615531634413421462621602), ([[0],[155],[443],[461]],0x320210312), ([[150,330,479,509,623,659,689,701,731],[263,293,342,402,432,533,592,713,743],[461,467,473,491,497,545,551,557,563,641,653,671,725,755]],0x210), ([[0],[3],[158],[330],[462]],0x431301120), ([[0,30,89,90,120,209,299],[119,239,268,298,329,389,419,538,568,628,718,748],[156,455,569,629],[174,234,473,563,755],[198,228,288,318,468,474,492,498,504,527,557,558,587,617,636,648,654,666,672,678,684,726,738],[269,438,598]],0x431421201250451534523), ([[0],[249],[360],[485]],0x310120231), ([[150],[246],[454],[725]],0x320210130), ([[0],[153],[249],[447]],0x321201130230), ([[0],[88],[154],[424],[440],[458],[509]],0x542534413412461401601), ([[0],[154],[388],[424],[440],[458],[509]],0x640624432352512402), ([[0],[154],[208],[424],[440],[458],[509]],0x541534413421462604402), ([[0],[7],[166],[259]],0x321302), ([[0],[8],[164],[245],[468]],0x310320342), ([[0],[5],[169],[423],[435],[447]],0x310320210241432150541), ([[30,179,209,239,330,659],[173],[203,233,293,323,383,413,509,514,544,562,574,592,604,622,641,653,671,683,689,743,754],[262,292,341,401,431,532,591,640,712,742],[454,460,466,472,478,484,490,496,502,508,550,556,568,634,646,652,658,664,670,676,682,688,724,730,736,748,753]],0x432412402210312410), ([[60],[156],[268]],0x210), ([[150],[162],[371]],0x210), ([[150],[409],[624]],0x210)]

def co5 : List (List (List ℕ) × ℕ) := [([[30],[155],[291],[449]],0x320210), ([[150],[204],[286],[444]],0x210231302310), ([[150],[286],[444],[533]],0x320210231), ([[150],[155],[291],[449]],0x320210), ([[150],[286],[444],[474]],0x321301201230), ([[150],[286],[444],[498]],0x310321201230), ([[180],[268],[366],[485]],0x321201230130), ([[180],[485],[617]],0x210), ([[240],[242],[260],[447]],0x321302), ([[150],[204],[252],[444]],0x320310), ([[180],[420],[432],[440]],0x320310312), ([[0],[159],[175],[421],[423],[479]],0x541504430521), ([[150],[252],[262],[402]],0x321302210), ([[0],[57],[248],[370],[436],[495]],0x510120230310140352), ([[0],[32],[252],[378],[440],[468]],0x430410150520310120453), ([[240],[362],[428],[638]],0x310320210130), ([[240],[362],[428],[686]],0x310120230), ([[210],[244],[246],[258],[434],[493]],0x543403410150531301320), ([[0],[206],[248],[260],[436]],0x310120230310140), ([[150],[214],[254],[256],[268],[322],[444]],0x630610613621251532342412), ([[150],[162],[250],[426],[438],[440]],0x541534513501520), ([[0],[57],[248],[260],[436]],0x320210130310140), ([[0],[32],[252],[428],[440],[468]],0x430410310150520120), ([[150],[268],[322],[371],[444]],0x431421401201420230), ([[150],[154],[166],[254],[574]],0x210140420412431), ([[0],[3],[150],[306],[322],[426]],0x541531543413301120), ([[150],[252],[468],[574]],0x321302310), ([[150],[214],[254],[256],[322],[574]],0x531503510521241452), ([[150],[305],[371]],0x210), ([[30],[153],[175],[259],[325],[439]],0x320350520240410150521201130320), ([[150],[262],[286],[513]],0x321201130), ([[30],[154],[250],[304],[326],[430]],0x510140420450530520), ([[150],[262],[286],[453]],0x320310120231), ([[150],[262],[286],[543]],0x321201130), ([[0],[82],[154],[176],[258],[260],[282]],0x542502210140514431361150), ([[0],[31],[154],[176],[260],[440]],0x431421201150), ([[0],[258],[282],[539]],0x210130), ([[0],[58],[248],[302],[324],[428]],0x531541401120), ([[0],[55],[176],[258],[260]],0x320310120240210231), ([[0],[258],[282],[479]],0x210130), ([[0],[258],[282],[569]],0x210130), ([[0],[12],[176],[187],[260],[282]],0x531521231341403), ([[0],[12],[55],[260],[314],[358]],0x532542402230312), ([[0],[12],[46],[176],[282],[440]],0x432452534523312251502), ([[150],[161],[256],[402]],0x310120231), ([[0],[164],[260],[360],[424],[440],[468]],0x643403410614431453564624), ([[0],[164],[180],[260],[424],[440],[468]],0x643654524412402250), ([[0],[164],[306],[331],[358],[424],[442]],0x642632653503340423412513), ([[0],[151],[306],[424],[440],[442]],0x541524512531301140), ([[0],[31],[164],[260],[424],[440],[468]],0x421451564634401150), ([[0],[153],[249],[347],[443],[457]],0x531321201240410501150), ([[240],[254],[276],[434],[491],[501]],0x530510140420421), ([[0],[246],[248],[264],[270],[495],[598]],0x632602230352513613312261641), ([[0],[246],[248],[264],[270],[495],[628]],0x632602230352513310613160641604), ([[0],[155],[246],[248],[264],[270],[495]],0x642634403423312251310150531301), ([[0],[3],[175],[249],[267],[273],[498]],0x210251532312361603640634302340), ([[0],[599],[628]],0x210), ([[0],[4],[16],[252],[318],[432],[499],[537]],0x764714761726706756635), ([[0],[4],[16],[252],[318],[432],[499],[717]],0x741764761756726706635), ([[0],[4],[16],[252],[318],[432],[499],[597]],0x764714761706756726635)]

def co6 : List (List (List ℕ) × ℕ) := [([[150],[454],[491],[696]],0x310120320), ([[0],[151],[158],[306],[442]],0x431401403310120), ([[150],[419],[604]],0x210), ([[0],[158],[303],[372]],0x321201302), ([[30],[341],[439],[449]],0x321201230), ([[240],[250],[288],[521]],0x321301201), ([[150],[240],[260],[268],[278],[297]],0x420450510521542534), ([[150],[240],[260],[268],[278],[327]],0x410450510521532421), ([[0],[153],[241],[289],[325]],0x410130420), ([[60],[154],[242],[250],[252],[290]],0x531523302310150240), ([[150],[356],[428],[434],[436],[444],[454]],0x541531561641624524621652532503), ([[150],[155],[439],[449]],0x321302), ([[150],[434],[444],[498]],0x321201), ([[30],[154],[242],[250],[252],[290]],0x531523302240), ([[150],[205],[246],[248],[268],[286]],0x520542412431451521), ([[0],[241],[255],[263],[265],[273]],0x531301350523312251501540410), ([[150],[246],[248],[268],[286],[343]],0x431351523542514401), ([[30],[167],[255],[263],[265],[273]],0x320240450530513), ([[30],[325],[339],[431],[437],[439],[447]],0x530513501560640625512), ([[150],[154],[432],[438],[440],[448],[458]],0x640650530540624524620652532513), ([[150],[235],[246],[248],[268],[286]],0x321341451421352543512501), ([[150],[246],[248],[268],[286],[642]],0x541524532513341401), ([[150],[192],[246],[248],[268],[286]],0x421431351521502), ([[0],[155],[177],[243],[265],[319]],0x541401501530523340420302), ([[150],[158],[248],[254],[286],[322],[475]],0x410461634624652635513361), ([[150],[158],[248],[254],[286],[322],[499]],0x643614401624652635513361), ([[0],[167],[175],[241],[265],[273]],0x420450520512230), ([[240],[288],[350],[428]],0x321201), ([[0],[153],[172],[246],[278],[342]],0x541524532302513421251531310501301140), ([[0],[48],[196],[328],[350],[468]],0x531523542521502321), ([[0],[41],[150],[278],[402],[495]],0x421251542534531341453504514), ([[0],[150],[172],[246],[278],[305],[402]],0x410431450453514421150530561), ([[0],[150],[172],[246],[275],[278],[402]],0x543514521504460430), ([[0],[196],[205],[350],[378],[468]],0x431421423412231351521451501520230352), ([[0],[196],[265],[350],[378],[442],[468]],0x431421461301320362612601210231361651605520), ([[0],[196],[295],[350],[378],[442],[468]],0x431421461601301320210231361651605520362), ([[0],[33],[156],[260],[384],[495]],0x421201401140430453514), ([[0],[156],[260],[333],[384],[495]],0x431403301340420452534), ([[0],[3],[156],[260],[292],[384],[495]],0x652615635503510512120241), ([[150],[444],[468],[624]],0x321201130), ([[0],[164],[196],[350],[375],[442],[468]],0x654614651625642634403420), ([[0],[164],[196],[306],[350],[442],[524]],0x610650530523342412251562261), ([[0],[164],[196],[306],[350],[393],[442]],0x630623642342412650402450510251), ([[0],[11],[246],[487],[495]],0x321241402230), ([[0],[248],[264],[476],[483],[505]],0x432412251531402410), ([[0],[12],[208],[424],[440],[458]],0x432412402413351), ([[0],[12],[246],[260],[342],[487],[495]],0x520260642604614631), ([[0],[12],[246],[260],[487],[495],[731]],0x650625502240615531), ([[0],[12],[246],[260],[487],[495],[641]],0x420250562605615531), ([[0],[12],[176],[424],[440],[458],[537]],0x642612641634604413351), ([[0],[12],[176],[424],[440],[450],[458],[597]],0x721752751735513361705540), ([[0],[12],[176],[424],[440],[458],[717]],0x642612641634604653), ([[0],[12],[176],[424],[440],[450],[458],[676]],0x721752751735513361705540), ([[0],[12],[176],[424],[440],[450],[458],[646]],0x721752751735513361705540), ([[0],[12],[246],[260],[487],[495],[716]],0x420250562512531), ([[0],[12],[246],[260],[487],[495],[656]],0x652502240512531), ([[0],[12],[246],[260],[487],[495],[746]],0x652502240512531), ([[0],[12],[246],[260],[487],[495],[686]],0x652502240512531), ([[0],[12],[246],[260],[482],[487],[495]],0x642602250612631), ([[0],[12],[246],[260],[387],[487],[495]],0x642602250612631)]

def co7 : List (List (List ℕ) × ℕ) := [([[0],[12],[246],[260],[357],[487],[495]],0x642602250612631), ([[0],[12],[193],[424],[440],[450],[458]],0x532513361503540), ([[0],[7],[18],[160],[248],[264],[505]],0x510540410461624130361653513541524562140), ([[0],[12],[246],[260],[266],[487],[495]],0x642602250612631), ([[0],[12],[206],[246],[260],[487],[495]],0x632603350613641), ([[0],[12],[246],[260],[296],[487],[495]],0x642602250612631), ([[0],[12],[224],[424],[440],[450],[458]],0x532513361503540), ([[0],[12],[164],[424],[440],[450],[458]],0x532513361503540), ([[0],[12],[87],[246],[260],[487],[495]],0x632603350613641), ([[0],[12],[57],[246],[260],[487],[495]],0x632603350613641), ([[0],[12],[44],[424],[440],[450],[458]],0x532513361503540), ([[0],[12],[77],[172],[246],[260],[487]],0x421451521231201351542504460), ([[0],[12],[172],[246],[260],[425],[487]],0x641651521501654635605241534403360), ([[0],[12],[86],[246],[260],[487],[495]],0x321201261361603350641), ([[0],[12],[45],[424],[440],[450],[458]],0x520210230350513361540), ([[0],[12],[33],[260],[487],[495]],0x520512531240), ([[150],[371],[491]],0x210), ([[60],[156],[497]],0x210), ([[150],[491],[575]],0x210), ([[150],[276],[491]],0x210), ([[150],[263],[491]],0x210), ([[150],[491],[599]],0x210), ([[150],[491],[738]],0x210), ([[150],[491],[648]],0x210), ([[150],[474],[491]],0x210), ([[150],[491],[558]],0x210), ([[150],[491],[498]],0x210), ([[150],[389],[491]],0x210), ([[150],[491],[636]],0x210), ([[150],[491],[654]],0x210), ([[150],[491],[726]],0x210), ([[0],[153],[164],[505]],0x310120231), ([[0],[364],[460],[468],[725]],0x410130341421), ([[0],[364],[460],[468],[695]],0x410420210130321342), ([[0],[364],[460],[468],[545]],0x410130341421), ([[0],[364],[460],[468],[515]],0x410130341421), ([[0],[164],[275],[364],[460],[468]],0x532503513341340410421251), ([[0],[164],[245],[364],[460],[468]],0x532503513341421340420210251), ([[0],[267],[384],[495],[503]],0x321201230342413), ([[0],[246],[297],[384],[495],[503]],0x210140420250530340453524), ([[0],[151],[364],[442],[460],[468]],0x310350510140420250542514), ([[0],[3],[164],[364],[460],[468]],0x320352350543514), ([[150],[384],[467]],0x210), ([[0],[164],[180],[281],[370],[468]],0x410120241451534523), ([[0],[164],[180],[251],[370],[468]],0x310120241451534351523), ([[0],[180],[442],[468],[515]],0x420230340410), ([[0],[180],[414],[442],[468]],0x320340410420210), ([[0],[164],[180],[271],[370],[468]],0x431451534403320), ([[0],[57],[314],[378],[418],[495]],0x320240432352513), ([[0],[32],[164],[180],[370],[468]],0x420230342452514), ([[30],[251],[317],[381],[498]],0x431321342403), ([[30],[162],[368],[438],[466]],0x432312241402), ([[180],[252],[420],[440]],0x321301320), ([[30],[331],[629]],0x210), ([[0],[164],[370],[429],[468],[618]],0x421201231140430413431351), ([[0],[164],[339],[370],[468],[618]],0x310140120421231351523), ([[0],[166],[418],[620]],0x320310), ([[0],[175],[381],[421],[479]],0x432312241402430), ([[60],[151],[455],[672]],0x321201), ([[0],[164],[289],[292],[442],[468],[602]],0x541504410431321342452564625605520)]

def co8 : List (List (List ℕ) × ℕ) := [([[0],[5],[11],[175],[479],[613]],0x432452514401453504130350), ([[0],[6],[159],[314],[495],[618]],0x543403350523512231), ([[0],[541],[602],[618]],0x310120), ([[30],[331],[439]],0x210), ([[30],[250],[298]],0x210), ([[150],[432],[725]],0x210), ([[150],[275],[432]],0x210), ([[0],[158],[164],[278],[373],[432],[442]],0x530563513541504430413421), ([[0],[158],[245],[278],[432],[442],[468]],0x320340423312412201260640240431453), ([[0],[151],[158],[432],[468]],0x430410120), ([[0],[9],[175],[421],[423]],0x430420210), ([[450],[509],[527]],0x210), ([[0],[4],[9],[134],[312],[493]],0x531321342402), ([[0],[9],[162],[175],[479]],0x431421201), ([[0],[153],[166],[470],[709]],0x320310140), ([[0],[4],[10],[211],[244],[312],[493]],0x632352562642604430503310361614651), ([[0],[4],[10],[234],[244],[312],[493]],0x652532362613301120261642634614651), ([[0],[6],[164],[176],[424],[450]],0x530320250512201150540524514531), ([[0],[4],[10],[151],[244],[312],[493]],0x632352562642604430654605603650630310), ([[0],[4],[39],[154],[170],[448],[474]],0x652612641542504530523412231302), ([[150],[432],[467]],0x210), ([[150],[204],[467]],0x210), ([[0],[8],[174],[242],[422],[478],[581]],0x632352563645615605643601), ([[0],[8],[174],[422],[478],[521]],0x543523342412514421451512501), ([[0],[3],[154],[156],[460]],0x310340413410130341421), ([[0],[249],[360],[509]],0x310120321231320), ([[150],[161],[449],[467]],0x321302), ([[0],[151],[439],[457]],0x320210312), ([[30],[263],[311],[490]],0x310321), ([[60],[246],[324],[503]],0x210130321), ([[150],[384],[438],[456]],0x210231302), ([[150],[438],[456],[713]],0x321201), ([[150],[342],[438],[456]],0x321301302), ([[30],[155],[443],[461]],0x320210312), ([[150],[204],[438],[456]],0x210231302), ([[150],[438],[456],[533]],0x321201), ([[150],[402],[438],[456]],0x321302), ([[60],[156],[444],[462]],0x210230312), ([[150],[263],[438],[456]],0x210231302), ([[150],[432],[438],[456]],0x310321201302), ([[0],[31],[252],[301]],0x320310), ([[150],[162],[276],[708]],0x321301), ([[0],[153],[369],[457]],0x321301201130), ([[0],[153],[355],[437],[457]],0x321201140), ([[60],[509],[610]],0x210), ([[0],[38],[440],[458],[624]],0x431403420), ([[0],[248],[351],[505],[626]],0x432403410), ([[0],[51],[248],[505],[626]],0x431403420), ([[0],[248],[290],[505],[626]],0x432403410), ([[0],[200],[248],[505],[626]],0x431403420), ([[0],[248],[505],[626],[740]],0x310320342), ([[0],[248],[505],[626],[650]],0x310320342), ([[0],[248],[505],[626],[668]],0x310320342), ([[0],[63],[440],[624]],0x320310120), ([[0],[248],[423],[505],[626]],0x432403410), ([[240],[438],[456],[622]],0x320312301), ([[0],[7],[248],[505],[626]],0x321341403420), ([[0],[187],[440],[458],[624]],0x431403420), ([[0],[33],[303],[447]],0x320210), ([[0],[2],[7],[10],[160],[308],[478]],0x420210160621231352412)]

def co9 : List (List (List ℕ) × ℕ) := [([[0],[156],[172],[320],[483]],0x421401120240430), ([[0],[156],[442],[460],[747]],0x210140421431231342), ([[0],[8],[164],[468],[695]],0x430420410432), ([[60],[268],[323],[504]],0x321301201), ([[30],[156],[421],[460]],0x321302201), ([[150],[203],[445],[454]],0x321201230310), ([[150],[445],[454],[532]],0x321301120230), ([[150],[445],[454],[653]],0x320210130), ([[150],[445],[454],[725]],0x320210130), ([[150],[445],[454],[671]],0x320210130), ([[0],[155],[439],[478]],0x320210130), ([[0],[7],[259],[346]],0x321302), ([[150],[364],[428],[434],[444],[446],[454]],0x650645504510130625534642432403), ([[150],[245],[364],[428],[434],[446],[454]],0x650615541501520240635613341401), ([[150],[364],[428],[434],[446],[454],[574]],0x643654614601130524562632603), ([[150],[275],[364],[428],[434],[446],[454]],0x420210251531361341401), ([[60],[151],[249],[255],[267],[323],[379]],0x621602240410241451431450301320650564625250), ([[150],[364],[428],[434],[446],[604]],0x410450534524130532503), ([[150],[249],[261],[267],[305],[361]],0x310120140451524320240), ([[150],[161],[364],[428],[434],[446],[454]],0x631653615541501540520240321362643604), ([[150],[248],[254],[266],[322],[378],[389]],0x631603320653645514260612641), ([[150],[364],[428],[434],[446],[712]],0x410450534524513501130532503), ([[150],[248],[254],[266],[281],[322],[378]],0x431403350320240463462652654563615), ([[30],[156],[370],[422],[434],[440],[460]],0x630350520562635643604410310260210321251613601), ([[150],[203],[364],[428],[434],[446],[454]],0x631351541521261201), ([[150],[364],[428],[434],[446],[454],[532]],0x642634613651601604410130), ([[150],[364],[401],[428],[434],[446],[454]],0x632603620250542532512261201350540510140312361643604), ([[150],[354],[364],[428],[434],[446],[454]],0x651541521241462654635613301261201605610), ([[150],[364],[428],[446],[454],[695]],0x510531543341423452502403450), ([[150],[364],[428],[434],[446],[454],[653]],0x642634613652651601604410130), ([[150],[364],[428],[446],[454],[725]],0x541531501523542), ([[150],[364],[428],[434],[446],[454],[671]],0x642634613651601604410130), ([[150],[364],[428],[446],[454],[491]],0x541531501523503), ([[150],[221],[364],[428],[434],[446],[454]],0x653615541421613261201501540520240321362643604), ([[150],[364],[426],[428],[434],[446]],0x421231452352502540510301140), ([[0],[3],[240],[246],[258],[370]],0x321352542534513301120), ([[150],[364],[428],[434],[446],[454],[497]],0x610641451564635634643624604410130503), ([[150],[364],[428],[434],[446],[454],[467]],0x610641451564635643624604410130503), ([[0],[172],[177],[240],[258],[370]],0x410120130431321352), ([[150],[287],[364],[434],[454]],0x430413321), ([[150],[257],[364],[428],[434],[446]],0x541421231351501540520302240), ([[0],[172],[237],[240],[246],[258],[370]],0x421462604610401150130531321362), ([[150],[197],[364],[434],[454]],0x321341403), ([[0],[151],[306],[378],[430],[442],[448]],0x521531503320502240260462612631), ([[150],[162],[376],[428],[440],[446],[466]],0x320210362603650530340310321251615), ([[30],[243],[261],[317],[373],[498]],0x430423302210410150531), ([[60],[162],[376],[428],[440],[446]],0x530520240430310351321412251), ([[30],[162],[376],[428],[446],[466]],0x210231301340240450514), ([[0],[161],[375],[427],[439],[445]],0x530520240430310351321412251), ([[150],[432],[444],[474]],0x320210), ([[0],[80],[246],[254],[258],[304],[495]],0x320310160620631351561541362642614), ([[150],[254],[262],[312],[441],[503]],0x543514524532302240412201140421), ([[150],[254],[262],[266],[312],[451],[503]],0x540520240452564625542615531), ([[150],[254],[262],[312],[503],[631]],0x421451534523432302250524532), ([[150],[262],[312],[361]],0x321201130321), ([[150],[262],[312],[582]],0x310120231321), ([[0],[164],[174],[306],[430],[434],[442],[622]],0x741721701751765635725623672706640764), ([[150],[254],[262],[312],[733]],0x420210140420432412), ([[150],[262],[283],[312]],0x210130321231), ([[0],[174],[303],[430],[434],[442],[468]],0x650620632643413321261652635623602250530)]

def co10 : List (List (List ℕ) × ℕ) := [([[0],[48],[152],[164],[430],[442],[468]],0x542412231361621251561605540), ([[0],[152],[164],[287],[306],[430],[442]],0x640634613351561521321650), ([[0],[41],[246],[258],[314],[326],[495]],0x543523513521261602230), ([[0],[152],[164],[348],[430],[442],[468]],0x541431321362351563605540), ([[0],[152],[164],[306],[430],[442],[647]],0x641651635503621632451540), ([[0],[152],[164],[408],[430],[442],[468]],0x541421431351563605540), ([[0],[152],[164],[306],[430],[442],[737]],0x530563615641451421621540), ([[0],[152],[164],[175],[306],[430],[442]],0x640624612631603650), ([[0],[13],[152],[164],[306],[430],[442]],0x430360623612413321251562231), ([[0],[80],[258],[314],[326],[495]],0x543524532302350513510531341421512), ([[0],[9],[151],[267],[305],[323]],0x320352342513521201240452502540430), ([[0],[152],[164],[235],[306],[430],[442]],0x640624612631603650), ([[0],[152],[164],[265],[306],[442]],0x540520524512531), ([[0],[86],[152],[164],[306],[442]],0x430320250453530523512), ([[0],[73],[152],[164],[306],[442]],0x540530534523512), ([[0],[152],[164],[430],[442],[468],[525]],0x540560625502260612641645631430634), ([[0],[152],[164],[306],[425],[430],[442],[468]],0x421472702210140431473704760160764716706650), ([[0],[152],[164],[430],[442],[468],[664]],0x650625620612641631341645634), ([[0],[152],[164],[306],[335],[430],[442],[468]],0x740724420412431473764704451561760716706650), ([[0],[152],[164],[252],[306],[442]],0x540520524512531), ([[0],[152],[164],[430],[442],[484]],0x520512531341), ([[0],[152],[155],[164],[306],[430],[442]],0x651521241231302), ([[0],[152],[164],[394],[430],[442],[468]],0x630623312602210130351341650150653540), ([[0],[84],[246],[314],[326],[495]],0x532502510541531503310341421), ([[0],[152],[164],[306],[421],[442]],0x530520523512541), ([[0],[152],[164],[214],[430],[442],[468]],0x630623320312351341451653), ([[0],[35],[152],[164],[430],[442],[468]],0x621631321601130320210241452250251540), ([[150],[162],[359],[440]],0x320310321302), ([[0],[55],[246],[258],[314],[326],[495]],0x620610641140451531230), ([[0],[5],[152],[164],[468]],0x431401130321), ([[0],[152],[303],[430],[442],[468]],0x542512502510140451534523502240430), ([[0],[152],[164],[213],[442],[468]],0x510530513543514501140421130320432312), ([[0],[152],[164],[197],[306],[430],[442]],0x642612631351321643604561650), ([[240],[252],[545],[610]],0x321201), ([[240],[252],[515],[610]],0x321201), ([[0],[258],[616],[749]],0x321301), ([[0],[159],[289],[421],[423],[479]],0x521541542504430), ([[0],[56],[172],[246],[248],[300],[350]],0x321201362260652612615521542231201601630310140), ([[0],[33],[178],[278],[306],[440],[442]],0x641634423413312241452461401631301150), ([[0],[175],[281],[421],[423],[439]],0x421452504430), ([[0],[5],[164],[270],[306],[428]],0x320210310150541321), ([[0],[164],[176],[408],[428],[440],[442]],0x543523503312361540430463623352350614542421), ([[0],[79],[190],[248],[260]],0x432302340420432312230), ([[150],[158],[371],[410],[430],[442]],0x543523503310120251340420452), ([[150],[158],[410],[430],[442],[700]],0x542432412401450534), ([[150],[158],[359],[410],[430],[442]],0x543523503310150520542), ([[0],[57],[178],[408],[428],[440],[442]],0x650630610623612631301150540430350645541431634463614613451), ([[0],[164],[236],[408],[428],[440],[442]],0x321352503540430361463623352543350614421452542), ([[0],[49],[190],[248],[260],[314],[322],[495]],0x421402430310160120230451531621231321372), ([[0],[156],[164],[279],[408],[428],[440],[468]],0x321342452504560460630340310413361643674), ([[0],[164],[408],[428],[440],[442],[578]],0x530560620612251562602563603640624402430320312261613432240), ([[0],[156],[164],[387],[408],[428],[440],[442]],0x210271731240753705701730340423472734403503360643604650540524432654523460), ([[0],[87],[156],[164],[408],[428],[440],[442]],0x320372712751735703531503340702370710140160641654650540460430413431473714), ([[0],[70],[156],[164],[408],[428],[440]],0x410120160650540514651531321460261), ([[0],[156],[164],[249],[408],[428],[440]],0x321342452504560630340310460361653), ([[30],[154],[168],[398],[430],[432],[458]],0x620652635503610340140430463), ([[150],[164],[205],[394],[426],[428],[454]],0x610651635523342463), ([[150],[164],[394],[426],[428],[454],[534]],0x510541524462632352), ([[150],[164],[394],[403],[426],[428],[454]],0x432352562615601462), ([[0],[32],[190],[246],[248],[260],[300],[314]],0x530310140450520532563675120271431240453523732312)]

def co11 : List (List (List ℕ) × ℕ) := [([[0],[159],[164],[178],[408],[428],[440],[442]],0x750710160650540574735523460715150), ([[0],[164],[178],[408],[428],[440],[442],[458]],0x640670750540430463624412350614671740471), ([[0],[164],[178],[408],[428],[440],[442],[482]],0x640670750540430463624412673703350740), ([[150],[164],[312],[394],[426],[428],[454]],0x432352563615601462), ([[150],[164],[394],[426],[428],[438],[454]],0x532542462614601), ([[0],[164],[178],[392],[408],[428],[440],[442]],0x750730350360650540574735725512460), ([[150],[164],[348],[394],[426],[428],[454]],0x432352563615601), ([[0],[164],[178],[302],[408],[428],[440],[442]],0x750730360650540574735725512350460), ([[0],[164],[178],[212],[408],[428],[440],[442]],0x750730360650540574725512734403360350460), ([[150],[154],[166],[410],[442],[444],[470]],0x431351563605620), ([[60],[193],[249],[303],[317],[498]],0x520210251532543), ([[0],[57],[190],[246],[248],[260],[300],[314]],0x530310140450520532513351563675150240), ([[30],[162],[176],[406],[440],[466]],0x540430453524512), ([[30],[161],[169],[391],[423],[425],[441]],0x421201240160651605640430), ([[30],[208],[248],[264],[266],[310],[318]],0x654605620632302240410450510), ([[0],[167],[408],[428],[440]],0x432402430320342412240), ([[150],[158],[349],[410],[442]],0x320310210140241432), ([[150],[203],[261],[305]],0x210230), ([[150],[402],[434],[604]],0x321302), ([[180],[250],[268],[570]],0x321302), ([[30],[155],[203],[261]],0x320310), ([[150],[198],[204],[256]],0x320312301120), ([[150],[402],[434],[527]],0x321302310), ([[150],[198],[402],[434]],0x321301120), ([[150],[275],[402],[434]],0x321301), ([[150],[402],[434],[574]],0x321302), ([[0],[155],[203],[243],[261]],0x430320240410), ([[60],[204],[262],[509]],0x310120230231), ([[180],[245],[268],[485]],0x321201130230), ([[180],[268],[444],[485]],0x321201230130), ([[60],[324],[396],[428],[446]],0x430420230310), ([[180],[268],[485],[695]],0x320310120), ([[180],[268],[354],[485]],0x320210130), ([[150],[245],[402],[422],[434]],0x431321241401), ([[0],[190],[248],[260],[597]],0x432413403412231), ([[0],[178],[196],[408],[428],[440],[442]],0x421461624452532342402), ([[0],[178],[286],[408],[440],[442],[468]],0x621651625642432362602463), ([[0],[164],[178],[408],[428],[440],[442],[525]],0x741701740734753745764624412), ([[0],[164],[178],[408],[440],[442],[468],[585]],0x710761760736743764756625612463), ([[0],[159],[246],[421],[423],[439]],0x521532312251541504430), ([[150],[267],[442],[444],[700]],0x320310120210140431241231342), ([[150],[267],[359],[442],[444]],0x431301140430310321120241423402), ([[30],[151],[268],[431],[443],[445]],0x421451524504402432352502501410150520), ([[0],[39],[265],[428],[440]],0x420210130), ([[0],[188],[265],[428],[440]],0x420210130), ([[0],[248],[260],[423],[511]],0x310340420), ([[150],[267],[442],[444],[580]],0x321201130320342413210241140431), ([[150],[267],[389],[442],[444]],0x431301140430423412310120321241402), ([[60],[151],[159],[268],[309],[431],[445]],0x652612645634632603601630), ([[150],[267],[442],[444],[520]],0x320310120210140241431231342), ([[150],[267],[419],[442],[444]],0x431301140430423310321120241402), ([[30],[170],[244],[258],[320],[328],[421]],0x432412251462312261602502260), ([[150],[153],[259],[422],[434]],0x410120240412431), ([[150],[259],[422],[434],[452]],0x430410130341423), ([[150],[259],[422],[434],[506]],0x420410130341), ([[150],[267],[394],[430],[442],[444]],0x410120230340410421251532503310140430320), ([[150],[267],[334],[442],[444]],0x310120240340410421423412), ([[150],[250],[252],[326],[427]],0x432402403410320), ([[150],[214],[267],[430],[442],[444]],0x420210140420412251501130320240430310), ([[150],[154],[267],[442],[444]],0x321302210140420412421)]

def co12 : List (List (List ℕ) × ℕ) := [([[60],[249],[251],[303],[426],[498]],0x432453513412251501140420), ([[30],[249],[251],[263],[303],[426]],0x542504430423452502510130341453524432403), ([[30],[154],[176],[263],[440],[466]],0x421402451231201230352542504430), ([[0],[246],[248],[260],[423],[425]],0x420430423402320250510412251), ([[0],[84],[265],[306],[428],[440],[442]],0x542502512402450510120250261632643604620), ([[0],[86],[246],[248],[260],[423]],0x510540514501521201430310120250130), ([[0],[56],[246],[248],[423]],0x420210130), ([[0],[33],[265],[440],[442]],0x420410130), ([[0],[161],[248],[423],[425],[441]],0x432312201150541453504530320), ([[30],[161],[248],[423],[425],[441]],0x432312251541453504530320), ([[0],[42],[246],[248],[260],[423]],0x530540430310351534513341421402250), ([[60],[248],[264],[266],[318],[441]],0x543514513521421201130350), ([[0],[155],[261],[436]],0x320210), ([[60],[156],[262],[437]],0x210230312301), ([[150],[259],[422],[427],[434]],0x310340140431423413), ([[0],[196],[265],[428],[440],[442]],0x321241431351301503520), ([[0],[246],[248],[260],[342],[423],[495]],0x642452564614634403562631301150), ([[0],[246],[248],[260],[372],[423]],0x543524432413403301150), ([[0],[246],[248],[260],[423],[533]],0x543524532513503540420301140), ([[0],[246],[260],[423],[495],[713]],0x543514524502530310341421201130), ([[0],[246],[248],[260],[423],[593]],0x532542534513503540420541), ([[0],[204],[246],[248],[260],[423]],0x541531341421401150530), ([[0],[246],[260],[384],[423],[495]],0x543513523302340410451521201140), ([[0],[246],[248],[260],[294],[423]],0x432452534413403450520), ([[0],[55],[248],[260],[423]],0x431301140420421231), ([[0],[5],[156],[178],[265],[306],[428]],0x510530513521341201403410160651), ([[0],[64],[156],[178],[265],[428],[468]],0x210230312341401342403410150561641), ([[0],[34],[265],[428],[440]],0x431421231301120240), ([[0],[159],[199],[421],[423],[439]],0x321301201150541504430230350352530), ([[0],[188],[205],[428],[440]],0x420210130), ([[150],[204],[342],[444]],0x320310), ([[150],[162],[204],[444]],0x320310), ([[0],[56],[156],[178],[188],[428],[440],[442]],0x732712231362341453701301140450), ([[0],[188],[235],[440]],0x320210), ([[0],[164],[188],[360],[428]],0x431421423302), ([[0],[156],[164],[180],[188],[428]],0x532543403310120542240450), ([[150],[192],[204],[426],[444]],0x420410431), ([[0],[86],[156],[178],[188],[428],[440],[442]],0x732712231362701301140450), ([[60],[241],[259],[325],[391]],0x210130341), ([[30],[167],[191],[431],[443]],0x321301340), ([[0],[3],[151],[159],[191],[431],[443],[445]],0x732703320362710210140451), ([[0],[188],[295],[428],[440]],0x420210130), ([[150],[204],[222],[426],[444]],0x432402410), ([[0],[33],[246],[248],[260],[300],[322],[410]],0x653615621602210501201170740), ([[0],[153],[248],[410]],0x310120), ([[150],[204],[325],[444]],0x320310210), ([[150],[204],[444],[624]],0x320210), ([[150],[204],[444],[702]],0x320210), ([[30],[241],[259],[325],[391]],0x210130341240412), ([[150],[204],[295],[444]],0x321302310210), ([[150],[204],[444],[594]],0x321302210), ([[150],[204],[373],[444]],0x321302310), ([[0],[153],[207],[429],[447]],0x421401430310140), ([[60],[154],[208],[430],[448]],0x430410320240421342), ([[180],[241],[420],[432]],0x310120321), ([[60],[247],[259],[409]],0x320310120), ([[30],[154],[208],[430],[448]],0x421401430320342), ([[150],[204],[426],[438],[444]],0x310321241), ([[180],[252],[264],[414]],0x321301), ([[150],[204],[348],[426],[444]],0x321201341)]

def co13 : List (List (List ℕ) × ℕ) := [([[0],[56],[248],[410]],0x310120), ([[0],[33],[188],[440]],0x310120), ([[150],[204],[432],[444]],0x320310), ([[0],[156],[164],[188],[425],[428]],0x410430453524402532230350), ([[0],[156],[164],[188],[335],[428]],0x321351521241402532230), ([[0],[159],[175],[421],[423],[439]],0x521541504430), ([[0],[159],[175],[421],[423],[629]],0x430450514521), ([[60],[268],[622]],0x210), ([[0],[248],[259],[602]],0x310320210231), ([[240],[624],[701]],0x210), ([[30],[151],[443],[445],[621]],0x320310120240), ([[0],[248],[289],[602]],0x310320210231), ([[240],[624],[731]],0x210), ([[240],[563],[624]],0x210), ([[210],[246],[600]],0x210), ([[0],[33],[248],[602]],0x320310), ([[0],[153],[259],[325],[613]],0x430310120), ([[0],[56],[246],[248],[300],[314],[602]],0x621601620642654130), ([[0],[33],[164],[178],[440],[442],[618]],0x610651635623140), ([[0],[175],[247],[421],[423]],0x430410120), ([[30],[161],[265],[303],[425],[441]],0x321301201150541504530320250350), ([[60],[266],[268],[304],[426],[442]],0x530310120140420), ([[150],[256],[430],[444],[735]],0x432413321302241240410), ([[0],[172],[246],[248],[356],[422],[436]],0x210251532513561645624260642604430342), ([[150],[214],[254],[256],[322],[430],[444]],0x532503362613510160621241402450510), ([[150],[198],[252],[268],[322],[428]],0x540524432312351501540420412512120), ([[150],[162],[250],[264],[304],[440]],0x430413451501520), ([[0],[172],[205],[246],[248],[422],[436]],0x651625512521241402260632), ([[30],[161],[249],[263],[303],[439]],0x541534423302250510541431403503130), ([[0],[159],[263],[265],[301],[423],[439]],0x530340423312302201250540310460), ([[150],[214],[254],[256],[358],[444]],0x530510513521241), ([[150],[162],[250],[276],[440]],0x430420310), ([[0],[33],[252],[278],[440],[442]],0x531521301201140), ([[150],[364],[426],[428],[454],[575],[612]],0x653513301150521542241), ([[150],[364],[426],[428],[454],[605],[612]],0x653513301150521542241), ([[150],[162],[364],[426],[428],[454],[612]],0x641421402210231352351), ([[0],[206],[378],[440],[442],[468],[626]],0x542504410412231341453514461), ([[240],[242],[364],[489],[594],[618]],0x420412231450), ([[0],[246],[271],[370],[495],[624]],0x521231341401120250), ([[0],[57],[378],[442],[468],[626]],0x310340423312351), ([[0],[246],[248],[370],[436],[624],[739]],0x631653523502510160650542504564651), ([[0],[246],[248],[370],[495],[541],[624]],0x531301561320260610150560652523542342), ([[0],[212],[246],[248],[370],[495],[624]],0x210250542412431261351), ([[30],[153],[257],[259],[325],[381],[605]],0x432312402201250510140450524562605), ([[150],[254],[256],[357],[378],[444],[602]],0x610130341403630320350543514461634), ([[0],[5],[169],[257],[383],[445],[447],[473],[601]],0x864654605814510861601120231240450430360350574573), ([[150],[265],[361],[423],[425],[451],[609]],0x620230640410130320352), ([[150],[229],[254],[256],[378],[444],[602]],0x654615641624412251531543413301341), ([[150],[161],[265],[267],[389],[425],[613]],0x640654605620250530543403310140), ([[240],[242],[275],[364],[430],[489],[618]],0x632603340423412231351), ([[150],[268],[364],[423],[426],[428],[454],[612]],0x732752502230310341423462), ([[0],[85],[164],[252],[378],[440],[442],[468],[626]],0x741401120420462684814451851230531573), ([[0],[246],[248],[370],[436],[495],[497],[624]],0x763713351501160641624632352), ([[0],[246],[248],[370],[436],[495],[624],[671]],0x640674736613351501170741724732352452), ([[0],[246],[248],[370],[436],[495],[604],[624]],0x740764716641624632352452), ([[0],[246],[248],[370],[436],[495],[624],[731]],0x763613341473704724732352), ([[150],[268],[364],[426],[428],[454],[583],[612]],0x742402260762640674610631623352), ([[0],[246],[248],[370],[436],[473],[495],[624]],0x543504413510120231371753170541524532362751), ([[0],[246],[248],[370],[436],[495],[624],[653]],0x743704413710120231361673160671746604741724732352452), ([[0],[246],[248],[370],[436],[495],[574],[624]],0x740764716641624632352452)]

def co14 : List (List (List ℕ) × ℕ) := [([[0],[172],[246],[370],[436],[563],[624]],0x210251541524502260650540534423362653652), ([[0],[172],[246],[293],[370],[436],[495],[624]],0x740730340470734724452534503513361603643650), ([[0],[244],[252],[442],[626]],0x321241402431), ([[150],[258],[266],[384],[474]],0x320210231342301140), ([[240],[248],[366],[749]],0x320210231130321), ([[240],[248],[366],[551]],0x320210231130321), ([[210],[258],[266],[384],[474]],0x421201230140), ([[240],[362],[420],[487],[623]],0x421201401430130), ([[150],[264],[382],[444],[472]],0x321201230342340), ([[240],[362],[420],[487],[743]],0x432403410421201130), ([[180],[264],[382],[444],[472]],0x421401430320210231342), ([[240],[248],[345],[366],[428]],0x430310321342413321), ([[30],[255],[263],[381],[443]],0x321302301340140430423302), ([[240],[362],[420],[487],[563]],0x421201401430130), ([[210],[246],[368],[426],[493]],0x321302210241140), ([[150],[153],[259],[325],[381],[439],[447]],0x620230240310460610150521), ([[150],[214],[254],[256],[322],[378],[436],[444]],0x730710713721241462654675715541531), ([[150],[162],[250],[258],[376],[440]],0x432413412431403310351501520), ([[0],[57],[370],[428],[436],[495]],0x320310321352342412150210140), ([[0],[32],[252],[260],[378],[468]],0x430310341453423412150520410120), ([[0],[5],[169],[257],[265],[383],[445],[447]],0x640610410120231250560530370340413), ([[0],[159],[265],[301],[423],[445]],0x520512501540430210), ([[150],[214],[254],[256],[444],[448]],0x430410413421251), ([[150],[162],[246],[250],[440]],0x421401430), ([[0],[33],[248],[252],[440],[442]],0x531521201301140), ([[0],[175],[421],[423],[439],[506]],0x320340413451524512501), ([[30],[431],[443],[445],[471],[498]],0x542504420534230340413301120), ([[150],[155],[431],[449],[486]],0x430413401301120230), ([[150],[444],[474],[481]],0x321301320120), ([[150],[426],[444],[481],[498]],0x320310321342302240), ([[150],[254],[256],[268],[274],[322],[444],[476]],0x731763706640450530513643413746714341451501570740734720463461), ([[0],[33],[164],[428],[440],[442],[495]],0x653605630623523362613602301250510140), ([[0],[177],[265],[423],[425],[441],[508]],0x653615541613601130341453504530320210), ([[30],[177],[265],[423],[425],[441],[508]],0x653615613601150541504530320250), ([[30],[248],[264],[266],[302],[424],[456],[483]],0x631641421643604430423312201130350510571573), ([[0],[164],[196],[252],[428],[440],[442],[495]],0x710721251160561640645624452532342402), ([[0],[164],[252],[286],[428],[440],[442],[468],[495]],0x810160831351561640645634453523342403472572), ([[30],[255],[431],[443],[445],[471]],0x210140451230340450524402230), ([[0],[164],[252],[306],[332],[428],[440],[442]],0x754714504751501140460650540430320420724), ([[0],[241],[445],[504]],0x320310), ([[0],[212],[386],[440],[442],[702]],0x543514403420412413451501530130210), ([[150],[384],[438],[440],[700]],0x210231342403301340), ([[0],[56],[246],[248],[362]],0x421401420210130), ([[0],[33],[386],[440],[442]],0x421402201410130), ([[0],[5],[161],[177],[267],[479]],0x542514421251501130340), ([[60],[162],[268],[450],[586]],0x430423312302420), ([[150],[256],[366],[468]],0x310321201230), ([[150],[256],[396],[468]],0x310321201230), ([[0],[79],[158],[172],[248],[460],[596]],0x652542462602635643654514531361641534), ([[0],[13],[169],[243],[245],[457]],0x542514421251531503), ([[60],[174],[250],[462]],0x321302210130), ([[30],[305],[439],[502]],0x321302210130), ([[0],[164],[212],[306],[440],[503],[702]],0x542512562645624602640240534), ([[150],[162],[304],[438],[501],[700]],0x430410450534423503), ([[0],[158],[168],[172],[248],[460],[596]],0x651541461601635643654534524), ([[0],[156],[172],[262],[451],[474],[580]],0x532502302240462634453510130360653543513), ([[0],[14],[156],[172],[262],[474],[625]],0x632613301302350543520240450564524563613), ([[0],[156],[172],[262],[474],[565],[580]],0x520240452562412251645531361643453413635543), ([[0],[14],[156],[172],[260],[262],[474],[595]],0x620250560640634603320625673372713), ([[0],[156],[260],[262],[474],[535]],0x431403310140420452)]

def co15 : List (List (List ℕ) × ℕ) := [([[0],[14],[156],[172],[260],[262],[435],[474]],0x720250570740734703320725763362613), ([[0],[48],[158],[172],[248],[460],[596]],0x652542462602635613641431463654534514), ([[150],[205],[256],[468],[574]],0x320342413421402210231), ([[0],[158],[172],[248],[348],[460],[596]],0x651531361601625632653543523), ([[150],[256],[468],[574],[655]],0x421401130321241201), ([[0],[158],[172],[248],[460],[596],[719]],0x541431351501524532543463423), ([[150],[256],[468],[574],[727]],0x432312201413301140421), ([[0],[158],[248],[425],[460]],0x431421231301302340420432), ([[0],[84],[320],[440],[503]],0x432312412201301140430413), ([[0],[11],[167],[241],[243],[455]],0x542514421251531503), ([[0],[71],[306],[320],[440],[503],[702]],0x653543463603625612641421462654524514), ([[150],[256],[385],[468],[574]],0x310341423412401120231), ([[0],[158],[172],[248],[438],[460],[596]],0x651531361601625632653543523), ([[150],[256],[468],[574],[576]],0x210231342413301140421), ([[0],[172],[212],[260],[262],[474],[509]],0x652612602240430645453524532320210412251531501503540460160250564), ([[0],[260],[474],[541]],0x320310), ([[0],[260],[474],[739]],0x320310), ([[0],[260],[289],[474]],0x320210), ([[0],[172],[260],[262],[474],[509],[662]],0x631603320650615645534342463341461624260610641421401402430350150453640), ([[0],[260],[474],[751]],0x320310), ([[0],[260],[474],[559]],0x320310), ([[0],[172],[260],[262],[474],[509],[644]],0x610631603341401650640340625532342463624402430350150615453), ([[0],[156],[260],[262],[474],[674]],0x431403310140420452), ([[0],[172],[260],[262],[345],[474],[509]],0x410431403351501320240460614624632352543450524502530360160563), ([[0],[41],[306],[320],[440],[503],[702]],0x653543463603625642654524514521), ([[0],[156],[260],[271],[474],[580]],0x543523342402410130340), ([[150],[468],[574],[594]],0x321302210231), ([[150],[373],[468],[574]],0x321302310321), ([[60],[167],[455],[591]],0x320312301320), ([[0],[172],[260],[262],[302],[474],[509]],0x640614451531501430350624632352543524502530360160413563), ([[0],[172],[260],[262],[474],[488],[509]],0x650615541530513341431401340625632342453524402430360160463), ([[0],[14],[156],[172],[260],[262],[464],[474]],0x752705520270740714461631), ([[0],[14],[156],[165],[172],[260],[262],[474]],0x762706620270750715531341), ([[0],[86],[158],[172],[248],[460],[596]],0x653625643542462654504510541602410160620534), ([[0],[14],[33],[306],[440],[442],[503]],0x643614431361651605520240), ([[0],[3],[161],[175],[251],[463],[599]],0x652542462612635643654514401501160621534), ([[150],[468],[574],[624]],0x321201230), ([[150],[468],[574],[702]],0x321201230), ([[0],[177],[267],[484]],0x310120), ([[150],[164],[228],[268],[306],[588]],0x521501520532342453), ([[0],[5],[158],[246],[248],[596]],0x520510531543413301140421201), ([[0],[155],[261],[579]],0x320210), ([[240],[272],[368],[487]],0x320210231130), ([[150],[158],[319],[362],[444]],0x420410210130421432231), ([[150],[256],[384],[587]],0x210231301320), ([[150],[256],[384],[527]],0x210231301320), ([[150],[158],[362],[409]],0x210230310120321), ([[150],[158],[229],[362],[444]],0x420410210130421432231), ([[150],[256],[366],[384]],0x310321201230), ([[150],[256],[384],[396]],0x210231301320), ([[150],[384],[712]],0x210), ([[150],[158],[349],[362]],0x310320210130231), ([[150],[158],[169],[362],[444]],0x420410210130421432231), ([[60],[174],[250],[378]],0x321302210130), ([[30],[305],[371],[439]],0x321302310120), ([[0],[175],[387],[506]],0x321301), ([[0],[164],[248],[270],[376],[403],[428]],0x530310150520542514564604), ([[0],[164],[248],[270],[343],[376],[428]],0x430310140420452564614), ([[0],[164],[172],[248],[270],[373],[376],[428]],0x540410150530563615675706623), ([[0],[164],[248],[270],[376],[428],[534]],0x630310160620642654504)]

def co16 : List (List (List ℕ) × ℕ) := [([[0],[164],[172],[248],[270],[376],[428],[594]],0x740410170730723752765605), ([[0],[164],[205],[248],[270],[376],[428]],0x420410120230352562605), ([[0],[164],[172],[248],[270],[295],[376],[428]],0x540410150530563675706623), ([[0],[6],[18],[152],[248],[264],[446],[483]],0x752762706610170120150570745534463740), ([[0],[6],[18],[152],[264],[446],[483],[698]],0x410460634603120170670760720350751560675725), ([[0],[6],[18],[152],[264],[288],[446],[620]],0x410120170470754761756735), ([[0],[6],[18],[152],[264],[266],[321],[446]],0x532342412401120160651521562675671726652), ([[0],[6],[18],[193],[248],[428],[456]],0x643654534403310120360650520512361531561631563), ([[0],[6],[18],[152],[264],[278],[446],[483]],0x762706610742170120140470734753750), ([[0],[6],[18],[152],[264],[446],[483],[728]],0x410460634603120170350751670720760560675725), ([[0],[6],[18],[152],[264],[288],[446],[560]],0x754534473724762716741701140120734451735), ([[0],[6],[18],[223],[248],[428],[430]],0x632602610120130603350520532543340423352), ([[0],[6],[18],[152],[160],[186],[266],[302],[446]],0x210150570735715741540534514461634413351563615581), ([[0],[6],[18],[152],[266],[276],[446],[483]],0x510570735715120543514743561), ([[0],[6],[18],[152],[264],[266],[288],[314]],0x620650510632521532372742412762540461170671761746654534574740764736634652563653675615), ([[0],[6],[18],[34],[302],[428],[430],[456]],0x710130120160760736603640430350753523450750), ([[0],[6],[18],[152],[264],[266],[483],[635]],0x752705710502560610120140540460654534574714651), ([[0],[6],[18],[152],[264],[266],[483],[586]],0x752705502560610120140720540460654534651574), ([[0],[6],[18],[152],[264],[266],[483],[616]],0x752705502560610120140720540460654534574725651), ([[0],[6],[18],[173],[264],[266],[288],[483]],0x410120170751750520540470754534463532362653523), ([[0],[6],[18],[152],[264],[266],[391],[483]],0x410170750470754504560610651625642140120570534412751461634), ([[0],[6],[18],[152],[264],[266],[483],[522]],0x410160650460654504570710751725742432372140120560451534473651), ([[0],[6],[18],[69],[160],[264],[266],[288],[446]],0x621231302641401310150130120571430381), ([[0],[6],[18],[152],[160],[264],[369],[446]],0x730310351523512501120160671760726640), ([[0],[6],[18],[152],[264],[288],[446],[590]],0x541401120170761756735), ([[0],[6],[18],[152],[264],[288],[291],[446]],0x765635623672716601140120451), ([[0],[6],[18],[152],[160],[264],[266],[381],[446]],0x864874876817701150120521532362672746), ([[0],[6],[18],[56],[248],[324],[346],[428],[430]],0x732312702750510301180130120531860340), ([[0],[6],[18],[152],[160],[264],[399],[446]],0x730310351523512501120710160640671726), ([[0],[6],[18],[152],[264],[288],[446],[530]],0x763653675716701140120735451), ([[0],[6],[18],[152],[201],[264],[288],[446]],0x643674736743423472714401150120561), ([[0],[6],[18],[64],[248],[428],[456]],0x532502560630563643654613), ([[0],[6],[18],[152],[261],[264],[266],[446],[483]],0x874837743714701401150120180861621642684521542534483863), ([[0],[6],[18],[152],[266],[421],[446],[483]],0x742752542412471751765705534736743), ([[0],[12],[152],[260],[314],[358],[440],[442]],0x710720250530523721310321251572765746726742734423352543564625615542), ([[0],[5],[248],[346],[428],[430]],0x421201401150530), ([[0],[175],[259],[506]],0x321301), ([[0],[175],[185],[241],[339]],0x421201230342402230340410130), ([[180],[354],[446],[474]],0x310120231), ([[150],[198],[256],[402]],0x310120231), ([[180],[446],[474],[695]],0x320310321), ([[150],[256],[402],[527]],0x321301320), ([[180],[366],[446],[474]],0x310120231), ([[150],[256],[396],[402]],0x321201230), ([[60],[191],[427],[455]],0x310120230), ([[150],[256],[383],[402]],0x320210231), ([[150],[256],[402],[712]],0x320310321), ([[150],[256],[341],[402]],0x320210231), ([[150],[256],[402],[604]],0x321301320), ([[180],[427],[446],[474]],0x310120231), ([[150],[256],[275],[402]],0x321201230), ([[150],[203],[305],[439]],0x320310210), ([[60],[250],[396],[497]],0x320210130), ([[30],[203],[305],[439]],0x210230310), ([[0],[46],[204],[260],[358],[440]],0x432412251502230312), ([[0],[43],[248],[270],[394],[428]],0x543413421402450514), ([[0],[73],[270],[394],[428]],0x432312301340413), ([[0],[164],[204],[358],[440],[442],[496]],0x432402302230310361651501120231352562), ([[0],[173],[204],[358],[440],[442]],0x432402302230310150321352512), ([[0],[164],[195],[204],[260],[358],[440]],0x543523362603340423312361)]

def co17 : List (List (List ℕ) × ℕ) := [([[0],[164],[204],[260],[358],[375],[440]],0x542432562602230352512261), ([[0],[164],[204],[358],[440],[442],[670]],0x432402302230310361651501120231352562), ([[0],[164],[204],[260],[440],[524]],0x432402230352542453504510), ([[0],[164],[204],[260],[358],[440],[704]],0x642432602230362652605610), ([[0],[164],[204],[260],[393],[440]],0x520230342452542504410), ([[0],[164],[204],[260],[333],[440]],0x432302452504240410), ([[0],[12],[176],[242],[282],[422],[436],[450]],0x654624614674736706451), ([[0],[12],[176],[242],[340],[422],[436],[450],[638]],0x540510480571761621570730736534573783753632382483), ([[0],[12],[169],[248],[264],[314],[428],[495]],0x420210230370740450524472714721752532372762736), ([[0],[12],[176],[242],[422],[436],[450],[620]],0x721701741461651501675764736706623372251705502520270), ([[0],[12],[49],[172],[246],[264],[270],[314],[428]],0x510520280572715571721872732382863673210542), ([[0],[12],[176],[231],[242],[340],[422],[436],[450]],0x731301361601670716721732783807680830853823362683843), ([[0],[12],[176],[242],[340],[422],[436],[450],[560]],0x861801851805571761621682876706570780837847724), ([[0],[252],[288],[479]],0x210230310321), ([[0],[12],[176],[245],[340],[422],[424],[436]],0x630310320352643453362573672712210271751735763), ([[0],[12],[66],[176],[340],[422],[424],[436],[450]],0x532312302310371721251210260762642452572785867), ([[0],[12],[176],[275],[340],[422],[424],[436],[450]],0x610680850651605520675510210271731753715531341453573785867580846824763), ([[0],[12],[35],[246],[248],[264],[270],[314],[495]],0x541431403360670650401423352571756705520625542504420260642452584835481), ([[0],[12],[176],[232],[422],[424],[436],[450]],0x732362612641634473763756706653), ([[0],[12],[53],[176],[242],[422],[436],[450]],0x321251572561631623372762675746706), ([[0],[12],[176],[242],[353],[422],[436],[450]],0x754514421571761621642472764736706), ([[0],[12],[176],[242],[422],[436],[450],[694]],0x721741764461651521572762756635605), ([[0],[12],[176],[242],[365],[422],[436],[450]],0x751761621642541421472764736706753), ([[0],[12],[65],[248],[264],[314],[428],[495]],0x743403420320250572742764714736), ([[0],[12],[172],[176],[422],[424],[436],[450]],0x521541504420421231520260574725230732362613310361641624472762756706470652), ([[0],[5],[151],[427],[441],[455]],0x210241402150520230350), ([[0],[64],[252],[302],[483]],0x431321302210140), ([[0],[176],[436],[445],[450]],0x310120231340), ([[0],[9],[155],[327],[445]],0x432403320302240410), ([[0],[50],[176],[242],[436],[450]],0x543504514523421512), ([[0],[176],[199],[242],[436],[450]],0x543504524514521), ([[0],[12],[176],[208],[242],[422],[436],[450]],0x731723362302352573743754), ([[0],[12],[176],[242],[298],[422],[436],[450]],0x742452574734714402462753), ([[0],[12],[176],[242],[388],[422],[436],[450]],0x642432412402403350540564514271762570740746714734704753), ([[240],[276],[434],[467]],0x321302310), ([[0],[175],[241],[339],[699]],0x431401430413301120), ([[30],[161],[267],[599]],0x320312), ([[150],[198],[256],[588]],0x321302), ([[150],[256],[527],[588]],0x321301), ([[150],[256],[366],[588]],0x321301), ([[150],[256],[396],[588]],0x321301), ([[60],[174],[250],[582]],0x321302), ([[30],[305],[439],[717]],0x321302), ([[150],[256],[278],[313],[588]],0x432312341401), ([[150],[223],[256],[278],[588]],0x431321241402), ([[0],[167],[241],[243],[295],[575]],0x540530340420513), ([[150],[163],[256],[278],[588]],0x431321241402), ([[150],[344],[428],[686],[704]],0x320310340410), ([[150],[254],[278],[322],[588],[733]],0x532513321342251502240450510452), ([[0],[164],[306],[353],[358],[440],[442],[718]],0x741431423472732362734703360361350573725), ([[0],[164],[260],[360],[364],[440],[468]],0x642654534413361301403602630563), ([[0],[164],[180],[260],[364],[440],[468]],0x643654524412402201603620502250), ([[0],[153],[248],[384],[428]],0x431301401120), ([[0],[88],[248],[384],[428],[495]],0x540534523312301510251), ([[0],[31],[260],[364],[440],[468]],0x520532543413301510401140), ([[0],[270],[384],[461]],0x210231130), ([[0],[246],[248],[270],[384],[495],[598]],0x642602240452514412261614631), ([[0],[246],[248],[270],[384],[495],[628]],0x642602240452514462602614631603), ([[0],[155],[246],[248],[270],[384],[495]],0x652635503523312241310140431301), ([[0],[5],[160],[266],[717]],0x410431321)]

def co18 : List (List (List ℕ) × ℕ) := [([[0],[64],[160],[266],[717]],0x410431321), ([[0],[160],[243],[266],[717]],0x420432312), ([[0],[266],[483],[619],[717]],0x431403301120230), ([[0],[14],[160],[172],[436],[438],[595]],0x531561605503360625640632613), ([[0],[4],[16],[137],[250],[252],[318],[432],[703]],0x860846804610834180850870837823813), ([[0],[4],[16],[250],[252],[318],[406],[432],[703]],0x850835803510180840870867863826816), ([[0],[4],[16],[250],[252],[318],[346],[432],[703]],0x850835803510863180840870867826816), ([[0],[4],[16],[250],[252],[318],[376],[432],[703]],0x850835803510863180840870867826816), ([[0],[12],[172],[248],[428],[699],[731]],0x432462632653654615605530), ([[0],[12],[172],[248],[428],[641],[699]],0x432452504532563460654615605630), ([[0],[12],[172],[248],[428],[699],[701]],0x432462634632653605615), ([[0],[4],[252],[432],[703],[725]],0x420410450534413421530), ([[0],[4],[206],[260],[440],[599]],0x541501521532503540231), ([[0],[4],[252],[275],[432],[703]],0x520510530543514521340), ([[0],[4],[57],[260],[440],[599]],0x541501521532503540231), ([[0],[4],[73],[164],[440],[468],[599]],0x641631621601632321640603320653523), ([[0],[4],[164],[373],[440],[599]],0x541531501130340321), ([[0],[4],[16],[250],[252],[318],[437],[703]],0x740730763726716651653625), ([[0],[12],[176],[242],[422],[450],[537],[581]],0x621602270762716671706746654635543741), ([[0],[4],[252],[703],[708]],0x320310340413321), ([[0],[12],[176],[242],[422],[450],[581],[597]],0x721762761706746754735543), ([[0],[12],[176],[242],[422],[450],[581],[717]],0x762712761706746754735543), ([[0],[4],[16],[252],[337],[703]],0x542504530510140431), ([[0],[4],[16],[252],[545],[703]],0x530510540524514531401430), ([[0],[4],[16],[216],[252],[703]],0x540510530340543523541), ([[0],[4],[16],[37],[252],[703]],0x540510530523513541), ([[0],[4],[252],[600],[703]],0x410420430130321), ([[0],[151],[440],[599]],0x320310), ([[0],[160],[256],[302],[305],[436],[595]],0x640430360643620642614431423352650), ([[0],[14],[160],[256],[302],[436],[595],[604]],0x740460674734453760650630673716726), ([[0],[14],[160],[256],[302],[436],[595],[712]],0x740460674734453760630673726716650), ([[0],[14],[160],[256],[262],[302],[436],[595]],0x540570745534563470730743724714760), ([[0],[37],[160],[264],[266],[302],[446],[717]],0x730753713715761651521261642741), ([[0],[14],[160],[256],[275],[302],[436],[438],[595]],0x761641471781807827812624241452534563860681), ([[0],[14],[160],[436],[438],[574],[595]],0x431351541461604624612630361251), ([[0],[14],[160],[383],[436],[438],[595]],0x431451534563463653615605625612231640461), ([[0],[14],[83],[160],[436],[438],[595]],0x652512561605635613321640), ([[0],[7],[14],[160],[436],[438],[595]],0x610650625615635613641341461), ([[0],[14],[66],[160],[436],[438],[595]],0x640650625615635623342642462), ([[0],[14],[160],[245],[436],[438],[595]],0x653513561605625632342640341461463), ([[0],[2],[4],[164],[360],[440],[442]],0x430463604603620240462452614), ([[0],[2],[4],[164],[180],[440],[442]],0x430463624614452450), ([[0],[250],[430],[497],[723]],0x432312201240), ([[0],[204],[258],[438],[466]],0x432412431301120230), ([[0],[250],[273],[430],[497]],0x432412201230310), ([[0],[55],[258],[438],[466]],0x432412431301120230), ([[0],[2],[7],[250],[252],[432]],0x421402230312251541), ([[0],[250],[430],[497],[543]],0x210240410431), ([[0],[214],[250],[430],[497]],0x320310120241), ([[0],[2],[4],[9],[250],[252],[318]],0x643623612231351604352503), ([[0],[205],[286],[378],[440],[468]],0x532342312241452512502451), ([[0],[164],[235],[286],[378],[440],[442],[468]],0x742412402410120461674736753523302572250), ([[0],[164],[286],[360],[440],[442],[468]],0x321301201351150503560625642432302463), ([[0],[164],[180],[286],[440],[442],[468]],0x653643423302625512201402240), ([[0],[246],[248],[342],[370],[423],[495]],0x643453423523362613603601150542462), ([[0],[246],[248],[333],[342],[370],[495]],0x654534524423462614604601130362), ([[0],[215],[286],[378],[440],[442],[468]],0x652642432615362621602312), ([[0],[185],[286],[378],[440],[442],[468]],0x652642432615362621602312), ([[0],[155],[286],[378],[440],[442],[468]],0x652642432615362621602312), ([[0],[153],[172],[246],[248],[342]],0x540524502530340423352513210410421251531310514501301140)]

def co19 : List (List (List ℕ) × ℕ) := [([[0],[88],[246],[248],[342],[495]],0x410431453524502210351), ([[0],[31],[286],[440],[442],[468]],0x210231352542504410301), ([[0],[164],[303],[378],[440],[468],[589]],0x631321201240432362643654453), ([[0],[164],[303],[378],[440],[468],[619]],0x420210231432362361643654453), ([[0],[164],[176],[303],[378],[440],[468]],0x530310341543423421452564562), ([[0],[175],[199],[248],[370],[495]],0x530510521532342), ([[150],[251],[253],[375],[500],[654]],0x420410421251450532513501), ([[0],[175],[246],[248],[370],[495],[721]],0x531561635643614431451501120260610453), ([[0],[172],[175],[246],[248],[370],[392]],0x652542402230360620564624412261632), ([[150],[251],[253],[375],[500],[575]],0x531523342501), ([[0],[175],[246],[271],[370],[495]],0x431451501120230540430310), ([[0],[57],[303],[306],[378],[440],[442]],0x532312361653615541524502260610120412261), ([[0],[3],[172],[175],[246],[248],[370]],0x541561631524653523432312341635613301352503340410), ([[0],[164],[255],[303],[378],[440],[468]],0x643423412201431403130350523563623450542564), ([[0],[164],[303],[378],[440],[468],[525]],0x632613601321201120240432362352342452562), ([[0],[164],[303],[378],[440],[468],[705]],0x610631321201120240432362623352342452562), ([[0],[164],[303],[378],[440],[468],[490]],0x532362613621201240462634453), ([[0],[164],[303],[378],[440],[468],[664]],0x650615610631623352621645634453), ([[0],[164],[303],[378],[440],[468],[627]],0x650615610631623352645621634453), ([[150],[251],[253],[375],[500],[744]],0x532503310321251542342), ([[0],[175],[246],[248],[370],[495],[541]],0x641451501120260540460610634653), ([[0],[175],[212],[246],[248],[370],[495]],0x320310210140451521542564462), ([[0],[164],[303],[309],[378],[440],[468]],0x431321201421402250532562632450543564), ([[150],[253],[319],[375],[500],[617]],0x530310320352140450250), ([[0],[164],[303],[378],[440],[468],[716]],0x532562645634623342402230340312361453), ([[0],[164],[266],[303],[378],[440],[468]],0x643623652542432453503340450413421564), ([[0],[49],[172],[175],[314],[370]],0x520230340540413312241514431), ([[0],[164],[279],[303],[306],[378]],0x540430423510310321412251521231), ([[150],[319],[364],[594]],0x320210231130), ([[0],[164],[303],[306],[378],[387],[440]],0x621632352602210241452542412451), ([[0],[87],[164],[303],[306],[378],[440]],0x632643413321603320352513512), ([[0],[153],[156],[259],[325],[381]],0x540524502210510410130), ([[0],[164],[212],[303],[306],[440]],0x432453503520230310321), ([[0],[152],[164],[303],[306],[440]],0x431453503510130320312), ([[0],[33],[164],[303]],0x321302310), ([[0],[87],[156],[164],[166],[440],[442],[468]],0x651671736713521271741754504524412), ([[0],[11],[246],[495],[588]],0x432302340413), ([[0],[49],[172],[314],[588]],0x432302412340413), ([[0],[164],[259],[710]],0x321201230), ([[0],[164],[289],[468],[710]],0x431301421201120240), ([[0],[159],[314],[495],[588]],0x432302412201210140), ([[150],[454],[696],[725]],0x310120230), ([[0],[164],[212],[468],[710]],0x431301421120240), ([[0],[152],[164],[468],[710]],0x432302210140412), ([[0],[246],[504],[588]],0x320210130), ([[0],[246],[450],[588]],0x320210130), ([[0],[164],[468],[541],[710]],0x421201431130340), ([[0],[164],[451],[468],[710]],0x431301140421), ([[0],[12],[152],[170],[318],[388]],0x531503523542), ([[0],[5],[175],[363],[429],[455]],0x540524502510120231302240), ([[0],[64],[308],[360],[483]],0x320312341403241402410), ([[0],[170],[388],[445],[450]],0x210231342402341401430), ([[0],[12],[170],[182],[388],[424],[450]],0x530560625632603340423412402), ([[0],[12],[33],[170],[388],[424],[450]],0x653625642432413403604), ([[0],[12],[170],[212],[388],[450]],0x421402432403350), ([[0],[12],[170],[388],[424],[450],[528]],0x432463603302650352502530513543514461624634603650), ([[0],[12],[170],[388],[424],[450],[667]],0x321302342463603650540514461564624634613603650), ([[0],[12],[170],[388],[424],[450],[487]],0x432463603302352513650540514461542564624604650), ([[0],[12],[170],[176],[388],[424],[502]],0x421402452564635623603652), ([[0],[12],[170],[176],[388],[407],[424]],0x653645624503340423462412402543453)]

def co20 : List (List (List ℕ) × ℕ) := [([[0],[12],[170],[176],[388],[424],[736]],0x421402452564635623643403652), ([[0],[12],[170],[176],[377],[388],[424]],0x543503340463654625512502), ([[0],[12],[170],[176],[388],[424],[706]],0x430463360653625642602240412), ([[0],[12],[170],[173],[176],[388],[424],[450]],0x763756735503320372743423702250562352512362705), ([[0],[12],[170],[176],[388],[424],[450],[616]],0x765605640674704720762736723752745645524602240452412402), ([[0],[12],[170],[176],[388],[424],[450],[586]],0x765605670720762736723752742645524602240452412402), ([[0],[12],[170],[176],[388],[424],[426],[450]],0x765705760620672736623642745524702240452412402), ([[0],[12],[170],[176],[237],[388],[424],[450]],0x760736703740724452762706350563650625512502543734), ([[0],[12],[163],[246],[314],[320],[372],[495]],0x743714713721752735713461634361653562615605624241), ([[0],[12],[170],[176],[388],[417],[424],[450]],0x760736703750725542762706640340463624412402453540530), ([[0],[157],[264],[302],[308],[360],[483]],0x632603610612641631310341421251542514501), ([[0],[12],[170],[176],[388],[424],[450],[507]],0x650635603670726742652645340453524412402473604736743), ([[0],[12],[170],[176],[388],[424],[450],[453]],0x650635603670726652645340453524742412402736723473752604), ([[0],[12],[154],[170],[176],[388],[424],[450]],0x760746704720732763756450564635352513503712251524705), ([[0],[170],[176],[388],[424],[450],[620]],0x540524502530523513564312302260341634413361603), ([[0],[12],[170],[176],[388],[424],[450],[687]],0x650635603670726742652645340453524412402473736604), ([[0],[12],[170],[176],[388],[424],[450],[483]],0x650635603670726652645340453524742412402473736604), ([[0],[170],[176],[388],[424],[450],[698]],0x654524562615541564634413361603), ([[0],[12],[170],[176],[388],[424],[450],[518]],0x765635673726742652645745524412402604), ([[0],[12],[170],[176],[248],[388],[424],[450]],0x760736703740724762746462654625512502734340504), ([[0],[12],[49],[246],[314],[320],[372]],0x651605635623342453612), ([[0],[12],[170],[176],[388],[412],[424],[450]],0x763703750756735563645643624725702340240423462542412402453), ([[0],[12],[170],[176],[388],[424],[450],[513]],0x653603605620270340453540524742412402730753723473752), ([[0],[12],[170],[176],[184],[388],[424],[450]],0x760736703740724762756350563625452512502754715543705504), ([[0],[12],[170],[176],[291],[388],[424],[450]],0x763703740746734724340463462654653625512542504), ([[0],[12],[170],[176],[388],[424],[450],[741]],0x650635603670726652645742340453524412402736743473604), ([[0],[12],[170],[176],[388],[424],[450],[543]],0x650635603670726652645340453524742412402746614473604), ([[0],[12],[170],[176],[214],[388],[424],[450]],0x760736703740724762756350563625452512502754715543705), ([[0],[12],[170],[176],[388],[424],[450],[590]],0x650635603640634624675423452745524412472403370704), ([[0],[12],[170],[176],[388],[424],[450],[639]],0x650635603670726652645742340453524412402473736604), ([[0],[12],[170],[176],[388],[424],[450],[459]],0x650635603670726652645340453524742412402736473604), ([[0],[12],[170],[176],[369],[388],[424],[450]],0x720742764736743724250562462654625512542504), ([[0],[12],[170],[176],[189],[388],[424],[450]],0x760736703740724762756452350563625512502754715543705), ([[0],[12],[69],[170],[176],[388],[424],[450]],0x532573765746724732362652635513503705502), ([[0],[7],[18],[160],[264],[302],[308],[360]],0x741701130370743463613351561641471764726706451564461701), ([[0],[12],[78],[246],[314],[320],[372],[495]],0x732713721261652572742452532362735763653615605716), ([[0],[12],[170],[176],[388],[424],[443],[450]],0x762642604670402472702740714754765736623652), ([[0],[12],[170],[244],[318],[388],[424],[450]],0x432402430350352573523572745564634625512502715705), ([[0],[12],[65],[170],[318],[388],[424],[450]],0x420250532430423352572573745564624635513503715705), ([[0],[6],[12],[170],[318],[388],[424],[450]],0x531501140430413351571573745564614635523503725705), ([[0],[12],[170],[176],[232],[388],[424]],0x654634653625512502453543503), ([[0],[176],[388],[424],[682]],0x421231341401420), ([[0],[176],[388],[424],[634]],0x421231341421401420), ([[0],[176],[335],[388],[424]],0x320210130321241), ([[0],[12],[53],[170],[176],[388],[424],[450]],0x762706720250532372742432362652756635703350563513503), ([[0],[170],[176],[353],[388],[424],[450]],0x631301360140461601640654634340635623312351), ([[0],[170],[176],[388],[424],[450],[694]],0x651601130351563501560630653543503564625612641), ([[0],[170],[176],[365],[388],[424],[450]],0x431401160631341463654635623312401351604), ([[0],[83],[264],[302],[308],[360],[483]],0x410460614150451561625612631341421504605), ([[0],[172],[246],[372],[626],[740]],0x543423413403412451), ([[0],[172],[246],[372],[626],[638]],0x543413351523502240450503540451), ([[150],[254],[322],[380],[565],[604]],0x420210140450534412231342514), ([[150],[254],[322],[380],[604],[733]],0x520210150540534514), ([[0],[5],[158],[612]],0x321201), ([[0],[4],[151],[350]],0x320210), ([[150],[254],[264],[342],[431]],0x321341401430), ([[150],[298],[312],[600]],0x321301), ([[30],[297],[311],[447],[629]],0x430310140421), ([[150],[222],[344],[604]],0x321302), ([[150],[264],[282],[344],[604]],0x432403312)]

def co21 : List (List (List ℕ) × ℕ) := [([[60],[168],[242],[252],[332],[622]],0x320240450514), ([[150],[192],[264],[344],[604]],0x431403321), ([[240],[250],[330],[427],[620]],0x431403301120310), ([[150],[252],[264],[344],[604]],0x430413321), ([[0],[5],[172],[246],[336],[626]],0x431401450534413301150540524), ([[0],[35],[172],[336],[626]],0x430410130340413423), ([[0],[48],[256],[292],[432],[468]],0x532513521502321342402), ([[0],[78],[164],[256],[292],[306],[432],[442]],0x752712741461631765601746764130), ([[0],[11],[172],[246],[256],[314],[336],[432]],0x532513361671746704342463643), ([[0],[41],[256],[336],[432],[495]],0x543513541504341423402), ([[0],[172],[246],[256],[304],[336],[432]],0x642614631623603432452352532), ([[0],[172],[246],[256],[260],[336],[432]],0x640614631623603352), ([[0],[164],[256],[259],[292],[306],[432],[442]],0x541431423352562672462602746), ([[0],[172],[246],[256],[336],[432],[710]],0x532513503561605342), ([[0],[164],[256],[289],[292],[306],[432],[442]],0x541431423352562672462602746), ([[0],[81],[172],[246],[256],[336],[432]],0x643624604453612), ([[0],[164],[256],[292],[306],[432],[442],[618]],0x431371763756725562502635), ([[0],[159],[172],[246],[256],[314],[336],[432]],0x652615671721742734746704463), ([[0],[172],[246],[256],[336],[381],[432]],0x650615631623603342), ([[0],[164],[256],[292],[306],[432],[442],[696]],0x431371723742452562352502635), ([[0],[172],[214],[246],[256],[336],[432]],0x643614604621652542453), ([[0],[38],[256],[292],[306],[432],[442]],0x652542502635412), ([[0],[172],[246],[256],[336],[411],[432]],0x632613603651605342), ([[0],[164],[256],[306],[432],[442],[516]],0x654624452562615531632402361), ([[0],[172],[246],[256],[290],[336],[432]],0x640614631623603352), ([[0],[164],[256],[306],[432],[442],[709]],0x531523502540524432362642654615402361), ([[0],[172],[246],[256],[336],[432],[740]],0x532513503561605342), ([[0],[164],[256],[306],[432],[442],[739]],0x654604620652615531632361), ([[0],[154],[172],[246],[256],[336],[432]],0x643624604612651541453), ([[0],[164],[256],[306],[432],[442],[685]],0x651605541620632342452504560625615632602431402), ([[0],[164],[256],[306],[432],[442],[505]],0x653523562642654615531402361), ([[0],[172],[246],[256],[274],[336],[432]],0x632613603641624452534352532), ([[0],[8],[150],[254],[264],[344],[440]],0x643624614453602), ([[0],[67],[256],[292],[306],[432],[442]],0x652512502241201635), ([[0],[164],[246],[256],[292],[306],[432],[442]],0x541421432362673463603746), ([[0],[172],[184],[246],[256],[336],[432]],0x643614604453601120230342352543), ([[0],[172],[244],[246],[256],[336],[432]],0x643614604621632453352543542), ([[0],[256],[292],[432],[477]],0x421231301), ([[0],[11],[153],[257],[267],[347],[443]],0x520562642634645614453), ([[0],[78],[172],[246],[256],[336],[432]],0x643624612651645604453), ([[0],[6],[172],[246],[256],[336],[432]],0x643624612651645604453), ([[0],[256],[292],[432],[537]],0x421231301), ([[0],[48],[172],[246],[256],[336],[432]],0x521562642634645604453), ([[0],[54],[256],[292],[306],[432],[442]],0x652542412231352502635), ([[0],[71],[256],[292],[306],[432],[442]],0x652542412231352502635), ([[0],[35],[172],[246],[256],[336],[432]],0x643624604602210130341351453543), ([[0],[256],[292],[432],[567]],0x421231301), ([[0],[41],[256],[292],[306],[432],[442]],0x431423452562352502635), ([[0],[65],[172],[246],[256],[336],[432]],0x643624612651645604453), ([[0],[12],[176],[274],[424],[440],[444],[450]],0x541421432352543564675706640610634750), ([[0],[164],[292],[306],[425],[428],[432],[442]],0x321251542534463674462604726), ([[0],[77],[292],[306],[428],[432],[442]],0x651531501625341), ([[0],[6],[246],[256],[467]],0x310120230231342), ([[0],[6],[246],[256],[491]],0x310120230231342), ([[0],[6],[246],[256],[527]],0x310120230231342), ([[0],[6],[208],[438],[448]],0x210140431430423231342), ([[0],[6],[246],[256],[557]],0x310120230231342), ([[0],[6],[246],[256],[725]],0x310120230231342), ([[0],[88],[248],[264],[296],[302],[483]],0x541531341403410460421620), ([[0],[176],[332],[421],[424],[440],[450]],0x321341423402230260650)]

def co22 : List (List (List ℕ) × ℕ) := [([[0],[160],[248],[256],[258],[264],[296],[483],[537]],0x641451531583865605680836381670720), ([[0],[176],[252],[332],[424],[440],[450]],0x421432403320360650), ([[0],[160],[248],[256],[258],[264],[296],[406],[483]],0x641451531573765605670736371680820), ([[0],[152],[248],[258],[264],[296],[483]],0x540530560534513523620), ([[0],[258],[264],[296],[481],[483]],0x431301350340320342), ([[0],[258],[264],[296],[451],[483]],0x431301350340320250532342), ([[0],[248],[264],[296],[483],[637]],0x530340320352410), ([[0],[248],[258],[264],[296],[483],[685]],0x430420450423462412510), ([[0],[248],[264],[296],[483],[739]],0x521502530320340240452534513531), ([[0],[248],[258],[264],[296],[483],[505]],0x430420450423462412510), ([[0],[188],[332],[424],[440],[450]],0x531301350513521501540), ([[0],[67],[248],[256],[258],[296],[483]],0x532312351563521241261601651620), ([[0],[80],[248],[258],[296],[483]],0x431451501520), ([[0],[39],[332],[430],[440],[450]],0x321251501540), ([[0],[9],[169],[257],[265],[267],[275]],0x652502210140450231), ([[0],[248],[258],[296],[483],[655]],0x532302340350410), ([[0],[248],[258],[296],[475],[483]],0x530320340342510), ([[0],[200],[248],[258],[296],[483]],0x531341451453501520), ([[0],[218],[332],[440],[450]],0x421401430), ([[0],[51],[248],[256],[296],[483]],0x543513501520), ([[0],[73],[332],[424],[440],[450]],0x320210250312540), ([[0],[43],[332],[424],[432],[440],[450]],0x320360613621210241260650), ([[0],[176],[332],[424],[440],[450],[620]],0x310321302210250160261642614540), ([[0],[176],[332],[424],[440],[450],[698]],0x210230362653513250261625642614541461540), ([[0],[176],[248],[424],[440],[450]],0x532302350513502541421540), ([[0],[37],[248],[256],[258],[264],[302],[483]],0x761721621241231352701301150570725542462720), ([[0],[176],[332],[412],[430],[432],[440],[450]],0x732713321362653625572703340643760), ([[0],[168],[258],[264],[302],[515]],0x532342453504520210), ([[0],[176],[184],[332],[430],[432],[440],[450]],0x732712231362652635573702240642470714760), ([[0],[35],[176],[430],[440],[450]],0x521541421431351523501540), ([[0],[168],[248],[258],[264],[302],[684]],0x310360620642632352), ([[0],[176],[214],[430],[440],[450]],0x531523502540), ([[0],[168],[248],[258],[264],[302],[504]],0x310360620642632352), ([[0],[69],[176],[430],[440],[450]],0x532513501540), ([[0],[176],[332],[424],[430],[440],[450],[560]],0x210260230271372752745514650), ([[0],[176],[332],[424],[430],[440],[450],[728]],0x210260230342412452271752745514650), ([[0],[176],[278],[424],[430],[440],[450]],0x632302360623612602651521542514650), ([[0],[52],[176],[424],[430],[432],[440],[450]],0x761721261651635641701501130370763643624760), ([[0],[50],[248],[258],[302],[483]],0x543513501520), ([[0],[170],[248],[258],[302],[483]],0x541501524412231342520), ([[0],[176],[424],[430],[434],[440],[450]],0x642652532602513650), ([[0],[176],[404],[424],[430],[440],[450]],0x632653543603514650), ([[0],[176],[374],[424],[430],[440],[450]],0x320240260360653543514650), ([[0],[176],[344],[424],[430],[440],[450]],0x632653543603514650), ([[0],[164],[248],[258],[264],[296],[302],[483]],0x510140470724432570362720), ([[0],[176],[284],[332],[424],[430],[440],[450]],0x520230240470764654370615760), ([[0],[176],[224],[424],[430],[440],[450]],0x632653543603514650), ([[0],[176],[194],[424],[430],[440],[450]],0x620240230360653543514650), ([[0],[164],[176],[424],[430],[440],[450]],0x631653543603524650), ([[0],[75],[248],[258],[264],[302],[483]],0x210140461460624432352), ([[0],[45],[248],[258],[264],[302],[483]],0x410460624432160352620), ([[0],[74],[176],[424],[430],[432],[440]],0x650630635613513561361641643624), ([[0],[44],[176],[424],[430],[440],[450]],0x631653543603524650), ([[0],[2],[178],[334],[426],[432],[434],[442],[452]],0x860610180830630350513341840481874754381725871), ([[0],[58],[176],[332],[424],[430],[432],[440],[450]],0x610631351503130340140480874754380725870), ([[0],[31],[248],[256],[258],[264],[296],[302]],0x650620640610645614631301120251542624472), ([[0],[61],[248],[256],[258],[264],[296],[302],[483]],0x831301361180861641604650851580825542680472820), ([[0],[248],[256],[258],[264],[270],[296],[483]],0x520562635603640470714431351521261672670710), ([[0],[180],[248],[256],[258],[264],[296],[483]],0x310361641604650570745714731763401460670720), ([[0],[240],[248],[256],[258],[264],[296],[483]],0x631641604650570725542412231371763701670720)]

def co23 : List (List (List ℕ) × ℕ) := [([[0],[156],[248],[256],[258],[296],[483]],0x653523312251531501120241560620), ([[0],[168],[248],[256],[264],[455]],0x520542412231351341510451), ([[0],[168],[248],[256],[264],[509]],0x521502542412231351341510451), ([[0],[155],[310],[424],[432],[440]],0x521502510531523542432412401120312), ([[0],[160],[168],[248],[256],[258],[264],[296],[514]],0x760720730782857835630320382843623342473714482), ([[0],[168],[248],[256],[258],[264],[296],[413]],0x651605620210670261671746724762732621710), ([[0],[36],[310],[332],[424],[430],[432],[440]],0x430370310423352720732312351571761120573), ([[0],[248],[256],[258],[264],[296],[336],[483]],0x540520562615470764634631601670726752570710), ([[0],[248],[256],[258],[264],[296],[483],[635]],0x540460624472754705520572715731701760726652560610), ([[0],[248],[256],[258],[264],[296],[483],[683]],0x750745504520572715731701720260652560610), ([[0],[12],[176],[215],[332],[424],[430],[440],[450]],0x631341401643403450360650685826580875765805480726870), ([[0],[6],[248],[256],[258],[264],[296],[483]],0x531563605630613671701150130541670720), ([[0],[65],[160],[168],[248],[256],[264]],0x610640410130120461654615240631), ([[0],[168],[248],[256],[264],[443],[483]],0x543514463531604450560510543620), ([[0],[66],[176],[332],[424],[430],[432],[440],[450]],0x863613601351501130140480874754380725870), ([[0],[12],[155],[240],[246],[260],[268],[278],[495]],0x720230372712710741481824781261462851), ([[0],[87],[176],[332],[424],[430],[432],[440],[450]],0x861601631180831351503340841480874754380725870), ([[0],[176],[207],[332],[424],[430],[432],[440],[450]],0x620632352503230340240480874754380715870), ([[0],[176],[297],[332],[424],[430],[432],[440]],0x730350340320453523362602270742754573715), ([[0],[176],[332],[387],[424],[430],[432],[440],[450]],0x320360623352502240340683843480874754280715870), ([[0],[176],[332],[424],[430],[432],[440],[450],[657]],0x320240482852805830370763643270614760), ([[0],[176],[332],[424],[430],[432],[440],[450],[747]],0x320240482852805804430473714830370763643703270614760), ([[0],[176],[332],[424],[430],[432],[440],[450],[578]],0x653685825842402230370763643270846614760), ([[0],[176],[232],[332],[430],[432],[440],[450]],0x210251571170721702270762752652642735635573760), ([[0],[168],[264],[302],[545]],0x410430423312241), ([[0],[168],[264],[302],[743]],0x410430310341423312241), ([[0],[168],[264],[293],[302]],0x310340410431423), ([[0],[176],[266],[332],[424],[430],[432],[440],[450]],0x532362602230503340682240842480874754380715870), ([[0],[176],[332],[424],[430],[432],[440],[450],[536]],0x832852502342402230805473714830370763643703270614760), ([[0],[176],[332],[424],[430],[432],[440],[450],[716]],0x842852502402230875837370763643270614760), ([[0],[176],[332],[424],[430],[432],[440],[450],[675]],0x320240482852805830370783867270846614760), ([[0],[176],[332],[424],[430],[432],[440],[450],[608]],0x653685825842402230370763643270846614760), ([[0],[176],[332],[424],[432],[435],[440],[450]],0x543514421423403362603302350540520564524470724624472270760), ([[0],[176],[332],[405],[424],[432],[440],[450]],0x543524402250532513521572270760), ([[0],[176],[332],[345],[424],[432],[440],[450]],0x543513521574734703350523563625572704760), ([[0],[176],[225],[332],[430],[432],[440],[450]],0x730350320523502260642614760), ([[0],[165],[176],[332],[430],[432],[440],[450]],0x730340310413351571701761641624760), ([[0],[74],[248],[258],[264],[302],[483]],0x410130160460624432352620), ([[0],[44],[248],[258],[264],[296],[302],[483]],0x510130140470724432570362720), ([[0],[45],[176],[424],[430],[440],[450]],0x610140130631653543341451524), ([[0],[15],[161],[425],[439],[445],[447]],0x643613341604403430360643453523), ([[0],[5],[160],[248],[296]],0x320210130341421), ([[0],[208],[424],[430],[432],[440]],0x532513512541501), ([[0],[248],[256],[258],[264],[330],[483]],0x321302350563341643461654625605610), ([[0],[248],[256],[258],[296],[483],[485]],0x542412261631641654625605510), ([[0],[248],[256],[258],[296],[483],[520]],0x652615605631603621241452340450510), ([[0],[248],[256],[258],[296],[483],[689]],0x542412261631641654625605510), ([[0],[248],[256],[258],[296],[483],[700]],0x652615605621241452602631643604450510), ([[0],[248],[256],[258],[296],[483],[622]],0x620652615641631643604450605510), ([[0],[160],[168],[248],[256],[258],[264],[296],[544]],0x760720730726320372782857835843473714735), ([[0],[168],[248],[256],[258],[264],[296],[742]],0x650610620615621210261671746724762732), ([[0],[168],[248],[256],[258],[264],[292],[296]],0x750710720715721210271761746624632), ([[0],[176],[424],[430],[432],[440],[537]],0x610641140451461654625605524532513), ([[0],[176],[424],[430],[432],[440],[450],[597]],0x541471761764726524706652532513650), ([[0],[176],[424],[430],[432],[440],[717]],0x641601140451461654625605524532513), ([[0],[176],[332],[430],[432],[440],[450],[502]],0x741701461160671746726706752745735624524462650), ([[0],[176],[332],[407],[430],[432],[440],[450]],0x310351571170731763753703653643725625403572470714760), ([[0],[176],[332],[430],[432],[440],[450],[736]],0x751541471761726752745524462706735650), ([[0],[176],[332],[377],[430],[432],[440],[450]],0x531301571170731763753703725653625572643403470714760), ([[0],[176],[332],[430],[432],[440],[450],[706]],0x751541471761756745524462706735703360613650)]

def co24 : List (List (List ℕ) × ℕ) := [([[0],[176],[406],[424],[430],[432],[440]],0x530360650635543523403410514150521562632602531361643614), ([[0],[176],[376],[424],[430],[432],[440],[450]],0x543523514561521572732702635503473714370763643703614760), ([[0],[176],[346],[424],[430],[432],[440]],0x530360650635543523403410514150521562632602531321635643614), ([[0],[43],[160],[168],[248],[256],[302]],0x632652635643413401), ([[0],[76],[176],[310],[432],[440],[450]],0x642602240432362613601650), ([[0],[46],[176],[310],[318],[432],[440]],0x420452250532362613601), ([[60],[169],[249],[259],[265],[303],[484]],0x430460624432352310), ([[0],[3],[172],[240],[246],[260]],0x410450524412401130), ([[150],[416],[428],[434],[436],[444],[454]],0x642614651541524621652532531503), ([[60],[162],[304],[426],[440],[446],[448]],0x530360620240432453513), ([[150],[242],[250],[252],[258],[290],[507]],0x641604610401120251562430650130), ([[240],[242],[248],[262],[280],[469]],0x510120130321251541524431), ([[150],[240],[246],[260],[268],[278],[491]],0x652645605510514401130320340460420531260), ([[150],[246],[260],[268],[278],[305]],0x543403410451504420350513), ([[150],[236],[428],[434],[436],[444],[454]],0x541531561641624524621652532503), ([[0],[161],[303],[425],[439],[445],[447]],0x543513423402260), ([[150],[246],[275],[286]],0x321301), ([[150],[246],[286],[305]],0x321201), ([[150],[158],[246],[254],[286],[313]],0x542412431453514401251532), ([[0],[175],[241],[263],[265],[273]],0x410450510521201230310120), ([[0],[172],[240],[246],[268],[278],[335]],0x620650530563652645514643), ([[0],[35],[172],[240],[246],[268],[278]],0x610640614130361651625451), ([[150],[258],[356],[474]],0x320210231130), ([[180],[258],[356],[474]],0x310120231), ([[150],[286],[355],[444]],0x321201), ([[150],[286],[444],[654]],0x310321201230), ([[150],[286],[444],[672]],0x320210231), ([[210],[258],[356],[474]],0x310120231), ([[150],[248],[254],[322],[444],[535]],0x310140451531523312251524), ([[150],[188],[268],[322],[428],[434]],0x530523512501140450514241), ([[30],[171],[259],[313],[425],[449]],0x431423402410150250), ([[150],[154],[254],[286],[444]],0x310140430413421), ([[150],[214],[248],[254],[286],[322],[444]],0x640610614631351503320240), ([[150],[162],[250],[440],[446]],0x410430413301320), ([[150],[248],[254],[322],[444],[475]],0x310140451531523312251524), ([[150],[248],[254],[322],[444],[499]],0x310140451531523312251524), ([[150],[159],[268],[322],[428],[434]],0x530523512501140241), ([[150],[248],[254],[322],[444],[565]],0x310140451531523312251524), ([[150],[248],[254],[322],[444],[733]],0x310140451531523312251524), ([[150],[248],[254],[283],[322],[444]],0x410150531341423523), ([[0],[159],[257],[263],[295],[301],[423]],0x421231361601301140460650630), ([[150],[158],[248],[254],[286],[313],[322]],0x410451534524562635), ([[0],[48],[286],[328],[468]],0x321341423421402), ([[0],[41],[150],[342],[495]],0x432412431403231), ([[0],[150],[246],[278],[303],[342]],0x542412451504430), ([[0],[150],[172],[213],[246],[278],[342]],0x653523362625642412201230634603350), ([[0],[196],[348],[426],[468]],0x410421231), ([[0],[190],[262],[278],[402],[495]],0x530540514421), ([[0],[150],[262],[278],[303],[402]],0x532543302240412452451504430), ([[0],[150],[246],[262],[402],[579]],0x321352251542531543504), ([[0],[150],[246],[262],[278],[314],[402],[519]],0x721761736603320270732352543473764634413471762706704), ([[0],[150],[172],[213],[262],[278],[402]],0x521541564635603), ([[0],[3],[150],[246],[262]],0x321342413301120), ([[0],[150],[153],[172],[262],[278],[402]],0x531541564625602), ([[60],[167],[249],[419]],0x321302201230), ([[0],[172],[262],[278],[348],[402]],0x430350523342413421452542), ([[150],[246],[262],[402],[438]],0x432412431201140), ([[150],[262],[373],[402]],0x321301120231), ([[150],[262],[402],[702]],0x321201130), ([[0],[172],[246],[262],[402],[408]],0x210140451241521452532241431453543)]

def co25 : List (List (List ℕ) × ℕ) := [([[150],[246],[262],[402],[534]],0x431321201240412140432), ([[150],[246],[262],[402],[594]],0x410120241432), ([[150],[246],[262],[402],[474]],0x420432312341201140), ([[150],[246],[262],[402],[564]],0x431321201240432412140), ([[150],[246],[262],[402],[624]],0x432412201140), ([[150],[186],[318],[432],[446]],0x431401430423302301), ([[0],[150],[172],[205],[246],[262],[402]],0x541534513531321201240523362342563564462634), ([[0],[150],[172],[246],[262],[295],[402]],0x320210231342453564), ([[0],[150],[172],[175],[246],[262],[402]],0x420210231352563462634), ([[0],[150],[172],[235],[246],[262],[402]],0x653543523312201240462634), ([[0],[150],[172],[246],[262],[325],[402]],0x320210231342453564), ([[0],[56],[150],[172],[246],[262],[402]],0x542514512521231302340351561541564463614), ([[0],[33],[196],[306],[328],[426],[442]],0x310340463653615521), ([[0],[5],[155],[177],[267]],0x310321302340), ([[150],[246],[438],[497]],0x321301120), ([[0],[150],[172],[314],[341],[402]],0x542502210412231301451), ([[0],[150],[246],[278],[303],[402]],0x542412451504430), ([[0],[150],[172],[213],[246],[278],[402]],0x321241431463623462652635361603350), ([[0],[150],[172],[314],[402],[712]],0x542502402210231301510541), ([[0],[150],[172],[314],[383],[402]],0x542502402210231301410451), ([[0],[73],[150],[172],[246],[278],[402]],0x653645524532615512501160), ([[0],[150],[172],[246],[278],[373],[402]],0x643624652542413421614451504560), ([[150],[158],[254],[286],[322],[410],[512]],0x542534503520210562261564), ([[150],[158],[183],[254],[286],[322],[410]],0x610130360640654635623625), ([[0],[3],[150],[172],[246],[260]],0x410450534413401120), ([[0],[5],[155],[177],[265],[297]],0x310321302250352502510140430530), ([[0],[153],[339],[355],[447]],0x431401420210301140), ([[0],[48],[286],[468],[604]],0x431423302312), ([[0],[41],[342],[495],[616]],0x431423302312), ([[0],[280],[342],[495],[616]],0x432412231302413), ([[0],[190],[342],[495],[616]],0x432412231302413), ([[0],[175],[286],[350],[604]],0x421201130), ([[0],[172],[246],[342],[579],[616]],0x421432312251341403451), ([[0],[172],[246],[342],[519],[616]],0x421432312251341403451), ([[0],[172],[213],[278],[342],[616]],0x531523312251542402230), ([[0],[153],[172],[278],[342],[616]],0x532513321251541401130), ([[0],[14],[196],[235],[350],[378],[442],[468]],0x753523513572561675726742432302), ([[0],[3],[199],[381],[445],[455],[471]],0x430423352502230362612543463614401), ([[0],[5],[16],[246],[278],[370],[402],[481]],0x521501540524532573241462705201564614604410130230370710), ([[0],[14],[196],[350],[375],[442],[468]],0x654614651625642634403420), ([[0],[156],[260],[289],[292],[416]],0x310120321251541504532530320), ([[0],[14],[156],[175],[292],[384],[416],[495]],0x753715541564605713634413741461674701706160630340460634614635423352), ([[0],[150],[182],[322],[336],[371]],0x532342402210231342251403310351), ([[0],[196],[378],[452],[468],[586]],0x532503320520240342403410421251), ([[0],[14],[196],[350],[378],[452],[468],[616]],0x751735531723362602612271731361743463), ([[0],[14],[196],[365],[378],[452],[468]],0x651605620642432601120231), ([[0],[14],[196],[378],[452],[468],[694]],0x540520532342463624614421452502514512501120261), ([[0],[14],[164],[196],[350],[424],[442],[468]],0x730723342473763706620352250512), ([[0],[14],[69],[260],[292],[328],[416],[509]],0x761756645674736713321251625502), ([[0],[150],[191],[444],[454]],0x430320310341410421), ([[0],[150],[322],[371],[444]],0x430420410421210231), ([[150],[162],[444],[468]],0x321302210), ([[60],[241],[289],[381],[492]],0x410120230312), ([[240],[288],[380],[389],[491]],0x432402230430310), ([[150],[444],[468],[702]],0x321201130), ([[0],[33],[244],[260],[292],[384],[495]],0x510140450530563615524), ([[0],[244],[260],[292],[333],[384],[495]],0x540430350520562615641431453513), ([[150],[444],[468],[594]],0x321301120231), ([[150],[373],[444],[468]],0x321302210231), ([[60],[167],[431],[455]],0x320312201230)]

def co26 : List (List (List ℕ) × ℕ) := [([[0],[3],[244],[260],[292],[384],[495]],0x510140450530563625612241451524), ([[0],[5],[16],[260],[278],[314],[370],[481]],0x765736653605640674726634704430350573703410150520702570710), ([[0],[3],[150],[336],[364],[444],[468]],0x642634453413613351301120), ([[0],[5],[16],[246],[278],[314],[370],[481]],0x651601650625632673541706501130520530370710), ([[0],[3],[150],[336],[364],[454],[468]],0x543413403460654615531301120), ([[30],[153],[257],[289],[325],[381],[492]],0x432312402201250510140450524562605), ([[150],[254],[286],[322],[357],[378],[489]],0x610140451504430640420432453513561645634453), ([[0],[153],[257],[289],[325],[381],[492]],0x651605625542504501410130), ([[150],[155],[291],[327],[383],[431]],0x542402410130320210), ([[0],[250],[330],[388],[478]],0x432312302), ([[150],[256],[336],[364],[428],[454],[517]],0x632352312642412401), ([[60],[290],[326],[382],[430],[507]],0x531341301350520210140), ([[150],[256],[336],[364],[447],[454]],0x541504410421432352312), ([[240],[281],[350],[468]],0x210130321), ([[150],[223],[256],[364],[428],[454]],0x542534413321402), ([[60],[162],[268],[348],[440]],0x432403420412), ([[150],[256],[336],[364],[428],[454],[482]],0x632352312642412401), ([[150],[256],[336],[364],[417],[428],[454]],0x632342312412451524512501), ([[150],[256],[336],[387],[428]],0x321341423412401), ([[0],[177],[240],[378],[442],[468]],0x321341453504410), ([[150],[256],[336],[364],[428],[454],[686]],0x632352312642612601640), ([[150],[256],[336],[357],[364],[428],[454]],0x321351523342452412564512501), ([[0],[161],[267],[347],[439]],0x432403420412), ([[150],[245],[313],[369],[447],[494]],0x541531301340421), ([[0],[164],[175],[196],[270],[442]],0x541524532302), ([[0],[164],[196],[270],[350],[355],[378],[442],[468]],0x652615531523632382802342482872752735713452), ([[0],[196],[205],[270],[350],[468]],0x431351321401420210241451521501520240452), ([[150],[182],[286],[322],[336],[371]],0x521241431351451201502150), ([[0],[164],[196],[270],[350],[378],[415],[442],[468]],0x652615631623532382802342482872867736713462685), ([[0],[164],[196],[235],[270],[306],[350],[442]],0x741754725732562632302360), ([[0],[164],[196],[270],[306],[442],[586]],0x653625542534513523302342462), ([[0],[196],[265],[270],[350],[442],[468]],0x321361341401420462612601210241461651605520), ([[0],[164],[196],[270],[350],[378],[442],[445],[468]],0x751725731723532382802342472482862672736613), ([[0],[164],[196],[270],[365],[378],[442]],0x643603340463640624612241451420), ([[0],[196],[270],[295],[350],[442],[468]],0x610621241231401430310341461651605530463), ([[60],[159],[263],[295],[301],[345],[419]],0x640624420412612251631603653605520542260), ([[0],[164],[173],[196],[270],[306],[350],[442]],0x632603620632653573745714270723), ([[150],[182],[286],[322],[336],[361],[428]],0x640410160630614631623341401421251562602150), ([[150],[182],[286],[322],[336],[428],[510]],0x520532513341401150561160), ([[150],[182],[286],[322],[336],[428],[690]],0x540410150530514531523341401421261652502160), ([[150],[182],[286],[322],[336],[409],[428]],0x620632613341401160651150), ([[150],[182],[286],[322],[336],[349],[428]],0x640410160630614631623341401421251562602150), ([[30],[176],[250],[282],[318],[332],[406]],0x630623352613503520542510160120602620), ([[30],[161],[193],[297],[303],[347],[439]],0x621201160641651625642634452502532302360613), ([[150],[286],[402],[604]],0x321301320), ([[0],[164],[196],[235],[350],[378],[442],[468]],0x753513503510130561675726742432302340), ([[0],[196],[350],[378],[468],[586]],0x420410431351), ([[0],[196],[350],[365],[378],[468]],0x520510541431), ([[0],[180],[440],[600]],0x310120), ([[0],[48],[196],[350],[468],[604]],0x541524432402412), ([[0],[41],[278],[402],[495],[616]],0x541534423403413), ([[0],[196],[348],[468],[604]],0x432413421231301320), ([[0],[190],[278],[402],[495],[616]],0x532513312341403420342453514), ([[0],[175],[196],[350],[604]],0x421201130), ([[0],[172],[246],[402],[579],[616]],0x421432312251341403451), ([[0],[172],[246],[402],[519],[616]],0x421432312251341403451), ([[0],[172],[213],[278],[402],[616]],0x531523312251542402230), ([[0],[153],[172],[278],[402],[616]],0x532513321251541401130), ([[0],[73],[172],[246],[278],[402],[616]],0x543523362542564615641614401150624), ([[0],[172],[246],[278],[348],[402],[616]],0x643603350523640613513512261541461)]

def co27 : List (List (List ℕ) × ℕ) := [([[0],[172],[246],[278],[402],[438],[616]],0x653603340423650613413412261451561), ([[0],[172],[246],[278],[373],[402],[616]],0x632643614612352512261251531543403450), ([[0],[172],[246],[278],[402],[408],[616]],0x653603340423650613413510412251451561541461), ([[150],[254],[410],[512],[624]],0x431403320210140231), ([[0],[164],[196],[442],[468],[604],[704]],0x651645541524512624241402432403360610261), ([[150],[186],[326],[432],[624]],0x310321302201240), ([[150],[183],[254],[410],[624]],0x410120130320240312), ([[0],[164],[196],[306],[333],[350],[604]],0x643423352512402502450540410241), ([[30],[176],[250],[406],[620]],0x410120130321241302), ([[0],[33],[164],[196],[306],[442],[604]],0x520512510541431453564513301461), ([[0],[164],[196],[365],[442],[468]],0x543513541341403450524502532320), ([[150],[252],[444],[474]],0x320210), ([[150],[245],[319],[434]],0x321301), ([[0],[11],[153],[199],[257],[325],[498],[506]],0x521541534463523504420432302250502570), ([[0],[164],[410],[429],[468]],0x420430413432321), ([[0],[159],[164],[306],[410],[476]],0x320210140312241451), ([[0],[164],[339],[410],[468]],0x320210140421231), ([[150],[396],[428],[598]],0x321201230130), ([[150],[377],[396],[428]],0x321302210310321), ([[0],[188],[235],[246],[487]],0x430320210), ([[0],[153],[410],[442],[476]],0x430310120), ([[0],[2],[7],[162],[250]],0x431321241402230), ([[0],[2],[12],[440],[450],[579]],0x542514504430), ([[0],[2],[12],[176],[440],[450],[609]],0x652632653615605540), ([[0],[2],[12],[98],[440],[450]],0x521532503540), ([[0],[2],[12],[424],[450],[458],[613]],0x542504564604430463614423352), ([[0],[2],[12],[314],[424],[450],[458]],0x653625605630350540534513524462), ([[0],[2],[8],[20],[250],[266],[485],[507]],0x521561635573231261602641), ([[0],[2],[12],[105],[424],[440],[450],[458]],0x320310340460624472160650), ([[0],[12],[159],[246],[260],[314],[487]],0x543523312342403360), ([[0],[5],[160],[248],[264],[505]],0x510530543413301120230), ([[0],[12],[246],[260],[487],[495],[701]],0x650625502240615531), ([[0],[12],[176],[424],[440],[450],[458],[609]],0x751721752735705763540), ([[0],[12],[176],[271],[424],[450],[458]],0x542432312514341461403350), ([[0],[12],[159],[172],[246],[314],[487]],0x430453524502240412460), ([[0],[12],[176],[224],[424],[450],[458]],0x653615605630320250350540534514461), ([[0],[12],[164],[176],[424],[450],[458]],0x652615605620230350250540524514461), ([[0],[12],[176],[424],[450],[458],[553]],0x541504564604620240430463413351), ([[0],[12],[176],[424],[450],[458],[463]],0x541504564604620240430463413351), ([[0],[153],[457],[494]],0x321201), ([[60],[324],[468],[505]],0x321301120), ([[0],[151],[323],[467]],0x321201230), ([[150],[155],[327],[496]],0x321201130), ([[150],[322],[466],[626]],0x210130321), ([[150],[254],[322],[364],[466]],0x431421201240), ([[150],[198],[322],[428],[491]],0x431403320240), ([[60],[162],[304],[440],[503]],0x430413321241), ([[0],[164],[256],[442],[468],[505]],0x542512241432453402413451), ([[150],[251],[322],[428],[491]],0x420230340413), ([[60],[168],[310],[446],[509]],0x421231341403), ([[60],[151],[323],[429],[492]],0x430413321241), ([[0],[164],[425],[442],[468],[505]],0x432412402210251532342453513341451), ([[30],[155],[459],[496]],0x321201130), ([[150],[355],[454],[491]],0x320210130), ([[150],[254],[322],[444],[466]],0x210241431240), ([[150],[428],[491],[718]],0x321201130), ([[0],[84],[246],[314],[458],[495]],0x531521501130341421542), ([[150],[243],[254],[322],[466]],0x421432302340), ([[150],[254],[273],[322],[466]],0x421431301340), ([[150],[245],[254],[322],[466]],0x320342412340)]

def co28 : List (List (List ℕ) × ℕ) := [([[0],[164],[303],[442],[468],[505]],0x431403420412251451), ([[150],[347],[428],[491]],0x321302210231), ([[0],[164],[213],[442],[468],[505]],0x430420412432453513321251), ([[60],[176],[250],[318],[462]],0x321342402341), ([[0],[5],[164],[468],[505]],0x321301120241), ([[30],[161],[303],[439],[502]],0x430413321241), ([[0],[161],[303],[439],[502]],0x430413321241), ([[60],[177],[319],[425],[488]],0x321341403420410241), ([[0],[11],[158],[423],[479]],0x320340413321), ([[0],[70],[246],[301],[495]],0x320240412231), ([[0],[164],[175],[364],[378],[442],[460]],0x310340420230312412201130341463423352), ([[0],[164],[235],[364],[378],[442],[460],[468]],0x610671736630370743423352), ([[0],[267],[364],[378],[460],[468]],0x431321352502210241), ([[0],[3],[246],[370],[384],[495]],0x421401201140450534413), ([[0],[164],[297],[364],[378],[460],[468]],0x210240460630613601130341453423452623652), ([[0],[151],[314],[370],[384],[495],[503]],0x542504410120240432413361514561463), ([[0],[153],[246],[370],[384],[495]],0x410120421231352502210), ([[0],[4],[151],[362]],0x321302210), ([[0],[9],[162],[426]],0x321201), ([[0],[48],[164],[364],[442],[460],[468]],0x520562635530360643613), ([[0],[164],[287],[364],[442],[460],[468]],0x510561635530360643623), ([[0],[41],[246],[314],[384],[495],[503]],0x630653645640450524514), ([[0],[164],[197],[364],[442],[460],[468]],0x510561635530360643623), ([[0,30,89,90,120,209,389],[2,61,122,361],[8,67,128,367],[10,69,130,369],[20,79,140,379],[60,299,330,360,390,420,580,659,749],[119,268,298,419,718,748],[131,340,370,400,430],[164,194,224,344,374,404],[170,200,230,350,380,410],[269,348,438,719],[284,314,470,500,554,734]],0xb92ba2a122616426146313919a1a71a67a47651531b499a4a64a566355939a5ab9a69b5a9b6a84a688365a3a376a3ab3b6ab868068a0a18a57876b939637366939434634535044606a4b06b50ba5b1ab81a38926602250603350605a535a3), ([[150],[371],[380],[430],[454]],0x421432413312301340410), ([[0],[244],[384],[495],[562]],0x410120241230342413), ([[0],[164],[215],[364],[444],[468]],0x210251230350523542), ([[0],[153],[244],[246],[384],[495]],0x432352312513301140431503310), ([[0],[164],[444],[468],[719]],0x210140431421231342402), ([[0],[244],[384],[478],[495]],0x310120240412431231), ([[0],[164],[444],[468],[749]],0x210140431421231342), ([[0],[164],[444],[468],[539]],0x210231342240), ([[0],[164],[444],[468],[569]],0x210140421231342), ([[0],[244],[246],[384],[495],[532]],0x543423403310150351), ([[0],[164],[180],[370],[442],[468],[616],[698]],0x310120231351523563645624402270372742732504430370473), ([[0],[164],[180],[357],[370],[442],[468],[616]],0x752765746624502230432352512645614421201140431430342), ([[0],[180],[442],[468],[695]],0x420230340410431), ([[0],[164],[180],[245],[468]],0x321302310341), ([[0],[11],[175],[381],[421],[423],[627]],0x531521532503360623321302250540), ([[0],[248],[378],[495],[604],[628]],0x510541431423312421452), ([[0],[248],[378],[495],[513],[604]],0x321352503540310543), ([[0],[56],[246],[248],[314],[378],[495],[604]],0x621601651645521524502570720412210130), ([[0],[33],[164],[370],[440],[442],[468],[616]],0x651601631623352351503370750521502510140), ([[0],[292],[468],[515],[616]],0x210240430412432130), ([[270],[563],[624]],0x210), ([[210],[276],[600]],0x210), ([[150],[155],[246],[444]],0x320210231), ([[150],[444],[618],[628]],0x321201130302), ([[150],[204],[316],[444]],0x210231302310), ([[0],[11],[175],[241],[479]],0x432412431403), ([[0],[164],[260],[468],[618],[656]],0x421231301140420432352), ([[0],[164],[206],[260],[468],[618]],0x531341401150530523), ([[0],[164],[260],[357],[468],[618]],0x521241401150520532), ([[0],[57],[164],[260],[468],[618]],0x532342402250530513), ([[0],[260],[618],[686]],0x310320), ([[0],[164],[236],[260],[618]],0x410420230421), ([[150],[246],[598],[604]],0x321301120), ([[0],[260],[618],[721]],0x320310321), ([[0],[260],[292],[468],[618],[631]],0x520230530310351541), ([[0],[260],[541],[618]],0x320210)]

def co29 : List (List (List ℕ) × ℕ) := [([[0],[164],[260],[451],[468]],0x421401420412231), ([[0],[260],[271],[618]],0x321301320), ([[0],[181],[260],[292],[468],[618]],0x310340410150520512), ([[150],[246],[604],[624]],0x321201130302), ([[150],[246],[454],[604],[702]],0x431301120403230340), ([[150],[246],[252],[454],[604]],0x421401130402340420), ([[150],[246],[386],[428],[594],[604]],0x542532512342543514501140504), ([[0],[164],[260],[370],[387],[442],[468],[618]],0x754534573743735713321261602640634614), ([[0],[164],[219],[260],[370],[468],[618]],0x521501502530513341461624632532), ([[150],[246],[386],[564],[604]],0x210240432140413431403), ([[0],[164],[260],[370],[468],[618],[746]],0x321351563625512241402460624614), ([[150],[246],[386],[428],[534],[604]],0x210250542532140342), ([[0],[164],[260],[370],[417],[442],[468],[618]],0x754735534573713321261602640624614743), ([[150],[246],[386],[474],[604]],0x210240432140431403), ([[0],[164],[260],[370],[482],[618]],0x321351543251542402450514), ([[0],[152],[314],[378],[428],[602]],0x432352513452504520512), ([[0],[57],[314],[378],[428],[602]],0x310150540524321432320352513), ([[0],[32],[164],[260],[370],[468]],0x532502530523342452514), ([[0],[164],[260],[292],[442],[483],[618]],0x631643654605615351501543520), ([[0],[252],[539],[600]],0x320310), ([[150],[204],[434],[604]],0x321302), ([[60],[324],[505],[552]],0x321201130), ([[0],[248],[259],[542]],0x310320210231), ([[0],[155],[459],[676]],0x321201130), ([[60],[156],[677]],0x210), ([[150],[384],[671]],0x210), ([[240],[564],[701]],0x210), ([[240],[370],[564],[592]],0x320310), ([[240],[293],[370],[487],[564]],0x321301140), ([[0],[57],[440],[442],[685]],0x420430413321241421), ([[150],[389],[671]],0x210), ([[30],[155],[459],[676]],0x321201130), ([[0],[248],[289],[542]],0x310320210231), ([[240],[564],[731]],0x210), ([[0],[5],[164],[440],[685]],0x430410120241), ([[150],[386],[426],[428],[454],[594],[671]],0x410160651641431463351653605625542514460), ([[150],[373],[386],[426],[428],[454],[671]],0x520260612652542564412614401450601160631351521560), ([[60],[167],[373],[443],[445],[471],[688]],0x521261602652542564402604410451160610630350520512561), ([[150],[386],[428],[454],[534],[671]],0x310150541531321352542504350241), ([[150],[386],[403],[428],[454],[671]],0x410150521541431321342453503340450), ([[30],[244],[312],[376],[493],[540]],0x432352503543413451301150521241452), ([[0],[159],[164],[440],[685]],0x430410130341421), ([[150],[474],[671]],0x210), ([[150],[498],[671]],0x210), ([[30],[317],[381],[498],[545]],0x321302341), ([[30],[162],[368],[466],[683]],0x321302341), ([[0],[56],[246],[248],[314],[542]],0x542512501540420210130), ([[0],[33],[164],[440],[442],[685]],0x542514504501410130), ([[0,30,90,120],[2,31,61,91],[14,73,134,373],[34,94,154,214,334,394,543,633],[142,381,442],[152,451],[183,213,273,303,453,459,483,489,507,512,542,572,602,639,651,663,669,681,687,723,741,752],[338,428,528,588,600,637,667,708]],0x730723762756320240753642452625352542543514421632342462563645634), ([[0],[164],[272],[289],[370],[442],[468]],0x541501140431453530310351563523), ([[0],[32],[164],[272],[370],[468]],0x410120250130542421420452514), ([[0],[164],[272],[370],[442],[468],[592]],0x542502532513341421403420260642563360), ([[0],[174],[380],[478],[592]],0x421231342402), ([[0],[10],[155],[378]],0x321201), ([[0],[11],[175],[367],[479],[613]],0x421431351541524512241452504403320250), ([[0],[49],[246],[362],[495],[618]],0x420450520230350513514), ([[0],[164],[279],[292],[386],[442],[468],[602]],0x310341473723362672706630750320250540470321724572271), ([[150],[278],[372],[454],[594],[618]],0x432403312351523521201150541503542540), ([[0],[164],[259],[386],[602]],0x430320420210312241), ([[0],[33],[386],[442],[602]],0x320340240410)]

def co30 : List (List (List ℕ) × ℕ) := [([[0],[11],[175],[397],[479],[613]],0x421431351541524512403320241452504250), ([[0],[49],[182],[246],[314],[336],[618]],0x541504530513534301340413423302240410461160640614), ([[0],[164],[259],[416],[602]],0x430420320210312241), ([[0],[164],[289],[416],[602]],0x430420320210231), ([[0],[159],[182],[314],[618]],0x420410210130321), ([[0],[33],[416],[442],[602]],0x320340240410), ([[0],[11],[175],[273],[479],[613]],0x532342453523512541524512241452504302250), ([[0],[164],[259],[292],[442],[468],[602]],0x431321342452514461601620210521261), ([[0],[6],[170],[265],[608],[667]],0x320340450524514431321342), ([[0],[6],[170],[295],[608],[667]],0x510531130341451524504530430320), ([[0],[33],[442],[602],[661]],0x420410120230310), ([[0],[5],[11],[175],[613],[629]],0x532312251542504514501301130340), ([[0],[6],[170],[265],[608],[624]],0x521541504520534532342), ([[0],[164],[429],[468],[602],[618]],0x321301150520240410421251), ([[0],[6],[474],[608],[624],[632]],0x532502510541140431423352351), ([[0],[6],[182],[448],[474],[608],[624]],0x650620250540514431524531635613321251), ([[0],[6],[271],[602],[618]],0x432403310120240420), ([[0],[6],[33],[170],[608],[624]],0x531301150541524504320250530), ([[0],[164],[236],[602],[618]],0x410420230421), ([[0],[170],[588],[608],[624]],0x410430423413321), ([[0],[6],[170],[608],[624],[727]],0x541531543403420), ([[0],[6],[170],[474],[608],[624],[637]],0x642432302210130361261641654504560630320), ([[0],[6],[246],[482],[495],[602],[618]],0x210240430410130150530360), ([[0],[6],[170],[367],[474],[608],[624]],0x540520562210261160651635534605620420), ([[0],[6],[170],[277],[608],[624]],0x543514531504520), ([[0],[6],[170],[187],[474],[608],[624]],0x540520562210261160651635534605630340420), ([[0],[6],[169],[314],[495],[602],[618]],0x653643403350560625615531), ([[150],[604],[618],[624]],0x321201130230), ([[150],[454],[604],[618],[702]],0x321302310341120240), ([[150],[252],[454],[604],[618]],0x431403420230310), ([[0],[6],[170],[285],[474],[608],[624]],0x542532402302310210261160651635605620), ([[150],[594],[604],[618]],0x321201230312310), ([[0],[6],[170],[363],[608],[624]],0x521201150541534230350504520), ([[0],[6],[63],[170],[608],[624]],0x531301150541524504320250530), ([[0],[6],[17],[170],[474],[608],[624]],0x652615631605630643423), ([[0],[6],[170],[474],[608],[624],[722]],0x643613621301251150541534463504520), ([[0],[6],[170],[272],[474],[608],[624]],0x652542402210261160651635605620), ([[0],[6],[170],[393],[608],[624]],0x521201150541534230350504520), ([[0],[6],[32],[314],[602],[618]],0x430310140450524514321241431), ([[0],[6],[170],[488],[608],[624]],0x520540524412431351532), ([[0],[6],[152],[314],[602],[618]],0x431451534503520240430423), ([[0],[170],[428],[608],[624]],0x410430423413321), ([[0],[6],[170],[398],[608],[624]],0x531341421432453504520), ([[0],[6],[170],[338],[474],[608],[624]],0x520540210241140451534563605620504420), ([[0],[164],[212],[602],[618]],0x420230310321), ([[0],[6],[87],[314],[495],[602],[618]],0x641631653301350150560625624615531431), ([[0],[6],[57],[314],[495],[602],[618]],0x641631301340140460624652615531614431), ([[0],[6],[38],[170],[474],[608],[624]],0x540530563310361160651625524605630430), ([[0],[6],[170],[265],[474],[608]],0x320350520512531321240432352), ([[0],[6],[170],[295],[474],[608]],0x542412532231351503340320), ([[240],[246],[438],[497]],0x321301120320), ([[0],[240],[432],[480]],0x321201130), ([[0],[240],[432],[684]],0x321201130), ([[0],[240],[432],[515]],0x321201130), ([[150],[240],[288],[428],[454],[691]],0x432452534413451524504520532512), ([[150],[240],[288],[428],[454],[511]],0x432452534413451524504520532512), ([[150],[153],[243],[291],[431],[457]],0x543503510130340320), ([[240],[288],[428],[517]],0x210230), ([[180],[252],[332],[440]],0x320210), ([[240],[288],[428],[686]],0x210230)]

def co31 : List (List (List ℕ) × ℕ) := [([[0],[151],[241],[289],[429]],0x430310120), ([[150],[474],[497]],0x210), ([[150],[497],[654]],0x210), ([[60],[156],[503]],0x210), ([[150],[384],[497]],0x210), ([[150],[497],[575]],0x210), ([[0],[153],[319],[457]],0x310120), ([[150],[248],[316],[341],[358],[497]],0x210130320312351341), ([[0],[164],[272],[300],[371],[442]],0x532302350513520240452), ([[0],[178],[246],[356],[706]],0x310340423321341140), ([[150],[155],[321],[502]],0x320210), ([[30],[155],[321],[502]],0x320210), ([[150],[291],[316],[454]],0x210130), ([[60],[158],[324],[462]],0x310120), ([[150],[261],[316],[454]],0x210130), ([[150],[389],[497]],0x210), ([[150],[419],[497]],0x210), ([[0],[87],[178],[246],[314],[356],[495]],0x632613321302250532342512261), ([[0],[32],[164],[272],[300],[442],[468]],0x654615541504430453524413461), ([[150],[432],[442],[531],[624]],0x420210231), ([[150],[202],[432],[442],[624]],0x430320312), ([[30],[157],[439],[449],[601]],0x431321302), ([[0],[11],[150],[164],[468],[624]],0x430450510130320312341), ([[0],[78],[256],[314],[328],[495],[626]],0x531341403360650520563613641421), ([[30],[155],[447],[629]],0x320210231), ([[0],[57],[246],[328],[626]],0x432402410130341), ([[150],[432],[442],[496],[624]],0x420210231), ([[150],[432],[442],[472],[624]],0x420210231), ([[150],[157],[439],[449],[601]],0x431321302), ([[0],[155],[447],[629]],0x321201), ([[60],[242],[252],[324],[622]],0x431301120), ([[150],[255],[432],[442],[624]],0x430320312241431321), ([[150],[432],[442],[624],[670]],0x320210241), ([[150],[432],[442],[624],[652]],0x320210241), ([[150],[353],[432],[442],[624]],0x430320312), ([[150],[245],[468],[624]],0x310120), ([[0],[3],[150],[442],[624]],0x432403410120), ([[0],[150],[301],[442],[624]],0x431403420210), ([[0],[150],[271],[442],[624]],0x431403420210241), ([[0],[84],[150],[440]],0x321302), ([[150],[241],[428],[448],[454],[610]],0x420410412451120231), ([[0],[158],[162],[249],[278],[432],[442]],0x532302350543514564), ([[0],[158],[162],[278],[432],[442],[448]],0x620642640634413453), ([[0],[61],[246],[256],[316],[320],[350]],0x410431130361653623), ([[0],[162],[164],[278],[432],[442],[505]],0x543403310361641463654635623), ([[0],[158],[162],[278],[468],[594]],0x531503540420), ([[0],[7],[158],[162],[278],[432],[442]],0x410450514421564130), ([[0],[66],[158],[162],[164],[278],[432],[442]],0x510560615541521675130), ([[150],[154],[424],[434],[436],[460]],0x420450520230542514), ([[0],[151],[158],[162],[468]],0x430410120), ([[0],[158],[278],[432],[468],[594]],0x521502540430), ([[0],[12],[176],[424],[444],[450],[513]],0x321362652635532503340540410460634341463), ([[0],[12],[176],[184],[424],[444],[450]],0x421432362642643604450650510530451534543), ([[0],[12],[35],[176],[424],[444],[450]],0x643623642604450650510520542), ([[0],[176],[267],[424],[444]],0x432312201), ([[0],[12],[176],[424],[444],[450],[682]],0x652532635503540410430310360620632312341463), ([[0],[12],[176],[424],[444],[450],[634]],0x652532635503540524462460410310432632312634341463), ([[0],[12],[176],[335],[424],[444],[450]],0x642632643604650625532530510410342542451534543), ([[0],[12],[50],[176],[424],[444],[450]],0x650510540460634623620), ([[0],[12],[176],[199],[424],[444],[450]],0x540510530460624630310360632)]

def co32 : List (List (List ℕ) × ℕ) := [([[0],[12],[176],[424],[444],[450],[528]],0x640620250540430360623342410452650562), ([[0],[12],[176],[350],[424],[444],[450]],0x650510540460624632630), ([[0],[12],[176],[424],[444],[450],[691]],0x540410430350523562560), ([[0],[12],[176],[424],[444],[450],[649]],0x540410430350523560610562), ([[0],[12],[176],[424],[444],[450],[667]],0x643623342604430413361623603410452650562), ([[0],[82],[155],[316]],0x310120), ([[0],[155],[439],[447]],0x321301), ([[30],[265],[303],[441],[484]],0x430423412320210401130), ([[150],[252],[428],[454],[527]],0x432413402321230302310341241410), ([[150],[198],[252],[428],[454]],0x431421432301340403420412312120), ([[30],[161],[263],[439],[465]],0x431301340420432413421402302120), ([[0],[78],[246],[260],[266],[312],[495]],0x632342602650635413351503615641), ([[150],[438],[738]],0x210), ([[150],[438],[648]],0x210), ([[150],[198],[428],[438]],0x320210231), ([[150],[251],[428],[438]],0x321301), ([[0],[164],[166],[422],[425],[428],[442],[468]],0x761746634453741754504420), ([[150],[438],[636]],0x210), ([[0],[164],[166],[395],[422],[428],[442],[468]],0x543513514561675736361643423452502641), ([[0],[164],[166],[365],[422],[428],[442],[468]],0x543513514561675736361643423402470760716452502641), ([[0],[246],[260],[266],[547]],0x410120231341), ([[0],[41],[166],[422],[428],[442],[468]],0x650620642612631645534413421402), ([[0],[164],[166],[335],[422],[428],[442],[468]],0x651531563675736643423452502503320), ([[0],[164],[422],[428],[710]],0x432403412), ([[0],[164],[166],[305],[422],[428],[468]],0x520542402460630310432413361), ([[0],[53],[260],[266],[312],[314],[495]],0x420462604610634150413351561), ([[0],[164],[166],[275],[422],[428],[468]],0x520542402460630432413310361), ([[0],[164],[166],[422],[428],[740]],0x531543423452402504), ([[0],[7],[164],[166],[422],[428]],0x543413351503421251), ([[0],[66],[164],[166],[422],[428],[468]],0x530563603610643413421120261), ([[0],[164],[166],[245],[422],[428],[468]],0x520562642602432413630310361), ([[0],[166],[422],[428],[506]],0x321241431321301342403), ([[0],[246],[260],[266],[517]],0x410120231341), ([[30],[161],[439],[449]],0x321201230), ([[0],[214],[260],[436],[495]],0x321302210130341), ([[150],[268],[371],[444],[454]],0x431321301340420), ([[150],[268],[428],[444],[491]],0x320240412340), ([[0],[152],[164],[252],[428],[442]],0x540524520512531), ([[0],[164],[166],[252],[428],[442],[468],[585]],0x741451754564675736723362642724402726602), ([[0],[164],[166],[252],[442],[468],[724]],0x651541564635625502), ([[0],[164],[166],[252],[442],[468],[694]],0x651541564635641634623302), ([[0],[164],[166],[252],[428],[442],[468],[634]],0x741451754564675736723362642724402726602), ([[0],[161],[166],[252],[428],[468]],0x543413421402), ([[0],[166],[252],[428],[468],[604]],0x432352513301), ([[0],[166],[252],[428],[468],[574]],0x432352513301), ([[0],[166],[252],[428],[444],[468]],0x542514531301501520), ([[0],[164],[252],[428],[442],[451]],0x430413410451524), ([[0],[155],[257],[447]],0x321301), ([[0],[166],[287],[428],[442],[444],[468]],0x652615601640634453513631301), ([[0],[41],[244],[246],[260],[312],[495]],0x432463603650645452504625612), ([[0],[166],[348],[444],[468]],0x432413321241401420), ([[0],[166],[444],[468],[647]],0x310321241340342), ([[0],[166],[408],[428],[442],[444],[468]],0x652605530360640620634453623352513301), ([[0],[166],[428],[438],[444],[468]],0x210241432352), ([[0],[166],[428],[442],[444],[468],[737]],0x432352412503510521201541564), ([[0],[166],[428],[444],[468],[598]],0x210231352542), ([[0],[166],[175],[428],[442],[444],[468]],0x521201240462634453513301), ([[0],[166],[355],[428],[442],[444],[468]],0x310351543463604610651501520210251625), ([[0],[166],[444],[468],[719]],0x432312241401301340), ([[0],[166],[444],[468],[749]],0x430310321201240432342)]

def co33 : List (List (List ℕ) × ℕ) := [([[0],[166],[428],[442],[444],[468],[539]],0x510541504530523342560412201401460), ([[0],[166],[428],[442],[444],[468],[569]],0x210241432352503510541401460564), ([[0],[166],[428],[444],[468],[491]],0x543413351521201401450), ([[0],[166],[444],[468],[665]],0x432312241301340), ([[0],[166],[428],[444],[468],[628]],0x542532312201), ([[0],[162],[166],[428],[444],[468]],0x541524412231302502510), ([[0],[166],[428],[444],[461],[468]],0x543513341421201501540), ([[0],[166],[444],[468],[485]],0x432312241301340), ([[0],[3],[169],[431],[445],[447],[471]],0x530523312513520562642512501140460634413401), ([[0],[73],[166],[428],[444],[468]],0x320342413351451), ([[0],[166],[373],[428],[442],[444],[468]],0x652605530320260640634423352513301), ([[0],[166],[428],[442],[444],[468],[594]],0x654504420250530523342412201560), ([[0],[166],[305],[428],[444],[468]],0x542514521231352531301), ([[0],[166],[215],[428],[444],[468]],0x542514521231352342531301), ([[0],[166],[428],[442],[444],[468],[702]],0x654504420560260630642412201), ([[0],[155],[166],[428],[444],[468]],0x531341423302), ([[0],[166],[428],[442],[444],[468],[624]],0x654504420250530523342412201560), ([[0],[166],[421],[428],[444],[468]],0x542514531301501520), ([[0],[166],[331],[428],[442],[444],[468]],0x420460620230352513301), ([[0],[5],[166],[428],[444],[468]],0x531341423302), ([[0],[151],[166],[428],[442],[444],[468]],0x410460610130351523302), ([[0],[41],[246],[274],[312],[495]],0x530320250540514431534513), ([[0],[166],[348],[354],[468]],0x421231341401423420), ([[270],[491],[726]],0x210), ([[0],[166],[354],[408],[442],[468]],0x520240450510521231351501532), ([[0],[166],[354],[428],[438],[468]],0x310321342453), ([[0],[166],[354],[428],[468],[598]],0x310321352543), ([[0],[166],[175],[354],[442],[468]],0x430450530320210231523), ([[0],[274],[495],[579]],0x321301), ([[270],[491],[654]],0x210), ([[0],[246],[274],[495],[519]],0x210130340320240), ([[0],[166],[354],[428],[468],[491]],0x310321241401450452), ([[0],[166],[354],[468],[665]],0x421231301340342), ([[0],[166],[354],[428],[468],[628]],0x543523342412431301401450), ([[0],[162],[166],[354],[428],[468]],0x420432403350510453513), ([[0],[166],[354],[428],[461],[468]],0x310321251501540542), ([[0],[166],[354],[468],[485]],0x421231301340342), ([[0],[166],[305],[354],[428],[468]],0x542412251541401531523), ([[0],[166],[215],[354],[468]],0x321341401420230423), ([[0],[155],[166],[354],[428],[468]],0x432413451402), ([[0],[150],[263],[440]],0x321301), ([[0],[151],[170],[448],[474],[503]],0x431403310351140420), ([[0],[54],[170],[445],[448],[474]],0x431451504520), ([[0],[35],[243],[308],[489]],0x430420210), ([[0],[65],[240],[243],[308],[489]],0x321251502501540130), ([[0],[170],[247],[445],[474]],0x410430320), ([[0],[68],[170],[445],[474]],0x420430310), ([[0],[9],[170],[445],[474]],0x420430310), ([[0],[5],[33],[240],[308],[324]],0x310341401120250), ([[0],[9],[156],[175],[423]],0x420230210140421402430310), ([[0],[88],[265],[303],[319]],0x210230340410), ([[0],[9],[159],[175],[250],[423]],0x542412504530310), ([[0],[4],[9],[216],[244],[312],[328]],0x632613321241342452502), ([[0],[9],[175],[186],[423]],0x430320420210), ([[0],[9],[78],[312]],0x321301), ([[0],[9],[175],[440]],0x320210), ([[0],[9],[175],[366],[423]],0x430420320210), ([[0],[9],[175],[271],[423]],0x430320420210), ([[0],[9],[156],[244],[312]],0x321341401), ([[0],[4],[9],[186],[244],[312],[328]],0x632613321241342452502)]

def co34 : List (List (List ℕ) × ℕ) := [([[0],[4],[9],[73],[244],[312]],0x532312241452502), ([[0],[4],[9],[244],[252]],0x421231342402), ([[0],[5],[159],[423],[481]],0x421401130340410), ([[0],[4],[9],[244],[421]],0x432412401), ([[0],[9],[48],[312]],0x321301), ([[0],[9],[175],[410]],0x320210), ([[0],[159],[423],[511]],0x310120230310), ([[0],[159],[423],[541]],0x310120230320231), ([[0],[159],[423],[457]],0x320210231130), ([[0],[4],[9],[244],[312],[373]],0x521231542342402), ([[0],[4],[9],[244],[312],[702]],0x521231542342402), ([[0],[4],[9],[244],[312],[328],[545]],0x652615621231632342402), ([[0],[9],[175],[276],[423]],0x430320210), ([[0],[9],[50],[175]],0x320310), ([[0],[9],[175],[350]],0x320210), ([[0],[9],[175],[423],[721]],0x430420210), ([[0],[9],[175],[423],[487]],0x430320210), ([[0],[4],[9],[312],[493],[624]],0x521502540430), ([[0],[4],[9],[244],[312],[328],[515]],0x651605620632342402), ([[0],[9],[175],[312],[479]],0x421431301), ([[0],[9],[175],[282],[479]],0x421431301), ([[0],[9],[175],[252],[423]],0x430420210), ([[0],[9],[175],[222],[479]],0x421431301), ([[0],[9],[175],[192],[479]],0x421431301), ([[0],[5],[159],[175],[416],[423]],0x510530310140421), ([[0],[9],[167],[312]],0x321301), ([[0],[159],[175],[506]],0x320210231302), ([[0],[9],[175],[423],[686]],0x320210340420), ([[0],[9],[175],[423],[517]],0x430320210), ([[0],[8],[17],[153],[457]],0x321301340), ([[0],[67],[303],[319],[484]],0x410421201230312201), ([[0],[5],[159],[175],[381],[479]],0x432302340453504514), ([[0],[5],[159],[175],[423],[745]],0x410430310150521), ([[0],[9],[175],[230]],0x320210), ([[0],[159],[175],[680]],0x310320312201230), ([[0],[159],[175],[423],[751]],0x430420310341), ([[0],[159],[175],[423],[547]],0x420410130340341), ([[0],[4],[9],[244],[312],[328],[743]],0x652615621231342642402), ([[0],[9],[170],[175]],0x320310), ([[0],[9],[175],[613]],0x320210), ([[0],[9],[175],[423],[553]],0x430420210), ([[0],[9],[175],[423],[463]],0x430320210), ([[0],[4],[9],[244],[312],[328],[414]],0x651605620632342402), ([[0],[9],[73],[175],[423]],0x420430310), ([[0],[5],[67],[240],[308],[324]],0x310341401120250), ([[0],[159],[175],[177],[423]],0x410420210130), ([[0],[9],[159],[175],[357],[423]],0x520230342403450530310), ([[0],[9],[175],[423],[447]],0x430320210), ([[0],[5],[159],[175],[386],[423]],0x510530310140421), ([[0],[159],[175],[423],[476]],0x310320210140), ([[0],[9],[159],[175],[423],[656]],0x420230352503540430310), ([[0],[9],[175],[423],[577]],0x430320210), ([[0],[5],[159],[175],[423],[715]],0x410430310150521), ([[0],[159],[175],[423],[500]],0x320310210140), ([[0],[159],[175],[423],[674]],0x310120320342241402430310341), ([[0],[159],[175],[423],[607]],0x320210231302340310341), ([[0],[4],[9],[244],[293],[312],[328]],0x642614421231432352502), ([[0],[9],[159],[175],[314],[423]],0x520230342403530310), ([[0],[9],[159],[175],[224],[423]],0x520230342403450530310), ([[0],[9],[164],[175],[423]],0x420430310)]

def co35 : List (List (List ℕ) × ℕ) := [([[0],[4],[9],[114],[244],[312],[328]],0x631603320342452502), ([[0],[5],[14],[249],[317]],0x320342412), ([[0],[9],[88],[175]],0x320310), ([[0],[4],[151],[170],[448],[713]],0x420452534503520210), ([[0],[4],[170],[211],[474],[713]],0x543523513312301340420), ([[0],[166],[307],[470],[709]],0x410421231), ([[0],[51],[312],[493],[589]],0x420412231), ([[0],[166],[277],[470],[709]],0x410421231), ([[0],[9],[166],[470],[709]],0x420412231), ([[0],[68],[166],[470],[709]],0x420412231), ([[0],[166],[247],[470],[709]],0x410421231), ([[0],[4],[154],[170],[448],[517],[713]],0x631643654615635513521502), ([[0],[4],[151],[312],[493],[589]],0x532502542402430302210), ([[0],[166],[303],[470],[709]],0x310320240), ([[0],[166],[273],[470],[709]],0x310320240432), ([[0],[166],[213],[470],[709]],0x310320240), ([[0],[166],[183],[470],[709]],0x310320240432), ([[0],[13],[166],[470],[709]],0x420412231), ([[0],[4],[154],[170],[188],[448],[713]],0x631653645614634413421402), ([[0],[4],[39],[154],[170],[448],[713]],0x641654625642612412231302), ([[0],[166],[289],[446],[470]],0x432413321201), ([[0],[166],[446],[470],[649]],0x431401421231342), ([[0],[166],[446],[470],[739]],0x410421231342), ([[0],[4],[170],[331],[420],[474]],0x321301320342452534), ([[0],[166],[446],[470],[721]],0x431401421231342), ([[0],[166],[446],[470],[541]],0x410421231342), ([[0],[166],[387],[446],[470]],0x210230312341421), ([[0],[35],[150],[166],[444],[446],[470]],0x641601630431403420412120251), ([[0],[10],[160],[176],[424],[513]],0x530510531543413421452), ([[0],[10],[160],[176],[184],[424]],0x432403410431453513521542), ([[0],[4],[10],[244],[312],[328],[427],[493]],0x752765625532502715726632372713741762), ([[0],[4],[10],[244],[312],[328],[337]],0x520562632653615641), ([[0],[160],[176],[301],[424]],0x430413321), ([[0],[4],[10],[244],[312],[328],[493],[587]],0x652675725532502615631726732362643623674672), ([[0],[4],[10],[174],[244],[312],[328],[493]],0x432472712231362673746371723342716602714751), ([[0],[4],[10],[244],[312],[328],[354],[493]],0x752715765726652532632372763502716741), ([[0],[10],[160],[176],[424],[508]],0x510531543413421452), ([[0],[10],[160],[176],[424],[454]],0x510531543413421452), ([[0],[10],[160],[176],[424],[682]],0x530510531543413421452), ([[0],[10],[160],[176],[424],[634]],0x532503510531543413421452), ([[0],[4],[10],[244],[312],[328],[493],[617]],0x721261632372752765635761726732615502613641), ([[0],[4],[10],[244],[312],[328],[493],[695]],0x652675726752532732362673716615502641), ([[0],[4],[10],[244],[312],[493],[684]],0x542462652615601120251532563513541), ([[0],[6],[176],[424],[450],[463]],0x420250540514501140430453413421), ([[0],[4],[10],[54],[244],[312],[328],[493]],0x762736723362642602716342472734713751), ([[0],[153],[166],[259],[470]],0x420410130), ([[0],[50],[153],[166],[470]],0x421201240430), ([[0],[80],[153],[166],[470]],0x430420210), ([[0],[39],[312],[325],[493]],0x420430310), ([[0],[153],[166],[289],[470]],0x420410130), ([[0],[153],[166],[319],[470]],0x420410130), ([[0],[157],[170],[474],[479]],0x320310140), ([[0],[153],[166],[350],[470]],0x420410130341), ([[0],[153],[166],[380],[470]],0x420410130), ([[0],[68],[312],[325],[493]],0x420430310), ([[0],[153],[166],[410],[470]],0x420410130), ([[0],[150],[157],[170],[474]],0x430420210), ([[0],[4],[157],[170],[448],[474],[616]],0x531521201160621652645504620250530), ([[0],[153],[166],[470],[649]],0x320310140431), ([[0],[153],[166],[470],[679]],0x320310140431)]

def co36 : List (List (List ℕ) × ℕ) := [([[0],[153],[166],[470],[739]],0x320310140), ([[0],[153],[166],[470],[505]],0x320310140), ([[0],[157],[170],[474],[539]],0x320310140), ([[0],[4],[157],[170],[594]],0x430410120241431), ([[0],[4],[157],[170],[295]],0x430410120241431), ([[0],[157],[170],[180],[474]],0x420410130), ([[0],[4],[157],[170],[624]],0x430410120241431), ([[0],[4],[157],[170],[325]],0x431421201140430), ([[0],[4],[157],[170],[373],[474]],0x531521201140420250530), ([[0],[4],[157],[170],[702]],0x430410120241431421), ([[0],[4],[157],[170],[331],[474]],0x421401420250530), ([[0],[31],[157],[170],[474]],0x430420210), ([[0],[157],[170],[474],[569]],0x320310140), ([[0],[153],[166],[470],[691]],0x320310140431), ([[0],[153],[166],[470],[571]],0x320310140), ([[0],[157],[170],[210],[474]],0x420410130), ([[0],[153],[166],[470],[511]],0x320310140), ([[0],[4],[157],[170],[448],[474],[586]],0x531521201160621642452504620250530), ([[0],[153],[166],[470],[721]],0x320310140431), ([[0],[153],[166],[470],[631]],0x320310140431), ([[0],[153],[166],[470],[601]],0x320310140), ([[0],[153],[166],[470],[541]],0x320310140), ([[0],[153],[166],[451],[470]],0x420410130), ([[60],[311],[509]],0x210), ([[150],[263],[467]],0x210), ([[60],[156],[473]],0x210), ([[150],[186],[467]],0x210), ([[150],[467],[700]],0x210), ([[150],[467],[636]],0x210), ([[150],[467],[738]],0x210), ([[0],[157],[170],[426],[448],[474]],0x520540534513), ([[150],[419],[467]],0x210), ([[150],[359],[467]],0x210), ([[150],[389],[467]],0x210), ([[0],[153],[166],[459],[470]],0x420410130), ([[0],[153],[166],[470],[543]],0x320310140), ([[0],[4],[157],[170],[474],[517]],0x521201150541421504430), ([[0],[4],[157],[170],[448],[474],[537]],0x531521201160621652645504530), ([[0],[4],[157],[170],[208],[474]],0x531521201140421452514521504530), ([[0],[4],[157],[170],[448],[474],[597]],0x531521261642452504530), ([[0],[4],[157],[170],[298],[474]],0x531521201140421452504530), ([[0],[153],[166],[214],[470]],0x420410130), ([[0],[4],[157],[170],[188],[474]],0x421201140451521504530), ([[0],[4],[157],[170],[448],[474],[502]],0x531521201160621652645504530), ([[0],[4],[157],[170],[474],[478]],0x431421251542504430), ([[0],[4],[157],[170],[448],[474],[736]],0x531521261642452504530), ([[0],[4],[157],[170],[474],[568]],0x431421201150521542504430), ([[0],[4],[157],[170],[448],[474],[706]],0x531521201160621642452504530), ([[0],[4],[157],[170],[474],[628]],0x431421201150521542504430), ([[0],[4],[157],[170],[448],[474],[676]],0x531521261642452504530), ([[0],[4],[157],[170],[474],[658]],0x431421251542504430), ([[0],[4],[157],[170],[448],[474],[646]],0x531521261642452504530), ([[0],[4],[157],[170],[474],[748]],0x431421201150521542504430), ([[0],[4],[39],[157],[170],[474]],0x321201130351521502540), ([[0],[4],[157],[170],[173],[448],[474]],0x631621241452562605630), ([[0],[153],[166],[199],[470]],0x431301140420), ([[0],[153],[166],[229],[470]],0x431301140420), ([[0],[170],[265],[429],[474]],0x432403410), ([[0],[170],[295],[429],[474]],0x432403420210), ([[0],[153],[259],[308]],0x310120)]

def co37 : List (List (List ℕ) × ℕ) := [([[0],[170],[429],[474],[715]],0x310320312241), ([[0],[170],[429],[474],[745]],0x310320312241), ([[0],[170],[429],[481]],0x310320210231), ([[0],[4],[170],[211],[429],[474]],0x421431301340453504520), ([[0],[170],[429],[588]],0x321201230), ([[0],[170],[429],[474],[727]],0x310320312241), ([[0],[170],[429],[637]],0x321201230), ([[0],[170],[429],[474],[607]],0x310320312241), ([[0],[170],[429],[474],[547]],0x310320312241), ([[0],[170],[429],[457]],0x321201230), ([[0],[4],[151],[263],[312]],0x430320210), ([[0],[170],[367],[429],[474]],0x432403410), ([[0],[170],[277],[429],[474]],0x432403410), ([[0],[170],[187],[429],[474]],0x432403410), ([[0],[4],[170],[429],[448],[474],[537]],0x321361643423452514461512561635603503520), ([[0],[13],[153],[442],[457]],0x421431403), ([[0],[81],[259],[308],[489]],0x421402430), ([[0],[51],[259],[308],[489]],0x421402430), ([[0],[38],[170],[429],[474]],0x431403420), ([[0],[4],[170],[429],[448],[474],[502]],0x630623652612645504520), ([[0],[4],[170],[429],[448],[474],[676]],0x630623652612645504520), ([[0],[7],[177],[436],[451]],0x430413421), ([[0],[41],[259],[308],[489]],0x430420412), ([[0],[4],[170],[331],[429],[474]],0x421431301340453504520), ([[0],[11],[151],[440],[455]],0x421431403), ([[0],[78],[170],[429],[474]],0x420430413), ([[0],[4],[170],[391],[429],[474]],0x421431301340453504520), ([[0],[82],[170],[429],[474]],0x431403420), ([[0],[48],[170],[429],[474]],0x431403420), ([[0],[4],[170],[421],[429]],0x421431301), ([[150],[241],[428],[439]],0x321201130), ([[0],[4],[68],[134],[312],[493]],0x420432312351), ([[0],[4],[79],[170],[434],[474]],0x420410120231250530431453523), ([[0],[4],[79],[170],[265],[474]],0x321201140420250530431453523), ([[0],[4],[79],[170],[474],[594]],0x321201150540430240), ([[0],[4],[79],[170],[295],[474]],0x321201140430250), ([[0],[4],[79],[170],[474],[624]],0x321201150530240), ([[0],[4],[79],[170],[325],[474]],0x321201140250430), ([[60],[151],[355],[455]],0x321301), ([[60],[151],[455],[696]],0x321201), ([[60],[151],[455],[654]],0x321201), ([[60],[151],[455],[726]],0x321201), ([[60],[151],[455],[492]],0x321201), ([[0],[4],[79],[170],[211],[474]],0x431401420250453523), ([[0],[4],[79],[241],[474]],0x432403310), ([[0],[4],[79],[170],[436],[474]],0x542514504531523), ([[0],[79],[170],[474],[637]],0x320340410130), ([[0],[4],[79],[170],[474],[577]],0x540534513501120231430240423), ([[0],[4],[79],[170],[463],[474]],0x321201140451531250523), ([[0],[4],[79],[170],[474],[547]],0x321201150541431240423), ([[0],[4],[79],[170],[474],[517]],0x321201150541431240423), ([[0],[4],[79],[170],[474],[487]],0x430450510130320240534423352), ([[0],[79],[170],[457],[474]],0x420430310140423412), ([[0],[4],[79],[170],[301],[474]],0x531541523401), ([[0],[79],[170],[367],[474]],0x420430310140), ([[0],[79],[170],[187],[474]],0x420430310140), ([[0],[4],[79],[170],[448],[474],[537]],0x321261652651645504530531523), ([[0],[4],[79],[170],[208],[474]],0x321241452451504530531523), ([[0],[4],[79],[170],[448],[474],[597]],0x520540534463613230623312261602250), ([[0],[4],[79],[170],[298],[474]],0x520540534413230423312241402250)]

def co38 : List (List (List ℕ) × ℕ) := [([[0],[4],[79],[170],[346],[474]],0x542514504530531523), ([[0],[79],[170],[338],[474]],0x420430310140), ([[0],[4],[79],[170],[278],[474]],0x321201140451504530534531250523), ([[0],[4],[79],[170],[218],[474]],0x321201140451531250523), ([[0],[4],[79],[170],[188],[474]],0x321201140451531250523), ([[0],[79],[158],[170],[474]],0x430420210140432413), ([[0],[79],[128],[170],[474]],0x430420210140), ([[0],[38],[79],[170],[474]],0x430410120240), ([[0],[4],[79],[170],[448],[474],[502]],0x520540564635613603230320312261602250), ([[0],[4],[79],[170],[474],[478]],0x420450534503230320312251502513240423), ([[0],[4],[79],[170],[448],[474],[736]],0x530540534463613623312261602250), ([[0],[4],[79],[170],[474],[568]],0x430450534513523312251502240), ([[0],[4],[79],[170],[448],[474],[706]],0x520540534463613623312261260602250), ([[0],[4],[79],[170],[474],[628]],0x420450534503320312251513250502240), ([[0],[4],[79],[170],[448],[474],[676]],0x520540534463613230623312261602250), ([[0],[4],[79],[170],[474],[658]],0x420450534513230523312251502240423), ([[0],[4],[79],[170],[448],[474],[646]],0x520540534463613230623312261602250), ([[0],[4],[79],[170],[474],[748]],0x510541504420230130320312251431502240423), ([[0],[4],[79],[166],[170],[474]],0x532503540543413524), ([[0],[4],[54],[134],[312],[493]],0x320310120240452512541351534), ([[0],[4],[39],[79],[170],[474]],0x321301120251541350534), ([[0],[79],[170],[474],[479]],0x320310140431), ([[0],[79],[150],[170],[474]],0x430410120241), ([[0],[79],[170],[474],[539]],0x320310140), ([[0],[79],[170],[180],[474]],0x420410130341), ([[0],[4],[79],[134],[170],[474]],0x321201130320250540341453524), ([[0],[4],[79],[170],[373],[474]],0x321201140430250453523), ([[0],[4],[79],[170],[474],[702]],0x321201150240530543423), ([[0],[4],[79],[170],[331],[474]],0x541401430531350523), ([[0],[4],[31],[79],[170],[474]],0x431301120251230350540541534), ([[0],[79],[170],[474],[569]],0x320310140431), ([[0],[79],[170],[210],[474]],0x420410130341), ([[60],[251],[455]],0x210), ([[0],[4],[61],[79],[170],[474]],0x321301120241230350), ([[30],[65],[156],[460]],0x321302), ([[60],[151],[204],[455]],0x321301), ([[60],[151],[455],[533]],0x321201), ([[0],[4],[79],[170],[391],[474]],0x420410431250453523), ([[0],[4],[32],[134],[312],[493]],0x320310120231250351540534), ([[60],[268],[455]],0x210), ([[60],[455],[718]],0x210), ([[60],[455],[610]],0x210), ([[0],[166],[330],[444],[533]],0x431421201301320342), ([[0],[166],[204],[330],[444],[470]],0x421231301352451503542534513), ([[0],[170],[265],[334],[474]],0x432413403320210), ([[0],[4],[170],[334],[474],[594]],0x531503540420), ([[0],[170],[295],[334],[474]],0x210230340423312), ([[0],[4],[170],[334],[624]],0x420430413423), ([[0],[153],[294],[308]],0x310120231), ([[0],[4],[170],[334],[448],[474],[715]],0x643453603620350523513564624), ([[0],[4],[170],[334],[448],[474],[643]],0x642654514412431463453613513563603650520), ([[0],[4],[170],[334],[448],[474],[745]],0x654624514412431463453513563603650520), ([[0],[4],[170],[334],[448],[474],[661]],0x654624514412431463453513563603620613623), ([[0],[4],[170],[334],[448],[474],[481]],0x654624514412431463453513563603620623), ([[0],[4],[170],[211],[334],[448],[474]],0x653523562645534614634423312413301360620), ([[0],[4],[170],[308],[334],[448],[474]],0x543403564635460643624614604620), ([[0],[4],[170],[278],[334],[448],[474]],0x643403460624614653), ([[0],[4],[170],[218],[334],[448],[474]],0x653523562645534614634613621341403360620), ([[0],[4],[170],[188],[334],[448],[474]],0x653523562613312301140460624614605603620), ([[0],[4],[158],[170],[334],[448],[474]],0x652532563645524614624612631241432402)]

def co39 : List (List (List ℕ) × ℕ) := [([[0],[166],[330],[444],[498]],0x431421201301320342), ([[0],[166],[330],[444],[470],[474]],0x531521201542341402534423412), ([[0],[166],[330],[444],[672]],0x420410431301320342), ([[0],[166],[330],[444],[470],[654]],0x531501521542341402534423412), ([[0],[4],[170],[334],[448],[474],[607]],0x643603453564605630350523513520), ([[0],[4],[170],[334],[448],[474],[577]],0x654635603350523513), ([[0],[4],[170],[334],[448],[463],[474]],0x542564462634453613653615621531503560513), ([[0],[4],[170],[334],[448],[474],[547]],0x642654514412431463453513563615521631603650), ([[0],[4],[170],[334],[448],[474],[517]],0x654624452615612601130350523513605504520), ([[0],[4],[170],[334],[448],[474],[487]],0x642654514431432463453513563615631623613603521), ([[0],[4],[170],[334],[448],[457],[474]],0x654524462634453613653615621531523503), ([[0],[4],[151],[244],[298],[312],[493]],0x632352563643423604624602650452502402210), ([[0],[4],[54],[244],[298],[312],[493]],0x621602210241461654604632651), ([[0],[4],[39],[170],[334],[448],[474]],0x653523562612312201140460624614605602630), ([[0],[2],[176],[424],[450],[691]],0x532503540514), ([[0],[2],[10],[176],[244],[284],[424],[450]],0x420452502450570715560745734453564), ([[0],[2],[10],[176],[424],[450],[553]],0x543463604650625523532562612), ([[0],[2],[10],[176],[424],[450],[463]],0x543463604650625523532562612), ([[0],[2],[6],[10],[105],[176],[424],[450]],0x432403302240470714460724752), ([[0],[166],[238],[620]],0x320310), ([[0],[150],[312],[600]],0x320310), ([[60],[157],[323],[419]],0x321301120230), ([[0],[3],[31],[301]],0x320210130), ([[0],[4],[240],[508],[515]],0x430320342413), ([[0],[170],[427],[455],[474]],0x410420230), ([[0],[167],[308],[489],[508]],0x420412231), ([[0],[170],[281],[455],[474]],0x310321241), ([[0],[170],[337],[455],[474]],0x410420230), ([[0],[170],[251],[455],[474]],0x310321241), ([[0],[157],[170],[455],[474]],0x420410130), ([[150],[432],[557]],0x210), ([[0],[57],[270],[322],[358],[503]],0x521501201130321302240432430310412140), ([[0],[3],[156],[358],[460]],0x210230312241), ([[150],[164],[245],[696]],0x210231), ([[150],[164],[245],[319]],0x210231), ([[60],[152],[441],[458]],0x310120), ([[60],[152],[411],[458]],0x310120), ([[60],[154],[381],[458]],0x320310120), ([[60],[152],[351],[458]],0x310120), ([[60],[142],[154],[458]],0x310320210), ([[0],[159],[175],[511]],0x320210231302310), ([[150],[261],[280],[712]],0x210130), ([[0],[86],[327],[506]],0x310120230), ([[0],[171],[174],[176],[450],[573],[590]],0x541501401140460624602652502650504530513561431360361), ([[30],[151],[156],[460]],0x321201301120), ([[150],[155],[208],[459]],0x320210130321), ([[150],[155],[459],[537]],0x320310120231), ([[150],[155],[359]],0x210), ([[150],[155],[700]],0x210), ([[150],[155],[459],[658]],0x321201130), ([[150],[155],[459],[730]],0x321201130), ([[150],[155],[459],[676]],0x321201130), ([[150],[155],[459],[496]],0x321201130), ([[0],[9],[67],[485]],0x310120), ([[150],[377],[394],[454],[577]],0x410430413421), ([[0],[153],[158],[571]],0x310120), ([[0],[158],[303],[571]],0x320210), ([[0],[10],[33],[303]],0x320310), ([[0],[3],[151],[457]],0x320210130), ([[0],[158],[213],[571]],0x320210)]

def co40 : List (List (List ℕ) × ℕ) := [([[0],[153],[158],[459]],0x321302310), ([[0],[13],[151],[153],[323],[457]],0x431401150531403350420250520), ([[0],[168],[250],[330],[366],[462]],0x543423403450520512231), ([[0],[71],[168],[330],[366],[462]],0x543413403450510521231), ([[150],[270],[342],[366],[474]],0x421231201341), ([[150],[186],[270],[342],[474]],0x432312302), ([[60],[174],[294],[336],[468]],0x432312302310140), ([[60],[294],[306],[336],[497]],0x431321301340), ([[30],[173],[293],[335],[467]],0x432312302), ([[0],[173],[293],[335],[467]],0x432312302240), ([[150],[270],[342],[396],[474]],0x421231201), ([[150],[216],[270],[342],[474]],0x432312302), ([[30],[293],[305],[335],[496]],0x431321301), ([[150],[211],[282]],0x210), ([[150],[282],[540]],0x210), ([[150],[282],[636]],0x210), ([[150],[282],[738]],0x210), ([[0],[151],[169],[281],[295],[303],[500]],0x432403453504460420412), ([[150],[162],[276],[379],[481]],0x420430320210), ([[150],[162],[276],[349],[481]],0x420430310), ([[150],[162],[276],[481],[690]],0x320340410), ([[150],[162],[276],[409],[481]],0x420430310), ([[0],[175],[271],[506]],0x321301), ([[150],[162],[276],[600]],0x321301), ([[0],[4],[170],[211],[356],[474]],0x541431301350520), ([[0],[4],[170],[342],[356],[474],[502]],0x431463654653625612602641604451605520), ([[0],[4],[170],[304],[342],[356],[474],[478]],0x750735563715721702762746706620), ([[0],[4],[271],[356],[474]],0x431321201240), ([[0],[4],[151],[276],[493]],0x430320210), ([[270],[624],[701]],0x210), ([[180],[298],[427],[485]],0x321302), ([[180],[485],[587]],0x210), ([[150],[203],[291],[508]],0x320310), ([[180],[298],[337],[485]],0x321302), ([[0],[175],[350],[429]],0x310120), ([[30],[176],[242],[252],[450]],0x432402230312), ([[60],[176],[242],[252],[450]],0x432402230312), ([[0],[175],[241],[251],[479]],0x321341421241402), ([[30],[303],[437],[447],[484]],0x320340423312), ([[150],[246],[256],[275]],0x321201), ([[30],[305],[439],[449]],0x321302), ([[150],[246],[256],[305]],0x321201), ([[150],[246],[256],[725]],0x321201), ([[150],[246],[256],[491]],0x321201), ([[240],[250],[272],[346],[478],[517]],0x430310351521501320250), ([[150],[246],[256],[278],[433],[454]],0x541531521341423412421201), ([[150],[246],[256],[278],[343],[454]],0x541531521341423412201), ([[60],[312],[334],[426],[446],[493]],0x543523503302340240430413), ([[30],[167],[243],[263],[295],[471]],0x543523503403420230312), ([[0],[167],[243],[263],[295],[471]],0x543503403320523420230312), ([[150],[246],[256],[557]],0x321201), ([[150],[246],[256],[527]],0x321201), ([[150],[246],[256],[467]],0x321201), ([[150],[161],[246],[418],[444],[454]],0x321251542502240), ([[150],[191],[246],[418],[444],[454]],0x321251542502240), ([[30],[168],[264],[406],[432],[472]],0x320250532512342241), ([[150],[221],[246],[418],[444],[454]],0x321251542502240), ([[60],[151],[247],[353],[419],[445]],0x321302350520240452251340), ([[150],[246],[352],[389],[418],[444]],0x421201231341451150342), ([[150],[246],[418],[444],[454],[580]],0x321251541401130)]

def co41 : List (List (List ℕ) × ℕ) := [([[150],[246],[281],[418],[444],[454]],0x431321251541501140), ([[30],[193],[257],[311],[425],[492]],0x410450534514423421), ([[150],[246],[268],[352],[418],[444]],0x310321342352512241451150), ([[150],[246],[352],[418],[444],[718]],0x321201250532312201251510531351341140), ([[150],[246],[418],[444],[454],[610]],0x321251541401130), ([[150],[193],[257],[311],[425],[492]],0x410450534514423421), ([[180],[244],[251],[276],[442]],0x320312241402410), ([[150],[246],[347],[418],[444],[454]],0x431321251501140), ([[150],[163],[259],[401],[427],[467]],0x320250512342241), ([[150],[161],[246],[388],[444],[454]],0x321251542502240), ([[150],[191],[246],[388],[444],[454]],0x321251532502302240450510), ([[30],[168],[264],[376],[432],[472]],0x320250532512342241), ([[150],[221],[246],[388],[444],[454]],0x321251542502240), ([[150],[246],[281],[388],[444],[454]],0x321251531501301140450520), ([[30],[257],[311],[373],[425],[492]],0x430450524514413412), ([[150],[246],[311],[388],[444],[454]],0x321251541501140), ([[150],[263],[725]],0x210), ([[150],[263],[695]],0x210), ([[150],[263],[275]],0x210), ([[150],[263],[557]],0x210), ([[150],[263],[617]],0x210), ([[0],[66],[319],[436]],0x321302), ([[150],[184],[316],[604]],0x321302310), ([[150],[161],[316],[402]],0x310120231), ([[240],[251],[350],[481]],0x210130321320), ([[150],[355],[396],[434],[454]],0x430410310120), ([[150],[396],[434],[445],[454]],0x430420230310), ([[0],[180],[414],[440]],0x310120), ([[0],[11],[259],[457],[465]],0x430420412), ([[0],[3],[457],[479]],0x310120), ([[0],[248],[333],[454],[476],[505]],0x541531523342453503520210), ([[0],[248],[423],[454],[476],[505]],0x541531523312301), ([[240],[299],[468],[497]],0x320310), ([[150],[449],[467],[496]],0x310320), ([[0],[291],[388],[454]],0x310120), ([[0],[261],[388],[454]],0x210130), ([[0],[360],[509],[579]],0x320210), ([[0],[154],[360],[424],[440],[458],[509],[546]],0x751501520741421251532302362673765645604726), ([[0],[360],[509],[748]],0x320210), ([[0],[154],[360],[424],[458],[509],[744]],0x320342402410431463604450524534352563620652520), ([[0],[360],[509],[658]],0x310321), ([[150],[291],[386],[436],[454]],0x210230310140), ([[0],[248],[364],[388],[454]],0x432312302301), ([[0],[248],[334],[388],[454]],0x310321342), ([[0],[204],[360],[440],[509]],0x320312241), ([[0],[84],[360],[440],[509]],0x320312201241), ([[0],[248],[388],[705]],0x210231), ([[0],[248],[388],[525]],0x210231), ([[0],[157],[360],[509]],0x310120), ([[0],[154],[217],[360],[424],[440],[458],[509]],0x621601630251531361643403473724702230), ([[0],[155],[250],[507]],0x321201), ([[0],[152],[293],[438],[456]],0x210130321241), ([[0],[248],[505],[606],[626]],0x432402410), ([[0],[154],[440],[458],[594],[614]],0x420410431453), ([[0],[10],[153],[639]],0x310320), ([[0],[10],[153],[459]],0x320310), ([[0],[153],[164],[601]],0x310120230310), ([[0],[153],[164],[709]],0x310120231), ([[0],[153],[164],[541]],0x310120230310), ([[0],[153],[164],[739]],0x310120231)]

def co42 : List (List (List ℕ) × ℕ) := [([[0],[153],[164],[451]],0x310120231), ([[150],[291],[431],[615]],0x320210310130312), ([[0,30,89,90,120,209,299,389],[2,32,92,122],[18,48,108,138,197,287],[37,127,156,186,216,336,337,366,396,427,527,587,629,636,666,707],[77,107,256,286,377,407,706],[155,215,335,395,454,460,466,484,490,526,544,550,556,568,628,634,646,664,665,724,736,748,754],[172,232,412,453,471,477,501,507,513,543,555,561,567,615,651,681,682,735,741,753],[183,243,273,352,442,512,572,633,693,723],[257,426,586],[540,552,600,667,720,750]],0x975937753785837743714761945984413491954904461481421231674764624381935983543845524843342483), ([[0],[9],[175],[511]],0x320210), ([[0],[88],[249],[327]],0x320210), ([[0],[10],[165],[440],[458],[624]],0x541521542504530241), ([[0],[10],[268],[519]],0x321301), ([[0],[258],[485],[593]],0x210231), ([[0],[258],[485],[606],[713]],0x210231342), ([[0],[258],[485],[533]],0x210231), ([[0],[258],[365],[485],[606]],0x432413421432231301), ([[0],[258],[485],[606],[694]],0x432312341423421201), ([[0],[258],[485],[586],[606]],0x432412431321201), ([[0],[258],[287],[485]],0x310321), ([[0],[161],[430],[478]],0x320312), ([[0],[248],[505],[583],[626]],0x410420432), ([[0],[248],[505],[626],[703]],0x310320342), ([[0],[248],[505],[523],[626]],0x410420432), ([[0],[248],[505],[529],[626]],0x432402410), ([[0],[248],[385],[505],[626]],0x432403410), ([[0],[248],[505],[626],[714]],0x432302310), ([[0],[248],[505],[576],[626]],0x432402410), ([[0],[248],[277],[505],[626]],0x410420230412310431321), ([[0],[171],[440],[458],[624]],0x431403420), ([[0],[5],[452],[481]],0x320310), ([[270],[474],[497]],0x210), ([[270],[474],[731]],0x210), ([[270],[474],[701]],0x210), ([[150],[280],[291],[454]],0x210230), ([[150],[261],[280],[454]],0x210130), ([[60],[163],[449],[467],[724]],0x421431321201342), ([[60],[163],[449],[467],[694]],0x421431321201342), ([[60],[163],[274],[449],[467]],0x310321241), ([[60],[163],[244],[449],[467]],0x310321241), ([[0],[8],[16],[158],[246],[322],[402],[450]],0x653513613621602250615521542574705520240470730), ([[0],[8],[16],[151],[158],[246],[322],[402]],0x764614714716621721762652635603340), ([[0],[156],[196],[297],[460]],0x310120231341), ([[0],[156],[196],[267],[460]],0x310120231341), ([[0],[172],[260],[416],[459]],0x430310140420), ([[0],[172],[260],[416],[483]],0x430310140420), ([[0],[248],[483],[740]],0x320210), ([[0],[2],[243],[430],[483]],0x310120320240), ([[0],[12],[260],[345],[487],[495]],0x540534514521), ([[0],[12],[170],[258],[265],[450],[458]],0x631643403350420560615423645462), ([[0],[2],[64],[430],[483]],0x421201130320240), ([[0],[5],[158],[306],[428],[481]],0x431401150521201), ([[150],[164],[259],[328],[452]],0x410420210130321342241), ([[150],[164],[289],[328],[452]],0x310321342140420210241), ([[150],[159],[314],[328],[481]],0x320210140342413321241), ([[0],[2],[14],[48],[172],[260],[320],[442],[474]],0x842854805860874837432372713), ([[0],[11],[158],[428],[489]],0x420430413), ([[0],[2],[14],[108],[172],[260],[320],[442],[474]],0x860850845874837834713423), ([[0],[158],[306],[335],[489],[503]],0x542432453514531301402321352410534), ([[0],[158],[306],[395],[489],[503]],0x531541321241452534423402401410352), ([[0],[35],[158],[306],[428],[489],[503]],0x631341451561645504520), ([[0],[54],[172],[260],[320],[460],[474]],0x521231361651635603640), ([[0],[14],[172],[260],[320],[474],[488]],0x621201250562612631351532503540), ([[0],[14],[172],[320],[464],[474]],0x530513341421), ([[0],[14],[165],[172],[320],[474]],0x540514421231), ([[0],[13],[158],[489]],0x320312)]

def co43 : List (List (List ℕ) × ℕ) := [([[0],[14],[156],[172],[260],[320],[474],[662]],0x732713301302360673713741461643604650), ([[0],[14],[156],[172],[320],[474],[644]],0x632302360613641401150561650645504540), ([[0],[14],[156],[172],[320],[345],[474]],0x532302350513541401160651560645604640), ([[0],[14],[156],[172],[260],[320],[474],[625]],0x732713301302360673713643604650), ([[0],[14],[156],[172],[320],[474],[595]],0x654635503320540362613), ([[0],[14],[156],[172],[320],[435],[474]],0x640654635603320640352513), ([[0],[5],[158],[306],[428],[489]],0x520510140431), ([[0],[8],[16],[158],[175],[428],[444],[503]],0x731361761763653605640540420462), ([[0],[8],[16],[158],[428],[444],[474],[503]],0x731351753543504560460620751652), ([[0],[8],[16],[158],[428],[444],[498],[503]],0x731351751753543504560460620652), ([[0],[8],[150],[174],[252],[328],[468]],0x541531543564625542534504431463), ([[0],[8],[18],[158],[260],[376]],0x532503543514), ([[0],[8],[18],[158],[260],[705]],0x541534523503), ([[0],[260],[476],[717]],0x321301), ([[0],[172],[260],[476],[747]],0x432402410130), ([[0],[172],[246],[260],[483]],0x421402210140430), ([[0],[14],[172],[219],[260],[428],[487]],0x531521231301532350563643654), ([[0],[14],[172],[244],[320],[460],[663]],0x630340460610463631653625), ([[0],[14],[172],[244],[320],[460],[645]],0x543504530340564403360460610631653625), ([[0],[158],[282],[306],[444],[503]],0x421401120251541531341421420452532), ([[0],[12],[154],[242],[245],[318],[440],[458]],0x742432473704760450410714560736), ([[150],[241],[439],[457]],0x310320210312), ([[0],[8],[18],[158],[196],[260]],0x432403453514), ([[150],[252],[275],[468]],0x320210), ([[0],[8],[18],[158],[260],[525]],0x541534523503), ([[150],[245],[252],[468]],0x310120), ([[0],[8],[18],[158],[172],[260],[306],[432],[476]],0x874837723342472762702413471857754705612), ([[0],[172],[246],[260],[459]],0x421402210140430), ([[0],[150],[252],[301]],0x320310), ([[150],[252],[268],[271],[328],[468]],0x431401450403410514421231302350), ([[0],[8],[18],[132],[158],[172],[260],[306]],0x542532432372302712514453531563), ([[150],[181],[252],[468]],0x310120), ([[30],[153],[301],[423],[439],[498]],0x210140421251241541431403320250), ([[30],[178],[250],[466]],0x310120), ([[0],[172],[260],[306],[428],[459],[487]],0x531503310341461651605150520), ([[0],[158],[172],[260],[306],[450],[476]],0x520542240432463654605450510), ([[0],[151],[158],[172],[260],[306],[476]],0x310351543564605510120), ([[0],[5],[158],[306],[428],[444]],0x542514431532312201), ([[0],[260],[487],[644]],0x210231), ([[0],[8],[16],[476],[703]],0x421431301), ([[0],[260],[487],[674]],0x210231), ([[0],[8],[16],[476],[523]],0x310341421), ([[0],[172],[283],[428],[476]],0x410130321241), ([[0],[8],[158],[322],[503],[521]],0x321342412451501), ([[0],[241],[439],[468]],0x321301120), ([[180],[509],[587]],0x210), ([[180],[509],[527]],0x210), ([[150],[291],[418],[436],[454]],0x420230310140), ([[150],[261],[418],[436],[454]],0x420230310140), ([[180],[252],[281]],0x210), ([[150],[401],[449],[467]],0x321302), ([[30],[208],[250]],0x210), ([[0],[31],[392],[440]],0x321201130), ([[0],[256],[483],[640]],0x321301320), ([[0],[256],[483],[591]],0x321301320), ([[0],[8],[256],[341],[483]],0x432312302201130340321), ([[0],[8],[256],[431],[483]],0x321301120231342302340), ([[0],[9],[162],[317]],0x321201), ([[0],[241],[439],[498]],0x310120321), ([[0],[3],[158],[439]],0x310120)]

def co44 : List (List (List ℕ) × ℕ) := [([[0],[2],[245],[622]],0x321302), ([[0],[9],[162],[167]],0x321201), ([[0],[9],[162],[526]],0x321201), ([[0],[9],[162],[586]],0x321201), ([[150],[419],[491]],0x210), ([[150],[491],[700]],0x210), ([[150],[359],[491]],0x210), ([[150],[161],[321],[502]],0x320210130), ([[150],[291],[310],[454]],0x210130), ([[150],[261],[310],[454]],0x210130), ([[0],[2],[360],[515]],0x321302), ([[30],[250],[305],[321],[486]],0x432312301402201410230310), ([[150],[164],[445],[454],[486]],0x320310120240241), ([[150],[164],[445],[454],[720]],0x310120241320240), ([[150],[164],[275],[492]],0x210231), ([[150],[275],[316],[492]],0x321201130), ([[0],[7],[586],[622]],0x321301120230), ([[150],[161],[478],[590]],0x320310120), ([[0],[5],[158],[582]],0x321201), ([[0],[37],[150],[162]],0x310120), ([[0],[160],[178],[628]],0x310321), ([[0],[150],[157],[162]],0x320210), ([[0],[150],[162],[337]],0x320310), ([[0],[150],[162],[708]],0x320310), ([[0],[2],[155],[321],[483]],0x410130120421231320), ([[0],[159],[452],[481]],0x320210130320), ([[0],[159],[452],[457]],0x320210130), ([[0],[151],[162],[539]],0x321302201130310), ([[60],[317],[328],[520]],0x320210231301), ([[150],[161],[449],[538]],0x321301120), ([[60],[313],[324],[516]],0x321301201230320), ([[0],[155],[166],[513]],0x321302201130310), ([[60],[156],[167],[514]],0x310320312201), ([[150],[161],[384],[538]],0x320312301120), ([[150],[161],[538],[575]],0x320312201130), ([[150],[161],[263],[538]],0x321301120), ([[150],[161],[538],[713]],0x321201130), ([[150],[161],[538],[605]],0x321201130), ([[0],[7],[162],[323]],0x310120), ([[0],[80],[436],[499]],0x321201), ([[0],[252],[429],[464]],0x321201), ([[0],[9],[160],[252],[464]],0x432412312241431413301), ([[150],[288],[445],[447],[454]],0x321301302340413421210), ([[0],[245],[422],[622]],0x321301), ([[0],[176],[266],[443],[450],[706]],0x531501120230312341403350523), ([[0],[252],[261],[429]],0x321301), ([[0],[151],[175],[442],[479]],0x310340423302210140), ([[0],[33],[246],[303],[484]],0x210240432302310), ([[30],[174],[250],[441],[478]],0x432413321302), ([[60],[174],[250],[441],[478]],0x432413302210130321), ([[30],[248],[305],[439],[486]],0x431421301320210231), ([[150],[256],[447],[454],[576]],0x321302210241), ([[150],[256],[447],[454],[655]],0x321302210241), ([[60],[162],[268],[429],[466]],0x321341403420), ([[150],[256],[435],[447],[454]],0x431403310321), ([[150],[256],[447],[454],[475]],0x321302210241), ([[0],[161],[267],[428],[465]],0x321341403420), ([[0],[10],[80],[303]],0x320310), ([[0],[31],[157],[461]],0x320210), ([[0],[157],[180],[461]],0x320210)]

def co45 : List (List (List ℕ) × ℕ) := [([[0],[157],[461],[539]],0x320310)]

def co : List (List (List ℕ) × ℕ) := co0 ++ (co1 ++ (co2 ++ (co3 ++ (co4 ++ (co5 ++ (co6 ++ (co7 ++ (co8 ++ (co9 ++ (co10 ++ (co11 ++ (co12 ++ (co13 ++ (co14 ++ (co15 ++ (co16 ++ (co17 ++ (co18 ++ (co19 ++ (co20 ++ (co21 ++ (co22 ++ (co23 ++ (co24 ++ (co25 ++ (co26 ++ (co27 ++ (co28 ++ (co29 ++ (co30 ++ (co31 ++ (co32 ++ (co33 ++ (co34 ++ (co35 ++ (co36 ++ (co37 ++ (co38 ++ (co39 ++ (co40 ++ (co41 ++ (co42 ++ (co43 ++ (co44 ++ (co45)))))))))))))))))))))))))))))))))))))))))))))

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

set_option maxRecDepth 20000 in
lemma co39_ok : co39.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co40_ok : co40.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co41_ok : co41.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co42_ok : co42.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co43_ok : co43.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co44_ok : co44.all cutOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co45_ok : co45.all cutOk = true := by decide +kernel

lemma co_ok : ∀ r ∈ co, cutOk r = true := by
  intro r h
  simp only [co, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · exact List.all_eq_true.mp co39_ok r h
  · exact List.all_eq_true.mp co40_ok r h
  · exact List.all_eq_true.mp co41_ok r h
  · exact List.all_eq_true.mp co42_ok r h
  · exact List.all_eq_true.mp co43_ok r h
  · exact List.all_eq_true.mp co44_ok r h
  · exact List.all_eq_true.mp co45_ok r h

def qo0 : List (List ℕ × List ℕ) := [([38,128,157,187,217,301,338,367,428,487,600,667],[176]), ([174,186,216,276,306,473,503,515,545,557,575,605,617,695,725,737],[450]), ([80,241,259,271,350,380,440,570,649,691,709,721],[176]), ([259,271,301,338,428,487,570,600,649,667,709,721],[176]), ([156,174,186,216,455,473,503,515,545,557,617,635,695,725,737],[450]), ([264,276,306,343,433,575,605,714],[450]), ([85,264,276,306,385,575,605,714],[450]), ([19,49,78,139,168,198,312,378,611],[174,450]), ([8,38,128,157,301,600],[606]), ([174,186,246,276,445,473,503,515,557,575,617,695,737],[450]), ([49,79,109,139,198,199,258,288,378,379,528,708],[450]), ([19,20,49,50,79,109,139,199],[176,450]), ([35,155,266,296,335,536,566],[160,424]), ([24,83,113,179,323,622],[616]), ([8,67,97,163,307,606],[600]), ([46,106,136,225,315,346,406,436,471,495,501,675],[424]), ([156,174,186,216,287,317,473,503,557,617,737],[444,450]), ([52,142,171,201,231,315,352,381,442,501,614,681],[160]), ([198,199,258,288,378,379,527,528,587,707,708],[450]), ([271,301,338,428,487,570,600,649,667,721],[176]), ([20,49,50,79,109,139,140,199,379],[450]), ([64,243,255,285,334,364,584,633,693,705,735],[160]), ([19,49,78,108,139,168,198,228,312,378,408],[450,534]), ([50,140,199,350,379,420,440,570,580,649],[12,156,318,450]), ([43,133,162,192,222,306,343,372,402,433,605],[450]), ([14,73,464,488,554,722],[176,424,442]), ([246,264,276,343,433,445,575,714],[450]), ([156,192,216,372,455,461,485,521,545,701],[168,450]), ([172,297,327,352,453,477,483,501,507,567,681,747],[424]), ([156,216,336,396,455,461,467,485,491,497,545,551,635,647,659,665,677,725,731,749],[318]), ([440,570,620,698],[176,302]), ([46,136,165,225,309,346,436,495,608,675],[424]), ([174,186,216,276,306,473,503,515,545,575,605],[450]), ([173,203,233,245,354,444,616,653,683],[274]), ([49,139,168,198,228,312,378,402,408,611,731],[12,450]), ([159,242,272,339,441,458,542,571,602,638,710,740],[284]), ([36,96,126,215,305,336,396,426,461,485,491,665],[444]), ([172,352,453,459,471,477,483,501,507,543,549,561,567,651,681,741,747,753],[424]), ([174,186,246,276,287,317,473,503,557,617,737],[444,450]), ([165,260,290,464,470,494,530,560,710,740],[248]), ([38,128,217,301,338,428,487,600,667],[176]), ([198,258,288,337,367,378,397,427,527,528,587,707,708],[450]), ([155,185,365,520,550,568,622,628,689,700,748,754],[0,174,573]), ([10,130,140,379,440,570],[176,529]), ([36,126,155,185,215,329,336,365,426,485,628,665],[174]), ([78,209,257,269,299,348,378,438,598,647,659,707,719,749],[174,450]), ([80,141,241,350,380,440,691],[176]), ([156,216,455,461,467,473,485,497,503,545,551,557,635,647,659,665,677,725,731,737,749],[450]), ([21,51,80,141,170,200,350,380,613,691],[176]), ([52,112,142,201,231,291,321,352,381,412,442,477,501,507,681],[160]), ([155,250,280,335,454,520,550,634,700,730],[268]), ([19,20,49,50,79,109,139,199],[176,450,534]), ([19,20,49,50,109,139,199],[176,450]), ([90,156,299,329,330,390,455,485,659,749],[450]), ([156,216,330,390,455,461,485,521,545,551,659,701,731,749],[450]), ([121,276,360,575],[156,446,450]), ([97,217,276,360,397,719],[156,318,446,450]), ([346,436,471,477,495,501,561,657,675,717,729],[424]), ([98,218,277,307,308,398,463,487,493,667],[176]), ([315,340,471,495,501,530,590,639,669],[442])]

def qo1 : List (List ℕ × List ℕ) := [([160,340,471,477,495,501,561,639,669,729],[442]), ([165,248,278,345,464,548,566,608,644,716,734,746],[176,290]), ([179,292,322,359,478,508,550,562,622,658,700,730,742,748],[160]), ([156,216,336,372,396,455,461,485,545,701],[12,168,450]), ([35,155,296,326,335,452,566],[160,424]), ([18,21,138],[168,176]), ([197,227,336,396,426,467,491,497,526,586,635,647,665,677,725],[318]), ([98,158,218,338,570,667],[12,248,422]), ([7,302,488],[12,248]), ([51,171,200,342,432,470],[12,264,424,440]), ([103,282,366,695],[422,485,714]), ([22,81,111,291,321,590,620],[692]), ([172,291,321,501,507,590,620,639,687,741],[692]), ([154,214,309,453,459,483,543,608,675],[388]), ([25,84,114,152,332],[318,606]), ([172,232,352,453,459,477,483,501,507,543,651,681,741],[298,424]), ([163,192,252,282,372,421,701],[12,332,450]), ([154,172,327,453,483,501],[208]), ([17,20,50,79,199],[12,176,310,318]), ([20,79,225,315],[208,310]), ([24,53,83,113,143,443,513,573],[616]), ([154,172,327,453,471,483,501],[208]), ([156,174,186,216,455,515,545,617,635,695,725],[450]), ([299,329,354,444,455,485,509,514,574,653,683,749],[426]), ([156,174,299,329,455,473,485,503,749],[426,450]), ([156,174,216,455,461,473,485,503,545,749],[426,450]), ([197,227,287,317,478,503,526,538,556,568,586,616,677,683,754],[376]), ([0,30,60,90,120,269,719],[628]), ([38,128,157,187,217,301,338,367,428,487,667],[176]), ([144,231,411,444,512,542,681],[12,284,382,424]), ([144,231,444,501,681],[12,284,382,424]), ([259,271,301,338,428,487,570,649,667,709,721],[176]), ([173,316,472,502,514,544,556,574,604,616,694,724],[382]), ([18,321,620],[176,368,614]), ([130,379,430,570,600,708],[176,398]), ([16,46,136,165,309,608],[614]), ([22,81,111,291,321,590,620],[614]), ([264,276,306,433,575,605],[450]), ([329,455,485,509,514,544,574,604,628,635,665,683,689,754],[6]), ([16,46,136,165,345,608,716],[614]), ([140,259,338,379,428,440,570,709],[499]), ([179,274,304,359,454,460,478,484,490,508,544,658,688,724],[262]), ([106,225,226,315,316,406,471,495,501,675],[424]), ([179,244,274,359,454,478,508,514,544,658,688,694,724],[262]), ([259,271,301,338,428,487,570,600,649,667,709],[176]), ([174,186,246,276,445,515,575,617,695],[450]), ([271,301,338,428,487,570,600,667],[176]), ([297,327,352,442,453,483,507,512,567,572,651,681,747],[424]), ([299,329,336,426,485,598,628,647,659,665,707,737,749],[444,450]), ([336,426,485,598,628,647,659,665,707,737,749],[444,450]), ([98,338,428,487,570,667],[12,176,248]), ([38,98,128,187,217,277,307,338,367,398,428,463,487,493,667],[176]), ([120,269,348,389,420,438,580,719],[509]), ([174,186,216,276,306,515,545,575,605,617,695,725],[450]), ([84,145,264,384,433],[450]), ([156,174,329,455,473,485,503],[426,450]), ([297,327,352,442,453,477,483,501,507,567,681,747],[160,424]), ([165,464,470,494,530,548,554,560,602,608,669,710,728,752],[10]), ([71,250,292,322,371,591,621,700],[466]), ([71,250,262,292,371,431,591,700],[466])]

def qo2 : List (List ℕ × List ℕ) := [([45,135,194,344,345,374,404,595,644,734],[176]), ([38,128,157,187,217,338,367,428,487,600,667],[176]), ([52,112,142,242,442,512,572,692],[290]), ([69,99,165,219,248,278,309,464,548,608],[290]), ([130,241,271,430,440,570],[176,200]), ([241,271,340,430,440,570],[171,176]), ([271,301,340,430,570,600],[171,176]), ([2,122,371,592,622,700],[390,450]), ([248,570,600,698],[176,302]), ([18,138,171,231],[68,176]), ([36,126,155,185,215,329,365,485,628,665],[174]), ([118,238,297,327,328,418,453,483,507,657,687,747],[316]), ([257,299,329,336,426,485,598,628,647,659,665,707,749],[174,450]), ([78,209,239,257,299,329,378,485,598,628,647,659,665,689,707,749],[174,450]), ([21,51,80,141,170,350,380,613,691],[176]), ([78,168,198,222,257,312,378,402,467,527,551,611,707,731],[174,450]), ([264,306,343,433,575,605,714],[450]), ([173,256,286,353,472,556,616,652,694,724],[328]), ([173,256,286,353,425,472,556,585,616,652,694,724],[328]), ([24,53,83,113,143,443,513,573,693],[616]), ([24,83,113,293,323,592,622],[616]), ([2,179,359,622,700],[348,390]), ([179,239,251,323,330,420,509,622,689,701],[348]), ([254,284,339,458,464,488,524,554,638,668,704,734],[242]), ([10,130,271,301,570,600],[176,398]), ([179,208,239,268,298,359,419,437,478,568,658,748],[348]), ([153,326,452,482,524,554,566,584,614,626,704,734],[362]), ([21,51,73,141,193,252],[176,362]), ([30,120,179,239,323,330,420,509,622,689],[348]), ([30,90,120,239,329,330,390,420,455,485,509,689],[348]), ([271,301,385,487,570,576,600,606,649,667,721],[8,176,450]), ([85,264,306,385,575,605,714],[450]), ([239,268,298,329,419,437,568,628,748],[348]), ([241,259,271,350,440,570,649,691,709,721],[176]), ([38,128,157,217,301,338,428,487,600,667],[176]), ([322,340,400,430,478,508,531,591,621,658,688,711],[501]), ([20,49,50,79,109,139,140,379],[450]), ([6,65,271,301],[165,176,450]), ([260,290,464,470,488,494,530,560,650,668,710,740],[248]), ([85,246,264,276,385,445,575,714],[450]), ([3,238,328],[12,616]), ([24,113,179,323,622],[616]), ([259,338,398,428,463,469,487,493,529,553,649,667,709,721],[176]), ([237,278,387,417,518,548,566,578,608,698,716,728,746],[176]), ([278,308,345,464,494,548,566,608,644,716,728,734,746],[176]), ([49,139,198,228,312,378,408,611],[450]), ([14,15,44,103,104,134,403],[162,432]), ([26,173,353,616,694],[414,432]), ([26,29],[176,248]), ([315,471,495,501,530,560,590,614,620,651,669,675,681,752],[22]), ([315,405,501,536,560,614,620,675,681,752],[22,176]), ([1,2,121,330,390],[450,515]), ([2,32,122,157,301],[450,515]), ([152,163,187,193,217,307,332,463,487,606,643],[450,515]), ([3,33,93,123,212,302,458],[160,441]), ([284,314,339,429,470,494,554,589,638,668],[441]), ([80,259,271,301,380,487,570,600,649,667,709,721],[176]), ([5,35,64,125,154,184,334,364,627,705],[160]), ([64,243,334,364,584,633,693,705,735],[160]), ([250,280,454,508,520,550,634,682,700,730],[268])]

def qo3 : List (List ℕ × List ℕ) := [([155,280,310,335,454,466,496,550,634,730],[268]), ([77,107,173,227,256,286,317,472,556,616],[268]), ([524,536,554,566,584,596,608,614,626,645,663,675,704,716,734,752],[16]), ([314,339,429,470,494,529,554,589,638,668],[441]), ([20,49,50,109,139,140,199,379],[450]), ([52,82,112,142,261,291,531,561,591,621,711,741],[443]), ([145,354,384,414,445,473,503,515,557,575,617,695,737],[450]), ([168,222,228,312,402,408,467,473,497,503,551,557,611,731,737],[450])]

def qo : List (List ℕ × List ℕ) := qo0 ++ (qo1 ++ (qo2 ++ (qo3)))

set_option maxRecDepth 20000 in
lemma qo0_ok : qo0.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo1_ok : qo1.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo2_ok : qo2.all condOk = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma qo3_ok : qo3.all condOk = true := by decide +kernel

lemma qo_ok : ∀ r ∈ qo, condOk r = true := by
  intro r h
  simp only [qo, List.mem_append] at h
  rcases h with h | h | h | h
  · exact List.all_eq_true.mp qo0_ok r h
  · exact List.all_eq_true.mp qo1_ok r h
  · exact List.all_eq_true.mp qo2_ok r h
  · exact List.all_eq_true.mp qo3_ok r h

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
lemma g0 : (K [360,430,442,318,12,424,176,450] X0 1 2 0x3159c2dbaee58aee50a562fcc62f9c39aa421596a54852117d2367c2787c2328c350a42558ca10b5eb38c6779cb7083e308423bcce9494e528467085737c4a74aca917ca70be255942d095a1094673e475bb4ed183f30946338c670ac65 0 70 0x3c930006901c001c0014007001d001f0038007c014001f00840070036001f0074007c035001c00840070020001f00d000640e30011c49c007000e0019038800640e1001c004800640e00013892c004e24a0019c924004e248001f0080007c005001d4070004c24700168918006424500168910005a2430019090800640df00168904005a24000130378005501a00130374006423f001b806c005a23e001688f4005a23c001688ec005a23a001688e4007a00c001688e0005a237001688d8005a235001688d00054233001e806c00550dc001b8030004301a001b08c8005a231001b08c0005a22f001e48b8005a22d001b48b0005a22b001688a800790db001688a4005a228001 1 0x6001 ∧
    K [8,430,442,318,12,424,176,450] (360 :: X0) 22 23 0x798c889bf8f357c15245d5f978a6fb407dc9fb3833ebff985fa397756cfa55d6c4924f2343168c6fed51e2e0fd43b16b858eda740a08682a29b27fd8592908fc85a8ce69e66aa6febfdeeb0b9d2158a5253852102973ce3397a7c5fc68a908a6a8524579d506724faefe761ce231948e7e060493207c19b29cd0e95773e034a170434956e89e26dcfd915c48d51bec0f75d912a8f6c8b40b506c2644303927769a2daf91a12e9fb6449b2dcba0f710f9c461388c5183c83103efa8280062a72093e1c87f7998a16a25 0 40 0x1800000b802200b1000000fc05a004344a001060370019000004c608a002a407005b0005016c007405bc00e016f005005bc021016c00d805bc01d016f00d405b0021016c008005bc0340169038c05b000e0169038805a40e1016c004805a40e0016f008005bc005016d407005a40df01630378059501a0163037405ae01b016e803005ba01b0165437005ae00c0160c06805b90db016 2 0x6009035002 ∧
    K [430,442,318,12,424,176,450] (8 :: 360 :: X0) 4 5 0x6a27ab75deed67586253b85ae2b5b0010a835bf8014a8189a70b4230d8036a2899dd779e98a98c6a54e1e43f6fbd96f064239c4741f699ea17cb012c5f52ec20b5168081d996b0d061ce52755d9b0e21929e57ac3ed8c4ce97351d4c06ea32eed80d72584e9816ad1877a88ad4accbb187bc157eac6cd0b3975f11131 0 34 0x18934006901c004c0014013001d004f0038013c014004f00840130036004f0074013c035004c00840130020004f00d001240e30041c49c013000e0049038801240e1004c004801240e0004f0080013c005004d407001240df00430378011501a00430374012e01b004e8030013a01b00454370012e00c0040c06801390db004 1 0x36002 ∧
    K [446,156,442,318,12,424,176,450] (430 :: X0) 18 19 0xb88d7b5f847944d41bf1171796b9e3ca508dd939343d07fb9e5b5a7e802b7df4ead1942561e04abc6ac1b94d7668f70c799fb84de78c363d454a3a13561392697a567e97135184d4913b320ad67a318b3b5ca306400924825479d59b427c7f6b31c05f7694bed233d59c409c7a7727d8e6666b57276444a081ccc1cf82f13a58210f62fdee4470928dd79d7d7381b7597e68484a3b2b4973d1ec3722f796f107adfb6b34b84a2f2f3cd33afe44606b6506136eb9f259dc90cde7e1a33d1ab68e3d66958e86c 0 36 0xd0000020e0000023095c04bc0120129017404bc00e012f005004bc021012f00d804ac256012b095404bc01d012f00d404bc05c012f00d0048c2540129023404bc020012f001404b501c012b094c04ac252012b094404ac250012b093c04ac006012b016c04ba00c012e806c04a424e0120c06804b2129012b0230048604e0121822c048604d012 4 0x500901700c038002037007 ∧
    K [156,442,318,12,424,176,450] (446 :: 430 :: X0) 72 73 0xe771bdee466f99077dba073ba0c9801f34ee949c318efe38033ef715da33b7c6f045a2cf869fc7a32263d5abb0d9b0d75f7ab329f2cd8dc487a8a814b994a64e4268846072bc77649cd95ec0548f901f6286dc1b2ac0b09685ab9b39fe4139d566db3c4d6e07c0817295c25e3c64da645efbed95dd9d7073ebbd899d64f4658f051d20fc314703e590e9870d3cd0f6cbb1ffb6a4c7e4ea0e1a7a295922973792d5a6deda396ecfe65ace3c6c1366dae67ef4356d2812e591497fc302588ca6ea914d91c8e3e3b78cf97a88120ba1bd7e2786c7082b6ea44f815988e79818ac734f1ea9a6d3a005b71cbc1b1043844f1743f814051063909622eb2c60f8456914483ca2fb58f927637c0afb 0 26 0x38000016c00000270000013c01204890174123c00e048f0050123c021048f00d8123c01d048f00d4123c05c048f00d0122408d048f0080123c005048d4070122c006048b016c123a00c048e806c120301a048b0230120604e0481822c120604d048 5 0x500101a046019002018031017003 ∧
    K [164,442,318,12,424,176,450] (156 :: 430 :: X0) 13 14 0x53d9420e970a9cad6774d53684c3d2fbc098532161c7eb908cee09ab039498af924486c7df2000c7cf74090aa6277f1e4780989f28ae444db2974c1a6b4f8271e96975a963fc9d1d790c43a45273ab0afc96f673112f2374185c9e8448fc2acda3a7c44fd2c332ef1c2323838dd440722569782c2b1664f5cdad9817a24c1faee2c9735af946d8cef97ad92bb2efcf78141fa1ca7a9c9bb3ecf44dc043a99a54537b6158b8634e49eb0 0 64 0xc417c007a000004700e402b4000002b0004008c27800d309dc034c27600df0048036405d00df0038037c01400df0084037c03600df0074037c03500df0170037c03400d90234034e05100d3801c034e05000df0080037c00500dd4070034c27500d909d0034e27300d309c8034c27100d309c0036426f00d309b8034c26d00d38238034c26c00d309ac034e04400d38178034e03800d309a8034c26900d3813c034c26800d3099c034e12a00d30998034c26500d30990034c26300de8030037a01b00db4988036426100d0c068034c26000d3097c034c25e00d30974034c25c00d3096c036425a00d30964034c25800d 1 0x39002 ∧
    K [616,442,318,12,424,176,450] (164 :: 156 :: 430 :: X0) 20 21 0xd8b4cfa69a90707d66d21eb56f5edd02ccfc9d7b05faefcf6aafb3a7e97c25673628b3bfd8a2e0c4b9a5256168016cd90f36494fdffbd9d617be8f9d58bb9d0c984998874cde828afbeed25c356047bafc57743cb7778e8b4e4a73bb89c2e94723f11a2a54e39abd169f7263355e08f9d4fcf73798043d2c34062c44d02f336d9ef05fe3b0192cfdbe6f48f13e337099a4ea9b9207aecd67816f56440f5bb36f5981c7e9741d2523c4868436f31a5ca2cc4a528d48bb59dde52bc85781b831b 0 25 0x1c000002d00000071010002b04ac053c01201490174053c021014f00d8053c035014f0170053c034014909ec053c27a014f09e4053c020014f0014053501c014e8030053a01b0140c068052c092014b0244052c090014b023c052c0e4014 2 0xd012019002 ∧
    K [442,318,12,424,176,450] (616 :: 164 :: 156 :: 430 :: X0) 144 145 0x62bdbef37f12193afa925b917855c9362502bd315a2711c7ababf16304af5035942fef046a3d57788008773e17e127258db826c914ecea93d3c88dcd2a22c66f13e2882412a1b9da9553f3503f8318cb2a3b4833c613adb7d434983da8d3babe2bdec460d750c0ce25900734971abbb1d87ca73084545df964f3a154452e23073a0c34f85d9c1f92e7222e02674181dfc335c053b7d3cf453e82c35359e33f84e925738a015e7c0b4eee18c9139897825ce251f8bf8b20ea7bfbbb76d08efa6fdd22370a0123babde41d77ae46472d10d58fba49d76299bf67511ac785030fce18a136c849f392a41de2b5bfeefea9876a1575973dcd9acfa1dc4b69b4757b57df722da1c5a8766034f2e8858b193ce39625ce096f00fd80 0 22 0x38000018009300470000028c03a004d0000117a00c090e806c243c01209090174243c00e090f0050240301a090f0084243c036090f0074243c035090f0170243c03409090234243c020090f0014243501c090 3 0x3c00603b03d03a004 ∧
    K [290,160,422,318,12,424,176,450] (442 :: X0) 720 721 0xa7e51c292ec0e007a897c61eb966303bc2c7bf2cc9465f2b5adbbe5bc926be6580970e33e5f761c3cff66175a779644ff23919a2f26ac0b63b18c7aeee068325f850ab21769690e1baeed1a22c5d3b3cb1d724231dfbad77c17690b64e0ed2493acd24f028527dd25e00de6f08dcaa25d3072a5ae0d128395ca202ec41cfdd791324cb32d58073676bde8f16af4f7066a31ad4615aacd0987efb05d9d77a58bc2e8504f319f588baa0c3b468b710d03e78bf3f6a0b97fb0ecb18b0257e43d8c59868978b9576b4d31ce9770be00dccb4a95fff2857ce2dd1094be7591a6217b2437d53b1319f824dfef7c73324c60abe91caed005273469bb05b01fbbf9499ae3175323af7c6422bf9e06d95c3ca0766d88c16d93e5a02c8b00770735017a0cbeae78f01ef2ee7b56cd2d07408aa091b837809f9edc614f9a0cc6cc5f930cc7146057d0a6f540f1ccc522fe6673a69a6b807f7a5636f147521f31c1116b5394587fb9dec76f0f2b46959c5a33c4aed8fb4cf79adec5738483d338159899e05bed4a5ad7b6b76faf164101d6cec 1 15 0x320012ada800803dc000012c80000054000002e000809aa00000190000008c000021309f8b42427d2d01c09cb41700f2d0e000cb40127c2d0 3 0x3e00200c01403d018 ∧
    K [282,440,168,160,422,318,12,424,176,450] (290 :: 442 :: X0) 25 26 0x1200d6be30f0837bd4f4a27ab9031b64afe098394b77af30142bb02cefe5dab4838793a978ff854dba10446da1fbeac03a6396cd085888b2e420a7188b5ac9e13ef9d8dbe86d383dcd48834908ada031d48852e2dd73297a5c38f632c73ec66528dece10739ee1406b6571dffc4417deebf88f997b4dacf8d3f41dc0a5b6d287a099789e126b1557d47a8aec18ac31cedf601d2f3b1fa6be8384fbbf2c760769c94e30f7aa465c5da0e0402e2df8ab8af9fffbd8c768393651be998551568fd7be7058831af8ba4f1960a3f64f23e7d10fb740edea5ba05e6392094848dc0a56722667bd6fb9ac9c67ae5c63bc99899c336d1 1 24 0xa8008007a001001a800400aa00000130000007a00000170000011a0000043025406640940191c09c065a131019684c0065512f0195c180064c280019e8048065a12e019e8038065a12d019e8050065512c019e0030064127f019 0 0 ∧
    K [390,440,168,160,422,318,12,424,176,450] (282 :: 290 :: 442 :: X0) 2 3 0x11b5e26eae253a0a3516655979f101c7e595230ff9a28760cf77c22986cf3199e823463d0f5f862e5e60a496a87e9758914b95864bff5e13a23a70981adc9c5a07de05ea32264c6c48600700f7e26849ce9c3b351f6407c8bb02b2df714234675670db8d63e76fe2f7d0bb47973dc513d726bb566e4e8474 1 70 0x50078005a00000230ae8008c2b900230ae0008c2b70028018400b813300290ad800922b5002e0ad000b82b3002e04c800982b2002e0ac400b82b0002c8abc00b12ae00248ab400922ac00248aac00922aa002b0aa400b12a8002e0a9c00922a6002c4a94008a2a400230a8c00b62a200274a84008c09500290250008702700238a8000a429f0029ca78008a29d00230a70008c29b00268a68008c29900268a60009a29700230a58008c29500230a5000a429300268a48009a29100268a40009628f00230a38008c28d0025c394008c28c00230a2c008c28a00230a2400a428800230a1c00ba012002e803800ba01400230a18008a28500228a10008a28300290a08008c281002 0 0 ∧
    K [247,440,168,160,422,318,12,424,176,450] (390 :: 282 :: 290 :: 442 :: X0) 2 3 0x39c0305001c278b7c53231af82f0edbd6cfdee095c17b0e816a7593d8c05513c9deff6de0722bf66fd5800a83c038412ff9a76bf8255f0081650468414289864c67f72fddc7d40249019a4c51c8b15cab377ceadb8f8ecc3d6a616fd9bd32d8bc267096a09b5afe9811515c0a13f96d5e392644267d458307 1 56 0x30bac008c2ea00230ba400a42e800290b9c00a42e600290b9400a42e400290b8c00a42e200290b8400a42e000230b7c00922de002c8b7400b12dc002d8b6c00a42da00274b64009d2d800230b5c00a42d600290b54008702700230b5000a42d300238b4800a72d10029cb40008a2cf00228b3800a82cd00228b30008a2cb002f04d000922ca00248b2400922c800288b1c008a2c600228b1400970e500224b10008a2c300228b0800ba01200290b0400ba00e00230b0000ba01400230afc00892be00228af4008a2bc002e003000812bb002 0 0) ∧
  (K [200,440,168,160,422,318,12,424,176,450] (247 :: 390 :: 282 :: 290 :: 442 :: X0) 1 2 0x1e8cb1aa46f08c2138ce328ee349c62fcc73b8469495654842b7c521584a98a46508df109d637c6612dc2108521194215bd2b58c671af20f94210ac21484313ac217b46b09c617b473085331ad211be330fc6719c2119c6348d6718da12842d99cbafdd6f385e3 1 45 0xc31000130c3c005a0e600168c38004c30d00190c300047027001380e0005a30b001a0c28005a30900158c200063307001504d8005430600158c14005730400168c0c005a30200168c04006f300001684d4005a2ff00168bf8005a2fd00190bf0005a09700190bec005a2fa00130be400492f800124bdc006f2f600130bd4005a2f400130bcc004c2f200130bc4005a09600130bc0005a2ef00168bb8004c2ed001e003000412ec001 0 0 ∧
    K [440,168,160,422,318,12,424,176,450] (200 :: 247 :: 390 :: 282 :: 290 :: 442 :: X0) 4 5 0x170b0144ab1db425091a75ec52578819796cfc3c4404d7dda09b56e34cd9476edb8e70d29a78077930d76b0ff597f4dcf78092ffa8a39bc9126a41e25c7c5a11fce8040f5314e76e78b712cc0e137b7450162f29a9cfbb3579d2d6072709ea58439ef68a484daf5f2174d8339e5865c3b0fbe3ab2ac3957d1ef1112b4aea208d882 1 10 0x68000004c0950049025001070270045c394013a012004e8038013a014004e00300101311004 1 0x1b001 ∧
    K [168,160,422,318,12,424,176,450] (440 :: 290 :: 442 :: X0) 40 41 0xc956253661b8b2b86ff5f11aa90bc03a8bf16ea76b7923d0cf138eaddc253ccec9501cd912c707897d8b67d3149f636374ca278f05559a6adb643fef09d785cb71d28d775232ed7aee003f57e01489bf42c86daa49d298e02f3aa33c5935a4df57b16c429869a2144bbf0a0751aee8889eb02e556fdc114871134b2526521b306ec7d42af766d84c5cb34e156c376450a119a122cade77ad9d8956e95039006e74e718b151f0e7764b0c3a41b24b960c38662d7739ec7dc6981e4f4f9f536780a2746c448b7942721419fbef973e0fc32c344534dfd98326498ac377620fac0a313aef229e1a68af1b3df9c9fd43f71a0 1 13 0x38002001a8004004c000001e8000005c00000268000015003b001302540a240940281c09c0a1700f028e000c0a01137028 5 0x4100500c00104000103f00101b001 ∧
    K [600,160,422,318,12,424,176,450] (168 :: 290 :: 442 :: X0) 31 32 0x127e14bf1f8cc3eab3f8177e3fad8fcd84c2507c3e5f1fc527ebf9237c3ec53f87d595f4f87d14e31f8fc3e044f8d0123f0f87c08ed4f97ca85f240fc3e422f9b8b83f2fafc485f1fefcbebf0f9fdbf1f2fafca45f4681c6e4c7f87c3e1f0faec3e222f87c3e1b9117cbe48298cc6abf1fafdc75f007fc42080f87c3e594f928be1f1f8e016241f9343fff1187cfe3f5f87d7e953fb6c7f7f0814c66724f8fd7fff8fe0f7e3f5f9a01c1f2227dbe3f1608c7e6201045087f0f98806a41fa442a5f12010185f250f4383f4a2b13ebf1f82626084fbdc660c0f87c98df 1 20 0x54040011a039004bc040009a09800430c7807e431d01f1c09c07ef31c01f90c6c07e231a01fe8c6407fa31801f90c5c07c931601fe8c5407da04501f5014807e431401fe0c4c07c131201f 4 0x1d00100c01101c00300e013 ∧
    K [160,422,318,12,424,176,450] (600 :: 168 :: 290 :: 442 :: X0) 2000 2001 0xe92116cb6131b4587f44bbe998136e2d2f43663cc90fdfba067176a3e9c9bd9452a2ae466d2b565256cb8e71fc30769991324fb33acd5af12b4662648d845ae7a33e8f716b38c29d15c5da8373bd24376dac8434c1330600edf228d3f12eeae9b11541e2ab12f38074ded2b443579b1c49f3fcaf93228f2edae52ad6b777406532925504fb658c78ee2985f6eb0658e58dbde7607d7310280eea39fcce4c3a8c6b0d5bb951e89a30ddcdca3e29342ee26647c0a3897ed42aee3422c57e2f6cd5f84fac6ba95480a8e90e05113c2843d06d364e06cb2993785b1f69181f4b077de07f2a03721bd21c89e3b0915fb8d7c9b27a551998b2c92c3c8846c7c675118de495bd79ef23dccd9d200924c32d35e17245ecfc6bc0c984d7a98b0c92d5a08f5d1c3aeb05ced1f62ff2482c8319c1ce5df573963014eb2a3fbed4221bd94dac1ae7f33fb01570066cb404fdbd1355418fa9d1b27c0f75a13898d1528408e09b48166fcb5ee3a85294ac8ccf7df4470121d8f1c7cf8248fb3d6eff07d7db41d4791495af052ac53cf0621579733c 1 11 0x803c4ef504d8160c00000d280e4875c000058e0000036f0100291c09df41700f7d0e000df4011377d0 4 0x4202f01d1c500c40a01c02f ∧
    K [248,264,422,318,12,424,176,450] (160 :: 442 :: X0) 4 5 0xf856b74d01cef8535df01f33883fd174adc1e6981526baf23f542347207d9bbb441a1a9d07d90736b05602a30db5dedecef71f4f654e1c2d89bcafdc5ba4c68afab38da7b2f2bf411983790147821719a7f26a4400a26903dad224c185eed3ee1d6cc01d9f3971044ee8b8af39c8af81b49785ab699d32c85c1df3ecd870039 1 41 0x1a13800150004005a098002680e800b53290043cca0012403000468278012432700438c98011a325004b0c900124323004b00bc011a09d00468270011a09b004bc0b8011a06200468268011a099004b0c88011a0080048004c011800a00460014012003e004b0154012c054004b00b4010602c004b014c012c024004c40ac0138321004180f4012c02a004b00a40131028004dcc80010131f004 2 0x44001043001 ∧
    K [290,264,422,318,12,424,176,450] (248 :: 160 :: 442 :: X0) 7 8 0x3af2c1d38f180768f3e9c7c43ebcf8e023c7af1c65b9f1e3bfcf1eafb870e44f359e447870ea4487de3830f0ebc47f125c7e9447c39f81fc9195218bc70e1c3b73e1c3870244ed53e1c3ae1e3cac6220879f0e3f08f5e1c3961c44ba7280478f3e43f950e3d7873e3c47f121508f1e0490b8e3d7873fc53af3f25b8fbc4498f6e3c1033e5972f52d0a961e3ce172e382a9027c8cf1f300810b0470b1e1ccac 1 26 0x10000019400100170000005a00000130cb001e403000738cac01ec32a007b00bc01ef02e0078004c01d800a0076001401e003e007b015401ec054007b00b401c602c007b014c01ec024007c40ac01f8003007180f401ec02a007b00a401f1028007 0 0 ∧
    K [608,360,264,422,318,12,424,176,450] (290 :: 248 :: 160 :: 442 :: X0) 22 23 0x9c879a01409a1dbd191e914eddd966074f6fe37ce1d94f3f5c95f88219376e7165fb0c906cd348e0486ff00c93706ff9a024fce53eb0d865ac3baed87a1f9ec4e142bda6b24820583947e7376810e3936be53fd67fc6e32f5ca64880167ff8e46c00d3b5769a4bdc53a498636cd0ba9018e848e3c738b7a71d0bd683468e82c3f93a995a7b367e0462794e0cb0fc8e0ad750cfcf3dcd56819b7ff7536627b9d295ad3e8a011ef7093124e897a34301d309c7c24a7582539de086a776ea2ae19037b0980b5673e98b3615f4c5435de22ac726c3b5a40ff80b8833 1 63 0x3a0000067000002b200000450004010c34a01690d2405a434801690d1c05a434601690d14059a34401690d0c05a434201690d0405a43400168004c059800a01630cfc0598005016800f805ba13c016e84ec05ac02d016180b005ba0eb016b009005b102b016180f405ac02a016b00a405b102801668cf805bc33d016dccf005ac33b01674ce8058c067016900c00587339016304e805a4139016383a8058c0e9016b00bc05a40e80169039c05af02e016b0ce005af33701690cd805a433501690cd005ba06601630ccc05a4332016f0cc405ba065016bc190058c33001668cbc059a32e01668cb405ba063016 0 0 ∧
    K [242,360,264,422,318,12,424,176,450] (608 :: 290 :: 248 :: 160 :: 442 :: X0) 10 11 0x6973c221195af3f958276fe77f8ae548b295bc945b4f4503f7d4abc2a0d1b3a5d101575f678529c1fc7920fdbe3fb74a2aeecdb0264020359fd9102af630bedc1117153a08705af471def7c26847cf353071595a874ebb3afb94742f2bb9b8221a326270611a9ba7b10daf28d7a2d0d9da2069cbe3a8535b5b0a07147d7d768abed1bfef4a631e2530acfcf8bea1487428b145328cd5e7426035592816428b512046bfed3f61973852e2820c7d51e7418681db16392588d7b340de35 1 39 0x14001005300000172000001d4d74028c06700a900c0028735c00a30d6c02a435a00a38d6402ac35800ab00bc02a40e800a9039c02af02e00abcd5c02a235600ae8d54028935400a60d4c028835200ae8d4402a001300a60028028835000ae8d3c029800500a18d38029834d00a60d3002ac02d00a180b002ba0eb00ab009002b102b00a18d2c02ac02a00ab00a402b102800a 0 0 ∧
    K [360,264,422,318,12,424,176,450] (242 :: 608 :: 290 :: 248 :: 160 :: 442 :: X0) 84 85 0x74fc1b2d2b240d50618388b85ab9d525b5af70901d8fc1e591eafd4bb84ce3e53da6e12b0e3888536c7a336f44da07eaaca3c14c1923e7309d37bc7a97eba5751a75aa2c41ee484bda2731fb573429ba5e4811d1422d432a1f6ecea540b0a16e17a0b3a3f5b9748503d5b5936460a42b82be45f256ff8c7decaefca781089c0e040c91838a00266e2bac5b863113276d1f960f9e800daf2d27a208acbcd7eaea17f297dd41d86f77e0b01dbf661e8369196b4a64cf174dec1cb283a5579b896fd621adf8a15b0ca5d6a58c82ab18cf2750661cc16e3807f81bd22cf2b89314628534b395d736e6470e25506104c64ca8574180c45d9b94ba160b4f81c5042fb9010ef3e471c0fa58807afb1b655c52cb3e450ea20be9b46dd0d882a60690bae01 1 35 0x3a00100f380c403d400101e38000062a00000fc8000014c067054900c0150c13a054904e4150e0ea054303a4152c02f054903a015240e7054bc0b8153a066054e8194152f0640548004c151800a054e818c1518005054800f8153a13c054e84ec152c02d054180b0153a0eb054b0090153102b054180f4152c02a054b00a41531028054 0 0 ∧
    K [260,264,422,318,12,424,176,450] (360 :: 290 :: 248 :: 160 :: 442 :: X0) 96 97 0x17bbac522c71887635c08f4607e06515c9eabd2f4f1dcfe89e2de3543d968531f144b86a530bd878b199ed97027537819da0b9e5117e2ec7f0865c421b646f1d6534a42d1a30e9881dbbf458716adcadd9343fcee299bd10edac015dc0b9ccabe380d99140fb4ff9a078d9d3ff067cd1fbbbfc4d9ede37bc7a1aa04f66db7ae7e14ec522f6a67475e1e89b0b3080f8857eb6b50613f57d41ad66fe10e7c3094075b6639765428075ee4071964c7c5c17c93dd0fbe2fc2c882dae2b1feff897fd5a77fdae29b9a0fe19556839f080a697342aa2350c6650d47bdbdfc2a37a873c30ca6adfb0c334392df81bfab00435c33c3c616965392f5495c450339cbd5c268f7ebb3975172beca74c6efc6c0040fc98d987e24dbe634 0 26 0x50000015400102f6800007b200001330d80182403006038d7c182c35e060b00bc182f02e0608004c181800a06060014182003e060b0154182c054060b00b4180602c060b014c182c024060c40ac1838003060180f4182c02a060b00a41831028060 0 0 ∧
    K [507,440,264,422,318,12,424,176,450] (260 :: 360 :: 290 :: 248 :: 160 :: 442 :: X0) 18 19 0x4cf4e35fa11eb8e07fcf41aeaddc3f7ce3a6ae32fe4bf06b860994a5861c71aab50ba335da9e1876b113bd718bcfab4bcd1102d98e38cb3b3304b4e5bed009a2a32e206577088ae24e2127a938ebe72059ae509f85e8baadf4b828583f5fb345f7e638cf928b0cdeaf1ec556008f58f74c84c3f970e644cde284983356872615780a8c5534f99d2c79eabf5eec27ba7bb23dfcb3caca96d371d46f640eabc023199526e80b9968ca79bc9b4d9331092fa446005ba810040293d9c3cda57be29c369434c35f9ea53a718e727de947324bfc 0 48 0x1000000d40010086800001a400000230db0048c36b0128004c049800a0121c3b8049a1430126001404a003e012b015404ac054012b00b4048602c012b014c04ac024012c40ac048603d012b00a804ac029012c40a004b636a01274da4049d36801230d9c04a40300123050804a41410123850004ac13f012b00bc04ac366012904f8049a36501268d900495363012bc0b804a213d012e804804ba00e012e80500489362012683b4049a0ec012e00300481361012 0 0) ∧
  (K [440,264,422,318,12,424,176,450] (507 :: 260 :: 360 :: 290 :: 248 :: 160 :: 442 :: X0) 8 9 0x74341664b7ce7fa6ab8445e05a665af9f30707a50b522807984d4dba6879866b61525c6fd848f32488ee9660ae81b1bcd7561c9cce2d45b38aca4aa141b6dfe651dfbbe4f01b278f83ade1aef83835eb0039caa13c24ae64aa56ef0acebf082f6e08f6c6b9e4d38660f3d5f7f9342a4913bc7b78331edb7e06114d23fb22ef9efd7d52f4285ff2fdde5e6bcad14d0ae243340776b860a34b9cbf9bd9758bc14b73380a42486c771a7303236c8ea 0 37 0x1400100368000004c067008900c0020c14200890504020e140008b04fc022c02f00830db8022413e008bc0b8022213d008e8048023a00e008e8050020936d0088004c021800a008683b402070ee0086850c021a0ec00860014022003e008b0154022c054008b00b4020602c008b014c022c024008c40ac023800c008180f4022c02a008b00a40231028008 1 0x45005 ∧
    K [264,422,318,12,424,176,450] (440 :: 260 :: 360 :: 290 :: 248 :: 160 :: 442 :: X0) 9 10 0x5a3531a41ab452be926ae601a47419604b0da3d9baaa06b3be9ab3e95a2bfea1b1e655f09abd1a80ed5facdb9897b2ffa3a9b275c8c46b786dc7c315e7492c89c0af6b05397ac401fba477c5f21ba2d423991e87b8c38f06fcc0c3b497fe2d2646e3a4314d03681c0c382ee0635244dfa6b16018e90bef33bedbaf7a6ad93477bcf2e02c34cff7797d40d125e4cba6bbbc20784d9ece3d3ebb2191441fddface50f6387 0 24 0x6800000ad36f0023019c0264030009383a8024c0e9009b00bc0260013009600280258005009800f8026c055009b0150026c02d009180b0026c053009bc0b8026c024009c40ac0278003009180f4026c02a009b00a40271028009 0 0 ∧
    K [368,26,714,422,318,12,424,176,450] (264 :: 160 :: 442 :: X0) 10 11 0x2ae6e8db49c231dc4a51bb70b8e321148e76ba0d16ed92010df636976d6159729d833fc0804ca39d01596c9539e92ce18b8207159adf24a7ade3b5a856a8e2c8c30a56e9183a4bf5daf1f160d5146c4316dfcd89e9628a49eb5fcf108c7e1d96d532049ad5fc28bb3c990e34a1db2f580b77759d23c07c494ccc3ddf2e0392fe4b95d8a981b84635985a471bd41e1e976e0038d1e3fb2d1e2b00c7db77ca318ac12f407d7576862e90e0aa2e464e566440979a32ff55dc3 0 27 0x1400100330000005c000001c800001cc37300a90dc802a707100a38dc4028c37000ab03bc02ac07000abc1bc02ac06e00a6015802ac0a400ab028c02ac0a200ab01b402ac06c00ab01ac02ac06a00ac41a402b800300ab028402ac0a000ab027c02b106800a 0 0 ∧
    K [485,302,26,714,422,318,12,424,176,450] (368 :: 264 :: 160 :: 442 :: X0) 3 4 0xd35e31dbbc32cf0c71cf4c704a0c32971cb4824d35db5cb1c33dbd875c35573cb4d30c32922531c304b4c35c14db14b0cf1c50630cb2cf0cf0ef5572e508b8c30c33470c72c30c264308d0c31c52da2c7f476cdbcf0c30d30a72d33e13d63c70930d7ccb1c3acdac30c73c373f5c91cd5510c71451c10651c50822c75c3182497c411db6d13cd2ee1c615e04b0cf1c508f0d61c6 1 70 0x70000006c146003b0ea400ec3a8003b01b800d8056003b01b400ec06c003b01ac00ec06a003c41a400f10680036851400e73a700330e9800e40a500390e9400f23a4003c8e8c00f23a2003c8e8400fd3a0003b0e7c00ec39e003c8e7400cc39c003c8e6c00f239a003c8e6400f2398003c8e5c00f2396003c8e5400f2394003c8e4c00f2392003b0e4400e4390003b0e3c00cc38e003f4e3400cc38c00390e2c00ec38a00390e2400ec38800390e1c00ec38600390e1400f2384003c8e0c00f2382003c8e0400f2380003c8dfc00e437e0039c1c400ce37d00330df000ec144003b01c000ef06f00334dec00e637a00384de400e4378003b0ddc00ec376003e0dd400f7374003 1 0x46002 ∧
    K [302,26,714,422,318,12,424,176,450] (485 :: 368 :: 264 :: 160 :: 442 :: X0) 15 16 0xf252f8f1f213f4b152f1f770f1f23041b6f4f0f245f1f2b44af5fff1f043f6f5a47271f240b1f0f1f9f3f7f4f0f0f24251b0b6f23052f142f0f5f5f74052f172f1f73511f6f0f3f0fbfbf67173a0a2f572f0f0f0f054f0f4f0f0f84044f0f6f1f2f231f1f3b14218f243fe80f340f0f0f2b1f1a01482f0b134f3f249f54111f1f5f0f5fff1fbfa43f0f0f5f0f70ff5f58cb1f1f1a3f1418353a1f04041b2f1f5f0f244a5f546a0f1f14073f3f2f27143f25052fdf24cf0f37083f3f0f0b142b03071f05 0 28 0x6800001540010076851403cc0f000f9029403e43ac00f9c1c403ce08e00fe8eac03ec14400fb01c003ef06f00fb01b803d805600fb029003ec0a300fb028803ec06d00fb01b003ec06b00fb01a803f106900fe000c03ec0a100fb028003ec09f00fc41a003f73aa00f 1 0x1e004 ∧
    K [26,714,422,318,12,424,176,450] (302 :: 368 :: 264 :: 160 :: 442 :: X0) 30 31 0x1445838ed219316d380f966b3b93384bcfc97d90a41923adf9848e5f93e78e562017910ae68ea6f074d751c3c170cd79131fc19c739bfce385c5eca72e1cd8b3cd3c260bd81fe1b78fc828fe1d4918ebd68a571512e99cebf00d7bba8196dd320d56889e4ba782883518fcd3538c5d1b41c62a569226f9022069b20a5b5a3c07e243d19d6ab7c27449a2f5969e6ea19d39ecb8497b31c1161bd09238b75bb02425a5ec9a450de1c9e475a990f419c6fcda336f1478c748ba6e7d40cca5422ad3bfe3a4e2706a1ed120719a454b7cbd56f5af600a62007d18d2c17ed8d361a87d3eaf127e299377bc1180fc 1 25 0x3a00000a50004030c0f001e9029407a707101e3823807ac14701eb03bc07ac07001eb01b8079805601eb029007ac0a301eb028807ac06d01eb01b007ac06b01ebc1bc07ac06a01ec41a407b800301eb028407ac0a001eb027c07b106801e 0 0 ∧
    K [714,422,318,12,424,176,450] (26 :: 264 :: 160 :: 442 :: X0) 9 10 0x5127225923bf618ea12c166f085f0a6caa3243110ec5a7d56f51b7f647c48cc27446d5e6e930baa00056073747390f1b856f51dd5d7e509d08cf01fc1d2f4e8051d167204b8921d50cf546b2fd047d4e89eb8b20020752cd56f893e2379acf9becc11a98dde97dfa99f86574e178ddc01b60cb8b3c0cdca5afc2e43f5e544fe8575f1a6e103d2e61e6aa13a80164a7ff7c5c078abfee0a66fad7eacfd54a463ee49286d261c50138c8c10eee9a238 0 26 0x30000005c000001303c002640a50099c1c4024e08e009b051c026c0ef009b01c0026c06e0096015802713ad009b0290026c0a3009b0288026c06d009b01b0026c06b009bc1bc026c06a009c41a40278003009b0284026c0a0009b027c0271068009 0 0 ∧
    K [384,326,340,242,422,318,12,424,176,450] (714 :: 264 :: 160 :: 442 :: X0) 12 13 0x5d149a5019ddebb64da54429e536ba06b745b77bb58a395181a38e6cf8b843102aedbac0877e603787bd05bb78fdd6f19aa895389d3c639a8cfcc6929a5c28d3b7f7c36c9a9f8f62e8b7208108f2e3a121aa0ee2b85e2f3af1b53f2ffbc1d562c21a25cd82d736a7244437b53d108de5a2edf6f43c49287f9dd7dd638e9820488c8f62fe393492fe30ad49c5516bceaed0ed51b1cb6fd9a8ee04e05aa5e7d8b1fd7363c7a13837d329f1372b6136d36d8310503da7be503d3ea9e78dfbcd7c5ae12f9be356 0 35 0x600000690000018c00000290f0803243c100c90f0003243bf00cd053403243be00c90ef403243bc00c90298033414c00c5852c032f3bb00cd0528032f14900c34ee803263b900c3452003343b800cb011403343b700cb0ed8032c3b500cb0ed003343b300cd0ec8032c3b100cb0ec003343af00ce04c8033800300ce8eb8033706000c 0 0 ∧
    K [0,24,326,340,242,422,318,12,424,176,450] (384 :: 714 :: 264 :: 160 :: 442 :: X0) 2 3 0xf0744e027bfad24b6fce93352d4da5ca6a0c82cab28bd8734486c443a2f470001b4ca8b2e81b35da6ef18948fb28eb090aef3080c2815ab3cd695827fa2a5a824ad6e881cbb54b57546fb377538a75a53f3515fa632a82b74119f1c47f607625d8a0b45ea394e36e71c29f6dfbc9bf646414867130d67626b57e00f9f354a89e08f2 0 43 0x363e1002d8f8000983df002c055c00b63de002d8f7400b63dc00260f6c00b63da0023055800b63d9002d8f6000b63d7002d8f5800b0155002d8f5400b0154002d03c400b63d4002d8f4c00b63d2002d8f4400a40a6002d8f4000b0153002c054800983cf002d8f3800b63cd0026054400b0150002d8f3000b014f00260f2c00b63ca002d8f2400b63c800260f1c00b63c6002d8f1400b63c4002d8f0c00b014e002 0 0 ∧
    K [24,326,340,242,422,318,12,424,176,450] (0 :: 384 :: 714 :: 264 :: 160 :: 442 :: X0) 3 4 0xe35c7aeb0931e11c70df5c7ad71d713f3df5ff0f20831472c71cb0c35b61c34c35cd2478d31d51f70c33ea4e35811d30d32470c30c33430c32470c30e169f2531ce1cf0d73cfb4b4830c32c7a971c90f32c35c74c30d7d4f3df8c604b1d7ed51c71e20a35c30c73c71855c70c92c75cb5d71c51632d33cb28505f3ef2492e30c508f3c3787 1 16 0x9000000583e3003c055400f0154003d03c400e40a6003c054c00f015200330f8800d8151003c054000f014f003c055c00cc156003c053800f7060003 0 0 ∧
    K [326,340,242,422,318,12,424,176,450] (24 :: 384 :: 714 :: 264 :: 160 :: 442 :: X0) 3 4 0xe35c7aeb0d31c95471e35c708a6d71d713f3df55d7c348b4c10cf2c714b0c358bac70d30d78e318b1ff5c30cf9578c93873474d70c30c62c30d30c30e29535c71d20cf0d77e51cb4c30c32ddac73e528b0c73c74c30d70713cf7d13d71d763f1eb19f5c30c73c1ac70cb2c75c67535dd0cf3cf2f10a328f8ce7c61d30c75c7 1 11 0xc000001d053400f40f10039029800f414c0035852c00ef3e4003d052800ef149003e000c00f7060003 0 0 ∧
    K [186,340,242,422,318,12,424,176,450] (326 :: 714 :: 264 :: 160 :: 442 :: X0) 3 4 0x38d71c58d60cf0531cb3cf1e30931c19df5ef1cfbc927f0c77cb1c76d30c35bf0d30d10e38d31ca4e70cf0cffcf4db1cd0974c30c30cf2c72c30d1e533cf1cf5c3dfb4c30c364e6d73e26c32cb1d70d745b5d36cd4d71d713f0c32c7340fd70c318658f0530d30c75cf0418d313f3821f103f8c90412d23851c31df 1 34 0x9000000cc0000013100400cc40000330ffc00cc3fe00330ff400cc3fc00330fec00cc3fa00330fe400e43f800390fdc00cc3f60035c03c00cd3f500398fd000cd3f3003b0fc800c63f1003b056000ec3f0003b0fbc00ec3ee003b0fb400d93ec003b0fac00c63ea003b0fa400c63e8003b0f9c00f800300318f9800c13e5003 0 0) ∧
  (K [0,436,340,242,422,318,12,424,176,450] (186 :: 326 :: 714 :: 264 :: 160 :: 442 :: X0) 3 4 0x21cb5c14c71c344b0471d75c7ac72cd1d71e21c16d713fbccf470e92c315b1cb0c35f62d30d76876430d31cdf4b0cffe32410810474c33832cb0c30db2870c30ca5858da2c70c34452c35df9530930c37e21d32434d718b0d71d70d713f2632c53d71d763f1fb5d70c39c72c31c70c92c72c50fb3475c61ca3db49b0d206b2572c3ad70c10961c3 0 51 0x240000010107400c041c0030106c00c041a0030106400c00a7003000ec00d54180030105c00f64160036505400e71630033c06800e801b003a003000c04140039104c00c04120030104400c04100030103c00ea01d003a805000ea00e003a804800c040e0039058800e41610039058000e440d0030103000e40720030102c00c040a003a857c00f64090030102000c04070035c57800e44060030101400e44040033057400cc15c0033056c00c04030033056800c04020033056400f8003003 0 0 ∧
    K [436,340,242,422,318,12,424,176,450] (0 :: 186 :: 326 :: 714 :: 264 :: 160 :: 442 :: X0) 3 4 0x32d724b1cb7d35c24c7ac72c14c14c78877d7d4f39f5d57c70d37c715b1cb0c3f9b4c35cd4da0434c763f0cffe32c70811d30d34c30c30db4c30c313f1c71ce3c79c3dcf5d35c30cb4cb7c71833eb4c318f1d70d70f23ef2d724b1d763f1ea3d75c30c794b0c71c324b1d7ecd15b0d33c35d1caf58b7cf09f0c7587 1 23 0x240000019c58c00cf01a003a006c00e800c003a807400ea014003a803800ea0120039058800e41610039058000e4072003a857c00ea41e0035c57800cc15d0033057000cc15b0033056800cc159003e000c00c10a8003 0 0 ∧
    K [700,340,242,422,318,12,424,176,450] (436 :: 186 :: 326 :: 714 :: 264 :: 160 :: 442 :: X0) 6 7 0x5957ff883a8488774816051d7de55e9fc8bbfd7b9e3eefe8044c3e3dd69e18de1ffc944b9cd4fb77edf44aa18806855d131ece6d90d54d3bf09c3ab7746cc4ae096e58aadf1cd59b83a12a348b37b85c069261545d85b1c52152a98a69cae1d6bcbfd16cbc838d967db980047cad651522aa2a6922d58e5eb2f67bf3d72b08c9d3857897f788d36c2ed6513291c2b7d0d820cd4016da43b2dcf248aef5819356d 1 20 0xa8004016400100190000004c42d006b10b0019a42b006b10a801bd429006b10a001ac4270065c03c018d4260069909401ac424006b108c01ac422006b108401b8003006dd080018141f006 0 0 ∧
    K [376,340,242,422,318,12,424,176,450] (700 :: 436 :: 186 :: 326 :: 714 :: 264 :: 160 :: 442 :: X0) 6 7 0x1bc818010320005331a185169a2fa7d3c211af2a80ff0db45867140391a0eebcf92a4071eb0c96066f196613bdf2b3a9c832e0d8be53118cb808df22cabb47a28b9d0627163d2721d413ea03f787c7200cc6461167aee36cae7cb21ff1d4f35bad9079783ff8a5ba0e074a65d30ff91f187d64c16bbac124ca327730379d77accb87676598cb35b0af8db60c8d43ebfdbe84cd1df3cd093393fb9ae7a710b2 0 16 0xa80040124000002300000064436006910d401a4434006901c801a44330065c03c018c432006910c401a4430006310bc018c42e006e000c01810a8006 0 0 ∧
    K [0,340,242,422,318,12,424,176,450] (376 :: 700 :: 436 :: 186 :: 326 :: 714 :: 264 :: 160 :: 442 :: X0) 15 16 0xf8f282f1f26442f019f5f1f831f1f8f5f1faf0c6f5f79523fbf50ff0f1c237c1f12164f192f0f0f56f20f4f0f5f3f4f7a0f162f1fd51d6f0f3fff8f093804021f260906232f460f0f0f0f06091c2f251f0f0f038596142c2c06161f1f3a0507260f0f33038fb72f4a0f0f0f2f16190628764f250fc7031f0f1d131f1f5f0f5fc3043f713f3605092f03310f1f5f96a11f1f40ff5f0f0f391402cf0f272f1f2f2f934f32115f693f39011f2701086f233313097f11134f2f0f0625082c230606161f0f18381a1f0f 0 10 0x1800000a20310015800800ea0010036800000e40000023000001a407200f5c03c03f800300f 0 0 ∧
    K [340,242,422,318,12,424,176,450] (0 :: 376 :: 700 :: 436 :: 186 :: 326 :: 714 :: 264 :: 160 :: 442 :: X0) 3 4 0x38d71ebac14c72df1cf2c75c70cb48705b5fe1ef53f0c5cc56c72c30d779d0d30d73d37834c77fb0cffe34420474d72cb0c30cf2cb1c30c28c6f8b1c74d30f7b450d70c32c774e1d33e33cb0d71d70d713f49b8d71d763f1e99d70c31e75c70d30c74c3ecdb9b3cbcd76cf48f7422cf4c31c5387 1 5 0x24000001901c800d700f003e000c00c10a8003 0 0 ∧
    K [581,16,0,242,422,318,12,424,176,450] (340 :: 714 :: 264 :: 160 :: 442 :: X0) 1 2 0x18ac6109c655ad2308de36bc6198d6b5deebb9c233cde518431c852158be328deb884f0f85e798c210842b484277d66108621dae2b084a7b84e727ce30a42b4e4b1e8c2947c63794f708425b8c6d194b53dced29ca17ade719425285e3184250bc61 0 42 0x4117c005045e00141174005045c0014116c005045a0014116400764580014115c00504560014115400504540013114c0068452001a11440068450001a113c006844e00101134004044c001a112c004044a001a1124004c4480013111c004c446001a1114004c444001a110c004c16400191108006444100191100006843f001a10f8006843d001a10f0005043b001d90e80076439001d90e00076437001 0 0 ∧
    K [14,16,0,242,422,318,12,424,176,450] (581 :: 340 :: 714 :: 264 :: 160 :: 442 :: X0) 10 11 0x26f045476052fd83a65cc59347309afbfb922338bb747e8a1502e80a3daf95117ca239e758e45ce6ab90afb61ecb37f9315a44a8e6c5321c1d7c1618fd591217e282298c5668fb1ba5589579f099e105ca781db83408ad55508a3a774e3f181a9f272a0f6319fabf3bdde6f334a0e6c23e6a30bdf8a8d8a45c7dc169919723606ecdc7ae1943e112f50917d3f3eb3eb93a31b6e2a257ff580c080eda31b02862f0d7b2a9c104cb43142640686cea321b7a 0 17 0x2400000230000026846900a3809402a646800a9919c02a816700aa059802a816500aa1198028e46500a99190028e46300a99188028c46100a3118002b800300a 0 0 ∧
    K [16,0,242,422,318,12,424,176,450] (14 :: 581 :: 340 :: 714 :: 264 :: 160 :: 442 :: X0) 5 6 0x2b30d4bcb3ad7c8da189b4e3f560d831243c31777a34c401886092c1d0683471e1368dabe0db061e10b348e880bcf21fea491bde07f96ece3259c75cad55bcb6d660a76c953204ae2e6fc00ce80d68664842c7fc605407c72962a82303d133194ace5edb63c35cdb454c5e3fa1cbfe8e194bb9dc5f0e16d3c2ef62498d3bc7dfc9b2d112fa69b383ced3774ccdbd3001c25 0 7 0x24000001300c40168167005a059801681650055c03c0178003005 0 0 ∧
    K [0,242,422,318,12,424,176,450] (16 :: 340 :: 714 :: 264 :: 160 :: 442 :: X0) 7 8 0xf14b171e59fae22fc791023938f02b5f8f3c44fbf5e23fdf31e47871f440911e9c7970e1e3819c3c3a70ebc300fe9c7a913dc39f81fd0842e03f870e1c3af2c3c3873eb87350c8410e023c78f42280850e1cc818fdd7870e5d32e1cfcfc13eb8f8f5e1d788fee4fae8e3d7a0f20438fac84492029c38764054874e64b8f2e243f7122472f1c39b865e640b768257061e3428b3e5c3990804086021908f0e240820258787 0 3 0x240000015c03c01f8003007 0 0 ∧
    K [242,422,318,12,424,176,450] (0 :: 340 :: 714 :: 264 :: 160 :: 442 :: X0) 5 6 0x82c1230a7d8793224f588167fcd13b9304b5aaed80864e9f69be7d77408471f6dc6991d23d754a8c70ebe9252a53e9a766f258b1344fe98e6d3f99036d0bc76a83201a019572d652326f61c04263b2c5ced3dcdf80a746cf1a654376a8c4e1d389d355a9995ea3d40ef7e5aed0d7e2daf4ecf709253521fea3ca4c535ab67c4b 1 4 0x90000005700f005e000c01410a8005 0 0 ∧
    K [298,360,422,318,12,424,176,450] (242 :: 714 :: 264 :: 160 :: 442 :: X0) 1000 1001 0x5a1b24325fe16cdf3885fccd476dc637a446cd2f05edf83da4305ef56fedc066b5677ed4f35e11b8eb7a9463454e12873e74ecb73ccab4e103df92691ed1fccca434e64afcd5dfdc1e11c2846bcab4dff0f3a9c85554ca3e5514bacddabffe57615ebfd318d53210e1b088c84c3c70b04cb9de7afc9c65eb739ecbc7ee018e257518ac0a6de5105b671d1ddf401b346e99dd0bc6d93d65e59b4c7ae22a1dc04dfce12e908dce4d365120724da2c11b5e8bd03f1af68d411024b6c9c13414768e8585fb650af4f3daf4dde33909cdf650b11f6f0f3be7508c9d15c1e2de71d623f5add645c74caf905c985851d9843ba90735e5dd5d3e5b45f034c2042b33b3bc4ccc9b18d5cf278be755200891574ba8f67c1074c965637c3235b26a1fb780fbb3a877f9e32ba2e1c95eec7488518287d37489b8d0218c9311aad0c4ae85aa0c34c11a134a44fb9751fcb1f42c4eb4049470414acabb0a7e0abdf7abef1f89f9d1ba7d6c0a88615e28ababca4a5eab69db2cf8341e52e30b57b28786114f18448398a7dc41c851feda0170a0a3ee737 0 25 0x3a000153a8008045c0000a1a800415a400108f3800074aa00006d9000005d700f3e8311d4fa244743e8911ccfa0c4723e8311c4fa0c4703e8e8198fa2446f3e8e8194fa2f0643e8911b8fa0c46d3e8311b0fa0c46b3e8e818cfa0c46a3e8 2 0x1f06d00f090) ∧
  (K [315,360,422,318,12,424,176,450] (298 :: 242 :: 714 :: 264 :: 160 :: 442 :: X0) 6 7 0x55fba83b75136d640a42cd2c5949852764872e4a283d26cd15ce3b6ac6253ee4d7cbd3244afce1e2980d4a65baff7aff48d389887444f41222cc8ff97fb9f7b5ae0508d0c50bd56eaa2313dc6dd2e583dc52a8027df30053bd16ef96f3f29fe6d1bb940dd9677c3cab211af95b5448a4c200aba9df328cab1bcf903b07e32a2273dad63feb5f48a6f246aaf566900b24829da17a7900524d 1 38 0x90000004c49600631254018c494006bd24c018c49200631244019a4900063123c01a448e00631234018c48c006a522c018c48a0069122401a4488006a521c01ba06600631218018c48500631210018c48300631208018c48100691200018c47f006911f801a947d006e819401af064006911f001a447b006a51e801a4479006311e0018c477006311d801ba063006 0 0 ∧
    K [360,422,318,12,424,176,450] (315 :: 298 :: 242 :: 714 :: 264 :: 160 :: 442 :: X0) 5 6 0x168a7423d9f94abe4636d9b98c2b09d0141d23b5ade5146a521ce099e5cc4bc15ffaa570b531bb946ae893042045fb0f63440f074e647cf30c0e43b0b3dea285b43cee48764d61fca728ad3cdf1aea3043a20f9d4a87ae3d907a522902f50c05f6995c3f19da12eaba46950685690e59cf4c217b9c9b2f8ad2fbb7d9b9c92335e5275e2328eadee9e3e3bafc4dd 1 6 0x90000007a063005e8198017a065005bc190015700f005 0 0 ∧
    K [168,178,422,318,12,424,176,450] (360 :: 242 :: 714 :: 264 :: 160 :: 442 :: X0) 36 37 0x2fe14f77d3373a461290d7c4dfbd9105de5be700d214a7065799a986ea64639854e1f0407e709c97c91951f957ad79eeccb3e620c04250ad42aa5692e0963e16e5684d2c4be7e4957d1df08a7a147ddab76a8a2df99a6a44771c59708a71a0a4184da274440828ed7093b2af4bcdcd40b382a6f79425ebbf3846a25854d88bbddebfc243a3d98fcd72050cbe648c3e198609c874affe5bc47c08fff8fb6fded168bb6a3aae3b92fd0a6b1eab2a1d061ca8571048b1ca8bf941b299ee33e600504bf443520561efa3430654151b4db08b5302ad6b14c73db2d16c5ba28dfd5d91c3e4e1f82eb5fcf780bcf2204af99c12a71dbc7bc7 1 6 0x301cc079c00000290000019700f0243125c0938003024 0 0 ∧
    K [178,422,318,12,424,176,450] (168 :: 360 :: 242 :: 714 :: 264 :: 160 :: 442 :: X0) 5 6 0x878000ba6ef0d9d6367d3cf289c78f06ca9279079218be0a6b6f0a331decb52de34918c3d16a8a6b3aafaba0da9e9cd3624512c8d0ba6ad82594cf186cb31991a321eea5a1fc6c8d5fadd4482a571629151eedfd6b2315160a5fb3866bc3fcf09e9bd09e049059a90d9e9725a42cd6ad0c8f9f79b38109abb96c9e27225ccf5affe17a61eee6b96ebe64b7ad1f62 0 3 0x240000015c03c0178003005 0 0 ∧
    K [422,318,12,424,176,450] (178 :: 360 :: 242 :: 714 :: 264 :: 160 :: 442 :: X0) 10 11 0x32a35ca0ed55d933181488bca185b178144a3745b0f705c590d00c631810b26de025b42907e98fe97c04da2e1249a8068a61a278b2adfc2c499943c2e42028903e92d73bc2e56484e718a5057f2178fc053a14f48072688e36e313e012e25a03af7d93ce380a562fa652f4b4466ddbfed179b025a8cd7c053ea1f78d1e2f60f1198b4fdc9b3495fae1e69a702fc3c7f04137f2eba71a1c3e486e19f 1 4 0x2811800e40000015c03c02b800300a 0 0 ∧
    K [692,388,318,12,424,176,450] (422 :: 442 :: X0) 180 181 0xf92bd7c7326c1cecbea0d61003d78e664db78a977e068385852fd4e43e2925fb8d120a9dbf0b486821294d466329f7c164cbd863a4f8be95ec80b6f7ca49d01be39da3a46621148ffcac67c7a9d4005a9e36d2df813b0946cf393a6536f1540b467d74b9e6bd554eebf78cd79b28a3eba439bfefdb12d5bd0429f15d9ca6d04ba4837168694123decafb04f67d5e70db09b58bd40d712e5408b1cfa26df62bece40ee6cf066ea06402eeadae6dd4d4218cf3e19ee9335551537569f816436ecf2c85c71f33e81d57a545f6b4f4a523b8497316e850091f361406871a65ce4cc18c9655ec5b2678b459cf7765e8c0c1815089af77c490d6d3d40424f73117b3813e509fac6d15110d522dc572e8307657366128f4297276f4fe33845af606af1f6097139274e39d5e45f2e3400259e206348fcecad3301f527a4fc4c7193776e368c 0 16 0xc8000039400000890000058c4a30b4312882d244a10b4912802d0c49f0b4312782d1a1680b4692742d2449c0b43126c2d0c49a0b4912642d244980b4 4 0x490080480a8005004047008 ∧
    K [0,170,388,318,12,424,176,450] (692 :: 422 :: 442 :: X0) 1 2 0x1eada0ff421c97e358be39abe1194a9a8ca109c65da42908be919c9f08c6b9c57139ca109529084ff2bc6f59668f84250856908d231acf978521d9c6b3cd2b1ac9f185b55a62b1b42708d71a8425684a5195a148e7708ea709563 0 62 0xd938000404df0010137800404dd0010137000404db0010136800404d90010136000404d70010135800404d50010135000644d3001d934800404d10010134000404cf0010133800404cd0010133000404cb0010132800404c90010132000404c70010131800404c50019131000404c30010130800404c10010130000404bf001012f800404bd001012f000404bb001d92e800404b9001912e000404b7001305a400404b6001012d400404b4001012cc00404b2001012c400404b0001012bc00404ae001012b400404ac001012ac00404aa001012a400404a80010129c00764a60016529400404a4001 0 0 ∧
    K [170,388,318,12,424,176,450] (0 :: 692 :: 422 :: 442 :: X0) 16 17 0x25c13dd0da626d081b8bfa3a7b71ddc64ed0cea470c0cd437638233ce810337a72d396e23fb835d41897d19f2f47e002e073ee970dd931b5e9302a40d88f945115dd1f3e44088062485ff7f71b41355dd752a88407238db054077ca2379b679c9715c3e3b2596de70d8bdfaf874022dd365bcae77c1bad6e1c76feabffdb425e2811865e20f6ca4682051c9214da07e6205bc05354879d2662e3ad841b17e9db92baaf345d7f646813fad1bf6b5e6a5359869c91540bc3af137091a36c23c0d8b3be6f8b4987de5115fd3dc5a411 1 4 0x10000007200000190000008c169010 0 0 ∧
    K [606,388,318,12,424,176,450] (170 :: 692 :: 422 :: 442 :: X0) 13 14 0x39a86c07d63257e482abd3b3c0c42f74fe138a73d1b24af3792858c6378883710faccec24e2bde7bc57a5cdd63a8c70d66e99038c77bc0217bf86ebd2d3da6fac4bb2e2873c4b2a91594bdb3929241c79d5b46840c137a9390633fbc4906fb714d18d4f21aa511ae269a7ba6873aa92227c22aa13463f6aa9e241b09a434188b53eb92765b3757411f7c35b3fcd8a0ae82e14e54373c8357d881d24df261ad75cf9e1caa67a9903dd2be8ce0d618dfa8a177b2d44d6a86769424137e4dd4b366a7 0 11 0x344e5002a8000008c000003b1390036c4e300d9138803644e100db02a4036c16a00db0114037205200d 2 0x4a00100800c ∧
    K [388,318,12,424,176,450] (606 :: 170 :: 692 :: 422 :: 442 :: X0) 84 85 0x136d9a16deeeac0b002016ef191901e8656a7e3a0546e7e9296ff7f8afb73761e63d34e30155ac8514bc1139faaebd16623ef93830263c70af5d9e83e2b9004fcaf371ad84ad58f17720548db7be452613a5e0e103faa94984e8c7823effe9eac630f6e843a788ca16a8687b0d5896bbcc5ba119e7e0e88e2642f5c5adb438f27b5d61801764629bbe336a05995eb9de4bbd574d2ea51955e1538e5eef108bf0f5a8ff05db68e617566acbc8176585f54775076fe5470847b6d1769a970d99540044cb427ff0875d729229a98aab6214722b12243092bb5fee7de17a0ba2738a6b0fadf8262e90d80db79f7c2475af6a5e7a8ef1fb4fab00b69659eb1674fe756e99b1404c8 0 8 0x6826000a416b008a8000008c000006e8000009700400231398040c001002 0 0 ∧
    K [276,444,318,12,424,176,450] (388 :: 422 :: 442 :: X0) 13 14 0x4955236b442ea71919ec8e00f50cf460550d3d6def237a25e40b470cb38c1ad46b20cb6f7bff6b749899ce7e8ac4da85463d290295332e8d07f9b5045a5e392aebdabc7a42aa78e25cf3e9874b5e0ffdc11806c08e4781eaf87d32db46d3ec8befeea58a40784ee0ede675cf9f0a2fedaf89a60e548e287b68502e045ee0605bbb8b263c84ac61c969565ee639671d7fcbce2c8a25531fa20ba00010467686772eae8e95316ff6fe8859806156e6eea575671907865fa8a37adff9cd0219c3 0 8 0xe800000a40010065000000540370069c2a8035800a00d640c8036c4e700d 0 0 ∧
    K [606,274,444,318,12,424,176,450] (276 :: 388 :: 422 :: 442 :: X0) 25 26 0x2117632a1608b539e3c4e8b470de066c68c4acb3cec89e77969e7568afefd8fc40b25f0da4b592387169cf8c8029db0fa38f09f40cc6b28825a9719ddcd58298f0247296479792079a9001f2697a130fb1235b5c5c4f223e6d96ed3672972253a7e199991486a59203b1986f52c7e326ec5874d4423d6c4b56676874f00d97bcebecdb91c20cad3d66da5523d7ae81558ef88e53a9644b237aee63b3356c320dcc037a2772398202bd3bf01b0dbc8075cc7bbdf197f22f3069df62c9c0a0dd00215f7e4249086ad07c7f2ba90c689 0 18 0xb000000aa000002f03d006644f1019913c0067c0f3019f03c8066c4ef019f13b8066c4ed019813b0066c4eb019001d40640074019b05a8066c4ea0191d3a406464e8019 1 0x8019) ∧
  (K [268,274,444,318,12,424,176,450] (606 :: 276 :: 388 :: 422 :: 442 :: X0) 2 3 0x1ec4959374bb34ed61283d0cacea070b003a653121d7283496d8053f897a344ec7344afbd4c4c6c1c7642893fa29d4298eea9f31af8efadf96eaafde92843d179ba1d6cf6cb0f4cd3e5c829159eb331d6b0b7332075c129ed5f25ef4f4782b12307548c03c52c1d89e40d4519554c25fc81c3599496b1 1 43 0x2451c0023146c008c51a00291464008c5180023145c00a45160023145400a45140029144c00af5120023144400a45100029143c008c50e0023143400ac50c0029142c008c50a0023142400a45080023141c00a45060023141400a45040023140c00a45020023140400a4500002313fc00a44fe002913f4008c4fc002913ec008c4fa002913e4008c4f8002913dc00a44f6002913d400a44f4002313cc008c4f2002 0 0 ∧
    K [440,274,444,318,12,424,176,450] (268 :: 606 :: 276 :: 388 :: 422 :: 442 :: X0) 3 4 0xfb18a4c32d35539c32c3ecb1530cb6d7dcfbf75c70c9ad34d30c38f74c35db7cb18b1d703f0c12fd8d70c70c30c7ac30c17d30c30cba9f1c51cf5c71c32e13f30db0c32932d74c73cb3ff7c35f73db3c39c71c37d1fcf6cfec38cf0571db08b3fb06f0d23c35dbaa32c74e22464cf0cb1cf 2 8 0xc8004005401e0013147c00fc0f40033147800fc0f3003f03c800c051d003 0 0 ∧
    K [274,444,318,12,424,176,450] (440 :: 268 :: 606 :: 276 :: 388 :: 422 :: 442 :: X0) 16 17 0x101276cb1a64194735a5fb69a29e254103d05a9916574218299cdb72f2418f1261073f17abb8c4240ed6a95e4574808a0030a764146003a40a28ab6082c671077809e27523ce3be9774403588f68f7847737df8251e0ed204a77f5ace960741258a37519806e3725681648649f293365494f467c7483abe4fbe4011ecb364abf4fc6c2bf14834d39ce849caa1d18dce0e09c496498d2c4fb1fde2ccc9935ca94e0c4d1b901152f3c5e97873f7f5b3fa2c21d115cf9806b906329 0 4 0xe8000007c0f4010f03cc043c0f2010 0 0 ∧
    K [6,444,318,12,424,176,450] (274 :: 276 :: 388 :: 422 :: 442 :: X0) 27 28 0x28fe65f575c58b42b672f76eae2ac9de6916d324732cb78a9a6c965522464584b7f449ce73f504145097fa2c7f0e88ae5c898d45b6aa863a903c4b57df1704d8e7f643f7abf1885fd39474593fefed41f2f114184341fe0cb511abd89c5a5571d626475005595e87656eb21c25a9abc1e789dda208db939f50f0339d5b58828645183054f4dedf7b6682ffd7c1bab0eeb4940279de01f55eab1f875592e6e822f00e7391210651de06275088a3fa351912c373308f369ffc06b54502aa3f42ab4f2c1f4565816e67d172fc4 1 7 0x3a0000049149406e452401b1948c06e452201b9148406e452001b 0 0 ∧
    K [444,318,12,424,176,450] (6 :: 274 :: 276 :: 388 :: 422 :: 442 :: X0) 36 37 0x1e5c42cba1ed10cb12f79459e7dc417b8f29297d33eb3455b948e4c9a741c5b87c1faa4f3a1ea0120bcc7b68a1a9a5c08d2841b5eee71c7f4e7cd04aa2915452594f4c16f34c84310df43d4d21b0c634b8e3c127374bd9706a8e9f3e8a3686fde1e5360987cd38fe88fff1c0f72d33bd4414a873ea4dc64d711c924f598832de0bba0a589782f1be6c19ea9e812d346220486d1e9cc8c9a5e663c625159cb80adc5364d26eb1e0800f5f5b9de1dce4fd99353d9def981652f27444a726c10f45fc38a8a21406a5e729ebe2d6af2c58332b9527db604e 1 1 0x3a000005 0 0 ∧
    K [0,440,432,430,310,332,318,12,424,176,450] (444 :: 388 :: 422 :: 442 :: X0) 1 2 0x2348c6bd9ce3297210b46b1ddab7ce637ec235d4e1194217c5690a421f85237f42777c25685a10852138ca9085a138c6748ce388cab6bee1085e5b84e918d63584214856f8852b0b42158d67dac2d3bc6b1cc2168421384652f625285a518421a8bf70dd2139c61 0 162 0x169400405a4001a45fc00765a30010168800405a100101680004059f00101678004059d00101670004059b00101668004059900101660006c17e001b05f40076597001d96580076595001b05f00076594001d964c0076592001d96440076590001d963c004058e001d83dc007601f001d83d800760f5001d81e0007658d0013d630004058b001d9628007658900101620004058700101618004058500101610005617b0010160c0040582001016040040580001015fc005717a001d95f8007657d001d95f0004057b001015e80040579001015e00040577001015d80040575001015d00064573001f45e4006c178001f45dc0040572001d95c40076570001d95bc004056e001d95b4007656c001d95ac004056a001d95a40076568001b05d800701750010159c0076566001d95940076564001d958c0076562001d95840076560001d957c004055e00171574004055c0010156c007655a001d956400405580010155c00405560010155400765540010154c0040552001015440040550001d953c005a174001682280055173001d9538005a17200101534004054c0010152c004054a001c05c4006f1700010152400765480010151c0076546001015140040544001d950c0040542001d95040040540001014fc004053e001014f4004053c001905bc006416e001d94ec004053a001d94e40076538001b82bc006e16d001d94dc006e0ae001502b4006e077001545b00061536001014d40076534001d94cc0040532001d94c40076530001d94bc007652e001d94b4007652c001d94ac007652a001014a400400ac0010024c0076076001002ac00765280010149c0076526001 0 0 ∧
    K [440,432,430,310,332,318,12,424,176,450] (0 :: 444 :: 388 :: 422 :: 442 :: X0) 2 3 0x3e6225120189686359b0e8b7716cbac54b86f66f6a1286cd283320401351f1b02cc5a349899a7e4c4f261c9db617921a3a13219caa16a5a4cf03f7b30b8dba1978a545ccdde11f8b559ad99e9ccabd1bd7f2afb4abe125579050a62849d229dcf12cf289d488eae6fdd75915c93f12748a1660a673 4 36 0x90000006917f002b05f800ac17d002b05f0008f5af002585ec009717a002696b800bd179002b05e000bd177002b05d800b0175002916b400a45ac002996ac00b05aa002396a4009a174002682280095173002685c800b0171002bc5c0009a5a8002905bc00a416e002b82bc00ae16d002b82b800940ad002b81dc009516c0029169c00b75a6002 0 0 ∧
    K [432,430,310,332,318,12,424,176,450] (440 :: 444 :: 388 :: 422 :: 442 :: X0) 2 3 0x24f825c1a2f912aad7da2325329d280f20104f1ce282977dd2bc9c75829783c2cd4aca743a7954c95ec9f0ea44332e967a7c6d341416de5295a6a4561bac53e5c667f26271b67cc2e76d927d67e2f3bb3ee0660488de5d06d68601900f536808d894b955af9b10a4ad177653c391d04b12b2d7 1 10 0xe800000645b5002916d000bd5b3002b16c800ac181002b06000097004002b16c400ac5b0002 0 0 ∧
    K [264,430,310,332,318,12,424,176,450] (432 :: 444 :: 388 :: 422 :: 442 :: X0) 31 32 0x1f00a7c701f5fa7d72290827c7e5f5fb884e9f0327cbe280317c7e1f229bd709f380fdff3f6327c829f10ce87e1f1397cbe222f91c06bf0fa7c3e1f5f8fefe5f4f87d7e7ecf87d3e3f112ffbe1f0097dc1ff0fc54b03e2f97c3e302f87dbe3f228fc3e1f6f87d90812f87cbe271a8fd7401331117e21270fc12df1e57c3e1f2ea7cbe5f140504e7f0f9fc8221bf9847e1f0fafc3ebf1b2fe3e1f4eb7c829f0fafc7e5e2f87c4280ff87d7fdf348fc7f270137c7e1f2497c7e3f3f95c453f358383e5f0f984445a3f9fcbe1f218223c5f1296042014f90a7e7d3b01c7c3f3f87c7ab7 3 34 0x8807800821830019000002140ad001d572007ec5c701fb171807ec5c501ff460807da5c401fb170c07ec5c201f3970407ec5c001fb16fc07ef06001f156f807da5bd01fb16f007e001301f6002807d800501f196ec07ec5ba01fb16e407ec5b801f196dc07ec12e01fb04b407f112c01f196d807ec13101fb04c007f112f01f 0 0 ∧
    K [430,310,332,318,12,424,176,450] (264 :: 432 :: 444 :: 388 :: 422 :: 442 :: X0) 4 5 0x6a27f2df4182af24da5b47cf476bf464a8697414e833b07fde4f58cc568107eafbd9dcd83af7a65304673f2e2b0d74e4d6d83a155b56db76673f77b06b8d9adc69fee9b259264a87287fafef66aa0494725ba2314935fed1f50184325f11652529accbee4c6cdb2eaea2ab96da3406712a544fff8f9eafffb8f7326f7 3 6 0x90000007d182004b1724012c181004b06000117004004 0 0 ∧
    K [298,310,332,318,12,424,176,450] (430 :: 444 :: 388 :: 422 :: 442 :: X0) 2000 2001 0x5632f917ea6716745e48298dd42a009e0f8a28d07dbd07ab338ed90fa6307e3696e4712e90e287ad71c0fb8998680b3f03846571e7066641fe77b711c95e370e364471705331a5cf27fb7b862bfa363e69121a815e3e8b8be5ee02a3aa4e512c57240a41d218d59668de7a5f34c85607dab9c68c23b073037933f468a836b6f4d837be5a5d3010b77e7681a7f232285c8392a717c5efad947154e5484b7f60689b1fe593f4f0cf5d0118bc7c917157bb05bd9f9f23198c679ed2eba417d6f168fc6ef6ca46567d6417c96afbb3ddb0168923348a894a6303e39596baae2539bde8684edb12107fe0880b50082206e3d5838b76ddc623a86017cf29baba12fa33a7145aed8bd3f9c9a21431d9e0767a4a67f878f8b15876f44361365bb6e6d5f7fff7ad934236b548d5c1bcc9b72ea51f10850ba3378924b8d6228f6675a6b07dafa868d98377a398f46a6b88c4e362e478a07fa685837c84dc88ce729b6f26592945429f00a188127783cd63461dbeb17f408a13ff74a72381f374cd2b87667f7dc715e4a35533fcf83613cb028eae7c3cf96b831e25613bb75877a6d157c6c7f90353b426b94 0 19 0x2a002018f42c03ffa0010e7b0000060c000018e8000389c00037438088329a03a018380084fa40001457000439f404706e5c011f4241847d091735f4245cc7d09172df40c5ca7d0 1 0x4b018 ∧
    K [438,208,310,332,318,12,424,176,450] (298 :: 430 :: 444 :: 388 :: 422 :: 442 :: X0) 16 17 0x77372862105a06e362be567064fa7e4573e0377608194739a8cbc9a7c7d0dedb004065eb698bb3d1db428f0e866bfcb1bd9580ddec3bfcf274b5e8d6f176e300eceadc8dffa5bdb12d81d05d34e215331d9f4907d0760397c912edb5fb97884cce21f1996b2949d47932ded4a2cd59a9d17ed1e244681afe49a6c6ededdb43c6b9005b875c85267b1f5b7b69656c2411a8f78a67e88139bd5eee42b12bf1517ebf5a82f1511f6005707090890e22f887d13fd0268fbf88673e3860b3390a9a00f151f3b32e7dba48c79da0de0a8012d7dd0b312fd35e7a235031d1 1 41 0x1c0f800768260010c000004e800001b45ea0039000000695e9010a84a4040c5e80109179c04245e60109179404245e40109178c04245e20105978404245e00109177c04245de0109177404245dc0109176c04241880109176804245d90109176004245d70109061c0424138010d575804170040109175404245d40109174c04245d20109174404245d00109173c040c5ce01090618040c185010 0 0) ∧
  (K [208,310,332,318,12,424,176,450] (438 :: 298 :: 430 :: 444 :: 388 :: 422 :: 442 :: X0) 180 181 0x3e4b3c32dbb2f269e031b41c74917038b069a91cdbc8a53c2dd56ce8782e93e3deafe850396eb17fd4be49c6dc0014ed113ea7dd60762fe74e74465b081ce1fdf1faec46f8f7aac599511bd472e5398379182b74d3d83ec9db6a74dc8f695bed9f929e74f9dd1bd4a6039aabf2d534886f83198695a4d24b2ff41bd16ec375ed2c77e5c67950ee1032461619eef9ee079b69fbfd108b133ae12d42ab47ca753375326b15859ae250c2c346320bb26b59641457797aaf2d12fb319481c3cfa61a0f008cb82c528e88a9c5bc26915bb44dcd0f576d8e470feb9b998274ca543d00a330a9f93071eb64129ea4514c84e9e8c08e176f097d149e8c4945aec82d5d9f56e3eb7dca432882d30fe056704656e115788cca838014a32224f5efcb9fc0653904eda1d7b148c80f31cb6866c3fd89dd06127a8479e9e5cc6c37017829de1ea9aff58b439205d 1 22 0x3000014fa00001e90000069c00102c84040078c0fa0b4b17cc2d0c0f90b4b17c82d241880b4917c42d241870b4917c02d170040b4901e42d245ef0b4917b82d245ed0b4917b02d241860b4917ac2d0c1850b4 4 0x4f01104e01e04d03504c01e ∧
    K [440,348,310,332,318,12,424,176,450] (208 :: 298 :: 430 :: 444 :: 388 :: 422 :: 442 :: X0) 30 31 0x3279c08319785b3d263f9d1f37fc155910a8d66ff5eed9c919401251e14f8356ee8318ab8c1fb1b0c6276321e84d4ed4355b7c55f07987378f633e3dab15d112423b67cfa868e6dc67b0fe7427e5a6bc5d6b285c8908a23e7e9ee7661e504ecba79c2a0479d382b9d0dc75ca6b73743d18bb6590f5ff5d11a7f2dcb4004379ccec756d2464605afe7079624e177cdd948d7c8149cdf4ce72ee42eaf8296063bb924f9dd4fb003c1de6f9d2132882341b0a0c54d9efb955518a8bccf0c650a5e381162e78cecec1daf00828fa614e7f692e9604addd67f68ebff4db1014c90ff6ffbe7a 0 13 0x3d0b0005e8000011c00000138088012400000800008009c0010105d7d807a95f501eb82bc07ae0ae01eb81dc07a45f401e 0 0 ∧
    K [348,310,332,318,12,424,176,450] (440 :: 208 :: 298 :: 430 :: 444 :: 388 :: 422 :: 442 :: X0) 11 12 0x13d496dadf706a9f3267616322b3aa71e0bd1c323c2b214ae1dc5eb21b4033bae4d243b45c268483476366980860e9da84ac6c73206a7bd7b78b01e3ee914d59bf68401b7feb2acefa71ffb46289680b4c4642825a6c7569923cc5c508ce7f56d10e0a2c973c16bee0468d3fa74e3693f6d382a33e2dd38d53dfe08e72c39d4a945b674829e1715cac3b4afa5cf9ea8aefcc26ea56f3e7598f6fbe71b2d76dc93e92daccc077bc718194c2d85d8fa0a6409d37b70d9b6de0821113dabf68da1352b7ea90b8fbff19 0 4 0xe8000009c00100170000009700400b 0 0 ∧
    K [310,332,318,12,424,176,450] (348 :: 208 :: 298 :: 430 :: 444 :: 388 :: 422 :: 442 :: X0) 4 5 0xeb7067b9cef3bd6fbe26b9a6a11e8ef572a973131ac59536f5bf0e4b4f41fabee724de15acb7d495eed2c34871f11b95188fc6f96349bb1cf51af085819471030c934d989f8b4703aec1f83931a2341967a517950cdc3ceaecf47143e3e90067252ee6ae641c35d89b3d9cfeb2d263a3a9166c51e3f1b0e394a9 1 2 0x900000057004004 0 0 ∧
    K [616,298,332,318,12,424,176,450] (310 :: 444 :: 388 :: 422 :: 442 :: X0) 8 9 0x3f72ad110f0cc7e0e7d972a71ff8fc9c19f8ebf5a6163659259f0da2793fd0de4a4e911c72a3130ceeea6efe077982ea7fafae350012caf0bc967cc7e4e920e335f52af0720fd6855858ed65a06fc478e5d238b6853216733aeae6e045224e1009d2832dd34c268e2add9c4541d9cff80db1c5484f38ceecebec4a9dc26662617b98d9b60d49e1a84a0ff0ace9a33bef90849405f9609aca88d19dcfd23d3864abc57f9ef8905370e67a20f5abb46 0 18 0xe8000009c000006300e800a40000015c01002245ff008917f8022c092008917f4022c091008917f0020c5fb008b024002245fa008b023c02245f9008917e0020c5f7008 1 0x50005 ∧
    K [298,332,318,12,424,176,450] (616 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 8 9 0xde7ef76ea672803d4bb71048962448d05fa9ce0acf11654ad112288994ff5f6580396fbabe13111f0f70cbef1410ea2cc8edefe5ead60db0392d1db8307021fa788bb844f036ab75fcf0eb83cc0f7630d2411cee4d697810ac18dcc81fd5e7c417861582c675efdde2ee2691730d559e9fb1ffa2edc48d7474de1fc4efe0b917e253c3f1dc8c551504155f3a4bfb878027c54c3ad4d9ae09874de74d2e2ff97394e52b5fb5ee27a7 0 4 0xe8000005c000003906100217004008 0 0 ∧
    K [208,26,464,360,332,318,12,424,176,450] (298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 4 5 0x371ac1f3671e08074140b7038fd3a189fe5e9332ffdf8ab890563fe31b366cdbeea733a90e29dc2627b0b10183f9c4708238410c37875aeccbe1b7ccefb7b228907c040ef7da7f375cb6e247f5a04e45b9d271b81d784c25fd15e3d6851ae138421e00d6b21a98f893508a72d2415df3e4664266dd58f437f7da523f94bed9beda30ce768873153603cb6090081244da6b2c8cdc6250e03b9cee52bf47 1 29 0x3a0000027000000aa00000290000007260c0043182c010c60a00431824010c6080043181c011a606004c981401326040043180c0124602004c863801090ff004683f8011a0fd004c8634013218c004901e4010c18b00425804013c0fc004bc3ec010c18a00431800010c189004 0 0 ∧
    K [440,26,464,360,332,318,12,424,176,450] (208 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 12 13 0xddcfbff790b4747ac1acfed714353c109de1fd26d94a6415902c71f029a59304e2c1d08229c36afcd281777994db85b0becaf8674ee2c567731c4f96f51b469d301509d42b4fed7c16bc65e548b4916308f2b1f0b7003d2c47768b1b16a74a01da00d19842b43d14a316a3ef77424bc93f4e584c1b4adac1b4168b4bc6f6c9dab5fad166f0008af70eb3e537e4615223d00b876a88f361909015049914ab7159e3879dc63ad3e7f7867044c4280635b9c832ac00a0ce25e15c72bf2c92159fa33ea7a5a3d5ee8394257018bf6d5 1 21 0x3a00000270004012a00000290000015a61a00c91864033261800c2585c031a61600c69854033261400cc984c031a03a00c69848031a18f00cb81dc032e61100cbd840031a60f00c69838031a60d00c 0 0 ∧
    K [26,464,360,332,318,12,424,176,450] (440 :: 208 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 6 7 0x4222c93494b24ca7356b08d23111f07f7533c5bf328cf53896d9ebdd06664758dcc0be0d7df13ad769f722e95941f0b4eab49c2d4d2b59601f81eeabcf1d745e18912dfefbb98e7fdd5790e6a9f2e8785d1de26adfe68a5b2a5c8dbe5a13fe1880a9fcbac890ff5996c2f61a51dc3b3857af842199c6c9319aad4bf3acf3e49b823c47694a3c3bfa2eddfbad193497c1ec7393e705c80e7c016c3040b52f18fbfa5e784d51c4c 1 11 0x1c0010016987001a461b006c863801890ff006683f8019a0fd006c863401b218c006f03f001af0fb006 0 0 ∧
    K [464,360,332,318,12,424,176,450] (26 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 9 10 0x122f204038ddb76ca85c58f962e0a817d7f3fd27768134c95063444719bab82947d6f7d153e2bde42ab82dbba34ddfb5417f9784397dca2cbb14bc9e5062c632b10afa8a3cb8bb370dceac8e4bc2680a0016e30ef0d3282445291f43fcb0bf9f5fe47f546ffafad36892d1d4e9f4237458a2b96b288c1e8393fe292ffa4a8070168a91cc34025043f21a8c8df88466e232177f748e6add354a6a216a0922ca74e11967e8ab89536c1db68ff218012e571a0787bf66137ecb776d567f1 1 10 0x7000000b416b002bd87c02490ff009683f8025a0fd009b1878026f61d009f03f0026f0fb009 0 0 ∧
    K [252,360,332,318,12,424,176,450] (464 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 7 8 0x1c26f2e1c223220a9272e2d71f159c3870f4439e1ebde4fbe23f8f1e1eb8c28097874e1c3af2e9e3a70ebc07f0e3cb8f61fc39f71fc38734756252c343871e1cb974e1c3852f452821e3ca013e3c3971adc8a23e08fa11844b970e1cba2467479f0e7e1ef0e1c3990e1d78aee1dc9f9224b8f0e9f3b92e1c3ca325e38f0e1ce99147cf82343c78f043438a0470b171e687171ef0fb72a297c102593871a25b8d044819502453871428095 3 19 0x240000028d8bc01cf62e007698b401da62c007318ac01da62a007698a401da6280073989c01cc07a0076989801cc6250076989001f06230075c2c401da6220070988401f1620007 0 0 ∧
    K [276,282,360,332,318,12,424,176,450] (252 :: 464 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 360 361 0x5ae2d523090abd64888aaa6adf3abdda7f6a936f8d85fbf90296ce0b0896b1591fcb334ce9c1966717d871f66b461b993bb1223a6021197148e30944760d3e989fd62ce09fa428c64eaf32248165ee2e129269161a7a89282c82139605e857409e154ff55f851d8dc88e26d48013062f4e97e1f18dc623f45e66f55945681dc6c7df4784375ab8373edf8cae47f9b2baf0956c6607caa228e7551c848dbc490da383a8f447ede762e2a049976fe4073d941355a1f2ab5224da8ef328d3c2f1ac881eeb86e428f6e18227a3f1b5827340111fa8c0d20ffe0c2c0fa4b6c13bd062bdb512811b84c8e097a3b8cb7ebc5af15044fe5d13cdaf113c0bf8d6633ec27a403d6cebf505ee6ae41a78088a9484638e4fcd187835092fed7c1d4700e18ace12e89f6e048582deff54ad2750b56c7acc160e66a389baca077885cc8a2404a72e7ff00ab873e4a05bcf1de56a6be6188e763063d2cf05827e8507829dadbfcc54cf919d4e208d051b4e1837098ef029c887f74d21 1 8 0xe8000086400107d900001b4407b032700780c17100168600285a19032168 0 0) ∧
  (K [208,282,360,332,318,12,424,176,450] (276 :: 252 :: 464 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 26 27 0x7105bed688337728daf8a2135ba40b0721cfa3a3de235073a621fdb2fadd577981fb58edf68caf6f5f86e4869b7d363addefd1eee3018bc2d78e4e161f1c83fd2668c0090448bc4e42895c58b9b1833183b5bd8b48045cb8aaf4981421a4799a6c6c6d7090b6c005568c102e41e5aeb595a01e45fa8cb2eccd5caf02cc5555ca7ca2fe737b69f4f06ef9a81d8a8a5d1cbff5482304b0271f2527416832f101e679d54eefdea52402780bb67a07398bdcdfff9b64b972c04824dbb4c293421eab78f17b25e7ff1dd5e37f1a5fb2d1b337e322fa330e2bc241c42f9ab7e64f076e725b6cbeb3d0834533c944612feb28aca30 1 28 0x183e000cc000003e8000052400000269910028f64301aa1908069a64101a69900069a63f01a698f8068c10101a698f4068c63c01ad58ec069710001a901e4068c63a01a318e4068c63801a318dc068c63601a318d4068c63401a698cc068c63201a318c4068c63001a 0 0 ∧
    K [282,360,332,318,12,424,176,450] (208 :: 276 :: 252 :: 464 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 6 7 0x9d43914abe7752741c09584b80b5708abda8bff8792bdc349fa9b99901db5e2b1b81dccce36d9b310cb00429e872d21f54c1db9685c7fc83f0198e11900e29bea837d597df841175d54d7dd50ef34493dfc1aba788785f7c87147be29044b73eb658bef19eb8be7045dec6931e92145d56755f88d253810499f5ec8d046bc9893461a6464c77a5b706b29679d5af9a6ab538f0afbdc4cc7d25bec96a4d 1 2 0x900000057100006 0 0 ∧
    K [208,360,332,318,12,424,176,450] (282 :: 252 :: 464 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 10 11 0x37e4c753ef2b71f8c7342954f0fdfec9f1e39870c7051d3b4e0b546d838532652ba6a013eb0f3601f3b8fb570c15510c122a984d6a90deb2384a0e25ccc1336ce0f7648ec37d060024edbc229c5632458aad814c45568d91121552a8c5e257f48a0032cfc9795902b3ffd09ac1287a4b8f270d291997708685e426e311e9ad488ec42b03a8247374d8fc07e9fd491d206806696d8711d09af4ebff0c107b667b6a803c62a71cbfcef40afc88885dfa0fe36ca9cc2a86d4bceb4775714d76826ecc53e3974 0 17 0x3a00000271920004c000002303e8028c19200a303e4028c19100a30404028c19000a5c01002a407900a3062c028c64700a30628028c64600a31914028c18900a 0 0 ∧
    K [360,332,318,12,424,176,450] (208 :: 282 :: 252 :: 464 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 7 8 0x1ec973e1dc864eb93f7a27c7e75ebc47fbe23f8c1e1c7579e1c7970e1e0ef4e1d780fe1d38f8c9e3873ee3f870e3c5032a9d0842a5c3972e5d3870e0769f3e38c8f1ef4b1f767e50c225c5870e1cba72e8430f3e1cfb0fe1c3873e1c3a70e1ff87727d799125c7874ee3f870e63da10e3c3873a2c4cf5c1c78f3e2d0bf122538f767c3970e3ca0a5e5cc910afc62d2e3cd02121409f3e1c501080488f 1 2 0x900000057004007 0 0 ∧
    K [616,208,332,318,12,424,176,450] (360 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 3 4 0x3dc37923f32ef0c3cc76436c71ca2c36e71e70ef6470c30cb5910570c33c30c37ca1e34c31cf03f0cb1c70d4fc31c72e96cb0e54c50872811c38d30c30c8fca14b4cf1c504728b9c3a493c70c30c62d148b1c70c71cbf8f0c32cb0d703f0c79f11c72c31d903f0c783f1d52ab4430c73c30ca14f0ca1cd4cf3c53ca0cb2e789fbce4816430c3289087 1 28 0x4015c006c092003b024400ec090003b023c00ec0e40033197400e865c0033196c00ec65a0035996400cc658003b195c00e46560039195400e46540039194c00e46520035c01000e46510039194000e464f0039193800cc64d0039193000cc64b0039192800cc649003 0 0 ∧
    K [208,332,318,12,424,176,450] (616 :: 360 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 8 9 0x42ca64d7900b24aadb8a5c5feea0e574cdd16796359d8b325d558021e7e12479ca75ee96e175cdcd28ffa3d96e59a54a23c4c1e28bc3e399e2dfdc32a73593850970634475f521bdf715cd7f8ae6aea08871d433f222d20da3c74ad124b329e17dd13835383e74df651e236a7d24529f4cd139ca8c5ea70fb30f970c82a210b0843dc3f2da8f027adce35906db657867a5c015c183dd5912ae6119cbf5d70fb0a5a57b0431e846ff841f23fd3b8a3 0 11 0xc000003e8000004c0fa00830648020c0f900830644020c101008306400217004008901e4020c65e008 1 0x51001 ∧
    K [616,332,318,12,424,176,450] (208 :: 360 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 8 9 0x2395ed6007574fa42e311aa24890bbf547dc2f8df31e2ed5b5b96a2ea4e1a51b59552e26ee9e853ca083b2a6fca62c3f20b71080f9ae4fea647433c4773094ad108c8a473a9e1d7e7fabdecd736f4ba535ce2814634078e4f0760f50b2178a00fec16be804bd5149afb3981be8274bc5393bb5b51f6664090be421e893866c56a7081c65af180273fe6140973bbd0f1e712191ecc0064cd4e51a 0 10 0x18228008665f00290000006c12b0085c010022c092008b0244022c090008b023c022c0e4008 1 0xd004 ∧
    K [332,318,12,424,176,450] (616 :: 208 :: 360 :: 298 :: 310 :: 444 :: 388 :: 422 :: 442 :: X0) 27 28 0x276d2d23a0f4fb531e60b0ede0b409758f4d8962690435019938c69dae9079625475fbf79363890d37736511efff0ca4c61a0585d65b9318239cd0fb43160312129771ceef027936b7c5a02bc18a9b3b6e01b75eec57ad851d2eb08d32399311bf9e98a1f7775edafb15ba321ed20d6d0fda8881f4412bdc5ecbfb4ce39f801695bd5160a41ca532d7eb8a344179a754e364b16d99ffe3f2913ec51d9e4faf0a2d7b3d177cbea1fd49039bae7c7866fcd714d47d698f01c8a5599252149e3e082bb7c103a291 0 4 0x10088005766000170000009700401b 0 0 ∧
    K [392,458,318,12,424,176,450] (332 :: 444 :: 388 :: 422 :: 442 :: X0) 4 5 0x729615daf484f07b47bd5f26e689f92bf011d412c89ed1dbb76a860e81898cfbf840e3a19529916981722337d37bfaf0ccb3b1fbfeda700be2b2715034ec49437e15e0c27812f1d3974ce751fa7d7a7044025bb0597a6c3aa81c19ff6955ffc1b9791e823608e79d8ef6dfe9ad97bf1bf107f6223e4a7c5132c92ba15c6bbcb391d8 3 15 0x2c00000490000004c6680049199c011a66600469994010c664004f01f8013c07d004f01f0010c663004e8408010c662004bd9840124193004 0 0 ∧
    K [2,440,0,458,318,12,424,176,450] (392 :: 332 :: 444 :: 388 :: 422 :: 442 :: X0) 4 5 0xfdc6b9bb5d7d6da01761b4d6ea6eee7f7f262b4f8062005d9ebae83f6467818563ec85246ae79e55ab4433a3bcef52626a36fbc542b4134875ea26200e9837ee5a945f570ea88cf0e8651550f6b9dbec40ec76a2913f6e637a4140769604ae446080f134bddeafeced57024796ee5d24ee55eee6dc20b3306b3a9eb4a8327f3d3190ecebb119c13f3c61e2d52d544 0 54 0xb000000401b2004019c001241b1004f01f8013c07d004f01f001241b0004906bc013866f004006b801241ad004906b001001ab004006a8010066e004906a401241a80049069c010c0b3004d869801001a50049069001241a30049068801241a1004019b401241a00049067c012419e004019b001240b2004019ac010019d00400670010019b004006680100199004019a801241980049065c0124196004006540136194004e812001000ac004d81d801360f7004d807c01360f6004002ac01360f5004d81e00138669004 0 0 ∧
    K [440,0,458,318,12,424,176,450] (2 :: 392 :: 332 :: 444 :: 388 :: 422 :: 442 :: X0) 2 3 0x25f28a7905e1f136e960e9e52a03d8a5683e7191a2cd0c56e4aef307d1e7b85916de9df07a7e8e1435d78788ce6aab9b644ca621fc7511312b111fbc8794beeca0ff7e75b075a764fbf2003f28fb7a7685f362cd8519e45a2c0431305f92881ec1b62131d108b7364 0 51 0x24000001006c800a41b1002f01f800bc07d002f01f000a41b0002906bc00801ae002906b400a41ac002006ac00801aa002906a400a41a80029069c008c0b3002d869800801a50029069000a41a30029068800a41a10029068000a419f0029067800a41b3002902c8008067400200674008019c0020066c008019a0020066400a46730029066000a4197002906580080195002d865000ba048002002b000b6076002d83dc00b601f002d83d800800ab002d83d400b6078002d99c800a4671002 0 0 ∧
    K [0,458,318,12,424,176,450] (440 :: 392 :: 332 :: 444 :: 388 :: 422 :: 442 :: X0) 4 5 0x3d72c16d9b0fbad19986e3aad81b78b0b14c274351a7de7fca5c1af2316acc2c731838eb7bd7d7c8d6a9acedafbb429c3f55167d3f2c8f67974d0b3e62c26b186fec56169f69976897618d3ace36f7bfb537c9c264d42d7554a3153c52c56a838e5d82ca4000ab6623c31b1b0de41cdee35c04422ffcbaeac6c03e 0 13 0x2c000001019e80100679004f01f8013c07d004f01f00100678004019dc010007f004002d0013a048004919d80100675004 0 0) ∧
  (K [458,318,12,424,176,450] (0 :: 392 :: 332 :: 444 :: 388 :: 422 :: 442 :: X0) 4 5 0x101de20604dc48cda687a15e2de0ae46ce01e5190e6dbd61379a3d3b7ff00825e0d7787833d51ae458f6a353aefc150767a3ca47539c950a80be205a5b800ff4f6b46db5b64c11f769ac82194be6682ebde943436b469c9f98b415d908ad9770a375fcfcd0f221ab66b4838029ef3356bba56153391de 2 6 0x90000007c07d004f01f0013a048004f01f80124193004 0 0 ∧
    K [487,318,12,424,176,450] (458 :: 332 :: 444 :: 388 :: 422 :: 442 :: X0) 2 3 0x15bfee00bdb12c78dc371c51a12843ac183c5abeca5119f114b50b96443b5e0a40a8897604c909e25ec009d5ac47b0f0c756a80d5a7ac5c2151695c84e0a37372b5a4b71e739b5ca40ff27f18148989a27c7f9377a84a5d1922621d2c30947aa5645d5ce1741e 2 56 0x75a5c008f6960023da54008c694002a1a4c008c1c300231a48009a69100231a4000ac68f002b1a3800ac68d00291a30009a68b002b1a28009a1c200268704009a107002685a0009a68900255a20009a1c000231a1c009a1bf00265a18008868500269a10008c68300239a08009a681002b1a0000a200600268418009a1be002686f4009a1bc002b19fc009567e002686ec009a1ba002686e400a11050026804c009a1b8002686dc009a1b60026841000941b5002b59f4009a0b50026840c00ae67c002686d0009a0610025d9ec008007f002 0 0 ∧
    K [159,318,12,424,176,450] (487 :: 458 :: 332 :: 444 :: 388 :: 422 :: 442 :: X0) 7 8 0xf7cba94e8408e2efd3176e1a3272b59bafde7efc1ce1c7ef7e9c3878cbdfa70ebe7bf1e5c7af1cddb070e7c07f621e3a4ae1c385145c08f2e3c3873cfcba2023cb894e05fa1cec77870e5c4af3e1c38f4e54380febdf875f3dfdf335df80fefc47a2abcea774547811e7c3191c1e381027c7a0fedc0d209192811f681011e5c7a402047873e3c486 2 5 0x2c0000012442401e46990072442001c1698007 0 0 ∧
    K [318,12,424,176,450] (159 :: 487 :: 458 :: 332 :: 444 :: 388 :: 422 :: 442 :: X0) 120 121 0x344c5ef5fc3576ce3a40d60919d745a4e09d93fb15386e31c3db6530a77b100e0ae52b1acab9704ebadaab2bb0f472b780554054e2821edd0de29ff885e5141ce0e675307190530a8260a9d7e9d3e2ec600072bc1780111f14da35b7d43e8b383fabe1b0ccf3f1769d383ec6ba86108944850e4e3437f31f66553c9312336a7d539b8360a9eb79ea8a15e0085f97d1d7a22a946b8e03738631ecb75b6697cfe93112ae75cfb7b7e3599525fd103820d31b8a36ac2d9db86fef95ef7c766e46a8478976dd207784c8bbc3cb19b1edc09066baf3630dc05fb04f7227e8676ea29eaadcce92e2eb324132bb60ba596cbc24 0 2 0xe800000a400000d 1 0x5001 ∧
    K [360,472,376,12,424,176,450] (318 :: X0) 240 241 0x3410d4b7fd6cfa9d4e0b92b0ad3816218c949ff5022665ca11f94c473e0d1e77d9c3b7b414990509739be16e21b0f8d228ced2f695f2f4462420eb72db78e5b5cc102739c1bc3f37cdd03e2afeabde547c4836162b01216c35b7d2b2367b426dfa97c3f60844486f702509dc001236a230267f6f67efe5dbb63acab293398e60601c924983d0b4783c1696fb9cbfdd8967b4b68618069c3de08ab51236d7361a9465b41f3768bf50d2120cde48d49dfdb99d6d78f9c27f5ffbad9ddf57b521f0ab758e7f96034a743415bed322c3301850a48ec852d404097ffc088c9c83ac0e8ef88142345c9212c85b7f93f771ea6e9d94ca3905c97f58bd6ecc44c64a27800e40391548fa042cf30e52e37763f31315cda6c126794f490ed8f34ac4809f8eeebf5d5882a93f223d935d40e80264c7ee7d05dcd59376089 2 31 0xe6a204671a840dac000006e8000235c00000dc800018cc1cd0f0307303c241cb0f0907283c246a00f091a7c3c1010d0f0307243c0c1c80f031a783c1010c0f091a743c0c1c70f0307183c0c1c50f031a703c1010b0f0404283c0c1c40f0141603c100b60f0401243c100800f031a6c3c0c69a0f0 2 0x52029003056 ∧
    K [472,376,12,424,176,450] (360 :: 318 :: X0) 17 18 0x193486dcefc83ebce0c25c41862c5ba5a3bda3d92a3e3134b9e350f7fa3eae8c02685f6308cf477b9deb2245665ce08a62f592c6fc243c0aa5e1b5f670afbd8074a698c7de0710ee7b4816f24b6e0241dc900ab80df10241d8e31bffb861814488a08bd3b2748146a578c6651db9cc440e3c1aa4dff619c8e3fcfc0fca7091132947f291fd62a963ca908c5bc728a21f0d16211ee6b884765741a33ffb1fdcbe7c0d6bcdd2c2bfa561abacc75 0 24 0x1000000b200100140200044c6a601130734044c1cc0119072c04641ca01140434044c1c901130720045010c0113071c044c1c601130714045010b01140428044c1c40111416004500b601191a94044c6a401131a8c0450049011 1 1 ∧
    K [172,376,12,424,176,450] (472 :: 318 :: X0) 13 14 0xb30cb746eaa61f1462a405c01ef894899cfd0185404418137ffae99950d56743d9f42a3a1ed29ca60b1dede97db920fa345f344753ad3786d839ab57db4ba7c5293e9e682a55cbef7c6b0e952697bcf88d2ee09a8c86190e39b637d6973945000334645fc3cea869cdfd40e0face6d785bcb4c9eeb9c3f18673bab20c44c30ab0a99686e496bbebd283e704c031ada49d76e562814bc0f6373370af80943888e725a958fa85208f241a3b6cbc5c0302793b148fdf4e80ee1 0 6 0xd807c031603700121a9c005610400d58738037514800d 4 0x100500400801a001006005 ∧
    K [426,376,12,424,176,450] (172 :: 472 :: 318 :: X0) 26 27 0x2aeb64940b59951c7a11383a9960cc7cec543519da05b2a684d24864cfc2b64fbf982e91a3aa62c03dabdbde476f8d5454cae2e6fc174d54cfe7408d7daff8b3497c54a545fdbf464a6be426fac580765f7e92da9b953bf1f64824d715db112cc41be4cc92dacc3497590cccc96023d7e296eab4ddcc12a1ad4a9a138a25bc06c4cbdff03f1909c0cab934a366948a5772ea402aba8b17946c90a280686e8b96832b956b251392389a9ee5420691017734e423d96809869e5d84e1ae3b58f215778a6070a12cf24681235fa1db1daad935ce2f68a5a1457ce 1 16 0xd807c05ba000002580080062002002b000800a400000291ac4068c6b001a31abc068c6ae01a91ab4068c6ac01a91aac068c6aa01a91aa4069a6a801a 7 0x20002055001054017053001005002018001003002 ∧
    K [376,12,424,176,450] (426 :: 172 :: 472 :: 318 :: X0) 13 14 0xa1a352d0e19db6a25ef7f84c2b7125478c3046e68708506893f9b8194ff1d1cbb32f32eeba90a6a925bca37924b494e92bad94587e55af04a7d8af4503a6422a572d4db7db80e64ba21568fbfad9afba11ea9f319c8bf3f68d069bc07cb33e14ebcd3663ae751f5ae3bc4c0bb7d49ce8164589ae3aafe7e05ce87c9ffab32c4050ba43ad144f8c92825dcf5eea913e89a9c4a460337d3f2716dbfd769209fe16c69699661 0 3 0x1203f001e8000018e025001 3 0x5600100100a000008 ∧
    K [628,192,382,12,424,176,450] (376 :: 318 :: X0) 21 22 0x3f8e6de77354224e6c98a6eee118a2038d3f795dd4ea640df8a4dd1c5aeb66f9a241bac75d1b298e348fa71c0f8f834b336747868ac9e17d7db2a16d20d5709ee3680a3f464602dffc00cf4ca3f41a9d33cc246afffeaaa8e4dc7548bcd21fa241b4bfef3e2f4f73a77d2f450c2998f45c12f1c7a6720ee0fd3bd850a06a156d77b078bc0cdbbbfebf2e4f9fe4f8bb12e930177d3c847a616378c5bfbcb6310d29e0d5fb8313dcd9810687164c2f59300908e486ba11c5c629f79d6a5f8b6d794829d192b92abec7d31b103b20f0e3 2 14 0x50000005a07b0010015c025a00000c3075405641d40159c08c054c1d301530748054c6b301530744054c6b201530740054c1cf015 0 0 ∧
    K [192,382,12,424,176,450] (628 :: 376 :: 318 :: X0) 5 6 0xad88fce4d35ed6593cb10e8c5e07e1215789c630273993a37002b4bf3dcd5c7cc99e9b96e6badc7dab230dd9a765d11575e857fb4715c58871e64422302b1e356c5e0b745d1a51bfcd6d47e08a18f2bbca3a184e24dba9cd591a94f97f9a2d0f20c4b591cd4e873f535a194eec142770ab5b5a4aa6ffeef9f16e72f3838eb6fff36441553a41f57b11 3 12 0x50000005a07b0023075401641d40059c08c014c1d300530748014c1d10053073c014c1d000531ad4014c6b4005 0 0 ∧
    K [422,628,382,12,424,176,450] (192 :: 376 :: 318 :: X0) 12 13 0x333902148496b9ed29145f8cc67194c4d8d17fdf671f276915aa1f46634cd5b3f561be1cca8402a09f54a4dcbc29cb89d02908888c29c825156f6a071edb2e233a523f521d24301105b92d3ed30bf25bb7e77ec0705d719d4f99c77eba79b9af567b64bdac6c3ec154f4fe06835e9e6d4db729740805ec869c17faa4905672703ad192903d0c797374e67cec8453b260945bebe2363d4d6ad4981e3836bb02740c0d2fe00a87cdfc9cdb88487103 1 15 0xa0460036800001a2001001c800001841d800131ae803246b900c91ae0032410e00c91adc030e1d700c9c758032702300ce000c03016b600c 0 0) ∧
  (K [274,628,382,12,424,176,450] (422 :: 192 :: 376 :: 318 :: X0) 96 97 0x5ec3d5d6c49f9711bf13b79dba9a72231a93090a001d52d768b10b4231280ad922b0b7e801302a3434da6dd0b7e204d8deed73d581f03da88d706e77a1b7830dcc8d3611ce1d5eaf6d3daa5be17d6906eb30f63d98a2485ba05577b650d275ab205b8001c85b586b29681b5f0fdcb210005d630b4c7df90e75eb075bffdb049e029c7173c0f6386034dc9713125f3940f4bc9803b37ee78556672ae120a3e2c6e8689be116815d1adf66115f2aa970761d8c93af239bb5ea315dd3da412137c2de3e3db325206100f1738912f4ffb92d06c985b7497e9883f8a49a29ebb2d9f2d956a26d817f5720e8af2c3a5693adc14c5daa44866c5aee05689e707a7b701e72184c300106f167eee0ff5008b3f3481abdc6b8f19a119c0fda0b50b6ac80cb9510d2e27 1 15 0x1a07b00229afc074005702d180c401810b0006c800400b0002006880040b4a6be01d71af418270230606820418046bc06031aec183d1d9060 1 0x57006 ∧
    K [628,382,12,424,176,450] (274 :: 422 :: 192 :: 376 :: 318 :: X0) 14 15 0x248ad99c7782c1aff35d39857a1b7a65a255aa672977cee06b7f5cb2c0bd26ac55c46eee6c14e00ceedba77638ef12174103e31ce5f878228d4d7b41732938b5a26d5efe53e5f2a248ca0a2f746eb3438b636a18264ac27c94ce4d085825352d1efde439bb1cf06c221755bec1f96280ca92442eeb241f7a97d5640491072697053f29b2845f282c4feaae8f6654137a5f4269246fdf09f222e6a197b328745d3b3e6ce597af3ee2f52f262c38b43cd88363e42ad9395260ee6c58f429347691d62750959cad3 0 7 0xa6c00030015c01cc0000011007800841d80029c08c039a08100e 0 0 ∧
    K [242,274,600,382,12,424,176,450] (628 :: 192 :: 376 :: 318 :: X0) 84 85 0x1383d40e8c7bfedd7c3c952b0230879694465161c393476c934b9c74d517d6e24fd71ec3388f8a1ad99c33c7163dd07569328136e01ef11574a8c6a3c2c2dfcdfc306e1fd4131968d7233c9cc97970413915fcebe18eff4000d6eea4dbdb48123e2af71c9674dffac112c9a5e22de17efc617fb3af2ad30f57d1412024c8cc3162e22751d5388e479bb3c64ea5e0e5e71f152e192e98cfd6265d4cec7ec9efab497e5b7e5ae7b6f170d406361078af5e6fb69af36e88cd6ac7d450f1b6b653e1fc6a51c2b7ada9ce091cbfcdbb1bbc568529f4468ec5bcf543d3201d70d2d5f2c6865065906da4f86285f18b3590737629751d96d8bfcc1e216cdde52282252162fd52dab58 0 41 0x32001014c0008051c000004c800000a200102831b78150c6dd05491b70152711105491b6c150c6da05469b64150c11005431b60151a6d705431b58151a6d505431b50150c6d305469b48151a6d105469b40151a6cf05431b38150c6cd0546843c150c6cc05431b2c150c6ca05431b24151a6c8054902dc150c6c705431b18150c6c505431b10150c6c305431b08151a0450545014815016c1054 4 0x2201400900102100200e014 ∧
    K [274,600,382,12,424,176,450] (242 :: 628 :: 192 :: 376 :: 318 :: X0) 21 22 0xfe19bdb324aa8d08ad3efb01f14b9f724e0a6d9aafa8427b9af93005673060054c096c83e92fc9a0aa0ea266ebf53c9690d88a320799e6bdf3609018c49419cafc324ff18806e85692649d0de03a06fc10f00f0751754f4358826a6673ebf5d23937ce65f869db78fc653c1dde7dd4421e095ad80bfd5a4d244087e1aa5c9c8419aae2463e21e62decd3bc9c08861fcc89f0ca7a038eea69ef4e3b2f1e5b1f676a1e10f9509bdbf09eac2d38204e837a34a0fb0058db2492eb4fa92132a286578d46d13bf0967f6de3d9330e406efe4d7f8072c77759fa289395547a6 1 12 0xc800401b20000048800401da10f015902dc054c1db0159c444054c110015682a4055a04501550148054c1da015 1 0xe006 ∧
    K [600,382,12,424,176,450] (274 :: 628 :: 192 :: 376 :: 318 :: X0) 29 30 0x1c4c2c22c53cf90e7fe99a7294f3be185e51b5ea84bca66b293f2e9c04e5b8d0b48b69cc566e6a22ca20d7a0d90a066c0e1f9f4482d8e72755327793885310348173436356d36033a70079d8f4c65fd543bee6fb2eb776d5bbfe68a937192c4c2cfb7f6a725f5bb3282332d8bf9f2f311d179749fc4968b2122581581bf194218cd9de8677fb6745c07ce9fbd5c1fb8bcf96a9ebbc8de095b1b789a7c189f3ff62940d896e83603bcbad0fb91f70208a664fce853564db69ba40f38d7837680bdc932b1d3f9c01a19669077726d0745e2ed7095cc194088d6a 0 16 0x680e4004a1dc01669b80004401e0017000001226df002c8000009a10f01d902dc074c1db01d9c444074c11001d682a4075a04501d50148074c1da01d 0 0 ∧
    K [667,422,382,12,424,176,450] (600 :: 628 :: 192 :: 376 :: 318 :: X0) 7 8 0x387ee3e7865d5c797051db871a1c1971e6dd37aebd7877e5db29223d3ba9e293a70e984957ebca8f0ebd91f0e1538f141d2212e58b971e1c39f143cbdf5efd0852eec3870e1c0af4e2828a554979b083c79a1e24c89129c1728e1e33f0edcf8a041ca216e7c7af0eca7913efd8df1ebcf80fc7df87826938f1c7420f26040814e1c9971e687891e4c101225c0e64e0e7a4680d7992c14b9328a408134489990c1c38a042cb8f 1 37 0xa6fc00530000007200000231bec01e46fa0079043801ce6f90079dbe001e70230078816c01da6f700769bd801cc6f500789bd001da6f300769bc801c96f100769bc001da6ef00731bb801fa6ed0076825801e46ec00755bac01da6ea0076477801cc6e9007e9ba001fa6e7007e9b9801da6e500751b9001d56e300791b8801ee6e1007e000c01c11dd007 0 0 ∧
    K [422,382,12,424,176,450] (667 :: 600 :: 628 :: 192 :: 376 :: 318 :: X0) 5 6 0xc4b6599159346d38d25586660f638e5d13e31386ab4b7c56c5c203b0091b5b0fb7f512b3a6b969d3648ac08aa3c2be0bf035066e5392b57acba3dab9a2867be78f85cc13bc515c41b0c61163255b274823ff004fc557f38a34a558dca93d4ee28517f4dd03d40ba1735abe7a806f9279ce92cf8f500acabff7e8f679e5646d7245a73b207371970a6b 1 7 0xc00000190438014e1d70059c7580167023005e000c01411dd005 0 0 ∧
    K [284,382,12,424,176,450] (422 :: 600 :: 628 :: 192 :: 376 :: 318 :: X0) 17 18 0x3f1b4bf9ddff20e3fe474009eb0257b22035fb0a0f3aff98594cd1f5e4c3fbc3fd640e62ce1fc2aadeaf7098990cfb8d39cedd2bc275202e2cb1b7e5eca4b2082d4bf04ab1c30a465792059c67e2d4857fca8139fd4035d57935943d568eb631dec69a71936a6863c6085d1531148964abfb2940a6f474cc6b9cc5eff1b7e3611a3e4baca206a14c6bbe0a9b19fd7aeddceaba79c6a9e90f548a87631d480759c9afcf6067128c17e505b84a7987b4824a91026a54233eca693321bd8aeb04bae4681ad6012d013c7473d741 0 10 0x816800fa000005f0448010c0b9011902e0044c6ff01131bf8046702301168208044c6fd011 3 0x5a002059007058005 ∧
    K [2,382,12,424,176,450] (284 :: 422 :: 600 :: 628 :: 192 :: 376 :: 318 :: X0) 8 9 0x7921a3b772045e832643c94d85f979b392ce5b7570bea84e5e56b85d639731a36ba3010e2cfc72e7e83ef4cde90b361b4c7bdf0d0a3eb63b16def22918253db8aff2b04858c8fb65e1658d4cae90e1bc42054d86ced1cda60a3d4238743a4ed40bc6f1dbf34a2f3862a5d3a987ce11b053699d1d36150439cba109a7bf0658f992a3c3dac6b3af38d53e85aa65342cb284aecfb148ea29a13e93183f213d8627d112440eb1e58bb8a51820dcc88 1 9 0x401e001e00c400720000018800400460310019c08c021a08100891c040202700008 1 0xa001 ∧
    K [382,12,424,176,450] (2 :: 284 :: 422 :: 600 :: 628 :: 192 :: 376 :: 318 :: X0) 18 19 0x111f30c3d3f33bacf874703e060d5c99929e0518343abf8a8ceabac4f13d28e85c4ae8a90bb880629dfa683024ec7300dd606b71843c412e0f46a375ec025f4550829bfa78d908542b8dae12efc69fef6e6cf736eba19e2b14da7a1965dc1e5a0d9f40c427b50db2bc45770b3b1efc5156ad71bc7db6da56f3f83d32c0e12b343d6d0447c4c7b7daeb5d20a778d1b4fef58a056341fb8a97c5663d028e38625a84fa5f94d9ba84fee1f28dd41670ace15a00cb8dd432068 3 4 0xc800400840000046820404a7023012 3 0x100205c00205b002 ∧
    K [368,274,614,12,424,176,450] (382 :: 376 :: 318 :: X0) 10 11 0x11b9b5c035729399c494797d0cfda4aabe13a67212b78b607d7485014c17db30928a8a7b71f7b9d27e33bc4e9ba8058baff37f3a02a588ec87dc48603a482ff521cec30fe145982cd42e6462a069ac54ae1dde81f546a527ceee77d8f8af142aebbcc28fefd0b9458092bf32951a4fd498162357d3a11e4a128e46cdd99221f10e9ad1ba981b56d4bdeda39ef7910d3a3a9d35904191c081692e1642534712d8bc4b42c16bd7f8c3f9d7a8d5f58132d0cd1551 1 18 0xc000800ec022002c800000e200100131c1c028c0be00a302f4028c08300a302f0029a0bb00a682e8029a04a00a3077c028c70600a69c14028c70400a91c0c028170200a 4 0x400200900302100205d002 ∧
    K [398,274,614,12,424,176,450] (368 :: 382 :: 376 :: 318 :: X0) 1 2 0x1e842558cb33d4e7a94a90c6353f5a70b4e19cd21394f9484e3985a94fca109d351a469db42b28c23483f32d41f1cc2d094232fce97a52f0e4e53abe1285e2f94ed27c3b2946919cfd286792b72188ce1294e34ac2f 3 8 0xe84d4004c70d00168128006470c00131c2c004c70a00191c240041708001 4 0x400105f00100500105e001) ∧
  (K [274,614,12,424,176,450] (398 :: 368 :: 382 :: 376 :: 318 :: X0) 10 11 0x812fbbabcbfeeec5c83053538348d73c30cac18ac7a4f318bc46b6647c7a4a5dc92c51617b9f7f3828a9aa95cbbc3c5b32fe6de2ec52648f3b7ebf7f2957ac2ee13d06784897a309a219b24824a8874ff4325aed07ca0f7ce3bdbed7036813e742a0c4f83abe42be0fe6f13692d5872004e34133cb7e7a6785076f24ec6256ec6b00cefd74783b4720318a2ecfd434a7cbb280eab301c7a991160023f7ff6560 3 14 0x70000004c000001302fc028c08300a302f0029a0bb00a302f8029a0ba00a302f4029a04a00a3077c028c70f00a90210028170e00a 0 0 ∧
    K [673,6,614,12,424,176,450] (274 :: 382 :: 376 :: 318 :: X0) 48 49 0xfc45eba1cecadd372db47c4877710aa636c1d23704ea5effb8db7ce5113f2ced99970bc7b52721132ed5ab0ba440ea59a487c810ef4f3d265ad3dccbd943c4d21b4cc7d7435b3fd5c9e7b647060d6b6c39825d1a7b91f5d2b635fa7348ebb254b5b5ce04c5e9bc3dfb149d7342092f9fa6e8a82e8b2c0a10962da4c95753dfcdb589f1b4f6c3337dbd6050ebf2c804ce62335b76adab9eee272b5e976e002eae6865461233b355907bd2362922f56460d81c05d83498ff605d18b5a84020ce1cd61b970189b9a19eb8aa3293f58a1c7751ca10e9bc40a2a9ab7bfb18314a66459c3ea18275ef4dfbcff201422cc96b94dcb4cdb072a539ccfc6ecf79b14fb4ac22935550336 0 10 0x70000014400000130000014c712030681280c241e103019c440c06710030902100c011e0030 3 0x62001061001060001 ∧
    K [600,6,614,12,424,176,450] (673 :: 274 :: 382 :: 376 :: 318 :: X0) 40 41 0x1a001273eecd6e8a775268df8e94b382923f7c58572a546583b62dd0d855589e9751bcd13ee2baf0c31df159e2a2d6778b49cf989d40b9dc1086bb9514fb2941a6474bb4b5da1b61111b6b63e65897ffaba3d7e33a91af6dac10f74301a9971c688fb3cc325c5caf12e9578bd7e613cd093f3c3314e11c5733a8976173c0846b70f4a4f5a8e7089e1b2a6d4d426d36d6cb245d4ce8649e4a7281519554f0bb9ad19f376e5802c505ad134be17466e556da6e3449e43b63c424ecaade87858840986c1a8d4b689017705ec0d7f2036c5808a01b63a7cfeb3192559557245f622c59e698e7 0 50 0x30000017a00000270000008c0bf02819cdc0a2473602891cd40a0c08302831cd00a0673302819cc80a0673102891cc00a0672f02891cb80a0672d02819cb00a0672b02819ca80a0672902819ca00a1a72702819c980a2408402869c940a1a72402869c8c0a2472202819c840a0672002819c7c0a2471e028307880a0671d02819c700a0671b028902dc0a0c71a028907880a0671902891c600a0671702819c580a1a04a028682a40a1a045028501480a0c71502819c500a01713028 1 0x22001 ∧
    K [6,614,12,424,176,450] (600 :: 673 :: 274 :: 382 :: 376 :: 318 :: X0) 8 9 0x1cde15644247930c2c7b8f7bcc13a7c4b39fab63e16320eaedfcabd172e72798b427322b16acd93b78a0f1a0bc90a41c832899df84a6cb36b49fdff77f8ee5619b7e3119e43898bce76543f12e26769f313d37a6e1ca01cae1f175ac374af8c6691551950e2d4716611cb2527b784cef11852d1148b12fa3419f8b8397d1db956f637965756e99086726e49991b25ad7e1160c70d8ea3a81df303b20673e70587bce93 2 15 0x603100110078008c0bf0083020c020c0bc008682ec020c0be008682e8020c0bd00890784021a04a00819ce402067380089021002011e0008 0 0 ∧
    K [614,12,424,176,450] (6 :: 274 :: 382 :: 376 :: 318 :: X0) 84 85 0x2fd9003e0d289d8afea20d0c3eee51f75ecec134c7e833f5dc16d4526177231610e569a810de51cc91663f610a086f1f9b0cdafdfa4a167902a14b2369d7391f47221848a6891ff4e559f15832f1861c0fe520538470966f664098323374585861501d4a8bc87b04a3fe109b385a049020626d26a7d63d484acffd1e730f44db56bc02646b500fc6f4a4932951008818259b2a1e7e7d1bd675c31f816f754150220a6425a4ed856d4afc2c10df4c86f2e9b3edb963ac7f3b6e4d287a09d0e8b64e04b65bd1d5d3ad861ab69ce2f3567c9ea64e5913b90cbbe933765989 0 13 0xe025012a8000019a000002b4300004c0bf0543020c150c0bc05490210150c0be054302f4151a0bb054682e8151a04a054 3 0x9006004002063006 ∧
    K [499,262,12,424,176,450] (614 :: 382 :: 376 :: 318 :: X0) 22 23 0xd7857bace0e87ffbba7ad980988795914a64f4af234ed37c371c8c8e21dab53194f12f7ee443134637c8b0f413d873a3e63e35c461f02dbdbde2c5f5ebebda66fcbdf08be7fff0ad55d2d6bb5d5317b1214e0079b087a218c13b07460baf6d63c11561971bb11d189af09c589e9575973c59edecd30500b7b1878790a45fc49c8853114ef3e52c55ed3d6be2c3e989a579fc484b5d2d975153020f6c22415c90fe5fe49ce4bc37f7d09ed9cfa08d85426dd594d1cf39558505f6e4d80eaf336a54524 3 3 0x120000035007800a473a00b 3 0x4006065002064012 ∧
    K [22,262,12,424,176,450] (499 :: 614 :: 382 :: 376 :: 318 :: X0) 144 145 0x409eb974e4466856a7c13dd3c2adccce4ded07f8751377201f334e78c8bc2e51d858aaa314a1193f2e6c415c0c136ed3b8a615a483ade3c9e8b106384dd47e96e30f5eb7c54527021aed06586f5d9d556b14083e04fb65eddcdde4c9a3545d9b963272c304ecd7f173124c882729fe5701b5aa606cf2aba417e8694648d460f637b143e0246ec96a03a7f9a1f20dbb8462258cfb48864c678a4d1ac1022e3788a7c5643ebc95a4494c62627d3100e9b821d2ab0fc2eef9e07ca6d0acdbc47b44a86771f3f457f7d65b3806cee1acbd25e21b80d5bb8f1996f88be2bc8af8a15f089016aad849651761d0e08283b05e4cff0cc71a89ea4327e 0 7 0x3601f061240400bd200000a9000001d673d09059cf0241673b090 6 0x100300408a06700d06602f00608600301b ∧
    K [262,12,424,176,450] (22 :: 499 :: 614 :: 382 :: 376 :: 318 :: X0) 3 4 0xc36db1cb4c95cf3cbacf7db2b34dcfc4f3f03e7d30c93cdcd30d713f4d15938c33e0fd33914c93c324b2d329da8a1c34876bb544fc70d62ca1c90931cb0f19df0ca43f8714df2c633f7ca64b0413f104a24744738f5633420ccf830473a15c52579ca1c70d20852430c75c9 0 0 0 4 0x1002004001005001003001 ∧
    K [266,284,12,424,176,450] (262 :: 614 :: 382 :: 376 :: 318 :: X0) 25 26 0x1ea9391c74fb4c144fd51d2f0b27336fa2da6fc940216e3a3b80581b13058e902184fc258c704cad671d7dfc621c921e2ad1b929530062af4d1519e9e234f51e199730a1e4411b6464399c124dc8bd92b35be6607fdffa937ce5fdaa7a93e6f160b92f2af2912fdc4a87fe73f96e343abe06186edd6f70b1b9d791ad9598c0177d870fe9c322d6d8d17738929165e1941fc955d616ee7cdadfbfa7b30a7d598a9b27c7c57cbcb91317d5ea13d8a1c6f65a467dd27148a351f13dcf0789cb1acaf9890909942c402546e1673dd5ed694e9313bf7831531099e2c246c3711ee98352 1 16 0xd807c0054000004c8008005974401969d0c064c0b90194079006691e3019902e0065a0820196860c066a74201969d04065774001969cfc065a73e019 5 0x900600100500400b00000a068001 ∧
    K [312,284,12,424,176,450] (266 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 21 22 0xd2b5686bd9515312e1c34032c06b9579534114e4da82803d1c240aef196f70cd5fe3337f4ea8b947d5e4048d45fa5b840915b0402162e715e3281fd34dbf95a270b7c2dc512511a1f90d6b8424a21e4ec26a8ab95c43d1130ee121ec55b4ef4ebe2e06effd1a5f1ebc26e4575d36e14ae9adfeeb2077a9d47b42973ca8f3d1c1e456699b09f36ceeb7552c4565c7c3db57985d931122b2b4621aaf19768caf794fda2e63bdaae808170ded3275441f0c1ff27c10987bbd3035067db2c8ecbc04e78fb1ece451be93fb8 1 24 0xd807c02dc000009680ec004c75601591d54056675401599d4c055a08201569d480552751015ac44c055a750015add3c056b74e01591d34054c74c01599d2c055774a01599d240566748015b1d1c05667460159825c0566745015 2 0x69002023002 ∧
    K [298,284,12,424,176,450] (312 :: 266 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 8 9 0xa078c26402a2f944815f89d1140f024a16b97d45edf53b24bbfa5cfad8d38e7416a858c5ea936344e9482bd2b26757d2f2e4cbf6a57118d678770c4bea46f441be1b1d7eb6aa4e18fbdf8b37619128ceb7267bc9ed0020edd7f65e11aa39a44afbc6a66759d5e612f1a3c6dd9f5d01c738e4b66f25b1647bb4e0bceade23bbe9733f957c7c5e72facbd9f8a1874b88d0e9d39e83887acf8d7850f95099670958871a4e87c1f70a6f37659e8f3b53684e6a01f6faa01 0 7 0x3601f00638094005c037001701cc01e40b800868208020c0b9008 3 0x9001001001004001 ∧
    K [284,12,424,176,450] (298 :: 312 :: 266 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 84 85 0x40252f1dd560504b066404dd402064c1eae19f6af47fbd6aec7b872a17d13de036da03c542a5ea0bd2004f9faba9025e1e69ffa6e0abb606e222543fa2861f1448e1477952c4596a7b53d2796d7e04c660811ba7c5c13bd7cdd8f333477d1e0e0668445758ad4fe1d08ef63f61ad72e5ba3822917b405bfd1b9cf4c3cfd058b7ed3d4086ac3d233ccb7f7f628a15b4718a02b59709dc5d37c546b5d8f3c59ecd756d5cf7723e67ccad6b34264c20d2c1c87edec44eb3ae02e566a1c852aa1a2067d195272ee58470efe0c5fdc569ae66879d2256735b10beb1f191c8f57b5b3fa4555247e5af07e3e090c47a6912e68a7feb856bfb1eab805c75bdf94bdc028276692e298b23ada4aefafbaeaa83947ce87c22ba63a0b56 1 6 0xd807c056205a00290088098c0b9054902e0151a082054 5 0x901000101700401a02301100000e) ∧
  (K [162,606,444,12,424,176,450] (284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 29 30 0x940aeace1effcda588c76870bb92d26f5c82c411a5bdacb92d83764d31b7f17dffb035bfeb7ae0de464ea0e31b52552c8020072937f76dc094c1b94ceee9219e71940f4e29a7809dfd4f69e90b703178e61d7f7df591da64b2660a6d994a4b552b8b26e7e9303e927f478e0e868f4d44c89dd4ef88833fe6460034cc22cbd7459dafc5b52489520fc67bcc1fb00134b9cd93a81f20758b2b71976f308354c8effefb4231f2bf9781648866936d9b24e451096f0ae24e07caf7b42d6471a4b2b60bf054c4df04ce41 0 34 0xa8000004c000002e8000004000200231dac008c76a01d31da4074c76801d3063c074c76701d30798076b11401d31d98074c76501d31d90074c76301d81d88074776101d300cc074c1e501d3004c074576001d31d7c074c75e01d91d74074007501d001d007530c101d1dd70076475b01d31d68074575901d31d60074c75701d 1 0x801d ∧
    K [606,444,12,424,176,450] (162 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 480 481 0x120bfdcb4d251b713982c1acc3364eec19c1d8b34016ce90ce4355eb5d207047146e08bdb12d9a1890d9510d1e86d52360aaebeb373fbcb700adf682c03b3e39e81081336d932ae0de807641c790d337280b265193230dc85c9863d3560d45866015d98778d692afe8077008f66096a79e3997a4e1685cc65074baec8d0e2329c4f2f60392360ed11d5e786b2eb108aa99576f686a326dbfb74d15dfaed376631cb5318c5274f590f059ccc1d35e570d277861ae9b44656eca0385adda146aee8e8352f904537003b23bef16d39ae4910b8e5820a1a184c36102b01153300714f0bdb2fbfd8150a1b7d53b2b065debda3888b17cca00210a5136d190447f0ab9911958a5e1d35d2e479743843101c67890fa92a932e39ca471b01cc555d0958db7b4cfa786c41ec8de81ef894fbd7d2225415419e6bbaca184292f73b6404ad3b99186e6a441128dab75dcc784f634e86e43e3dabc34c861ac7eaf7fb34df2138ed10f 0 12 0xe000400ea0000073000000fa00000a3c040013800000e0000800dd01000a4c304781a76c1e0001d478000741e0 3 0x1008b024152008152 ∧
    K [174,290,170,444,12,424,176,450] (606 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 2 3 0x53f39d95c43308f8cc27a65ed50858bf1b51c2e8c075545cc86ed319c12bf30fca40e5d19a037d1875932fecd1f46c8be48ef0a8f053f044f4640e7ad614eaaed2f95f3f839dad9d4ede4f9c02d9fd1003f3e2cad0e29e3dadb237aaa3d3bc03170d077beb5e809d7b69945d863cc5fac27922158c7b741afd9f1 2 17 0xc77500251dd0008c1e800231dcc008c77200231dc4008c1e700231dc000980060026002400980080026003400a476f00231db8008c76d0026002c0098007002 0 0 ∧
    K [290,170,444,12,424,176,450] (174 :: 606 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 96 97 0x1c645a4f92bfbdd70b65cb7b96b64e84a8ee85d2f37b214c20d2c9dee201d8cb64d337486f34381596833a83892f0dd79ccbb720bc1e9691fca30e2e0529a9caf8d17db1a8d21a27e9b13bd6106a12a2d16bbee909398ed0226a7bc37cfb2beff93ba5a2dccfe27cef41aa3297458bd0393ad24edee32995cc79957600434e7b3a19c597518752ad2f626f0095cc7f22d0a46df82e03e16c6c2d3e6ef91a07ed3d3796f20e912951bb55f75d7327d9085a33f3abfdbcbe7ceb3349a7deb143553e36f23526245fcab66033300c7c2a91bcd6bddc5f3322b1c18e65f4ba5437131749acfd1018d2ee29b5dcb576a8fe8f4f3ef1aa8a220e3f14b467877e84e2c570aaada46ed018febd4b6f1bdfdc5c1b0a423982269f572c054f693caeb19f9fa28921b6b3e545c8c8105e090bfa9d06fb8fa 0 14 0xc8004007601f00de8000005b128007101cc04d4000010a8088005403702800008004c000002307a4180c1e806031dd8180c1e7060 0 0 ∧
    K [170,444,12,424,176,450] (290 :: 606 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 27 28 0x7ca2a75bff1bd94b30c53b134532b7899a22d4d2cacfc9b0bd4969ee6eb6c2e87f8e9bf33461ef13932c5ee9c07151fdd75f949c7bff6ed30fe4d315d15fb3f8335952577690bb18dda2d8fffee6d16b27b937d3873f4d36127f8a8513d5cda301c402e5f25b52eed1f9635fb208c326c6865fc0e38b121730ede62e98bc5ede5156af617b473ae57a556d55397853541d7078c35a1f41f49a9174acf858a30591dad82a3ae6eba2f079cfa916b1dae039587a34d6ba9c95559528e5a39474f1efc66f86e5d438b4039795943c0ed0c1de6702 0 6 0xd807c007a000002a8008008a03c01824040004c1e901b 7 0x2600101001a06c01902500106b00100001306a001 ∧
    K [0,444,12,424,176,450] (170 :: 606 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 180 181 0x2c12aecb62b1cf248b6dc2adcd748f5614bf96e278b721891b28fc5b84ebb67e0e5738281d9740bc1b0b578ba74eaaee4c23eb29a35b069fcd4dffea7f0eb52c8102819ec92fb1bcefee836b4410b299a27adc01a7b41139eac3bbb6261d4cc020f8ab41ce3075cbe4dca1cadbd462e65c6b5c23040054357c336373db28dff35ccd6c21cfcfde74835553307f323cd6cf660428137077a2160273e8fe3c1276ec0fc6facb3f05b9fbd28a808397f97465d10e8b2dfb251e4610e11d7a2ea7e43879512ebd8720971fb4cb9c312627d97a3325b44b6e6506906e156bf6f8b40df996af3d854f96918d694132be65ea4be91eaafda121aae63930bab5d7296eb644ea5b21e483ab550f6ad384e18f94d7739d4b414d1ead124c209e 0 22 0xe0088031578600488004080000200899e14010203b004001fc2d007840b4002d02d007830b401e082d007810b401e002d0077f0b401df82d0077d0b401df02d0077b0b401de82d007790b401de02d007770b4 2 0x2609406d041 ∧
    K [444,12,424,176,450] (0 :: 170 :: 606 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 14 15 0xfd26356f9476996883182953f5249c0182f0ce54d0f0d740502b821e7f5bbde42c93e2b08c15353019cd598026baf49c2e6fde507c4434154445318a2cc0cb138a898af5d2f4b40389db25165db5ee4ea0b09a5f43fb3eb153e0fbdbaff4ff6488a21ce8dd11fa20406a1d6cb5d32a1175c8ccba078f5889da3d78f26c41c39141ea6c700d4499ddba2cacfdb3facf025974bb771a3d7081b3162c2f8ba4983da734fafc44760e762 2 1 0x4000002 2 0x10005000009 ∧
    K [248,12,424,176,450] (444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 120 121 0x51e207a0a0bf80d95b02e10ae6e845415d224df0ef86fdabcd3ddd96685f9d30a45d81d2d66e8591ef4caa0969aea4e65799602b34d9b6cb67c90dc38884f09cdadd3c19ae703772be686642c50aa26f22b8becf281ec6553a3e85c5dde3ab58c5f0131ba3649b5a8393e0021d81caa71d1e03eb93530d0a385bdd713bbf2d0de155c447ebf6fb03d16edd6c114085cf34c34d9281ccf08cdef54ba1fc2f6fd21c46c39599f1b94a68fbfcfa54abb966c4408ba784b50d2c600c6f8b89e0750044b445204c3114dd988f915cc7deef5c68d3eba4cc4184577cd4e543e199667fcaac95b6985fc978ae1bdbb5045cfeaa3484f60153f083f057ef7669274cf3fc5bb9ed075d5059ad9b0eb3580e17b80bb357911717122d0 0 18 0xa800000cc000009e800000dc000003680e8030f78a078682781e1a789078682741e1a09c0786826c1e1a06207869e201e1a09a078682641e1a115078680201e37787078 6 0x400300f00a00607102700400005d06e00c ∧
    K [434,178,440,12,424,176,450] (248 :: 444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 5 6 0x2ab3a13fea68bac3f42d080c44f9d017d06db83d26037655bff7ba176c34bcac0984c3ffec7807a52c672d8ddae6dab986fce02259fd22b1d10d6cbf10cc83c9f131425c8bbf604428440ca9dfa175f811454dec8fd140ac164a190e50a021f250f9b189814e992967a9511120aa61327e98db056cdcfcfd3771611769c259d81963c5d 2 27 0x2205a0013de84015a11700591e80014c79f00531e78014c79d00531e70014c79b00531e68016479900531e60014c79700568458014c79600531e54016479400531e4c014c79200569e44014c79000569e3c015a78e00569e34015a78c00591e2c014c046005 0 0 ∧
    K [264,178,440,12,424,176,450] (434 :: 248 :: 444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 11 12 0x3e80743d9b34b6be14d9657086c7b3ddb4c3fad614d4b447e5593d63d20ade066688b6103e6813b07243f015032945e63fa592785b7915bf6fb9a5bfe0d89fe8b92ce4b7d0b3a96f85c00e0d858e999d24848eb3d755ba0dae36f7961f34ae6b934dc318047401c425d7bbcecda8d8fe40f9292041faf9f3c6aad6d20e1c0f55ec4416da7f78f32885d5ab45a7cb2d93a040306d6c3e7b1604e7dcff10d08ffb06a029c975f505f38fa6f054db133a05b2ed61b2afee91bb4bd6e966d652fc8325756484 1 23 0x77af0023000000ba00000231eb802cc7ad00b31eb002cc7ab00b31ea802cc7a900b31ea002cc7a700b31e9802cc7a500b69e9002e001300b6002802da0ed00b1c3b802da7a300b683b002d800500b91e8802cc04600b 0 0 ∧
    K [426,178,440,12,424,176,450] (264 :: 434 :: 248 :: 444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 21 22 0x1bcbda11b79e4a105e18e9e8a6618673802d40a22710a50e24a63795d363f447f6147b4acfc75de7e266ee61620810c0209dcaa18df9e37e2ce874681b49b9f1255e389ea0962f186c749978617f948ce6948ee9e66caef7e1125e10ea400eb43477a300774e28ed3278e159af47afae8e3cad127808b23ab4ba9dd0885d19d75c2e05ce31752463b8dff9a48257a5d8657afaa6ca0c6529c1a5e073df682c656538f937aaa09ed64400bae6e95a5047fe6b4a8608b35921e863 1 37 0x24000004d0000008c04601531f40054c7cf01531f38054c7cd01531f30054c7cb01531f28054c7c901531f20054c7c701531f18054c7c501525f10054c7c301531f08054c7c101531f00054c7bf01531ef8054c7bd01531ef0054c7bb01531ee8054c7b901531ee005431ea01531edc054c7b601531ed4054c7b401531ecc054c7b201591ec4054c7b0015 1 0x1f001 ∧
    K [336,178,440,12,424,176,450] (426 :: 264 :: 434 :: 248 :: 444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 5 6 0x1695552c0a536a6186da09602c78fdd10d13c2afc9d65028885ef5a9a68503cc2f12f2cd79a42fd451ad4b1de00d79cfb8713b8ebd090dc2f81f044a185142d702a65f34e7804a8f0722b87b325840be84d985268118806941bf273dc6c2d846f41f869c4f452f11d6dd0b413ed21cc60008920232a7a6f0870ce8b68a005fdd98fb8e3591c11b802dcd935e9e8 0 21 0x2400000130118014c7e300531f88014c7e100531f80014c7df00531f78014c7dd00531f70014c7db00591f6801607d900591f60014c7d700531f58014c7d500531f5001607d300531f4801647d1005 0 0) ∧
  (K [22,178,440,12,424,176,450] (336 :: 426 :: 264 :: 434 :: 248 :: 444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 15 16 0xf146f5f1b83120f15091e5f192f75242f0f61432f011d55310f6f70ff6400f27f1f00fd2a4f110f1f0f65d52f2f1f0f5f6aaf1a0f1fafa31f0f0f1f1f1860ff8a0f0f0a547f0f225f2f1f28051f5215ca42081f7a5fd75f48075f0f0f0f392a1f5f120c11073f1f0f0f6f5f533f5f1f0f1701d1134f78051f228c3f123f010fbccf128f62710f026f171f0f3f011d1f6f121d090f1f172f612f57df1a313f2d61147f355f1f0227121d4e281f0f150a2c021f0f3f3d22 0 1 0x1c000001 0 0 ∧
    K [178,440,12,424,176,450] (22 :: 336 :: 426 :: 264 :: 434 :: 248 :: 444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 14 15 0x8d8f5a81c1b4a8fddffc884a1633d923d11df889c351a46e9c688dfd0396419af33fb3988897647dac5658e63f4310705830485c433bbe060167607d9190136c2f4edeff08bee051ca0e62f4f505497369e921c183373d81673c7d0af16961788512c7e2ef6451222df6d29794ca3d10f7d98f2ab463c9a3545dacb9aa8be569d4c6a2e5109ae840a3e945adb4e53adaeb31b7bb9935aaf96abe4a7eabb3fda601d3ca9fb8a715913d8361d37f778f5ece6 0 3 0x3a000001080ec004c04600e 0 0 ∧
    K [440,12,424,176,450] (178 :: 248 :: 444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 6 7 0x79e25fb2edb2211fffa0401520c493f2608d6658345f9aeaf20b28864c4f2bb5fed60a158df45b77dcd45f58c90b4e24801494b927dd9bb91224f89e6a6dd7d7225650f9c8ad39ea7fa3672bc38404be5b6b96ed1fdd97701eb6d0c49e5c51d29170e15ccfb250c18f138b64ddd8e7351df1920b510deac819098fc79663d425099d971 1 0 0 3 0x600106f001000002 ∧
    K [422,12,424,176,450] (440 :: 248 :: 444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 14 15 0xb21c1c8054302bdd8b1f6b6d9a2fc8c7dd90965ddf7d025fafb661cb3e40891b64a745dfc8f41c25dd433b0f9c227b9ed682e354295010c69f5687fe1d5a4c370c84354f8a3f1fb376341d068bda3ba480016267697497e538e6c2bdbc048b4383c0e5ea9aa024807eea755b1f84d85bdecb8c01e3e469ac3bd6274e6e20e30c08aec6d26a445496ed163bd96e898baff502818aebb03dc9a592ba4a740913304d17b205ca1c32f44dde09def9553 0 7 0xc00000268000006d0c000131f90004203b0015c03c03b800300e 1 0xf002 ∧
    K [12,424,176,450] (422 :: 440 :: 248 :: 444 :: 284 :: 262 :: 614 :: 382 :: 376 :: 318 :: X0) 60 61 0x1b1a42ee4e93ddfb11eb00ea27a8c9e89ec647efeb6dbd00817621a5bc6da15de3da37224b6142000405c3288540d29fcdcfbfc9d3999d91a42d5d0f22713d8056a6312f5a9466ef3178ad7013dc15b519a547ef5b5d00648c6791a38ff5d3b57e848fa1041f7bc18f2d5f1eb0a57b071f93547af439a0ef22514f8496162d6969bffd28e7e17e9ed70bc83f2670686c4299fc19482ee7512d2b34ea50f962f5b8f3b642067c8e467578825f1042a35416fd9336b499846f9b75fc1265f2c960db0663ab882a1cebad7ac05dc79c5a8b7b00e2a0605e2317b63153122f7221a8da81849245a72e5219d9c66538 0 3 0xe025003b0000012a000003 0 0 ∧
    K [509,6,424,176,450] (12 :: X0) 120 121 0xa129eea60186216c362894c35ebe272b950af113ac90159b5ae153640a707e22c8863168a8e7f30a98d9a74c56e6a02685ea2cd5a8660b3c465b07834aacba9fa0617274ac8bfcfd22f47c533ee604509882020d817174a26e43cdd88eac3ed05c0fbb1c2f1e0b4b71cd11365f3869079ed6c8e5d921332699eff30bacb5afa37c45a7c9c61e620978738a83ebf5d6e798dc5b9c9c8bb1e5e6c572680a65f23f823d5408d3561be39bb86b3a7fe817793b09dccec73aec22538f3162a9a0d7130e49511af7e3c4a5fba44dbed247cf54173ac99b13b52015958c47a7c94943e4cf34ad216de5308a867aa1d48ba5015fc24beddc293fb93c8a99f8126092fa71f3de1057a86c8e 0 8 0x3800000520a70017000000a4001010007ac1e320c207819f941e000c2078 1 0x70001 ∧
    K [421,6,424,176,450] (509 :: 12 :: X0) 5 6 0x3acaf8f1e439b519b79b99f05f52e463551818c5169dfb7a6cd86269559d59eee78857e2522466a4c1717bfa780dd66e860ca62d4b50955754299f39b16ae219e5abe02f5c700caff29fb43bb26c9784a33c725f7711a156b4611535c1f7f784fdbdba7c24164ce79680106251a619900865fd 0 6 0x19fac01467ea00519fa4017c7e8005f1f9c01467e6005 1 4097 ∧
    K [1,160,10,6,424,176,450] (421 :: 509 :: 12 :: X0) 1 2 0x334cfe7eae28fbbe2f7fe31a5210dc714857188cab59e213fe331bd61584692a42d69d63284b0f7c3d0c4f3485a1684b78be337b62938f6f2bcb9384e74d4274a3e31a51f3a4a738c65284a118421 0 81 0x18360019e0d40062834001060cc0041832001060c40062830001060bc004182e001060b4004182c001060ac004182a001060a400418280010609c004182600106094007c8240010608c00628220010608400418200010607c004181e0018a074004181c0010606c004181a0010606400418180010605c00778160015e05400418140010604c00418120018a0440041810001047b4004180f00106038004180d00106030004180b0018a02800628090010602000418070010446000418060010601400418040018a00c00628020018a00400621ec0010600000417ff00105ff800417fd00189ff000627fb00105fe800627f900189fe000411ea00189fdc00627f600105fd400620c000105fd0004104b00105fcc00627f200105fc400627f000105fbc00777ee00105fb4007c7ec001 0 0 ∧
    K [719,160,10,6,424,176,450] (1 :: 421 :: 509 :: 12 :: X0) 9 10 0x9609ef7cb7530280dc1862add4913bae7d75d5af1a55d9718b7e07621b7ab2d55ec050f638642bd9daf9188ced7e567c16d656f8ca26c485fda615fdf2d221319408120919aabcacd2a1d99d0db592b485aef009561ab19e9f929bb1cb7ff2fcf289311b8384e4f6a1780bb66173abf5304dd03f7fb9660367defe5c2926145f9e26a4650add7f9adea9c2b537df5ec824a6839ae229ac4d894ca80724 3 21 0x68470091a118024a845009287b8024a8440092a10c024a8420092a10402628400091a0fc024a83e0092a0f4024a83c0092a0ec026283a0092a0e402460160091a0e00246019009180540246837009 1 0x71001 ∧
    K [426,160,10,6,424,176,450] (719 :: 1 :: 421 :: 509 :: 12 :: X0) 12 13 0x25fad639336d819114f6e44782ccfce5c4117bcd4a49648e97a3ae8e79166f187e14a4ac48830f92da765564160a7545e3060f03def0a3757f1c7f0717f198c5eb90d76df84344ba007aec7a4a602d08f1dcb7835fc0a82f9d405af37985370c912079d3aeedb9f6b4f83473a51effd59416169c6e0fc98e7942775ce1de1ef62498332b33087d1ed2cbe10745e5263fa84e58a5deb2 2 15 0x3200100250078010a84f00c18468030601600c18464030a84e00c18054030a84d00c2a130030684b00c1805c030a84a00c2a124030a84800c 3 0x20006073006072001 ∧
    K [0,160,10,6,424,176,450] (426 :: 719 :: 1 :: 421 :: 509 :: 12 :: X0) 18 19 0x3095618b41cef8261c7f324a3b89abf162a2942bae959fadb3a549484221ee39698f9149935a1ea02af97fb0b07c3f513a84c3cdc527b8ebce6b57adeedc7f0d3b062b6ae907161428826dd38a72b816b63717d1a6659139184bdba46854e7e1bf45c3a0c981032bdbaa5d1e0d33ff111e789ef5f52fd49edd378b8ac30dc2f9fb0719bd9cfe993d323f7e1099bdce8eac492f903f6426af8d90491efdbbcde4a5e4532cb70470657a152224a5 0 34 0xc80040100093008d81e0009a07b004187cc04a2860012887c8048085f0121846804a285e0128a17404a285c01218058048085b0120216804808590120216004801f10121846404a21f00128a15c04a2856012887bc048007f012002d004a28550121806404860150121805c04808540128a14c04a2852012021440480850012 1 0x1100a ∧
    K [160,10,6,424,176,450] (0 :: 426 :: 719 :: 1 :: 421 :: 509 :: 12 :: X0) 36 37 0x472f3a076d44f9215aec209f03a5880fb39fdd4b3457f258b059ef116d27de2f976721aa02c6e3e7eac471bf5c1b67d1cf70b4ed8c2e11ac30c045f3bbc430e3edfb35f4c74ab7d0a0d094f876059af645e2ed81ba4c51b3159808263efc126e7be184665317eca9126cf20dd80ea6659761c6a9c1b545edff65ad2230a577da62c983979644f97922d2fde0783f1b4daba0fde43e56b60296a728d48a8de2fe8ac5c79611c96a3f2fadceae2ae556d7e338ccfd49650b91be19898212ead28e916211ab62e0f149b608740c680be62c701187cbad6394 2 9 0x32001004c800002461f302418464090601902418054090611a024180580906017024 7 0x1200100100300500407400401100b028013003008) ∧
  (K [163,10,6,424,176,450] (160 :: 421 :: 509 :: 12 :: X0) 1 2 0x4a588edfef76d77e1f68ea3ba4372aca90852bba52fa8427ca5a507ce30a4e3294ad3ec633ac6b3cbe179c3739d659bc371cd2f2d5f9b8de0fa3e5385f939c1f89eef0a463794a32b42508c23 0 80 0x2a2a0004a8a70011a29800468a50011a29000468a30011a28800468a10011a280004689f0011a278004689d0011a270004689b0011a268004a8990011a26000468970011a25800468950011a250004a8930012a248004601600136244004d8900013623c004688e00136234004d88c0013622c004d88a00134160004788900134738004d1f500136220004d1f4001ca21c004a8860012a214004a8840012a20c004a8820011a204004a8800011a1fc004a87e0012a1f4004687c0011a1ec004687a0011a1e400468780011805c00468770011a1d800468750011a1d000468730011a1c8004a8710012a1c0004a1ee0012a1bc004a86e0011a1b4004686c0012a1ac006286a0012a1a4004a8680011a19c004a8660012a1940062864001047b4004a8630012a188004a861001 0 0 ∧
    K [435,10,6,424,176,450] (163 :: 160 :: 421 :: 509 :: 12 :: X0) 2 3 0x475fba2c011752f9c8348c80f4e1ac45c6350e2ae78fb49d263a482b1e5b97f0c48aca1297981a044aa07436f2c8febbc5d69a568000945ca45ab22f7257cf9adbc12c0ffa61a86006fd39f481b4d2e68c5ec62b4f8c9b7b02bd8608e6bba865 3 38 0x6a32800868c90021a32000868c70021a31800868c50021806400998c40021a30c00bc8c20027630400868c00021a2fc00868be002f22f400bc8bc0025e2ec00868ba0021a2e400868b80021a2dc00a28b60021a2d400868b40021a2cc00868b20021a2c400868b00021805800868af0021a2b800868ad0021a2b000860150021805c00bc8ab0021a2a800868a9002 0 0 ∧
    K [85,10,6,424,176,450] (435 :: 163 :: 160 :: 421 :: 509 :: 12 :: X0) 1 2 0x6a718e355f7a8fbbfef8ca527d2137c254842917d294bda13e6e53b6e188ca35953168462f8c72f877119e3b785df4d6af0bbe33dc6dbc4a5085e7c9e7f3cc274ac6358ce9194e128461 2 79 0x191050016644400599100016643c006290e0011a434005990c0016642c005490a001640c800469090011806400599080011a41c00469060011a41400469040011a40c00469020011a40400469000011a3fc00468fe0011a3f400468fc0018a3ec00468fa0011a3e400468f80011a3dc00468f60011a3d400468f40011a3cc00468f20011a3c400468f00011a3bc00468ee0011a3b400468ec0011a3ac00468ea0011a3a400468e80011a39c00468e60011a39400468e40011a38c00468e20011a38400468e00011a37c00468de0011a37400468dc0011a36c00468da0011805800468d90011a36000468d70016635800591de0016635400598d40016634c00598d20011805400460170011a34400468d00011a33c00468ce0011a33400468cc0018a32c00621ec001 0 0 ∧
    K [340,10,6,424,176,450] (85 :: 435 :: 163 :: 160 :: 421 :: 509 :: 12 :: X0) 1 2 0x10bd6357d7d8afe937c63b93e5fc521383e5485718a61f09ff148c69484a3084a90a4a51949f4aeffc84314d4ed484a15bc2efa3eb78fe348c9f5b3e118c2f3e4f7d9c5f494e7394e328ce128465 0 36 0x1a4c400629300018a4bc004692e0011a4b4004692c0011a4ac004692a0011a4a4004692800118058004a9270012a498004a9250012a49000469230011a48800469210011a480004691f0011a478004691d0011a470004691b0011a46800469190011806400460150011805c007c9180011a45c00469160011a45400469140012a44c004a912001 1 0x5001 ∧
    K [466,244,10,6,424,176,450] (340 :: 85 :: 435 :: 163 :: 160 :: 421 :: 509 :: 12 :: X0) 72 73 0x2485b2a1476ad7d34654990df91daefeb0a44f7bd71e539bf796792ab99880224f2960d3f7984b9b314f4d7899a9b73d3142f0b1db26e281c4bdb5c9f86cd500096dcd2378a4abcdfada0675062636759ab325daae16e95fdb742dc3bb8f79c6a563dbc8531f572661dd9becc8c7c3ebe6997d3a32dab099a470fcabe8fe09a4659978c9bce07816e141f9fbd66b75e8401d5906aace47cc26a4bc89c3c8f99f43b2e62343b7c07e821251313184762de2ee7d618fe02716fa9a687a7bf408df218d0563ccc0d9d4d71ec2615562e2dabcd0982384ea0dc26dbe542e8955fcc2b202e9fe673db0a464d6365be1345bd558fef756eb526b82aea 0 7 0x22002001500000064000003180641206015048180581206017048 4 0x77006076004075003003001 ∧
    K [0,2,244,10,6,424,176,450] (466 :: 340 :: 85 :: 435 :: 163 :: 160 :: 421 :: 509 :: 12 :: X0) 60 61 0x7dfc63595ca7387d83531a887ca47b0cbeaeea78a1d47442c0ed0ac16c1be868653ecb2526660a37b75fb96a226f7ac8f3eb5ad7cb31435171ca7728e8a89d52620855cb96365edb8f3b2d35462d4687d2191c8024ab10cee7ec62cb50ee8a34da613f8fdbad9c70ba0408bde90746276d1019fb3340a9a10f983cc8934962b8d321d503738ef7543050d3596663027c6ff70250916c237db239e28d5f6382359cbb35639a733a1030ce4712907953ee9f1b4c571b953e9e25b5d41da682dc1305ed2d41469d8e7f303de1129b59f6f021ffad48b6d0b8597af2846c03524f510c08e129f8d40740fc 0 26 0x8a4e0008a1dc0020815c008a9370020015c004009300c700000064000002d81d8028093603c887c80f0093503c087dc0f0093403c087d80f0601603c007c40f221f003c024cc0f221ef03c001fc0f000b403c024c80f0601903c180540f0601703c 1 0x7800a ∧
    K [2,244,10,6,424,176,450] (0 :: 466 :: 340 :: 85 :: 435 :: 163 :: 160 :: 421 :: 509 :: 12 :: X0) 40 41 0x4dc1f8652e60ad23abed9f157bd18cfbc754eacc89d6a1cf5090398e171b6e12fdcafbc5498217574bf52c9016ce1340b09847955b287dd87d6298543cf43f555ea863d638256279d570c747c83135d3fa72390dfd3c244df9f2ab45fd1946c3a2e093a8e17296b39997c86d9002b5ce8e466bb16bbe5fdb871f9db58a1c560bfd38fb3f5664d291354b30669c8dfb466bbb938e483fd72c8ec80924f4bd2f6ffd95d8a973b5fb8baf2020f8a8937aaa37d020ac4b867bdae1305e93a1c443e00d6880fca7e5ca3e1105a5e3fe49a83d3d61b05340fed59ce606f6de225898fd07b178bcb4c1c452ddc9c7b2e69d2a8 1 9 0x240000062e4e4005a047003180640a06015028087dc0a060160281805c0a021f6028 2 0x25003005003 ∧
    K [244,10,6,424,176,450] (2 :: 466 :: 340 :: 85 :: 435 :: 163 :: 160 :: 421 :: 509 :: 12 :: X0) 36 37 0xe359d11e089c6314a181afc3884a5b7ceb6b3f5456b67a8940374369f5140694ff6709992ba642e61a67154e061d36d7ad9608381e42cd3b18531baf5034761266009f8c422b707750486e23db1f9d347192d928b3776217f87f27085b665ae0ccc7ba0da6481da18d5a9fa5238cbf67673e3fd45444d5d05567cd09e4cc5a9f8fee83b9875e976f7e71cd2b0a89b7dd303292f7437bb6031175e497d2c07df7bb5a93c116efcfefccd079fce107320002a72faf141cf0fa6bd95dcaec9cfebbacd77f6c755ad740c441d1db3a6aa7610272448fd0acf6fb6195b8f178543e7e 0 6 0xd64e80124000008180640906016024180540906017024 2 0x1002028001 ∧
    K [298,10,6,424,176,450] (244 :: 340 :: 85 :: 435 :: 163 :: 160 :: 421 :: 509 :: 12 :: X0) 6 7 0x3ee2131ae0c750861a8e56a764d892f8b17342f3ca22d6ffac0e7206197e94c9fd82d38596d2078c40f5c661ab0cdc9274cd72c8e6e83171abd2b7c1cb3a1791e5ea728d248cad453e27eaebea4d31be20fb72373b06a3334a56166bb5a7db21c9afc2bdcecb5d7b22aee8b9d51dcd924fb025e5299b375c4f0fe427b0a4f6f8187d6acde24d60202925b14dce5181688327f271cf6c6ecc866385b6f061 0 4 0x180640186015006180580186017006 1 4098 ∧
    K [18,10,6,424,176,450] (298 :: 244 :: 340 :: 85 :: 435 :: 163 :: 160 :: 421 :: 509 :: 12 :: X0) 4 5 0x5ab44b2151816de64e2f5a003e45748253bca50f289523dd6d0a0fce12188863a9de16675e4da3fbdaadf089a4edfa394fb862fb85620dab4d46cf3956d48a96963fe90e9cc466b39303980afadda82c9ecca8d49b839a17a225443ec04c82b58d97b3a72e967bf4c4d3272bbd72e0d74286563a8e21f9 0 5 0x1203f004180580106019004180540106017004 2 0x12001001002 ∧
    K [10,6,424,176,450] (18 :: 298 :: 244 :: 340 :: 85 :: 435 :: 163 :: 160 :: 421 :: 509 :: 12 :: X0) 24 25 0xc44434792eb390f58f3999922f4d44076d7a6253a76107f25606d7cd04a372a0d12b88fa354102a91a2fa2cf95f87215f29f8431489f2977daefa11ea1f88c9f57ddfc695f0ee49e3a359c0bad249636012ab27c92a29b02f9dc0a94dc2a7977653ea52683765e4950fb01bbf05f5731ef92060b543a8d3444309961d4138e0e5ca1d5bbacb00492a8fac155ed275b27fe27ec9d5495ead257c3afd061a5cdff3bde3c7e271536c9ff74633621ce7e60b2567271b9dd8e21ce5a6a7d5bca0d974802856296ccfe436a0d02ee85922e 0 5 0x24000004180580606019018180540606017018 2 0x1002004002 ∧
    K [461,2,6,424,176,450] (10 :: 421 :: 509 :: 12 :: X0) 6 7 0xe44fac8a6552b8cc0b56ef59abf2b2e6dad7d48ccab3f78f91bdfc10ce64e1d5fa3ddeb72d28e4b975e68037473f0823f1d6d5813f005a0c4aa17eb55d76ae926ba9dffa30fbe89ced8437318b4269339af8e3c5936be925b63ff6fb56082680d4f46b89b7234f02c801a02285b2bdad5506f3dd2003fa3b11bba7316c3ef007eb4c92fab4798cec6 1 8 0x13000469410061a500018693f0061a4f801bc93d0061a4f001bc93b006 0 0) ∧
  (K [244,2,6,424,176,450] (461 :: 10 :: 421 :: 509 :: 12 :: X0) 4 5 0x6a0ea9650958d9f299b5cb13cc42338ef28a8ce6c03328704d175f288dced1ff05abfdc270ad7af4d17a401511f2b1b7abede9d50185b5948d2520a065830b32daee5ed9b05884f0f4cc4ab2f708b8847b125e6990a5ba8cce61e567a49f17831beeb118fbd2a7d1b76b01ab544 0 1 0x380c3001 0 0 ∧
    K [2,6,424,176,450] (244 :: 461 :: 10 :: 421 :: 509 :: 12 :: X0) 17 18 0x1f74be5e44b28a55efa0aa9ee079ca21cd836f9076a626a6a2cd3a881a0d2f1f2bd7f0f8b354b5fc08e667496a8bc6d8c17c712c1604d2a0afe6baac2ee7964c5887466144389080cab671b3e4a2e065d61ab39a4e76cb368a89026184746ad97f6d560fbcbdb1434bfa97c729e529d6faf707305e7bcd4f4eca9b8ce5075257798443cd56748ce2fe27786e8d2c0ddee7a2e1aa613e0aaaec869cb1e5726b90bf80a74e226e734e778534b67a727 0 3 0x1203f00648310006a022003 1 0x79003 ∧
    K [6,424,176,450] (2 :: 10 :: 421 :: 509 :: 12 :: X0) 6 7 0x3c23339c79d4c9fe3a862027534eaf03e2f9f99829bb1a5f0f222a2a7fa21fbab686dcedf2e132ba68e7720bee60e45ca1ca665b335cec3fe34d08e751e8be916e91eea05f9399402d833d925d6e33dd207b34540db8d77df409becad84ed7786fa5f8be5caf0b76d1fd7263d72fdf7f194ab358512f6182c171c6ab7267a61b2ebc398ad 3 0 0 2 0x1002000001 ∧
    K [520,424,176,450] (6 :: 12 :: X0) 7 8 0x7929c603422cc8f260679f0e063a9329cf80ff9eb8711ff30f2e5189d7e9c3cf9e18b8f2e1d7b1ae9d4c7623c3870e5fba14e84fa428343171c1c39f4e447aa16644924649c8f065c7010a044b4427907f0e7ca0f2c283976e7c4a0fe5039f0e1987f6215e122a9cf9fee9831f188c096fe296432445781022cfeb62ee08732846e402340b4a82418426080850438a0308780850478483 0 1 0x380c3002 0 0 ∧
    K [146,424,176,450] (520 :: 6 :: 12 :: X0) 2 3 0x197fccf1b25891fe9e7ebbec1f5e96d3aa0c7e4e15fe8c25116b80f767c5c094fd33860b907dc50959b0f7825b1691629b287d32471bd0b71c396b0be229da000976d7296f580bd3670b4df63937d234efcfbacc546bba3e7e82fbc7 0 1 0x380c3001 0 0 ∧
    K [346,424,176,450] (146 :: 520 :: 6 :: 12 :: X0) 9 10 0x9109fbdab2456c99ac4fb2d648d87b3e6e7dd276a735d95756317b68fba19fc5c05341ef9303469fe858b98364ccbc36c5f5fce73fd7c0b79551275fb0b601ff5f4d40d78bef71445cd6b59e5b6b09e3f34c4ed45312ef71af02ffc11e58cb0df6b9c31825dd7ab0a3ed0cb34f9ad61cd07cad1d69916aeb9ff31d2c74d57777c9acea5f86e3eab37fe8e44c06f4538264aa91dee4fadcb4a510391fac100d28afb87 0 6 0x480fc008f1e3009a0790027c077009f02b8027c0af009 1 4098 ∧
    K [428,424,176,450] (346 :: 146 :: 520 :: 6 :: 12 :: X0) 1 2 0x3538eb93f4333fd2effbe387d2147ca90ac5f4a53d09e1f494a528c230942558caf2a7a75de21ac4252ac6558ce4f8c6f0bbff69dfd59c69f9e1f3be30f7befa9ca3094a3394e5 0 6 0x687d0005a9420016804c005a1e5001e4450005a1e6001 1 0x4001 ∧
    K [424,176,450] (428 :: 346 :: 146 :: 520 :: 6 :: 12 :: X0) 2 3 0x5971a91b2a9b9166be49635ba66b31fa590eaa0eed5accb1231933b6b8640ed0047613858ff0a98c4ebc91132b749d725ac01b6ad767af24c69d3a62adb7dd36f969c5fd4945c08b4d50f11f59b3b2d6bfa8 0 0 0 0 0 ∧
    K [348,20,290,174,176,450] (424 :: X0) 32 33 0x42adeda21923d6db7bad75f76d9c5238dceddf70d50037660323a6f60d8039f170e02353770532173ac4c73e4423e813a53b553ef3409ee829d63b627cc724ad41261a314420eb81ea28562ad6e0adfd2eb82d80f57492aa12a984916765156056bcaa8f9ed8432327606fb7fa670aa98f9c5a653c64fd48473ec933bb2a6951c7d58f8494b232049d532dcef449cac75a237eda13a4cb10a40a70826f9e4eb3073f490a00a55de58fd034495d8a3d9df36feb9af3b57ad1a0384130231af011b77a2f034720c74ea3dbafad9b3129622dc41297ad593c497f005fdcd6565c003c50c27c6528187 0 12 0xc8004043a00000250000042a0000026003408180060206002c0814944020600240818007020b250c0818008020 2 0x401300c ∧
    K [255,20,290,174,176,450] (348 :: 424 :: X0) 2 3 0x73f3128501d2bceb2a274f47e476b8b72728a44deb7be437c35c8472ea0f9b1c68a363aa5ef17232381f93337e1f31659ac41422a726ea996a35686b57c5f70a726ac427c3ff31d488607040a24a8996780f7fe7363549c5d46bd7e6a0ea522bbfd103c79f5 2 10 0x2a518004a945001187e400541f800260024009800d0026001c009800600260020009800b002 1 1 ∧
    K [20,290,174,176,450] (255 :: 348 :: 424 :: X0) 10 11 0x1394b957a03eb68bda2a6de3ef8c144b1c36ca9514aab7d23c589c8b8d55dbb33819e5e2804f7aa781e0c13883fc4d11e59c17d20363da593e471ee2126cd6a17442eee9c73f61042bf838b4ff54346e01ce015f1abdfe14adfdfc69ba23092b12ed23d7e22004afd63f948cd98220b193666d87ec9bbf866b2c5c7d8157a3da9755b08302db72552aa2b483fa0a311dc2569710756549 1 8 0xc000800941f800a60018029800900a60020029800d00a6002c029800700a 2 0x29009000002 ∧
    K [82,290,174,176,450] (20 :: 424 :: X0) 24 25 0x3ac207d31423a594a43726e3b207ce20573209198ce0140f9ab7519ba49fbf1005aeb0dd5f97f029064d9eb25b4e5fbff3975c85acf0b597523f41272616c3fca0d55bd7e8ec83ba2a9c5a02978d1a9d9d9ff4fcbfeb766c39d4a43a221c1c26a5c4b30870db54f86b8ccce7ba721b36cd8e6036d5014ca026aa373300bfb3332e58775830b2556d709ae0d23d877506782c181d8aa78fc09c44c56e7f5268f63fecb552af5eb350261742803d1e341b68952abff3b32a7aa3cdae9caa13527a6d9a3bb40e40a20c1369a79f1244478668f82abc71a1cbf4f1d1c0932e95b88e7 1 13 0x3a000002081e000d800601860024061800801860034061800b0186001c061694b0185a52806169490185a5200616947018 2 0x7007013009) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g1 : (K [290,174,176,450] (82 :: 20 :: 424 :: X0) 2000 2001 0x3d0d656ff5a3502e6bba94f76bd5bdcededa1dc2f3c9c134cea8ef8759fe887302a7227239ffd17cece647c09f4b3a0c4927c10429afa7811d115d8798a62956d2980f7e3d49f90fb30907f3333942ac858194d2ac0bd72b24e2d31b5372fc951d00c443dcaecd35835eeed55420d04658b4cbaa54a29bbe2732d98cb302cb9c6e1004b2d78042ace6b1a175419afdaa46b4214ff1bdd3cd9d4690abf7b67eb7bcea001daddb657e851d095326b38913784b84accc09892269569726ebe78584004222a46837e15f451c01bdd346acc5155038c8eebada37917e3b43668951ac122b96876d938d6caee0b6b80dde2e6338c923d19128cee28ce1a62850fadabce07fca94034f75a000dd1db642783c7f567ed463cc2416991c4c4d8ee74073bfe764f4057aed603a2e7de75787eecbee494fbb630f3101942a722edcebe78e4d1aa15aab86b5ba26a3064ef0f5f8121a3a4fc25f76b10daeb9bdd3ba9b124f6d2429db35eda7bae8a1e87cb7073a54220f9497f3ed4b2155ff525143b881421dbe2467c5dadce78da7897 0 10 0x2a53401cf94c00750000057200007260019f4180097d060021f41800d7d06002df4180077d0 4 0x73cf07b04007a032013252 ∧
    K [200,174,176,450] (290 :: 424 :: X0) 10 11 0x140d97af4b43c2d69115a5338d7262dcc1ef8a00dd7cf34c113b71890d7b0fc15fe2b96b33b716341043dbe5a1c7f75c7e53be92dfa83b7434205e886c626d4f0e920af665a29d89f2688c2e92bbd35aba6a3f0a79798a89d03ffc1bde6125ab852c592e695a954db9299e417e6a2ff4e529636885ff58a356ca4191c77eb8addb5cf9d8742562ab6c77b7814de8a71e80fd4032ddc81a 1 13 0x32000003380e0029a1f500a6825c029a10700a68258029800600a68398029800900a60020029800d00a6002c029800700a 1 0x7c00a ∧
    K [146,573,174,176,450] (200 :: 290 :: 424 :: X0) 1 2 0x37d86df08c6738bf337cef17d631e669084a6fa42148be91ae615842518d1f28cb1384af1852339c35d8c6bd7da10866319d2708464fbc216fd25afc6cfa4a118c7b19423a7c21a7c64fd45f8952318c6319c63 1 6 0xbe538005800900160034005800700160018005800b001 0 0 ∧
    K [171,0,573,174,176,450] (146 :: 200 :: 290 :: 424 :: X0) 7 8 0xe0ca725e1c3c9484d1af3e081af06a41cf9e43c873efc47f5e3c7831ebcb0736bc5970e1cbc17e5d3870e5c789fe2cb8f2e86b110e1cf8f1e1cc7f229c5b74e512af4e3cb96185c8ac448c1943218797188fdb76e1c3871e1cd3f029879f1e3c39959fc3872e6cbe77e43d8b5e3cb88f23df93122d47d280ca03965010f2e3cbd63edc60f52280a31eacf8b58ec3ca2e1d503260c10c0604497280c097 0 18 0xb430000f89590025656001d59570076001801d59560075655401d59540075654c01d59520075654401d49500076002401d80080076003401d800b0070253c01d8007007 4 0x700102a00107e00307d001 ∧
    K [390,0,573,174,176,450] (171 :: 146 :: 200 :: 290 :: 424 :: X0) 3 4 0x323f6c36df6db3dfb979ccfcf7c4fcf1471e51830a34c30d71a74d30c34c66630cf1d8fc304b1c70ccfc36e3ccb2d31c10474892cb1da4c73431870c7b3f3c60c30c364aac73c71d96c31c72d30c363f0db68f9c30cf1d8fc36c11c713f5c1a819c31c31e9cc33e164a5c385f55b0d90871873411cb1cb 0 7 0xe025001a8000005a95a0038018400d80090036002000d800b003 1 0x7f003 ∧
    K [302,0,573,174,176,450] (390 :: 171 :: 146 :: 200 :: 290 :: 424 :: X0) 120 121 0x29bf7c6fa8d7921f70f1d060557e024403c5c189e7296bb3e386d4d3b78e21f02977ce12d0b4be6e0374ecb417630840e3181add6436ac565750e2a61c0fd11ae1b8f2f0c97f5fef67b5cc72432245ecef092176fb7f57343f23b8858ef1166af7fc3044544a7c800207ed1662a6acb70c0e143f7af21dbc8a85415aa756c4f2eb18a6874361b8f7228c2996c6896bc50ae28d796bf5cea3e5a8013eeb91b2f5663a84c23128113032b41063435ec9ffcf268ab33cf53e7b32ec5d6597391614e0f7c160d37649a8add45a889e780d7ef6878311010000f0077788d7b6506bd301a7a33767ecd1d2e679907216d6598d6fab91ae40a31d27cc9a5e62e8ca5f5d23f5fd9b956644169c55cb3f793f58a72d37a6f72ca9c63c8aa86231cacc5464d4de19cff8ff9ae8 0 16 0xa800800c295f004a8004007a0000045e57800e495d00100008044295c0140a56c014203b003600181e18009078600201e1800d0786002c1e18007078 3 0x701208000201e003 ∧
    K [0,573,174,176,450] (302 :: 390 :: 171 :: 146 :: 200 :: 290 :: 424 :: X0) 6 7 0xa2630eec5c9ec709cff9c15f304ab3bdddf3824f94549c6253c667ac6f2a1ba7d26b3e1b4f51979ec5f23449877c3691c962b528da9202ba447709a3d6193dfd1cf041b88633253d87341d84008a2cbaad8ed3fef738e2851b511dee962c57b3fb76339d6b700d6ca2da62d282c227c07d167db1151cf85dd63b6f5337e7ad422dd0122a9336 0 7 0x3a00000160018019800900660020019800d0066002c0198007006 3 0x700302a003000002 ∧
    K [573,174,176,450] (0 :: 146 :: 200 :: 290 :: 424 :: X0) 10 11 0x3c7f18f4c766c0d7bbee62064be565eabb3f2344fcbdeedff1ab96f097e3f2a9a0a469ecea0ce0f7025d4261cc0b2e2b5e4eef6124becdda4e095654027d9cda3bbaa3636e58f0be5c228a65f4e3f1b546ce179950137dfdadfc4f3a6107b433ee9c03d20b719045809c1344c825b8e1016f83d8cd166b98a74c329d6dbadaa7db199b7b7991a991e6b3fc323963203d49d55782 1 8 0x4c46c009596000260024029800d00a6001c029800600a60020029800b00a 2 0xb004007001 ∧
    K [68,432,174,176,450] (573 :: 200 :: 290 :: 424 :: X0) 16 17 0x85dfb6e4d386a82358f2e7b9362dd48ec563a4764a22a4c4bdedc4a81c6297cf74c9b4cc00db5088f09ca767f36d6e0944af6521990d331b2e03d3d270c3f8900d2fdbd0f860280fb4ba269078a9f2c4581382f585cb38cf64f0356ec6cba0cc5ba5d298f3cd0c28acebacaa353ef0d5459773105d3c3dcd15ba3bbf97f8fc3fc473b90b08ae70ace460dba4fd5e1b33502d616f87ba1f08a086792a7166a034340f3508b63b7442c71c69a5ba969 1 25 0x2047001e800000d82070106081804122050104c46c04182040106080c04182020104c8040418200010607fc04181fe010b07f4041800601060024041800801060034041800b0106001c043d1fc0106045804171fb010347e80418117010 1 0x81001 ∧
    K [432,174,176,450] (68 :: 573 :: 200 :: 290 :: 424 :: X0) 21 22 0x7ce3c0295c7bb6a85a5365b68e0b0ebe1ed878b8088e2f2227690e7b04231e2dc5983bb6e444dcaa8abcf6336bfa79b1ae0a525fa179c713eb5d0b59f5484d10c54013c61a128bbc127724adf03135ead7affb1f32c32aeb4dcd95f4775b1c07aca20d8b5c5d2174f416f574a1b3d4130e9282ab12d2b7f094d537de4eaa626d78282deb02db75093374b1fff5107082093a034b326e428b1c2e5555613a7d50198a752759b6a5917496b58cf43fbccc9bfae5c970d 1 25 0x22208001e8000013d1fc0156045805571fb015347e805581170156081c055820601548814055311b0156081005582030156080805532010156080005581ff015607f8056c1fd01560018055800901560020055800d0156002c0558007015 3 0x8200700000a002010 ∧
    K [529,174,176,450] (432 :: 573 :: 200 :: 290 :: 424 :: X0) 1 2 0x13d61f0c66149c6ef9fe79de631dea90866d184a9085356a4674ec2719eed8d5351946b49d3b19463bcbe108469d8ce3fe4216fc1f4e46727d1efb76338c7509e2357bfb195e338d25 5 6 0x60018005800900160020005800d0016002c0058007001 1 0x2b001 ∧
    K [316,6,174,176,450] (529 :: 432 :: 573 :: 200 :: 290 :: 424 :: X0) 14 15 0x5e2018b611f9bdad5dc1e1f44333a1153ae5f025d38cbddb3a80f4193d3e8926fc9fc73133dc27a370659c332fbd14245e24bca9ca3ff0d4bcfe1dadf8dd84b87683f96ab5d49a7458ce14a04c092464c5c99cc15b27626a6e4e211202b1a30788879fdaff542394871b080b942750e2c8a274ae46f443f5e4c96b087a8332fd6a87b8971a6cd2fc97a834cd44ea739b7c85b78ccc41f71193ff1c353ddd67a9a9c9610001cc829d3616717b7513f30115aa5653454f4641818c5b39c0ecdc450fa82949e5 0 9 0x3800000288004009796100e60024039800d00e6001c039800600e60020039800b00e 1 0x83002) ∧
  (K [6,174,176,450] (316 :: 529 :: 432 :: 573 :: 200 :: 290 :: 424 :: X0) 12 13 0x201adcd8b835834eb7ac5c21951a556e9753f8040a8036e6bd043cb82e7a3070234a2abe27bc1efd2f5b572c8a1de63fa79000604dc9b98349cfed30d07c8d65b6c32f3a7beaf1d28e927b4b2ca3777b1f79af72b18e34ab127b7ade1cf7e9c263ac4deef584fc5322179b510b5649c08c56046ebf6ebfac3f04fda205bb0f13ff2db612a7860b81f4b8bfc2be6efb5d9ddff4a0c999a77242898aab56b33a9fbacc64c9de0a4cf0ddd526802db1f7dc1782c8470d6bb2742b99ea4c42da11 1 6 0x60018031800900c60020031800d00c6002c031800700c 4 0x700400a004084004003003 ∧
    K [255,174,176,450] (6 :: 529 :: 432 :: 573 :: 200 :: 290 :: 424 :: X0) 6 7 0x2d315a7d4953fa5d9ee55db0393cf579b53a477f38850c7790b74955f1a98f61d137cb157168571d2c8678ce8ceda07e03c01c040c707b8100bb01a9154fb3c492c9baed5db94df57b844e6b93d3bfc41577401c8298a3d6080c59edd57790ecb6c59b8fecc973a77d78db6f1a78859a6d5a6fd071a76181d3f271a80376776d435c68d0e1258ebf4 1 6 0x60018019800900660020019800d0066002c0198007006 4 0x1200102d00208500402c002 ∧
    K [174,176,450] (255 :: 6 :: 529 :: 432 :: 573 :: 200 :: 290 :: 424 :: X0) 480 481 0x4df1987eaf626165b9af05a4428426e096bc75ef85d8eb008da9158c2accc5c68f66069cab1e2c65f9c32c24488c32153a39c2711058bd1515fb92f404bb2c202a94a3886c6aad5609007f33711348ecb4693789feaadf6d4195e6fe7d591128a7ad48f2ec623037ad511e9d038d940cc24e9edb3ac6fb834038263354f0dad8e72911a9a255d1960a587013fe951aad1218c4fc46f9ce47f3e93c39d769238034e6e7c414b032150563d79e30fd53a977da98f97aac18ee823b5bfc027590460d4690edf95325d44afb38b89d4ea08e2f015b80e14e74ea1f8287a7e62c5dc69977b9e7d714ec739d70518e5376b107c5b5f148746b63cb2a5463722e19c5b0064e6c287da79b7ed87178d84a1ae3f7e30345360e0929ab43e77976be2fe2788ef5a6e1834d00ee74ff348f4af5339cbec6b7fc6703098f14b5663398d68f96203f46f409dbbd038e31784916fca2da204d45a2d08563fc33f2d4b5115ff8a2f27c036b98bb666315b6b8b8 1 8 0x284700f8a03c0886001878180091e060020781800d1e06002c78180071e0 10 0x704c08702002902401405002d08f02c03f08600e00003b00302c002014 ∧
    K [384,18,156,348,176,450] (174 :: 424 :: X0) 6 7 0x19db092a39b12654ea751c4d7185d2b830b4e3eadb59afe8faba630f86aebc12d434f2b3a3050c06cbc20a97cfac047b0bc990e030642448ea871e6414e42b32cbfb50fe412a41d5adaad4c2050576a0a89878b64cf1af6510603ec54ad8faf4a306e930b019861397af4c2fc62e192c7d57c6ef796d1cc9b48ff9209bc0665c3d510d776d0bf6c55053e5985b4908c5f667aedadc27c 2 14 0x18000007a0000019000400580800064a58c019296200618318018d058006181380198049006480fc01860c500618134019211d006 0 0 ∧
    K [276,18,156,348,176,450] (384 :: 174 :: 424 :: X0) 30 31 0x27270489bd9b087eefecef102e1e332908331a7db9b970276936385bfc2b3d14cf40368e817c8ad3b887e7ded08e7cb5d30f4d1d1e7299e2ea21ef7244d0db150cc13329b5e9cad0a8db0de0948f718c2a9bd4cdf66f2937137eacd207f9f36f164e264c908460cee69e41317472739452c1accd80c02cfe5d9e54241e55bfe6117b445a40ffe5a152665021556b992f6f806849af36d1dd95b3825f6296d3a6c233c7e6b1e192a8bfda94857a2bbca54274c4f47ac6c4be18182a997f5ba6c74a57c8b510b17b613de8129066575c7d971c2a2caa9ed232699e9bf6e65e8e142242a63858ac3f72e5189587 1 23 0x6000001e800000a400100b50000018000200b965b0078696b01e1a5a8079211d01e480fc078d96901e365a007a696701e9c2a8079800a01e640c8078c96601e1a594078696401e18318078604e01e18314078604d01e 1 8196 ∧
    K [18,156,348,176,450] (276 :: 384 :: 174 :: 424 :: X0) 22 23 0xf59809a0a6fce8c45f77d4af880ed0f38ca5db954beb4495f63cfd54010ce732f3b28dd7d6941440f311af1208da3366cdf9a8166966c9d4be5bd8781f74c9487b5941632c23bea135af0d14e1c60e9ddfee0c8f06bde416860debf00a7d10e28bb0d50a4986ce373339af210a98ba6e33aa2f722d4e59ec6868543ddc71b31a25a5029e490cf7842c36c7689460d8fb2dd9db5ca8e82d651f3fe5a0983e44503531baeda08b8eed8baa4182721f6f4366784a3a767ffef6a2792cba9f6524bd4677983ae2eb3b8e81131e 2 9 0x3a00000400008020e001001480fc059211d01618318058604e01618314058604d016 1 0x8800a ∧
    K [156,348,176,450] (18 :: 174 :: 424 :: X0) 6 7 0x5fd1a69436bc39f94430341cd4d9772704027933af50bcbc8283075bbf8e04050734187bddcc71e03b0c3c8196883ee420e576d54ac530bd32690fdfee33817e838cbc8169bccb2eb368fc373eeba4218b39a00bac664d9b40926b94fe72461ce33828f28340f780fbfdb794fa948e7a06e9c4b5af038ac454e6deb7bd1046a89fd0f104a13aa81204a 0 5 0x3200200118318018604e00618314018604d006 1 0x6001 ∧
    K [444,328,310,332,348,176,450] (156 :: 174 :: 424 :: X0) 180 181 0x1604948534fb3dec871fc547dd8cea6ebca6a2cd929d8473876bb08c148eb83c36cc0cad3592ff9f8cb43b6af6a6be1683dbb5ec38900d6b10881b673d5b5ed106800a2c5646bd8dbec753999271ccb7b0fea9ac402076bb83d6cbf77d019006159424f71e8a603db579216ac4f9b34632bb772e1981cd96bb708f5cfaba24258d34b6bd98777bdafa359213d5f63ae2dced1caae11d4210a5af78fe5ca5298fe3d2578131525165c7c9efcd438b30cb7a3684a21d9564afb04326cbbd3457375175df3b685b89e08645b783fe31b34dfadf327a4d5e82df9248a07d0cb01d6e3b978a92fef89c0f310aabf826b92742d981452b44e708b0a07227ee870e1e0b768fe38fe862ce3f8ca972e50c4f4f70cc67c39315bc605164a79f10630d2cdfb8e0516c93ebb8c3ff6 0 14 0xc0008024e001004c800001bc11e0033800803c000209c9001c2d240510b4900e02d2405e0b4901102d170040b4901402d2404f0b4 1 0x24009 ∧
    K [346,328,310,332,348,176,450] (444 :: 156 :: 174 :: 424 :: X0) 21 22 0x155f33df918ae3cd8c6d8284d1527b10ec1b419ff8e2e1492c07808d1eca312d9932ab04268ed653d12ce3188712898c5948294193c6b935a30568f42e325e526515f65b4ec722dd334305c7ac5de1e156f1e58248c99bda0002fe918808d10514ba11cab711078245cc7841ae77f7efadfb5ba53cb865c524b6ff4d3e48ac1d49ef5c4bfa480cc6ac8ccd81bae174475510a4afe248d198f6e5d9cf2417df30333c88d27a51ac86e2480e8cd3812dfbbb50b2381e9ed0c9846300ef3471f4df31479660a5f2b619d56ca0c42a6552a6ac03e3c8c00a07907aedbeb18630 1 16 0xf047800ea000007e800001c0002007e80dc03a40070159014405640380159017805640440155c0100576970015da5bc057696e015d8024057696d015 0 0 ∧
    K [464,334,328,310,332,348,176,450] (346 :: 444 :: 156 :: 174 :: 424 :: X0) 8 9 0x1a17333872d0afcf8b0968c743c29f27bfdb304055f7db5000939c8b96b7572706b44cd624d9273ee2e07a829b61aa99ac18bb1dc2317dba7fba26343b476a00e7f782b34c7e741cb5a14a346ed8595749720cb7e2b3f99ccf3833433161cd6dbc7eff1367aa7081cced61bf1eb9809a6e867cfc803023f83724d49d4301b190e6e3f5e30b148df8431393397c84a77821d3e3be17336d5d28d9aff200b4c2a79e1abd076dd1d16a60f8d4c8d831cf705f1789de7b0503aab9e98ef347 3 15 0x3a00000270004009c000004a800000bd9760089011002249750085c0100224050008925d0022404f008925cc0224209008925c80237971008 0 0 ∧
    K [334,328,310,332,348,176,450] (464 :: 346 :: 444 :: 156 :: 174 :: 424 :: X0) 19 20 0x89eb2f2d634a5333c1a3af3efb0b4d1b678452424c546ff287605fae1e600618a792db8dfe0dc09eb5161891af69b96ea32842209d5f63f66e4518700448f4fa3bbad5256f713c812e9ff736604a19200b24618b668b2f6875de852d7d93412e54629cc4ef97f4a4910ebab8a97ff94778fbf118bb40906a43f90a50bdfd8fc9b43e39bd04caa79ab73686013c49fd848cc39105a74dfaf2c5c86265927c836dbe07eccb36531c69a8b1820fc3acd8d4eaaa9d2eab0e16cc573382f3fcd7f8b693d4fce7be383044339d5c1e3a2b1 3 12 0x301e8016c000005e800001000020093800400a40510139011004d70040139014004e404f013925dc04e4209013 1 0x8900a ∧
    K [328,310,332,348,176,450] (334 :: 346 :: 444 :: 156 :: 174 :: 424 :: X0) 31 32 0xf87d01e320904bf0310883fe1f911847e13df9fc06e94fa40823f1f884929c22a7efc3f23040841f0f884029d0097c701f0f884be1f019a4fe0a4f2fcbe9f0fafc3e41cf87c047f9f842be5f0f9fc8a9f5a4fc3e0a1e178b85f10860425e1087056df0f97c5e5f5b17c3e6110af8023e1e5fcfc5d0127c02636c924bf610f87cc25c1f979021c1587c4c1f0f9fdfe1f4500442df0f97cbe1fdfc7c3e3f5127dbe3b2a1fd7e915167c3f011e0fc4a07cfa85063f4a00a7e0c091743e6f068f0c2214080cc21f2907cbc4e908fc3c021f179022555ad9c22245afc42113f064523c3e174d801 0 13 0xc07a003b000000ea0000017000000b811f0029001c07e405101f900e007e405e01f9011007d700401f9014007e404f01f 1 0x8a014) ∧
  (K [200,310,332,348,176,450] (328 :: 156 :: 174 :: 424 :: X0) 9 10 0x266a961d3c688a0c4ca8b4ec35c9eabc70ea6f8cc3b599df3773a8c35eeb8c0c5b54019ab57f42699001bb50248f76e666286f5ebd06b8ef7bf28a76053d40885d22a28966c8c4f6404da11634650423c67cd3794c28c75565311709778752609ac2916f1465ca2b0d91f342d64647386d4aa3f4fa7948f760eee70311df36a952619e14f94956765a0d6e49310fced49885c4aa4eed7766f002f 5 7 0x1a024009e8000009a097009380e0025a096009683980257004009 0 0 ∧
    K [10,6,310,332,348,176,450] (200 :: 328 :: 156 :: 174 :: 424 :: X0) 25 26 0x1064194e0cb83983f1ccdeb312f94419285be91dac75e06055c5265f09635f824657e7d8e23dd2c91ef234ad0518a5feeb31462a4b04822a743c9b46db80e72e8fe0cefc9cd3a74e1432d85a5bf628216b3f80dd9fe2bc7822faf4db7238c36045e22b1e077ea7c45224046bda5a1bd627d433e33c60aab2305b474bb1cd1c6b3093d01dad2f421cb2fdb24e71c504fb4415681a5d351d8a0c15935b094d1200c63c242ee703ea2142981bfc70ac7204219a9c5ae4fe514c00cb90406ed1f184fbefed2378816fd35ed0ff2769ffd5cb35d02fb6529148a0943 0 14 0xe8000005c001002b0000004e00200a00008012297c0191a5ec064697a0191a5e406469780191806406460150191805c0657004019 0 0 ∧
    K [6,310,332,348,176,450] (10 :: 200 :: 328 :: 156 :: 174 :: 424 :: X0) 7 8 0x387154407f2aa90d13e1e281363c108ffbde8f639cfbd1e593874b3c38d2e1e3a95a283a70ebc395ce1cc879f44f873efc8e70e84e97145c4a16a4c7892eb4b875c052813a04b0e543471602244b564547810284c8f0e442a72e248861a28787221df877adc3af0e464878e1ccbe0e48f827ebe8e70e250891a3c4d91eb8314043c4925c3cb830e0408f446648f181d17c0e38bc1a8105992ed40a71210b130409787 5 6 0xb0000007a00000170000005c001002d011c0057004007 0 0 ∧
    K [310,332,348,176,450] (6 :: 200 :: 328 :: 156 :: 174 :: 424 :: X0) 84 85 0x12b2058f924f336876e6917bce1738a74438ed1d4fad09848af4fe7b850d256b05957e78ab223e148a0726153284b047a2199c388ceb20f4b148a9a13df7faf1d5138c53fa53f7b5dc6888ebdd3dc4b16c96f5496ae26e54971ccda23b855aaea0bb820251989c643463be04de142fa0995fb9810ede446e8b1df0e3cff56efeac7344ef57b023eebb9371d0fdc1c5b8a546a6d590581da6a0dcac98c6a18dd2ba1e20706744ce558dc8ebcf0c6ca0f5ab08550fbd9979f8c52db2020c1d8cdf7207e3fd419fe377be06529a314089e55f6c6ff2d64a7da0470dde9c3cc4b7cb8695cc3081e9c4eaaa8227317711b68343e34ddab8a1a6490ac0f5bb5e5925 0 4 0xb0000030e002020a80000317004054 0 0 ∧
    K [616,332,348,176,450] (310 :: 156 :: 174 :: 424 :: X0) 8 9 0x45d6161b36e5b64f9425e3f0930f3b92dfbdac48fa18430af9f0a845c51236891d81436a3e319c8a656e44e8159d426db714082983993843f655cdac04a4e41ebce5151f50b9856047043a740f9bcc0fa8ef035bf8d703ff77147f5cb696d5d065f76d9c2989842c912b9e9b92471f7c8bd0b98f7b2969c320bcbec19a15bb6cd5a765f3bd5c72aaecfe1cf84ed4752952017d683d571432392ece30e13e9d52d7031ff3e0e37138743e 1 9 0xc07a001b0000007a00000270004007101000138004005700400844764022c97d008 3 0x8c00100d00508b001 ∧
    K [390,332,348,176,450] (616 :: 310 :: 156 :: 174 :: 424 :: X0) 4 5 0xa0248db2f84ac7651847a9b60c54820a1a52167cd6ddb57326792e54a31b18a51c7c18eb980d51a6e051c1d4869809258d0513493943686faf40a9c28f9a91e38a777034e2e2b4e4f65e7894b110614eb4291a288993db9acd280976ae2b843dee9988a0353d2afd24b222c4608ef24cd9dea87eafae8db69c2a222ae28b3fd58dc5fd48c03bd14689ddf5ba01 1 8 0x100880097004004801840138981004e04cc0131980004e25fc013897e004 1 0x8d002 ∧
    K [162,332,348,176,450] (390 :: 616 :: 310 :: 156 :: 174 :: 424 :: X0) 480 481 0x120bf4e395f7f03dfdd2796052bf3ba5ea4a3ac361213c10f6551c228580ff2de71f735e3a4685024754501b66bfb8e87bb9fd261780d88428950ce58f2843338d8940ad5be820cd81902cf63fe619c301a4d7c63ca4ff86f58f2c5a0d4b2a26db68a00b36c022c1b4c3fcf84c06dbc24dfe3bbf95e99d0b025a9843d1afe9a4200f44ce8b3329a0835e87ee503f127553893c43accef86b9fdfd79bc342b7de1bdc34fe08b696053cda3d5c906f6ca8d68022024d241715031e420bb00ef43792939f3906ed69e2015176783a6cd2f0dd29452073ee2e94e5b727871311bab0ad72b769d0598841a9481c657c709ea53e290b4c709d84651558e74e0a1c6005c127d762e1ca8d9b6e1c298bc9c0f412e5da59f7066969944b03152670946e2b8575fcc5e5522b0032e73ae8a74906da7a439f11b5001d5a2290310741dd0feb17c6cb317320b860568f3453477a966eec0e905d4db9bf32a9d1a4b777823fd38e073b 1 11 0x1c98200e301e80c2c000022a8000053a0000024000801b811f00c00008191c00100ee80dc01970041e0 0 0 ∧
    K [332,348,176,450] (162 :: 390 :: 616 :: 310 :: 156 :: 174 :: 424 :: X0) 240 241 0x5994ed70b36ff0f138db4bfe07de74e8dc427b84836791889fa840e20fa02a951fc08f7514b72db4f0f5dba9470f3955981e2d388a2656562baee0d450a7febb7c48ced3d11b67b2e20bbef531784a8e02e91b1b1216f734722edf77ba024b243b1cc190dc91bc76bdd91225f1179b326969ea3c09bd77e8cacdccad2ccc78399b9c4302cad279c29f293d81597444a3a87c8f6c5647a8c7dccd7dec2d4af276e153f512cf9acc6b67cd49b2a131c18a7b1623cd8c379be186e71a419dd6bdbc036162fb307edea70bfd24fd85f9fa956eba324564261cb2b60e1e5aec73de47ebfcca7e2bdcf05ea22eceb1cdc9fea255277c73c84acd6d318dab41f8807bd9ffb777f5a9a65c41e949c80d2b36e5a505be744c42df1f3ecc705debd68a9640010c61e9997a4db564493c 0 6 0xe8000064511c0177000401b811f006000080ad70040f0 1 0x8e006 ∧
    K [252,274,242,348,176,450] (332 :: 156 :: 174 :: 424 :: X0) 3 4 0xc303f1971cb2957df1c70e53811df1c16ccfcfbd634f58734f3460c67c72c39b20d30d70f52d39c165b0cf7c0fd108b2d31412873ce1434cb2e55d22560c32c62c30d14630550c30d10c339e14e1d33df0d4fc333f3c5af38d95c55c71d934714b7c76911c604614125b24344e64114e1e2a4a18753f44b1ce04908904214604514e 6 21 0x300020016a65000da9930036a64800c99910032664000e298f0036a63800da98d0030a63000da98b0036831c00da98a0036a62400f99880036a61c00d70b1003de61800c19850030261000c0983003 0 0 ∧
    K [274,242,348,176,450] (252 :: 332 :: 156 :: 174 :: 424 :: X0) 3 4 0x30cb43e0c70478924d71c70e5ec77ccfcfbad1d61ca04f6e71cb0e6a870d30d70d5ad3a770cf7c0fe32d328acd324bf935cb4c72c30cdfdb0c34430ce4cb1811c21c52cf7c353f0ccfcfb4384f2976771c7a4716b1db04d04304248d4430cf4650493964f6187561d431ce4890450471ca145 6 3 0x30002001682d400da120003 0 0 ∧
    K [414,440,242,348,176,450] (274 :: 332 :: 156 :: 174 :: 424 :: X0) 10 11 0x1ed766921f0f2577dbd7ecff2f2957825295d850c2d54738590485e95f5656e37c6eff274223823de91886014ccbd8f17d937a5edb9922dbbb396d5a1f9a97dd893df53fa8450c31340835be45fe6710477d267c9627349656720e6ac4a70fc23a74ad8285ffa5e3afa2289749846bb596cfa2c78f4c40a558bfb8e7e2011f3f84ad017c5e504a8b717808ed1694664d7436a8bd6171d7bcf9eb690220de693bf2f6aef8648f5ea9af2d6 0 42 0x50000009a0c700590000010d9a400a68350028204100a6a68c029a0d300aca68802a19a100a68348028204200a6a680029a0d100ab8100029a99f00a68340029a99e00a86674029a0cf00ab8108029a99c00a6a66c029a99a00a6666402890ce00ab810402b210200a68334028204000a6a660029a0cc00a2265c029a0cb00a6a658029a99500a68328029712100a68324029a03900abc17c02810c800a 0 0 ∧
    K [384,440,242,348,176,450] (414 :: 274 :: 332 :: 156 :: 174 :: 424 :: X0) 6 7 0x8719529c0d9a6ecd9c3cebd7bbf792d14456bcebbe7497a47149e72b6d20353653f7a56eb02390c828c21e8ae7d757da68f08731bc4318060a8de847ba71bb29f1e313ced66ef9e1458b123aac918feb79d273d6e83c355d17bc7d76b90fe00a76e50f0d32d931813de9024adc6e0612cf82c743af72022db1c25354f5021d1310d37c984f83ad8ce209eb759ddfc2590e04bdf72 4 36 0x6831c00e400000338004004d0580066835001820410066834c019a9ab00668348018204200660124019a0d1006b8100019a0d0006866a8019a0cf006b8108019a9a90066020001890ce006b810401980b60066833401820400066a6a0019a0cc0062269c019a0cb0066a698019a9a500668328019712100668324019a039006bc17c01810c8006 0 0) ∧
  (K [24,440,242,348,176,450] (384 :: 414 :: 274 :: 332 :: 156 :: 174 :: 424 :: X0) 32 33 0x77d59e7fe04d216b14c9b3b888717402e075e7143d3e88763b575b7114ecebabc317abf893a09d8e339751e507a208071a85650a0efcbf8f6959b48931ec627921a8e821a50ce79d26b134f2937747a5d4a55ac0df819b927e233df3bee545644eae82024d104dbb56d8410d49de0dfaaaa8523add1bb1db4bd65e6539bf32416e9fe42e935229ca1392fadc9c0d9449196e858dda9c970318040861442a29411b78dfeda91ca8cf39f4a40e0b785d944e01998c1637c3a30c7ce0cf9b5bcd2bc763df5b794f44de1ed0 4 27 0x411200438004019a0c700d900000100002006d4354081a0d402008104081a0d302068330081a0d202008108081a0d1020b8100081a0d00206832c081a0cf020b810808090ce020b8104081a0ca02068334080204002068324081a039020bc17c08010c8020 0 0 ∧
    K [440,242,348,176,450] (24 :: 384 :: 414 :: 274 :: 332 :: 156 :: 174 :: 424 :: X0) 11 12 0x168f08caad582355f2e9cb8b123def898aa1ea390f5fa55b1fc95edca3b7da8169c7459a554148a534111b20ead7ecf49e690e1396cabb471bd25b54f82bd69f312c06caf36609bf22beee3a9fb30da5442970c31a839709cccc10839f6ae55a0b2cb9c0184f34583e7f12d83975e157a5b8fca76de6fe66ec920c3d5298142d4f16102f04685d27067b9b21fc2d971d642a10c3432a770ea88629d309d49354f50a63 4 24 0xb000000990d50025c48402da0c900b680e402ef05f00b6835002c204100b6834c02da0d200b0810802da0d100bb810002da0d000b6833c02ee04200b2433802ee04100b6833402c204000b6833002da0cb00b6832802c10c800b 0 0 ∧
    K [159,242,348,176,450] (440 :: 274 :: 332 :: 156 :: 174 :: 424 :: X0) 4 5 0x2e1d77e932eb5724597efbce464076c5a89bb78bd8fd08674ad57dede9d7a7b858b34774b3afcfd1eb9fa88f0648f9c42824018122c2b629d42dcaeeaf168ca13f080e85851a63119f84b1adff630ded486751b658a49389738a16b7e44b32024a2d73bfa0f42169fb12a0a9f1f5900a1c2eade94d87dabddf4f5e548b86f7 2 11 0x1203f002da6c400899b0004266bc010901c004266b80109114004682d4011a120004266b401099ac004 0 0 ∧
    K [302,242,348,176,450] (159 :: 440 :: 274 :: 332 :: 156 :: 174 :: 424 :: X0) 7 8 0x70e5ffbf2f153671e1e5761efd47f1f63f9e1e5d3ae2efc7970e1e1373c5c88f0ebc380fe9e7856e64b873efc07f4414b974e243273ebc3a75f5c39f4c4479f4e3448f0f240c73228b874e1cfbf121c7974e7df879b7c3a8fe3dca782bdbb0fe3d89d1e26c876ab83860ca679f5206d2f3e96b151a7e0794e7cd0502043191e3cb010208786 4 1 0x24000001 0 0 ∧
    K [242,348,176,450] (302 :: 159 :: 440 :: 274 :: 332 :: 156 :: 174 :: 424 :: X0) 2 3 0x10b5d135e9446512e4a7084d0473c2a35d333abe116beb1d32750cb1ef4c353dcc95de587561f6789cd54bbcc6a9f9194e4267a0b7fc6c791b9260faa741ef9c6315a9dee35d6ae9fa356ac539fee9eb039e8e 5 3 0x3a01e001682d4009a120002 1 0x8f002 ∧
    K [376,368,348,176,450] (242 :: 332 :: 156 :: 174 :: 424 :: X0) 22 23 0xc2b1fae69c376eea093391a88d170716e1f8a04fc8420c3000471ac06887f4ae2a866c203cb5b5ff5eaf5ff1881be85f774e3917cb342445ea217f2f2af7e75a3ad7f9c1648f82e2669b9e3feac6bc52fa77783ec710483a2651e42ed13ed03eaf1f11aeb9cfbfe3908c1dbe72b0b7b047103f49b080ead8c7e5d7cd3e82a22d410cf7b8c425d7755bb970a3b69475786c11377fe964250789cca67dbd1e0e1e95f54603115ee3dfdd95777e95f45ebe7c0c798059101c503e01a52452ad0d8efe45641e6b2becdf1f6f1453e749afa621648 0 2 0x5000000ba000015 0 0 ∧
    K [276,178,368,348,176,450] (376 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 12 13 0x3b01e1cc59cc6c46c7bacf946db7ce54b6925f93490140af49a4957f70aae1b20bf9037b24821f8bad91061c4734fcaba796022873c65f9a6fb72359c135510a724b216fc8c8cb6b4f436bfeec155c1dc5423a4861d1c700ef76edf8f0a4573c37b315cadf057f606263af6302259f8d50feb7d1a126ec75f1e7f3cb4b7a0abc218e08e5d89d77874ac65d004686530ee22e47b45363f89d157203fa7e4a9e5506281f672771be3a2ae976a73cc24b8b5272d6fb155907415b74bcda49665bb8eb16a2ab33e4e3 0 7 0x60000029000401140000035c0f000a70aa00c60028031903200c 0 0 ∧
    K [178,368,348,176,450] (276 :: 376 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 144 145 0x2a91a76f31aa8b947d296a5f09d4a2da23b7083ab2e2e94c001559b51bd686ee1ae7ccc543984c293767ff587348a669e2a3a1df9dc58ca09b1489029ee3450e904b6197e66ddebd09d263796e4b9fcbf6efbf06eccb67e03e0b2917eacfa151d3308b51e01afb348a76b81199725ede4cbca15abef87be762af9c89bf53c3f58f55d43b380cc1c6456532574643b747f67e92d607ee3e4deb3099c37d92de4d69f7e0618f5a69e0fdb6d40761eb469975a48f04b9e5a412ebf326aa2f5d8477be59e810b48da9cd1431d3510b233420fb8f33b493f312a119898f2695685f611259d13301951ea2b24d97a34079985d636708cef5033cfc7e414a7e0aba6d5eb39c4afe1918f47ea242b6d032068b7fb7bcd96f8a248f61c4ea2c6e08cd6642eb4f7 0 3 0xe00100250000011703c009 0 0 ∧
    K [368,348,176,450] (178 :: 376 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 17 18 0x127c547f20730430937676c8944fb5fb14666e1069cb32819d41dc27e1ae7c7abfee9c8b0136a75b03237532dc73f3797c997535c54caa705f7b02d18c10a005d47b56883a3336b1b6d0d0d9cf16f5516fad5ce2b1e9dcef225c6b2c67cbb5a796acba29a6e6c5146689b95bc7a8de2f8adc9a02e33dae86ba80631e66153554c2a1d4b122adad265847e6e03aefc6284b3dc16a2ef7a95a9491ba3766ab717635b27828adbbde9484069315674368a172a4af4a5726cfbdc1f4eeb035ade3749e16 0 3 0x2a03100238004007a037001 0 0 ∧
    K [398,348,176,450] (368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 9 10 0x249ee1262eec94d9cf860051e7dae9197c6e2ff32e3749d65504bb56e746c9efc4f3607dc0794060994df0d96f5959cbb7c408f81f6e5e604072285e10a0eec94c01d16907f2a31a8252e9becf2d361d4e27532ab5ecf3a7aacd4dcf298b3aa46bf16e2df1ef9dfbe215147d472ea03da1a9024f4d45a1e891dfaadd69fc25a898da7ad6f3babf9cec81c21cfdf16f491a885f066c303b69f4832b11984eb1ec 0 4 0x6a6cc00da1580039a6c800ce000001 1 0x90006 ∧
    K [276,348,176,450] (398 :: 368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 240 241 0x20182c2a979586b9d72c44e340aa627825dc421420f8956405b6e3aca0efaeee1d2c44dd86458dd187b10d2e9d744cdb6b8d47cff0429af0b854c12d1838d1fb7b182356d7e39e3de6c5271aa50a3c9129099020e2115a73d3967da21aa334a718679ef77de755e6adbcab93ee81c145c6128697ac641ee76e9dbb88b2f2467f61282073bf82acfdf4d14648b8dc3431de8b8460de737d933418bee02f59efd5503606f5d0c647dc4ab490eee437653fc8bd235b7523339a84966eeda21c8b67f5872cdcdbc7f3647b30d7b6d2e2f96c8dba5ba75f286b261552bda705655214d04a33e6b8c44ad2fca694cb3225f080a7ab4a46586fb30fccee88bf90d23b4cf402bd2acce92c19f467090ef9e82b00630a10ee38758020a64c495f2d2442bf0593ccf28424879f66283d0e5e5d42b12d42e74492474918de1a062d6e84a73ffe7c6ca73 2 11 0x90100165000006b49b400d5c04010ba000049900040fc411c0235c0f017670aa0f0600283c190320f0 3 0x9104700302100202a ∧
    K [186,348,176,450] (276 :: 398 :: 368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 1000 1001 0x5e49d6a9e4b73572eb180c3d6d686929fbcc1557cba5961a1be59ac9c66461c087aba0406f5e9b063b36f7ee41010a3fbd8b9451c93e57a9da1d299d2fe5111aca7131572c4b191ccfe062bbcce639c18f651c93aefaba1ea1cdcf0984b2762c0ac4296d11c3e1c483e1ad7027ae8fa0f78ecc2f0f12b64136695afa996fbc1299ebb0e3356b70ae288d40d69fba9e18e5694af99f237552b73c257bc6d536cec73af601dcd8614e121823c49c6179cef006999ec17cfeaf219bb807021968786192a67aceadf4ebba95e7ee1c690d97349b878c1bfeeb539f0807f17a834b66d8b6bf1d094c29ae0a142cbc2c539f3a58c38c897ef5c7eb095968cb5167106f003fd4439ba34ab91f46af62cc702ecfa585c90fa72a99b479d0343f358728a6d27b57dd16288f84627db42d4cb3c4b9acb628bf744bee814d581298d85f7d1f3eb9105abfce0fc13fca9489d7648c5d779a0bcb7bf5367e2453335f5511ac11a490aba97d3fe8b0b54802590eee4fe835d9edf4c65c9c576ba8edeb054a0a60d11437a3d2ba89aebcd3af6d 0 8 0x2404003d400000f183e048170100b7b00001afa0000413800408c60ad135 0 0) ∧
  (K [244,362,348,176,450] (186 :: 276 :: 398 :: 368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 16 17 0x30037e2584dd21b0cee82c547fdfa11e50ccc044eecab62f3340bcf241b166805a00c68defcafa5e00bca261bcf616bc60f59b8c022cb9f9d3db75f19e5c4e9183c5139a1035b27b883cb372c4df6dd9ee18d951f570b529b45fcd98508bf2183bbbc6f3435b27a0c7c9e713bba58865511aec6afaaf014d2a679c37901814351819fca959ea7f4890673cfde133dc8df5dee8bbd834ddbca5a1eefbd0d6c30665cf9fdd7617cf21f671e02fe4b302a601da88f9ce5b08edaf1b7325f8feb97a5dbecbc3f88480a4f171ec9c 4 3 0xe001008b0000015720a010 1 0x92003 ∧
    K [362,348,176,450] (244 :: 186 :: 276 :: 398 :: 368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 96 97 0x29443859dcbcfa2c24390d89a641ddaf1191250973ed505d6f338b81069053bbada3ce9ddace8d291135eb0779e52167cbb91206cb19c422af825bf5d2cdc6a80eac6c700bd6b15775111feffe07eef7a497717bb8bbd11db1c6e048a5ba34d2affc079c92b3562b02672bbe677a4e653d19f1120870d6d658e2beec93418df8cb840d03a4668cd542f722676934f828ac97dacf7620f334ccb20a20c493bd37d31d9055f964d5d54b912578eb39e420bf1f52936d6f014f6a8b9a539bd8bdebf6a31dc361fe726187c5fe73d56c8e6e4e6c95e535a4ba76612804b64f5f2b4a9ce37b70306f48ad9ad6f57c5cf20123d5f887ec1bc2488c3533f131637a1dd86ce46df5ea23c17c421030755ffd445296ab916ad1f2ba84b2fa4d275ad17d66ac27 1 6 0x4000802ca03c018b0000090e00000a00008055720a060 1 0x93013 ∧
    K [392,430,348,176,450] (362 :: 186 :: 276 :: 398 :: 368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 22 23 0x4ab13a4b7d6d5cfb30862759ccbcef9d96ada7cef03d0f6b20d9b336574a26cc5f130cd16cbb64873abf87febb627fb5e0b1d48a0844f10d288555a485c86b92411e13bcfd2feffeecd2fcc7f1807fed91d9a4ae4f98af8a5e7dd5aa3fc0d277992d6505af93979281a368c1170bc62c5e58d1b52dc6494fc19191a38c1f5ab4b22ffd3451a32fceb80dc59cc25b4dc94cb8d9da837d89ea5ace88bcab4eb33c7dc027bbec3cbab4dcf8980851591b557c5248945835aebf22d1406e4327146b655d733c69efc250f12315f9a6e18f0a100ed3a72b9def74 5 6 0xe8000012c000008ea6dc01d720b0166a6d8059a9b5016 0 0 ∧
    K [430,348,176,450] (392 :: 362 :: 186 :: 276 :: 398 :: 368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 30 31 0x195f1cd610c0e2ab1eda536b36568844d48afc15f4e501e790196cb103981a6b4b9d974cec3f5f7c331ed5668df13384ecb56f5b52cc43a57b3d6a0239d28fa5287bc470abd506a780d34cd4d4c6cc63fd9b2882414edd8efc5f6f3c2d8b99e15b07219183c139a3d2ee7ddf350bb10ff8191961c2c5b4fab1244885856e992cee7383a4707e4ef51b2f267dad72ec100791195de4026ad35a39f970927260517d4db5c2c070b2471a3c680dc9987040e08ecd32f3a29f07ef9213edbb85b97eb2b1a16f07972357b660e 2 1 0x1720b01e 0 0 ∧
    K [162,8,348,176,450] (430 :: 362 :: 186 :: 276 :: 398 :: 368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 4000 4001 0xa508915354ee057f57f91b6b39832c8666a35171bc1bcc1ddc7597311e7998a8b21cf819b507fb3615a33428d29e879d3ed4f838b8b46cdaecaf078f06c627f77fa151675fe397deb503697d0460c08eb66d0cc6d22be966c74c1c2e531ff8eaa0dd03ad1143f2c7fe659ab3bce17ef507da0627d58f56b7c76a03d987f479cf6459e519eafa6c9d112adeb8057bc1166f66a349606c2e90c6a7996961d7cfdd8b868c027e3fcc9d9433bf43f4d7d09f6aee5eeb85611e943545af5dbc71501974407dc6d1aa5ca6745885c02d26719990e84ed7f8c8a3bb7f5145397119c29f200ea81addeab3232b8f8f8d999021d6f46c7717496658490b76fdc69691479dc5b06488312c5553e19c4e7ae6374f7eb1dbe2e5525e54e04236c08ef89c2d92bce593ca582df0ee5bfcf995b82c237987f13308f53090e5ad1aeb99fab2c5dd407ff6326d7f58b0716116635285b07a5bbe895c7e724e301d117830cefb66502a0fe5700b972defd4f9b100cb1142543eafd8c152a14893145a19677b53a2d9c74504368a881bd39e71bdc634d0973ae3893a1cb8f11146100ba9bbdc0eb1104371670cbecf785a946bbab88764ab672578459f7e4c83a9d9e5300861265b8db5a6ad8c5526676174401d68c45c31a35d04fea0e99d12fa691e083c1df5882246d844ac2510de0295c37b2d4445966e2e6c8a9672663b74e84a57e86 0 8 0xc80c41197010045b000002ce0002ca442c002fa00026390000044e00128e 5 0x9628300351f02e36a095001094011 ∧
    K [8,348,176,450] (162 :: 430 :: 362 :: 186 :: 276 :: 398 :: 368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 360 361 0xc614cc8b6cc17b32c16c840df38a3c35fa23cdf7cfa45f1941bbb046948acdba37fd0dcb18553cbc59079085001a1cf335e88a7ff187a652c2288a436064399a61fc43eca15bab32ae59f06ae2d84c5b60860100f0c0dfc42eeb10476dd0b3d0500aad93e999d43f9d3b295dd119a0ccdee0cd196c782eefc427e9c63af73bac9bcc5190778a2d5607ed3023be1e26916e1259863266e2d55b8bfb4e0f51b379f3850a9e00fc95ce660d60c8f497c789a264811acc6d43895684ad75cee8eed51898ccdbb44013499a1524a41127fe6f802ece495b7eb9b7d4f623748b521ff3926fc34ae9f99edea08042980fb93add3c1b768abd5fdbd7b94febea58292cff0bb5b0c93cd94f8e6093b86df367ce9e252d57a6b26e6996e48da02a9c7a5c0fccfee6817c28b518d8f166cce027f5ce67362f1ef56ea13ad7c54a0bf64c0fbb93e74fa12ccb 2 2 0xe800005b400000d 3 0x9806509705c02e05e ∧
    K [348,176,450] (8 :: 430 :: 362 :: 186 :: 276 :: 398 :: 368 :: 242 :: 332 :: 156 :: 174 :: 424 :: X0) 72 73 0x3a0225af0cf1af313039778473dc290c62f484fabb2eef162eec9fa8b1a156d583e8a42cb7ac32120cd6520e118bdad3f94a382b358d925f61e0f8fa711b804c5fcbcbb2b9a1fb77caea8b448183125e0f812728aa43865c0232a950f87d7ddcd8cacb6db64fbe14f2b47a0ef188dd406d9868d1bf330812c07d740c9bc4e73c1e08145c80369d460e5f007bc4aaabce110c7ef937e00ba12230878fb75ae048a52c32786c2e4e6063281cf16e4283268357a0deda0535a55a4e8a72ca96b942f08530782316cb7e1feed11f21d0ceb3663634b36f332aec5d7b5f55b6139f44429ee80d919b791a9626a48ead7a66b41 1 3 0x380c3006b000001ba000006 0 0 ∧
    K [509,501,432,22,176,450] (348 :: 174 :: 424 :: X0) 9 10 0xdbc8431e4eb3f3759f7da5508b23bea88b19a8fa0fb2c0d8d86d515b1693fd57b0154019bafe68130c377f69a4fe5681e5c8025233183d8cdc5236826b8c0f27a5c9493fd172533824f95076ef11effeb4a314d005b722b64878cbbfd63dd53d6807a714efa12b3d9f29780780d0f3ab49a04102a1ccf05e1769215e85db4b45c87c53bc382b910b3175c8c482df29e8c529dca04f03c774dd785dcd7cdf593013a3024d8db93b 1 15 0x240010035800000cd9bd009b821402669bc009ba6ec026e0d7009ba6e8026e011009007ac02400c2009c8308026e0d6009c66e402799b8009 0 0 ∧
    K [382,446,501,432,22,176,450] (509 :: 348 :: 174 :: 424 :: X0) 17 18 0x4406bd28e624efe57af4e852e6ab214556a355f1dd51ebd553a643c0bab355947ca45deda3792b407836cf079e5a0f254d101c3e4a72fd2b9b5d9c3e64bfbba1aeb4faae1aaecae1bb1bd764c7ca89d7fa69ab019a25a0ec171fa4d15ec1bdeac65df8ee4ca9519f279b8adae57b21c8a8fa14d6cc337602c77dc5d9e2f8ce6726deec876dd0dddb09f2229d15d51747fa6358d634e1fb5d0b373c53e344487692a9984673b6205111b81384c8a332b0a527f5ae383201dc95b083c11fd59d5c48983e99bde8d1823990222065 0 35 0x140000055a73404569cc011ba72c046e9ca011c042c04700b60119c08c04569c9011b8214045a0810115a720046e9c7011ba718045a9c50115a7100456124011b804404569c3011ec1600470049011c020004569c201198060047010a011c043004569c10115843404569c00115848c0456122011c812004561f9011ba6fc046e9be011 0 0 ∧
    K [24,446,501,432,22,176,450] (382 :: 509 :: 348 :: 174 :: 424 :: X0) 36 37 0x1364c25db6bd8fa19203605479a1623ee6c4744ef886799d5318785024925177c2ecf0bb61dbd46aa4128c2c39cbb57687b0a595acc292cc69a50bcc5aa0bc7a040adeed3d05035f46165b384f13c39d3ed83cff2ad211087b76c2f4d2715513cea7bd9e64779c08ed23b141d0afd9518c73ea16d46c08290d5e6e5cb755e25d5c2e09168d2e2c70ac762a0c78fffc7cb41e7400c1599e839ba0c40b6d78385d38b20c214d5cfa87f73bb8a7c7ede00f8445ec2103df4b3aad850f095799349c4a664c5317ed2a480bccb1b6a6b85509a5b47d70865528c8214495ace5ad6f29bca56597f1d5ccf63 0 14 0x1800000d40000129c12c008c03a003b821409189cf024b835c0916124024c27380926018024b83580916123024584880932048024 4 0x9b00300a00c09a00d09901d ∧
    K [446,501,432,22,176,450] (24 :: 382 :: 509 :: 348 :: 174 :: 424 :: X0) 8 9 0xf8c3b570e2cacd21e4a7764c9ddca3001baa9792c0f34295f1dbf79a4fc3acec5e76244feed2097f8da950387bc74e4056780d688f9c69d7685bbbe878f73f13b41181a19097067340fe34458d126e176144ba7b508485471ceafdeb578a421564f0826f71e8ae5480a4fff26b668c7c9d50d7c9bbca054357a19536c4809aa9a0e072fdc972df6d41d2aeb0d266b04911804bae4896b03e7f6fc3bc1cdae17fc25cd42 0 10 0xb82140216026008b8044022e0d60085848c022e0d7008584900216122008c81200226018008 0 0 ∧
    K [501,432,22,176,450] (446 :: 509 :: 348 :: 174 :: 424 :: X0) 5 6 0x11d34ff96cde9fb90215e059459ed7733f36f9b7e5ef0dca73ece31ac0eedda8cc57d34d659e916b9915015b7b0daea299bf36d3870ee67d071d9b1e2f12e8dc661ae489d624a9a1c53e220d4e8bfc15c0e1e91ae59cad9bc099608f67578fe01e08e87ad7f3387bc04c252b9994344966f2ccb9df10c920a174484bcbd81f1d4ad47d2b9e043efc415341e3f999c461 0 6 0xb8358016e085005b835c0156026005b80440166018005 0 0) ∧
  (K [606,432,22,176,450] (501 :: 348 :: 174 :: 424 :: X0) 5 6 0x8a485833d48c2357447c66fd0b4c90954545dc4589a382972db45d077b80d501c019e0ff64034dd13379ed6a2350257aa7d6105cc139666443091d104c97f566a31664e1c345ae45a74dfc4d61615eddd4fdc30799f0b3b67998c8cbe7b0d4f00b06ff0cbb4db5f1fe32b4feb67e4889065a637534fd18aec04dd61456cb4864 1 10 0x5a7440156026005ba740016e011005980600140075005001d001530c100560124017220c005 2 0x9c001008005 ∧
    K [165,12,432,22,176,450] (606 :: 501 :: 348 :: 174 :: 424 :: X0) 18 19 0x1344d864fca49bac6cb55708925399dc8395bb9bf0244f422119c1aa5b1579eeac911cdd3d3354ae2139edcf2b509c67686d13f32c741f2d8e966d1920087ac2272e3dbbde109a7fa386c27db31fef0f3068615af8df1a61300f731b0e443c5499226eb0a36495ff57cf585a3a5b40f055f8262395fe8d9834e9ec5cd251b9857ca17831ff5260b7c98c50d6352c8b0610ad82bf99c39c7bff27663666a8782e26edc7e507d80bf9dd4bef1de1f112306eb87c66b65101ac09a9ccd886fd22a7228076b5d527c46592 1 14 0x50000008f9d90029c12c008c1c301232760048c9d701232758048c9d501232750048c9d301258098048c9d2012b804404a6018012 1 0x9d004 ∧
    K [28,168,12,432,22,176,450] (165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 60 61 0xf27c9ff13aa5a5b970bb262200ae64cb762dc617e707627f9701a07a6eef39f2e351e19ec3322073f1c206e167b40ee3f45a0cb8d4fdaaceb963ab82e503faea2f01828adc50d9a9d5d567166bde0e2238034349b46662a59a713a5fff26ab13777c6aa4c1cb5fd87687c212b6382edec9ab50fb008ed35b6948b536d1472eb43275b7b9e43f8bcb0390e92cd6da92e7a31502276fe7808e591741db4a4ebc0a7cc6e0fa09d71897b4e61b79570ace9c632033c02edb981ac4085b569bf77b404561c8a0fe0393440bdf31820dda170500802b700d508c8f47da1c1190313baaf065df06268cbc9d07664a1a03cc3ef12fdd1aab69e37de9388fe82 0 6 0x18000009400000752768007400100190004008a125002 1 8219 ∧
    K [168,12,432,22,176,450] (28 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 10 11 0x60407aa1cbea4fc494b58bd67d98733c9d0f37ea953beb62f4c6bf0639847347f94e8ad34b134e04a6de706066a8abec2bafac20e7d94c2e2d9145a7b7fd2a0ac70a6c9550d884f4929f9b34c881a8770b14e7dfe69ddc6e01e88cf81a7fa8bb3a518821c82c19c4bc9f4c6a5d4dbec4e538881e87ee9c297f0d9fcef19de76fd0c8a4d551631a86c69a84b0421dd63743eb88d35a8e054f1b05f3e2159dbbbebd21ddd20bac77f 0 4 0x4460004104b001a677000419db001 0 0 ∧
    K [248,12,432,22,176,450] (168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 2 3 0x18e84372dbaa9b7c842104b25837cceaa59469c010134e3ac9512f2b437230a71491b153b3eecf133b134e410991882da076b825ba1a30939c2d8993cf53c45c04b8e1843077757c97670f08bf777717290c19cc6adeb4b3d507af806cfad3e9de84c1 1 12 0x5809800ae01100298060009a09e00268274009a09c0026826c009a06200268268009a09900268454009a008002 2 0x9f00209e002 ∧
    K [2,616,12,432,22,176,450] (248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 23 24 0x4559d678149f0d7771379eef4543028957e8aba73528000fbcd9175f7f25f58c4f179d85eac4bc92c5bf8868669c1485ffa71e2974507aea9498d609e62be5bb2b450ebf88e85fdd959e8f126bb28d40b8f730218d0ac75d4d6a0a787d9a29accd2f919b9865d3ca8cb52c2d5d17c31f3d3bafda45e5481f3122139c611dc27d47ea6052ce771881b34e4b0c8985cc708ba01d4b68462cef64578e3ed28ae65055fbaf0995cf942c6ad854704359309d3711b35fdd5c6adcd54c99603c289d268f41dc22858c6dd396975385bc8537fd9ad002295157eea97 1 26 0x1800000e4001001580000096219017b886005c29e6017e279405f89e40176085c05ee216017e278c05f89e20175885405f89e1017e278005f89df017b885005e49de0175a77405ee213017b884805ee211017b884005ee20f017b883805d620d017 0 0 ∧
    K [616,12,432,22,176,450] (2 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 17 18 0xd44aa62cedcf51ca1d4d1a3ddb8668d7fa54c2c96e2c4975bd07e6f933802af6f153ae1967758d9f1290bec55c9d1079f39c30b3ca1c0d9e173976568dcbc351048d0584c130316395f1535edc12200dc895e86aab5bc3d27a863ead4120f6d09400ab25deee03ad0c68bf5a74d4e417a68c591c99ee489f4868abe85abb5c46ffa92b4053b76b16cba8cbdf9badfa4de85eb6bf947ae7ab10e13aa5134abf9beb70b6651e6527240d68316ebe1edff6fd9bb0f08b852f744b67c83b742f4 4 26 0x58000009400000290004009a0c400158864046e2180115a7bc046e9ee011ba7b40458217011b8858046e9ec011ba7ac046e21401158854046e9ea011ba7a4046e9e8011b884c046e211011b8848046e210011ba79c046e20f011b8838045620d011 2 0xa10020a0001 ∧
    K [48,318,276,12,432,22,176,450] (616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 6 7 0x15f084aa8371fb57c5c2bee004beb9a2697749dbe51a490a1b6572cabd0f736a3d59a0f9c75ecbcb2f532044ddca8dc7c8b55286a0a562bc5c1ad11dff2f1dd2f2b2f528e11b285602ae7db202fd69eb7e72b6a751e8104d513a3bfd77aca67a1a98fe29cddb208ba9f55f9e889e085ab75a70bd23a859b54efb5c309ee3987cce5eeb81d77c24c7d95df73c6ba7577991f75c42a6d920276f0fff9709be5c73abe3532b51 0 7 0x600000150000005c9f000190004008f21a006600280199032006 0 0 ∧
    K [318,276,12,432,22,176,450] (48 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 10 11 0x2d8b73f3673747f5390bcff261075c7e77ad48d5ed5dd347978585afb15c647d34bc568805c175aa2a572abc29fc3c3a7fd62ba31a143bfd5f29e77e5642987400b3ae30c685a8909575a374dac1c6f8181c791846fe918587b5c55258a234758f50850ea50d41dfe373f5cb076ccc976416ca953091d7cf18b350a0847d9bc5824779e49baa8b35d0458e32498f500f2349ba1078fa5306eb04b5b89320eb898bdac35a4ffd1ad67a2 0 5 0x600000390004005a0c400160028029903200a 0 0 ∧
    K [276,12,432,22,176,450] (318 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 144 145 0x150055c04c1e633eab0766ca54f3b70fe24c4cc32791a6f46b98ba3af5f1627357c94eeb8a4d9b25015dd1c3d2b9f0186b61290f51c94aac62b28b87484512d45f66487946a9b9b441d4763bdfe0083a84c546a563d32b8229f82cec88ed56dd95aa96f53e5b4496060aa602d1841388b1fbccaafdbf6d1d5a7a5e47d56583f3a25839a08b7e7f323319d06a937213faeecd11757ac2a58233719aa4a0ecefbac44b7660d8aa646d722de35ea5f6fdd32875627d24dfa539d03c9bc957b22080d6953fd5cc769757b78f2f3ca914023b93b94fa6496b3e0e1e391757017a90fa7d13594f2066e1c8a386a9cba54f7e34dafa215fc5306a04b64be1a54633047c9de8628e67a06e5827dde9aa793af45facf21088200609e847fbf946440749f3d2225f399e19651c09f441cdc7a07f4f796a 0 15 0x600000ad84d0012400100e88168035607302e50478009a0a700c6a7d4241a9f4090b804424069f30901a7c824069f1090600282419032090 7 0xa502f00a0160a40080a30020a200200303800200a ∧
    K [73,12,432,22,176,450] (276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 10 11 0x54c160a1f907dbe48697642287712cc19bd71aff619ef4fee8aaf90e3541b7716427baf86edfb39da5d586d315d555ce2cd6b31d0c436e6a13a27a49cc4f94182a71dcce727a46d5e93ae2c501986e0f257cb34ad3b55729dbd2df81e814c94241d91d1392509e15649ee8371e7cbe96fc3b294dfda46f6de0ef35f62a3bb217db4fb4d2551167d51c1f5e877e282235b5c9d77a7464f5cf60b93217fdc77642c1 0 8 0x50000006704b001367e4028d9f800ab8044028d9f700a367d802a601800a 1 1 ∧
    K [186,4,310,20,12,432,22,176,450] (73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 72 73 0x12ae158de7701eb2f0124325bc7171fa2a63498e95188919fab3a3772ecfea28bfe94d5ac7b0c2919eacb319a066fc737f2a47ba35e74c3c48901860abc71ea045eb98c00f82c0239c0ffac7a0bde163ac10fdf4ea09c94b280f97e7b117afa32ad25174ce08471fdf043f33895c8cf05e1654c9422ff20779111d870e709b6ffb068d73c2d891ac478bf935d5f05cf32827dfc0189801ba265f9e2a4cda46f5ee7b336efdecc0fc0f0f6318333f364a459bcdfe26c3fbb56b4d0a0b4a3f357033336f545bf4b8b0017ebcf1942bac70fda5a72e9646cdcb3f24276f5aff33960002ff8fb245f9d8c32f858af44fe2bfd1032ea050ec455113a4b6f9472817edf902397ad28885932bbcdf611bd1 0 14 0x180000130002004b011c055400001e90000010601e015ea7fc123a9fe048102cc123a0b2048527f412149fc048b27ec122c9fa048 0 0) ∧
  (K [472,250,162,4,310,20,12,432,22,176,450] (186 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 6 7 0x114d2c61c9491ecad9c362787a2208646ee16831ca62eb86ce3506bf77bb557fb1bea0a89feea21a17b544722f0e982902e92650a67b0e5ab2d7e63eb06c86a361ea20d60da03fda576a6d4c307fd917d5ff12b0b33b142138e17ce143e23400dfee7b47466086010a9995bc88ae13596af19183fedcfc3418a1f90a9ed521639228b6483a17e888afdbbfc3197748d0fe00960afc9fc5c8a61225a7cf38580899e45313a3ac78cdbad6e4 1 14 0x5000000ec047002582ac01aca05006ba8100196a03006ea80801aea01006300cc018c043006ba80001ae076006e86cc01960ac006 0 0 ∧
    K [464,250,162,4,310,20,12,432,22,176,450] (472 :: 186 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 14 15 0x54f1aa6b1ef13cbd2530303bd7cb30fe84407ba0e7888ce3056b6aff511d2f4322dabb1f2e38a8594002e52266f568e666396db781ab8f44a63b751703d4f0fa75eb08a10e3b371fec59a3152a27015790dfba28835720b23454581ee9ee1e3909caac212941a76a244b815200a365b1333ecbe9cabd1137d0902aca8538fa2b0a3becdf16e1d001e96aea2813fb37de15be62177116288135a7550a31fec89ebb9b94927d89a4c54e7aa47f5d71894056bcaae1835f1050a3b 1 32 0x7000400940000073021c038c08600eb0164038c03300e3010c03940d800eb28680394a1900e528600394a1700e528580394a1500e5285003aca1300e528480394a1100e528400394a0f00eb283803aca0d00eb28300394a0b00eb2828039a10600e6810c039a03300e5282403a4a0800e3281c038ca0600e 0 0 ∧
    K [264,250,162,4,310,20,12,432,22,176,450] (464 :: 472 :: 186 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 2 3 0xb639168cd938786b787b6eb95eca249503993ffe501cf25075e25a13ef39b385bcf60d94e2f89c42bac02d173814ec2ef5ec0a4ef1763c8045c5242884e070c38f17ae7b22cbff8d0d4c1af020774870c354a0d83ba351a11a3adf71696f335e33deae527eee0b5d47a9a0b7773d4a1e70fc98bdd65 1 41 0x14000001b28e40084a38002128dc00baa360023a8d400a7a3400244354008ca33002301880084a32002328c4008ca30002128bc0084a2e002300e8008ca2d002128b0008c146002328ac0084a2a002b01640097a290025a8a000aca27002300cc0094a260023010c0094a250025036000baa240021288c0084a22002128840084a200021287c00980050023287800aca1d002b287000aca1b002 0 0 ∧
    K [2,250,162,4,310,20,12,432,22,176,450] (264 :: 464 :: 472 :: 186 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 5 6 0x5afbf178c505cd4b9c00fc73d1ef4a671fe60bb704902e67459cd16975a410e7a488be8e2287f306ffd40522dc4773a48961717850f74598811922ac8e4b75e1c35a402ac04974b54a5e8f1fe904e8c3cb045a7efa88295d71294aaa9fa65220702df571a1828773d34807225534fc12b7236a6f3d72c9048d0e29f21c6e9c8ca349a57fba542ac5f1d2cbdb43adf94c5535e5 1 8 0x50000004c08700530218016c0590050886c014c0330053010c01540d8005 0 0 ∧
    K [250,162,4,310,20,12,432,22,176,450] (2 :: 264 :: 464 :: 472 :: 186 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 10 11 0x28084ead2f7e3d25e43a5b764535ff3104efc588fb8ef534ebe2de2ed4e8e37bdd091d6cbbd61143a48ed5701af6eb1dc38e698853aaf308f0f7e18c3abf987ec4dd7e3d8e8302d6ad20e90d4223a8f2ab5778e1004498cf492d6a32a1307bc272e8165f18148b3eaa85dd08b690d865f576cb24845b944d1cd0134aab8e4b8d389fe5c78fdd7ab1b846000a5d11d481a2bb7cf54f5df2214cf965bf66e74d2b46a14e582d1a1b8a67272dee974b8dd33927287843ee2ed4eff632becc42cc81675b62c53f7 0 7 0x140000023021c028c08600ab0164028c03300a3010c02940d800a 0 0 ∧
    K [2,162,4,310,20,12,432,22,176,450] (250 :: 186 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 2 3 0x26f1bfe5d168b020f7ac3dc76bf1d97fc77be0de5cb5abc5c103ed883df14d8dc08c5ed79ba89e9ccd24651c26d95a298e02480cbcb7199ad251d3606075e4b4dad00afbf317e00ab17225559bbc3f9129379ab73d5fbe0daad6c4b41d0019ff4fd53818acd2f5b2c294f3884858262 1 7 0xc0870023021800ac0590020886c008c0330023010c009421c002 0 0 ∧
    K [162,4,310,20,12,432,22,176,450] (2 :: 250 :: 186 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 2 3 0x26f09f36de099b96d95722617386d24b52f8bb184e41b4026e07467fcf07ddce5d81d61309bb78b264c0e6747466e83d6abda1919c1c4d43b06af5db9fe466f567684af852802e55ae075cd73eafa9ec53220b684acc47cb76b34ddcf9edf9efa89c20439845192337dddb97edbd5f2 3 6 0x3021c008c086002b0164008c0330023010c009421c002 1 0xa6001 ∧
    K [4,310,20,12,432,22,176,450] (162 :: 186 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 360 361 0x238517c7456b8e483678e8373d2964efecf0e48123939e2e2d9be7e9aee42d35ae2e93dba65e44a04143e81cca86be6bf18c837f0e4ffc8817377e451bdf76c429c2648b7a05d51e6519deabf49102fc0fc4a04d9c9c6df3929d631541cc35fb5909b56ba4bcc9665101b0fd62461d08cf58631224f4d478786f545106f4ce6f61c581d58f3b3fa57fb31b1b3f061b4ad3ce742457ee503e202ad02536a4f7afd2c845d253b451747f9f918c86fd20acd1ab77018e47670888bdad7749b981b02173b8827cd9e8e2a9d485071a4b2de0b6844b92b5e120ce2d00c7db211adb785df58e806c45b9d25db484f166d0a98f88dcff190d7aa2c8da3f16b2b9e86591fa6b4d1a6b76bfe20e8777f708f25ed99ef2b5f8132abfa6dae67787892415784a8d2182f07d3eb47acf6aaff0ea767c30f7f68d3e913bd19e01f1ebf03f7 1 12 0xc8004036400001a102cc5a3a0b2168304985a04a3e168b80445a04a3d168ea8f05a04a3b168ea8e85a26018168 0 0 ∧
    K [310,20,12,432,22,176,450] (4 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 10 11 0x5946f6676de4c459df6c518d530d3236041acf91708ca7fa7631729735948023bee889ffcc2c9e9b21731178b85e3b7905cc792900df52cb6980f28aece1023fe63de1a2f21db439b430522adee471deb00641ef612ee50d3c33f77e53cfe9af2ac7fd9189573c92662331554d0361ca851c6fda46de6ceb5703b0cd61b789aea21b333fdf06e81c05675d7a61acdb342d6e15f66494b1e98c5a16f2c827061a577aa9fb6a4767da7594bfdf9da103f141c75b3d782 0 10 0x180000094000001b011c008c12600ab28fc029602600a3087802ae01100a5087402a601800a 1 2 ∧
    K [20,12,432,22,176,450] (310 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 11 12 0x1e72780a5dee110564946add6dd34982c762c9dcec33a8b4144b99fabf2759d40794ef31fa13dc86acd9e196d452950c8c200587304edb0eae706bd3ca15547feb7896ae3db81ba5093874d87ed25baa9a211ae8231f841dd01ce7d28fc42291eff2ca9fa7f9c1d5481cac4615439d017e95a6a2f93e823e3a47334af61284ea8756f9d6c20029257072459912b0fa35bea9bce74db19f5c263986ffe41ef1d62183 0 7 0xca400013049802d602600bb804402cc21e00b5087402e601800b 0 0 ∧
    K [12,432,22,176,450] (20 :: 73 :: 276 :: 616 :: 248 :: 168 :: 165 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 96 97 0x52db24a3e776874d74817b0a6fecf07ba61c5e976a5862f1b1d0eedd10c1679193f37d4db940f0fee36ec054be9262756527e803f29406141fcd437670e21235acc1da9dcf2f1cbc5a5c7703b982c1dc71ff6f833d215a1c723ef358be6a5453cbd3b04c238d02b1067da0e5e6bb2bfdec9b90f767d6f42168a07e0cbb87dcb4642bacacec321c7e1d4c665ee3a88eb3b5bee7f6af088dc3f23bcd40407092f54d10e9bb1fd41ecfcecae0d7777789fb045572dd53ad6ea439822b518ee47f4c9482460bdf1a78e8d3cc1e01421db8d4ba4fcf96118f9910bf9641b523eb8be2ff7f879ed773791d38a705c5988999e506b04e4 1 5 0x2704b006500000196026060b80441826018060 2 0xa00b00001f ∧
    K [414,432,22,176,450] (12 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 16 17 0x2024818547154152001413e2a96dc2add430b6f6630a52937880ab5ebdd792cc2f3e56d87ef20fc0a92a6cc670c9e02b9f5aa918fa955b1f186ecbfe4fda2d2c29a55d3854b7aaa0fdcbe4f809c808e84fcd22687ad801047bccd2d477a1ccaf9dbe81b4c115b926a42ef458f959d33c64f214674fa9447821088699ed124114e005fb3e061ec2cbea18914daa954b96c895bf5b48631648fdf75cb86a3613ad67b298e3059e553fd276e20f4bcb881f319aad8682b5364972a21b9fa9d33578e7664ff13d 0 15 0x110d50015000000c60730019c12c00640000035a9200430a47010369180432a450106a910041aa43010b80440432a42010c84080432a41010 2 0xa7003003001) ∧
  (K [358,432,22,176,450] (414 :: 12 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 4 5 0x156d63e3bec86214aa50940f670122ed8b89ebcf29da3f455ba0a512f229cc4330ec42fb168ff4a413918ea351fd8aadb05eb251d9b8329c9bfaa3769e5db152df0e45e96e580b969d7472db58ad878bfd8b2fe41d6242dc9eca7b6a721f3afce16cee52d27ef523f3933a910ad58e286c54b58f7d021e906eea07a65e3e6ee9146bc4640195099f191d32 1 3 0x16026004b80440126018004 0 0 ∧
    K [0,432,22,176,450] (358 :: 414 :: 12 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 6 7 0x70c7f39e789e6989c518738af74ab8145bef48c9b82dd3ed29bd3fb081d847afe9d3deae9a7efe1adeed78c82ded43e7049421702a1b734f6dc5d0c5ec1d6a2ca28d22f655410774d86c654638705287df1b99e7110f6ab370820a584cee0e769e6784baf64fda12a18df3a9903be032c886d 0 6 0xda93001b6a4b006b804401b6a4a006da92401a6018006 0 0 ∧
    K [432,22,176,450] (0 :: 358 :: 414 :: 12 :: 606 :: 501 :: 348 :: 174 :: 424 :: X0) 20 21 0x59a5a7a051ec6e1b95aecc88dd002ea826fb2b86a8f0975c891635617caff8eea7881b2f95b3c6a3ecfb60f792366dc8e1cb6d484ead1b7bd469ecd8f3743c192d0d52b9b4e312ea8fcc459d5c5717860b74206c10e94c03764e6cdda026faf3b377b19550c18c1e9aafd5041174638cd3ddbfd497ae393417a93b79bd7045b5480617364f275dd1da8b894552a514dccdd9fd6712b4906501388c600e025a122b9380b1105e6f1a207568a5633a7c5c50257ab60f396b49fe40af2db356aa9fe7e6ee332147a7 1 8 0x3c8680048a500016a93c0067a4e0029e9340096026014b80440526018014 0 0 ∧
    K [606,14,22,176,450] (432 :: 348 :: 174 :: 424 :: X0) 26 27 0x878dbe0a803e70fcf8d14afed575d4e2d584ff09dfd97da7d185316d5c8678d9004f90a62fc8c9438e6fe7e443e2025d4c8e13723470502794e5a7efec92fe0329daae51f3da74ab16f74111a31175304be91e425fb2a623494e262f06098c9ef2b6ac6fa5d83acc47a3627350801a617852644a79ed81211621ce1f68642486718e5dc1557e713df5ed30d9707f2177e34aa3f5cd2eca5e0f103b5aeee986b9b445061bc44994c3205eae5f352e6d20a2eeadde3647b98f744beb06bb830a7d4acdd9f 1 6 0x1d4068007401a9859006930c101a6012406b220c01a 1 0x8010 ∧
    K [388,14,22,176,450] (606 :: 432 :: 348 :: 174 :: 424 :: X0) 36 37 0xd14f2740fa352dcbc6da7f6412eee3a224634f84e950dd5006d457781db9736d31810364f8f81b046eeaa366499a15470a4c9305b4d9ad96d48993cdf8a8c1c97edada68d11553ff81f691e0b06fb6fdc64b2de751f35a062a02d71fd69a931079b1710c2f9fa459e12e84a13a63d18d34dd804e69af0ba8915f54e48454edef21cf555c48b192a5d453194549f4ecf213587705315543f381a012576cd752e1447b51d7fc2dc4896279f97103fe74efe5e08cf9d73a12d6dc6880c848eeae921f00dd1952559820a7e47e6b3a248823d1e9f7ea7 1 2 0x18000010c000001 2 0x6004002002 ∧
    K [264,14,22,176,450] (388 :: 606 :: 432 :: 348 :: 174 :: 424 :: X0) 96 97 0x1f523f20f575b3b979934f68cc9e414ebd8c1fa7ba15f0e4aa247cd6ba5faef59525b652954961aa7f0d951ffd06c1f592b2beb82828fa18fe300e25a3b3fca6899f6050153b7e6f1a6a1ff3c0cdc40a7f97f4a01f71bbc8e76fec1bcbb651227ca5bc730564920dc8775ea1bba5237ea5ee4a546efdaa21fbf22b4071c2f305ef3f8e728f01c07d931c9254ede67a664f15f4a45c8e981b8e0278b54008129e9406a0294bb30e98c9a2a6c297db3a00670b2f44eb3e83e8643b04782e7a1a40c757b8874956ed3ecce293e3fbb4a60e97a577e54238483d84c14bb1bee089fc2289bded206ba8e75f4aed624a568572e3a8924c1b2c706a121ebeb22acb61ef1a5941f0d2d54159f48cdc49d5f6032 0 10 0x18000018400000250000008e0220027044800af0100028404000a0013060600281818005060 0 0 ∧
    K [2,14,22,176,450] (264 :: 388 :: 606 :: 432 :: 348 :: 174 :: 424 :: X0) 3 4 0x385d2913ab33f4ffec163f15103e9c90e624a4ca1c34c6d4b4c35c4fc52e60d18c33e0ff20962c919f4ca44f4a55d34cf5e16518c385108b14b1cf53d5411c343d2dd448f4b43e3de24d0fb3c22df15514714b4ce3ef9ca4c59ce38718d1d32412ca04d1c31450870c11cb0461c3 1 0 0 0 0 ∧
    K [14,22,176,450] (2 :: 264 :: 388 :: 606 :: 432 :: 348 :: 174 :: 424 :: X0) 9 10 0x38d7d07a1b525b88ebf7320bf883e759c34d28ecbd305bd9cd4927c5af544fbc72a2edd62395c1ade04619142457a1d51768775425318cfdc616815e22245bd21e4b12b4818ce23b9db94780619032420956d6c3b9c82c56ddebea15a7538abd5f41da41269c4c7b810ce196eada1a32374e2f66fe988c9e88ce519302de1a6928850ead49199932029d3b99fde974990f78ba43ba0cb9b4fabf241e95de3e073f1e4c786 4 1 0x6000001 0 0 ∧
    K [154,22,176,450] (14 :: 432 :: 348 :: 174 :: 424 :: X0) 13 14 0xa4ae98d309a22b31851a89ef2eae003fdcb2e441a2809e2ac6ef2b2b0ab1b9747a4fdec68ddd00bd3dcbafbb5e24bfda084170b2ac4f391e8df884f4b4fb326e9cfc0b2f779ea77e801b801c95b51b805b2afedec81b0ca1963319b9bc38a1f34ff1c70bf358cf01e05076eaad0b19da3086c294ebb0066dd8567ff351176c6f6dbd118e41442633bd3c03dc05d53ff6d1c4d840d30946a6ead5ff67858440da9eb407439 0 4 0x5a94c0056a52001284940091a51002 1 0x6002 ∧
    K [248,22,176,450] (154 :: 14 :: 432 :: 348 :: 174 :: 424 :: X0) 10 11 0x9798b56a74e1ce1904df1530c25a936efd193b8c80b716f007fa45b442effe8f03301d468fd44dbe7d1c5319a97c9e271b67d5a3dd0de4be35ed45dc230773f3ccfa5d428bbc23a6e46581687b3bc149d72aedb7b6185ff934f72de078332f22a849075eef7a5626fffce4c3179a5650cb2cdd88200228e209f769b27b03b467d6948d1c77d9222dfda90197ef9b5fa13f7ffc827b99ef785 0 11 0x400000144820005a09e00a68274029a09c00a6826c029a06200a68268029a09900a68454029a00800a 7 0xaa0010a90020050070060010270010a8001000001 ∧
    K [22,176,450] (248 :: 154 :: 14 :: 432 :: 348 :: 174 :: 424 :: X0) 13 14 0x309946ca3c3254893a045aa7c575f8b01fa11df79a96d30a2efe97ba3a45757c9759135e7609bacfd302e9888079bd69f695b9456fcf2ad08c364f0fdf956a461e6b16a60f9c5227b0e9515b4da3400083affff58df30b1feda3f1e01149d870d76527efe24ca65d2fdde38d0b2e239c4e301beebd10988059fb8c60bf4cae9fd18443c6749b194fb5c1a4519ec14aebef81c9ccf67e903a01e65c7c0d062fe42ea65d082f95c3e857314f3a4ec 0 2 0x500000067118001 1 1 ∧
    K [529,160,176,450] (22 :: 348 :: 174 :: 424 :: X0) 2 3 0xe18b9568d2bfce35a66e88cd1fe902032c77a57016980146881c5f6fcd7d4699f4c7befc34bb2d25796fe4105bed3ccdaf2a89a1b2f3e22f946cca5955668a283316f61d3c6c324ee4c3dd6d81310f572a5c79818186c0b79f4b2fb8c4 1 0 0 1 0x2b001) ∧
  (K [329,160,176,450] (529 :: 22 :: 348 :: 174 :: 424 :: X0) 10 11 0x908ca6d4ab2f70ee865e619016477daee537e76e596d0d2dfbdd492df7180d3e4304b40a5fcc8b24039ddbac14afcf3504ec7b623126499bfbd6a796db846b3c98ca8de017db5c96c39f9e6f6be0364fc07d5802ea50a2a56bbda5ac6ba8e4bf4e34d5aabac00659c74ec6fc69321f11f1cf566ebd2d03174b3a0c084dfee11d77e578d5 2 1 0x1304c001 2 0xb001011004 ∧
    K [322,160,176,450] (329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 3 4 0xcda528457c0f4f340fc2dc753f7fd6cb2ab1c205b2c70db2938d30d78e31431ff48f0cfa538d72d12561c914b2c70c724b54f0522473521932994ce66f1c33d328b0c614b1cfc4bec31f38df46149f46b8c584518116a18e46a16bfc90a24cd056245f819414520451d218108108134b181081 0 8 0x2801800ca08c0032816c00f008b003c023000f00060032822c00f005b003 1 0x5001 ∧
    K [306,160,176,450] (322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 1 2 0x31ad71f6bdbb17d6efccb328da3286a31aca90ae314bd63884f54c56509ea51a4251e423edcad47e21384e7184e9287fd0f4a7183edaa6b1f93dfcffad0ad254ae7d39ce3594a3 0 27 0x1aa590016a960006ba57001806f000601be001806e800601bd001806e400601bb001804180060107001806fc00601c10018070000601c2001986d400601b80018004c0060a560018295400601b40016441400601040018295000601b60018018400601b7001 0 0 ∧
    K [515,160,176,450] (306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 9 10 0x6919fbfe911cee2dbb023babcc009df2446fe9e5e52fd86231246eb9e5eaabc4920e0ec49115478f4dcdefb8dd1d3c77c85e56df7bd4b49c2563463a0ad24612ff565ca7c1ec39399ab47b39426c8c346c0b84fd59cafa568850f794d5b176a0662ffef56cb169477723093ea26fa26d273bca1e41f6af7eb18549e805157ed9da2a7609ed984dc73d9389e738da74fbd0ade2 0 1 0xa5a001 3 0xad0010ac0010ab001 ∧
    K [441,160,176,450] (515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 3 4 0x3393ad32ca26acc7ac0fdf73ff3f1cb7d38d30db7c95d30d78e34d3ad33c33ff8cb5c36df7cb1cb55a2d74e31d32c7dd0fc38c91c30c25c73d79c545f0ea3e39c9f97fe39d18593cf49e09118f3ef0cb8e65deeccfd33c91c744b145 1 15 0x1aa5e00108898009a1090036a97400da1080036a97000da1030036889400da2240036888c00da2220036888400d4220003b487c00f9a5b003 2 0xaf0020ae001 ∧
    K [491,160,176,450] (441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 36 37 0x22c871228b7e1b31e65e26ca1da64dff5d4ab8f50a5e9c1254dd17491d3d1aae26ea83dc4a0eb97dba61d8a38b601d80e486c304447b9ebc49a434ff4d4d85be2415bec2ee6918f4ba5e3b0069f0d8909c418e5a0f141bead25936a2be80a2b4a080674f4d566cbb4009064b72c191dcec886282c197aba1afc1dc3c2406985cf088b767eeba7730e51035243bfaeea323a882f5d365e5163b5b1d1152597e70ec36860cb8ac81b750830bb828a43ed813b5c490d7c6121b619dc0aefb81549f12c6574e197b5bc5c1d9406f8fceb931548f8e31972e857c0cb153a6b8848fdb53575c6bc67d320f37160af775 0 5 0xaa61001b8158004ea600016800000a1a5f001 0 0 ∧
    K [422,160,176,450] (491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 72 73 0x327c37f62f2e28bf633acbae5373aa852df07cb260ba7d1e1b1b2a563aba4ce177513a2c636da44f43574d252f4c491f040489e54724c262468b486b4a9bb02ddf91a19b199387540102a0451426dbb15884d346d629881bde18fa8a92c9e8329eac0299a99dff48d1cc6bfffae6a0feadab354ec472f4f4f2e457e0202777274345b063a8e052fb1748bfe4324dffa4e8291a8e85790d9dad13a8e2f8eb4e4d6abcfbc8c83d9b07d1dae5970b90b4c3c420d33fd51e862dc6a26bc3c3506aa0cad8ec87916214da5d5c452dcf34a1d0995b488d5d7b5b73475c545d2578b89a4d4dcf9d5ca77b6bad5405c428012e50547a6435fff85c11279b2ef6dde56a0d314a7e7c943d23a4182b 1 6 0x300000182a6200468000011003b0045c03c1238003048 0 0 ∧
    K [178,0,534,28,160,176,450] (422 :: 491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 30 31 0x7e25d76cfbbd42c17dc9e53e3c4721208710fa0cc936cfaa3b1241975d81c314065b869507671875e23f5ed5ac13e9a2a586dfa592bb62ef68b8b006bd5c9ae6efb72a55434b2ee11499f0deef372e253eb48b0d8563b1bdf930cc8e49476a5ad473c78a39784a18504c5d6357e9bc34628bf8731cfdb2ce317de4ce19cadb0c395f1d4cb5858a71346fcf2ff5e0b4c1038be4343e977aa08ef6d542c5a6f93bd03e4a7d18f45660ae1e958ae2ce582cfd9f9774f918466b95e155c35290a9e04ef4b46735344e8c5947b76bff8863d916931a80990d1996d032ed 0 19 0x3a0000050829c009c04f01e68224079ca6701e70110079ca6601e70178079ca6501e7001c079c05001e02990079c05101e68368079a0d901e5c220079c12a01e7298c079c03801e 4 0x1601402f001015002002014 ∧
    K [157,0,534,28,160,176,450] (178 :: 422 :: 491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 3 4 0x35ca0620938c30f52ca3c62c72468de5c373f14b69303f242bcb09314b0d70c94cb5d30d75cb2d718b0d29cb4c30cf0e61cb2d784904f74234a2ca1c50a31c72d734908a9427e5040fc38d70c70c114b3d914f2cbbc32410672cf1c0fc4fc3ecb5f96593dd29d4420871c34858cb1971c7bc74db1d39cb0a30c30cb442047942147 0 16 0x6822400daa750036a9d000daa730036a9c800daa71003529c000d5a6f003ba9b800daa6d003ca9b000d9a6b0035c22000dca6a003729a400f6a68003 0 0 ∧
    K [268,0,534,28,160,176,450] (157 :: 178 :: 422 :: 491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 9 10 0x4704b8cd40bb671c6aea04b08b195ca3d406cc18be716f8410cece013bad28d8d9bc024b37600c45d872bb9a30724cbfdfd3d95fca45d537b08302908a6f55bad5e652935a1d5181ac3f377c8fad1360937fb4a7d9b4380ed13160e9816ae6b7385c278c90654f249fb14880cbc2b69dd82eff1ab00d1826f6040160fd9a75b7d4dbaa233a42d274b13906fc7fa816135bab58532540d910ac379535c1b8839fba4a7f2e2fe53d55922b4df397cf95c3115a261ec337728d8a3cc9b9b84bdd 0 4 0x68368025a0d9009682240257088009 6 0x16001033002032001031003030001003001 ∧
    K [0,534,28,160,176,450] (268 :: 157 :: 178 :: 422 :: 491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 120 121 0x58304566cb5a4de1ed3beae2ca5722fb1dc8a12366f53f7da13ab2b8367ca84a392cb88db5cb88e8637937a3a0619ebce3f3dadd6dc3cc7fa895398f759cc668222c92a937dac138e5bc653a040cc47bd0dd5d102a357310e9aaf5b5a6712b5ce5174e6a871ee2de7e105437cb29dd0b09399ac15f59f2cd4e33a2cde9f7eb0a484ed1b546f04825b27fe810128228b0ba1b59603d66c6f7df91f75bfba3f46c969338425037fa6b0aef0fe9148721e4ea78a922d05a0bc998fff608369294cb9dec29cfcab57cf7f092285803bb50fa4fa64c001bc6cdd14e13cc1c56c32232f4c7c0f61ce752f5ffd2154481bec25ec365a9b7d680fed53fdc5176c39be053ecfce91d33130f5f951b75d972d7be1fe5cdb7b3cf7342688f71d5ad3fd60ac049d1a906f0fc1 0 6 0x3a9d8018503c0035c2201e1a0da078683641e1a089078 7 0x1600603300a01500603100e0300030b0009002003 ∧
    K [534,28,160,176,450] (0 :: 422 :: 491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 14 15 0x3514e624cd4986d081c5ca46605d84e601fd195a3afc4c5e9080603b0a48a57870f3208cc8899d110376a1d50570e794d48836cac4c184bce1ebf22bbe08c824f7605f459a8618b962374a1a76cc16ba9930007aeddc35c9b80595b6928c95369594211dfe29554c4c36210cd93c556768520568558a0a34ebb3f3f6e956ec91f51283603d1a137d2206f2980b196d63d2ce8c7fa7d98b8ad83f1399529974564e4662a79198e4a6a7ad5f6452b7c28a81bb15a322afd103624e3478f7baeccedbf3bc42 1 5 0x1a1250015c220039a08900e68368039a0d900e 3 0x140030b1001002003) ∧
  (K [268,16,28,160,176,450] (534 :: 422 :: 491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 27 28 0xe077a2ec1c8563d2c3fc5e33f1980d2b6664c4aac669bda966e4b78cc74c1492fa57a8736067422a1bfbfad545d44b4b6092502e4b594798bb49a87fa563038d4e2a007febaf1aa323e5d80016c9b9268d07962fb8108fac9c765f9c0ca3e79680bca0eecd74ffa70e25be55de4b99c7bc3a4de41c3ef8b577e38ee457bb7ea4cdcd5838c2b28f986a8a1837d10b787a4bc2a45d2658939caa183ce256211dacf804dff3799327b0981bfa5affee45ae784f9770af8b33cac45ea1172d83d834fc7b8575bd912558e510f906cdc8a802beca029a791b6871d54 0 6 0xac44c02970b1003e800000d0a7901b429e006e8a7701b 8 0xb500100b00b02f0020b40020320080b30080b200400200b ∧
    K [16,28,160,176,450] (268 :: 534 :: 422 :: 491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 24 25 0x1fdf586442c246dea0f79e357824b79deeccc7959beec0adbe14f328ea5e7ea4c0b09f684cc90104b97c58e87b1cbcb79f92e669451d878bab8d1824107e9790fe9dafae840ed1f8c1fc10aacc97405086ff6294db006c2aaa5e16162ff712815aa113bdfe28e305cbb40e4973a14ceec667070bb0328774447a451a660513272a4232271bce70f857fe2ae2aa0e6782efabba3e32cd5a8121d016ffdf377ba6181d965f0b4c9fba4e8b12bbdee9898d5cf5d1ee5a9e610d990955ae2aa1f64dd595faa62d74d4da84f538 0 3 0xe025001a8000004c000001 1 0xb6001 ∧
    K [28,160,176,450] (16 :: 534 :: 422 :: 491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 12 13 0x7dfc4487840173097f30f990f09d04a4c859e635940ff488e2c74bd74ca3d6562f9b6834539015093c4ef703763cee36c20c15102c908b9d964bb07715cc2d9b176736440fdc57b780936ee81c1a096ad47ad4398666714ac0a00aa9ed885d691e9242c789268f491396af2063a3ecd7a5b210a37f55524bc8c90eefc47cb5337b660b4f78b127cd09fd4f830de64a22 1 1 0x1304c001 2 0xb002002004 ∧
    K [160,176,450] (28 :: 422 :: 491 :: 441 :: 515 :: 306 :: 322 :: 329 :: 529 :: 22 :: 348 :: 174 :: 424 :: X0) 16 17 0x423dfdbc2619d0efccf2332c8d351a8856abbfd244864d1efd1f8d14fc06abbb69c62068611eacff84399b3c84cbb5a908c606b6e5d9301fb4ff1a4ea6d9fa318d16fba4c433487f1f5bb99e74955dded318ab8821b11ad21849b956a1784258a25ace878b0cc3e1aaf9a5312bce0f0ff6033f5b31c43653e04b9a9b529cfebb649a6900f6208e8b6fdc9cc86b0791b918583facc9d71c41fed6840c833d2f3c5df1f 0 1 0x1304c002 3 0xb004015001002007 ∧
    K [441,443,176,450] (160 :: 22 :: 348 :: 174 :: 424 :: X0) 7 8 0x39fa49d3071e5d4bdae3c7d405bc7bf71ffc7f1e23db71e5c3868544ba70ebc47f4e948924d1c39f21e57a90e1c3876e5c5177c5d397283898b024d3a68e3cb8f2e3c878fe1cd27283808c2e5c79f3e3f6d70f4f3bf1f6b3c0fefc7c0fe1c38f0404ba622bc7960e43d838288cb12430a0cb2143eb4ed46a71e5c617 5 13 0x1304c0010889800daa7a0076842401da1080076840c01da2250076889001da2230076888801da2210075088001ed21f007 1 0xb7003 ∧
    K [79,443,176,450] (441 :: 160 :: 22 :: 348 :: 174 :: 424 :: X0) 4 5 0x1af7f2ca37826b994064bb05139c3a63a7dbc005b07d8fe0d28996f19c9b1fb9b6f0224c8572e0b1842ace85f4cc66b6ac4e77f6413c0302667df109794a2997f5e798dd5f741b14ed10425eeb98d7b9e9d88ea4f490a00498946a918121ef0880007ee632784a00df48a6830a569 0 3 0xe0250019889c00470c4001 0 0 ∧
    K [0,266,443,176,450] (79 :: 441 :: 160 :: 22 :: 348 :: 174 :: 424 :: X0) 13 14 0x8d7c25488fd233083f4fc6703786fd7994880d613a356f0e437977f5fc99aadf7d2485d92cb3a6b356a8d41a41b160aa7f980a9e754afae4173f6a73109803d5586e27a53933b86d554c76740a043581b4373f453e3e482c126bb3e756986b9c83bc706f5b8497457c1d3075bd1ca4bc95ac1b15e32ab5b24e9ac515c6be7f71372214f1c7fcb3a2ccd616733cb8cfec69748fe4fa54cf42884273591dedb949057926dc4ed 0 6 0x3809400cea7d005a8000007a000001029f00376a7b00d 0 0 ∧
    K [266,443,176,450] (0 :: 79 :: 441 :: 160 :: 22 :: 348 :: 174 :: 424 :: X0) 4 5 0x3511f800b6ccf6b2a85a58d8d94e72874aa6502fed0a0d1ed891df4f5c50dfa374d7ae1d1bd2e715cedbf62469bfe264f36b78caaf6a6a5dae0b7b70d10617c5e2429b7b887492f9625f90b10adcd4a2dba60f04e3d06f0b595477352cf3840d728182e05eacd9e31cca736a498c66b9fda8ff09859 2 1 0x1304c001 2 0x340010b8001 ∧
    K [1,443,176,450] (266 :: 79 :: 441 :: 160 :: 22 :: 348 :: 174 :: 424 :: X0) 5 6 0x2b878377266cae64c15162eebff85634578492a07ca4726d96d960c2b7695dd3fd2d9d7058ae097a09f0dbef4ced20b2c15f7ba5052474b6fbd20841caefa32989b9724ad36164d4b3099f81946087f4eada0ef6b7c6c7a2f5ceb71382f8e286564e36c94a61983b982b17167d633cae105411e11e5 0 3 0x1304c001de9fc0141a7e005 1 0x34001 ∧
    K [252,443,176,450] (1 :: 266 :: 79 :: 441 :: 160 :: 22 :: 348 :: 174 :: 424 :: X0) 1 2 0x45f78e351ace2fbe6effbe3dc4690a3e548562f8ca94f427aed610f4676a4a51bd65a8425197e9f86e908d273a55f0bbefda5f9a85e53972b78cbbeec5f2fdfb28d2389463 1 10 0x3ea20005aa870016aa18004ea850016aa1000570b10016aa0c0079a820010aa040042a80001 1 0xb9001 ∧
    K [443,176,450] (252 :: 1 :: 266 :: 79 :: 441 :: 160 :: 22 :: 348 :: 174 :: 424 :: X0) 84 85 0x385b7b6ac60bd38b9eeea3be947025e48c5f2261b16160cf722a883f5991190ea12a8b99b979f2803074db7bb214b5a5603b9bc877ebf34eceefe9608cce9b6d2dc7631096eeff0e08b9c099da41b28c58f7cdaa2c7ec0498329ffbb1103859280b74758645d86d560ce47cffe1545a43dd5035e60fe926085a042670655fecede621f57d1b0ae541983c729e0743997bae0992079d8e2f39d3358f2b95a03417c9e24fbe30df762d4c6e5faac9a7452038ed2db62d1d49c9885bf75074700cafd34ac48f6ad3d894bccb5182b7d648697653353e06a2c8d12f6dc0e3540f1ce51f6514a629a7ed78e6a856e25769a60c5964fea57d6c65a888deb5b374 2 3 0x26227002380940264a89002 0 0 ∧
    K [19,176,450] (443 :: 160 :: 22 :: 348 :: 174 :: 424 :: X0) 9 10 0xb901f4f957cf8eb6eaf807113e65860421fbac08d4ff4354aad43b595bfa20fb00bd965dde311cf259eda23c2715b850713bc8a0bbc67e9f2d6d239eb57a4efa77a88b5fbe2ea2661edadf38fa0a2b315fcd6425cdf23f47603719f993cde2ec0252f1ed260336b1cb383a77e9d914e2f481ac8333fc62af58a14bc3d7fc0e9ee93e795d413473 1 4 0xac44c0253a8c0094ea2c0253a8a009 0 0) ∧
  (K [176,450] (19 :: 443 :: 160 :: 22 :: 348 :: 174 :: 424 :: X0) 84 85 0xe6bbc6154a3f33835a976c62754e22cf59b9793b9c1f8db361b752dfbedc77302d1d20b8b5e5b451a27d08933d7d7125fc4819e36cea707d8b940f2c8b55d17e206bfabe90ba1bacf6b6bb34b265e32d15a7f76a18af8f6dbf93d1f7f613849c2e98b93760445e330e6a015cd68ab3b0eeb95a50445e5724798e7c9c7991b8b93aa9a7c66a0ac54c50f917d8760012e27c7fdbba343d7ad9c3a86c8aade22c43c23648752ad299c7c8ab19ca4b265b424e710b29ec01fa54835e6a480dfde04e0afafe5d3f11da85abe36 0 1 0xc000002 4 0xbb01001403e0ba00200203d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem root0 : Claim [424, 176, 450] X0 :=
  (branch 12 (branch 318 (branch 442 (branch 430 (branch 360 (E g0.1.1)
 (branch 8 (E g0.1.2.1)
 (E g0.1.2.2.1)))
 (branch 156 (branch 446 (E g0.1.2.2.2.1)
 (E g0.1.2.2.2.2.1))
 (branch 164 (E g0.1.2.2.2.2.2.1)
 (branch 616 (E g0.1.2.2.2.2.2.2.1)
 (E g0.1.2.2.2.2.2.2.2.1)))))
 (branch 422 (branch 160 (branch 290 (E g0.1.2.2.2.2.2.2.2.2.1)
 (branch 168 (branch 440 (branch 282 (E g0.1.2.2.2.2.2.2.2.2.2.1)
 (branch 390 (E g0.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 247 (E g0.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 200 (E g0.2.1.1)
 (E g0.2.1.2.1)))))
 (E g0.2.1.2.2.1))
 (branch 600 (E g0.2.1.2.2.2.1)
 (E g0.2.1.2.2.2.2.1))))
 (branch 264 (branch 248 (E g0.2.1.2.2.2.2.2.1)
 (branch 290 (E g0.2.1.2.2.2.2.2.2.1)
 (branch 360 (branch 608 (E g0.2.1.2.2.2.2.2.2.2.1)
 (branch 242 (E g0.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.1.2.2.2.2.2.2.2.2.2.1)))
 (branch 260 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 440 (branch 507 (E g0.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.1.1))
 (E g0.2.2.1.2.1))))))
 (branch 714 (branch 26 (branch 368 (E g0.2.2.1.2.2.1)
 (branch 302 (branch 485 (E g0.2.2.1.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.1))
 (E g0.2.2.1.2.2.2.2.2.1)))
 (E g0.2.2.1.2.2.2.2.2.2.1))
 (branch 242 (branch 340 (branch 326 (branch 384 (E g0.2.2.1.2.2.2.2.2.2.2.1)
 (branch 24 (branch 0 (E g0.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 186 (E g0.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 436 (branch 0 (E g0.2.2.2.1.1)
 (E g0.2.2.2.1.2.1))
 (branch 700 (E g0.2.2.2.1.2.2.1)
 (branch 376 (E g0.2.2.2.1.2.2.2.1)
 (branch 0 (E g0.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.1)))))))
 (branch 0 (branch 16 (branch 581 (E g0.2.2.2.1.2.2.2.2.2.2.1)
 (branch 14 (E g0.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 360 (branch 298 (E g0.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 315 (E g0.2.2.2.2.1.1)
 (E g0.2.2.2.2.1.2.1)))
 (branch 178 (branch 168 (E g0.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.1))
 (E g0.2.2.2.2.1.2.2.2.2.1)))))))
 (branch 388 (branch 692 (E g0.2.2.2.2.1.2.2.2.2.2.1)
 (branch 170 (branch 0 (E g0.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 606 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))))
 (branch 444 (branch 276 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 274 (branch 606 (E g0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 268 (E g0.2.2.2.2.2.1.1)
 (branch 440 (E g0.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.1.2.2.1))))
 (branch 6 (E g0.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.1))))
 (branch 332 (branch 310 (branch 430 (branch 432 (branch 440 (branch 0 (E g0.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 264 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))
 (branch 298 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 208 (branch 438 (E g0.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.1.1))
 (branch 348 (branch 440 (E g0.2.2.2.2.2.2.1.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.1))
 (E g0.2.2.2.2.2.2.1.2.2.2.1)))))
 (branch 298 (branch 616 (E g0.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 360 (branch 464 (branch 26 (branch 208 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 440 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 252 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 282 (branch 276 (E g0.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 208 (E g0.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.1.2.1)))
 (branch 208 (E g0.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.1)))))
 (branch 208 (branch 616 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 616 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))))))
 (branch 458 (branch 392 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 0 (branch 440 (branch 2 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (E g0.2.2.2.2.2.2.2.2.1.1)))
 (branch 487 (E g0.2.2.2.2.2.2.2.2.1.2.1)
 (branch 159 (E g0.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.1)))))))))
 (branch 376 (branch 472 (branch 360 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1))
 (branch 172 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 426 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))))
 (branch 382 (branch 192 (branch 628 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (branch 628 (branch 422 (E g0.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 274 (E g0.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.1)))
 (branch 600 (branch 274 (branch 242 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 422 (branch 667 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 284 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 2 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)))))))
 (branch 614 (branch 274 (branch 368 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 398 (E g0.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.1)))
 (branch 6 (branch 673 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 600 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))
 (branch 262 (branch 499 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 22 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
 (branch 284 (branch 266 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 312 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 298 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 444 (branch 606 (branch 162 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.1))
 (branch 170 (branch 290 (branch 174 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1))
 (branch 0 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))))
 (branch 248 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 440 (branch 178 (branch 434 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 264 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 426 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 336 (E g0.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 22 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1))))))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))
 (branch 422 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)))))))))))
 (branch 6 (branch 509 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 421 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 10 (branch 160 (branch 1 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 719 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 426 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 0 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))))
 (branch 163 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
 (branch 435 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
 (branch 85 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 340 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 244 (branch 466 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 2 (branch 0 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
 (branch 298 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 18 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))))))))
 (branch 2 (branch 461 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 244 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 520 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 146 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 346 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 428 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))))

theorem root1 : Claim [176, 450] (424 :: X0) :=
  (branch 174 (branch 290 (branch 20 (branch 348 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (branch 255 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
 (branch 82 (E g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.1.1)))
 (branch 200 (E g1.1.2.1)
 (branch 573 (branch 146 (E g1.1.2.2.1)
 (branch 0 (branch 171 (E g1.1.2.2.2.1)
 (branch 390 (E g1.1.2.2.2.2.1)
 (branch 302 (E g1.1.2.2.2.2.2.1)
 (E g1.1.2.2.2.2.2.2.1))))
 (E g1.1.2.2.2.2.2.2.2.1)))
 (branch 432 (branch 68 (E g1.1.2.2.2.2.2.2.2.2.1)
 (E g1.1.2.2.2.2.2.2.2.2.2.1))
 (branch 529 (E g1.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 6 (branch 316 (E g1.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.1.1))
 (branch 255 (E g1.2.1.2.1)
 (E g1.2.1.2.2.1))))))))
 (branch 348 (branch 156 (branch 18 (branch 384 (E g1.2.1.2.2.2.1)
 (branch 276 (E g1.2.1.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.1)))
 (E g1.2.1.2.2.2.2.2.2.1))
 (branch 332 (branch 310 (branch 328 (branch 444 (E g1.2.1.2.2.2.2.2.2.2.1)
 (branch 346 (E g1.2.1.2.2.2.2.2.2.2.2.1)
 (branch 334 (branch 464 (E g1.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.1))
 (E g1.2.1.2.2.2.2.2.2.2.2.2.2.2))))
 (branch 200 (E g1.2.2.1.1)
 (branch 6 (branch 10 (E g1.2.2.1.2.1)
 (E g1.2.2.1.2.2.1))
 (E g1.2.2.1.2.2.2.1))))
 (branch 616 (E g1.2.2.1.2.2.2.2.1)
 (branch 390 (E g1.2.2.1.2.2.2.2.2.1)
 (branch 162 (E g1.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.1)))))
 (branch 242 (branch 274 (branch 252 (E g1.2.2.1.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 440 (branch 414 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 384 (E g1.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 24 (E g1.2.2.2.1.1)
 (E g1.2.2.2.1.2.1))))
 (branch 159 (E g1.2.2.2.1.2.2.1)
 (branch 302 (E g1.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.1)))))
 (branch 368 (branch 376 (E g1.2.2.2.1.2.2.2.2.2.1)
 (branch 178 (branch 276 (E g1.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.1.2.2.2.2.2.2.2.1))
 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.1)))
 (branch 398 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (branch 276 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 186 (E g1.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 362 (branch 244 (E g1.2.2.2.2.1.1)
 (E g1.2.2.2.2.1.2.1))
 (branch 430 (branch 392 (E g1.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.1))
 (branch 8 (branch 162 (E g1.2.2.2.2.1.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.1))
 (E g1.2.2.2.2.1.2.2.2.2.2.2.1)))))))))))
 (branch 22 (branch 432 (branch 501 (branch 509 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 446 (branch 382 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 24 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))
 (E g1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)))
 (branch 606 (E g1.2.2.2.2.2.1.1)
 (branch 12 (branch 165 (E g1.2.2.2.2.2.1.2.1)
 (branch 168 (branch 28 (E g1.2.2.2.2.2.1.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.1))
 (branch 248 (E g1.2.2.2.2.2.1.2.2.2.2.1)
 (branch 616 (branch 2 (E g1.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.1))
 (branch 276 (branch 318 (branch 48 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (branch 73 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
 (branch 20 (branch 310 (branch 4 (branch 186 (E g1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 162 (branch 250 (branch 472 (E g1.2.2.2.2.2.2.1.1)
 (branch 464 (E g1.2.2.2.2.2.2.1.2.1)
 (branch 264 (E g1.2.2.2.2.2.2.1.2.2.1)
 (branch 2 (E g1.2.2.2.2.2.2.1.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.1)))))
 (branch 2 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.1)))
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1))
 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))))))))
 (branch 414 (E g1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 358 (E g1.2.2.2.2.2.2.2.1.1)
 (branch 0 (E g1.2.2.2.2.2.2.2.1.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.1)))))))
 (branch 14 (branch 606 (E g1.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 388 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 264 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 2 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)))))
 (branch 154 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 248 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)))))
 (branch 160 (branch 529 (E g1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (branch 329 (E g1.2.2.2.2.2.2.2.2.1.1)
 (branch 322 (E g1.2.2.2.2.2.2.2.2.1.2.1)
 (branch 306 (E g1.2.2.2.2.2.2.2.2.1.2.2.1)
 (branch 515 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.1)
 (branch 441 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 491 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 422 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (branch 28 (branch 534 (branch 0 (branch 178 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
 (branch 157 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 268 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))))
 (E g1.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2))
 (branch 16 (branch 268 (E g1.2.2.2.2.2.2.2.2.2.1.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.1))
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.1)))
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.1))))))))))
 (branch 443 (branch 441 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1)
 (branch 79 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1)
 (branch 266 (branch 0 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1))
 (branch 1 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
 (branch 252 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1))))))
 (branch 19 (E g1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2)
 (E g1.2.2.2.2.2.2.2.2.2.2)))))))

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H1

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2_H1 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro N d b bd rev tri anti isl fit gr pat ex
  have h : Hyp d b := by
    refine ⟨bd, ?_, tri, anti, isl, fit, fun x => (gr x).trans (by decide +kernel)⟩
    intro x y hxy
    have h1 := rev x y hxy
    have h2 := bd x y hxy
    have h3 := bd y x hxy.symm
    omega
  obtain ⟨c, hc⟩ := conf h
  have a0 : ∀ v ∈ X0, ∀ x, c.ix x ≠ v := fun v hv => absurd hv List.not_mem_nil
  have key : N < LIM := by
    by_cases n0 : Oc c [450, 176, 424]
    · refine normP (Y := []) root0 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n0 a0 ?_
      intro y hy
      exact absurd hy List.not_mem_nil
    by_cases n1 : Oc c [450, 176]
    · refine normP (Y := [424]) root1 (by decide +kernel) (by decide +kernel) (by decide +kernel) c n1 a0 ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl
      · exact ⟨_, by decide +kernel, n0⟩
    exfalso
    obtain ⟨F, hF, o⟩ := oc_of h hc ex [[450, 176, 424], [450, 176]] (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact n0 o
    · exact n1 o
  rw [show LIM = 58 by decide +kernel] at key
  omega
