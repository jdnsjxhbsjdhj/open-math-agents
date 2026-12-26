import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch-and-bound + LP duality proof of grade-5 remaining orbits (H4) for n = 8.

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H4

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

/-! Rotation and reflection of a configuration -/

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

/-! From sign words to configurations -/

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



def iterRot {N : ℕ} : ℕ → Conf N → Conf N
  | 0, c => c
  | t + 1, c => iterRot t (rotC c)

lemma iterRot_ix {N : ℕ} : ∀ t (c : Conf N) (x : Fin N), (iterRot t c).ix x = bk t (c.ix x) := by
  intro t
  induction t with
  | zero => intro c x; rfl
  | succ t ih => intro c x; exact ih (rotC c) x

def act (e : Bool) (t v : ℕ) : ℕ := bk t (if e then sg v else v)

def inv (e : Bool) (t v : ℕ) : ℕ := if e then sg (rho t v) else rho t v

def actC {N : ℕ} (e : Bool) (t : ℕ) (c : Conf N) : Conf N :=
  iterRot t (if e then refC c else c)

lemma actC_ix {N : ℕ} (e : Bool) (t : ℕ) (c : Conf N) (x : Fin N) :
    (actC e t c).ix x = act e t (c.ix x) := by
  rw [actC, iterRot_ix, act]
  cases e <;> rfl

set_option maxRecDepth 20000 in
lemma rho1_29 : ∀ w < NW, rho 1 (rho 29 w) = w := by decide +kernel

lemma rho_bk : ∀ t v, v < NW → rho t (bk t v) = v := by
  intro t
  induction t with
  | zero => intro v hv; exact (rho_ok v hv).2.2.2.1
  | succ t ih =>
    intro v hv
    rw [bk, ← rho_succ, ih (rho 29 v) (rho_ok v hv).1, rho1_29 v hv]

lemma inv_act {e : Bool} {t v : ℕ} (hv : v < NW) : inv e t (act e t v) = v := by
  rw [inv, act]
  cases e with
  | false => exact rho_bk t v hv
  | true =>
    simp only [ite_true]
    rw [rho_bk t (sg v) (rho_ok v hv).2.2.2.2.1]
    exact (rho_ok v hv).2.2.2.2.2

lemma closed_rho {X : List ℕ} (hX : closed X = true) : ∀ t, ∀ u ∈ X, rho t u ∈ X ∧ u < NW := by
  rw [closed, List.all_eq_true] at hX
  have cl : ∀ u ∈ X, rho 1 u ∈ X ∧ sg u ∈ X ∧ u < NW := by
    intro u hu
    have := hX u hu
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    exact ⟨this.1.1, this.1.2, Nat.le_of_ble_eq_true this.2⟩
  intro t
  induction t with
  | zero =>
    intro u hu
    have hlt := (cl u hu).2.2
    rw [(rho_ok u hlt).2.2.2.1]
    exact ⟨hu, hlt⟩
  | succ t ih =>
    intro u hu
    obtain ⟨h1, hlt⟩ := ih u hu
    rw [← rho_succ]
    exact ⟨(cl _ h1).1, hlt⟩

lemma closed_inv {X : List ℕ} (hX : closed X = true) (e : Bool) (t : ℕ) {u : ℕ} (hu : u ∈ X) :
    inv e t u ∈ X := by
  obtain ⟨h1, _⟩ := closed_rho hX t u hu
  rw [inv]
  cases e with
  | false => exact h1
  | true =>
    rw [closed, List.all_eq_true] at hX
    have := hX _ h1
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    exact this.1.2

def okStep (F Xe : List ℕ) (e : Bool) (t : ℕ) : Bool :=
  F.all (fun f => F.any (fun f' => Nat.beq (act e t f') f)) &&
  Xe.all (fun v => Xe.contains (inv e t v))

def reachG (F Xe : List ℕ) (r : ℕ) (O : List ℕ) : Bool :=
  O.all (fun v => (List.range 30).any (fun t =>
    (Nat.beq (act false t v) r && okStep F Xe false t) ||
    (Nat.beq (act true t v) r && okStep F Xe true t)))

lemma normG {F Xe X0 O : List ℕ} {r : ℕ}
    (hX0 : closed X0 = true) (hR : reachG F Xe r O = true) (hC : Claim (r :: F) (Xe ++ X0))
    {N : ℕ} (c : Conf N)
    (hF : ∀ f ∈ F, ∃ x, c.ix x = f)
    (hX : ∀ v ∈ Xe ++ X0, ∀ x, c.ix x ≠ v)
    (hO : ∃ x, c.ix x ∈ O) : N < LIM := by
  obtain ⟨x0, hx0⟩ := hO
  rw [reachG, List.all_eq_true] at hR
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp (hR _ hx0)
  have step : ∀ (e : Bool), Nat.beq (act e t (c.ix x0)) r = true → okStep F Xe e t = true → N < LIM := by
    intro e hr hok
    rw [okStep, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hok
    refine hC N (actC e t c) ?_ ?_
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨x0, by rw [actC_ix]; exact Nat.eq_of_beq_eq_true hr⟩
      · obtain ⟨f', hf', heq⟩ := List.any_eq_true.mp (hok.1 f hf)
        obtain ⟨x, hx⟩ := hF f' hf'
        exact ⟨x, by rw [actC_ix, hx]; exact Nat.eq_of_beq_eq_true heq⟩
    · intro v hv x he
      rw [actC_ix] at he
      have hinv : inv e t v = c.ix x := by rw [← he, inv_act (c.ixlt x)]
      rcases List.mem_append.mp hv with hv | hv
      · have hmem : inv e t v ∈ Xe := List.contains_iff_mem.mp (hok.2 v hv)
        exact hX (inv e t v) (List.mem_append_left X0 hmem) x hinv.symm
      · have hmem : inv e t v ∈ X0 := closed_inv hX0 e t hv
        exact hX (inv e t v) (List.mem_append_right Xe hmem) x hinv.symm
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact step false h1 h2
  · exact step true h1 h2

lemma peelG {F Xe X0 O : List ℕ} {r : ℕ}
    (hX0 : closed X0 = true) (hR : reachG F Xe r O = true)
    (hHit : Claim (r :: F) (Xe ++ X0)) (hMiss : Claim F ((O ++ Xe) ++ X0)) :
    Claim F (Xe ++ X0) := by
  intro N c hF hX
  by_cases hO : ∃ x, c.ix x ∈ O
  · exact normG hX0 hR hHit c hF hX hO
  · refine hMiss N c hF ?_
    intro v hv x he
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact hO ⟨x, he ▸ hv⟩
      · exact hX v (List.mem_append_left X0 hv) x he
    · exact hX v (List.mem_append_right Xe hv) x he

def st0 : List (List ℕ) := [[0,1,30,60,90,120], [0,29,59,89,119,149], [0,30,59,89,119,120,179,209,359,419], [0,30,60,89,90,120,209,269,299], [0,30,89,90,119,120,209,299,329,419], [0,59,89,119,120,149,359,419,449], [1,2,31,61,91,121], [1,30,31,60,90,121,150,180,330,390], [1,30,60,90,120,121,330,390,420], [1,31,60,61,91,121,180,240,270], [1,31,60,90,91,121,180,270,300,390], [2,3,32,62,92,122], [2,31,32,61,91,122,151,181,331,391], [2,31,61,91,121,122,331,391,421], [2,32,61,62,92,122,181,241,271], [2,32,61,91,92,122,181,271,301,391], [3,4,33,63,93,123], [3,32,33,62,92,123,152,182,332,392], [3,32,62,92,122,123,332,392,422], [3,33,62,63,93,123,182,242,272], [3,33,62,92,93,123,182,272,302,392], [4,5,34,64,94,124], [4,33,34,63,93,124,153,183,333,393], [4,33,63,93,123,124,333,393,423], [4,34,63,64,94,124,183,243,273], [4,34,63,93,94,124,183,273,303,393], [5,6,35,65,95,125], [5,34,35,64,94,125,154,184,334,394], [5,34,64,94,124,125,334,394,424], [5,35,64,65,95,125,184,244,274], [5,35,64,94,95,125,184,274,304,394], [6,7,36,66,96,126], [6,35,36,65,95,126,155,185,335,395], [6,35,65,95,125,126,335,395,425], [6,36,65,66,96,126,185,245,275], [6,36,65,95,96,126,185,275,305,395], [7,8,37,67,97,127], [7,36,37,66,96,127,156,186,336,396], [7,36,66,96,126,127,336,396,426], [7,37,66,67,97,127,186,246,276], [7,37,66,96,97,127,186,276,306,396], [8,9,38,68,98,128], [8,37,38,67,97,128,157,187,337,397], [8,37,67,97,127,128,337,397,427], [8,38,67,68,98,128,187,247,277], [8,38,67,97,98,128,187,277,307,397], [9,10,39,69,99,129], [9,38,39,68,98,129,158,188,338,398], [9,38,68,98,128,129,338,398,428], [9,39,68,69,99,129,188,248,278], [9,39,68,98,99,129,188,278,308,398], [10,11,40,70,100,130], [10,39,40,69,99,130,159,189,339,399], [10,39,69,99,129,130,339,399,429], [10,40,69,70,100,130,189,249,279], [10,40,69,99,100,130,189,279,309,399], [11,12,41,71,101,131], [11,40,41,70,100,131,160,190,340,400], [11,40,70,100,130,131,340,400,430], [11,41,70,71,101,131,190,250,280], [11,41,70,100,101,131,190,280,310,400], [12,13,42,72,102,132], [12,41,42,71,101,132,161,191,341,401], [12,41,71,101,131,132,341,401,431], [12,42,71,72,102,132,191,251,281], [12,42,71,101,102,132,191,281,311,401], [13,14,43,73,103,133], [13,42,43,72,102,133,162,192,342,402], [13,42,72,102,132,133,342,402,432], [13,43,72,73,103,133,192,252,282], [13,43,72,102,103,133,192,282,312,402], [14,15,44,74,104,134], [14,43,44,73,103,134,163,193,343,403], [14,43,73,103,133,134,343,403,433], [14,44,73,74,104,134,193,253,283], [14,44,73,103,104,134,193,283,313,403], [15,16,45,75,105,135], [15,44,45,74,104,135,164,194,344,404], [15,44,74,104,134,135,344,404,434], [15,45,74,75,105,135,194,254,284], [15,45,74,104,105,135,194,284,314,404], [16,17,46,76,106,136], [16,45,46,75,105,136,165,195,345,405], [16,45,75,105,135,136,345,405,435], [16,46,75,76,106,136,195,255,285], [16,46,75,105,106,136,195,285,315,405], [17,18,47,77,107,137], [17,46,47,76,106,137,166,196,346,406], [17,46,76,106,136,137,346,406,436], [17,47,76,77,107,137,196,256,286], [17,47,76,106,107,137,196,286,316,406], [18,19,48,78,108,138], [18,47,48,77,107,138,167,197,347,407], [18,47,77,107,137,138,347,407,437], [18,48,77,78,108,138,197,257,287], [18,48,77,107,108,138,197,287,317,407], [19,20,49,79,109,139], [19,48,49,78,108,139,168,198,348,408], [19,48,78,108,138,139,348,408,438], [19,49,78,79,109,139,198,258,288]]
def st1 : List (List ℕ) := [[19,49,78,108,109,139,198,288,318,408], [20,21,50,80,110,140], [20,49,50,79,109,140,169,199,349,409], [20,49,79,109,139,140,349,409,439], [20,50,79,80,110,140,199,259,289], [20,50,79,109,110,140,199,289,319,409], [21,22,51,81,111,141], [21,50,51,80,110,141,170,200,350,410], [21,50,80,110,140,141,350,410,440], [21,51,80,81,111,141,200,260,290], [21,51,80,110,111,141,200,290,320,410], [22,23,52,82,112,142], [22,51,52,81,111,142,171,201,351,411], [22,51,81,111,141,142,351,411,441], [22,52,81,82,112,142,201,261,291], [22,52,81,111,112,142,201,291,321,411], [23,24,53,83,113,143], [23,52,53,82,112,143,172,202,352,412], [23,52,82,112,142,143,352,412,442], [23,53,82,83,113,143,202,262,292], [23,53,82,112,113,143,202,292,322,412], [24,25,54,84,114,144], [24,53,54,83,113,144,173,203,353,413], [24,53,83,113,143,144,353,413,443], [24,54,83,84,114,144,203,263,293], [24,54,83,113,114,144,203,293,323,413], [25,26,55,85,115,145], [25,54,55,84,114,145,174,204,354,414], [25,54,84,114,144,145,354,414,444], [25,55,84,85,115,145,204,264,294], [25,55,84,114,115,145,204,294,324,414], [26,27,56,86,116,146], [26,55,56,85,115,146,175,205,355,415], [26,55,85,115,145,146,355,415,445], [26,56,85,86,116,146,205,265,295], [26,56,85,115,116,146,205,295,325,415], [27,28,57,87,117,147], [27,56,57,86,116,147,176,206,356,416], [27,56,86,116,146,147,356,416,446], [27,57,86,87,117,147,206,266,296], [27,57,86,116,117,147,206,296,326,416], [28,29,58,88,118,148], [28,57,58,87,117,148,177,207,357,417], [28,57,87,117,147,148,357,417,447], [28,58,87,88,118,148,207,267,297], [28,58,87,117,118,148,207,297,327,417], [29,58,59,88,118,149,178,208,358,418], [29,58,88,118,148,149,358,418,448], [29,59,88,89,119,149,208,268,298], [29,59,88,118,119,149,208,298,328,418], [30,60,90,120,209,269,299,330,390,420], [30,60,90,150,180,209,269,299,330,390], [30,90,120,209,299,329,330,390,419,420], [30,90,150,209,299,329,330,390], [30,120,179,209,330,359,419,420], [30,150,179,209,323,330], [31,61,91,121,180,240,270,331,391,421], [31,61,91,151,180,181,240,270,331,391], [31,91,121,180,270,300,331,390,391,421], [31,91,151,180,270,300,331,391], [31,121,150,180,330,331,390,421], [31,150,151,180,324,331], [32,62,92,122,181,241,271,332,392,422], [32,62,92,152,181,182,241,271,332,392], [32,92,152,181,271,301,332,392], [32,151,152,181,325,332], [33,63,93,123,182,242,272,333,393,423], [33,63,93,153,182,183,242,272,333,393], [33,93,123,182,272,302,333,392,393,423], [33,93,153,182,272,302,333,393], [33,123,152,182,332,333,392,423], [33,152,153,182,326,333], [34,64,94,124,183,243,273,334,394,424], [34,64,94,154,183,184,243,273,334,394], [34,94,124,183,273,303,334,393,394,424], [34,94,154,183,273,303,334,394], [34,124,153,183,333,334,393,424], [34,153,154,183,327,334], [35,65,95,125,184,244,274,335,395,425], [35,65,95,155,184,185,244,274,335,395], [35,95,125,184,274,304,335,394,395,425], [35,95,155,184,274,304,335,395], [35,125,154,184,334,335,394,425], [35,154,155,184,328,335], [36,66,96,126,185,245,275,336,396,426], [36,66,96,156,185,186,245,275,336,396], [36,96,126,185,275,305,336,395,396,426], [36,96,156,185,275,305,336,396], [36,126,155,185,335,336,395,426], [36,155,156,185,329,336], [37,67,97,127,186,246,276,337,397,427], [37,67,97,157,186,187,246,276,337,397], [37,97,127,186,276,306,337,396,397,427], [37,127,156,186,336,337,396,427], [37,156,157,186,300,337], [38,68,98,128,187,247,277,338,398,428], [38,68,98,158,187,188,247,277,338,398], [38,98,128,187,277,307,338,397,398,428], [38,98,158,187,277,307,338,398], [38,157,158,187,301,338]]
def st2 : List (List ℕ) := [[39,69,99,129,188,248,278,339,399,429], [39,69,99,159,188,189,248,278,339,399], [39,99,129,188,278,308,339,398,399,429], [39,99,159,188,278,308,339,399], [39,129,158,188,338,339,398,429], [39,158,159,188,302,339], [40,70,100,130,189,249,279,340,400,430], [40,70,100,160,189,190,249,279,340,400], [40,100,130,189,279,309,340,399,400,430], [40,100,160,189,279,309,340,400], [40,130,159,189,339,340,399,430], [40,159,160,189,303,340], [41,71,101,131,190,250,280,341,401,431], [41,71,101,161,190,191,250,280,341,401], [41,101,131,190,280,310,341,400,401,431], [41,101,161,190,280,310,341,401], [41,131,160,190,340,341,400,431], [41,160,161,190,304,341], [42,72,102,132,191,251,281,342,402,432], [42,72,102,162,191,192,251,281,342,402], [42,102,132,191,281,311,342,401,402,432], [42,102,162,191,281,311,342,402], [42,132,161,191,341,342,401,432], [42,161,162,191,305,342], [43,73,103,133,192,252,282,343,403,433], [43,73,103,163,192,193,252,282,343,403], [43,103,133,192,282,312,343,402,403,433], [43,103,163,192,282,312,343,403], [43,133,162,192,342,343,402,433], [43,162,163,192,306,343], [44,74,104,134,193,253,283,344,404,434], [44,74,104,164,193,194,253,283,344,404], [44,104,134,193,283,313,344,403,404,434], [44,104,164,193,283,313,344,404], [44,134,163,193,343,344,403,434], [44,163,164,193,307,344], [45,75,105,135,194,254,284,345,405,435], [45,75,105,165,194,195,254,284,345,405], [45,105,135,194,284,314,345,404,405,435], [45,105,165,194,284,314,345,405], [45,135,164,194,344,345,404,435], [45,164,165,194,308,345], [46,76,106,136,195,255,285,346,406,436], [46,76,106,166,195,196,255,285,346,406], [46,106,136,195,285,315,346,405,406,436], [46,106,166,195,285,315,346,406], [46,136,165,195,345,346,405,436], [46,165,166,195,309,346], [47,77,107,137,196,256,286,347,407,437], [47,77,107,167,196,197,256,286,347,407], [47,107,137,196,286,316,347,406,407,437], [47,107,167,196,286,316,347,407], [47,137,166,196,346,347,406,437], [47,166,167,196,310,347], [48,78,108,138,197,257,287,348,408,438], [48,78,108,168,197,198,257,287,348,408], [48,108,138,197,287,317,348,407,408,438], [48,108,168,197,287,317,348,408], [48,138,167,197,347,348,407,438], [48,167,168,197,311,348], [49,79,109,139,198,258,288,349,409,439], [49,79,109,169,198,199,258,288,349,409], [49,109,139,198,288,318,349,408,409,439], [49,109,169,198,288,318,349,409], [49,139,168,198,348,349,408,439], [49,168,169,198,312,349], [50,80,110,140,199,259,289,350,410,440], [50,80,110,170,199,200,259,289,350,410], [50,110,140,199,289,319,350,409,410,440], [50,140,169,199,349,350,409,440], [50,169,170,199,313,350], [51,81,111,141,200,260,290,351,411,441], [51,81,111,171,200,201,260,290,351,411], [51,111,141,200,290,320,351,410,411,441], [51,111,171,200,290,320,351,411], [51,141,170,200,350,351,410,441], [51,170,171,200,314,351], [52,82,112,142,201,261,291,352,412,442], [52,82,112,172,201,202,261,291,352,412], [52,112,142,201,291,321,352,411,412,442], [52,112,172,201,291,321,352,412], [52,142,171,201,351,352,411,442], [52,171,172,201,315,352], [53,83,113,143,202,262,292,353,413,443], [53,83,113,173,202,203,262,292,353,413], [53,113,143,202,292,322,353,412,413,443], [53,113,173,202,292,322,353,413], [53,143,172,202,352,353,412,443], [53,172,173,202,316,353], [54,84,114,144,203,263,293,354,414,444], [54,84,114,174,203,204,263,293,354,414], [54,114,144,203,293,323,354,413,414,444], [54,114,174,203,293,323,354,414], [54,144,173,203,353,354,413,444], [54,173,174,203,317,354], [55,85,115,145,204,264,294,355,415,445], [55,115,145,204,294,324,355,414,415,445], [55,115,175,204,294,324,355,415], [55,145,174,204,354,355,414,445], [55,174,175,204,318,355]]
def st3 : List (List ℕ) := [[56,86,116,146,205,265,295,356,416,446], [56,86,116,176,205,206,265,295,356,416], [56,116,146,205,295,325,356,415,416,446], [56,116,176,205,295,325,356,416], [56,146,175,205,355,356,415,446], [56,175,176,205,319,356], [57,87,117,147,206,266,296,357,417,447], [57,87,117,177,206,207,266,296,357,417], [57,117,147,206,296,326,357,416,417,447], [57,117,177,206,296,326,357,417], [57,147,176,206,356,357,416,447], [57,176,177,206,320,357], [58,88,118,148,207,267,297,358,418,448], [58,88,118,178,207,208,267,297,358,418], [58,118,148,207,297,327,358,417,418,448], [58,118,178,207,297,327,358,418], [58,148,177,207,357,358,417,448], [58,177,178,207,321,358], [59,89,119,149,208,268,298,359,419,449], [59,89,119,179,208,209,268,298,359,419], [59,119,149,208,298,328,359,418,419,449], [59,119,179,208,298,328,359,419], [59,149,178,208,358,359,418,449], [59,178,179,208,322,359], [60,90,180,269,270,299,300,390], [60,180,240,269,270,439], [61,91,181,240,270,271,301,391], [61,181,240,241,271,440], [62,92,182,241,271,272,302,392], [62,182,241,242,272,441], [63,93,183,242,272,273,303,393], [63,183,242,243,273,442], [64,94,184,243,273,274,304,394], [64,184,243,244,274,443], [65,95,185,244,274,275,305,395], [65,185,244,245,275,444], [66,96,186,245,275,276,306,396], [66,186,245,246,276,445], [67,97,187,246,276,277,307,397], [67,187,246,247,277,446], [68,98,188,247,277,278,308,398], [68,188,247,248,278,447], [69,99,189,248,278,279,309,399], [69,189,248,249,279,448], [70,100,190,249,279,280,310,400], [70,190,249,250,280,449], [71,101,191,250,280,281,311,401], [71,191,250,251,281,420], [72,102,192,251,281,282,312,402], [72,192,251,252,282,421], [73,103,193,252,282,283,313,403], [73,193,252,253,283,422], [74,104,194,253,283,284,314,404], [74,194,253,254,284,423], [75,105,195,254,284,285,315,405], [75,195,254,255,285,424], [76,106,196,255,285,286,316,406], [76,196,255,256,286,425], [77,107,197,256,286,287,317,407], [77,197,256,257,287,426], [78,108,198,257,287,288,318,408], [78,198,257,258,288,427], [79,109,199,258,288,289,319,409], [79,199,258,259,289,428], [80,200,259,260,290,429], [81,111,201,260,290,291,321,411], [81,201,260,261,291,430], [82,112,202,261,291,292,322,412], [82,202,261,262,292,431], [83,113,203,262,292,293,323,413], [83,203,262,263,293,432], [84,114,204,263,293,294,324,414], [84,204,263,264,294,433], [85,115,205,264,294,295,325,415], [85,205,264,265,295,434], [86,116,206,265,295,296,326,416], [86,206,265,266,296,435], [87,117,207,266,296,297,327,417], [87,207,266,267,297,436], [88,118,208,267,297,298,328,418], [88,208,267,268,298,437], [89,119,209,268,298,299,329,419], [89,209,268,269,299,438], [90,156,299,300,329,390], [91,157,270,300,301,391], [92,158,271,301,302,392], [93,159,272,302,303,393], [94,160,273,303,304,394], [95,161,274,304,305,395], [96,162,275,305,306,396], [97,163,276,306,307,397], [98,164,277,307,308,398], [99,165,278,308,309,399], [100,166,279,309,310,400], [101,167,280,310,311,401], [102,168,281,311,312,402], [103,169,282,312,313,403], [104,170,283,313,314,404], [105,171,284,314,315,405], [106,172,285,315,316,406]]
def st4 : List (List ℕ) := [[107,173,286,316,317,407], [108,174,287,317,318,408], [109,175,288,318,319,409], [110,176,289,319,320,410], [111,177,290,320,321,411], [112,178,291,321,322,412], [113,179,292,322,323,413], [114,150,293,323,324,414], [115,151,294,324,325,415], [116,152,295,325,326,416], [117,153,296,326,327,417], [118,154,297,327,328,418], [119,155,298,328,329,419], [120,250,359,419,420,449], [121,251,330,390,420,421], [122,252,331,391,421,422], [123,253,332,392,422,423], [124,254,333,393,423,424], [125,255,334,394,424,425], [126,256,335,395,425,426], [127,257,336,396,426,427], [128,258,337,397,427,428], [129,259,338,398,428,429], [130,260,339,399,429,430], [131,261,340,400,430,431], [132,262,341,401,431,432], [133,263,342,402,432,433], [134,264,343,403,433,434], [135,265,344,404,434,435], [136,266,345,405,435,436], [137,267,346,406,436,437], [138,268,347,407,437,438], [139,269,348,408,438,439], [140,240,349,409,439,440], [141,241,350,410,440,441], [142,242,351,411,441,442], [143,243,352,412,442,443], [144,244,353,413,443,444], [145,245,354,414,444,445], [146,246,355,415,445,446], [147,247,356,416,446,447], [148,248,357,417,447,448], [149,249,358,418,448,449], [150,180,324,755], [150,180,330,390,755], [150,293,323,330], [150,324,414,755], [151,181,325,750], [151,181,331,391,750], [151,325,415,750], [152,182,326,751], [152,182,332,392,751], [152,326,416,751], [153,183,327,752], [153,183,333,393,752], [153,296,326,333], [153,327,417,752], [154,184,328,753], [154,184,334,394,753], [154,297,327,334], [154,328,418,753], [155,185,329,754], [155,185,335,395,754], [155,298,328,335], [155,329,419,754], [156,186,300,755], [156,300,390,755], [157,187,301,750], [157,187,337,397,750], [157,270,300,337], [157,301,391,750], [158,188,302,751], [158,302,392,751], [159,189,303,752], [159,189,339,399,752], [159,272,302,339], [159,303,393,752], [160,190,304,753], [160,190,340,400,753], [160,304,394,753], [161,191,305,754], [161,191,341,401,754], [161,274,304,341], [161,305,395,754], [162,192,306,755], [162,275,305,342], [162,306,396,755], [163,193,307,750], [163,193,343,403,750], [163,307,397,750], [164,194,308,751], [164,194,344,404,751], [164,308,398,751], [165,195,309,752], [165,195,345,405,752], [165,278,308,345], [165,309,399,752], [166,196,310,753], [166,196,346,406,753], [166,310,400,753]]
def st5 : List (List ℕ) := [[167,197,311,754], [167,197,347,407,754], [167,280,310,347], [167,311,401,754], [168,198,312,755], [168,281,311,348], [168,312,402,755], [169,199,313,750], [169,199,349,409,750], [169,313,403,750], [170,200,314,751], [170,314,404,751], [171,201,315,752], [171,201,351,411,752], [171,284,314,351], [171,315,405,752], [172,202,316,753], [172,202,352,412,753], [172,285,315,352], [172,316,406,753], [173,203,317,754], [173,203,353,413,754], [173,286,316,353], [173,317,407,754], [174,204,318,755], [174,287,317,354], [174,318,408,755], [175,205,319,750], [175,205,355,415,750], [175,288,318,355], [175,319,409,750], [176,206,320,751], [176,320,410,751], [177,207,321,752], [177,207,357,417,752], [177,290,320,357], [177,321,411,752], [178,208,322,753], [178,208,358,418,753], [178,291,321,358], [178,322,412,753], [179,209,323,754], [179,209,359,419,754], [179,292,322,359], [179,323,413,754], [180,240,270,349,409,439], [181,241,271,350,410,440], [181,271,301,391,750], [182,242,272,351,411,441], [182,272,302,392,751], [183,243,273,352,412,442], [183,273,303,393,752], [184,244,274,353,413,443], [184,274,304,394,753], [185,245,275,354,414,444], [185,275,305,395,754], [186,246,276,355,415,445], [187,247,277,356,416,446], [187,277,307,397,750], [188,248,278,357,417,447], [188,278,308,398,751], [189,249,279,358,418,448], [189,279,309,399,752], [190,250,280,359,419,449], [190,280,310,400,753], [191,251,281,330,390,420], [191,281,311,401,754], [193,253,283,332,392,422], [193,283,313,403,750], [194,254,284,333,393,423], [195,255,285,334,394,424], [195,285,315,405,752], [196,256,286,335,395,425], [196,286,316,406,753], [197,257,287,336,396,426], [197,287,317,407,754], [199,259,289,338,398,428], [199,289,319,409,750], [200,260,290,339,399,429], [201,261,291,340,400,430], [201,291,321,411,752], [202,262,292,341,401,431], [202,292,322,412,753], [203,263,293,342,402,432], [203,293,323,413,754], [205,265,295,344,404,434], [205,295,325,415,750], [206,266,296,345,405,435], [206,296,326,416,751], [207,267,297,346,406,436], [207,297,327,417,752], [208,268,298,347,407,437], [208,298,328,418,753], [209,269,299,348,408,438], [209,299,329,419,754], [750,751], [750,755], [751,752], [752,753]]
def st : List (List ℕ) := st0 ++ (st1 ++ (st2 ++ (st3 ++ (st4 ++ (st5)))))
set_option maxRecDepth 20000 in
lemma st0_ok : st0.all cliqueOk = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma st1_ok : st1.all cliqueOk = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma st2_ok : st2.all cliqueOk = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma st3_ok : st3.all cliqueOk = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma st4_ok : st4.all cliqueOk = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma st5_ok : st5.all cliqueOk = true := by decide +kernel
lemma st_ok : ∀ r ∈ st, cliqueOk r = true := by
  intro r h
  simp only [st, List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact List.all_eq_true.mp st0_ok r h
  · exact List.all_eq_true.mp st1_ok r h
  · exact List.all_eq_true.mp st2_ok r h
  · exact List.all_eq_true.mp st3_ok r h
  · exact List.all_eq_true.mp st4_ok r h
  · exact List.all_eq_true.mp st5_ok r h
def co0 : List (List (List ℕ) × ℕ) := [([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,128],[18,77,138,377],[47,107,137,196,286,376],[158,338,457,487,637,667],[200,260,290,429,529,589]],0x520540534564634624614514431), ([[0,30,89,90,120,209,299,389],[4,33,63,93,124,333,363,393],[6,126],[22,142],[34,183,334,633],[172,285,315,352,471,501,555,584,614,615,651,681,693,723,735],[194,224,314,464,470,488,494,500,553,583,613,644,650,668,674,680,751],[241,350,440,691],[254,284,423,523,524,554,632,662,704,722,734]],0x650530360650580870740764640674847714724732342683452412840450645684786845864543514), ([[0],[9,39,68,98,99,129,188,218,278,308,368,398],[14,43,73,103],[69,248,369,698],[164,277,307,344,463,493,547,576,606,607,643,673,715],[176,236,356,416,475,517,559,565,655,697,727,745],[230,320,476,500,506,619,656,674,680,686,751]],0x650630613341401420450530350543452651560564), ([[0,30,89,90,120,209,299,389],[14,43,73,103],[158,338,457,487,541,601,637,649,667,709,721,739],[170,200,230,469,529,553,559,613,650,668,680,751],[172,232,471,477,501,561,567,615,682,735,753],[196,226,286,316,525,555,585],[255,285,424,584]],0x621652251542462532502651641560540652632561654), ([[150,330,479,509,563,623,641,659,689,701,731],[263,293,342,432,592,713],[275,305,461,491,545,574,604,653,671,725,743]],0x210), ([[0,89,120,389],[150,180,210,330,360,390,479,521,539,551,563,569,611,623,630,659,678,701,719,731,749,755],[240,349,439,690],[241,350,380,410,440,511,571,691],[252,282,331,421,581,702,732],[324,450,480,660]],0x310321352513150140351421452251542), ([[0,30,89,90,120,209,299,389],[36,155,156,185,215,329,455,485,628,665],[60,180,269,270,360,599,719],[77,107,256,286,377,407,706,736],[178,208,238,322,478,508,621,658,688],[197,257,287,336,426,526,586,635,707,737],[348,408,438,539,569,598,647,749]],0x432462634423362352302412463453251653513561625), ([[0,89,120,389],[31,121,150,180,210,330,360,390],[50,140,350,440],[151,324,331,450,480,623,630,660],[158,301,338,457,487,600,637,667],[240,690]],0x321201251541431524130), ([[0,30,89,90,120,209,299],[119,239,268,298,329,389,419,538,568,628,718,748],[156,455,569,629],[174,234,473,563,755],[198,228,288,318,468,474,492,498,504,527,557,558,587,617,636,648,654,666,672,678,684,726,738],[269,438,598]],0x431421201250451534523), ([[30,179,209,239,330,659],[173],[203,233,293,323,383,413,509,514,544,562,574,592,604,622,641,653,671,683,689,743,754],[262,292,341,401,431,532,591,640,712,742],[454,460,466,472,478,484,490,496,502,508,550,556,568,634,646,652,658,664,670,676,682,688,724,730,736,748,753]],0x432412402210312410), ([[240],[288],[350],[428]],0x321201), ([[0,30,90,120],[2,31,61,91],[14,73,134,373],[34,94,154,214,334,394,543,633],[142,381,442],[152,451],[183,213,273,303,453,459,483,489,507,512,542,572,602,639,651,663,669,681,687,723,741,752],[338,428,528,588,600,637,667,708]],0x730723762756320240753642452625352542543514421632342462563645634), ([[0,30,89,90,120,209,299,389],[2,32,92,122],[18,48,108,138,197,287],[37,127,156,186,216,336,337,366,396,427,527,587,629,636,666,707],[77,107,256,286,377,407,706],[155,215,335,395,454,460,466,484,490,526,544,550,556,568,628,634,646,664,665,724,736,748,754],[172,232,412,453,471,477,501,507,513,543,555,561,567,615,651,681,682,735,741,753],[183,243,273,352,442,512,572,633,693,723],[257,426,586],[540,552,600,667,720,750]],0x975937753785837743714761945984413491954904461481421231674764624381935983543845524843342483), ([[0,89],[38,128,187,217,338,367,397,428,528,588,637,667],[150,210,234,324,414,455,479,480,509,515,545,563,569,623,660,684,743,755],[162,222,342,402,533,605,672,713],[185,215,365,395,514,526,544,556,586,616,635,665,683,694,724,754],[256,706],[258,337,427,708]],0x320340460260650615635632634613341461451501453), ([[0,89],[6,65,126,365],[158,212,218,302,488,541,601,662,668,751],[187,217,277,307,457,463,481,487,493,516,546,547,606,637,643,655,661,667,673,685,727,745,750],[188,278,517,577],[192,252,282,462,522,552,642,702,732],[247,446,576]],0x641431321241451504530360361534563543463423362642), ([[150,210,330,390,479,521,623,659,701],[156,216,569,629,755],[168,228,611],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750],[455,461,467,473,485,491,497,503,509,545,551,557,563,635,641,647,653,665,671,677,683,689,725,731,737,743,749,754]],0x430423413), ([[30,179,209,239,330,622,689],[161,221,341,401,532,604,640,671,712,730],[173,233,616],[203,293,323,473,479,497,503,509,562,563,592,641,653,659,677,683,731,743],[454,460,466,472,478,484,490,496,502,508,544,550,556,568,634,646,652,658,664,670,676,682,688,724,736,742,748,753,754]],0x432413403320), ([[30,60,90,120,209,269,299,360,389,390,420,580,719,749],[81,111,260,290,381,411,710,740],[150,330,479,623,659,701],[166,226,465,555],[168,467,551,611],[201,231,291,321,507,530,560,590,620,639,651,669,681,687,741,752],[263,293,342,402,432,533,563,592,641,713,731,743],[450,456,462,468,474,480,486,492,498,504,540,546,552,558,564,630,636,642,648,654,660,666,672,678,684,720,726,732,738,744,750,755]],0x754735713721261651645605520524703320532302360643763724762702640620746624260), ([[0,30,89,119,120,209,239,389,419],[8,67],[12,42,71,132,191,371],[18,47,77,107,347,407],[48,138,197,348,377,438,598,647],[49,109,198,228,288,318,349,409,504,648,678,738],[128,258,337,367,397,427,428,528,588,708],[150,210,234,324,480,563,569,623,660,684,755],[169,229,468,552,558,612,679,750],[174,354,414,473,479,503,509,653,683,743],[241,271,350,440,570,649,691,721],[253,283,332,392,422,523,553,582,631,703,733]],0x8428148212414a2a646044808348036808908606505a0a101606505a0590540461654826652695625a565a2a959859a8a19a848a0615534582a828b2ba2a828a24818b1a81430a898948924319589788a7ba1b8ab58a58), ([[0,30,89,120,209,389],[39,69,99,188,248,278,339,369,638,698],[138,377,407,438,538,598],[154,214,453,543,567,627,664,753],[176,206,236,475,535,559,565,619,656,674,686,751],[189,219,399,518,530,548,560,590,620,639,669,687,728,752],[290,320,506,589,740]],0x432312251241452502510160560640650453530563513564514645), ([[30,60,90,209,269,299,330,360,390,659,719],[62,92,241,271,362,392,691,721],[150,210,479,521,551,563,569,623,660,701,731,749,755],[159,219,339,399,458,530,548,602,638,669,710,728],[167,197,221,227,311,466,467,497,526,550,556,610,647,677],[171,351,411,470,512,542,554,614,650,681,692,722,740],[177,231,237,321,476,507,560,566,620,687,752],[185,215,275,305,491,514,544,574,604,635,653,665,683,725,754],[203,233,293,323,509,532,562,592,622,641,671,689,743],[249,279,358,418,448,519,549,578,657,699,729,747],[252,282,331,421,581,630,702,732],[347,437,597,646]],0xb64b54b65b266525929656a26725245a25725325025b24b2ba2b929829a2ab9b2ab02b3aa53a15561a218727a2a02), ([[0,30,89,90,120,209,299,389],[4,34,63,94,124,183,273,363],[8,67,128,367],[31,61,91,180,240,270,331,361,391,630,690,720],[48,138,167,197,227,347,348,377,407,438,538,598,610,647,677,718],[159,219,339,399,458,464,470,488,494,530,542,548,554,560,602,638,668,669,722,728,752],[184,214,274,304,513,543,573,603,652,664,670,682,724,753],[200,260,290,650,710,740],[256,286,335,425,585,706,736],[450,540,564,750],[454,460,466,484,490,544,550,556,568,634,646,748,754]],0x9549159149614216313818434536535735839844524828548258a55a16a5a255929a55a4a75a878738278928123912919819689a6a79937893918a27a17752a92a89938908a678178a1a618404a18648a6a64), ([[0,30,89,90,120,209,299,389],[4,63],[14,134,373],[73,103,193,223,252,282,283,313,403,522,552,582,612,702,732],[168,348,467,497,551,611,647,659,677,719,731,749],[243,273,352,442,572,651,693,723],[245,275,354,444,574,653,695,725],[247,277,356,446,576,655,697,727],[257,287,336,426,586,635,707,737],[263,293,342,432,592,641,713,743],[296,326,482,595,625,644,662,746],[481,661,685,750]],0xb52b35513361623b626126012011606b0b16b71b51230690721251b866836913b05b2b05b809868368b3b788979a7a29937923840927ba5623a32732ab9a73b7a7b3), ([[0,89,120,389],[33,63,93,182,242,272,333,363,393,632,692,722],[55,85,115,204,264,294],[166,226,346,406,465,537,549,555,567,609,645,676,717,735,747,753],[183,213,512,542,633,663,681,752],[190,250,280,359,370,449,519,579,591,658,699,700,730],[192,222,282,312,372,402],[200,230,290,320,506,529,559,589,619,638,650,668,680,686,740,751],[202,232,292,322,508,531,561,621,640,652,670,682,688,742],[243,273,352,412,442,513,543,572,651,693,723,741]],0x963653645504503580840460614691986946846624472432514604836603340794843814891941413), ([[0,30,89,120,209,389],[156,216,300,486,629,666],[168,228,348,408,467,539,551,557,569,611,647,678,719,737,749,755],[194,254,284,333,423,523,583,632,644,662,704,734],[196,226,286,316,502,525,555,585,615,634,646,664,676,682,736,753],[198,258,288,337,427,527,587,636,648,708,738],[263,293,342,402,432,533,563,592,641,713,731,743],[497,671,677,754],[516,546,558,618,685,696,726,750]],0x873713381803310381371763743701180840874871867847827852764724), ([[0,89,120,389],[38,128,187,338,367,428,588,637],[166,226,346,406,465,471,495,501,537,549,555,561,645,675,676,717,729,735,747,753],[172,232,352,412,513,543,615,651,693,723,741],[178,238,358,418,477,519,567,621,657,688,699],[180,240,270,349,439,539,599,630,648,678,690,720],[184,214,274,304,490,573,603,634,652,664,670,682,724],[227,317,407,503,538,556,568,616,677,683,736,754],[246,276,355,445,575,654,696,726],[280,310,496,579,609,658,730],[282,312,581,611]],0x8727427848a7a97a29a52a39a23a122518248525a2a42a32241792732532a02230390392963943), ([[0,30,89,120],[8,128],[18,47,77,107,347,407],[44,104,164,193,224,283,344,404,463,643,733],[48,138,197,348,377,438,598,647],[174,228,318,473,557,617],[194,284,314,523,553,583,613],[202,232,292,322,382,412,531,561,591,621,711,741],[209,239,389,419,520,538,550,568,580,610,659,677,689,718,748,754],[264,294,343,433,593,642,714,744],[276,306,492,575,605],[450,456,462,468,474,480,486,498,504,540,546,552,558,564,630,636,648,654,660,666,672,678,684,720,726,732,738,750,755]],0x5434034101303717637967535035a03a0a204a3a42a74ab7b979a79b77b5b87361a93ba7a87ab8b48a24b989489a4a14451521241741a673606106a1a96936a91420421ba9824), ([[0,89,120,389],[39,99,188,218,278,308,339,399,494,728],[42,132,342,432],[158,338,368,398,529,589,638,709],[212,302,488,541,601,662,668,751],[260,429,710],[334,394,465,489,525,555,633,645,663,705,723,735]],0x521532362603610120241310251231342452502510653431), ([[0,30,60,89,90,120,269,299,389],[21,51,141],[40,70,100,189,190,249,279,370,519,549,639,699,729],[160,220,340,400,459,531,543,561,603,670,711,741,753],[187,247,277,367,446,516,576,696],[209,239,329],[262,292,341,401,431,532,562,591,640,712,730,742],[303,489,602,669]],0x310340413361601630370720230360320453573523503250473371650673623), ([[0,30,59,89,119,120,179,209,239,359,389,419],[8,67,128,367],[158,338,457,541,637,709,739],[184,214,274,304,490,513,543,573,603,652,664,682,724,753],[202,262,292,341,431,531,591,640,670,712,742],[256,286,335,425,585,634,706,736],[257,336,396,426,527,707],[268,298,347,437,597,646,718,748],[272,302,458,488,542,571,601,650,668,722],[280,310,496,579,609,658,676,730],[290,320,506,589,619,638,686,740]],0x9859259788278929529a2a49a54584a848648568166516a5a255022808708575828959a8a398a5a35a73a277a2a17817a15a812707127515616959752a1694570946573750795974)]
def co1 : List (List (List ℕ) × ℕ) := [([[0,30,59,89,119,120,179,209,239,359,389,419],[10,40,69,130,189,369],[14,73,134,373],[33,63,93,182,242,272,333,363,393,632,692,722],[150,330,623,701],[174,354,473,557,617,653,695,725],[184,214,274,304,454,460,484,490,508,513,543,544,573,603,634,640,652,664,670,682,688,724,742,753],[206,266,296,345,435,535,595,644,656,674,716,746],[243,352,442,693],[263,293,342,402,432,533,563,592,641,713,731,743],[536,566,675,752]],0xa65a46a266949566959169a1a29a12251a515315233a25a2a929129516828568959719a78a5a95a39a89a09a70740784a808408948247247a2a82942542a788178a17a1950a723a1a78a71490945), ([[0,30,89,90,120,209,299,389],[4,63,124,363],[8,38,67,98,128,187,277,367],[26,85],[156,216,336,396,455,527,545,569,629,635,666,707,725,737,755],[162,222,342,402,461,533,551,563,605,641,672,713,731,743],[168,228,348,408,467,647],[174,234,318,473,504,557,617,678,684],[196,226,286,316,376,406],[202,232,292,322,472,478,496,502,508,531,561,562,591,621,640,652,658,670,676,682,688,730,742,753],[546,564,744,750]],0x9629525a2a02a606306838969359839a89a6a399039a0a69a49843a32a896a2a868463a0a35a83a488a4a08a40460a50a18a515315636706434a3a54a65a64a76), ([[0,30,89,90,120,209,299,389],[10,130],[39,99,129,188,218,278,308,339,368,398,399,429,494,529,589,638,668,728],[156,336,396,455,527,557,569,629,635,666,707,725,737,755],[186,216,276,306,492,515,545,575,605,636,654,672,684,726],[193,223,313,499,522,552,612,631,643,661,673,679,733,750],[196,226,286,316,502,646,676,736],[252,282,702,732],[253,283,332,392,422,523,553,582,703,721],[460,466,472,490,496,544,550,556,562,640,652,670,724,730,742,754]],0x521562675291962786856615591961671791952957985975945692964634673796572967706750743754584857), ([[0,30,89,90,120,209,299,389],[2,61,122,361],[22,51,81,111],[34,94,124,183,273,334,363,394,424,584,633,723],[47,107,196,226,286,316],[93,272,302,393,488,722],[202,232,292,322,508,531,561,591,621,640,682,742,753],[213,303,489,542,602,663,669,752],[338,428],[342,432,532,592,641,671],[454,460,466,472,478,484,490,496,502,544,550,556,562,568,634,646,652,658,664,670,676,688,724,730,736,748,754]],0x9729477847424828545144914929329133519815838758979488244818048738378239729577345719a7a37a67756534732), ([[0,30,89,90,120,209,299,389],[6,126],[158,218,338,398,457,547,637,727],[168,198,228,348,378,408,539,611,648,678,719],[172,226,232,316,471,502,555,615,676,753],[180,210,270,300,360,390,569,599,629,749],[194,254,284,333,423,523,583,632,644,662,704],[202,292,322,508,531,561,591,621,640,652,670,682,688,742],[206,236,296,326,482,535,565,595,625,656,674,686,746,751],[233,323,509,562,622,683,689,754],[554,566,734,752]],0x8528323727525929323a28a3a53a957959858a5a656059826808907a39a8a39a137a2a79a75a47a84351a83a618a6), ([[0,89],[44,104,164,193,224,283,344,404,463,553,643,733],[56,116,146,205,235,295,325,356,385,415,416,446,481,516,576,655,685,745],[81,201,260,261,291,381,430,530,590,710],[154,238,328,453,484,567,627,688,753],[156,216,336,396,455,527,545,557,569,629,635,707,725,737,755],[182,212,272,302,488,632,662,722],[184,214,274,304,490,513,543,573,603,634,652,664,670,682,724],[186,276,306,492,636,666,726],[346,436],[350,440,510,570,649,679],[568,628,665,754]],0x8718979289129a1a717b1b61b968218929b2b32b62b366939b3b73ba3b7aa97b93b899a8a69a099088505b0947b96ba1b5aa85a87b59b578577b5b85), ([[0,30,89,120,209,389],[18,77],[35,65,95,184,244,274,335,365,395,634,694,724],[37,97,186,216,276,306,337,397,492,636,666,726],[44,104,164,193,223,283,313,344,404,463,493,499,643,673,733],[157,217,456,540,546,600,667,750],[166,226,346,406,465,537,549,567,609,645,717,735,747,753],[170,224,230,314,469,500,553,559,613,674,680,751],[172,232,316,471,502,555,561,615,676,682],[259,289,338,428,588,637,709,739],[454,544,568,754]],0x7404a0a909409a47a4a94a699364707909a3a59a05a033505606858058a09505a04a08156a5a24a54a35a25512591590947a86a20954935), ([[0,89,120,389],[14,73,134,373],[35,65,95,184,244,274,335,365,395,634,694,724],[36,96,156,185,216,275,336,396,455,545,635,725],[47,137,166,196,226,346,376,406],[86,116,206,236,296,326,386,416],[151,211,450,540,564,624,661,750],[158,338,457,541,601,637,709,739],[172,352,412,471,513,543,555,615,651,693,723,741],[178,232,238,322,477,508,561,567,621,682,688,753],[215,544,665,754]],0xa64a266526456746045a4a74a676a0a56a25a34a24670704a36a15a81a98a388212a1a20), ([[0,30,59,89,119,120,179,209,239,359,389,419],[4,63,124,363],[12,132],[35,95,155,184,214,215,274,304,335,395,454,460,484,490,544,634,664,724],[53,113,202,232,292,322],[92,158,212,271,301,302,392,457,487,541,601,721],[156,216,336,396,455,527,557,666,707,725,737,755],[178,358],[180,210,270,300,569,599,629],[245,275,354,414,444,515,545,574,653,695,743],[269,299,348,408,438,539,598,719],[479,485,503,509,635,647,659,665,677,683,689,749,754]],0xb656055405b4b959756909709179414017404808909b8864b688366939439747647b6b377535b3ba58b3b459b76a4ba4a844b07b4b64b346b3ba3b93b15b97927b919219626b0b909b0b60ba8ba99a6ab6), ([[0,89,120,389],[31,61,91,180,240,270,331,361,391,630,690,720],[38,98,158,187,218,277,338,398,457,547,637,727],[44,104,134,193,283,344,373,404,434,594,643,733],[52,142,201,352,381,411,442,512,572],[87,117,266,296,387,417,716,746],[162,222,342,402,461,551,641,731],[174,354,473,503,557,617,635,653,683,695,725,737],[231,291,321,507,530,560,590,620,639,651,669,681,687,752],[261,340,400,430,531,561,711,729,741],[540,750]],0xa85a08a60a266525a2a75685a878678466a4a86806876897a48a24a84a38a35583a58a14895845a13a12), ([[0,89],[28,87,148,387],[47,77,107,196,256,286,347,377,407,646,706,736],[56,146,205,356,385,446,576,655],[162,342,461,605,713],[170,350,469,553,613,649,691,721],[260,290,710,740],[288,318,504,587,617,636,684,738],[455,467,473,479,485,491,497,503,509,545,551,557,563,569,635,641,647,653,659,665,671,677,683,689,725,731,737,743,749,754,755],[522,552,582,612,631,661,679,750]],0x640480850865846614491845634594431934483823392982978371590930873842902950957793953), ([[0,89,120,389],[33,93,182,272,302,333,393,488,632,722],[152,212,332,392,523,625,662,703],[178,238,358,418,477,519,549,561,567,621,657,688,699,729,747,753],[205,235,295,325,451,475,481,499,505,534,564,565,594,624,631,643,655,661,673,679,685,733,745,750],[243,273,352,412,442,513,543,572,651,693,723,741],[252,282,522,552,702,732],[257,287,336,396,426,527,557,586,635,707,725,737],[258,288],[342,432],[453,483,507,633,663,681,687,752]],0xa868368a3a78a47794924784a64a36653a566a5a16a06982693a505908979a89a5a399033a0a19a28a24a12a51a31412), ([[0],[2,32,61,92,122,181,271,361],[6,65,126,365],[37,97,186,216,276,306,337,397,492,636,666,726],[55,85,115,204,264,294,355,385,654,714,744],[160,214,304,394,459,489,543,603,723],[162,342,461,641],[235,415,516,546,564,685,750],[242,272,441,571],[244,274,353,443,573,652,694,724],[247,277,356,446,576,655,697,727],[346,436]],0xba2b122a1ab1b5aa757959a7a69ab6b366838138a1a787b58b73713b17b1b73b077303202b02404b2b62b06b41b34b73ba7b87b37a763724717a1a71731b08672673746a72725472732b077a24737a3743a47)]
def co : List (List (List ℕ) × ℕ) := co0 ++ (co1)
set_option maxRecDepth 20000 in
lemma co0_ok : co0.all cutOk = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma co1_ok : co1.all cutOk = true := by decide +kernel
lemma co_ok : ∀ r ∈ co, cutOk r = true := by
  intro r h
  simp only [co, List.mem_append] at h
  rcases h with h | h
  · exact List.all_eq_true.mp co0_ok r h
  · exact List.all_eq_true.mp co1_ok r h
def qo0 : List (List ℕ × List ℕ) := [([30,59,119,120,179,330,359,419,420],[438]), ([30,59,119,120,330,420],[438]), ([30,119,120,329,330,419,420],[438]), ([30,120,179,323,330,420],[438]), ([32,92,122,252,422],[270]), ([33,63,93,123,242,442],[424]), ([33,123,152,182,326],[424]), ([34,64,94,124,254,424],[242]), ([34,154,183,273,327,334],[302]), ([35,154,155,184,328,335,394],[310]), ([36,96,156,185,186,275,305,336,396],[150]), ([38,68,98,128,258,428],[246]), ([39,129,158,188,302],[430]), ([41,101,161,190,280,310,341,400,401],[316]), ([41,160,161,190,304,341,400],[316]), ([42,132,161,191,305,342,432],[150]), ([46,136,165,309,346,436],[424]), ([47,77,107,137,256,426],[438]), ([47,137,166,196,310],[438]), ([50,80,110,140,240,440],[258]), ([52,111,112,142,321,352,411,412,442],[430]), ([52,142,171,315,352,442],[430]), ([54,84,144,244,444],[262]), ([57,176,177,206,356,357],[152]), ([64,94,160,304,394],[242]), ([68,98,164,308,398],[246]), ([72,192,251,252,281,282],[150]), ([77,107,173,256,286,317,407],[328]), ([79,109,175,258,288,319],[270]), ([81,111,177,260,290,321],[242]), ([81,111,177,260,290,321,411],[302]), ([84,114,150,263,293,324],[275]), ([84,244,245,275,444],[150,262]), ([84,245,263,275,354,444],[150]), ([87,117,153,266,296],[278]), ([87,117,153,266,296,327],[278]), ([89,119,155,268,298,329,419],[310]), ([96,162,186,275,305,306,396],[150]), ([100,166,190,279,309,310,400],[154]), ([105,171,284,314,345,405],[166]), ([119,155,298,328,359,419],[150]), ([119,155,298,359,419],[150]), ([143,262,292,341,431,443],[316]), ([150,324,329],[270]), ([150,359],[262]), ([153,266,296,327,435],[278]), ([154,179,328],[358]), ([154,303,328],[274]), ([155,268,298,329,437],[280]), ([155,268,298,335,437],[280])]
def qo1 : List (List ℕ × List ℕ) := [([156,329,336,427],[270]), ([159,254,284,339],[242]), ([160,303,340,431],[274]), ([160,304,309],[280]), ([161,244,274,305,395,443],[316,354]), ([166,309,346,437],[280]), ([169,199,241,350,440],[270]), ([173,202,203,262,292,431],[274]), ([173,203,245,354,444],[274]), ([175,258,288,319,427],[270]), ([175,258,288,355,427],[270]), ([177,206,207,266,296,435],[278]), ([177,207,249,358,448],[278]), ([179,209,251,330,420],[280]), ([179,262,292,323,431],[274]), ([180,240,270,421,439],[750]), ([182,242,272,423,441],[752]), ([186,246,276,355,427,445],[270]), ([186,246,276,427,445],[750]), ([188,248,278,429,447],[752]), ([190,250,280,431,449],[754]), ([192,252,282,421,433],[750]), ([194,254,284,333,423,435],[278]), ([194,254,284,423,435],[752]), ([196,256,286,335,425,437],[280]), ([198,258,288,427,439],[750]), ([199,241,259,289,350,410,440],[270]), ([199,241,289,319,350,410,440],[270]), ([199,258,259,289,427,428],[270]), ([200,260,290,429,441],[752]), ([202,262,292,353,413,431,443],[342]), ([202,262,292,431,443],[754]), ([203,245,293,323,354,414,444],[274]), ([203,262,263,293,431,432],[274]), ([204,263,264,432,433],[275]), ([204,264,294,433,445],[750]), ([206,266,296,435,447],[752]), ([207,249,267,297,358,418,448],[278]), ([207,249,297,327,358,418,448],[278]), ([207,266,267,297,435,436],[278]), ([207,266,296,297,327,435],[278]), ([207,266,435,436],[278]), ([209,251,329,330,420],[280]), ([209,268,437,438],[280]), ([240,241,439,440],[750]), ([241,253,332,392,422],[750]), ([241,259,350,410,440],[750]), ([242,243,441,442],[752]), ([243,255,334,394,424],[752]), ([243,261,352,412,442],[752])]
def qo2 : List (List ℕ × List ℕ) := [([243,441,442],[752]), ([244,245,353,413,443,444],[342]), ([244,245,443,444],[754]), ([245,257,287,336,396,426],[342]), ([246,247,445,446],[750]), ([247,259,338,398,428],[750]), ([247,265,356,416,446],[750]), ([248,249,447,448],[752]), ([248,278,309,399,447],[358]), ([249,250,448,449],[753]), ([249,261,340,400,430],[752]), ([249,267,358,418,448],[752]), ([250,251,420,449],[754]), ([251,263,342,402,432],[754]), ([252,253,421,422],[750]), ([253,265,344,404,434],[750]), ([254,255,423,424],[752]), ([255,256,424,425],[753]), ([255,267,346,406,436],[752]), ([256,257,425,426],[754]), ([258,259,427,428],[750]), ([260,261,339,399,429,430],[358]), ([260,261,429,430],[752]), ([261,309,340,399,400,430],[358]), ([262,263,431,432],[754]), ([263,275,305,342,432],[150]), ([264,265,433,434],[750]), ([266,267,435,436],[752]), ([268,269,437,438],[754]), ([270,329],[174]), ([273,303,358,448],[430])]
def qo : List (List ℕ × List ℕ) := qo0 ++ (qo1 ++ (qo2))
set_option maxRecDepth 20000 in
lemma qo0_ok : qo0.all condOk = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma qo1_ok : qo1.all condOk = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma qo2_ok : qo2.all condOk = true := by decide +kernel
lemma qo_ok : ∀ r ∈ qo, condOk r = true := by
  intro r h
  simp only [qo, List.mem_append] at h
  rcases h with h | h | h
  · exact List.all_eq_true.mp qo0_ok r h
  · exact List.all_eq_true.mp qo1_ok r h
  · exact List.all_eq_true.mp qo2_ok r h
def X0 : List ℕ := [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749]
set_option maxRecDepth 20000 in
lemma X0_closed : closed X0 = true := by decide +kernel
def OD7 : List ℕ := [750,751,752,753,754,755]
def OD6 : List ℕ := [270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359]
def O752 : List ℕ := [752,754]
def OA_0 : List ℕ := [270,272,274,276,278,280,282,284,286,288,290,292,294,296,298,330,332,334,336,338,340,342,344,346,348,350,352,354,356,358]
def OA_1 : List ℕ := [271,273,275,277,279,281,283,285,287,289,291,293,295,297,299,331,333,335,337,339,341,343,345,347,349,351,353,355,357,359]
def OB_0 : List ℕ := [270,276,282,288,294,334,340,346,352,358]
def OB_1 : List ℕ := [271,277,283,289,295,333,339,345,351,357]
def OB_2 : List ℕ := [272,278,284,290,296,332,338,344,350,356]
def OB_3 : List ℕ := [273,279,285,291,297,331,337,343,349,355]
def OB_4 : List ℕ := [274,280,286,292,298,330,336,342,348,354]
def OB_5 : List ℕ := [275,281,287,293,299,335,341,347,353,359]
def OC_0 : List ℕ := [150,156,162,168,174,302,308,314,320,326]
def OC_1 : List ℕ := [151,157,163,169,175,301,307,313,319,325]
def OC_2 : List ℕ := [152,158,164,170,176,300,306,312,318,324]
def OC_3 : List ℕ := [153,159,165,171,177,305,311,317,323,329]
def OC_4 : List ℕ := [154,160,166,172,178,304,310,316,322,328]
def OC_5 : List ℕ := [155,161,167,173,179,303,309,315,321,327]

def K (F X : List ℕ) (D q ws j m cs m' cq : ℕ) : Prop := leafOk st F X co qo D q ws j m cs m' cq = true
instance (F X : List ℕ) (D q ws j m cs m' cq : ℕ) : Decidable (K F X D q ws j m cs m' cq) :=
  inferInstanceAs (Decidable (leafOk st F X co qo D q ws j m cs m' cq = true))
lemma E {F X : List ℕ} {D q ws j m cs m' cq : ℕ} (h : K F X D q ws j m cs m' cq) : Claim F X :=
  leaf st_ok co_ok qo_ok h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g0 : K [298,242,438,270,754,752,750] ([] ++ X0) 180 181 0x248c71d65702bfe8929804bde3dc90edba8bbf285d02d402ca987c1c92d7be030405ef4b2ef47e88e823133b2a9268e9422bfba27bf463fa921d6ebabd06bc3720b7d7be01a9167417474af70cd9812c8be4909f69da4ff7b8cae0fb8fce9c6be767afac88188128a82375181503e2da2e8aa665783a4749544fa94921dd68204719c1143ca6fff830643c415063b1ad062276e2b4e2a7b14cf1fed4efb40d5a24584f553a7f7f6cd2e1511e950debd553998a306d3bd90d699661e04b1772183568329bf0b5625202b292f223f882f555188f24114e3fb359bca60070ed03bc76ec49b4bc42197c913e1853d5f2473ac7f1f45760010b 4 41 0xc01a009280a80904054006a03002e0015008a00c00d4400005ae02402c801a007a81280bc805400f202a025e01802ac00780cdc0600400040014202500880068252c0380e2c02a046b01800ed80c004180600eb403000a6015015681200d7406009860300055024014b0120051c0600d940300201024013100c0111c00001d0030006901801d000300f9c03c06ce00c008000f010 16 0x7f06407006805500707e06806801f04500307a06406b06806e01707c06006604b07804b00401a01201b011016018026 ∧
  K [242,438,270,754,752,750] ((298 :: []) ++ X0) 144 145 0x209270bd94d7bdd62babfcabb4b50b07c60d91bf3d2dfba0df817b2c5cd75afcec66931d9cdde1daede27e4112145bb8e85a815d6bf47b6d9ac7c9281262005c1037ca936f8e425e2c1ffcf2cf240c330a33b09993797e3c309f78f56b591aef5f2f82410feecb90553640a55f8bcf46d315d8522a37726c94e81d16f525f28b5d3cb4753f0605c7599533d43fabf0de16a9476e6ecd322233e6bde7dd020ae14d97db30ebf84853a059dc42d48f9d302a7d340713ca43638cdbdc9fd85ee5eae4e974eaf6d7832f0aa7f3cc72c263f6054317f7f4fc0c417343573f4d0c6ef81844731e81f122f11fc1672bf2f9876c3bb712060f571d6598e950f881e2cf0a97ed078dad7da71 1 37 0xc01a010e81000150060016200001a9024009680a806dc04807d00340055025001900a8067806005b001e00f701800c0010002f4090059601c0376015018580c004ec06001c8030014601800a980c009e806005da04802fd018015180c00bd4090022c048036a01800e00090100409003c403001e7000017480c01180018004e01e028000f014 17 0x7e04c06804c06a00f07f04c07a04c06b04c06e01107c04907004a06604607802600401601200300101c01100a01801b007009 ∧
  K [284,438,270,754,752,750] ((242 :: []) ++ X0) 180 171 0x2fba023a84e211843153e199264bc798a9a84038b8621f2422a5c227d7e0a196a2a63c97f8cfea4db5ad4dd09a8936a25f3d969126e75b815a2f549b17f49f38bd7018b2f9bae12d382bdebfabcd7a3290e97e969eb984b118388eeffba2eb2907928a018add9cecbc6e6c11216e47645c83fb8552b075a1130ebeb4500d8b21480c6ebee157a9d37c96db05981494d646a3a7312661b3703584b0c77639dcf9f54e5488aa804131eaa656804960ec0b64dd920b8abca4adf72f96fa2b6ee94537177ff68ad796576d5378382dcd24e99fa7415412596d7213b9b22779df5072a0974c0ade85dd9525194b42f6e7600605b9ef0f4ca4c494cf4e4d663483364ff90fafea4982592cc78c0863f858ba6d974 1 34 0x1a02a02e001a00e600d004c8060068e02a02d100d010080781cf00900ae202a027000d0215807013b8060092c02a05f9018012580c00c34060018c030039301800fd00c00df406002c60300355024022b01200be0060057c04802e1018011100c00820060031001e0629018011b00c00a0001809ce01e03c000f04c 14 0x7f06a07e06a06804806a00507a06a06b06a07c05e07006a06606a07806800403b01201f00100d06200b ∧
  K [438,270,754,752,750] ((284 :: (242 :: [])) ++ X0) 1500 1495 0x7d578d6be0402d7fc123093eecc2337cb0a8c9e025670b9e9145e825d9d1cbb4c45d2def38de1017911cab404dec3a130da105b4d6291f902481b1f7d24cdefd893103d49844cbe93fe1f6fc7d80137056610c9324db55c04dc9831505c3dd33f778c5e7e99d35cfcd6d1907d519fdb1771edd3cdf7d101ca803212278340a412a42806518acc3f88c5422369b681bbbeaf9189a29953ec18e2db0b8c6efe51672fbbee91ca6f77575ba85e40051f1bead14108b93d6b78c5e834d1e3c86a948da991693d26c2a66967cdc6b64be14090b77e7763b5e999924e98144acf5697138021f2b6c77c4a1ac5be2556995167a36a2ada07c4dfbb9262f1c40a730047ca81c25dc1773477aa99573cf6202f0f7169ab3bb32853ed36f9e04ce321d89df25ebb4d015877ff62b4927ffd4b905d6951f9c9ba247e90c1481b457227cd55b0d7cf67c11b5cbd27531cd12a4772428648 4 42 0x3a0481220012035a80c0074809011140500874012007181081ba40901f4803002890200812404865f0054353c01a118300f0554c04816340540b180340bb2018006000a8518403c246202a114b00e0ebb00a89fe40602ed60300e5b018068680c00e1806057660301a5a0180c2180c08154090642c04800de02410c500c03a88060318e000180800f0d8480c01c580601ac000c3ac000f1a9 17 0x7e32c06838e06907207f2a007a32d0742d206b32c06418606300804612b07c32c07032c07100206631207824e00408f012120 ∧
  K [322,150,270,754,752,750] ((438 :: []) ++ X0) 720 721 0xf5154a43d70c782953b8c3eb708f461aaca930ea318d8f77bc273555bbfef53c7ec478b8e1b3f06e27a2b26608d10f3cd4987c5a804c3a52a92d00a0152cfc1abcae1c2d0711a369375dd3ee2719881b3d0f4c66db83c12fe13f62fbee25d707a27ff74a1599b478a3945340ecc500535ca367a44ed15c4f875d816734817cece6f5bec4673151228b05c73068dfefbccaa3a0fcde71216cdbb80139f2980d5bf415636044b9b015bf983402e41bd6d5af7247dd1229bc84ab65dd88006462e826bb7f64b440abe87dd496f29919172c9e41b234c28056ca4afda438d5636c40c8afbb4bcbf2cc437d10a4d3920c5f749778299f68e540e7147b9f76509d3d75358e51bfc435a5d92fc80330bc95edf2a1570019c8947282a4bab688e946eda9638e507eb523b8aa154d41415dc7bd980f9667828c797b891eff7d4b8f2a 5 32 0xc00d0227a02421880180619012009a00d028f803c2cd801e0ac38101d518120186406023980300b6b01800dd80c0483009004620301325018083680c003d009000e60300a7a0180325012024d409026600481058018050380c0912806002420300bc2018090380a82720060142c0300c9e01805a 15 0x6616407e05307308e06816104502604909407f0740740b606b08306118707c1710770f30700fc044030078197 ∧
  K [150,270,754,752,750] ((322 :: (438 :: [])) ++ X0) 480 481 0x191750bc4f55285cad70e645d85c6e62f02679c32462800505efc8639b8b5cd109552cb1f2bd41bc010f50b937b01f84bfd186b7e4f6c0d204432f115206b5a2d2fb06589738321bd4698b8171ca682a6bb85b93ec67a08535923456e72ef35855f78ca4d6cb16c939cb2f8d310479e0f824c4b046285b2c6a64b1f6b392f0525e85029960db08505a74923155c7bf58edbbf6b57fc0afefba9db1af14754a01466da1cbf642345044f07c511a6d2447f2eac55aa2eee9ed385d621d4a16dd7bf60a0e3d1e37f81cffc619c228f739070efef3ec42aeef4db2eb3d2a8f56f99bddda6079fa76b83b7da39486f9a8a965311f5050443db9c6f17f6c033c9ab5990320d7dcb8ab2868cd93c3ab2c837db94df52bd9f6a7513632806bef29a1ee1c17e257102d2cb28bc9924f667a1ca27c522a6c3abd93873901a7f655a3ebba 1 31 0x300180f2e030022400c011700582adc02801c10120739012031a00d00d2a040147c01e0eec00f11730120198e0404c25012081901805e880c028940601ada0300254024035980c00468060265404807b5024026801200b6006003ce030164101805b100c0359c0540a500300b1601801d 14 0x7e0a20730210680c607a12e0740ac06b14206111806201905104e07c01607707f0700530660df0780cf ∧
  K [312,270,754,752,750] ((150 :: (438 :: [])) ++ X0) 480 436 0xb522ea458b2f4879b71f69406d557449f6c39a5476e4a0bfc0b47d3f9654f2d9bd47fb94b33bdbaf6025921e06bf0f337b54c74135c4d952bbc48ec27e1b7527e82d96c1532268cba82d4da25d80755f95b1c26f14820360012518fc19a2a301c8b8927c40fb39b42a57dde4b78b74df4acece205ed1a9b3ab9fa7fff10af8cd94ace93958aa1099351cc3dd8d56ca1be3327f2697e6f7840025154d1bb681cf7ca94c6e804795d62f0235ad817a4fac92a332aeea9bd5f85e223236ef7cc67554ed7f2dd44d019a0f12fc63c4dec0ccb1c2d6fcd1abb21319188d4b656e9349290a1f9dd81efac82d4ab5d2520c051f5460f8e732e063a1e713a05da5adfa2d644726a5ca482372f56b059320c3baf9b8e4af968801f6e4b467dd693da0804629692a71d498edfce4a42cde86e9502bc1d8ed0e4ea1f2c616bc64be23bee8a6da17d8 1 39 0x380600a7c002026d02400ea8000018809000d201e03a001803af012021d40181b0c02401f500f083181201f6c09016b801e23f6015015c80c02c2c06003580480204018011880c00f480600f4a03005ad01805d980c02d680600e6201a0ba9020037501200cd80900930030064701808d500c026840600bc40300a27000024400c007d8060317c03005a0006013 15 0x700030730220680d604500a07f09d07a0de07408306b0e40610d404601d07c0ed0771120660fb0780e000403a ∧
  K [270,754,752,750] ((312 :: (150 :: (438 :: []))) ++ X0) 360 361 0x479b8ab78f7a4607f0555140b9c6022e905c3651a09a484571d41490abee6c639fcfec7b8cbc62a9cbb24815965621daa914c2e292e0530a3dff9881d53c70d990ae8f77dd35f95248897c57fef0e56cf807fb1fa235a3064120009281e8e373327d76bba46d4ad8f029decc361270a72b73cf93fa6bc8de6ab0229c684b8d8395d86cae4e4a929cf43fb1b03ec219c8f86144a3b2d112fef0fcc352432402b5545747389ffbd4ff8b0dcea1a4f8317668961d01165883389c03be694ddc37f72ad5bb4658d85b7997465b22855c62a7414a4027720d5e698fcde3378cd8e2bac494e3855a01314f763320b3ff3e7125d0b78454d9ae56247ab9fa3295823f82026df691d4467a1645ff6a7f5ff76fefc4b0aab3b96e001f437e8ea51d6d03fff9d199e625319eb8e284b184e80c138345691270227eac56312 0 39 0x2a070038604a007581000a700a8104c03c036a048021701801d380781bb405406a401e004900f036000c01398048024c048073500f041c80c0162c06014980480824018013880c017c80600c0a030058d018028980c02ce80600492040080a024001b012013c00900b300300427018036500c01e04060024403002a700001d380a80c2006003d203004fe018043 17 0x7e11406809805f00904f01004900c07f06d07a0e107404107608206b07a0610a507c09e07710c07002c07100f0660ab07807e ∧
  K [271,754,752,750] ((OA_0 ++ []) ++ X0) 1 101 0x96698d9f23ff878fd276ea1c6f5c7c2462011b1e1018ad8fea0c75896ba379a3ca88303d59b857c7a0bebbcac7746dd88029150d832a4e262cb2329b4430627348a42246299861723d48870e1a501ca4c98858a9c5f2dd87e6d44b59ca23ca59a41bcc1a230c7419607061f1d2a20414afea9e888b54291 4 0 0 0 0 ∧
  K [754,752,750] ((OA_1 ++ (OA_0 ++ [])) ++ X0) 3 4 0x1044f3cf573412492412c574224534938548524d34524d04514104e18d04104d14514514514514514514514d14514d145145145164f3cf3db69b69b6d73d63da44f3d24104d24114514904514524104134904104d24114514904514524104134904514524114514904514524104134904104d241145149045045 1 0 0 15 0x7e00207800207200206800205e00207f00207a00207400206b00206100208000207c002077002070002066002 ∧
  K [354,316,438,270,752,750] ((754 :: []) ++ X0) 30 31 0x91276770e9b4a58bf688cef57ae7f028691c4eaf2d610cf317035c2258806930d3198e397de920172070057b0281cd00da5a01d4db94b9e618d1cdfdee3f00956946784d9b5d8876ac6f5a58418acb224578f3f277bd54de65cec6da3e591d1f15a68851b68adbfe1643773894f7a05551cb4f7f8cc76bbcffb0bc4a8d15ec6df70f3fe06bd7ea8b28ae7bec771345cfc9e9b917a632b0eaa5b68d01841be0d1a978f2d9d4ebe94421d931b544ac8fb0be806d99fcbdff746ce80700f5e165c2274ad5adcff70229738f132fce6d3 1 18 0x1004200890290018800003c403c036404e002a02500780068030c07800c0024019d02400588128031c000022203000240180053807808a806000e803000fd018009 11 0x7e01204f00104200207f01207a00506b00e06101003200107800d002003036007 ∧
  K [316,438,270,752,750] ((354 :: (754 :: [])) ++ X0) 1500 1501 0x411060b244818f7ce1b54f94dc2b08cc247b7407eb4cdf5c4ebe4f10c77de83db512e7ca64799120d779e0eacd98c4b99c070b301e03e34b033c872757db9ad970e07dfda3ae193731054a5dc1dafb001043c879ad13f0255de3ae877a75bac77401d71f951d468c6ae8d989c659faf6a5dfb15ad569ab36a6ff59eae026083fa209d0e63e199dc13c8f57978c60e3e5df60a5b22841adcb865c50c248811dc9f1e9626f947b2bb14a2a1d20f66553e3a3dc3abb1f2ad3de9d8d90c2f1e89dffa7e31fb729d3ee6faad9bca8eb072ba7457d153240c88cc5c1850c1565f939689b49b8c1200c2c83df62edf3ca9d962d79aa82dc54d8564f51089b9e0a1ca557c5bd0b503c5caa864dbac613a04bb38d50f8219542afc78d210a233887047c0ceddc2dfa96b95c0d3d6249d680595979a121b1c94cb7ff60e926280d300b0e58329ff33ab644c5fb166ffa781dfcbfb9574 1 23 0xa02409db012192700601ce810010240a40490044178702007d8800130040902f2404e135000d098180f06f0004860fa0481bb1025127681202ae806048c80301d0700f2c7500c022d00605c3a0302a470180bc 17 0x7e3840682e305603404502307f38407a3bc06b3840612600630830320c002b0c40780dd0601160030d600d01500e16802a0a7 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g1 : K [284,438,270,752,750] ((316 :: (754 :: [])) ++ X0) 84 85 0xce1fd76a5f92354a40e002d3f0303b1f2ac05b9ce0788cd5e4d9b1fc20858829806be899a53574486f8a9da663bc1fbea517d81736001ee7c6d7bd807d1ae050c908ea68e10c9c51278ada9df9ec6f56d6c55ebb46e58d7554ca203e322a8d6148cc577d88a0cda333542b5a3bcefd6ee0939cdeb2207e6434637764a69234d5670f87df6ab8e103f84684da6042d8fb51f4cc0de3d4f6a622de7f78d00ac43b5430d0f065dcae5f776bcbbb053ea51aaa782dff48f41115e60de75c1d08436adf79381dcea8d417435fc384febbc83d0757c1ef5240de3e4e5de168bb73928b2046703dc46d3abc9b95581432b 1 24 0x381000258014023a040020100f00b8806804f0014014e0180101020019380180c2404402c002401cd02400d380000c680600462030008d01800b200c0041c03c08140300120006024b80c007d0060047a0300261018009 12 0x5500407e02b06802507a01f07601706b02e06f00907802a00400b01201d00300806103b ∧
  K [438,270,752,750] ((284 :: (316 :: (754 :: []))) ++ X0) 480 464 0x1761f6dc86d33a9d548e0ecf36a3564091b041cf63aafb922edf673c335c621e5db0f2b124cf77158f7bc85e96316205e2627ab9338519a0402bfdad6589a44f7aeca40bbf482df3302d86b7922af0a7dfa4e43d64f012e30001e3c6903ddb31d98fe62f717943f48307e428f2babe15f40a24cccd1edb1b67f12b98f3b4f3355ac17307e58212636bac5a8ed9dd61d81bd88eb431b57f8ed338a8a23c2eb00f63a4197241abdfeaccdf2bb8bb6cc2b656366758d192ab34872307e202ad914f18e4a542470d626fa78be70eb69d894d6504531dbb810124df1456ed2db8b8435c6f7fbebfd0ede08d0efbcb74bc5ec0c4b55518f69a11e3f1186e8ffd22860f62d40efe4ac17152acc68ce252807a806f9c8de0549e6cc6179de954964dc4438df29ae1ea3cac092e00d243f19fcb8bf6b71c0ef415 5 24 0xb00280574080066103800ea00f0042404825800000ca201a08fc005063a00100d240440ec0024026d02407f3800044e80601a6203006ad018016200c044280601a4000c1ed7018052a00c013f40600b420300847018033 16 0x7e0ea0730080680ea06901207f08607a0b707403c06b09a06f06106113f03203202b0140780ff00400d01204f00007c ∧
  K [306,174,270,752,750] ((438 :: (754 :: [])) ++ X0) 180 181 0xbca38be41b04646bcfcf0c350d4a4d18524b6275369a53ee2950bd6385c0eb6d30726b99c0327604ed1c42f4d059f359d918031276df743b4e0fe41888f40208de036fc119405cd6f8648cc01b9c54b0e094220f23c259db00472a51eaa082d67c4c09bdb0d23640e12c405b45c15d6184e9c2db2099b4cd51e1d4c2517f0491fedfae368e93f20c260fbb6eac6b65fbf6c5efd309dfb8727178cc85948c7647835c82b49f9ae5c68ad84d3e76551975ef873060fa63106c3b38484fac0ff30f90e920742e6171ab1ba5aba712c901c906ab82ea287e7733f587d9cc10ee8e7b51b46fe7027cf5ad1d4710f8ea04be9dc3523919526a96ec159d66f60969488245c091d67b2727131863799f4a7b78e08a15892ec45c 1 28 0x48150038005c014804802c8003010900900790094017201a005102403aa00101204030043d012055400f008480f0075c0a003a201a01ca02400ac00f80f50090078e000029a018014880c00e74080009a03007e401802b500c00c00018056e030028701802c 11 0x7802407e06d05f00c07f03107a04107401e07600d06b06406104406202f08109f ∧
  K [174,270,752,750] ((306 :: (438 :: (754 :: []))) ++ X0) 720 721 0xe6cf78e73db23f749c790397b7aa5181abe960b53cada792e6ea0c0ade31b8e1e8d6f43b05775843fcd921c1d700228cbb4494a56ae75aebaf0a25da1095747e64266d1679d056fc6757d220353639efc02502851b08ffa0ee99ac5e942966865ac5eb8677e5722320de6cca9bec00868d94155eab3859724c61c2e8950487700bd9c8abcda3416ac80d5bcdb7802084bcaa6cf755d69109cf4bfffbfcf5e9c7a0a45dad7b3ce028716954cd62bda7cf8a5eab84e8208a8e0c5be12b6cbe1898b6e735718981d987f07ace70e135fd0efa2234e4c51b663dc34f577423cb0b77ea85e042fa6fcb79c367010036346ebb6b016d233d8ee15ac11bef6040b8da8ae98bdabe6f278072ea9d11d34e2e56ebe99fe6cb9f6ffe8a3ea4d45b4719dcb72799fb0b657f978ec2a2f72d78e5fb1cb248b05922136dcc55cde16dff2860dcdb2010 2 28 0xa0100055c00003ee00a09c402402f900900110094059401e09d900d0318812096500081d9200c09e100c002480f01d280900eb003e0a74024004681203a1c0000d34030189101807de810023340603188030092a01804b00030495c06000a80300fa701810d 11 0x7e20706a03d07f13b07a16e07404e06b20a06114106304b07808b06006b08123e ∧
  K [310,270,752,750] ((174 :: (438 :: (754 :: []))) ++ X0) 720 721 0x11b07f9edb05bc9fce0ab7cd27437d7503dceee8db09da8152e515a5c5202b2e532b8f20283197a607434653e4ead69eb4aaa8e38218028eda00846be2396ac5bab0965f28d2dff7193ef5f36ab1d8474432b7812e27f4ea018464cb2bc69f47feceb7cb5076c2961190259189fbfb69e8353b6c0faaeaa522c63cb12b3fcab138782a2dbef632269d0baa792ed90d0a59ae1c94831c7367b73291e9a81f5969fee1ad83b3533d78d68d43a2e1cc3ec8115b42bc08a39af3257d68952747b2f5c38faac5e032defc54e2f6207d291656a31c8764870672ade94e68dcd07c17d2424fc6faf1ca4fc61b78ea32704638eb22b0387db4344bac354159f99ce3fa2275a994a45ddb5035bfafba58c43ca37fb78ddd863d453b953c6c992477a58a27ffaeb10d1c9b84a2c63609b78cc12b14673b89bded927b01685388a564adfd4a9f6a2182ec41d3a98c7b9 1 22 0x34048069a02505c481383ca8004170400e02fa00f02e900302a4a040462a05404f100d026a0120299c0001e7403006710180e2e810007b406038c8030190a0180c8000304fdc06014c203006e7018118 13 0x6b11207e18f06819007f04407a18607406a07608606112c03204e02b03c07816000917b02409f ∧
  K [270,752,750] ((310 :: (174 :: (438 :: (754 :: [])))) ++ X0) 3000 3001 0x1b37797ac45dd44633c4cf3a6c6b4ced1b337d15b50eb457efe2ebdc70958958172fa14ce8a869a89877c1c489d3c10f07a9758190be44ecbf80376b66e57a25c4a3a398ecff1505b48772b7d1a49ab53bf51d0ab8e2b3d1afe8c6be9a48a2ceb22c1dd39ca9d5a56eaa41c14e7ba7417cfb04a04621a1466f7786a2469855adfb6ccd7c47649c8f523d789b72e5d32c9a100b097861405b60b771b4e3c446a46c559cbd0bcd0ef3b915d7317c3edd27336668456b26c5a4b3089ea8365f1e7bf455937869cfedebf2e52d327829940b19148854ce7d91c2b7e7cc0a38cd8d5ea362e7150b253942e1e6978d2cce4de0c088c0a85d7c5ad44954c4f90c0050c2236018bd7bb6845d694bccb3cbbcc4e54f73b279b17aed648abeb768c3c9d597a8d796257410170e4ed5e01aa1e8844f3fb9cbc29c8c756ed8454d3620f7e3f187e38ebfbd262f10dcc62819b74bece5000f54896f7a16a943cd0a3b5d708bff58073607d7eeb9761f030680f23608cc5b3fad47f47fff6732d1aae4a1fec 2 24 0xb81403350060514e01e01440120085012077b403c0b57012681100f27660030b0e800000e50207f5c00719888068cc50090688e000595a018037880c108f4080159a03078640181b2500c1815c0602d02030330701852b 17 0x7e45a0684870450c404f06304915707f16007a2110741a206b48706e0af0613c906325f0620fc03203b07830206020a0041f9 ∧
  K [271,752,750] ((OB_0 ++ (754 :: [])) ++ X0) 1 101 0x9b9a1460fdbac461566d7ea294cb65ae0526163a0ce60bfdd8ec9b3afeaafb8ca5c4e2bc9fd0b350b107f8efc828478c93d125dc27246c5ddb188b16d29e4e6461c24219306a7ee99aea741a3770906a3f00c536b5f80aa759e1ea9fb631bb14b3b9a9daabece41e15c0424a3d2015b 4 0 0 0 0 ∧
  K [272,752,750] ((OB_1 ++ (OB_0 ++ (754 :: []))) ++ X0) 180 181 0xa11203763d3a5e8f924043bd0c69516c141ba5859896c7748a1c6c7456a38b8620541d02fd980edc9b3208a5bf9ba764b82641023a4d52f71eefb3db09a71b060614df4930958261df9b5f95b4611b547496514cf4a383b954a7b44d8c7b807cd0f7f4798759af1c6becf46182ee199de8cc3ff20af0975a20df5f9795782b2109933e404a9e82c827e1457c7a7a3c73f8e2035a1141253dc44283026bfcc5f1a561e989273f9789c9a601d5a496c56fc7d6553d6c91200f347fb31d1bc292b540e3baa1fb2524d792ce83fa3b22c45259a93ce6f8565e8c189814703990f0475752ae3c466f0aee564c20b3fda232748b3c72ec2fca28743210a610ffdefc7fe9eefd10874f1e7e0ecce8cbd5f9699ea2767fca289ac6e092d560be69d4d4 0 6 0x3a030022a02001a2404801500600a940300137018021 5 0x7e03f07801306802307f05806b042 ∧
  K [273,752,750] ((OB_2 ++ (OB_1 ++ (OB_0 ++ (754 :: [])))) ++ X0) 1 101 0x3c8b928a87b7ab648cbb92d92875f357bd59d1074eee1059d7592d3fe784087c57317ac30f751836e8d72c6ba3b7e6259c5700d5211299ae0dc9f9337068cfb3454256b1b9c213ba920880696d929eec5b7adaf0b07a6b50bf219840e9303f0125cf349aff4237a232ecfb5ce160058a8fdcc8015b 4 0 0 0 0 ∧
  K [274,752,750] ((OB_3 ++ (OB_2 ++ (OB_1 ++ (OB_0 ++ (754 :: []))))) ++ X0) 2 3 0x4ac301d7ce9632d81561781c749e869ff95f0c506b646db9c1a5586ce78f97b2d5dc9bfc89898cfc25049c0e6c397fef24b165a050d7d5b55e1819fd37201d9e2bbfc3df811fc5a5a5a5224a1e9fa69515c7e431 0 0 0 11 0x7e00107800207200106800105e00207f00107400106b001053001052001040001 ∧
  K [275,752,750] ((OB_4 ++ (OB_3 ++ (OB_2 ++ (OB_1 ++ (OB_0 ++ (754 :: [])))))) ++ X0) 2 3 0x18928000493c697b96ef8a5b0eb2dc615f1a1243091e85a00b6e6434d02d4ca17e052488b197330e8dab9509d0a4e2921b65bd14a83ea06db4213bf3cb35e452dd0a18e5ca147c59b50cf162ef41ab18981193b8ce0a019153ac4 2 0 0 11 0x7e00107800107200106800105e00107f00107a00106b00106100205400101f001 ∧
  K [752,750] ((OB_5 ++ (OB_4 ++ (OB_3 ++ (OB_2 ++ (OB_1 ++ (OB_0 ++ (754 :: []))))))) ++ X0) 3 4 0x31ecf50f6928508ad421811ab185143c4a24aa4a3825520510520520523460411461451573450a514d445945b65140f3d1b0f5633cfad845846b54f4904514104104904934904104934104104124134904104124914514504114138d041145245145041055045285041149341041041049146241185 2 0 0 10 0x7e00207800207200206800205e00207f00207a00207400206b002061002 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g2 : K [753,750] ((O752 ++ []) ++ X0) 2 3 0x1aad97c169d98438254169f14a5074e6d668061683398c2d4cc9b4b6db1e5f6bcaacfbd62e85be4084a34c2153bbdf57311219310d43427b248d7e30317c5941d63a8a5fc5d145a45bda22945e326de43588337959a59ff3a 1 0 0 6 0x7e00107800107200106800107500106d001 ∧
  K [280,302,278,150,750] ((753 :: (O752 ++ [])) ++ X0) 480 481 0x1dd58e9eac94d8f650ac39953b7ebe87bc41f200501a0cd9284318d0c89f0cc649cdea69d3e9109799d67bd44b6f4c7b5eb40af0787112bbc89b4f14467b5f970ca7029c74904cf80159f4267d78ac0548f8065318997be0cdccf764a552ee2a3f9f6357d9969b17b71ed6911b1be62f2e5c5a808a74163362c37fd134cbcf624ff2ec4f42bff5011cd06981d843c4f38546a10e608615c6f1324f443b34f51511a51cd9f7a0d4556b33f888a11c726fc233b86d3fbcd29e165858468c370f1fe6216c47b1e859713b05f1ff1b01ce5bf9a0335c7cb8200d20de2e3f393403e99d6b2499055e4229eed23e630581a7335d0a095ceda03f477ac931a278767cc56ef2ffc4059eb179b83cfbaf7c2e1247ebfd04b4ae4758ff89aa53a363072c804289e1c71693e69911366a225f5 1 20 0xe00c811e0008205603a020c01f08058030202005c1ae004c03e900506cb809006c80740bae054023800605e000700d740a8034800c135201e049c00b80aac0002d15012092c00606b 7 0x7e07c07802e07d09e05915300805201e00d04a05e ∧
  K [302,278,150,750] ((280 :: (753 :: (O752 ++ []))) ++ X0) 144 145 0x1ed61f3278544110c422710e328440f2fd381e128c9153e5cc104d35d554b5ebbabfa9dd020f39c757b55a7a9951297ccee2e65d160db9fcc451d18be0916a17de43b1c1c561216d448d392b14b3a37a434348efb9eb7f57720c4e8618b499da0de5b8e4ce88439fc27b8e78aaf5d5ccdfabacef7fc0dcc961c605f4be1456f3beb2757a0edf7c14bb87c6548af62d1aac0334ef4470768cdf65a6e6ebeeaa179dd5f7a2e3bf8cb4750b92f3c2e0aa51a5a805e4e56202ce5e262694d15ff1e1a42ee6d03fb501596bcb15ea2a818186e428211019a8eee40831eff09281d753894dc57981e77a937b43568b3a406f4e72273b2a1679913d34627b27cb1c44e7c8a86eea1442180c44386e36b018f2b55cf5c 5 18 0x1803e003902600a580300240098009200a05d7012004900e806b807407ae054015800602d000700fe8048008800c091c00d015900f002e005c00d600008ca80900e 10 0x4b01507e00807800d01a00805901305a01505804105702903e01600800f ∧
  K [274,278,150,750] ((302 :: (753 :: (O752 ++ []))) ++ X0) 96 97 0x376a6189fe0c581c99447d6154adb8ca3c686297c3ea0f83507f29826c519f6e7dd3d1bce9964b71509e2897f3c8f59c2476d1a70e3ac45d524cd23296240ecd2c0f11bef2a94b084b74d04685644b1b88218166b7f36a9cbe2225033962814f795ffef656535ba8d8be204df0396fd654046df8b721e2913f7b96c1f6bc5e594539e6e7fdd37d23b4ae94918069c89b22f94918ec20420f86aa5b66e4b3fb6a4b1c47a943dfe9c39b1e04f900cec5421eb533cca6c136c46ccbd825b799346bfe378703d3b082a684785e59c5ab0c62681bebcf0054592d25329d42797d59c6abf6cb90b7dbbfacd305e35c5c2d36b9ad1451 0 17 0x10814004f00f00a10064019a04c025301b01008030086001400b600a021d02a00c2003003f0034027002e013a01601c580000d1e0240b9800c0441023022 13 0x5501607e02207802205e02205f00905901603d00203e01502d01a03400c02f01b03900103a032 ∧
  K [328,278,150,750] ((274 :: (302 :: (753 :: (O752 ++ [])))) ++ X0) 84 85 0x39cfbfa68572484b5a3a1225a2da732aeef6d28b147fb21bfe684c616c5226165204c8763b69443581ca3512179464de11fc8e43594f97ae2171b60cc161732490b08c145d869071b1165b4147ebc63bd60374e7903fdb3e83d78afdfe27c1ef91e2da6e1e7d01f937af8d960dd1c0d1b7d00f6bdc97f16669af28b5edef9f179898d6bde8fed10358967e3d1e15439ad8f844193436ae3d4409ae3dcaf98e377aaadbe9f046ae467d760811b74fff68e954a83fdff5b7de685281982660b572395ba1655a46aa02db0a36a2922fd5cb0131a1a3ba43c70216225e9ba85cc9d593ef22eb360b89731c78be52b98d605c226 5 10 0x1401400c9012003700b809900180e7801a01b701d00658000059e02400d800c0161023006 10 0x2800e05500207802206000207d01802501b04800b05b00b02200b01b022 ∧
  K [278,150,750] ((328 :: (274 :: (302 :: (753 :: (O752 ++ []))))) ++ X0) 96 97 0x13e92097e1bb3e1b00f4afbe9397fbdf93751aa19e89013dddb1046e9d3163a905105e06d74bbedcb0f1330081d657489ad665e9923dcb58e414a6d4b5bca4e9caf6a530fbf97ca029f6d2cbf082e8d6d52fd84b182bc5648dedf166b6ea4634a2700e7c76c9109b2f397916450a82f55729accddcae4fe9c755ee4f48be08e339277daa3390126b0ffbb63bb01a5a61b5e0f64ac9cb86c3cf901a190a08ac9703372743b6cd97ff84e2e9e6fe1245fa378820e734a6907d0b49a87e46203ee0ba7878928f5dc357e19b8bf8c88fab7f62282bf4c7087e72a1e31cd90a9c46fa9ccfa863844d2e659ea1379b7166115d92c9f18eb9658dc40b7759b 5 10 0x1000c0105000012700b8027001406b600a0104006018580001f2a02407d800c0441023005 10 0x7e01d05e01606002307d00802900804800805900905804203e008023012 ∧
  K [342,424,150,750] ((278 :: (753 :: (O752 ++ []))) ++ X0) 96 97 0x11718560c56f3ae29fa24b137ece8387d12d950b63a9125d1d9e54711f1d4176f66dcaa8ad1e98eff97eec9619c485b41b77dcec5550582ca6218ee12809f14635eccdbfc1cd0b1500fdeb530f514259ab3148a2c7318090d9a1b783f85e225b10a58d2719f49677172e3a02629822bc5bee9a842a0686a50f4e8a8d4a749cfc029b5f3dac3e6c6a7a2cd3646458bf9b383136e78b808264b81df340ae8689283233156b54a31beb545c33632163d8fbf7e2d0574f70008afd51f1e8b21b2d7bc1c44a2186b4374f48d59b6220c9fa82eaa5724ceeee1f1f3c9fd02e140936e0bec7b0107f53fc2fe1bc3b20b91213400f 1 29 0xb01700688150010c038015a00c007b809003280e801f002804da000019801700848090059c09800a600c01c601f006d800007b00480308002017b006012d80b8011405c032403a00ee006005a8028019801800dc00001e7000002a80f003ac078009401a016c01f01a 8 0x7802107301b06803205e00b00602f050006065030067007 ∧
  K [258,424,150,750] ((342 :: (278 :: (753 :: (O752 ++ [])))) ++ X0) 144 145 0xe969552c0380dab5d9704e6d5704f97e1579ad8aab25e476edb8b9839836d80535b9df6ff1c7ae4694c2df410be85ca9d812a156f559eb703f21e5fc7af192ed6b64ddfdea0c3ef543f0bc062b8c14a43360d066162d300a3608d4fbdc9d8564fb4ee130005187ea43dab48085a649bbd6cf99df99cb469c8e0374034ed666351e0865c6b3702b52232d5ee1fbaca60dfe5b0af2acb03f3c938399abc9a26cad84591bac0537d2f7183a98ba3388ce0e5891b6a89ae8ac4455451b0b0f67c4f2e306373d4d0e0bfba39cb987b83e2cf09854a8ee648e68b7268af61c37fa1d70ea62db128305d22b2a0b76f3adb825842766bca8dc48de2a3f5c457d89c1c2411 5 12 0x300e8058c038045203e0060012016e00280238018036c01a033701201ea80f0042c078092203a008601202a 8 0x5501806801905f00701a01001001a006037005004013029 ∧
  K [424,150,750] ((258 :: (342 :: (278 :: (753 :: (O752 ++ []))))) ++ X0) 1000 1001 0x73b4def04636e4883a0ae40b19f6cbe54800925d2affa26d26470e18f0224ec21522b21638aa8ed8e7edc48809695b4f68bf6b9b5dcf843950170d06ac84cfacfad90fedddf9821e0ef3f3d067a8faaf8f365e6ca55f21a87959211231a754e76f159ea4454f7797b720fe7f04ce07d126ea944a6ea1df29e4bdc48c3d6749d447349c016ee6dacb83db2c2499340a220d6ec6fbfdf659f1ede729adac86cb266ada47ec3a6ee82dcb6b3ba1c958ca3015a8f374076cf53756a55d2a9f82eb30926f1293c64fdcefc5381987f5b07c396131e469f0fbe4c6fb428ae6be385e45dc7c003b38a830d9396cb0ba508993ac3f031286026c6ebc60846fb7f6423dfe75d2186adce2a81846802dd29db28e088f0d65f5b57482d20ec99b828d14fe43ac1b9478ceb050bcadf8ddd8dea5af48c16d455b8155c33eaebdda0928012903667bba8a2a5be55 1 10 0x1203e103c0050e840098352000059c30124c2600007c70030095c048154e00023ab01e04a 4 0x550fc06806a0690b405e36d ∧
  K [246,242,150,750] ((424 :: (278 :: (753 :: (O752 ++ [])))) ++ X0) 48 49 0x1d1e3f954049c2fd6b8680c9494f697748a2cb700f237be32b53acbfe02da0c0bb7398438cf4ecb7c24c32f4295b6046fa26e259f99de26b51a621142df8b9fa765fd3ad09127575e1c9462160834b18b772b90910eb8883cb57ae4e2aaa9cb14c70ff7799f3bedcbd34cfecb2cd59dbc91d83a513984976749991e34cb9e0bac93ce9413f7612bbf57eb73cb32144690191b0f7ae954a986bb64d6f8bb94dd828024f6f8f0650971e0358b6e8db7b47c32560b613572772ae25fbb0b5928ce5fc186c2e676e453587470308ff6f016c0b57cdb1f 5 15 0x28034078800e006200700694048019e070022200000d800600880000016e02403ee024011e01e009700f002c8078009800000a601f005 5 0x7800507300203300301900700b003 ∧
  K [242,150,750] ((246 :: (424 :: (278 :: (753 :: (O752 ++ []))))) ++ X0) 24 25 0x3fa7aeb67f1685738eccf90b9e5ba713eda978c66e4675c94ca9cffe4dba0ca5104b3708091bdc2f9f34e42711817a0906bac38c23a808f6b77b02dd5e0810ac375557b1a98e9cf9d5fa07b3844378181c25d6b70746b2e82f63dd9246e8aaa39bc4a69df5845cb4a7fddec54737af35965dc1ab1e31c0223bac34f440caca802d819346434c788f8c673c78cd36284cfc437ae18ac74ce80bb12b9c5bdb1c8002bd5c71d2c550943d930039ff1a1e05b57e305aa0 5 5 0x12809001c00300640000006e024024c000001 6 0x5500a07800106a00602100703300101d002 ∧
  K [426,262,150,750] ((242 :: (424 :: (278 :: (753 :: (O752 ++ []))))) ++ X0) 30 31 0xb225c3f2f1ce4de0fb4569f72e29820eb2bd1ea78600e6817c241a3e1e3c8df9c7e54059bea2d84298e2cfee9d8a983852f5097e4661983bbc79313aa60f27fd0860667b89777a9d4ceaacd6dfb7f37e9fa38945dfed922e6969d2e6c170aed56a8767a8d982da95ec58f80c8f19481b151b07bc65543e92518112e8f6cf3604ea44207360a1ea851b3d52557baa4f7f7a4174b5658a77670342b32d30c81ebe414d4f27de91aa97d8d845a23515e6d479fc9 5 8 0x292024015c03c011e01e005a80f00450000021401a007e809005 2 0x20016073005 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g3 : K [262,150,750] ((426 :: (242 :: (424 :: (278 :: (753 :: (O752 ++ [])))))) ++ X0) 720 721 0x86071e8c9b1a872e98fa28b72350b1d545cd11601219119cc46a7fe4f41ece05725db20c474eddbdf25b4fd712bd7f465bf7803463edf42464e0f12dd580e3be94b49b399141419a0a02458e556b6bab2836122059d47c024fa8477354bbf813f4ac3918ca9adb5e00244bddec8a18daf0d302e1db03508955ba3e4fefc15d8dc99d9f0f81c7d5121604a183fa2a10e9dab732ac74eb3154b84edf5a52982df3a00703068e388407a571c80c759f8fe25a3773c1052b2a15cd7a6d24f355559c0afdd5e7bc294a70bc3aafbe3060a31295946d37dc6a21f9013766bc749f6be767842ba5cf927377c32863b69e27ea7d2c63da260aab93d28a43c1163bcece175c9356d7dbb9ab99a6e97a795904ce478e4c694588e4aed201398721dc5567b3b2f2ca880bc5a79e97998e4dbbba13ada0378472ca66c9fec1bf92b2819e1e7e71c9f98da5c9bf1fee34f3c5c1b83b23b41e9464 2 20 0x700b8013000400890120afb00600ea0008077807806a802403bc01d059e80f80fdc074074003a034d02601d2000001500003248002058a00d037a00e8015405c2a9003a0e5e809057 9 0x7e0020781590680df06a05205e0f900a01d02503b02c05c01600e ∧
  K [166,150,750] ((262 :: (242 :: (424 :: (278 :: (753 :: (O752 ++ [])))))) ++ X0) 144 145 0x990cb2d33dcb32e5d4730010309eeedbca538e96bd22592ce86384c2978d1bf47a98e90b682dded83df187fe33dfb1b09d6163d550a224afb36d8462e5e670efad262bc4e07ae23cf072b16d323148b733e2a36ddf1f9d49dc46aca23ae0cbf9dd693cab6379867781d4f4eb9a534025bd9c79ecce1b02cb82efd77efe659f55a102f6e0af16f0223de4a994d0ec3bd51c4c32a299ff6a5fc8749d7bdf157e643fdec9070d87a8666726404e1d4cdb412727c6d0d1aa1cd16316f8f0bc4d977f0bb38b92357c5d8ca61922eb8bc61002d250862c2b8bb4907d322bd8941b01c0896c2daf39eb101f0856576a45e3bd6ce8fab76c3419724b523898f04da3444612f1aca0f134c2e286 5 15 0x10074021602e01140010080c04809120240298000042c00600880028073409803a003a01aa00000b4803009ee070043c00c01c601f00a 10 0x5500207e00807301006803306a01c05e00e05f00d02801302101a027006 ∧
  K [150,750] ((166 :: (262 :: (242 :: (424 :: (278 :: (753 :: (O752 ++ []))))))) ++ X0) 180 181 0x191077cb5874aae355473b77fe90518528433147d39698423649501e49dfbe92865a3af4383fc2bca9d85bbdb8b2f3a4bd4ee851250974c0881fe7ea0355c84bb39748bd9d6f38f99a68dc45ee84bdf99cb0cdef2b48d5194033924a8cf9c6d5a029189fca6084c2b6f1a96c84255ab01a6c744bfb05f46bce9f462d72c8deac6d1c50f5b5877a1a9ee98b63081d061ae1345e426488bca67f5b6edf3e1bb107730e4faccbdccee5f1b67cd2d7a940859d2b14eacf00c3f0bed34113d40a3264e7036785a0abc8ddbe26db7c331f77a0e5466fbb9dbe002a50b3bbe99f2507bd77389ea99b018b33cea6332fdea2461723fe888a1e532971175f516e0314a02258ac87ac066 5 10 0x1000001100000178002806e4034029a04c00f4012013a80100578018128400c043300d010 10 0x5502007802807302106800d06a02a05e01707d00400a00400f048021004 ∧
  K [151,750] ((OC_0 ++ (753 :: (O752 ++ []))) ++ X0) 1 101 0x4fe56f650ef116020d4561a0ad8599f785e15adb6e32fe391f3056e6c7ad66e445abd6178632d3f8ccd0fc2195e77d3cb713a9a2b19360eac3634d7a81a07e23024f07dd09317bbaefc226b7020823a1657b67eef8e917ebddea9d7a941b018a0c2c5d1eae1dd9d39fa 4 0 0 0 0 ∧
  K [152,750] ((OC_1 ++ (OC_0 ++ (753 :: (O752 ++ [])))) ++ X0) 2 3 0x158599dac7c6b2c1fb66370d9cbf9992481ddbbe7f9db836215def36735cdbf1fe8002bfce863f4794717516e85d7268fa3ad7dd700dadf9adbfc627a2c3002e0da46ddb07 1 0 0 1 0x17002 ∧
  K [153,750] ((OC_2 ++ (OC_1 ++ (OC_0 ++ (753 :: (O752 ++ []))))) ++ X0) 2 3 0x1d9efed6ad6efde094097c99026a7a327b5fa91f04384601774b33769e44e196f8345833d1f0a4964c61dcb2c7368f93f766862c255c9632bc60f6ad866dc3bb7181bae8f4864d16686a40c65e941e9ffc4 2 0 0 5 0x4400104100104700106a001060001 ∧
  K [154,750] ((OC_3 ++ (OC_2 ++ (OC_1 ++ (OC_0 ++ (753 :: (O752 ++ [])))))) ++ X0) 2 3 0x8748765e2e2178f68b384bfd96ea396d8241b2e6598f3babd5ed2473f97d99445c1c787caa0307eae5181a4872459773d5bcfeda10c6 0 0 0 2 0x41002026002 ∧
  K [155,750] ((OC_4 ++ (OC_3 ++ (OC_2 ++ (OC_1 ++ (OC_0 ++ (753 :: (O752 ++ []))))))) ++ X0) 2 3 0x28a28115fc293f914332303a83d7f4030f1fa8117243877d61fbd790125127989f787e7bebe4d5e8238ff5c105556c8744f1786050d8e8d2662a3355b 2 0 0 10 0x5500104400104b00104100104700107300106a00106900106000105f001 ∧
  K [750] ((OC_5 ++ (OC_4 ++ (OC_3 ++ (OC_2 ++ (OC_1 ++ (OC_0 ++ (753 :: (O752 ++ [])))))))) ++ X0) 2 3 0x194ff95b78571f3c1219ee91ffb74ba3be00d7c6b538195298746a2ebfb7b164f0242e2797e53a8cf67b91aa48eb9bb93f48c9b4ee1f8a 0 0 0 4 0x4400204700106a00105f002 ∧
  K [280,270] ((OD7 ++ []) ++ X0) 240 241 0xf3c5f29618d00f9f2d5444294f6394f0b7c7a64a4b7b1992f65b04464846f80d2d4b605095c692d2fd7bfa96964a19dc725c776b6201dc1f075ae9b2b8a3f4ded36f001f214a16468648acc5ab4356a75443f9471cbb5d0a134c7c7fc4ac1b6f367af6a683cc738dbd4d8916cbf112434577644633a73708b2c3cf3e1c1afc50726f461f161df0f25fbcbb2961cc15791df8e5ff1f5c9b9f6928cbc1b6d1e6af542bac4b3b2477a51bbb091c6f4e1c81583dd91288ffce34495e1be163df8efa24414e27df0eed79e9f7cb9adbf30b4d135443ca01f36e6de334c253dd206362ef4f756a91010f3f3849d3c548792e87a6153a84927b547b9f0be2e3821cb21ff7018ad23ce966f59121f8b72c508d5ed8e350b95ee47bece0b16821c2096ee598d0378f1f947631bd71dacc2dec2f33b8626e5c6d73cc1991d8a73792b954d3c6605e63 1 12 0x3004006d801c015400c0314005003600001890074076800200e500606c600300d9c000150000c0bc7006037 14 0x4300d02b00204e08404d00f04c01f03c03d01c01b03700903507105d05a05c08903f024031044030006 ∧
  K [358,438,270] ((280 :: (OD7 ++ [])) ++ X0) 16 17 0xa6f20c824cdfdd945f2bd29e226c7552455dac6e182a6d2e18692d9a19bcca37596afec06743feb1944db2b7df308c660f4fd0c89c0e7f8d3fb74eb5a9cf5b7b5a3da95599afaef0a0ed24cb4061a0408ba5df8e7a42719b1600449548d62688b2b0cdea3f034f9b9e80dc940be0827008526f86e824d54ffb63e7f5386a2714819bf91be424b226efba37b17ba78dbf7af581d4d92f7ed72679982d36ce4c358ef94c38181f115421607b1037885a 2 7 0x20000014a00a00b600a00570030009c018010e0000100006005 10 0x4d00102b00204e00604c00403b00300300206c00207900807b00102e002 ∧
  K [438,270] ((358 :: (280 :: (OD7 ++ []))) ++ X0) 96 97 0x95082a8134d2ba0a5548f812f94a930ea98c8ee4185b434246c4f0e2cac55b221b5dd36af977262bb67685734dc1b0747891abc486b3e7905b2bf9873de8d32a906db465a6c8a0f183f47a3cc127aab8d6da2f439bae0f4a9d10e59af3e7ead33e16672168c36e0ad69a923208f148359f7c0801c9afff48bc81ac1e11c263316643e3c67c94ac9b99dacd605243d39a432160ee752feba0cf052aa246bdc284b7fcffab3f4bcc2f1bbb3300ac1f1c22d176429da9c60d8b0b573aafb0929e3a6867a9575b491fb6c3bf4580586a853598326e13a53cbb19a18178184ff8e31f06fcc8e0b0f9ae3d33ee8727ac4c0419558dee4539d797c6bb5eaa24d 1 7 0x3a01000ac008029400201470030011c018060e00004e0006010 6 0x4301004e03c04d00304c01403b00f01c015 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma g4 : K [430,270] ((438 :: (280 :: (OD7 ++ []))) ++ X0) 84 85 0x449614e9411870ec7766050bcf0730f5fe934ee8d20b8c7847d260b8a7535b1a07cd42e659a0d79e6f2a534b800b2fda0f875703152cca7fb058942c23c75acff381f760f904e7e382046548ea9c42443cfac941fe482d43a4186cbb6cf7be1fd35170c1cac7ae1e6e60147ff0fa8b915371e6afd19a280e4a13a2584f45f466d37a4c55052af019dd3709bc8e04f2f4db358c1e7fa334ee0a0b62a3bfb51d27e0c4494826f7db39c5a5e3bb13f46e79a5ce9d8848270d15a6f1f8d8247412a899ab52129756d0a54d3b796c792cdb63dab358723aaa8c88ece3860cb35c315c56152c557499e7b8cae4fae1859e01f5b07702de9b7765a6 1 11 0x7800000d400c00e800600e10000008801800ba00c004900600ba803008d801802ce0000360006011 11 0x3200302b01104e01b04d00b03b01103800801c01c08201101500500c028014009 ∧
  K [304,270] ((430 :: (438 :: (280 :: (OD7 ++ [])))) ++ X0) 36 37 0x9ae9814b56aa10b7bed9ebcf2ed79a88cb959a70bcccbd6c95fe920b38aa3b4538818f9c5df9aacd3f6f1d609c736ba5e96e422fb29e18afe63e2c64993fa1914b381488cb1ad32076e57455c24780d84a935801d9da29016b4b760b4001bf30c96015bcba81050006e845675d6f88461dfdc042e6cc662c1cc0849966b391bbae1d6f4d99b9b7351f5b23ad7eed63f9c1c8de63cf6ec77896b6884fd58bf2825c7083393cd6cb2e1e0be90cad79fdbbb1111ef53f745e27ce4e9df4135bedbe5c4661e7f05fe163b6 2 7 0x34014006800c00250050129803003d8018040e0000040006002 5 0x4300b03200104e01003b002038008 ∧
  K [270] ((304 :: (430 :: (438 :: (280 :: (OD7 ++ []))))) ++ X0) 720 721 0x1217365746c1030bd1c08762ca308901ecf19e5637eaa12ded0f3595bd5616dad2124e194b9f099951e9bb6b216b196b7df668de970eebf3555b6b573d9d194d1f935dff4f47de47d62971c6831b30d3a186807816b0e3d352f0bf2e0bc6bf52d21e2890df0493e371f73793769f01f9e50587c99f130749daa9e5594bceecf3be6f93b7ae0fc8d3f8875a41d35871921d864a4e4da38d5eaf5a9fa83d0686988cc45ac42d70071956077cf43f7917cc1e58707857906cbc0ea8ca171dc34b68f1fbd8bd1d96f9197c57844088543bacadd27d0fbf091d6accc61baf32313d4a0b05f06daaeb42bd199d5e6d6b4204995c80d1d84e3c67a7d54c3176cf5695a3f7b934fc701fe7a1800d9a04affb75a4ca8276241e370e135e9122a4bc4c22f61805a477dcb28229e4577d678e021281ce85484cbc98cc455177a54e747a24cb7fac05ccbb0c9b68f924eb913bf513f5f8ab7213c4b71fc2e7ee5f579e818aaa36f4a68a83668e429d644311e73f1165db 1 7 0x200181a5200c06ed005068a00302a4c018092a00c12a00060ca 6 0x430c102b11604e0e504d0e503b08b038061 ∧
  K [] ((OD6 ++ (OD7 ++ [])) ++ X0) 4 3 0x9f6aff93a468914e4f44fac9577b86875782f6c7978e534ebb33498418e39af18cb121934d2924d47de8865e36296486fc596af43521cafb7bf929a6aeb9b9b7b3f7d437d51dde053f1d51a4377645df40618717289a66781e6a2ddc3a34d9d8eba9b9f07462416f8f12b3994dfc0849802b8e52b327869c29d7ccf1a8db0ebab36527f017aab8b1052687cafb22f3a7e431 0 0 0 0 0 := by decide +kernel

set_option maxRecDepth 20000 in
lemma r0 : reachG [] [] 750 OD7 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r1 : reachG [750] [] 752 O752 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r2 : reachG [754,752,750] [] 270 OA_0 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r3 : reachG [754,752,750] (OA_0 ++ []) 271 OA_1 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r4 : reachG [752,750] (754 :: []) 270 OB_0 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r5 : reachG [752,750] (OB_0 ++ (754 :: [])) 271 OB_1 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r6 : reachG [752,750] (OB_1 ++ (OB_0 ++ (754 :: []))) 272 OB_2 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r7 : reachG [752,750] (OB_2 ++ (OB_1 ++ (OB_0 ++ (754 :: [])))) 273 OB_3 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r8 : reachG [752,750] (OB_3 ++ (OB_2 ++ (OB_1 ++ (OB_0 ++ (754 :: []))))) 274 OB_4 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r9 : reachG [752,750] (OB_4 ++ (OB_3 ++ (OB_2 ++ (OB_1 ++ (OB_0 ++ (754 :: [])))))) 275 OB_5 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r10 : reachG [750] (753 :: (O752 ++ [])) 150 OC_0 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r11 : reachG [750] (OC_0 ++ (753 :: (O752 ++ []))) 151 OC_1 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r12 : reachG [750] (OC_1 ++ (OC_0 ++ (753 :: (O752 ++ [])))) 152 OC_2 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r13 : reachG [750] (OC_2 ++ (OC_1 ++ (OC_0 ++ (753 :: (O752 ++ []))))) 153 OC_3 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r14 : reachG [750] (OC_3 ++ (OC_2 ++ (OC_1 ++ (OC_0 ++ (753 :: (O752 ++ [])))))) 154 OC_4 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r15 : reachG [750] (OC_4 ++ (OC_3 ++ (OC_2 ++ (OC_1 ++ (OC_0 ++ (753 :: (O752 ++ []))))))) 155 OC_5 = true := by decide +kernel
set_option maxRecDepth 20000 in
lemma r16 : reachG [] (OD7 ++ []) 270 OD6 = true := by decide +kernel

lemma root_claim : Claim [] ([] ++ X0) :=
  (peelG X0_closed r0
  (peelG X0_closed r1
  (branch 754
  (peelG X0_closed r2
  (branch 438
  (branch 242
  (branch 298
  (E g0.1)
  (E g0.2.1))
  (branch 284
  (E g0.2.2.1)
  (E g0.2.2.2.1)))
  (branch 150
  (branch 322
  (E g0.2.2.2.2.1)
  (E g0.2.2.2.2.2.1))
  (branch 312
  (E g0.2.2.2.2.2.2.1)
  (E g0.2.2.2.2.2.2.2.1))))
  (peelG X0_closed r3
  (E g0.2.2.2.2.2.2.2.2.1)
  (E g0.2.2.2.2.2.2.2.2.2.1)))
  (peelG X0_closed r4
  (branch 438
  (branch 316
  (branch 354
  (E g0.2.2.2.2.2.2.2.2.2.2.1)
  (E g0.2.2.2.2.2.2.2.2.2.2.2))
  (branch 284
  (E g1.1)
  (E g1.2.1)))
  (branch 174
  (branch 306
  (E g1.2.2.1)
  (E g1.2.2.2.1))
  (branch 310
  (E g1.2.2.2.2.1)
  (E g1.2.2.2.2.2.1))))
  (peelG X0_closed r5
  (E g1.2.2.2.2.2.2.1)
  (peelG X0_closed r6
  (E g1.2.2.2.2.2.2.2.1)
  (peelG X0_closed r7
  (E g1.2.2.2.2.2.2.2.2.1)
  (peelG X0_closed r8
  (E g1.2.2.2.2.2.2.2.2.2.1)
  (peelG X0_closed r9
  (E g1.2.2.2.2.2.2.2.2.2.2.1)
  (E g1.2.2.2.2.2.2.2.2.2.2.2))))))))
  (branch 753
  (E g2.1)
  (peelG X0_closed r10
  (branch 278
  (branch 302
  (branch 280
  (E g2.2.1)
  (E g2.2.2.1))
  (branch 274
  (E g2.2.2.2.1)
  (branch 328
  (E g2.2.2.2.2.1)
  (E g2.2.2.2.2.2.1))))
  (branch 424
  (branch 342
  (E g2.2.2.2.2.2.2.1)
  (branch 258
  (E g2.2.2.2.2.2.2.2.1)
  (E g2.2.2.2.2.2.2.2.2.1)))
  (branch 242
  (branch 246
  (E g2.2.2.2.2.2.2.2.2.2.1)
  (E g2.2.2.2.2.2.2.2.2.2.2.1))
  (branch 262
  (branch 426
  (E g2.2.2.2.2.2.2.2.2.2.2.2)
  (E g3.1))
  (branch 166
  (E g3.2.1)
  (E g3.2.2.1))))))
  (peelG X0_closed r11
  (E g3.2.2.2.1)
  (peelG X0_closed r12
  (E g3.2.2.2.2.1)
  (peelG X0_closed r13
  (E g3.2.2.2.2.2.1)
  (peelG X0_closed r14
  (E g3.2.2.2.2.2.2.1)
  (peelG X0_closed r15
  (E g3.2.2.2.2.2.2.2.1)
  (E g3.2.2.2.2.2.2.2.2.1)))))))))
  (peelG X0_closed r16
  (branch 280
  (E g3.2.2.2.2.2.2.2.2.2.1)
  (branch 438
  (branch 358
  (E g3.2.2.2.2.2.2.2.2.2.2.1)
  (E g3.2.2.2.2.2.2.2.2.2.2.2))
  (branch 430
  (E g4.1)
  (branch 304
  (E g4.2.1)
  (E g4.2.2.1)))))
  (E g4.2.2.2)))

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H4

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1_H4 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro N d b bd rev tri anti isl fit gr has av
  have h : Hyp d b := by
    refine ⟨bd, ?_, tri, anti, isl, fit, fun x => (gr x).trans (by decide +kernel)⟩
    intro x y hxy
    have h1 := rev x y hxy
    have h2 := bd x y hxy
    have h3 := bd y x hxy.symm
    omega
  obtain ⟨c, hc⟩ := conf h
  have av0 : ∀ v ∈ X0, ∀ x, c.ix x ≠ v :=
    avoid h hc (C := [17053923, 17184993, 18364551, 25704519, 25442403, 25966659, 18626691, 8797281, 17316039, 12860451, 17578179, 25573473]) (by decide +kernel) av
  have key : N < LIM := root_claim N c (fun f hf => by simp at hf) av0
  rw [show LIM = 58 by decide +kernel] at key
  omega
