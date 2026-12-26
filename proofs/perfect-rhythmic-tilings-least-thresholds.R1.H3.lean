import OMAReductions.R_perfect_rhythmic_tilings_least_thresholds_R1

-- Step perfect-rhythmic-tilings-least-thresholds.R1.H3: hypothesis H3 of reduction perfect-rhythmic-tilings-least-thresholds.R1
-- Credit: @s-d-h
-- H3 := ¬ HasPerfectRhythmicTiling 4 14

namespace H3Proof
open OMA.S_perfect_rhythmic_tilings_least_thresholds

def FULL56 : Nat := 0xffffffffffffff
def M4_0 : Nat := 0x11111111111111
def M4_1 : Nat := 0x22222222222222
def M4_2 : Nat := 0x44444444444444
def M4_3 : Nat := 0x88888888888888

def tbit (n k : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight n k) 1) 1

def pop14Go : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, v, acc => pop14Go k (Nat.shiftRight v 4) (Nat.add acc (Nat.land v 1))

def pop14Fast (v : Nat) : Nat :=
  let v1 := Nat.add v (Nat.shiftRight v 32)
  let v2 := Nat.add v1 (Nat.shiftRight v1 16)
  let v3 := Nat.add v2 (Nat.shiftRight v2 8)
  let v4 := Nat.add v3 (Nat.shiftRight v3 4)
  Nat.land v4 15

def diffAbs (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => Nat.sub b a
  | false => Nat.sub a b

def loop2 (m2c oc rem nev rm4 a_m2 a_odd min2 : Nat) : Nat → Bool
  | 0 => true
  | j' + 1 =>
    let rm2 := Nat.add min2 j'
    match Nat.ble rm2 a_m2 with
    | false => loop2 m2c oc rem nev rm4 a_m2 a_odd min2 j'
    | true =>
    match Nat.beq (Nat.land (Nat.add m2c rm2) 1) 0 with
    | false => loop2 m2c oc rem nev rm4 a_m2 a_odd min2 j'
    | true =>
    match Nat.beq (Nat.land (Nat.sub (Nat.add rm2 rm4) nev) 1) 0 with
    | false => loop2 m2c oc rem nev rm4 a_m2 a_odd min2 j'
    | true =>
    match Nat.ble (Nat.add rm4 rm2) rem with
    | false => loop2 m2c oc rem nev rm4 a_m2 a_odd min2 j'
    | true =>
      let ro := Nat.sub rem (Nat.add rm4 rm2)
      match Nat.ble ro a_odd with
      | false => loop2 m2c oc rem nev rm4 a_m2 a_odd min2 j'
      | true =>
      match Nat.beq (Nat.land (Nat.add oc ro) 1) 0 with
      | true => false
      | false => loop2 m2c oc rem nev rm4 a_m2 a_odd min2 j'

def loop4 (m4c m2c oc rem nm4 nev a_m4 a_m2 a_odd : Nat) : Nat → Bool
  | 0 => true
  | k' + 1 =>
    let rm4 := Nat.add nm4 (Nat.shiftLeft k' 1)
    match Nat.ble rm4 a_m4 with
    | false => loop4 m4c m2c oc rem nm4 nev a_m4 a_m2 a_odd k'
    | true =>
    match Nat.beq (Nat.land (Nat.add m4c rm4) 1) 0 with
    | false => loop4 m4c m2c oc rem nm4 nev a_m4 a_m2 a_odd k'
    | true =>
      let min2 := match Nat.ble nev rm4 with | true => 0 | false => Nat.sub nev rm4
      match loop2 m2c oc rem nev rm4 a_m2 a_odd min2 (Nat.add a_m2 1) with
      | true => loop4 m4c m2c oc rem nm4 nev a_m4 a_m2 a_odd k'
      | false => false

def isActiveD (uncov dused d0 cur : Nat) : Bool :=
  match tbit dused cur with
  | true => false
  | false =>
    let st0 := Nat.land (Nat.land uncov (Nat.shiftRight uncov cur))
                        (Nat.land (Nat.shiftRight uncov (Nat.mul 2 cur)) (Nat.shiftRight uncov (Nat.mul 3 cur)))
    let st := match Nat.ble cur d0 with
      | true => Nat.land st0 (Nat.xor FULL56 (Nat.shiftLeft 1 (Nat.sub 55 (Nat.mul 3 cur))))
      | false => st0
    !(Nat.beq st 0)

def scanD (uncov dused rem oc m2c m4c d0 d02 d13 dev : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, a_odd, a_m2, a_m4 =>
    match Nat.ble rem (Nat.add (Nat.add a_odd a_m2) a_m4) with
    | false => true
    | true =>
      let nm4 := Nat.add (Nat.shiftRight d02 2) (Nat.shiftRight d13 2)
      let nev := Nat.shiftRight dev 2
      match Nat.ble nm4 a_m4 with
      | false => true
      | true =>
      match Nat.ble nev (Nat.add a_m2 a_m4) with
      | false => true
      | true => loop4 m4c m2c oc rem nm4 nev a_m4 a_m2 a_odd (Nat.add a_m4 1)
  | d' + 1, a_odd, a_m2, a_m4 =>
    let cur := Nat.add d' 1
    match isActiveD uncov dused d0 cur with
    | false => scanD uncov dused rem oc m2c m4c d0 d02 d13 dev d' a_odd a_m2 a_m4
    | true =>
      match Nat.beq (Nat.land cur 1) 1 with
      | true => scanD uncov dused rem oc m2c m4c d0 d02 d13 dev d' (Nat.add a_odd 1) a_m2 a_m4
      | false =>
        match Nat.beq (Nat.land cur 3) 2 with
        | true => scanD uncov dused rem oc m2c m4c d0 d02 d13 dev d' a_odd (Nat.add a_m2 1) a_m4
        | false => scanD uncov dused rem oc m2c m4c d0 d02 d13 dev d' a_odd a_m2 (Nat.add a_m4 1)

def checkMod4 (uncov dused rem oc m2c m4c d0 : Nat) : Bool :=
  let c0 := pop14Fast (Nat.land uncov M4_0)
  let c1 := pop14Fast (Nat.shiftRight (Nat.land uncov M4_1) 1)
  let c2 := pop14Fast (Nat.shiftRight (Nat.land uncov M4_2) 2)
  let c3 := pop14Fast (Nat.shiftRight (Nat.land uncov M4_3) 3)
  let d02 := diffAbs c0 c2
  let d13 := diffAbs c1 c3
  let dev := diffAbs (Nat.add c0 c2) (Nat.add c1 c3)
  match Nat.beq (Nat.land d02 3) 0 with
  | false => true
  | true =>
  match Nat.beq (Nat.land d13 3) 0 with
  | false => true
  | true =>
  match Nat.beq (Nat.land dev 3) 0 with
  | false => true
  | true =>
    let u_odd := Nat.sub 9 oc
    let u_m2 := Nat.sub 5 m2c
    let u_m4 := Nat.sub 4 m4c
    let nm4 := Nat.add (Nat.shiftRight d02 2) (Nat.shiftRight d13 2)
    let nev := Nat.shiftRight dev 2
    match Nat.ble nm4 u_m4 with
    | false => true
    | true =>
    match Nat.ble nev (Nat.add u_m2 u_m4) with
    | false => true
    | true =>
    match loop4 m4c m2c oc rem nm4 nev u_m4 u_m2 u_odd (Nat.add u_m4 1) with
    | true => true
    | false => scanD uncov dused rem oc m2c m4c d0 d02 d13 dev 18 0 0 0

inductive CStream where
  | mk (w k : Nat) (rest : List Nat)

def popOp : CStream → Option (Nat × CStream)
  | CStream.mk w (k' + 1) rest => some (Nat.land w 63, CStream.mk (Nat.shiftRight w 6) k' rest)
  | CStream.mk _ 0 [] => none
  | CStream.mk _ 0 (w' :: rs) => some (Nat.land w' 63, CStream.mk (Nat.shiftRight w' 6) 19 rs)

def remD (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => match Nat.beq x y with | true => ys | false => y :: remD x ys

def unusedDList (dused : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | d' + 1, acc =>
    let cur := Nat.add d' 1
    match tbit dused cur with
    | true => unusedDList dused d' acc
    | false => unusedDList dused d' (cur :: acc)

def stepChildL (f : Nat → Nat → List Nat → Nat → Nat → Nat → Nat → CStream → Option CStream)
    (used dused : Nat) (ds : List Nat) (rem oc m2c m4c d0 d a a1 a2 a3 : Nat) (st0 : CStream) : Option CStream :=
  match Nat.beq a3 55 with
  | true =>
    match Nat.ble d d0 with
    | true => some st0
    | false =>
      let m := Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 a1))
                       (Nat.lor (Nat.shiftLeft 1 a2) (Nat.shiftLeft 1 a3))
      let noc := match Nat.beq (Nat.land d 1) 1 with | true => Nat.add oc 1 | false => oc
      let nm2 := match Nat.beq (Nat.land d 3) 2 with | true => Nat.add m2c 1 | false => m2c
      let nm4 := match Nat.beq (Nat.land d 3) 0 with | true => Nat.add m4c 1 | false => m4c
      f (Nat.lor used m) (Nat.lor dused (Nat.shiftLeft 1 d)) (remD d ds) (Nat.sub rem 1) noc nm2 nm4 st0
  | false =>
    let m := Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 a1))
                     (Nat.lor (Nat.shiftLeft 1 a2) (Nat.shiftLeft 1 a3))
    let noc := match Nat.beq (Nat.land d 1) 1 with | true => Nat.add oc 1 | false => oc
    let nm2 := match Nat.beq (Nat.land d 3) 2 with | true => Nat.add m2c 1 | false => m2c
    let nm4 := match Nat.beq (Nat.land d 3) 0 with | true => Nat.add m4c 1 | false => m4c
    f (Nat.lor used m) (Nat.lor dused (Nat.shiftLeft 1 d)) (remD d ds) (Nat.sub rem 1) noc nm2 nm4 st0

def goDList (f : Nat → Nat → List Nat → Nat → Nat → Nat → Nat → CStream → Option CStream)
    (used dused : Nat) (allDs : List Nat) (rem oc m2c m4c d0 op : Nat) : List Nat → CStream → Option CStream
  | [], st => some st
  | d :: suf, st =>
    let d2 := Nat.shiftLeft d 1
    let d3 := Nat.add d2 d
    let s1 :=
      match Nat.ble 56 (Nat.add op d3) with
      | true => some st
      | false =>
        let a1 := Nat.add op d
        match tbit used a1 with
        | true => some st
        | false =>
        let a2 := Nat.add op d2
        match tbit used a2 with
        | true => some st
        | false =>
        let a3 := Nat.add op d3
        match tbit used a3 with
        | true => some st
        | false => stepChildL f used dused allDs rem oc m2c m4c d0 d op a1 a2 a3 st
    match s1 with
    | none => none
    | some st1 =>
    let s2 :=
      match Nat.ble d op with
      | false => some st1
      | true =>
      match Nat.ble 56 (Nat.add op d2) with
      | true => some st1
      | false =>
        let a := Nat.sub op d
        match tbit used a with
        | true => some st1
        | false =>
        let a2 := Nat.add op d
        match tbit used a2 with
        | true => some st1
        | false =>
        let a3 := Nat.add op d2
        match tbit used a3 with
        | true => some st1
        | false => stepChildL f used dused allDs rem oc m2c m4c d0 d a op a2 a3 st1
    match s2 with
    | none => none
    | some st2 =>
    let s3 :=
      match Nat.ble d2 op with
      | false => some st2
      | true =>
      match Nat.ble 56 (Nat.add op d) with
      | true => some st2
      | false =>
        let a := Nat.sub op d2
        match tbit used a with
        | true => some st2
        | false =>
        let a1 := Nat.sub op d
        match tbit used a1 with
        | true => some st2
        | false =>
        let a3 := Nat.add op d
        match tbit used a3 with
        | true => some st2
        | false => stepChildL f used dused allDs rem oc m2c m4c d0 d a a1 op a3 st2
    match s3 with
    | none => none
    | some st3 =>
    let s4 :=
      match Nat.ble d3 op with
      | false => some st3
      | true =>
        let a := Nat.sub op d3
        match tbit used a with
        | true => some st3
        | false =>
        let a1 := Nat.sub op d2
        match tbit used a1 with
        | true => some st3
        | false =>
        let a2 := Nat.sub op d
        match tbit used a2 with
        | true => some st3
        | false => stepChildL f used dused allDs rem oc m2c m4c d0 d a a1 a2 op st3
    match s4 with
    | none => none
    | some st4 => goDList f used dused allDs rem oc m2c m4c d0 op suf st4

def checkCert (d0 : Nat) : Nat → Nat → Nat → List Nat → Nat → Nat → Nat → Nat → CStream → Option CStream
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, used, dused, ds, rem, oc, m2c, m4c, s =>
    match Nat.beq rem 0 with
    | true => none
    | false =>
      match popOp s with
      | none => none
      | some (op, s1) =>
        match Nat.beq op 56 with
        | true =>
          match checkMod4 (Nat.xor FULL56 used) dused rem oc m2c m4c d0 with
          | true => some s1
          | false => none
        | false =>
          match Nat.ble 56 op with
          | true => none
          | false =>
          match tbit used op with
          | true => none
          | false => goDList (checkCert d0 fuel) used dused ds rem oc m2c m4c d0 op ds s1

/-! ## Raw Nat bridge lemmas -/

theorem raw_add (a b : Nat) : Nat.add a b = a + b := rfl
theorem raw_sub (a b : Nat) : Nat.sub a b = a - b := rfl
theorem raw_mul (a b : Nat) : Nat.mul a b = a * b := rfl
theorem raw_land (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem raw_lor (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem raw_xor (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem raw_shl (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem raw_shr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem raw_beq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · have hne : a ≠ b := fun heq => by subst heq; rw [Nat.beq_refl] at h; exact Bool.false_ne_true h.symm
    simp [hne]
  · simp [Nat.beq_eq.mp h]
theorem raw_ble (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · have hgt : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.false_ne_true h.symm
    simp [hgt]
  · simp [Nat.ble_eq.mp h]
theorem raw_land1 (n : Nat) : n &&& 1 = n % 2 := Nat.and_one_is_mod n
theorem raw_land3 (n : Nat) : n &&& 3 = n % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 2

theorem tbit_eq (n k : Nat) : tbit n k = n.testBit k := by
  rw [tbit, raw_beq, raw_land, raw_shr, raw_land1, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
  rcases (show (n >>> k) % 2 = 0 ∨ (n >>> k) % 2 = 1 by omega) with h | h <;> simp [h]

theorem testBit_shl1 (k x : Nat) : (1 <<< k).testBit x = decide (x = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k ≤ x
  · simp only [ge_iff_le, h, decide_true, Bool.true_and]
    cases hd : x - k with
    | zero => simp [show x = k by omega]
    | succ m =>
      have hne : x ≠ k := by omega
      have htb : (1 : Nat).testBit (m + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
        have hdiv : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv]; rfl
      simp [hne, htb]
  · simp [h, show x ≠ k by omega]

/-! ## Soundness proof -/

def prog0 (a d : ℕ) : Finset ℕ := (Finset.range 4).image (fun r => a + r * d)

theorem mem_prog0 {a d x : ℕ} : x ∈ prog0 a d ↔ ∃ r < 4, a + r * d = x := by
  simp [prog0]

structure Tiling0 where
  a : Fin 14 → ℕ
  d : Fin 14 → ℕ
  hpos : ∀ i, 1 ≤ d i
  hbd : ∀ i, a i + 3 * d i < 56
  hinj : Function.Injective d
  hdisj : Pairwise fun i j => Disjoint (prog0 (a i) (d i)) (prog0 (a j) (d j))
  hcov : Finset.univ.biUnion (fun i => prog0 (a i) (d i)) = Finset.range 56
  i0 : Fin 14
  ha0 : a i0 = 0
  hsym : ∀ i, a i + 3 * d i = 55 → d i0 < d i

theorem tiling0_of_has (h : HasPerfectRhythmicTiling 4 14) : Nonempty Tiling0 := by
  rcases h with ⟨a, d, hpos, hinj, hdisj, hcov⟩
  have hmemIcc : ∀ i x, x ∈ progression 4 (a i) (d i) → 1 ≤ x ∧ x ≤ 56 := by
    intro i x hx
    have : x ∈ Finset.Icc 1 (4 * 14) := hcov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    exact Finset.mem_Icc.mp this
  have ha1 : ∀ i, 1 ≤ a i := fun i =>
    (hmemIcc i (a i) (by
      simp only [progression, Finset.mem_image, Finset.mem_range]
      exact ⟨0, by omega, by simp⟩)).1
  have habd : ∀ i, a i + 3 * d i ≤ 56 := fun i =>
    (hmemIcc i (a i + 3 * d i) (by
      simp only [progression, Finset.mem_image, Finset.mem_range]
      exact ⟨3, by omega, rfl⟩)).2
  let a' : Fin 14 → ℕ := fun i => a i - 1
  have ha'_def : ∀ i, a' i = a i - 1 := fun _ => rfl
  have hmem0 : ∀ i x, x ∈ prog0 (a' i) (d i) ↔ x + 1 ∈ progression 4 (a i) (d i) := by
    intro i x
    simp only [mem_prog0, progression, Finset.mem_image, Finset.mem_range]
    have h1 := ha1 i; have h2 := ha'_def i
    constructor <;> (rintro ⟨r, hr, hrx⟩; exact ⟨r, hr, by omega⟩)
  have hdisj' : Pairwise fun i j => Disjoint (prog0 (a' i) (d i)) (prog0 (a' j) (d j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Finset.disjoint_left.mp (hdisj hij) ((hmem0 i x).mp hxi) ((hmem0 j x).mp hxj)
  have hcov' : Finset.univ.biUnion (fun i => prog0 (a' i) (d i)) = Finset.range 56 := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, hmem0]
    have : (∃ i, x + 1 ∈ progression 4 (a i) (d i)) ↔ x + 1 ∈ Finset.Icc 1 (4 * 14) := by
      rw [← hcov]; simp
    rw [this, Finset.mem_Icc]; omega
  have hbd' : ∀ i, a' i + 3 * d i < 56 := fun i => by
    have := ha1 i; have := habd i; have := ha'_def i; omega
  have h0cov : 0 ∈ Finset.univ.biUnion (fun i => prog0 (a' i) (d i)) := by rw [hcov']; simp
  obtain ⟨i0, -, hi0⟩ := Finset.mem_biUnion.mp h0cov
  have hai0 : a' i0 = 0 := by
    obtain ⟨r, hr, hrx⟩ := mem_prog0.mp hi0; have := hpos i0; omega
  have h55cov : 55 ∈ Finset.univ.biUnion (fun i => prog0 (a' i) (d i)) := by rw [hcov']; simp
  obtain ⟨i55, -, hi55⟩ := Finset.mem_biUnion.mp h55cov
  have hai55 : a' i55 + 3 * d i55 = 55 := by
    obtain ⟨r, hr, hrx⟩ := mem_prog0.mp hi55
    have h1 := hpos i55; have h2 := hbd' i55
    interval_cases r <;> omega
  have hne : i0 ≠ i55 := by intro heq; subst heq; omega
  have hdne : d i0 ≠ d i55 := fun h => hne (hinj h)
  rcases Nat.lt_or_gt_of_ne hdne with hlt | hgt
  · refine ⟨⟨a', d, hpos, hbd', hinj, hdisj', hcov', i0, hai0, ?_⟩⟩
    intro i hi
    have hmem : 55 ∈ prog0 (a' i) (d i) := mem_prog0.mpr ⟨3, by omega, hi⟩
    have : i = i55 := by
      by_contra hne'
      exact Finset.disjoint_left.mp (hdisj' hne') hmem hi55
    subst this; exact hlt
  · let ar : Fin 14 → ℕ := fun i => 55 - (a' i + 3 * d i)
    have har_def : ∀ i, ar i = 55 - (a' i + 3 * d i) := fun _ => rfl
    have hmemr : ∀ i x, x ∈ prog0 (ar i) (d i) ↔ x < 56 ∧ 55 - x ∈ prog0 (a' i) (d i) := by
      intro i x
      have hbi := hbd' i; have hari := har_def i
      simp only [mem_prog0]
      constructor
      · rintro ⟨r, hr, hrx⟩
        have hle : r * d i ≤ 3 * d i := Nat.mul_le_mul_right (d i) (by omega)
        have h1 : (3 - r) * d i + r * d i = 3 * d i := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        exact ⟨by omega, 3 - r, by omega, by omega⟩
      · rintro ⟨hx, r, hr, hrx⟩
        have h1 : (3 - r) * d i + r * d i = 3 * d i := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        exact ⟨3 - r, by omega, by omega⟩
    have hdisjr : Pairwise fun i j => Disjoint (prog0 (ar i) (d i)) (prog0 (ar j) (d j)) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact Finset.disjoint_left.mp (hdisj' hij) ((hmemr i x).mp hxi).2 ((hmemr j x).mp hxj).2
    have hcovr : Finset.univ.biUnion (fun i => prog0 (ar i) (d i)) = Finset.range 56 := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, hmemr]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        have hmem : 55 - x ∈ Finset.univ.biUnion (fun i => prog0 (a' i) (d i)) := by
          rw [hcov', Finset.mem_range]; omega
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hmem
        exact ⟨i, hx, hi⟩
    refine ⟨⟨ar, d, hpos, fun i => by have := hbd' i; have := har_def i; omega,
      hinj, hdisjr, hcovr, i55, by simp [ar, hai55], ?_⟩⟩
    intro i hi
    have h55r : 55 ∈ prog0 (ar i0) (d i0) := by
      rw [hmemr]; exact ⟨by omega, by simpa using hi0⟩
    have hmem : 55 ∈ prog0 (ar i) (d i) := mem_prog0.mpr ⟨3, by omega, hi⟩
    have : i = i0 := by
      by_contra hne'
      exact Finset.disjoint_left.mp (hdisjr hne') hmem h55r
    subst this; exact hgt

/-! ### Residue-class counting & (C_4) parity -/

theorem sum_prog0 (a d : ℕ) (hd : 1 ≤ d) :
    (prog0 a d).sum id = 4 * a + 6 * d := by
  rw [prog0, Finset.sum_image]
  · simp [Finset.sum_range_succ]; omega
  · intro x _ y _ hxy
    dsimp only at hxy
    have : x * d = y * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd this

theorem prog0_filter_mod4 (a d r : ℕ) (hd : 1 ≤ d) (hr : r < 4) :
    ((prog0 a d).filter (fun x => x % 4 = r)).card =
      if d % 2 = 1 then 1
      else if d % 4 = 2 then (if a % 2 = r % 2 then 2 else 0)
      else (if a % 4 = r then 4 else 0) := by
  have hcard : ((Finset.range 4).image (fun j => a + j * d)).filter (fun x => x % 4 = r) =
      ((Finset.range 4).filter (fun j => (a + j * d) % 4 = r)).image (fun j => a + j * d) := by
    ext x; simp; aesop
  rw [prog0, hcard, Finset.card_image_of_injOn]
  · have h4 : Finset.range 4 = {0, 1, 2, 3} := by decide
    rw [h4]
    have hsum : (({0, 1, 2, 3} : Finset ℕ).filter (fun j => (a + j * d) % 4 = r)).card =
        (if (a + 0 * d) % 4 = r then 1 else 0) +
        (if (a + 1 * d) % 4 = r then 1 else 0) +
        (if (a + 2 * d) % 4 = r then 1 else 0) +
        (if (a + 3 * d) % 4 = r then 1 else 0) := by
      simp only [Finset.filter_insert, Finset.filter_singleton]
      repeat (split_ifs <;> simp_all)
    rw [hsum]
    have ha4 : a % 4 < 4 := Nat.mod_lt _ (by omega)
    have hd4 : d % 4 < 4 := Nat.mod_lt _ (by omega)
    have h0 : (a + 0 * d) % 4 = a % 4 := by omega
    have h1 : (a + 1 * d) % 4 = (a % 4 + d % 4) % 4 := by omega
    have h2 : (a + 2 * d) % 4 = (a % 4 + 2 * (d % 4)) % 4 := by omega
    have h3 : (a + 3 * d) % 4 = (a % 4 + 3 * (d % 4)) % 4 := by omega
    have ha2 : a % 2 = (a % 4) % 2 := by omega
    have hd2 : d % 2 = (d % 4) % 2 := by omega
    rw [h0, h1, h2, h3, ha2, hd2]
    generalize a % 4 = a4 at ha4 ⊢
    generalize d % 4 = d4 at hd4 ⊢
    interval_cases r <;> interval_cases a4 <;> interval_cases d4 <;> decide
  · intro x _ y _ hxy
    dsimp only at hxy
    have : x * d = y * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd this

theorem mod4_counts (T : Tiling0) (J : Finset (Fin 14)) (r : ℕ) (hr : r < 4) :
    ((J.biUnion (fun i => prog0 (T.a i) (T.d i))).filter (fun x => x % 4 = r)).card =
      (J.filter (fun i => T.d i % 2 = 1)).card +
      2 * (J.filter (fun i => T.d i % 4 = 2 ∧ T.a i % 2 = r % 2)).card +
      4 * (J.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = r)).card := by
  have hfilt : (J.biUnion (fun i => prog0 (T.a i) (T.d i))).filter (fun x => x % 4 = r) =
      J.biUnion (fun i => (prog0 (T.a i) (T.d i)).filter (fun x => x % 4 = r)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
  rw [hfilt, Finset.card_biUnion]
  · simp_rw [prog0_filter_mod4 _ _ r (T.hpos _) hr]
    clear hfilt
    induction J using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ih]
      simp only [Finset.filter_insert]
      have h1 : j ∉ s.filter (fun i => T.d i % 2 = 1) := fun h => hj (Finset.mem_filter.mp h).1
      have h2 : j ∉ s.filter (fun i => T.d i % 4 = 2 ∧ T.a i % 2 = r % 2) := fun h => hj (Finset.mem_filter.mp h).1
      have h3 : j ∉ s.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = r) := fun h => hj (Finset.mem_filter.mp h).1
      by_cases hd1 : T.d j % 2 = 1
      · have hd2 : ¬ T.d j % 4 = 2 := by omega
        have hd0 : ¬ T.d j % 4 = 0 := by omega
        simp only [hd1, hd2, hd0, false_and, ↓reduceIte, Finset.card_insert_of_notMem h1]; omega
      · by_cases hd2 : T.d j % 4 = 2
        · by_cases ha2 : T.a j % 2 = r % 2
          · simp only [hd1, hd2, ha2, and_self, Nat.reduceEqDiff, false_and, ↓reduceIte, Finset.card_insert_of_notMem h2]; omega
          · simp only [hd1, hd2, ha2, and_false, Nat.reduceEqDiff, false_and, ↓reduceIte]; omega
        · have hd0 : T.d j % 4 = 0 := by omega
          by_cases ha4 : T.a j % 4 = r
          · simp only [hd1, hd0, ha4, and_self, Nat.reduceEqDiff, false_and, ↓reduceIte, Finset.card_insert_of_notMem h3]; omega
          · simp only [hd1, hd0, ha4, and_false, Nat.reduceEqDiff, false_and, ↓reduceIte]; omega
  · intro i _ j _ hij
    exact Finset.disjoint_filter_filter (T.hdisj hij)

theorem card_split4 (T : Tiling0) (s : Finset (Fin 14)) :
    (s.filter (fun i => T.d i % 4 = 0)).card =
      (s.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = 0)).card +
      (s.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = 1)).card +
      (s.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = 2)).card +
      (s.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = 3)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.filter_insert]
    have hni : ∀ P : Fin 14 → Prop, [DecidablePred P] → j ∉ s.filter P := fun P _ h => hj (Finset.mem_filter.mp h).1
    by_cases hd : T.d j % 4 = 0
    · have ha4 : T.a j % 4 < 4 := Nat.mod_lt _ (by omega)
      rcases (show T.a j % 4 = 0 ∨ T.a j % 4 = 1 ∨ T.a j % 4 = 2 ∨ T.a j % 4 = 3 by omega) with h | h | h | h
      · simp only [hd, h, true_and, ↓reduceIte, Nat.reduceEqDiff, Finset.card_insert_of_notMem (hni _)]; omega
      · simp only [hd, h, true_and, ↓reduceIte, Nat.reduceEqDiff, Finset.card_insert_of_notMem (hni _)]; omega
      · simp only [hd, h, true_and, ↓reduceIte, Nat.reduceEqDiff, Finset.card_insert_of_notMem (hni _)]; omega
      · simp only [hd, h, true_and, ↓reduceIte, Nat.reduceEqDiff, Finset.card_insert_of_notMem (hni _)]; omega
    · simp only [hd, false_and, ↓reduceIte]; exact ih

theorem card_split2 (T : Tiling0) (s : Finset (Fin 14)) :
    (s.filter (fun i => T.d i % 4 = 2)).card =
      (s.filter (fun i => T.d i % 4 = 2 ∧ T.a i % 2 = 0)).card +
      (s.filter (fun i => T.d i % 4 = 2 ∧ T.a i % 2 = 1)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.filter_insert]
    have hni : ∀ P : Fin 14 → Prop, [DecidablePred P] → j ∉ s.filter P := fun P _ h => hj (Finset.mem_filter.mp h).1
    by_cases hd : T.d j % 4 = 2
    · rcases (show T.a j % 2 = 0 ∨ T.a j % 2 = 1 by omega) with h | h
      · simp only [hd, h, true_and, ↓reduceIte, Nat.reduceEqDiff, Finset.card_insert_of_notMem (hni _)]; omega
      · simp only [hd, h, true_and, ↓reduceIte, Nat.reduceEqDiff, Finset.card_insert_of_notMem (hni _)]; omega
    · simp only [hd, false_and, ↓reduceIte]; exact ih

theorem card_split_d (T : Tiling0) (s : Finset (Fin 14)) :
    (s.filter (fun i => T.d i % 4 = 0)).card +
    (s.filter (fun i => T.d i % 4 = 2)).card +
    (s.filter (fun i => T.d i % 2 = 1)).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.filter_insert, Finset.card_insert_of_notMem hj]
    have hni : ∀ P : Fin 14 → Prop, [DecidablePred P] → j ∉ s.filter P := fun P _ h => hj (Finset.mem_filter.mp h).1
    by_cases h1 : T.d j % 2 = 1
    · have h0 : ¬ T.d j % 4 = 0 := by omega
      have h2 : ¬ T.d j % 4 = 2 := by omega
      simp only [h1, h0, h2, ↓reduceIte, Finset.card_insert_of_notMem (hni _)]; omega
    · by_cases h2 : T.d j % 4 = 2
      · simp only [h1, h2, Nat.reduceEqDiff, ↓reduceIte, Finset.card_insert_of_notMem (hni _)]; omega
      · have h0 : T.d j % 4 = 0 := by omega
        simp only [h1, h0, Nat.reduceEqDiff, ↓reduceIte, Finset.card_insert_of_notMem (hni _)]; omega

theorem global_parity (T : Tiling0) :
    (Finset.univ.filter (fun i => T.d i % 2 = 1)).card % 2 = 0 ∧
    (Finset.univ.filter (fun i => T.d i % 4 = 2)).card % 2 = 0 ∧
    (Finset.univ.filter (fun i => T.d i % 4 = 0)).card % 2 = 0 := by
  have hsum : (Finset.range 56).sum id = 1540 := by decide
  rw [← T.hcov, Finset.sum_biUnion (fun i _ j _ hij => T.hdisj hij)] at hsum
  simp_rw [sum_prog0 _ _ (T.hpos _)] at hsum
  have hsum2 : 4 * (∑ i, T.a i) + 6 * (∑ i, T.d i) = 1540 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact hsum
  have hodd_sum : ∀ s : Finset (Fin 14), (∑ i ∈ s, T.d i) % 2 = (s.filter (fun i => T.d i % 2 = 1)).card % 2 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.filter_insert]
      have hni : j ∉ s.filter (fun i => T.d i % 2 = 1) := fun h => hj (Finset.mem_filter.mp h).1
      by_cases h1 : T.d j % 2 = 1
      · simp only [h1, ↓reduceIte, Finset.card_insert_of_notMem hni]; omega
      · simp only [h1, ↓reduceIte]; omega
  have hodd : (Finset.univ.filter (fun i => T.d i % 2 = 1)).card % 2 = 0 := by
    have := hodd_sum Finset.univ; omega
  have hc0 := mod4_counts T Finset.univ 0 (by omega)
  have hc1 := mod4_counts T Finset.univ 1 (by omega)
  have hc2 := mod4_counts T Finset.univ 2 (by omega)
  have hc3 := mod4_counts T Finset.univ 3 (by omega)
  rw [T.hcov] at hc0 hc1 hc2 hc3
  have hr0 : ((Finset.range 56).filter (fun x => x % 4 = 0)).card = 14 := by decide
  have hr1 : ((Finset.range 56).filter (fun x => x % 4 = 1)).card = 14 := by decide
  have hr2 : ((Finset.range 56).filter (fun x => x % 4 = 2)).card = 14 := by decide
  have hr3 : ((Finset.range 56).filter (fun x => x % 4 = 3)).card = 14 := by decide
  rw [hr0] at hc0; rw [hr1] at hc1; rw [hr2] at hc2; rw [hr3] at hc3
  norm_num at hc0 hc1 hc2 hc3
  have hpart4 := card_split4 T Finset.univ
  have hm4 : (Finset.univ.filter (fun i => T.d i % 4 = 0)).card % 2 = 0 := by omega
  have htot := card_split_d T Finset.univ
  have huniv : (Finset.univ : Finset (Fin 14)).card = 14 := by decide
  rw [huniv] at htot
  exact ⟨hodd, by omega, hm4⟩

/-! ### Bitmask & verifier soundness -/

theorem pop14Go_eq (k v acc : Nat) :
    pop14Go k v acc = acc + ((Finset.range k).filter (fun i => v.testBit (4 * i))).card := by
  induction k generalizing v acc with
  | zero => simp [pop14Go]
  | succ k ih =>
    rw [pop14Go, ih, raw_add, raw_land, raw_shr, raw_land1]
    have hbit0 : v % 2 = if v.testBit 0 then 1 else 0 := by
      have : v % 2 < 2 := Nat.mod_lt _ (by omega)
      simp only [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
      rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with h | h <;> simp [h]
    have hsplit : (Finset.range (k + 1)).filter (fun i => v.testBit (4 * i)) =
        (if v.testBit 0 then {0} else ∅) ∪
        ((Finset.range k).filter (fun i => (v >>> 4).testBit (4 * i))).image (· + 1) := by
      ext x; cases x with
      | zero =>
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        split_ifs with h0 <;> simp [h0]
      | succ x =>
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
          Nat.testBit_shiftRight]
        have hmul : 4 * (x + 1) = 4 + 4 * x := by omega
        rw [hmul]
        split_ifs <;> simp
    have hdisj_u : Disjoint (if v.testBit 0 then ({0} : Finset ℕ) else ∅)
        (((Finset.range k).filter (fun i => (v >>> 4).testBit (4 * i))).image (· + 1)) := by
      split_ifs <;> simp
    rw [hsplit, Finset.card_union_of_disjoint hdisj_u, Finset.card_image_of_injective _ Nat.succ_injective, hbit0]
    split_ifs <;> simp [Nat.add_assoc]

theorem testBit_M4 :
    (∀ i < 14, M4_0.testBit (4 * i) = true) ∧
    (∀ i < 14, M4_1.testBit (4 * i + 1) = true) ∧
    (∀ i < 14, M4_2.testBit (4 * i + 2) = true) ∧
    (∀ i < 14, M4_3.testBit (4 * i + 3) = true) := by decide

theorem testBit_FULL56 : ∀ x < 56, FULL56.testBit x = true := by decide

theorem loop2_sound (m2c oc rem nev rm4 a_m2 a_odd min2 : Nat)
    (rm2 ro : Nat) (h1 : min2 ≤ rm2) (h2 : rm2 ≤ a_m2) (h3 : (m2c + rm2) % 2 = 0)
    (h5 : (rm2 + rm4 - nev) % 2 = 0)
    (h6 : rm4 + rm2 + ro = rem) (h7 : ro ≤ a_odd) (h8 : (oc + ro) % 2 = 0) :
    ∀ k, rm2 - min2 < k → loop2 m2c oc rem nev rm4 a_m2 a_odd min2 k = false := by
  intro k hk
  induction k with
  | zero => omega
  | succ j' ih =>
    unfold loop2; dsimp only
    simp only [raw_add, raw_sub, raw_land, raw_land1, raw_beq, raw_ble]
    by_cases heq : rm2 - min2 = j'
    · have hrm2 : min2 + j' = rm2 := by omega
      have hro : rem - (rm4 + rm2) = ro := by omega
      simp only [hrm2, h2, h3, h5, show rm4 + rm2 ≤ rem by omega, hro, h7, h8, decide_true]
    · have hih := ih (by omega)
      cases decide (min2 + j' ≤ a_m2)
      · exact hih
      · cases decide ((m2c + (min2 + j')) % 2 = 0)
        · exact hih
        · cases decide ((min2 + j' + rm4 - nev) % 2 = 0)
          · exact hih
          · cases decide (rm4 + (min2 + j') ≤ rem)
            · exact hih
            · cases decide (rem - (rm4 + (min2 + j')) ≤ a_odd)
              · exact hih
              · cases decide ((oc + (rem - (rm4 + (min2 + j')))) % 2 = 0)
                · exact hih
                · rfl

theorem loop4_sound (m4c m2c oc rem nm4 nev a_m4 a_m2 a_odd : Nat)
    (rm4 rm2 ro : Nat) (h1 : nm4 ≤ rm4) (h2 : (rm4 - nm4) % 2 = 0) (h3 : rm4 ≤ a_m4)
    (h4 : (m4c + rm4) % 2 = 0) (h5 : nev ≤ rm2 + rm4) (h6 : (rm2 + rm4 - nev) % 2 = 0)
    (h7 : rm2 ≤ a_m2) (h8 : (m2c + rm2) % 2 = 0) (h9 : rm4 + rm2 + ro = rem)
    (h10 : ro ≤ a_odd) (h11 : (oc + ro) % 2 = 0) :
    ∀ k, (rm4 - nm4) / 2 < k → loop4 m4c m2c oc rem nm4 nev a_m4 a_m2 a_odd k = false := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ih =>
    unfold loop4; dsimp only
    simp only [raw_add, raw_sub, raw_land, raw_land1, raw_shl, raw_beq, raw_ble, Nat.shiftLeft_eq]
    by_cases heq : (rm4 - nm4) / 2 = k'
    · have hrm4 : nm4 + k' * 2 ^ 1 = rm4 := by omega
      have hmin2 : (match decide (nev ≤ rm4) with | true => 0 | false => nev - rm4) ≤ rm2 := by
        cases h : decide (nev ≤ rm4)
        · dsimp only; exact Nat.sub_le_iff_le_add.mpr (by omega)
        · dsimp only; omega
      have hl2 : loop2 m2c oc rem nev rm4 a_m2 a_odd
          (match decide (nev ≤ rm4) with | true => 0 | false => nev - rm4) (a_m2 + 1) = false :=
        loop2_sound m2c oc rem nev rm4 a_m2 a_odd _ rm2 ro hmin2 h7 h8 h6 h9 h10 h11 (a_m2 + 1) (by omega)
      simp only [hrm4, h3, h4, decide_true, hl2]
    · have hih := ih (by omega)
      cases decide (nm4 + k' * 2 ^ 1 ≤ a_m4)
      · exact hih
      · cases decide ((m4c + (nm4 + k' * 2 ^ 1)) % 2 = 0)
        · exact hih
        · cases loop2 m2c oc rem nev (nm4 + k' * 2 ^ 1) a_m2 a_odd _ (a_m2 + 1)
          · rfl
          · exact hih

theorem scanD_eq (uncov dused rem oc m2c m4c d0 d02 d13 dev : Nat) :
    ∀ d a_odd a_m2 a_m4,
      scanD uncov dused rem oc m2c m4c d0 d02 d13 dev d a_odd a_m2 a_m4 =
      scanD uncov dused rem oc m2c m4c d0 d02 d13 dev 0
        (a_odd + ((Finset.Icc 1 d).filter (fun e => isActiveD uncov dused d0 e = true ∧ e % 2 = 1)).card)
        (a_m2  + ((Finset.Icc 1 d).filter (fun e => isActiveD uncov dused d0 e = true ∧ e % 4 = 2)).card)
        (a_m4  + ((Finset.Icc 1 d).filter (fun e => isActiveD uncov dused d0 e = true ∧ e % 4 = 0)).card) := by
  intro d
  induction d with
  | zero => intros; simp
  | succ d' ih =>
    intro a_odd a_m2 a_m4
    have hIcc : Finset.Icc 1 (d' + 1) = insert (d' + 1) (Finset.Icc 1 d') := by
      ext x; simp [Finset.mem_Icc]; omega
    have hni : ∀ P : ℕ → Prop, [DecidablePred P] → d' + 1 ∉ (Finset.Icc 1 d').filter P :=
      fun P _ h => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega
    conv_lhs => unfold scanD
    dsimp only
    simp only [raw_add, raw_land, raw_land1, raw_land3, raw_beq, hIcc, Finset.filter_insert]
    cases hact : isActiveD uncov dused d0 (d' + 1)
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, ih]
    · simp only [true_and]
      by_cases h1 : (d' + 1) % 2 = 1
      · have h2 : ¬ (d' + 1) % 4 = 2 := by omega
        have h0 : ¬ (d' + 1) % 4 = 0 := by omega
        simp only [h1, h2, h0, decide_true, ↓reduceIte, ih, Finset.card_insert_of_notMem (hni _)]
        congr 1; omega
      · by_cases h2 : (d' + 1) % 4 = 2
        · simp only [h1, h2, Nat.reduceEqDiff, decide_false, decide_true, ↓reduceIte, ih, Finset.card_insert_of_notMem (hni _)]
          congr 1; omega
        · have h0 : (d' + 1) % 4 = 0 := by omega
          simp only [h1, h0, Nat.reduceEqDiff, decide_false, ↓reduceIte, ih, Finset.card_insert_of_notMem (hni _)]
          rw [Nat.add_right_comm, Nat.add_assoc]


/-! ### Fast popcount, `remD`, and soundness proofs -/

theorem pop14Fast_of_bits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1) (h8 : b8 ≤ 1) (h9 : b9 ≤ 1)
    (h10 : b10 ≤ 1) (h11 : b11 ≤ 1) (h12 : b12 ≤ 1) (h13 : b13 ≤ 1) :
    pop14Fast (b0 + 16 * (b1 + 16 * (b2 + 16 * (b3 + 16 * (b4 + 16 * (b5 + 16 *
      (b6 + 16 * (b7 + 16 * (b8 + 16 * (b9 + 16 * (b10 + 16 * (b11 + 16 *
      (b12 + 16 * b13))))))))))))) =
    b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 := by
  unfold pop14Fast
  simp only [raw_add, raw_shr, raw_land, Nat.shiftRight_eq_div_pow]
  have h15 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => by
    simpa using Nat.and_two_pow_sub_one_eq_mod x 4
  rw [h15]
  have hdiv_add : ∀ a b m : Nat, a < m → (a + m * b) / m = b := fun a b m ha => by
    rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
  let w0 := b0 + 16 * b1 + 256 * b2 + 4096 * b3
  let w1 := b4 + 16 * b5 + 256 * b6 + 4096 * b7
  let w2 := b8 + 16 * b9 + 256 * b10 + 4096 * b11
  let w3 := b12 + 16 * b13
  have hw0 : w0 < 16384 := by omega
  have hw1 : w1 < 16384 := by omega
  have hw2 : w2 < 16384 := by omega
  have hw3 : w3 < 16384 := by omega
  have hv_eq : b0 + 16 * (b1 + 16 * (b2 + 16 * (b3 + 16 * (b4 + 16 * (b5 + 16 *
      (b6 + 16 * (b7 + 16 * (b8 + 16 * (b9 + 16 * (b10 + 16 * (b11 + 16 *
      (b12 + 16 * b13)))))))))))) = (w0 + 2 ^ 16 * w1) + 2 ^ 32 * (w2 + 2 ^ 16 * w3) := by
    dsimp only [w0, w1, w2, w3]; ring
  rw [hv_eq]
  have hq1 : ((w0 + 2 ^ 16 * w1) + 2 ^ 32 * (w2 + 2 ^ 16 * w3)) / 2 ^ 32 = w2 + 2 ^ 16 * w3 :=
    hdiv_add _ _ _ (by omega)
  rw [hq1]
  have hv1_eq : (w0 + 2 ^ 16 * w1) + 2 ^ 32 * (w2 + 2 ^ 16 * w3) + (w2 + 2 ^ 16 * w3) =
      (w0 + w2) + 2 ^ 16 * ((w1 + w3) + 2 ^ 16 * (w2 + 2 ^ 16 * w3)) := by ring
  rw [hv1_eq]
  have hq2 : ((w0 + w2) + 2 ^ 16 * ((w1 + w3) + 2 ^ 16 * (w2 + 2 ^ 16 * w3))) / 2 ^ 16 =
      (w1 + w3) + 2 ^ 16 * (w2 + 2 ^ 16 * w3) := hdiv_add _ _ _ (by omega)
  rw [hq2]
  set A := w0 + w1 + w2 + w3
  set B := (w1 + w3) + 2 ^ 16 * (w2 + 2 ^ 16 * w3) + (w2 + 2 ^ 16 * w3)
  have hv2_eq : (w0 + w2) + 2 ^ 16 * ((w1 + w3) + 2 ^ 16 * (w2 + 2 ^ 16 * w3)) +
      ((w1 + w3) + 2 ^ 16 * (w2 + 2 ^ 16 * w3)) = A + 2 ^ 16 * B := by
    dsimp only [A, B]; ring
  rw [hv2_eq]
  have hq3 : (A + 2 ^ 16 * B) / 2 ^ 8 = A / 2 ^ 8 + 2 ^ 8 * B := by
    have : A + 2 ^ 16 * B = A + (2 ^ 8 * B) * 2 ^ 8 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by positivity)]
  rw [hq3]
  have hv3_eq : A + 2 ^ 16 * B + (A / 2 ^ 8 + 2 ^ 8 * B) = (A + A / 2 ^ 8) + (16 * (257 * B)) * 2 ^ 4 := by ring
  rw [hv3_eq, Nat.add_mul_div_right _ _ (by positivity)]
  have hv4_mod : ((A + A / 2 ^ 8) + 16 * (257 * B) * 2 ^ 4 + ((A + A / 2 ^ 8) / 2 ^ 4 + 16 * (257 * B))) % 16 =
      ((A + A / 2 ^ 8) + (A + A / 2 ^ 8) / 2 ^ 4) % 16 := by
    have : (A + A / 2 ^ 8) + 16 * (257 * B) * 2 ^ 4 + ((A + A / 2 ^ 8) / 2 ^ 4 + 16 * (257 * B)) =
        ((A + A / 2 ^ 8) + (A + A / 2 ^ 8) / 2 ^ 4) + 16 * (17 * (257 * B)) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  rw [hv4_mod]
  have hA : A = (b0 + b4 + b8 + b12) + 16 * (b1 + b5 + b9 + b13) +
      256 * (b2 + b6 + b10) + 4096 * (b3 + b7 + b11) := by dsimp only [A, w0, w1, w2, w3]; ring
  rw [hA]
  clear hv_eq hq1 hv1_eq hq2 hv2_eq hq3 hv3_eq hv4_mod hA A B w0 w1 w2 w3 hw0 hw1 hw2 hw3 h15 hdiv_add
  have hA8 : ((b0 + b4 + b8 + b12) + 16 * (b1 + b5 + b9 + b13) +
      256 * (b2 + b6 + b10) + 4096 * (b3 + b7 + b11)) / 2 ^ 8 =
      (b2 + b6 + b10) + 16 * (b3 + b7 + b11) := by omega
  rw [hA8]
  have hA4 : ((b0 + b4 + b8 + b12) + 16 * (b1 + b5 + b9 + b13) +
      256 * (b2 + b6 + b10) + 4096 * (b3 + b7 + b11) +
      ((b2 + b6 + b10) + 16 * (b3 + b7 + b11))) / 2 ^ 4 =
      (b1 + b5 + b9 + b13 + b3 + b7 + b11) + 16 * (b2 + b6 + b10) + 256 * (b3 + b7 + b11) := by omega
  rw [hA4]
  omega

theorem stride4_decomp (v : Nat) (hmask : ∀ k, v.testBit k = true → ∃ i < 14, k = 4 * i) :
    let bit (i : Nat) : Nat := if v.testBit (4 * i) then 1 else 0
    v = bit 0 + 16 * (bit 1 + 16 * (bit 2 + 16 * (bit 3 + 16 * (bit 4 + 16 * (bit 5 + 16 *
        (bit 6 + 16 * (bit 7 + 16 * (bit 8 + 16 * (bit 9 + 16 * (bit 10 + 16 * (bit 11 + 16 *
        (bit 12 + 16 * bit 13)))))))))))) := by
  intro bit
  have hstep : ∀ (a : Nat) (rest : Nat), a ≤ 1 →
      (∀ k, (a + 16 * rest).testBit k = if k = 0 then decide (a = 1) else if k < 4 then false else rest.testBit (k - 4)) := by
    intro a rest ha k
    have h16 : a + 16 * rest = a + rest * 2 ^ 4 := by omega
    rw [h16]
    by_cases hk4 : k < 4
    · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (a + rest * 2 ^ 4) / 2 ^ k = a / 2 ^ k + rest * 2 ^ (4 - k) := by
        have hp : 2 ^ 4 = 2 ^ (4 - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        rw [hp, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv]
      interval_cases k
      · simp only [pow_zero, Nat.div_one, Nat.sub_zero, ↓reduceIte]
        rw [Nat.and_comm, Nat.and_one_is_mod, show (a + rest * 2 ^ 4) % 2 = a % 2 by omega]
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> decide
      · simp only [Nat.reduceEqDiff, ↓reduceIte, show (1 : Nat) < 4 by omega]
        rw [Nat.and_comm, Nat.and_one_is_mod, show (a / 2 ^ 1 + rest * 2 ^ (4 - 1)) % 2 = 0 by omega]; rfl
      · simp only [Nat.reduceEqDiff, ↓reduceIte, show (2 : Nat) < 4 by omega]
        rw [Nat.and_comm, Nat.and_one_is_mod, show (a / 2 ^ 2 + rest * 2 ^ (4 - 2)) % 2 = 0 by omega]; rfl
      · simp only [Nat.reduceEqDiff, ↓reduceIte, show (3 : Nat) < 4 by omega]
        rw [Nat.and_comm, Nat.and_one_is_mod, show (a / 2 ^ 3 + rest * 2 ^ (4 - 3)) % 2 = 0 by omega]; rfl
    · have hk0 : k ≠ 0 := by omega
      simp only [hk0, hk4, ↓reduceIte]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ k = 2 ^ 4 * 2 ^ (k - 4) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hp, ← Nat.div_div_eq_div_mul]
      have hdiv4 : (a + rest * 2 ^ 4) / 2 ^ 4 = rest := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hdiv4]
  have hbit_le : ∀ i, bit i ≤ 1 := fun i => by dsimp only [bit]; split_ifs <;> omega
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hlt : k < 56
  · set q := k / 4
    set rem4 := k % 4
    have hk_mod : rem4 < 4 := Nat.mod_lt _ (by omega)
    have hq : q < 14 := by omega
    have hrew : ∀ (j : Nat) (b : Nat) (r : Nat), b ≤ 1 →
        (b + 16 * r).testBit (4 * j + rem4) =
          if j = 0 then (if rem4 = 0 then decide (b = 1) else false) else r.testBit (4 * (j - 1) + rem4) := by
      intro j b r hb
      rw [hstep b r hb]
      cases j with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte, hk_mod]
      | succ j' =>
        have h2 : ¬ 4 * (j' + 1) + rem4 < 4 := by omega
        have h3 : 4 * (j' + 1) + rem4 - 4 = 4 * j' + rem4 := by omega
        simp [h2, h3]
    have hkeq : k = 4 * q + rem4 := by omega
    conv_rhs => rw [hkeq]
    have hbits_all : (bit 0 + 16 * (bit 1 + 16 * (bit 2 + 16 * (bit 3 + 16 * (bit 4 + 16 * (bit 5 + 16 *
        (bit 6 + 16 * (bit 7 + 16 * (bit 8 + 16 * (bit 9 + 16 * (bit 10 + 16 * (bit 11 + 16 *
        (bit 12 + 16 * bit 13))))))))))))).testBit (4 * q + rem4) =
        if rem4 = 0 then v.testBit (4 * q) else false := by
      have h13 : (bit 13).testBit rem4 = if rem4 = 0 then v.testBit (4 * 13) else false := by
        have := hstep (bit 13) 0 (hbit_le 13) rem4
        simp only [Nat.mul_zero, Nat.add_zero, hk_mod, ↓reduceIte] at this
        rw [this]
        by_cases hr0 : rem4 = 0
        · simp only [hr0, ↓reduceIte]
          by_cases hb : v.testBit (4 * 13) = true <;> simp [bit, hb]
        · simp [hr0]
      have hbd : ∀ i, decide (bit i = 1) = v.testBit (4 * i) := fun i => by
        by_cases hb : v.testBit (4 * i) = true <;> simp [bit, hb]
      have h13' : (bit 13).testBit (4 * 0 + rem4) = if rem4 = 0 then v.testBit (4 * 13) else false := by
        simpa using h13
      interval_cases q <;>
        simp only [hrew, hbit_le, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub, hbd, h13']
    rw [hbits_all]
    by_cases hr0 : rem4 = 0
    · simp [hr0, show 4 * q = k by omega]
    · simp only [hr0, ↓reduceIte]
      cases hv : v.testBit k
      · rfl
      · obtain ⟨i, _, hi⟩ := hmask k hv; omega
  · have hlhs : v.testBit k = false := by
      cases hv : v.testBit k
      · rfl
      · obtain ⟨i, hi14, hi⟩ := hmask k hv; omega
    have hk56 : 56 ≤ k := by omega
    have hlt_step : ∀ (a r m : Nat), a ≤ 1 → r < m → a + 16 * r < 16 * m := fun a r m ha hr => by omega
    have hlt13 : bit 13 < 16 := lt_of_le_of_lt (hbit_le 13) (by norm_num)
    have hlt12 := hlt_step _ _ _ (hbit_le 12) hlt13
    have hlt11 := hlt_step _ _ _ (hbit_le 11) hlt12
    have hlt10 := hlt_step _ _ _ (hbit_le 10) hlt11
    have hlt9 := hlt_step _ _ _ (hbit_le 9) hlt10
    have hlt8 := hlt_step _ _ _ (hbit_le 8) hlt9
    have hlt7 := hlt_step _ _ _ (hbit_le 7) hlt8
    have hlt6 := hlt_step _ _ _ (hbit_le 6) hlt7
    have hlt5 := hlt_step _ _ _ (hbit_le 5) hlt6
    have hlt4 := hlt_step _ _ _ (hbit_le 4) hlt5
    have hlt3 := hlt_step _ _ _ (hbit_le 3) hlt4
    have hlt2 := hlt_step _ _ _ (hbit_le 2) hlt3
    have hlt1 := hlt_step _ _ _ (hbit_le 1) hlt2
    have hrhs_lt : bit 0 + 16 * (bit 1 + 16 * (bit 2 + 16 * (bit 3 + 16 * (bit 4 + 16 * (bit 5 + 16 *
        (bit 6 + 16 * (bit 7 + 16 * (bit 8 + 16 * (bit 9 + 16 * (bit 10 + 16 * (bit 11 + 16 *
        (bit 12 + 16 * bit 13)))))))))))) < 2 ^ 56 :=
      lt_of_lt_of_le (hlt_step _ _ _ (hbit_le 0) hlt1) (by norm_num)
    have hrhs_lt2 : bit 0 + 16 * (bit 1 + 16 * (bit 2 + 16 * (bit 3 + 16 * (bit 4 + 16 * (bit 5 + 16 *
        (bit 6 + 16 * (bit 7 + 16 * (bit 8 + 16 * (bit 9 + 16 * (bit 10 + 16 * (bit 11 + 16 *
        (bit 12 + 16 * bit 13)))))))))))) < 2 ^ k :=
      lt_of_lt_of_le hrhs_lt (Nat.pow_le_pow_right (by norm_num) hk56)
    have hrhs := Nat.testBit_lt_two_pow hrhs_lt2
    rw [hlhs, hrhs]

theorem pop14Fast_eq_pop14Go (v : Nat) (hmask : ∀ k, v.testBit k = true → ∃ i < 14, k = 4 * i) :
    pop14Fast v = pop14Go 14 v 0 := by
  rw [pop14Go_eq, Nat.zero_add]
  have hdec := stride4_decomp v hmask
  dsimp only at hdec
  set bit : Nat → Nat := fun i => if v.testBit (4 * i) then 1 else 0
  have hle : ∀ i, bit i ≤ 1 := fun i => by dsimp only [bit]; split_ifs <;> omega
  conv_lhs => rw [hdec]
  rw [pop14Fast_of_bits _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hle 0) (hle 1) (hle 2) (hle 3) (hle 4) (hle 5) (hle 6)
    (hle 7) (hle 8) (hle 9) (hle 10) (hle 11) (hle 12) (hle 13)]
  rw [Finset.card_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, bit]

theorem testBit_M4_only :
    (∀ k, M4_0.testBit k = true → ∃ i < 14, k = 4 * i) ∧
    (∀ k, (M4_1 >>> 1).testBit k = true → ∃ i < 14, k = 4 * i) ∧
    (∀ k, (M4_2 >>> 2).testBit k = true → ∃ i < 14, k = 4 * i) ∧
    (∀ k, (M4_3 >>> 3).testBit k = true → ∃ i < 14, k = 4 * i) := by
  have h1 : M4_1 >>> 1 = M4_0 := by decide
  have h2 : M4_2 >>> 2 = M4_0 := by decide
  have h3 : M4_3 >>> 3 = M4_0 := by decide
  rw [h1, h2, h3]
  have h0 : ∀ k, M4_0.testBit k = true → ∃ i < 14, k = 4 * i := by
    intro k hk
    have hlt : k < 56 := by
      by_contra hge
      have hm : M4_0 < 2 ^ 56 := by decide
      have hlt2 : M4_0 < 2 ^ k := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega))
      have hf := Nat.testBit_lt_two_pow hlt2
      rw [hf] at hk; exact Bool.false_ne_true hk
    have hchk : ∀ k < 56, M4_0.testBit k = true → k % 4 = 0 := by decide
    exact ⟨k / 4, by omega, by have := hchk k hlt hk; omega⟩
  exact ⟨h0, h0, h0, h0⟩

theorem mem_remD {x y : Nat} {ds : List Nat} (hmem : y ∈ ds) (hne : y ≠ x) : y ∈ remD x ds := by
  induction ds with
  | nil => cases hmem
  | cons z zs ih =>
    unfold remD; rw [raw_beq]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hzs
    · have : decide (x = y) = false := decide_eq_false (Ne.symm hne)
      simp [this]
    · by_cases hxz : x = z
      · subst hxz; simp [hzs]
      · simp [hxz, ih hzs]

theorem mem_unusedDList (dused : Nat) :
    ∀ k acc e, ((1 ≤ e ∧ e ≤ k ∧ dused.testBit e = false) ∨ e ∈ acc) → e ∈ unusedDList dused k acc := by
  intro k
  induction k with
  | zero =>
    intro acc e h
    rcases h with ⟨h1, h2, _⟩ | ha
    · omega
    · exact ha
  | succ k' ih =>
    intro acc e h
    unfold unusedDList; dsimp only
    rw [raw_add, tbit_eq]
    cases htb : dused.testBit (k' + 1)
    · apply ih
      rcases h with ⟨h1, h2, hf⟩ | ha
      · by_cases heq : e = k' + 1
        · subst heq; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl ⟨h1, by omega, hf⟩
      · exact Or.inr (List.mem_cons_of_mem _ ha)
    · apply ih
      rcases h with ⟨h1, h2, hf⟩ | ha
      · by_cases heq : e = k' + 1
        · subst heq; rw [htb] at hf; exact absurd hf (by decide)
        · exact Or.inl ⟨h1, by omega, hf⟩
      · exact Or.inr ha

structure StateInv (T : Tiling0) (used dused rem oc m2c m4c : Nat) (I : Finset (Fin 14)) : Prop where
  hi0 : T.i0 ∈ I
  hused : ∀ x < 56, used.testBit x = true ↔ ∃ i ∈ I, x ∈ prog0 (T.a i) (T.d i)
  hdused : ∀ e, dused.testBit e = true ↔ ∃ i ∈ I, T.d i = e
  hrem : rem = (Finset.univ \ I).card
  hoc : oc = (I.filter (fun i => T.d i % 2 = 1)).card
  hm2 : m2c = (I.filter (fun i => T.d i % 4 = 2)).card
  hm4 : m4c = (I.filter (fun i => T.d i % 4 = 0)).card

theorem checkMod4_sound (T : Tiling0) (used dused rem oc m2c m4c : Nat) (I : Finset (Fin 14))
    (hS : StateInv T used dused rem oc m2c m4c I) :
    checkMod4 (Nat.xor FULL56 used) dused rem oc m2c m4c (T.d T.i0) = false := by
  let J := Finset.univ \ I
  set uncov := Nat.xor FULL56 used
  have huncov : ∀ x < 56, uncov.testBit x = true ↔ x ∈ J.biUnion (fun i => prog0 (T.a i) (T.d i)) := by
    intro x hx
    change (FULL56 ^^^ used).testBit x = true ↔ _
    rw [Nat.testBit_xor, testBit_FULL56 x hx, Bool.true_xor, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, hS.hused x hx, Finset.mem_biUnion]
    constructor
    · intro hnot
      have : x ∈ Finset.univ.biUnion (fun i => prog0 (T.a i) (T.d i)) := by
        rw [T.hcov, Finset.mem_range]; exact hx
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp this
      exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiI => hnot ⟨i, hiI, hi⟩⟩, hi⟩
    · rintro ⟨j, hjJ, hj⟩ ⟨i, hiI, hi⟩
      have hij : i ≠ j := fun h => (Finset.mem_sdiff.mp hjJ).2 (h ▸ hiI)
      exact Finset.disjoint_left.mp (T.hdisj hij) hi hj
  have hpop : ∀ (M : Nat) (r : Nat), r < 4 → (∀ i < 14, M.testBit (4 * i + r) = true) →
      (∀ k, (M >>> r).testBit k = true → ∃ i < 14, k = 4 * i) →
      pop14Fast (Nat.shiftRight (Nat.land uncov M) r) =
        ((J.biUnion (fun i => prog0 (T.a i) (T.d i))).filter (fun x => x % 4 = r)).card := by
    intro M r hr hM hMonly
    have hmask : ∀ k, (Nat.shiftRight (Nat.land uncov M) r).testBit k = true → ∃ i < 14, k = 4 * i := by
      intro k hk
      rw [raw_shr, raw_land, Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true] at hk
      exact hMonly k (by rw [Nat.testBit_shiftRight]; exact hk.2)
    rw [pop14Fast_eq_pop14Go _ hmask, pop14Go_eq, Nat.zero_add, raw_shr, raw_land]
    have hbij : ((J.biUnion (fun i => prog0 (T.a i) (T.d i))).filter (fun x => x % 4 = r)) =
        ((Finset.range 14).filter (fun i => ((uncov &&& M) >>> r).testBit (4 * i))).image
          (fun i => 4 * i + r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Nat.testBit_shiftRight,
        Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨hxJ, hxr⟩
        have hx56 : x < 56 := by
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hxJ
          exact Finset.mem_range.mp (T.hcov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
        refine ⟨x / 4, ⟨by omega, ?_, ?_⟩, by omega⟩
        · have heq : r + 4 * (x / 4) = x := by omega
          rw [heq]; exact (huncov x hx56).mpr hxJ
        · have heq : r + 4 * (x / 4) = 4 * (x / 4) + r := by omega
          rw [heq]; exact hM (x / 4) (by omega)
      · rintro ⟨i, ⟨hi14, hu, _⟩, rfl⟩
        have heq : r + 4 * i = 4 * i + r := by omega
        rw [heq] at hu
        exact ⟨(huncov (4 * i + r) (by omega)).mp hu, by omega⟩
    rw [hbij, Finset.card_image_of_injOn]
    intro x _ y _ hxy; dsimp only at hxy; omega
  have hc0 : pop14Fast (Nat.land uncov M4_0) =
      ((J.biUnion (fun i => prog0 (T.a i) (T.d i))).filter (fun x => x % 4 = 0)).card := by
    simpa [raw_shr] using hpop M4_0 0 (by omega) testBit_M4.1 (by simpa using testBit_M4_only.1)
  have hc1 := hpop M4_1 1 (by omega) testBit_M4.2.1 testBit_M4_only.2.1
  have hc2 := hpop M4_2 2 (by omega) testBit_M4.2.2.1 testBit_M4_only.2.2.1
  have hc3 := hpop M4_3 3 (by omega) testBit_M4.2.2.2 testBit_M4_only.2.2.2
  set ro := (J.filter (fun i => T.d i % 2 = 1)).card
  set rm2 := (J.filter (fun i => T.d i % 4 = 2)).card
  set rm4 := (J.filter (fun i => T.d i % 4 = 0)).card
  set e0 := (J.filter (fun i => T.d i % 4 = 2 ∧ T.a i % 2 = 0)).card
  set e1 := (J.filter (fun i => T.d i % 4 = 2 ∧ T.a i % 2 = 1)).card
  set q0 := (J.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = 0)).card
  set q1 := (J.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = 1)).card
  set q2 := (J.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = 2)).card
  set q3 := (J.filter (fun i => T.d i % 4 = 0 ∧ T.a i % 4 = 3)).card
  have hm0 : ((J.biUnion (fun i => prog0 (T.a i) (T.d i))).filter (fun x => x % 4 = 0)).card = ro + 2 * e0 + 4 * q0 := by
    simpa using mod4_counts T J 0 (by omega)
  have hm1 : ((J.biUnion (fun i => prog0 (T.a i) (T.d i))).filter (fun x => x % 4 = 1)).card = ro + 2 * e1 + 4 * q1 := by
    simpa using mod4_counts T J 1 (by omega)
  have hm2 : ((J.biUnion (fun i => prog0 (T.a i) (T.d i))).filter (fun x => x % 4 = 2)).card = ro + 2 * e0 + 4 * q2 := by
    simpa using mod4_counts T J 2 (by omega)
  have hm3 : ((J.biUnion (fun i => prog0 (T.a i) (T.d i))).filter (fun x => x % 4 = 3)).card = ro + 2 * e1 + 4 * q3 := by
    simpa using mod4_counts T J 3 (by omega)
  have he_sum : e0 + e1 = rm2 := (card_split2 T J).symm
  have hq_sum : q0 + q1 + q2 + q3 = rm4 := (card_split4 T J).symm
  have hrem_sum : rm4 + rm2 + ro = rem := by rw [hS.hrem]; exact card_split_d T J
  have hsplitP : ∀ P : Fin 14 → Prop, [DecidablePred P] →
      (I.filter P).card + (J.filter P).card = (Finset.univ.filter P).card := by
    intro P _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_sdiff_self_right)]
    congr 1; ext x; simp [J]; tauto
  obtain ⟨hpo, hpm2, hpm4⟩ := global_parity T
  have hoc_par : (oc + ro) % 2 = 0 := by rw [hS.hoc, hsplitP (fun i => T.d i % 2 = 1)]; exact hpo
  have hm2_par : (m2c + rm2) % 2 = 0 := by rw [hS.hm2, hsplitP (fun i => T.d i % 4 = 2)]; exact hpm2
  have hm4_par : (m4c + rm4) % 2 = 0 := by rw [hS.hm4, hsplitP (fun i => T.d i % 4 = 0)]; exact hpm4
  have huniv_le : ∀ P : ℕ → Prop, [DecidablePred P] →
      (Finset.univ.filter (fun i => P (T.d i))).card ≤ ((Finset.Icc 1 18).filter P).card := by
    intro P _
    apply Finset.card_le_card_of_injOn T.d
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨T.hpos j, by have := T.hbd j; omega⟩, (Finset.mem_filter.mp hj).2⟩
    · intro x _ y _ hxy; exact T.hinj hxy
  have hro_u : ro ≤ 9 - oc := by
    have h9 : ((Finset.Icc 1 18).filter (fun e => e % 2 = 1)).card = 9 := by decide
    have := huniv_le (fun e => e % 2 = 1); rw [h9, ← hsplitP, ← hS.hoc] at this; omega
  have hrm2_u : rm2 ≤ 5 - m2c := by
    have h5 : ((Finset.Icc 1 18).filter (fun e => e % 4 = 2)).card = 5 := by decide
    have := huniv_le (fun e => e % 4 = 2); rw [h5, ← hsplitP, ← hS.hm2] at this; omega
  have hrm4_u : rm4 ≤ 4 - m4c := by
    have h4 : ((Finset.Icc 1 18).filter (fun e => e % 4 = 0)).card = 4 := by decide
    have := huniv_le (fun e => e % 4 = 0); rw [h4, ← hsplitP, ← hS.hm4] at this; omega
  have hactJ : ∀ j ∈ J, T.d j ∈ Finset.Icc 1 18 ∧ isActiveD uncov dused (T.d T.i0) (T.d j) = true := by
    intro j hj
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    have hd1 : 1 ≤ T.d j := T.hpos j
    have hd18 : T.d j ≤ 18 := by have := T.hbd j; omega
    refine ⟨Finset.mem_Icc.mpr ⟨hd1, hd18⟩, ?_⟩
    unfold isActiveD; dsimp only
    have hdu : tbit dused (T.d j) = false := by
      rw [tbit_eq]
      cases h : dused.testBit (T.d j)
      · rfl
      · obtain ⟨i, hiI, hdi⟩ := (hS.hdused _).mp h
        exact absurd (T.hinj hdi ▸ hiI) hjI
    rw [hdu]
    simp only [raw_land, raw_shr, raw_shl, raw_xor, raw_mul, raw_sub, raw_ble, raw_beq]
    have hbit_r : ∀ r < 4, uncov.testBit (T.a j + r * T.d j) = true := by
      intro r hr
      have hle : r * T.d j ≤ 3 * T.d j := Nat.mul_le_mul_right (T.d j) (by omega)
      exact (huncov _ (by have := T.hbd j; omega)).mpr
        (Finset.mem_biUnion.mpr ⟨j, hj, mem_prog0.mpr ⟨r, hr, rfl⟩⟩)
    have hst0 : ((uncov &&& (uncov >>> T.d j)) &&&
        ((uncov >>> (2 * T.d j)) &&& (uncov >>> (3 * T.d j)))).testBit (T.a j) = true := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      exact ⟨⟨by simpa using hbit_r 0 (by omega), by simpa [Nat.add_comm] using hbit_r 1 (by omega)⟩,
             ⟨by have : 2 * T.d j + T.a j = T.a j + 2 * T.d j := by omega
                 simpa [this] using hbit_r 2 (by omega),
              by have : 3 * T.d j + T.a j = T.a j + 3 * T.d j := by omega
                 simpa [this] using hbit_r 3 (by omega)⟩⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hz
    have htb := congrArg (fun n => n.testBit (T.a j)) hz
    simp only [Nat.zero_testBit] at htb
    cases hle : decide (T.d j ≤ T.d T.i0)
    · rw [hle] at htb; simp [hst0] at htb
    · rw [hle] at htb
      have hle' : T.d j ≤ T.d T.i0 := of_decide_eq_true hle
      have hne55 : T.a j ≠ 55 - 3 * T.d j := by
        intro heq
        have h55 : T.a j + 3 * T.d j = 55 := by have := T.hbd j; omega
        have := T.hsym j h55; omega
      have ha56 : T.a j < 56 := by have := T.hbd j; omega
      simp only [Nat.testBit_and, Nat.testBit_xor, testBit_FULL56 _ ha56, hst0,
        testBit_shl1, Bool.true_and, hne55, decide_false, Bool.xor_false] at htb
      exact absurd htb (by decide)
  have hle_class : ∀ P : ℕ → Prop, [DecidablePred P] →
      (J.filter (fun i => P (T.d i))).card ≤
      ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ P e)).card := by
    intro P _
    apply Finset.card_le_card_of_injOn T.d
    · intro j hj
      obtain ⟨hjJ, hPj⟩ := Finset.mem_filter.mp hj
      obtain ⟨hIcc, hact⟩ := hactJ j hjJ
      exact Finset.mem_filter.mpr ⟨hIcc, hact, hPj⟩
    · intro x _ y _ hxy; exact T.hinj hxy
  have hro_le : ro ≤ ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ e % 2 = 1)).card :=
    hle_class (fun e => e % 2 = 1)
  have hrm2_le : rm2 ≤ ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ e % 4 = 2)).card :=
    hle_class (fun e => e % 4 = 2)
  have hrm4_le : rm4 ≤ ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ e % 4 = 0)).card :=
    hle_class (fun e => e % 4 = 0)
  unfold checkMod4; dsimp only
  rw [hc0, hc1, hc2, hc3, hm0, hm1, hm2, hm3]
  have hd02_eq : diffAbs (ro + 2 * e0 + 4 * q0) (ro + 2 * e0 + 4 * q2) = 4 * diffAbs q0 q2 := by
    unfold diffAbs; simp only [raw_ble, raw_sub]
    by_cases h : q0 ≤ q2
    · simp [h, show ro + 2 * e0 + 4 * q0 ≤ ro + 2 * e0 + 4 * q2 by omega]; omega
    · simp [h, show ¬ ro + 2 * e0 + 4 * q0 ≤ ro + 2 * e0 + 4 * q2 by omega]; omega
  have hd13_eq : diffAbs (ro + 2 * e1 + 4 * q1) (ro + 2 * e1 + 4 * q3) = 4 * diffAbs q1 q3 := by
    unfold diffAbs; simp only [raw_ble, raw_sub]
    by_cases h : q1 ≤ q3
    · simp [h, show ro + 2 * e1 + 4 * q1 ≤ ro + 2 * e1 + 4 * q3 by omega]; omega
    · simp [h, show ¬ ro + 2 * e1 + 4 * q1 ≤ ro + 2 * e1 + 4 * q3 by omega]; omega
  have hdev_eq : diffAbs ((ro + 2 * e0 + 4 * q0) + (ro + 2 * e0 + 4 * q2))
                         ((ro + 2 * e1 + 4 * q1) + (ro + 2 * e1 + 4 * q3)) =
      4 * diffAbs (e0 + q0 + q2) (e1 + q1 + q3) := by
    unfold diffAbs; simp only [raw_ble, raw_sub]
    by_cases h : e0 + q0 + q2 ≤ e1 + q1 + q3
    · simp [h, show ro + 2 * e0 + 4 * q0 + (ro + 2 * e0 + 4 * q2) ≤
        ro + 2 * e1 + 4 * q1 + (ro + 2 * e1 + 4 * q3) by omega]; omega
    · simp [h, show ¬ ro + 2 * e0 + 4 * q0 + (ro + 2 * e0 + 4 * q2) ≤
        ro + 2 * e1 + 4 * q1 + (ro + 2 * e1 + 4 * q3) by omega]; omega
  simp only [raw_add, raw_sub, hd02_eq, hd13_eq, hdev_eq, raw_land, raw_land3, raw_beq, raw_ble, raw_shr, Nat.shiftRight_eq_div_pow]
  have hmod4_0 : ∀ n, (4 * n) % 4 = 0 := fun n => by omega
  have hdiv4 : ∀ n, 4 * n / 2 ^ 2 = n := fun n => by omega
  simp only [hmod4_0, hdiv4, decide_true]
  have hnm4_le : diffAbs q0 q2 + diffAbs q1 q3 ≤ rm4 := by
    unfold diffAbs; simp only [raw_ble, raw_sub]
    by_cases h1 : q0 ≤ q2 <;> by_cases h2 : q1 ≤ q3 <;> simp [h1, h2] <;> omega
  have hnm4_par : (rm4 - (diffAbs q0 q2 + diffAbs q1 q3)) % 2 = 0 := by
    unfold diffAbs; simp only [raw_ble, raw_sub]
    by_cases h1 : q0 ≤ q2 <;> by_cases h2 : q1 ≤ q3 <;> simp [h1, h2] <;> omega
  have hnev_le : diffAbs (e0 + q0 + q2) (e1 + q1 + q3) ≤ rm2 + rm4 := by
    unfold diffAbs; simp only [raw_ble, raw_sub]
    by_cases h1 : e0 + q0 + q2 ≤ e1 + q1 + q3 <;> simp [h1] <;> omega
  have hnev_par : (rm2 + rm4 - diffAbs (e0 + q0 + q2) (e1 + q1 + q3)) % 2 = 0 := by
    unfold diffAbs; simp only [raw_ble, raw_sub]
    by_cases h1 : e0 + q0 + q2 ≤ e1 + q1 + q3 <;> simp [h1] <;> omega
  have hbu1 : diffAbs q0 q2 + diffAbs q1 q3 ≤ 4 - m4c := by omega
  have hbu2 : diffAbs (e0 + q0 + q2) (e1 + q1 + q3) ≤ 5 - m2c + (4 - m4c) := by omega
  have hlu : loop4 m4c m2c oc rem (diffAbs q0 q2 + diffAbs q1 q3) (diffAbs (e0 + q0 + q2) (e1 + q1 + q3))
      (4 - m4c) (5 - m2c) (9 - oc) (4 - m4c + 1) = false :=
    loop4_sound m4c m2c oc rem (diffAbs q0 q2 + diffAbs q1 q3) (diffAbs (e0 + q0 + q2) (e1 + q1 + q3))
      (4 - m4c) (5 - m2c) (9 - oc) rm4 rm2 ro hnm4_le hnm4_par hrm4_u hm4_par hnev_le hnev_par hrm2_u hm2_par hrem_sum hro_u hoc_par
      (4 - m4c + 1) (by omega)
  simp only [hbu1, hbu2, decide_true, hlu]
  rw [scanD_eq]
  unfold scanD; dsimp only
  simp only [Nat.zero_add, raw_add, raw_ble, raw_shr, Nat.shiftRight_eq_div_pow, hdiv4]
  have hb1 : rem ≤ ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ e % 2 = 1)).card +
      ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ e % 4 = 2)).card +
      ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ e % 4 = 0)).card := by omega
  have hb2 : diffAbs q0 q2 + diffAbs q1 q3 ≤
      ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ e % 4 = 0)).card := by omega
  have hb3 : diffAbs (e0 + q0 + q2) (e1 + q1 + q3) ≤
      ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ e % 4 = 2)).card +
      ((Finset.Icc 1 18).filter (fun e => isActiveD uncov dused (T.d T.i0) e = true ∧ e % 4 = 0)).card := by omega
  simp only [hb1, hb2, hb3, decide_true]
  exact loop4_sound m4c m2c oc rem (diffAbs q0 q2 + diffAbs q1 q3) (diffAbs (e0 + q0 + q2) (e1 + q1 + q3))
    _ _ _ rm4 rm2 ro hnm4_le hnm4_par hrm4_le hm4_par hnev_le hnev_par hrm2_le hm2_par hrem_sum hro_le hoc_par
    (_ + 1) (by omega)

theorem stateInv_insert (T : Tiling0) (used dused rem oc m2c m4c : Nat) (I : Finset (Fin 14))
    (hS : StateInv T used dused rem oc m2c m4c I) (j : Fin 14) (hjI : j ∉ I) :
    let a := T.a j; let d := T.d j
    let m := Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 (a + d)))
                     (Nat.lor (Nat.shiftLeft 1 (a + 2 * d)) (Nat.shiftLeft 1 (a + 3 * d)))
    let noc := match Nat.beq (Nat.land d 1) 1 with | true => oc + 1 | false => oc
    let nm2 := match Nat.beq (Nat.land d 3) 2 with | true => m2c + 1 | false => m2c
    let nm4 := match Nat.beq (Nat.land d 3) 0 with | true => m4c + 1 | false => m4c
    StateInv T (Nat.lor used m) (Nat.lor dused (Nat.shiftLeft 1 d)) (rem - 1) noc nm2 nm4 (insert j I) := by
  dsimp only
  simp only [raw_lor, raw_shl, raw_land, raw_land1, raw_land3, raw_beq]
  have hm_bit : ∀ x, (((1 <<< T.a j) ||| (1 <<< (T.a j + T.d j))) |||
      ((1 <<< (T.a j + 2 * T.d j)) ||| (1 <<< (T.a j + 3 * T.d j)))).testBit x = true ↔
      x ∈ prog0 (T.a j) (T.d j) := by
    intro x
    simp only [Nat.testBit_or, testBit_shl1, Bool.or_eq_true, decide_eq_true_eq, mem_prog0]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨3, by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩
      interval_cases r <;> simp
  refine ⟨Finset.mem_insert_of_mem hS.hi0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Nat.testBit_or, Bool.or_eq_true, hS.hused x hx, hm_bit x]
    simp only [Finset.mem_insert]
    constructor
    · rintro (⟨i, hi, hxi⟩ | hxj)
      · exact ⟨i, Or.inr hi, hxi⟩
      · exact ⟨j, Or.inl rfl, hxj⟩
    · rintro ⟨i, rfl | hi, hxi⟩
      · exact Or.inr hxi
      · exact Or.inl ⟨i, hi, hxi⟩
  · intro e
    rw [Nat.testBit_or, Bool.or_eq_true, hS.hdused e, testBit_shl1, decide_eq_true_eq]
    simp only [Finset.mem_insert]
    constructor
    · rintro (⟨i, hi, hdi⟩ | rfl)
      · exact ⟨i, Or.inr hi, hdi⟩
      · exact ⟨j, Or.inl rfl, rfl⟩
    · rintro ⟨i, rfl | hi, hdi⟩
      · exact Or.inr hdi.symm
      · exact Or.inl ⟨i, hi, hdi⟩
  · rw [hS.hrem]
    have hsub : Finset.univ \ insert j I = (Finset.univ \ I).erase j := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase]
    rw [hsub]
    exact (Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjI⟩)).symm
  · rw [Finset.filter_insert, hS.hoc]
    have hni : j ∉ I.filter (fun i => T.d i % 2 = 1) := fun h => hjI (Finset.mem_filter.mp h).1
    by_cases h : T.d j % 2 = 1 <;> simp [h, Finset.card_insert_of_notMem hni]
  · rw [Finset.filter_insert, hS.hm2]
    have hni : j ∉ I.filter (fun i => T.d i % 4 = 2) := fun h => hjI (Finset.mem_filter.mp h).1
    by_cases h : T.d j % 4 = 2 <;> simp [h, Finset.card_insert_of_notMem hni]
  · rw [Finset.filter_insert, hS.hm4]
    have hni : j ∉ I.filter (fun i => T.d i % 4 = 0) := fun h => hjI (Finset.mem_filter.mp h).1
    by_cases h : T.d j % 4 = 0 <;> simp [h, Finset.card_insert_of_notMem hni]

theorem checkCert_sound (T : Tiling0) :
    ∀ fuel used dused ds rem oc m2c m4c I s s',
      StateInv T used dused rem oc m2c m4c I →
      (∀ e, 1 ≤ e → e ≤ 18 → dused.testBit e = false → e ∈ ds) →
      checkCert (T.d T.i0) fuel used dused ds rem oc m2c m4c s = some s' → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [checkCert] at h
  | succ fuel ih =>
    intro used dused ds rem oc m2c m4c I s s' hS hds hcheck
    unfold checkCert at hcheck
    cases hrem0 : Nat.beq rem 0
    · rw [hrem0] at hcheck; dsimp only at hcheck
      cases hpop : popOp s with
      | none => rw [hpop] at hcheck; simp at hcheck
      | some p =>
        rw [hpop] at hcheck
        rcases p with ⟨op, s1⟩
        dsimp only at hcheck
        cases hop56 : Nat.beq op 56
        · rw [hop56] at hcheck; dsimp only at hcheck
          cases hble56 : Nat.ble 56 op
          · rw [hble56] at hcheck; dsimp only at hcheck
            cases htb : tbit used op
            · rw [htb] at hcheck; dsimp only at hcheck
              have hop_lt : op < 56 := by rw [raw_ble, decide_eq_false_iff_not] at hble56; omega
              have hop_f : used.testBit op = false := by rw [← tbit_eq]; exact htb
              have hcov_op : op ∈ Finset.univ.biUnion (fun i => prog0 (T.a i) (T.d i)) := by
                rw [T.hcov, Finset.mem_range]; exact hop_lt
              obtain ⟨j, -, hjop⟩ := Finset.mem_biUnion.mp hcov_op
              have hjI : j ∉ I := by
                intro hjI
                have := (hS.hused op hop_lt).mpr ⟨j, hjI, hjop⟩
                rw [hop_f] at this; exact Bool.false_ne_true this
              obtain ⟨r, hr, hrop⟩ := mem_prog0.mp hjop
              have hd1 : 1 ≤ T.d j := T.hpos j
              have hd18 : T.d j ≤ 18 := by have := T.hbd j; omega
              have hdu_f : dused.testBit (T.d j) = false := by
                cases h : dused.testBit (T.d j)
                · rfl
                · obtain ⟨i, hiI, hdi⟩ := (hS.hdused _).mp h
                  exact absurd (T.hinj hdi ▸ hiI) hjI
              have hdj_mem : T.d j ∈ ds := hds (T.d j) hd1 hd18 hdu_f
              have htb_pt : ∀ t < 4, tbit used (T.a j + t * T.d j) = false := by
                intro t ht
                rw [tbit_eq]
                have hle : t * T.d j ≤ 3 * T.d j := Nat.mul_le_mul_right (T.d j) (by omega)
                have hlt : T.a j + t * T.d j < 56 := by have := T.hbd j; omega
                cases h : used.testBit (T.a j + t * T.d j)
                · rfl
                · obtain ⟨i, hiI, hi⟩ := (hS.hused _ hlt).mp h
                  have hij : i ≠ j := fun heq => hjI (heq ▸ hiI)
                  exact absurd (mem_prog0.mpr ⟨t, ht, rfl⟩)
                    (Finset.disjoint_left.mp (T.hdisj hij) hi)
              have hds_next : ∀ e, 1 ≤ e → e ≤ 18 →
                  (Nat.lor dused (Nat.shiftLeft 1 (T.d j))).testBit e = false → e ∈ remD (T.d j) ds := by
                intro e he1 he18 hf
                rw [raw_lor, raw_shl, Nat.testBit_or, testBit_shl1, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
                exact mem_remD (hds e he1 he18 hf.1) hf.2
              have hstep_contra : ∀ st st',
                  stepChildL (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) (T.d j)
                    (T.a j) (T.a j + T.d j) (T.a j + 2 * T.d j) (T.a j + 3 * T.d j) st = some st' → False := by
                intro st st' hsc
                unfold stepChildL at hsc; dsimp only at hsc
                have hchild : ∀ hres : checkCert (T.d T.i0) fuel
                    (Nat.lor used (Nat.lor (Nat.lor (Nat.shiftLeft 1 (T.a j)) (Nat.shiftLeft 1 (T.a j + T.d j)))
                      (Nat.lor (Nat.shiftLeft 1 (T.a j + 2 * T.d j)) (Nat.shiftLeft 1 (T.a j + 3 * T.d j)))))
                    (Nat.lor dused (Nat.shiftLeft 1 (T.d j))) (remD (T.d j) ds)
                    (Nat.sub rem 1)
                    (match Nat.beq (Nat.land (T.d j) 1) 1 with | true => Nat.add oc 1 | false => oc)
                    (match Nat.beq (Nat.land (T.d j) 3) 2 with | true => Nat.add m2c 1 | false => m2c)
                    (match Nat.beq (Nat.land (T.d j) 3) 0 with | true => Nat.add m4c 1 | false => m4c)
                    st = some st', False := fun hres =>
                  ih _ _ _ _ _ _ _ (insert j I) st st'
                    (stateInv_insert T used dused rem oc m2c m4c I hS j hjI) hds_next hres
                cases h55 : Nat.beq (T.a j + 3 * T.d j) 55
                · rw [h55] at hsc; exact hchild hsc
                · rw [h55] at hsc; dsimp only at hsc
                  have h55' : T.a j + 3 * T.d j = 55 := Nat.beq_eq.mp h55
                  have hlt := T.hsym j h55'
                  have hbf : Nat.ble (T.d j) (T.d T.i0) = false := by rw [raw_ble]; exact decide_eq_false (by omega)
                  rw [hbf] at hsc; exact hchild hsc
              have hgoL : ∀ curDs st st', T.d j ∈ curDs →
                  goDList (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) op curDs st = some st' → False := by
                intro curDs
                induction curDs with
                | nil => intro _ _ hm _; cases hm
                | cons d suf ihL =>
                  intro st st' hm hgd
                  unfold goDList at hgd; dsimp only at hgd
                  rcases List.mem_cons.mp hm with rfl | hsuf
                  · have hd2 : Nat.shiftLeft (T.d j) 1 = 2 * T.d j := by rw [raw_shl, Nat.shiftLeft_eq]; omega
                    have hd3 : Nat.add (Nat.shiftLeft (T.d j) 1) (T.d j) = 3 * T.d j := by rw [raw_add, hd2]; omega
                    have ht0 := htb_pt 0 (by omega); simp at ht0
                    have ht1 := htb_pt 1 (by omega); simp at ht1
                    have ht2 := htb_pt 2 (by omega)
                    have ht3 := htb_pt 3 (by omega)
                    set s1 := (match Nat.ble 56 (Nat.add op (Nat.add (Nat.shiftLeft (T.d j) 1) (T.d j))) with
                      | true => some st
                      | false =>
                        let a1 := Nat.add op (T.d j)
                        match tbit used a1 with
                        | true => some st
                        | false =>
                          let a2 := Nat.add op (Nat.shiftLeft (T.d j) 1)
                          match tbit used a2 with
                          | true => some st
                          | false =>
                            let a3 := Nat.add op (Nat.add (Nat.shiftLeft (T.d j) 1) (T.d j))
                            match tbit used a3 with
                            | true => some st
                            | false =>
                              stepChildL (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) (T.d j) op a1 a2 a3 st)
                    cases hs1 : s1 with
                    | none => rw [hs1] at hgd; simp at hgd
                    | some st1 =>
                      rw [hs1] at hgd; dsimp only at hgd
                      set s2 := (match Nat.ble (T.d j) op with
                        | false => some st1
                        | true =>
                          match Nat.ble 56 (Nat.add op (Nat.shiftLeft (T.d j) 1)) with
                          | true => some st1
                          | false =>
                            let a := Nat.sub op (T.d j)
                            match tbit used a with
                            | true => some st1
                            | false =>
                              let a2 := Nat.add op (T.d j)
                              match tbit used a2 with
                              | true => some st1
                              | false =>
                                let a3 := Nat.add op (Nat.shiftLeft (T.d j) 1)
                                match tbit used a3 with
                                | true => some st1
                                | false =>
                                  stepChildL (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) (T.d j) a op a2 a3 st1)
                      cases hs2 : s2 with
                      | none => rw [hs2] at hgd; simp at hgd
                      | some st2 =>
                        rw [hs2] at hgd; dsimp only at hgd
                        set s3 := (match Nat.ble (Nat.shiftLeft (T.d j) 1) op with
                          | false => some st2
                          | true =>
                            match Nat.ble 56 (Nat.add op (T.d j)) with
                            | true => some st2
                            | false =>
                              let a := Nat.sub op (Nat.shiftLeft (T.d j) 1)
                              match tbit used a with
                              | true => some st2
                              | false =>
                                let a1 := Nat.sub op (T.d j)
                                match tbit used a1 with
                                | true => some st2
                                | false =>
                                  let a3 := Nat.add op (T.d j)
                                  match tbit used a3 with
                                  | true => some st2
                                  | false =>
                                    stepChildL (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) (T.d j) a a1 op a3 st2)
                        cases hs3 : s3 with
                        | none => rw [hs3] at hgd; simp at hgd
                        | some st3 =>
                          rw [hs3] at hgd; dsimp only at hgd
                          set s4 := (match Nat.ble (Nat.add (Nat.shiftLeft (T.d j) 1) (T.d j)) op with
                            | false => some st3
                            | true =>
                              let a := Nat.sub op (Nat.add (Nat.shiftLeft (T.d j) 1) (T.d j))
                              match tbit used a with
                              | true => some st3
                              | false =>
                                let a1 := Nat.sub op (Nat.shiftLeft (T.d j) 1)
                                match tbit used a1 with
                                | true => some st3
                                | false =>
                                  let a2 := Nat.sub op (T.d j)
                                  match tbit used a2 with
                                  | true => some st3
                                  | false =>
                                    stepChildL (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) (T.d j) a a1 a2 op st3)
                          cases hs4 : s4 with
                          | none => rw [hs4] at hgd; simp at hgd
                          | some st4 =>
                            have hbdj := T.hbd j
                            interval_cases r
                            · dsimp only [s1] at hs1; rw [hd3, hd2] at hs1
                              simp only [raw_ble, raw_add] at hs1
                              rw [show op = T.a j by omega] at hs1
                              simp only [show ¬ 56 ≤ T.a j + 3 * T.d j by omega, decide_false, ht1, ht2, ht3] at hs1
                              exact hstep_contra st st1 hs1
                            · dsimp only [s2] at hs2; rw [hd2] at hs2
                              simp only [raw_ble, raw_add, raw_sub] at hs2
                              rw [decide_eq_true (show T.d j ≤ op by omega),
                                show op + 2 * T.d j = T.a j + 3 * T.d j by omega,
                                show op - T.d j = T.a j by omega,
                                show op + T.d j = T.a j + 2 * T.d j by omega,
                                show op = T.a j + T.d j by omega] at hs2
                              simp only [show ¬ 56 ≤ T.a j + 3 * T.d j by omega, decide_false, ht0, ht2, ht3] at hs2
                              exact hstep_contra st1 st2 hs2
                            · dsimp only [s3] at hs3; rw [hd2] at hs3
                              simp only [raw_ble, raw_add, raw_sub] at hs3
                              rw [decide_eq_true (show 2 * T.d j ≤ op by omega),
                                show op + T.d j = T.a j + 3 * T.d j by omega,
                                show op - 2 * T.d j = T.a j by omega,
                                show op - T.d j = T.a j + T.d j by omega,
                                show op = T.a j + 2 * T.d j by omega] at hs3
                              simp only [show ¬ 56 ≤ T.a j + 3 * T.d j by omega, decide_false, ht0, ht1, ht3] at hs3
                              exact hstep_contra st2 st3 hs3
                            · dsimp only [s4] at hs4; rw [hd3, hd2] at hs4
                              simp only [raw_ble, raw_sub] at hs4
                              rw [decide_eq_true (show 3 * T.d j ≤ op by omega),
                                show op - 3 * T.d j = T.a j by omega,
                                show op - 2 * T.d j = T.a j + T.d j by omega,
                                show op - T.d j = T.a j + 2 * T.d j by omega,
                                show op = T.a j + 3 * T.d j by omega] at hs4
                              simp only [ht0, ht1, ht2] at hs4
                              exact hstep_contra st3 st4 hs4
                  · cases h1 : (match Nat.ble 56 (Nat.add op (Nat.add (Nat.shiftLeft d 1) d)) with
                        | true => some st
                        | false =>
                          let a1 := Nat.add op d
                          match tbit used a1 with
                          | true => some st
                          | false =>
                            let a2 := Nat.add op (Nat.shiftLeft d 1)
                            match tbit used a2 with
                            | true => some st
                            | false =>
                              let a3 := Nat.add op (Nat.add (Nat.shiftLeft d 1) d)
                              match tbit used a3 with
                              | true => some st
                              | false =>
                                stepChildL (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) d op a1 a2 a3 st)
                    · rw [h1] at hgd; simp at hgd
                    · rw [h1] at hgd; dsimp only at hgd
                      cases h2 : (match Nat.ble d op with
                        | false => some _
                        | true =>
                          match Nat.ble 56 (Nat.add op (Nat.shiftLeft d 1)) with
                          | true => some _
                          | false =>
                            let a := Nat.sub op d
                            match tbit used a with
                            | true => some _
                            | false =>
                              let a2 := Nat.add op d
                              match tbit used a2 with
                              | true => some _
                              | false =>
                                let a3 := Nat.add op (Nat.shiftLeft d 1)
                                match tbit used a3 with
                                | true => some _
                                | false =>
                                  stepChildL (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) d a op a2 a3 _)
                      · rw [h2] at hgd; simp at hgd
                      · rw [h2] at hgd; dsimp only at hgd
                        cases h3 : (match Nat.ble (Nat.shiftLeft d 1) op with
                          | false => some _
                          | true =>
                            match Nat.ble 56 (Nat.add op d) with
                            | true => some _
                            | false =>
                              let a := Nat.sub op (Nat.shiftLeft d 1)
                              match tbit used a with
                              | true => some _
                              | false =>
                                let a1 := Nat.sub op d
                                match tbit used a1 with
                                | true => some _
                                | false =>
                                  let a3 := Nat.add op d
                                  match tbit used a3 with
                                  | true => some _
                                  | false =>
                                    stepChildL (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) d a a1 op a3 _)
                        · rw [h3] at hgd; simp at hgd
                        · rw [h3] at hgd; dsimp only at hgd
                          cases h4 : (match Nat.ble (Nat.add (Nat.shiftLeft d 1) d) op with
                            | false => some _
                            | true =>
                              let a := Nat.sub op (Nat.add (Nat.shiftLeft d 1) d)
                              match tbit used a with
                              | true => some _
                              | false =>
                                let a1 := Nat.sub op (Nat.shiftLeft d 1)
                                match tbit used a1 with
                                | true => some _
                                | false =>
                                  let a2 := Nat.sub op d
                                  match tbit used a2 with
                                  | true => some _
                                  | false =>
                                    stepChildL (checkCert (T.d T.i0) fuel) used dused ds rem oc m2c m4c (T.d T.i0) d a a1 a2 op _)
                          · rw [h4] at hgd; simp at hgd
                          · rw [h4] at hgd; dsimp only at hgd
                            exact ihL _ _ hsuf hgd
              exact hgoL ds s1 s' hdj_mem hcheck
            · rw [htb] at hcheck; simp at hcheck
          · rw [hble56] at hcheck; simp at hcheck
        · rw [hop56] at hcheck; dsimp only at hcheck
          have hm4 := checkMod4_sound T used dused rem oc m2c m4c I hS
          rw [hm4] at hcheck; simp at hcheck
    · rw [hrem0] at hcheck; simp at hcheck

/-! ### Modular tree-splitting layer (bounds per-theorem kernel memory) -/

def Refuted (d0 used dused rem oc m2c m4c : Nat) : Prop :=
  ∀ (T : Tiling0) (I : Finset (Fin 14)),
    T.d T.i0 = d0 → StateInv T used dused rem oc m2c m4c I → False

def AllRefuted (d0 : Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat) → Prop
  | [] => True
  | (u, du, r, o, m2, m4) :: rest => Refuted d0 u du r o m2 m4 ∧ AllRefuted d0 rest

def checkTop (d0 fuel used dused rem oc m2c m4c : Nat) (ws : List Nat) : Bool :=
  match checkCert d0 fuel used dused (unusedDList dused 18 []) rem oc m2c m4c (CStream.mk 0 0 ws) with
  | some _ => true
  | none => false

theorem refuted_of_checkTop (d0 fuel used dused rem oc m2c m4c : Nat) (ws : List Nat)
    (h : checkTop d0 fuel used dused rem oc m2c m4c ws = true) :
    Refuted d0 used dused rem oc m2c m4c := by
  intro T I hd0 hS
  subst hd0
  unfold checkTop at h
  cases hcc : checkCert (T.d T.i0) fuel used dused (unusedDList dused 18 []) rem oc m2c m4c (CStream.mk 0 0 ws) with
  | none => rw [hcc] at h; simp at h
  | some s' =>
    exact checkCert_sound T fuel used dused (unusedDList dused 18 []) rem oc m2c m4c I _ s' hS
      (fun e h1 h18 hf => mem_unusedDList dused 18 [] e (Or.inl ⟨h1, h18, hf⟩)) hcc

def collectR (used dused rem oc m2c m4c d0 op d d2 d3 rd : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  match Nat.ble rd op with
  | false => []
  | true =>
    let a := Nat.sub op rd
    let a3 := Nat.add a d3
    match Nat.ble 56 a3 with
    | true => []
    | false =>
      let symSkip := match Nat.beq a3 55 with | true => Nat.ble d d0 | false => false
      match symSkip with
      | true => []
      | false =>
      match tbit used a with
      | true => []
      | false =>
      let a1 := Nat.add a d
      match tbit used a1 with
      | true => []
      | false =>
      let a2 := Nat.add a d2
      match tbit used a2 with
      | true => []
      | false =>
      match tbit used a3 with
      | true => []
      | false =>
        let m := Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 a1))
                         (Nat.lor (Nat.shiftLeft 1 a2) (Nat.shiftLeft 1 a3))
        let noc := match Nat.beq (Nat.land d 1) 1 with | true => Nat.add oc 1 | false => oc
        let nm2 := match Nat.beq (Nat.land d 3) 2 with | true => Nat.add m2c 1 | false => m2c
        let nm4 := match Nat.beq (Nat.land d 3) 0 with | true => Nat.add m4c 1 | false => m4c
        [(Nat.lor used m, Nat.lor dused (Nat.shiftLeft 1 d), Nat.sub rem 1, noc, nm2, nm4)]

def collectD (used dused rem oc m2c m4c d0 op : Nat) : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat)
  | 0 => []
  | dk + 1 =>
    let d := Nat.sub 18 dk
    match tbit dused d with
    | true => collectD used dused rem oc m2c m4c d0 op dk
    | false =>
      let d2 := Nat.shiftLeft d 1
      let d3 := Nat.add d2 d
      collectR used dused rem oc m2c m4c d0 op d d2 d3 0 ++
      collectR used dused rem oc m2c m4c d0 op d d2 d3 d ++
      collectR used dused rem oc m2c m4c d0 op d d2 d3 d2 ++
      collectR used dused rem oc m2c m4c d0 op d d2 d3 d3 ++
      collectD used dused rem oc m2c m4c d0 op dk

theorem allRefuted_mem {d0 : Nat} {xs : List (Nat × Nat × Nat × Nat × Nat × Nat)}
    {u du r o m2 m4 : Nat}
    (hall : AllRefuted d0 xs) (hmem : (u, du, r, o, m2, m4) ∈ xs) :
    Refuted d0 u du r o m2 m4 := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨u', du', r', o', m2', m4'⟩
    rcases hall with ⟨hhd, htl⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | htl_m
    · injection heq with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
      injection h4 with h4 h5; injection h5 with h5 h6
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; exact hhd
    · exact ih htl htl_m

theorem refuted_of_split (d0 used dused rem oc m2c m4c op : Nat)
    (hop : op < 56) (htb : tbit used op = false)
    (kids : List (Nat × Nat × Nat × Nat × Nat × Nat))
    (hkids : collectD used dused rem oc m2c m4c d0 op 18 = kids)
    (hall : AllRefuted d0 kids) :
    Refuted d0 used dused rem oc m2c m4c := by
  intro T I hd0 hS
  subst hd0
  have hop_f : used.testBit op = false := by rw [← tbit_eq]; exact htb
  have hcov_op : op ∈ Finset.univ.biUnion (fun i => prog0 (T.a i) (T.d i)) := by
    rw [T.hcov, Finset.mem_range]; exact hop
  obtain ⟨j, -, hjop⟩ := Finset.mem_biUnion.mp hcov_op
  have hjI : j ∉ I := by
    intro hjI
    have := (hS.hused op hop).mpr ⟨j, hjI, hjop⟩
    rw [hop_f] at this; exact Bool.false_ne_true this
  obtain ⟨r, hr, hrop⟩ := mem_prog0.mp hjop
  have hd1 : 1 ≤ T.d j := T.hpos j
  have hd18 : T.d j ≤ 18 := by have := T.hbd j; omega
  have hdu_f : tbit dused (T.d j) = false := by
    rw [tbit_eq]
    cases h : dused.testBit (T.d j)
    · rfl
    · obtain ⟨i, hiI, hdi⟩ := (hS.hdused _).mp h
      exact absurd (T.hinj hdi ▸ hiI) hjI
  have htb_pt : ∀ t < 4, tbit used (T.a j + t * T.d j) = false := by
    intro t ht
    rw [tbit_eq]
    have hle : t * T.d j ≤ 3 * T.d j := Nat.mul_le_mul_right (T.d j) (by omega)
    have hlt : T.a j + t * T.d j < 56 := by have := T.hbd j; omega
    cases h : used.testBit (T.a j + t * T.d j)
    · rfl
    · obtain ⟨i, hiI, hi⟩ := (hS.hused _ hlt).mp h
      have hij : i ≠ j := fun heq => hjI (heq ▸ hiI)
      exact absurd (mem_prog0.mpr ⟨t, ht, rfl⟩) (Finset.disjoint_left.mp (T.hdisj hij) hi)
  let a := T.a j; let d := T.d j
  let m := Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 (a + d)))
                   (Nat.lor (Nat.shiftLeft 1 (a + 2 * d)) (Nat.shiftLeft 1 (a + 3 * d)))
  let noc := match Nat.beq (Nat.land d 1) 1 with | true => oc + 1 | false => oc
  let nm2 := match Nat.beq (Nat.land d 3) 2 with | true => m2c + 1 | false => m2c
  let nm4 := match Nat.beq (Nat.land d 3) 0 with | true => m4c + 1 | false => m4c
  let stTuple := (Nat.lor used m, Nat.lor dused (Nat.shiftLeft 1 d), rem - 1, noc, nm2, nm4)
  have hmemR : stTuple ∈ collectR used dused rem oc m2c m4c (T.d T.i0) op
      d (Nat.shiftLeft d 1) (Nat.add (Nat.shiftLeft d 1) d) (r * d) := by
    unfold collectR; dsimp only
    have hd2_eq : Nat.shiftLeft d 1 = 2 * d := by rw [raw_shl, Nat.shiftLeft_eq]; omega
    have hd3_eq : Nat.add (Nat.shiftLeft d 1) d = 3 * d := by rw [raw_add, hd2_eq]; omega
    rw [hd3_eq, hd2_eq]
    simp only [raw_ble, raw_sub, raw_add, raw_beq]
    have hrop' : a + r * d = op := hrop
    have hle1 : r * d ≤ op := by omega
    have ha_eq : op - r * d = a := by omega
    have ha3_lt : ¬ 56 ≤ a + 3 * d := by have := T.hbd j; omega
    have hsym_f : (match decide (a + 3 * d = 55) with
        | true => decide (d ≤ T.d T.i0) | false => false) = false := by
      by_cases h55 : a + 3 * d = 55
      · have hlt := T.hsym j h55; simp [h55, show ¬ d ≤ T.d T.i0 by omega]
      · simp [h55]
    simp only [hle1, decide_true, ha_eq, ha3_lt, decide_false, hsym_f]
    have ht0 : tbit used a = false := by simpa [a] using htb_pt 0 (by omega)
    have ht1 : tbit used (a + d) = false := by simpa [a, d] using htb_pt 1 (by omega)
    have ht2 : tbit used (a + 2 * d) = false := htb_pt 2 (by omega)
    have ht3 : tbit used (a + 3 * d) = false := htb_pt 3 (by omega)
    simp only [ht0, ht1, ht2, ht3, ← raw_beq, List.mem_singleton]
    rfl
  have hmemD : ∀ dk, 18 - dk < d → stTuple ∈ collectD used dused rem oc m2c m4c (T.d T.i0) op dk := by
    intro dk
    induction dk with
    | zero => intro hlt; omega
    | succ dk' ihd =>
      intro hlt
      unfold collectD; dsimp only
      by_cases heqd : Nat.sub 18 dk' = d
      · rw [heqd, hdu_f]; dsimp only
        have hd2 : Nat.shiftLeft d 1 = 2 * d := by rw [raw_shl, Nat.shiftLeft_eq]; omega
        have hd3 : Nat.add (Nat.shiftLeft d 1) d = 3 * d := by rw [raw_add, hd2]; omega
        simp only [List.mem_append]
        interval_cases r
        · left; left; left; left; simpa using hmemR
        · left; left; left; right; simpa using hmemR
        · left; left; right; rw [← hd2] at hmemR; exact hmemR
        · left; right; rw [← hd3] at hmemR; exact hmemR
      · have hlt' : 18 - dk' < d := by rw [raw_sub] at heqd; omega
        cases tbit dused (Nat.sub 18 dk')
        · simp only [List.mem_append]; right; exact ihd hlt'
        · exact ihd hlt'
  have hmemKids : stTuple ∈ kids := hkids ▸ hmemD 18 (by omega)
  exact allRefuted_mem hall hmemKids T (insert j I) rfl
    (stateInv_insert T used dused rem oc m2c m4c I hS j hjI)

theorem init_refuted_contra (T : Tiling0) (d0 : Nat) (hd0 : T.d T.i0 = d0)
    (href : Refuted d0
      (Nat.lor (Nat.lor 1 (Nat.shiftLeft 1 d0)) (Nat.lor (Nat.shiftLeft 1 (Nat.mul 2 d0)) (Nat.shiftLeft 1 (Nat.mul 3 d0))))
      (Nat.shiftLeft 1 d0) 13
      (match Nat.beq (Nat.land d0 1) 1 with | true => 1 | false => 0)
      (match Nat.beq (Nat.land d0 3) 2 with | true => 1 | false => 0)
      (match Nat.beq (Nat.land d0 3) 0 with | true => 1 | false => 0)) : False := by
  subst hd0
  let d0 := T.d T.i0
  have hS0 : StateInv T
      (Nat.lor (Nat.lor 1 (Nat.shiftLeft 1 d0)) (Nat.lor (Nat.shiftLeft 1 (Nat.mul 2 d0)) (Nat.shiftLeft 1 (Nat.mul 3 d0))))
      (Nat.shiftLeft 1 d0) 13
      (match Nat.beq (Nat.land d0 1) 1 with | true => 1 | false => 0)
      (match Nat.beq (Nat.land d0 3) 2 with | true => 1 | false => 0)
      (match Nat.beq (Nat.land d0 3) 0 with | true => 1 | false => 0) {T.i0} := by
    simp only [raw_lor, raw_shl, raw_mul, raw_land, raw_land1, raw_land3, raw_beq]
    refine ⟨Finset.mem_singleton_self _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      have hb1 : (1 : Nat).testBit x = decide (x = 0) := by
        cases x with
        | zero => decide
        | succ n =>
          have hlt : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
          rw [Nat.testBit_lt_two_pow hlt]; simp
      simp only [Nat.testBit_or, hb1, testBit_shl1, Bool.or_eq_true, decide_eq_true_eq,
        Finset.mem_singleton, exists_eq_left, mem_prog0, T.ha0, Nat.zero_add]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl))
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨2, by omega, by omega⟩
        · exact ⟨3, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩
        interval_cases r <;> simp [d0]
    · intro e
      simp only [testBit_shl1, decide_eq_true_eq, Finset.mem_singleton, exists_eq_left]
      exact eq_comm
    · have h14 : (Finset.univ : Finset (Fin 14)).card = 14 := by decide
      rw [Finset.card_sdiff, Finset.inter_univ, h14, Finset.card_singleton]
    · by_cases h : T.d T.i0 % 2 = 1 <;> simp [d0, h, Finset.filter_singleton]
    · by_cases h : T.d T.i0 % 4 = 2 <;> simp [d0, h, Finset.filter_singleton]
    · by_cases h : T.d T.i0 % 4 = 0 <;> simp [d0, h, Finset.filter_singleton]
  exact href T {T.i0} rfl hS0

/-! ### Bounded chunk refutation certificates (all leaves <= 400 ops, v4 cert = 112,817 ops) -/

private abbrev R := Refuted
private abbrev C := refuted_of_checkTop
private abbrev S := refuted_of_split
set_option maxHeartbeats 15000000 in
private def n_1 : R 1 0x5500000001248f 0xe 11 2 1 0 := C 1 12 0x5500000001248f 0xe 11 2 1 0 [0xd46e38ddc18f316b8c1b8184e05248,0x25856aa1ae09e2ce0ce38185e2e72f,0xe381892d7e0930b52aa05df824be0b,0x19438ce0be0ca14809258b8b3f7e0f,0xe35e0be38278e0be053c92c5262504,0x1b844be38e04178e382f8269e37278,0xbe28c78df8e38e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_2 : R 1 0x5500000000249f 0xe 11 2 1 0 := C 1 12 0x5500000000249f 0xe 11 2 1 0 [0xe09e38e38e38278e2ee384b8388e05,0xe38e38e06e38e38e38278e38e2ce38,0x520688278e38bf8bb8e38e12278238,0x38ce06e38e06e28238e382f83c6e28,0xd57df8e0b3ebcf820be28acb278e38,0x3846be11af8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_3 : R 1 0x5500000008888f 0x16 11 1 1 1 := C 1 12 0x5500000008888f 0x16 11 1 1 1 [0x32774c21d1ade3828cce1e1428e189,0xe082841b8e38306cca3a718630c14e,0x159af8cf8138308c7830428a338cd0,0xe2d10cc78af5d4de38d46238e05e05,0x38e3830e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_4 : R 1 0x5500000042108f 0x26 11 2 1 0 := C 1 12 0x5500000042108f 0x26 11 2 1 0 [0x79eb0be38238738e2e888e09e05106,0xe1a133b9c289e0f24e245278149e0f,0xe0b22478ebad38a39ce2c48579e36d,0x24a54b278204e38384e0827817838a,0x24ae0812ce2420b17890828b2b824d,0x24bac424fe04108] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_5 : R 1 0x5500000208208f 0x46 11 1 2 0 := C 1 12 0x5500000208208f 0x46 11 1 2 0 [0x238e38138e386cbb78e05e38e38149,0x30ac77e38e3817830ae38e0ae37138,0xe0fe2dbf8e38df8e382862f8e387b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_6 : R 1 0x5500001020408f 0x86 11 2 1 0 := C 1 12 0x5500001020408f 0x86 11 2 1 0 [0xe38bf8e09e05e0de0bb781aa1b8248,0x684a86b8a522e0a2451b81091b81b8,0xb4de052cb146e0490ae3890c126514,0xe16e38138e38e0ae38256e38e05e04,0x38c4c462828138e38bcb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_7 : R 1 0x5500008080808f 0x106 11 1 1 1 := C 1 12 0x5500008080808f 0x106 11 1 1 1 [0xe2fe38bece38e0daf8b6ce2fe09d45,0x2b33381b713818c86f23824de0abb8,0x3082cd186238e06e0624c18c3b8e38,0x27838d246189b49e3824be35e37e38,0x1a61892c98cde2fc739c6e0de38e0b,0xb18934624d27864db68] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_8 : R 1 0x5500040201008f 0x206 11 2 1 0 := C 1 12 0x5500040201008f 0x206 11 2 1 0 [0xe0620a308e0bc4da1c22e206e05284,0xb78a06bb7e0fdde2cd209e38e0524b,0xaa8e2828a2f7e0cc5f2f5bb8e38ded,0x20a1b8e0a6085b81b859472820cc6e,0xd35c70de08b0be1a15f378278e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_9 : R 1 0x5500200802008f 0x406 11 1 2 0 := C 1 12 0x5500200802008f 0x406 11 1 2 0 [0xe082b8e33bace38b2b2ce3c6e0626d,0xdefe29d5ac787249f72698f8138e09,0xe053781493c514454da86349a6fe31,0xe0ae0edc8278178e0837869013818d,0x38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_10 : R 1 0x5501002004008f 0x806 11 2 1 0 := C 1 12 0x5501002004008f 0x806 11 2 1 0 [0xd6f638d781b8e0fe181b8e35e38245,0x238106e38e38b4c284238e29c4d6ca,0x378d782782b8e09404e0c608e0ce10,0x188e383781b83c4186e04265c7836b,0x70c209308278d78d46e09d462f8e1a,0xe194f7e0b2781b7acd2ede114442c9,0xfacbc44e06288acb3cb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_11 : R 1 0x5508008008008f 0x1006 11 1 1 1 := C 1 12 0x5508008008008f 0x1006 11 1 1 1 [0xe38965378e38e1ebb8e38e09e37131,0xe37b75209bf8ab7e38bf8ba3beccf8,0x26de3326fb4de38cde78aa78beee2e,0x36ee0de33d44e2fd6e984286129dee,0x5aae37e08b78e2fe38bcd12fe37bef,0xe2ecf3e2fccd269e35e372cde38138,0x38e38708e05] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_12 : R 1 0x5540020010008f 0x2006 11 2 1 0 := C 1 12 0x5540020010008f 0x2006 11 2 1 0 [0xdf7b71e2de2be38ac5e2fe38e38cf5,0x7b8e38bede38e38cf8e3728811cab1,0xcf8e0b20fa66e2be29e0ca622c4e24,0xe1726db77cefe0fe38e133c8e38e38,0x16dc77b2b731b71de93b8e2ce38e31,0xe0de0accb2c9245e38e38e3726ccc9,0x1887efdede31b0b9242b8b37e382f8,0x1fadfaf724824b288] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_13 : R 1 0x5700080020008f 0x4006 11 1 2 0 := C 1 12 0x5700080020008f 0x4006 11 1 2 0 [0xe04b9ce08bafe38e37e3875bb78cf5,0xbf8e372492f812e2efe38e37e38e38,0xe3811faf8e38e37e0b10be2934d14b,0xe0ce2f14de052f89cb504b8b2c43cb,0x383b8a78cede0ae38338e0d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_14 : R 1 0xd500800080008f 0x10006 11 1 1 1 := C 1 12 0xd500800080008f 0x10006 11 1 1 1 [0x75bb78e2bbf8e382f8e0924b12bd73,0xa3876bb6ce06e0b2a0b2fe38b71e2b,0xe061841a486829120b1b892ae09445,0x44947114d74d249475e31371e2bc49,0xaf8e38aede3838e1b8b35e38c6de09,0xbf522f1ab46d378e0be0bb6fe38bf8,0xc6b278378e38bf5b78b4d378c4b2ec,0xb78b5fe2bbf8e0ec69e38b7892be38,0x16be06b0b18fb483f5e38ab83eae2b,0x3cda8637834b2cbacb24f2cb249346,0x2493ea238e2c24f3cde0f27834924b,0x34927820c16cb6a23524db49b6914c,0x3126f689] (by decide +kernel)
private def n_15 : R 1 0x5500000000000f 0x6 12 1 1 0 := S 1 0x5500000000000f 0x6 12 1 1 0 7 (by decide) (by decide) [(0x5500000001248f,0xe,11,2,1,0),(0x5500000000249f,0xe,11,2,1,0),(0x5500000008888f,0x16,11,1,1,1),(0x5500000042108f,0x26,11,2,1,0),(0x5500000208208f,0x46,11,1,2,0),(0x5500001020408f,0x86,11,2,1,0),(0x5500008080808f,0x106,11,1,1,1),(0x5500040201008f,0x206,11,2,1,0),(0x5500200802008f,0x406,11,1,2,0),(0x5501002004008f,0x806,11,2,1,0),(0x5508008008008f,0x1006,11,1,1,1),(0x5540020010008f,0x2006,11,2,1,0),(0x5700080020008f,0x4006,11,1,2,0),(0xd500800080008f,0x10006,11,1,1,1)] (by decide +kernel) ⟨n_1,n_2,n_3,n_4,n_5,n_6,n_7,n_8,n_9,n_10,n_11,n_12,n_13,n_14,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_16 : R 1 0x9dc8000000000f 0x16 11 1 1 1 := C 1 12 0x9dc8000000000f 0x16 11 1 1 1 [0xe38e078e1e38e27e35e38e38e38d76,0xa38e38e31e38e38e35e38e38e0be29,0xe06e38e38e381c9e38e38e35e38438,0x338328138138e0c2b8e078a4a2410a,0x34a147e388841b893812ae2a20a318,0x587278e29d7880bb08e0a82a487378,0xe38d441e4d71e21214a88124b4e29e,0x527e23e0be38d6621123884882324b,0xe0628484ce384b8121e0ce0ae06ab8,0x362e38138e38d78e088b8113e0fe06,0x1381f8e3852c844e0a478e38d78c47,0x28a2cc88b338138a0d73836d169e2a,0x34de0ae0c349e0ba0c3181f829a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_17 : R 1 0x1dc8800000000f 0x16 11 1 1 1 := C 1 12 0x1dc8800000000f 0x16 11 1 1 1 [0xe082a9e07e2ce0be29e35e38e35c77,0xe06659884c4d1f82e0b2572a26560b,0x24765964ce38d881b8138db81077de,0xc78c78e06e20178160db5d4d2781b8,0x1047ed3e4321e0f1f6e071cae382c7,0x1f1e20d75e211389242c7e28e38247,0x204304e3842ad4de0b107d78378e0d,0xd9f4cbd9f2d370b3cb94610de38e04,0xe234b81f81e3e1f2781b1e38e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_18 : R 1 0x1d60820000000f 0x46 11 1 2 0 := C 1 12 0x1d60820000000f 0x46 11 1 2 0 [0xe38d71e2a278e36771e29a78db8d77,0x828af81d34c9be8c76af8d69bebe2f,0xbf1e31d6aadebf5c6c2781c41b5d6f,0xbece06d78e38db81efe36c78c6bb36,0xe38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_19 : R 1 0x1d50204000000f 0x86 11 2 1 0 := C 1 12 0x1d50204000000f 0x86 11 2 1 0 [0xd7892be35e24aafe28e36e24e2bab7,0xbe9d6dd78b758efe38e36c64aa7aab,0xbefb6fe26e07c67e079a8d4bd782f5,0xdb1e36e0c1efc7654b8c5d69c71a78,0xe38c766dfd78aef886daae07e381f8,0x1b8db1131ad490a2241a89b51a692a,0x64b6b6b72abf8d76af8e36bea] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_20 : R 1 0x1d48080800000f 0x106 11 1 1 1 := C 1 12 0x1d48080800000f 0x106 11 1 1 1 [0xe38e3638ae2888788721ae1ee2dbf7,0xbc93382c42783c62b1a441a9bcf247,0x251d7819fe38e05344378e21c472e0,0xd47e31371b4de2d251251c4535d349,0x2e2e08e05e09211e1e2192115dc70b,0xe2dbef28bc781b82cde38e21e1cbcd,0xd4d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_21 : R 1 0x1d44020100000f 0x206 11 2 1 0 := C 1 12 0x1d44020100000f 0x206 11 2 1 0 [0xe08807b4e38a9388071b8288684276,0x19a12fe051891afb24e0c9b8206e38,0x196406e2f326164189e0c48c20425a,0x1841a278e289e0e11eb6092b175e24,0xdcfe12e0f784596c5ee0725458678d,0x107109e1ec6fe2caf5ae4bf8e38d6d,0x8071071101c5275e0a484e056db21a,0x124a2938792e35] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_22 : R 1 0x1d42008020000f 0x406 11 1 2 0 := C 1 12 0x1d42008020000f 0x406 11 1 2 0 [0xe2fb628c510bbebe2f1f8c789afdf5,0xbf7e1ddf6b78c78bc976f2389b8209,0x177bc9205e093c9149384147e1c278,0x381ebe37e2d1cb278287] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_23 : R 1 0x1d41002004000f 0x806 11 2 1 0 := C 1 12 0x1d41002004000f 0x806 11 2 1 0 [0x1e92851b8207defbf86a9df8bf8d76,0xe382e4163189188d584092782b72f5,0x246ab8bed9b1e37ae4c69b78aafa6f,0x1b8df55ac29424c90a28968c2b828a,0xe3886fdefe2de2d1b88b8938e21e1e,0xe38e35d78b78a6ae35ab5e35b773f1,0xa147d75e31d6fb5ae0cb45] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_24 : R 1 0x1d40800800800f 0x1006 11 1 1 1 := C 1 12 0x1d40800800800f 0x1006 11 1 1 1 [0x1f6a75d6ae24d6d7afe35e38b78db7,0x247251246db8c47befaeabe9b24af8,0x1f5e2bb4520424926b2f81891e428a,0xe381b8dada6faadbf62f1104248184,0xe31c6fe381b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_25 : R 1 0x1d40400200100f 0x2006 11 2 1 0 := C 1 12 0x1d40400200100f 0x2006 11 2 1 0 [0xdb8e38e31e3813823819ca78e2dd77,0x3ebc48378105e38bf8e35e2de29ae8,0xac81473f1e3827822fa78e351b8278,0x276d61daddb5beb16d5842891051a1,0xb78348e04e2dd51d8fbf812bbf1e2f,0xe0624624d20be0624624d20be2fb5b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_26 : R 1 0x1d40200080020f 0x4006 11 1 2 0 := C 1 12 0x1d40200080020f 0x4006 11 1 2 0 [0xe36e2be2d30c73882c20be38e36d77,0x1dbbf8af81c5dabd481c5c6d1e8c78,0x105e052382c7e38e31e05e07c6fe05,0x107178e29e2ae38b351381f810d2b8,0x8b8bf5e352c7c4de381381ca138e0d,0x34640810837530eb4d40cd6b14d107,0xb753cb1f1adee1e48d7b848510f144,0x378c78e351ca3472c5b4de1bbefc78] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_27 : R 1 0x1d40100020004f 0x8006 11 2 1 0 := C 1 12 0x1d40100020004f 0x8006 11 2 1 0 [0x2c838a20420a39ca8d1c8204107149,0xdc762b32f9b16cc23848810a288107,0x3eae2628838420712b3c83383d2e31,0x4a63203cc3d2b0582a83817814a7b6,0x34530528ce0ae381783c599c207285,0x2383382b8e08e28304aeb2ca378285,0xc4c584af8af5e0fbf88e32ed2aaa8c,0x3f8c78ddbc77e389b7d762f83c5e2f,0x3482b8e0c1f8af8d78e0be1bb77e38,0x1bb71205e0a] (by decide +kernel)
private def n_28 : R 1 0x1540000000000f 0x6 12 1 1 0 := S 1 0x1540000000000f 0x6 12 1 1 0 51 (by decide) (by decide) [(0x9dc8000000000f,0x16,11,1,1,1),(0x1dc8800000000f,0x16,11,1,1,1),(0x1d60820000000f,0x46,11,1,2,0),(0x1d50204000000f,0x86,11,2,1,0),(0x1d48080800000f,0x106,11,1,1,1),(0x1d44020100000f,0x206,11,2,1,0),(0x1d42008020000f,0x406,11,1,2,0),(0x1d41002004000f,0x806,11,2,1,0),(0x1d40800800800f,0x1006,11,1,1,1),(0x1d40400200100f,0x2006,11,2,1,0),(0x1d40200080020f,0x4006,11,1,2,0),(0x1d40100020004f,0x8006,11,2,1,0)] (by decide +kernel) ⟨n_16,n_17,n_18,n_19,n_20,n_21,n_22,n_23,n_24,n_25,n_26,n_27,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_29 : R 1 0x9661080000000f 0x2a 11 3 0 0 := C 1 12 0x9661080000000f 0x2a 11 3 0 0 [0x107e20b38261124e38c38e38e35db3,0xe1a3aad86e04e24e38e38bf0e381f8,0x6ec1f5251dac1e7daba70bf8e36d44,0xe2fe2cc2fd4de151e9e071d5a78bdd,0x30e2ac36aebbdbbf56ebbf8e0b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_30 : R 1 0x9650410000000f 0x4a 11 2 1 0 := C 1 12 0x9650410000000f 0x4a 11 2 1 0 [0x58ab78e2adb8ab35845886381e8db0,0x724e38db3e2adb8e2de33b6a933e0a,0xd88b7622f3451e4e36daae10724db8,0x30c210ab6584d98e05ab6204d982a8,0xa985aa] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_31 : R 1 0x9648102000000f 0x8a 11 3 0 0 := C 1 12 0x9648102000000f 0x8a 11 3 0 0 [0xb6d9efbe8a736b3a0ae14ab8e33c36,0x8b3c38e2db302ac7debf8b30cf8bf8,0xb6da87c38b6dd70cdeb3842c138798,0xe1cb6a361cea28e130] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_32 : R 1 0x9644040400000f 0x10a 11 2 0 1 := C 1 12 0x9644040400000f 0x10a 11 2 0 1 [0xb2c10e98e1a0e356ed9b81ebe35b36,0x9f8c38b78cf81b818c128e0e1acc07,0xb78e05345e05bf8e38e23e2dd78e38,0xe08c38b7092d8e37b5e38e24cf8c2c,0x1011021bcc4938b18114] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_33 : R 1 0x9642010080000f 0x20a 11 3 0 0 := C 1 12 0x9642010080000f 0x20a 11 3 0 0 [0xe35e38b0ae0d2c8e04c38e2ce38db3,0xe35b5cc0b36de38db8e2cbefbe5e2b,0xae6db5aed62cd6fbe5e2f96d96fbe1,0xe04e38448d78aeb8d98f8345e38ae3,0x96762abf0c2bd6cbf8dad8efb5e4b0] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_34 : R 1 0x9641004010000f 0x40a 11 2 1 0 := C 1 12 0x9641004010000f 0x40a 11 2 1 0 [0xcf8e38e35b38b73c2cb78a739a4c2a,0xb2020ad6c190cf8e20db8e38bf8bf8,0x69cc2c9366a06b6c364a4b10647bf0] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_35 : R 1 0x9640801002000f 0x80a 11 3 0 0 := C 1 12 0x9640801002000f 0x80a 11 3 0 0 [0xbedd68d99759160da8e0de38a78ab3,0x978e2be24be4e30db8a5db78be5e29,0xab8e2abcb747b78e38e3517812de2d,0x36db2dc35e04563e1d2c55788df147,0xd78db822ae36749bedbf8749bedc29,0xe297f8e2f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_36 : R 1 0x9640400400400f 0x100a 11 2 0 1 := C 1 12 0x9640400400400f 0x100a 11 2 0 1 [0xe38b6ab38b6fe33e05e30e38c38db5,0xe06e05e30cf81b8e0ae28e30e29b36,0xdada6fbf8e04e38b33378107e38ab8,0xe387b6b38b2d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_37 : R 1 0x9640200100080f 0x200a 11 3 0 0 := C 1 12 0x9640200100080f 0x200a 11 3 0 0 [0xe38dac2855c7e2fcda3454cacc9e04,0xe0e3385061efcc7147307445e07e0a,0x3b8e09e33aa0e2018ae35bf3b06db8,0xcf8c2ce38247db81b6bd1e1b1491c6,0x2d3aae07e2f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_38 : R 1 0x9640100040010f 0x400a 11 2 1 0 := C 1 12 0x9640100040010f 0x400a 11 2 1 0 [0xaacbcc11ae0acf8e2f12ae38e38db0,0xd862847ac106ab3b4ca38d8a128d9e,0x80ab38e38db3e06db8a8c2c7138db8,0xb73] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_39 : R 1 0x9640080010002f 0x800a 11 3 0 0 := C 1 12 0x9640080010002f 0x800a 11 3 0 0 [0x778238e38d84804e211f8e38db3d6f,0x6ace3872ce38e382b8d78e38e38db8,0xa66e2ad6ce299f3b70e3040ee1218e,0xe2acf8e33438e209aaab89a4d6ce38,0x57334d247778b35e38d78b2de1ba78,0x22de08b6be33a78e38b2c2f8b111f5,0xa59273e2ba78aacb479ecb29d491f8,0x9b7336bce91191f81adaeb9ed] (by decide +kernel)
private def n_40 : R 1 0x9240000000000f 0xa 12 2 0 0 := S 1 0x9240000000000f 0xa 12 2 0 0 50 (by decide) (by decide) [(0x9661080000000f,0x2a,11,3,0,0),(0x9650410000000f,0x4a,11,2,1,0),(0x9648102000000f,0x8a,11,3,0,0),(0x9644040400000f,0x10a,11,2,0,1),(0x9642010080000f,0x20a,11,3,0,0),(0x9641004010000f,0x40a,11,2,1,0),(0x9640801002000f,0x80a,11,3,0,0),(0x9640400400400f,0x100a,11,2,0,1),(0x9640200100080f,0x200a,11,3,0,0),(0x9640100040010f,0x400a,11,2,1,0),(0x9640080010002f,0x800a,11,3,0,0)] (by decide +kernel) ⟨n_29,n_30,n_31,n_32,n_33,n_34,n_35,n_36,n_37,n_38,n_39,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_41 : R 1 0x1248000000000f 0xa 12 2 0 0 := C 1 13 0x1248000000000f 0xa 12 2 0 0 [0xb23df8df5e2cd6fe1f1afd75db7cb3,0x4cf247d6fbc6e2fd4f175e38df8df6,0xc38db7d6ce13df0bf82467a9bf0da3,0xe387daca0e38e381e0e38875c38b2f,0xe24de2892df24b7caadb8e2fe38bf8,0xda1d44928dea8b591aa20cb62a212a,0xbf28383e182ad94704284838e109b5,0x8b0d9a28a11810adb210ad6abedaa9,0x41cc24ca02845b2e08ca429ddf8220,0xd52d6f4dfd78e37c0f1edd6cbe4930,0xd6d9091071c42af7b79f5e389f5289,0xbf0aaab2cbc48e31f7a8ae0bdea932,0x3631f7b6fc2d107df8b5bbe5cb0e38,0xc859ec72cdf0d63976cb8bf8bdddf7,0xc8da6dbcd1d31efddc7847b0445bed,0xc2ae1caafb3886fbecdaacb8d86b2c,0xd69e387f5e127ecbf8d78135df6c11,0x80818d7d38f5d76dc9978e2fcb8b38,0xa8410aaadbdee2dbf6809e191f5d75,0x1b6e2adb71a27c8937e0ab77db5cb6,0x878878137d6d38ae13caad8734d2c7,0xe22aa2dafdf2b6d1452f8e32e38c8b,0x4103b211fe2ce2943882cbefc2fb37,0xcb8c367b292058a3b2c2448b20ae12,0x212138206e04e05bc7e32b38b70e30,0xe04c2fb70a9fc2ae2de042ca2e538b,0xc36bf8c91447bd14474511ef1d36dd,0xc197cb9d3d8fe05847d78c2aab8e30,0x147a6d169e1ca8b7f8845ca7de76cb,0xe37861378e211476cf34dbef9f82c7,0xe0db78b6f3cd36fdad2f64862cfe0d,0xb6a9b852ac0412ab78b6acb8aadc36,0x838e3264a2f2e389f8e30d7829eb78,0x20acb0e38378e0728821613896dc26,0x2dcaf230e2db6fdf822fc2dd78] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_42 : R 1 0x1519102000000f 0x92 11 2 0 1 := C 1 12 0x1519102000000f 0x92 11 2 0 1 [0xa6f69a8c56c624b22924b245e2fb77,0xe35dad69edb3e35e2a9f8e2ae2fe27,0xe38988a7529aaa01126b8e35e05878,0x445b8ac502f59711dedb3bf1bf1e38,0xa78175b5e8f82a0e23826ce38f12c4,0xe388c8e05e35e31e362f81b3169] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_43 : R 1 0x1515040400000f 0x112 11 1 0 2 := C 1 12 0x1515040400000f 0x112 11 1 0 2 [0xe063d6e1e76e9b8bf8e14878df8cf6,0xb9fe0bbf8d78e27e38e389b8debdf1,0x909e31e25bb8c78bf8b73e37e38d75,0xcf571c4b31aee38205e331b8d78be1,0xe3359eadeb8f7901f853830fb75e0c,0x30c31c50c408610208608138] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_44 : R 1 0x1513010080000f 0x212 11 2 0 1 := C 1 12 0x1513010080000f 0x212 11 2 0 1 [0xe38e36e0abb8e2f238e2fe2de38db5,0x1c9146e12db8c78e33b77e33cefdf8,0xbf3b77923e38df6b77da3ce490d3c8,0xb78e2f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_45 : R 1 0x1511801002000f 0x812 11 2 0 1 := C 1 12 0x1511801002000f 0x812 11 2 0 1 [0xe38b4b8f8233b78cf8e2be37e38d76,0xaf1d6a184bb8bf5af81c9878cf8bef,0xb78d4b2e32785ae629835af8bf5e37,0x28729824c13812f2f58ad2c5238e31,0x38b71e38b75a8710a10ce04] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_46 : R 1 0x1511400400400f 0x1012 11 1 0 2 := C 1 12 0x1511400400400f 0x1012 11 1 0 2 [0x238d6a79829db88aebe33e33e38df6,0x214e38df8af8dee205e2f1b8178178,0x205e35c787b3e2de14833191e312c8,0x32ae0b2382e4229211] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_47 : R 1 0x1511200100080f 0x2012 11 2 0 1 := C 1 12 0x1511200100080f 0x2012 11 2 0 1 [0x46fe387782b8e2b4ce288e38e38db7,0xdb3bf3d62db8db8e22e08c78e2dd73,0x1f8e381471c5e04e11248e07345e38,0xd788d1af3e214b1e38e33dafd73e05,0x38e07289e33dade35d78e33] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_48 : R 1 0x1511100040010f 0x4012 11 1 1 1 := C 1 12 0x1511100040010f 0x4012 11 1 1 1 [0xe2de33e35e2fe2ad78c78e2fe38df6,0x82fe33adc2c4e042c62458ca29acdb,0x69e9b19b8e048c6b78e26bb86b8e04,0xb492b828f25a40b344722e2e286e05,0xb8430b28a289b8ee1ce3851cb9ab98,0x2732b8e38dde146e0ccce7851ae3b8,0xe0ce071c5786e0e13889ee0caae106,0x3839a338e0428a106df8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_49 : R 1 0x1511080010002f 0x8012 11 2 0 1 := C 1 12 0x1511080010002f 0x8012 11 2 0 1 [0xe384a26afcf17b3d47e3169ad71bc8,0xc73c78e07475d4bbc91f1e0788bcf1,0x2442b810ccef34a706109307d622f8,0x1cbbcae0c34d675b89bf7e09353ccd,0xc789aab8c45ae09704db8247760a4a,0x30e68e1b6c6d6a2e0a68ed4c10c818,0x89a10cac628698618edb810612e6ae,0xdb5b783cb2c7ac7ae9cc711a12b687,0x38777c71d76c75b6bd4ec4610e] (by decide +kernel)
private def n_50 : R 1 0x1111000000000f 0x12 12 1 0 1 := S 1 0x1111000000000f 0x12 12 1 0 1 50 (by decide) (by decide) [(0x1519102000000f,0x92,11,2,0,1),(0x1515040400000f,0x112,11,1,0,2),(0x1513010080000f,0x212,11,2,0,1),(0x1511801002000f,0x812,11,2,0,1),(0x1511400400400f,0x1012,11,1,0,2),(0x1511200100080f,0x2012,11,2,0,1),(0x1511100040010f,0x4012,11,1,1,1),(0x1511080010002f,0x8012,11,2,0,1)] (by decide +kernel) ⟨n_42,n_43,n_44,n_45,n_46,n_47,n_48,n_49,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_51 : R 1 0x1084200000000f 0x22 12 2 0 0 := C 1 13 0x1084200000000f 0x22 12 2 0 0 [0xe38cb8badc38e38e30e38e38e32db3,0xcb8a0ce30e08e08c38e30b78106e38,0xe2de30e2be21cb0b9db889ace38e38,0xe38e38b1ce1cc30e30b6ee38e38786,0x2f8df8af8df5c50b3890829c6182a8,0x3f8d4f277e377e2b8d1528b8b384c9,0x1f7cb7a6be2ea72d7868ae2cad9275,0x106ad5253175186122e08d72e38e38,0xd68caee2c698218e322493c53b83b7,0x65da783f8ad812edcc8b2e38df58b2,0xe38adcaf8cae3cb2eee09bb8af7e38,0xc71af7e30dae618df0bb8ddfdb1cb5,0xe37e30db8c77e2916bdf1e30c78c36,0xdb5e047f7cb8c38df2e38c38df0dad,0xdb1d711ecb1ebb7d78870df1c37e32,0xe36cb5b61db5db1b6bb5d1f5c77e2e,0xb30c38daccaeb38c38c2ede1bb0db8,0xe31cb7b6d1f16f7c5f9f7dadc71c32,0x1aedf5cb8e221b1a6dde17f0e3624b,0xb9fd46177d70d877f0d6ddf7c77c78,0x4b8c2d12cc23d49b77bb8badc38c84,0xd70d6dc9ec38e31c6cc32da97f2c72,0x231c6dcb2bb28dee09c35caee21df8,0xa] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_52 : R 1 0x1041040000000f 0x42 12 1 1 0 := C 1 13 0x1041040000000f 0x42 12 1 1 0 [0xe389a9e21e31e38e1ee389b8cafd76,0xb2ce26cb8e38b31c77bf8272a78a71,0xa6fe38cabb2bde66491ecaf16e9bf8,0xe0710a12cc78e37ca924d987e32e31,0xa6cbd11f8c6fb2fb38e38c72df81ea,0xe0ce388dec38e38cb8cf5cf8d77be6,0x14a82de38d72e33df5e35a77e30cb8,0xd5bcf7d72ddfcc7d70ae0d464a0c11,0x171e35e35c38cf8cf8e38df2b78cf2,0xe19bf3c381a0aacc38b38ab8e29e30,0xe0b76ae35bf5a78e2ce31b2cab812c,0xc38a86178e35c38e38e35e38e38df2,0x2c5e04e31bf89b5c38e2ae38cefe31,0xc77b38bcc11ae1b6a6e31e2fb6ac2c,0xc70e33e38af8171e31c38ad7b71e38,0xb70c67c381cac37ded833af7c37b78,0x1861f8238e0e861cc6c8be316ca6ca,0xe04832c0ee04838bf2c381863b8df0,0xc9a738638cb0e19e38bf0e38120cb8,0xe3364be38e07e31c07b73e1dc71df0,0x138c467c4e241a012c930138e06e38,0xc6dab8e38c38d78e301b0406e20e06,0xcf2e38238c6fc38b31bc7def938e2a,0x3c7d78d6fc14b70e2ab78cd4b70e38,0xc78cecbf5c38e2ce1eab87b8e2ae37,0xd75bf0e2dd7892ae2db247f86f8ded,0x4ac2868781ce786b30b2c71bdc6304,0xcb81acbddc70c6c338c37b381ca338,0xc38df8ce76da4a1347c38e38b70e33,0x6b878a28ad58131e35df0171d70e2d,0x238c7072ce2ce38e08aacd787aaa9c,0x7491072922b8b2f244c04108af8bf0,0x820471aa8abf0b2d6aaaac1ca4ac] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_53 : R 1 0x1570408000000f 0x86 11 2 1 0 := C 1 12 0x1570408000000f 0x86 11 2 1 0 [0x19b2f8271e36838938db8e31e36d77,0xa35db8be9e2fe38cf53719c819b19b,0x5a324c247d76e06cc91c75088a9e1a,0x3716ebc76e1dc73d78e36347c75bf1,0x2bacb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_54 : R 1 0x34b0408000000f 0x8a 11 3 0 0 := C 1 12 0x34b0408000000f 0x8a 11 3 0 0 [0xa671479e1cf8e0a138bb8db8e38c37,0x1b0e27cf0daae36e23178e21a4d8e9,0xaf18f19739738c5bab2ebe30cf1238,0x2c52e3171e362f8ae2d85978551447,0x2b2cb20514bb89] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_55 : R 1 0x14b2408000000f 0x8a 11 3 0 0 := C 1 12 0x14b2408000000f 0x8a 11 3 0 0 [0x9f7cf8e05c0b178938908e38e38db5,0xcf6df7c70df8c36cf86e7e08c78db8,0x5f82eec4bbb1df3d91163161e21] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_56 : R 1 0x5464408000000f 0x92 11 2 0 1 := C 1 12 0x5464408000000f 0x92 11 2 0 1 [0xc784b8309c38bf8cf8d69e38e2fe37,0xbf8d6be07cf8cf0d73e2fe388b0af8,0x2ef345e0ba782e994b2cdc78107e31,0x33e2be3571dc0d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_57 : R 1 0x1424448400000f 0x182 11 2 0 1 := C 1 12 0x1424448400000f 0x182 11 2 0 1 [0xc38189121e2eb38bb8e2fd60786c36,0xc18c1b3c0812c5101b8e24e38e33] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_58 : R 1 0x1422418080000f 0x282 11 3 0 0 := C 1 12 0x1422418080000f 0x282 11 3 0 0 [0xc08bb5648aeb2f8bb8aece30af8bf7,0xd6184d64f64b8cb2196f8b36c78948,0x547235c1cab01f8d6f8f5bb8bf8c33,0xbc91f8e07af58e1cf0bb1be1bf886b,0xc71] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_59 : R 1 0x142140c010000f 0x482 11 2 1 0 := C 1 12 0x142140c010000f 0x482 11 2 1 0 [0xe20e38d6cb303241b8861d73cf7dae,0xe2bb301b0386e17e05e1a81012ccf3,0x88e2b0c381f039c1b812ce3182cc38,0xda26aae2c89a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_60 : R 1 0x1420c09002000f 0x882 11 3 0 0 := C 1 12 0x1420c09002000f 0x882 11 3 0 0 [0xd78a6c2cab07a4b6f1e17978a75e37,0x38e05ac7c75c31db8cf0c36] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_61 : R 1 0x1420608100080f 0x2082 11 3 0 0 := C 1 12 0x1420608100080f 0x2082 11 3 0 0 [0xe2fe3724e19c820b38bee1c5d78df6,0xb2ec5423032ea0472ec0d873cdd107,0x2a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_62 : R 1 0x1420508040010f 0x4082 11 2 1 0 := C 1 12 0x1420508040010f 0x4082 11 2 1 0 [0x3388b3d8a333306bdb321bf5e33db0,0xb36cf8336bb8306e38106dae38b106,0x71cab8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_63 : R 1 0x1420488010002f 0x8082 11 3 0 0 := C 1 12 0x1420488010002f 0x8082 11 3 0 0 [0x248a78af8c2caef1ca74be38a6f235,0x2782c41872a924b9061cb10a1c64e9,0xc77469c69cf1bcd34b2f8dca3b85e9,0x5f8e38e04bf8e089f3e38e376cdb33,0xc36e29e36beccf1ce9e37909208] (by decide +kernel)
private def n_64 : R 1 0x1020408000000f 0x82 12 2 0 0 := S 1 0x1020408000000f 0x82 12 2 0 0 50 (by decide) (by decide) [(0x1570408000000f,0x86,11,2,1,0),(0x34b0408000000f,0x8a,11,3,0,0),(0x14b2408000000f,0x8a,11,3,0,0),(0x5464408000000f,0x92,11,2,0,1),(0x1424448400000f,0x182,11,2,0,1),(0x1422418080000f,0x282,11,3,0,0),(0x142140c010000f,0x482,11,2,1,0),(0x1420c09002000f,0x882,11,3,0,0),(0x1420608100080f,0x2082,11,3,0,0),(0x1420508040010f,0x4082,11,2,1,0),(0x1420488010002f,0x8082,11,3,0,0)] (by decide +kernel) ⟨n_53,n_54,n_55,n_56,n_57,n_58,n_59,n_60,n_61,n_62,n_63,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_65 : R 1 0x1259101000000f 0x10a 11 2 0 1 := C 1 12 0x1259101000000f 0x10a 11 2 0 1 [0x1f7db5c381f8cf5db5cf6bf3db0d72,0x30bcd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_66 : R 1 0x1059301000000f 0x10a 11 2 0 1 := C 1 12 0x1059301000000f 0x10a 11 2 0 1 [0x6b6e07c1249edb52b822fe381f6c32,0x301f0830e09296] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_67 : R 1 0x5454101000000f 0x112 11 1 0 2 := C 1 12 0x5454101000000f 0x112 11 1 0 2 [0xe0be05e38e38d78e2de2fe38e35e37,0xa1fbf8cf8cf8bf8e26cf8c78e389f8,0xe07e33e38be5ccc889e38309878c61,0xbef9b8e07c75e2b187c4c846e275a7,0x488484973e04c569717f1cc7c2fd78,0xb70e337f8bf874de08138e0f145138,0xcf8d498e1e20245e35e09e2de38278,0xcf3225965e1668820960825380a178,0xe35bf8438ae9d4fe381b89f8e38e30,0xd70e38e27e1f9f1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_68 : R 1 0x1454501000000f 0x112 11 1 0 2 := C 1 12 0x1454501000000f 0x112 11 1 0 2 [0xe33e35e12bf8b784b02921b8e38db7,0xbefe388781b8cf1e20e38d78db8c2d,0xdb8c6fc71af3bf8e387ebe387c7d75,0xc38d73e0719fd60d6fdb8e21e0f1b5,0x386276e30e38138bf8af8d71d9dc61,0x4384b5c10e25438973d73190838e38,0x81222d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_69 : R 1 0x1054541000000f 0x112 11 1 0 2 := C 1 12 0x1054541000000f 0x112 11 1 0 2 [0xe35cb8d50e094101b8e31e38e31bf0,0x838485c78cf6e18b78cb6e2b8f59f2,0x6a5d86e3812ddb8db2187af8e21238,0x29] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_70 : R 1 0x3050911000000f 0x182 11 2 0 1 := C 1 12 0x3050911000000f 0x182 11 2 0 1 [0xae999acb81041aae17e29e32ab8bf6,0xe07e33a185b1c307f8af8af3c89e31,0x7b1bf0c6a1b823226db46e18c33107,0x8b8af18aa89ea31e2f60a4b2c388b7,0xe0a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_71 : R 1 0x1050911200000f 0x182 11 2 0 1 := C 1 12 0x1050911200000f 0x182 11 2 0 1 [0xbf8889178deb21ee384a2af8aa2cb6,0xc38747e33a18e071b07f3a6bcb89b8,0xe22e22ddec6fc081f88b2e26e1861a,0x8b8ae26e2c6a878c5e1e260a4b2c38,0xe0a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_72 : R 1 0x1050181100200f 0x902 11 2 0 1 := C 1 12 0x1050181100200f 0x902 11 2 0 1 [0x2452117f84751ea1847f8c4c116db2,0x6b827687124424524915351fe26190,0x508508212bc6178d761e211168ac66] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_73 : R 1 0x1050141040040f 0x1102 11 1 0 2 := C 1 12 0x1050141040040f 0x1102 11 1 0 2 [0xcf2d874cd232c0c238204c30c04d86,0xe046aa688cb61c58043901323ce138,0x20468c68edb0c32304c386a6a87110,0x123aadaadb23283b81dec04] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_74 : R 1 0x1050121010008f 0x2102 11 2 0 1 := C 1 12 0x1050121010008f 0x2102 11 2 0 1 [0xab6a96db3138af1daae2f6187aac32,0xab89a2e381869af5b85a2618c306b8,0xaa8e2fdcb34b763e2f8f56afd6aa30,0xa22daa48980be38106e35e05e2bd6a,0x311b6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_75 : R 1 0x1050111004001f 0x4102 11 1 1 1 := C 1 12 0x1050111004001f 0x4102 11 1 1 1 [0xe35bf824e1abdd8ab5e318868aacb6,0x1b2a9828acb8c35b4d40f5b319a1b5,0xc32bd12b8cc6e0ae06e38cb0d77e0e,0x3983056afd787b020aaf1a98ab361e,0xc1e3ce16a387c0caaa38ee382a2ab8,0x2c730ad781e868b2c9222e38210338,0xe28] (by decide +kernel)
private def n_76 : R 1 0x1010101000000f 0x102 12 1 0 1 := S 1 0x1010101000000f 0x102 12 1 0 1 46 (by decide) (by decide) [(0x1259101000000f,0x10a,11,2,0,1),(0x1059301000000f,0x10a,11,2,0,1),(0x5454101000000f,0x112,11,1,0,2),(0x1454501000000f,0x112,11,1,0,2),(0x1054541000000f,0x112,11,1,0,2),(0x3050911000000f,0x182,11,2,0,1),(0x1050911200000f,0x182,11,2,0,1),(0x1050181100200f,0x902,11,2,0,1),(0x1050141040040f,0x1102,11,1,0,2),(0x1050121010008f,0x2102,11,2,0,1),(0x1050111004001f,0x4102,11,1,1,1)] (by decide +kernel) ⟨n_65,n_66,n_67,n_68,n_69,n_70,n_71,n_72,n_73,n_74,n_75,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_77 : R 1 0xba08040200000f 0x206 11 2 1 0 := C 1 12 0xba08040200000f 0x206 11 2 1 0 [0xb2f48ae04e36b78e06830e38e36e2e,0xe38e30cb8e38e38e32e2ac27bf8e30,0x10a1e6304e30c28e38b38e1f5ece2f,0xb78e38db8e38e2fc38e381db2c5c8d,0x1b8146e052071b81482b8e383f8ab8,0x7b2c238207e0ca866aa40c24e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_78 : R 1 0x3a88040200000f 0x206 11 2 1 0 := C 1 12 0x3a88040200000f 0x206 11 2 1 0 [0x25c1b6c1f4f7c38130e36e38e38dee,0xdf8cb7b68e2db20caa4b6e1cb2ddca,0xa70e0ae07e387e5e389e9e30e38dcf,0xc879767f82b8c36e37e1de28a61e38,0x18cda57cae07c85288a3034a211b78,0xe2ce38284df6e36c38e38df0e30e32,0xe0520ae0d3f8e2ce09b2c2975cf4c5,0x72ae081f8d9a3322066b8e052371c6,0x1c1c6b32238] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_79 : R 1 0x1aa8040200000f 0x206 11 2 1 0 := C 1 12 0x1aa8040200000f 0x206 11 2 1 0 [0x9f8228608e06b8a7381e7206e2ec37,0x1b2c38d7628994418a944187e1bcae,0x9551785784e1d78e2cd4f3eee23d78,0x223e112cb3ee3ca1382f81f83df147,0x870e1ccb896cd78db8cb2c07288188,0xe0fd702848f8975870d7819cca1346,0xcb5c38cb8ab8cb87e5e32e2ce35e2e,0x38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_80 : R 1 0x322a040200000f 0x212 11 2 0 1 := C 1 12 0x322a040200000f 0x212 11 2 0 1 [0xe388eacf87aae32933e38cf8e2edb7,0x1052c88f0aafcf8a38bb2e38138838,0xe04b36772bf37e8cf89f3e32bae9f3,0xe1ccaed9e7f0776db0b852cdc9faac,0x8ef7f0cf8e06cf83f27f8973e32] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_81 : R 1 0x122a240200000f 0x212 11 2 0 1 := C 1 12 0x122a240200000f 0x212 11 2 0 1 [0xe36d555632537f8df8caab38e37d73,0xb36bdd177df2c2ea847b8bb0d78b38,0x38270c36] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_82 : R 1 0x5218840200000f 0x222 11 3 0 0 := C 1 12 0x5218840200000f 0x222 11 3 0 0 [0x72eba17f2e1eb78cefcc85aed73b77,0x738ab2e1c91ccb2] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_83 : R 1 0x120c0c1200000f 0x282 11 3 0 0 := C 1 12 0x120c0c1200000f 0x282 11 3 0 0 [0xd78bc925dd78b2492fa1e504e2ecb6,0xe2dd5dd77e38de8c2f29ebace071cd,0xdefd707b5df8b70cf81c460a48a530,0x35b8881ebf8cadd6fb35] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_84 : R 1 0x1208842208000f 0x602 11 2 1 0 := C 1 12 0x1208842208000f 0x602 11 2 1 0 [0xe38b78a6fcefc36bdbab86f3e30d77,0xbefb6dbef46324fbd1e09cc76f2978,0x85bbf3db8bb5e0b2daa78cad1e3d76,0x5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_85 : R 1 0x1208440a01000f 0xa02 11 3 0 0 := C 1 12 0x1208440a01000f 0xa02 11 3 0 0 [0x7eeb8d3cd24ba4d54dd6c80ee2edc4,0x2ca1cdded273e0fd6e70e60c188dec,0xcb671618834e1d8e0d20828f34d5ae,0x37a88588] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_86 : R 1 0x1208140280040f 0x2202 11 3 0 0 := C 1 12 0x1208140280040f 0x2202 11 3 0 0 [0x9538473874c4d6c773bb6e07d73c37,0xb84209e07e0720d1c7cc686db69cea,0x71f71c2cdb9fb6395fcf5470e2ebe6,0x7dc7f8b6c738730e1f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_87 : R 1 0x12080c0220008f 0x4202 11 2 1 0 := C 1 12 0x12080c0220008f 0x4202 11 2 1 0 [0xe35cf8128bb8e32e38d6de2fc2ecf7,0x3444cbd4915d2ca178baecafe2ee36,0x3c9138875] (by decide +kernel)
private def n_88 : R 1 0x1008040200000f 0x202 12 2 0 0 := S 1 0x1008040200000f 0x202 12 2 0 0 49 (by decide) (by decide) [(0xba08040200000f,0x206,11,2,1,0),(0x3a88040200000f,0x206,11,2,1,0),(0x1aa8040200000f,0x206,11,2,1,0),(0x322a040200000f,0x212,11,2,0,1),(0x122a240200000f,0x212,11,2,0,1),(0x5218840200000f,0x222,11,3,0,0),(0x120c0c1200000f,0x282,11,3,0,0),(0x1208842208000f,0x602,11,2,1,0),(0x1208440a01000f,0xa02,11,3,0,0),(0x1208140280040f,0x2202,11,3,0,0),(0x12080c0220008f,0x4202,11,2,1,0)] (by decide +kernel) ⟨n_77,n_78,n_79,n_80,n_81,n_82,n_83,n_84,n_85,n_86,n_87,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_89 : R 1 0x1004010040000f 0x402 12 1 1 0 := C 1 13 0x1004010040000f 0x402 12 1 1 0 [0x1732c8cc434e53840e29e48ecf61b2,0x2a299e108e382f814bac4d713c4e0f,0xd7889e39e39cdb8e0739d10574e145,0xdb8c4441410a10a238e38cf8c71348,0x252d8490a38c926cf849028c9a640a,0x238608138d76dcee298f89b6cc9389,0x988d8eaca21f20513626b923e36c6b,0xe38af3db8135db828c28599e21e15e,0xcf0c78e30e38e04e1a72320e630938,0xe12cc8e26b46a30b88cee2decf8e2e,0xe387b87adc3872dcce1303a4e1fe24,0xd58e30e38c38df6b8438491ebb8bad,0xc488b1230df1c70d78c2ee3392dd71,0xe35e33db591eb70b4e2b8e30cf8938,0x1449a4c2ee38c782c7c31718c38738,0xbb6c2edb0bb8933dace3091a99ec2e,0x3067acc382afe2fbb8d8bd78db5bab,0xdb5e38a2fa228587aee1ea1e95a686,0xe1aa2c8b87aee23cf3a6e7addb8dec,0xda6b9861ccf62b1678205cf1cca71a,0x8edb38aece1ac2eba8e26adabb8d6c,0xc38e30e38224e04938c1fa68e37e38,0xb37c30c2e69eb38cf7baf9acb9fdee,0xcc652edb8bafe2fb38e2fe38a35c2c,0xb78d76210406e2ce35bf62044a9ce9,0x74ae381cbe38148938e38d76210406,0x21c7abd9eb1cdacc33dae31041cb38,0xe35ada178e3112cc30b30c64c64b36,0xe30e31c36b30ac9185e21c71a24c30,0xc38bf5e33bb8a52e0910e10ee226b6,0x1a1b8b738d70e1ccefe38c2ed706ae,0xdab6b0c089b0bb8d766ae6aec10212,0xe386afe27] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_90 : R 1 0x5922004008000f 0x80a 11 3 0 0 := C 1 12 0x5922004008000f 0x80a 11 3 0 0 [0xbf8c782781f8ca8dd7b2b963aacbf5,0x22edf8e38c719efe32178e0624f1b2,0xbf8e2ac7826b96fb38e38cb7967e37,0x249e0f1f876be0fc77bf8e1dbeeb31,0xc72938be1e32e2a8f2e28c72bf71b8,0x96dddd11f7e09e2b1ef6ef6eb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_91 : R 1 0x5446004008000f 0x812 11 2 0 1 := C 1 12 0x5446004008000f 0x812 11 2 0 1 [0xe06c44278cf8cf8c78e2fb78e33e37,0x1c6e38178e311f81d87e2590c04e38,0xe0c278e0ce3832486136dcd020de10,0xaf5e38e38e30e3828d938d78e3834c,0x1f82a8e38e30cc9c6fb1d321b4dc64,0x86fe38e38af5bf814a378e3824be25,0xd78] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_92 : R 1 0x5212804008000f 0x822 11 3 0 0 := C 1 12 0x5212804008000f 0x822 11 3 0 0 [0xbb842a664ca8c8fe091b812ee2ac2f,0xaf7d4c20612ee21deededcb5ac4a32,0xe25cebd4d46bde11451f8175] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_93 : R 1 0x5106104008000f 0x842 11 2 1 0 := C 1 12 0x5106104008000f 0x842 11 2 1 0 [0x9f8e1bcf8c78b62a3860471261ac72,0xbec445b1be1be21af8c4986be2c978,0xe183381862f8206191e38e05af85dc,0x1c6168168887526b9a826e2699abac,0xe126ab838738b5aaebe1abafb33b9b,0x2b991196] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_94 : R 1 0x5083024008000f 0x882 11 3 0 0 := C 1 12 0x5083024008000f 0x882 11 3 0 0 [0xc77b71c78dedcca1b8bb83cf1f8af5,0xcb3ceb25d34f1ed82eaebb728dfaf3,0x2bdedaf1e2bc6de2dc77] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_95 : R 1 0x5022104808000f 0xa02 11 3 0 0 := C 1 12 0x5022104808000f 0xa02 11 3 0 0 [0xe0446b95faa5c06e38e38e38e2cc33,0x30fe2ee2eb382f8b21358977e0c349,0xd78878d785781f8878678a21c38ab1,0xd71bb212e189cb8246c097f12e1cb7,0x3215fd6b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_96 : R 1 0x5012044108000f 0xc02 11 2 1 0 := C 1 12 0x5012044108000f 0xc02 11 2 1 0 [0xa2ec38ceac38e20cede2de0696bc32,0x205c30414406a9ca879861786b89b8,0x30a1b8bb0c286dda2dbf03d22381e0,0x39ae0e24d3a699019213814a18ae2e,0x2631144c23022699069040c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_97 : R 1 0x5003004408100f 0x4802 11 2 1 0 := C 1 12 0x5003004408100f 0x4802 11 2 1 0 [0x4045b15aee16830ba4c55271e0e406,0x149e05e0e12ee38e141506086249a2,0x272c92ba428910ae09e318d11c729d,0x10e25911c130cee204ba29307f3514,0xc6fbf7ab2bacc84c0438a3ce235388,0xded] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_98 : R 1 0x5002804108020f 0x8802 11 3 0 0 := C 1 12 0x5002804108020f 0x8802 11 3 0 0 [0xc10c78df3bed3f8130e2212fcb7cc6,0x44be0c1f837834f16dbb086fb7832e,0x1f04511cdb4d4451c7133c70dcd307,0xe38aadc0f10f31d2d5e0c14b84f1cd,0x70810538c1081f8cb2af2b71cb2d78,0x36148530ae0840a3cc30be112cbcaa,0xb77b6dbacac5c8d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_99 : R 1 0x5002404048004f 0x10802 11 2 0 1 := C 1 12 0x5002404048004f 0x10802 11 2 0 1 [0xaa4e38e38277e2dcdfe07e07a37d72,0x8a838a12229a1303cd149cc7337b78,0xcf0aace38d70b2eb2eb2ae38bf5c38,0x278949265cf11382ac251c75c75df5,0x8b0af7bf8c30af5204b38608130ab1,0x29a38c204c2f1ddcf7c71c2472fa89,0x68c2071c835c68e207adade4918647,0x1a70d61c1c824e] (by decide +kernel)
private def n_100 : R 1 0x1002004008000f 0x802 12 2 0 0 := S 1 0x1002004008000f 0x802 12 2 0 0 54 (by decide) (by decide) [(0x5922004008000f,0x80a,11,3,0,0),(0x5446004008000f,0x812,11,2,0,1),(0x5212804008000f,0x822,11,3,0,0),(0x5106104008000f,0x842,11,2,1,0),(0x5083024008000f,0x882,11,3,0,0),(0x5022104808000f,0xa02,11,3,0,0),(0x5012044108000f,0xc02,11,2,1,0),(0x5003004408100f,0x4802,11,2,1,0),(0x5002804108020f,0x8802,11,3,0,0),(0x5002404048004f,0x10802,11,2,0,1)] (by decide +kernel) ⟨n_90,n_91,n_92,n_93,n_94,n_95,n_96,n_97,n_98,n_99,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_101 : R 1 0x1001001001550f 0x1006 11 1 1 1 := C 1 12 0x1001001001550f 0x1006 11 1 1 1 [0x18d257609185dee656c51dc6e05107,0xe38e0617118b1afe092f810b1785ab,0x6b859a1916b81b8e0b2785046abe37,0x176e09189e0948fac61172453462d3,0x13824b109e116783492cbae0138137,0xbb1154654e06cb5df8246178b864c5,0xe05bf8cf8166bc61b644d1382ec344,0x2f814b245193e132f8cdadb5cabd89,0xb796] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_102 : R 1 0x1001001001154f 0x1006 11 1 1 1 := C 1 12 0x1001001001154f 0x1006 11 1 1 1 [0xe38c78178e2fcb8cefcb1e38e38147,0xdf7bd34f1e38e05e0fe0bc782efe09,0x278e0de05e09e3827814de0de092f8,0x271e38cf52f8e09e38e162f84f8e38,0xcf1ccde373cbe38138e05e093f8278,0xe05e38bf3e36d4b8b8ccb8b8bb8dab,0xe383b8e05d783b83b8e38260d4b2f8,0xe38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_103 : R 1 0x1001001001055f 0x1006 11 1 1 1 := C 1 12 0x1001001001055f 0x1006 11 1 1 1 [0xe22e33e38de2db88b3e22ceee38df1,0xe38cb7e2ec2fe33cb8e381f8e35e2e,0xe38e05e35e38e0de07acc3afe29bf8,0xe382f8b8ddf824be35df2e33e381f8,0x178378df88ce1d81c73b88191472f8,0xe38cf5e33154] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_104 : R 1 0x1001001001249f 0x100a 11 2 0 1 := C 1 12 0x1001001001249f 0x100a 11 2 0 1 [0x2f81b847724624c791e322f8312148,0x38cbf8dce44c14e178451e06e0c2cc,0x19518930e19238e538cb84b8e05585,0xe09c33e0cb38e381b7c4bdcee0e38b,0xe3818548e2c93b8e0b386446e35e31,0xc386e0be0939148e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_105 : R 1 0x1001001045440f 0x1012 11 1 0 2 := C 1 12 0x1001001045440f 0x1012 11 1 0 2 [0x1f0cc6238bb7e06db223862030c204,0x1ae0530f18714c23824c158] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_106 : R 1 0x1001001005444f 0x1012 11 1 0 2 := C 1 12 0x1001001005444f 0x1012 11 1 0 2 [0x247e0520b2782c8e37e0c20b2781c4,0xbb81f891b308df8e382f883830b2f8,0x338e142d42d4322159e07c0ce38c76,0x51e21e208536526d88df6178608208,0x2381f82c7e0d838e1e20d1f8178e08,0xe1a81a20b238] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_107 : R 1 0x1001001211840f 0x1022 11 2 0 1 := C 1 12 0x1001001211840f 0x1022 11 2 0 1 [0xcc9444278347e0518d1891381441c8,0x4c43a0e0510e38c36018d1b824910d,0x3386b868e18cc8e10ee0438ce201df,0x48438ce04386e0e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_108 : R 1 0x1001001011842f 0x1022 11 2 0 1 := C 1 12 0x1001001011842f 0x1022 11 2 0 1 [0x187187689187247332189e38187108,0x10638e309e091123b8338e38e38138,0x33810c4e038649a3b868e1b230e18c,0x122442c4] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_109 : R 1 0x1001009103040f 0x1082 11 2 0 1 := C 1 12 0x1001009103040f 0x1082 11 2 0 1 [0x3b23168081a2c8e48e307208207184,0x314308e382c718819eab221488e2d6,0xe0730c20d1782071b8252207788] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_110 : R 1 0x1001041405040f 0x1102 11 1 0 2 := C 1 12 0x1001041405040f 0x1102 11 1 0 2 [0x348107238e08184385130d8d10e20c,0x207186c08b36207184e0918e538e38,0x18d21e3c6138] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_111 : R 1 0x1009011021040f 0x1802 11 2 0 1 := C 1 12 0x1009011021040f 0x1802 11 2 0 1 [0x90620834c1782c830b44c2c7307144,0xe0fe07188e116b74864641b83c91f0,0xe08330d4b1b8df8306daa50c2c5486,0xaaeba9beecf3baf178e1adf81483ae,0x3787724e177] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_112 : R 1 0x1201101081040f 0x3002 11 2 0 1 := C 1 12 0x1201101081040f 0x3002 11 2 0 1 [0x2381df17830d3897c92061cd1481c4,0x20769480c788278e07e081c6e38dc6,0x237d9fcf77f3338788df2489e12208,0x7f3e2c308b8e1b66b8247238330306,0x32e33b88c06cb8e0d] (by decide +kernel)
private def n_113 : R 1 0x1001001001000f 0x1002 12 1 0 1 := S 1 0x1001001001000f 0x1002 12 1 0 1 10 (by decide) (by decide) [(0x1001001001550f,0x1006,11,1,1,1),(0x1001001001154f,0x1006,11,1,1,1),(0x1001001001055f,0x1006,11,1,1,1),(0x1001001001249f,0x100a,11,2,0,1),(0x1001001045440f,0x1012,11,1,0,2),(0x1001001005444f,0x1012,11,1,0,2),(0x1001001211840f,0x1022,11,2,0,1),(0x1001001011842f,0x1022,11,2,0,1),(0x1001009103040f,0x1082,11,2,0,1),(0x1001041405040f,0x1102,11,1,0,2),(0x1009011021040f,0x1802,11,2,0,1),(0x1201101081040f,0x3002,11,2,0,1)] (by decide +kernel) ⟨n_101,n_102,n_103,n_104,n_105,n_106,n_107,n_108,n_109,n_110,n_111,n_112,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_114 : R 1 0x1000800400255f 0x2006 11 2 1 0 := C 1 12 0x1000800400255f 0x2006 11 2 1 0 [0xe0bd78e2fe38e35e38df8e38e38e05,0xe38778] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_115 : R 1 0x1000800401311f 0x2012 11 2 0 1 := C 1 12 0x1000800401311f 0x2012 11 2 0 1 [0xe2ee38c784ade383f8e382b8e38189,0x1db14fe06297151559e232c51f8e30,0x1b8e3514f387e052cae0b145e0614b,0xe0b1ee73862cc206362d81f8e0fe07,0x44a147e381933863cf2cb14f2b8187,0x55514b446e05e12e202c7e38e0be0b,0x746745c77] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_116 : R 1 0x1000800408621f 0x2022 11 3 0 0 := C 1 12 0x1000800408621f 0x2022 11 3 0 0 [0x40ce353df1f8e06e1fdc74b8338285,0x2b8e326db3e31cbe1fd4b8d12c72c7,0xfacbe383d11f8e0ae38238] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_117 : R 1 0x1000800441241f 0x2042 11 2 1 0 := C 1 12 0x1000800441241f 0x2042 11 2 1 0 [0x20b1c51f81466451cbe38e36e0818c,0xe0fe09e38e08e09e11e086781f844e,0x619ba36] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_118 : R 1 0x1000800604281f 0x2082 11 3 0 0 := C 1 12 0x1000800604281f 0x2082 11 3 0 0 [0x25d210e0626326125117018a208387,0xe3628e20930f14f3c884e221395251,0xfbefb4f14f7f8238e05251455151] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_119 : R 1 0x1000801410301f 0x2102 11 2 0 1 := C 1 12 0x1000801410301f 0x2102 11 2 0 1 [0x1c8e22bb8b8a1b8386e38bb8438209,0x485e0ac2c28720547820a1b82d3e05,0xe0ae06e07810e0718518be0ae0a1cf,0xe2f2b1e382b8e05207e10] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_120 : R 1 0x1000840500601f 0x2402 11 2 1 0 := C 1 12 0x1000840500601f 0x2402 11 2 1 0 [0x20ae112d01f8b38e38d6fe38e38146,0x28528c3076f82882d67c8405e1148a,0xe0733830a31140c2781cc2452781c8,0x2c571041249c80b3f824580a238] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_121 : R 1 0x1001801401201f 0x3002 11 2 0 1 := C 1 12 0x1001801401201f 0x3002 11 2 0 1 [0x232ca0e1fb2ee385f85f5c78e0a207,0x80b2b8288e38286bb8e31b97178171,0x24b30c249278e3816e4492b82c62c5,0x2c94c94c9285e13e1f645e3754914a,0x382f8ae22b2df818c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_122 : R 1 0x1040810404201f 0x6002 11 2 1 0 := C 1 12 0x1040810404201f 0x6002 11 2 1 0 [0x1f83dc1c91b8bf7d6492c231c77cb6,0x21c1c96181c5296238d6d59c3e16ce,0xe33cb8224b32e08538438209e38e09,0x586270c78cf0ca8c2fab08b08aae33,0x1dccb5875875c70e07df0a31537c29,0x273b08408931b38c68c48a2ca8ae07,0x10a2c71cb1c72c23840e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_123 : R 1 0x1200840408201f 0xa002 11 3 0 0 := C 1 12 0x1200840408201f 0xa002 11 3 0 0 [0x190e38e0643830c390338e38238287,0xe38e0929fd4a2f8e062b7e3840ea8c,0x390189e06217675dcc31024c20b45f,0xe30cf8e0514ad77e05cf5de1878638,0x3d02ebadfe38838a6bdad24be06d77] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_124 : R 1 0x9000c00420201f 0x22002 11 3 0 0 := C 1 12 0x9000c00420201f 0x22002 11 3 0 0 [0xe38c35b85e23d72b35caee22bb5c76,0xcafcf5bb8b78e2cc78af1e38b38af8,0xc2de32d71aeed737382c81b8e12732,0xbb21c6bafe32e2b24e1b3c0fe32c78,0x2872383b2cc930822e406d71c6ec2e,0x382b81f83381b8] (by decide +kernel)
private def n_125 : R 1 0x1000800400200f 0x2002 12 2 0 0 := S 1 0x1000800400200f 0x2002 12 2 0 0 4 (by decide) (by decide) [(0x1000800400255f,0x2006,11,2,1,0),(0x1000800401311f,0x2012,11,2,0,1),(0x1000800408621f,0x2022,11,3,0,0),(0x1000800441241f,0x2042,11,2,1,0),(0x1000800604281f,0x2082,11,3,0,0),(0x1000801410301f,0x2102,11,2,0,1),(0x1000840500601f,0x2402,11,2,1,0),(0x1001801401201f,0x3002,11,2,0,1),(0x1040810404201f,0x6002,11,2,1,0),(0x1200840408201f,0xa002,11,3,0,0),(0x9000c00420201f,0x22002,11,3,0,0)] (by decide +kernel) ⟨n_114,n_115,n_116,n_117,n_118,n_119,n_120,n_121,n_122,n_123,n_124,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_126 : R 1 0x1550400100040f 0x4006 11 1 2 0 := C 1 12 0x1550400100040f 0x4006 11 1 2 0 [0x7094841ea93583764f1207b5de4cf6,0xe38d7331e138df814d48b204709e37,0xdf3369de9206835d78d77a691f8e0d,0xcf1af8df8b73e38309e37cf5e381b5,0x6edcf5c6d3f8e0b1f8109e38205838,0x790187322aafd448c7debd75dc41f5,0xd5db73e35cdfd77e0cd49] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_127 : R 1 0x3490400100040f 0x400a 11 2 1 0 := C 1 12 0x3490400100040f 0x400a 11 2 1 0 [0xc06e2bcf8733af7e31e38e31e37bb6,0xce830ee38bb014e3aae33e331b0ab8,0xc2e21410edeea382ede27de8e38738,0xe08506] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_128 : R 1 0x1492400100040f 0x400a 11 2 1 0 := C 1 12 0x1492400100040f 0x400a 11 2 1 0 [0xe1a19a236c35db0d773aedb5bb0e33,0x13816be2dc36df58abe31df6ab038c,0x38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_129 : R 1 0x5444400100040f 0x4012 11 1 1 1 := C 1 12 0x5444400100040f 0x4012 11 1 1 1 [0x7a042f148e38bf8e38208420e38d70,0x32020c39ae20ce418b21e2cc22ce38,0x2c93a4e1e82b920a1174f1f8250809,0xe38defe2dd78e38e331566b8e1e421,0xb78d78df8189206161485b38e2fe33,0x1c78e18882ce08a6812be06] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_130 : R 1 0x9421400100040f 0x4022 11 2 1 0 := C 1 12 0x9421400100040f 0x4022 11 2 1 0 [0xce0e2fbb84b8738b84e10e1c72e1b6,0xc06b06b2faf8bf8c70d78c2fe06c38,0xcbae1b11311f8bf5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_131 : R 1 0x1421480100040f 0x4022 11 2 1 0 := C 1 12 0x1421480100040f 0x4022 11 2 1 0 [0x81c710b388053a0bb820815038b1b6,0xd70686b30cf8bb8b38d60becbb8738,0x32eb861f8c78cf5c30c08e05904e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_132 : R 1 0x1408502100040f 0x4082 11 2 1 0 := C 1 12 0x1408502100040f 0x4082 11 2 1 0 [0xb10e2fe37c77e214a8dc47b824c1b6,0x1b0df3b86b38b30cf8de0a1c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_133 : R 1 0x1404440500040f 0x4102 11 1 1 1 := C 1 12 0x1404440500040f 0x4102 11 1 1 1 [0xe2e2067b8206db1e3790491e20c1b0,0x2c18e384106b041ad1067b6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_134 : R 1 0x1402410180040f 0x4202 11 2 1 0 := C 1 12 0x1402410180040f 0x4202 11 2 1 0 [0xbb8db7e38137e2ce2ee2ae30db8e35,0x112b9ae0d3cc19f248e0c236baec38,0x41a31010d30d18e446b874ae6ac186,0x11] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_135 : R 1 0x1401404110040f 0x4402 11 1 2 0 := C 1 12 0x1401404110040f 0x4402 11 1 2 0 [0xe22cf6b8d10c10843040e1201c4206,0x2ec75c2fe30b75db8db6dae1e0b36] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_136 : R 1 0x1400c01102040f 0x4802 11 2 1 0 := C 1 12 0x1400c01102040f 0x4802 11 2 1 0 [0xe22a35e2c7dfa75e28e20e1bbb6e37,0x130cf8bf8d5d824e0832ce33d841ef,0xdae33812ec081f8a06e30b87] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_137 : R 1 0x1400480110042f 0xc002 11 2 1 0 := C 1 12 0x1400480110042f 0xc002 11 2 1 0 [0x691bece11b385ecd782f0e1ae06384,0xe0bdafe06e1c6a0e16e2c1b8e38e07,0x34e246e3880e20b18ce0c2c8e38cf6,0x2c624c20918e707e0b18e1d018c210,0xcecd782382382c81cb386d4b38c18c,0x38630c3a21c622ebb6dec] (by decide +kernel)
private def n_138 : R 1 0x1000400100040f 0x4002 12 1 1 0 := S 1 0x1000400100040f 0x4002 12 1 1 0 50 (by decide) (by decide) [(0x1550400100040f,0x4006,11,1,2,0),(0x3490400100040f,0x400a,11,2,1,0),(0x1492400100040f,0x400a,11,2,1,0),(0x5444400100040f,0x4012,11,1,1,1),(0x9421400100040f,0x4022,11,2,1,0),(0x1421480100040f,0x4022,11,2,1,0),(0x1408502100040f,0x4082,11,2,1,0),(0x1404440500040f,0x4102,11,1,1,1),(0x1402410180040f,0x4202,11,2,1,0),(0x1401404110040f,0x4402,11,1,2,0),(0x1400c01102040f,0x4802,11,2,1,0),(0x1400480110042f,0xc002,11,2,1,0)] (by decide +kernel) ⟨n_126,n_127,n_128,n_129,n_130,n_131,n_132,n_133,n_134,n_135,n_136,n_137,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_139 : R 1 0xba00200040008f 0x8006 11 2 1 0 := C 1 12 0xba00200040008f 0x8006 11 2 1 0 [0x338108178108117109205b4c27818a,0xe1c109e38109e322c4e382f8e0d108,0x35f18dc1eb468462c8138386e10138,0x238a06186238e0841127870de04e06,0xe2e2f8178e29e0be0e14b8a810de09,0x438e38bb8184259e1fe38e0de38db8,0xa10b90e08e2dd8520be2c1b8e2c388,0x406c383b8350190db0c30e38378b30,0x27e04e32e2fe32ab6c38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_140 : R 1 0x9888200040008f 0x8012 11 2 0 1 := C 1 12 0x9888200040008f 0x8012 11 2 0 1 [0xd78e38c78e2ee30d4fb78c38bb8cb6,0xe1cbb8c32e35e30e38e32e388b2e38,0xe2424610de0dcb5e32d71e38c6dd6e,0xe2ee08e388b2c8a88d1aecb531f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_141 : R 1 0x9421200040008f 0x8022 11 3 0 0 := C 1 12 0x9421200040008f 0x8022 11 3 0 0 [0x37872e1386782cde05e2ee2ee2b2b1,0xd6fe38d73d4e2841b812eaf6c38e13,0x930378e09e2ecebe04930d70875ceb,0xc30e06cee19cc38ac4c36336bcde2b,0xe1c7ee] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_142 : R 1 0x9102240040008f 0x8082 11 3 0 0 := C 1 12 0x9102240040008f 0x8082 11 3 0 0 [0xcf8e38e33e0ae1f7f8378e38d78c76,0xe38c44b38caabafd73e35cb8aecbf8,0xe1fbb8c78873aaccf89f8ab112ce28,0x98aa3112dcf8cae406bb8cf8cb8378,0x284e10e35510404bb8e32] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_143 : R 1 0x9080a08040008f 0x8102 11 2 0 1 := C 1 12 0x9080a08040008f 0x8102 11 2 0 1 [0x422e38c38cb8e3692ee36cf8cb2d71,0x8a0a78cb5e2ccaca6bcb8a30e38cee,0x105b61838a2dae2e32d78af2cb8ceb,0x2b2f8244238] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_144 : R 1 0x9020280240008f 0x8402 11 2 1 0 := C 1 12 0x9020280240008f 0x8402 11 2 1 0 [0xe29e2ce382d3e0de0de0934e2c82b1,0xe0bd6bd6fcf5c2fcf0d76d73a69378,0xac6aeb7eb7ec738e36cc925d54bd78,0x38e04] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_145 : R 1 0x9008208048008f 0x9002 11 2 0 1 := C 1 12 0x9008208048008f 0x9002 11 2 0 1 [0xe0938e37824de091782784382452c4,0x278e06e38e38bb8c78e0d150e38e35,0xe0f238e38e38e3120d278d55e38205,0xd78c70c73db2706e0a2b8e384b1e38,0x2c5149e18e18e18d783856b82b5db1,0xb34d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_146 : R 1 0x9004202041008f 0xa002 11 3 0 0 := C 1 12 0x9004202041008f 0xa002 11 3 0 0 [0xd789abe2ec75d73bf8d78a38bb5c76,0xce8d63a358ebcf8e2bd78e2cc71c72,0xba8a1ebb2c2bd70c75b38ba9c2bbb2,0xc46e387b0b1cc72c78346cf1bb8af2,0x23810a11e2b8284e2d8afb93e2e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_147 : R 1 0x9002200840208f 0xc002 11 2 1 0 := C 1 12 0x9002200840208f 0xc002 11 2 1 0 [0x84be042784e1e04245244e36b882b5,0x438aeee0fb24db8bace36e38e384d3,0xc3315f9e8bb11aeb99db0e38e3816e,0xbf2cf2ba4db8e382b1e332f0c36c2e,0xc06170cb8e1fcb8e33e31445c76cee,0x278cb03df5d35572f8109c50104e2d,0xb73e288c5b26bb63f8bcf14f14a145,0x24bb2c1ccb2c2bcef] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_148 : R 1 0x9000600060009f 0x28002 11 3 0 0 := C 1 12 0x9000600060009f 0x28002 11 3 0 0 [0x20c17867815c3063387f36f8e05289,0x38620534a7d030c14e40e18833865f,0x34b388e0e40534840b34529f14d2d0,0xe0b7f8e382f8af8e1fe384087c5e10,0xe1c70b338e382b8386e0c29fe10e38,0x17814a34d34543814ae06428790348,0x1504f828be38ae14cb206e0a17864a,0x37078fe0d7f8bb840620534fe38210,0x432c72cf2cf2e32cebbace1eab1373,0x3487aec8d33134520ac385cd1853ed,0x828642ee1ebb2daec8d] (by decide +kernel)
private def n_149 : R 1 0x1000200040008f 0x8002 12 2 0 0 := S 1 0x1000200040008f 0x8002 12 2 0 0 55 (by decide) (by decide) [(0xba00200040008f,0x8006,11,2,1,0),(0x9888200040008f,0x8012,11,2,0,1),(0x9421200040008f,0x8022,11,3,0,0),(0x9102240040008f,0x8082,11,3,0,0),(0x9080a08040008f,0x8102,11,2,0,1),(0x9020280240008f,0x8402,11,2,1,0),(0x9008208048008f,0x9002,11,2,0,1),(0x9004202041008f,0xa002,11,3,0,0),(0x9002200840208f,0xc002,11,2,1,0),(0x9000600060009f,0x28002,11,3,0,0)] (by decide +kernel) ⟨n_139,n_140,n_141,n_142,n_143,n_144,n_145,n_146,n_147,n_148,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_150 : R 1 0x1000100010551f 0x10006 11 1 1 1 := C 1 12 0x1000100010551f 0x10006 11 1 1 1 [0x6f8e101f81c7e38e17e1c5b2db8185,0x1986073f8e0b638e0bcb6ccb6f8578,0xe0648948f24f35be163c7e1c4381c9,0x691cb01eb438e386cb451438e382c7,0xe09187e122f13465d1e0634744fe06,0x2c9e38e0b1b858de062f8196478578,0x247e3848b1f8e0f1f8246e0f3d1e1a,0x2f8278e091f8e113f824719b2da2cd,0xcf835d247e3726b1cd1b8e385b8278,0x383561f8e09] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_151 : R 1 0x1000100010155f 0x10006 11 1 1 1 := C 1 12 0x1000100010155f 0x10006 11 1 1 1 [0xe0748e5abe161f85904b83ee687149,0x7b87daa78e07e0b1ce3b8e1f9de1cb,0xe10e383b8d786b8e33e38d5abf8e10,0xe31e07b96e315878f1e07410b35e37,0x14de103c5e1514fe38e0d178e0d1f1,0xdcbe38147e056cf2f880570f378690,0x485e38bf8d4548e1d12cd14b17814d,0x16fc783b838b3982ce2c52cf3714cb,0xd45e1ab6e1783c57cbe381cd2cf3cb,0x178647e38b8ee07e05e0de381ede33,0x2c7e304b8e1a40fe121cf178cf5171,0x42039c1ce3c5410a26cf6e38cf0e11,0xd9ee10e18a9034b3de791e114503b8,0xe0744b2cde127984123b8e38e11828,0x34b34734bc6f81149144740b385e2b,0x2f1bcb38b3781f5d6dd6fdf83cd1eb,0xc1043542e2d2d6eb908b2cf8e07e0d,0xb70b9ebadc11c92c30b70badb6abaa,0x3144be0d6eec2ee30b51e2ce2d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_152 : R 1 0x1000100012491f 0x1000a 11 2 0 1 := C 1 12 0x1000100012491f 0x1000a 11 2 0 1 [0x28de26e0928615d70918a4b8286147,0x28634930d28914674f18d28d190349,0x3f524f24543848c345e0929034fe21,0x346] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_153 : R 1 0x1000100010493f 0x1000a 11 2 0 1 := C 1 12 0x1000100010493f 0x1000a 11 2 0 1 [0x40d35d84ae0de3834ae38e0d2901c6,0xa12687d9e41ce11e0968c2892b824d,0x24ce0d4b0cb0338313592412e1ad9c,0x8f5c9240740c1c949860cd8a5f8e10,0x1f0b8a98ce07ce9260431e33df83cf,0xb8fbb81f0d87438a0a1d06b0338438,0x73689c4b079070a40d28a2891ccb90,0x12cb824748a1c93d6e09c8a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_154 : R 1 0x1000100094211f 0x10022 11 2 0 1 := C 1 12 0x1000100094211f 0x10022 11 2 0 1 [0x78a3b8e0a338e38c38832e30dd0187,0x14940c18fe0e2b0c5b3cce3838ab8a,0x2c5e2c7372c528982040ce0578a178,0x38fe0e3c614be092ca44914b1897f8,0x778] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_155 : R 1 0x1000102050811f 0x10082 11 2 0 1 := C 1 12 0x1000102050811f 0x10082 11 2 0 1 [0x5dae384552b8e0de1e79ae27310385,0xe0a19f4ca1f82b81b840acb8d75df5,0x18d5494c934ce068862474c62f82b8,0x35c2503384cb46955324c2f82c729a,0x28718c2f828d18c478397447e38438,0x1ca1ce417d50e38289c30bb8e09313,0x18d320446] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_156 : R 1 0x1000110111011f 0x10102 11 1 0 2 := C 1 12 0x1000110111011f 0x10102 11 1 0 2 [0x78a79ec9e78e68e2a2c8c8b28b21b6,0xcae98638534668e28e79e39e6b219a,0x38ae0ebaeb9e18e5aa] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_157 : R 1 0x1000180412011f 0x10202 11 2 0 1 := C 1 12 0x1000180412011f 0x10202 11 2 0 1 [0x3b8e0ae10e38e103b8e38e15e0f185,0xcb6e0e1891f3d4c40c3b8c0ce0f54d,0x38a4183dee38e38a468382861a1cb7,0x316a9e392a86e2e79e7b2330a9c30a,0xe06a571cde1830c2874ca1cb18671c,0x28b1c73cb7c9c3831de17d4fe38a72,0x1b1dd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_158 : R 1 0x1000501014011f 0x10402 11 1 1 1 := C 1 12 0x1000501014011f 0x10402 11 1 1 1 [0x58e80778c29128d45138a59a2b81c6,0x1cf451a2229fc185c560514f33878a,0xe38e32e07290835173636c10e10e38,0x79e285338e38e2aa0b147398e10b85,0x16ed6ae382473b0] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_159 : R 1 0x1002104018011f 0x10802 11 2 0 1 := C 1 12 0x1002104018011f 0x10802 11 2 0 1 [0xe0a14d34d2a0e1f17841a4b814a1c6,0x27824b3c971f347438b2ee38e0c173,0xa322cf2c5285378e383851f82f81f8,0x438e10e10310438c4524d39c590990,0x381cb5d0e071782f84071ed38a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_160 : R 1 0x1080140030011f 0x12002 11 2 0 1 := C 1 12 0x1080140030011f 0x12002 11 2 0 1 [0x2c724b9f5e09cf5dcb2cc398686db2,0xe1be2cb78b78e37b71c0b70c1b7cf8,0xc0c706b3824ee18350286e26386e1b,0xb30db8b6c386d8540949ab10410386,0xd45610baeab0b2adb3db07f1bb31b0,0xbb1a9cb35db3bae4161b6db7c69671,0xb30405b099aedb82783c57b6cf7aad,0xc351e915db0c435dace33b96c2e405,0x619e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_161 : R 1 0x3000500090011f 0x18002 11 2 0 1 := C 1 12 0x3000500090011f 0x18002 11 2 0 1 [0x88c1b681e30e80ce1e78c3892452f2,0x170db6b78276287177b4a3852aaa87,0xc1029e2c53862ce178cf0df0386cf8,0x68a3a040c6187382ca78e78a3b880a,0xe0e16f7b8cdec0c2b8c1ab092de25a,0x2dd9f19ef6b07f3bb6e2b2b0af8cf0,0x2f32f6bb030bc0e791c331aeb0ec06,0x4063905a07b041ab30c6fc70c70306,0xdb6a73e33d85ba072db45b208eccf6,0xc6e1901c939a2a07b0d9a2b3db8189,0x1d61b68f8c60720706daddb815ee2d,0xb0e40672be05b38b10bec1b0] (by decide +kernel)
private def n_162 : R 1 0x1000100010001f 0x10002 12 1 0 1 := S 1 0x1000100010001f 0x10002 12 1 0 1 8 (by decide) (by decide) [(0x1000100010551f,0x10006,11,1,1,1),(0x1000100010155f,0x10006,11,1,1,1),(0x1000100012491f,0x1000a,11,2,0,1),(0x1000100010493f,0x1000a,11,2,0,1),(0x1000100094211f,0x10022,11,2,0,1),(0x1000102050811f,0x10082,11,2,0,1),(0x1000110111011f,0x10102,11,1,0,2),(0x1000180412011f,0x10202,11,2,0,1),(0x1000501014011f,0x10402,11,1,1,1),(0x1002104018011f,0x10802,11,2,0,1),(0x1080140030011f,0x12002,11,2,0,1),(0x3000500090011f,0x18002,11,2,0,1)] (by decide +kernel) ⟨n_150,n_151,n_152,n_153,n_154,n_155,n_156,n_157,n_158,n_159,n_160,n_161,trivial⟩
private def n_163 : R 1 0xf 0x2 13 1 0 0 := S 1 0xf 0x2 13 1 0 0 52 (by decide) (by decide) [(0x5500000000000f,0x6,12,1,1,0),(0x1540000000000f,0x6,12,1,1,0),(0x9240000000000f,0xa,12,2,0,0),(0x1248000000000f,0xa,12,2,0,0),(0x1111000000000f,0x12,12,1,0,1),(0x1084200000000f,0x22,12,2,0,0),(0x1041040000000f,0x42,12,1,1,0),(0x1020408000000f,0x82,12,2,0,0),(0x1010101000000f,0x102,12,1,0,1),(0x1008040200000f,0x202,12,2,0,0),(0x1004010040000f,0x402,12,1,1,0),(0x1002004008000f,0x802,12,2,0,0),(0x1001001001000f,0x1002,12,1,0,1),(0x1000800400200f,0x2002,12,2,0,0),(0x1000400100040f,0x4002,12,1,1,0),(0x1000200040008f,0x8002,12,2,0,0),(0x1000100010001f,0x10002,12,1,0,1)] (by decide +kernel) ⟨n_15,n_28,n_40,n_41,n_50,n_51,n_52,n_64,n_76,n_88,n_89,n_100,n_113,n_125,n_138,n_149,n_162,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_164 : R 2 0x84a9dd 0x34 11 1 1 1 := C 2 12 0x84a9dd 0x34 11 1 1 1 [0xc986ce837651df8dc9e38e38278045,0x694e1579363828c3b3409df5e146f8,0x538e0ce20df8078e380494cae0a516,0xe2dbc9d60dc9e3833827807438e438,0xe1d06ad9a2499af90ebced8c68ca8c,0x40944ce38e383388d42b830e05d338,0x11278e2fdf8690e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_165 : R 2 0x410c9dd 0x54 11 0 2 1 := C 2 12 0x410c9dd 0x54 11 0 2 1 [0xe38e38e09e38bc9e38078e09e0114a,0x40de38349278e09178e38e20e38141,0x438378e0d178489659405e38e38e12,0xe05e1d5cd338e10e054b865240ce38,0x78e1f14de3824ccb0478d45e22178,0x378378052e0d14948da1017824c4d1,0xe05e24db8338cdbcc5d78e094d08d0,0x24ce38e10e1d338e3824de05e3624c,0xe0ce10078e38e100780784f87d3349,0x13e0c14d378150050] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_166 : R 2 0x1010189dd 0x114 11 0 1 2 := C 2 12 0x1010189dd 0x114 11 0 1 2 [0x378e0d5c1289e38397e0de0ae38045,0x44ee0c652241df82b848a54e278e16,0xe0d30e73345e278709] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_167 : R 2 0x8040289dd 0x214 11 1 1 1 := C 2 12 0x8040289dd 0x214 11 1 1 1 [0x17848ae382b86d4401245e3834904e,0x4a50128ce38149e0140ce1404a64c,0x34533848927848c414281e14175a49,0x12494352310e05e3880ce29dd0] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_168 : R 2 0x40100489dd 0x414 11 0 2 1 := C 2 12 0x40100489dd 0x414 11 0 2 1 [0x30151dd2ec9dd2ee2ae34141e34dca,0xe0c078435e0ce05278078d9fe36338,0x68530d25658c58c14c6d0d3879024e,0x3af50137738944d60c80c310e10e0c,0x378401589178063314656401785050,0x5e36e0540c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_169 : R 2 0x200400889dd 0x814 11 1 1 1 := C 2 12 0x200400889dd 0x814 11 1 1 1 [0x15d40a4b825c40ae01d90e0ae0d24c,0xc3704ee095013afdca5d815064d28d,0x78d81078289e38db848ae152899c5,0x278298510285e092b804ee38ab7df0,0xdd0e115ca] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_170 : R 2 0x1001001089dd 0x1014 11 0 1 2 := C 2 12 0x1001001089dd 0x1014 11 0 1 2 [0xe38e01e3243842bae340a3b8e38045,0x3b8e3834ae0e35628e338e01e38e38,0x76b35ee1605131134c309078e3844a,0x27840130128145705044aa5f4097cc,0x3837827827831324a79725e452] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_171 : R 2 0x8004002089dd 0x2014 11 1 1 1 := C 2 12 0x8004002089dd 0x2014 11 1 1 1 [0x316050835250e123b838dc383b7285,0xdb82896b8349e11e01e0a29c27841a,0x2ae62ecacc8d292e3861426c4b5e12,0x28ee3824d68ee0e33825635634d589,0xe2cdb8338dcc2b8dcc28ee0ce38dc1,0x9d1f5aee2cd50709] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_172 : R 2 0x40010004089dd 0x4014 11 0 2 1 := C 2 12 0x40010004089dd 0x4014 11 0 2 1 [0x26f5786c9e33dd4c1545ae3804c14a,0x549251278c773097b8cf83183b8e09,0x38de0133850931434c14c34c178345,0x38c30504ed0c338bf7545310438449,0x395391e0930940ee1241238d278e09,0x405e05410390485db0c1038d46348e,0xe0c38d254b33e1e349171d0d241410,0x14130140d37830c410badd8c27840c,0xd30d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_173 : R 2 0x200040008089dd 0x8014 11 1 1 1 := C 2 12 0x200040008089dd 0x8014 11 1 1 1 [0x538e38064e1430a24930c8cd50114e,0xd89e182b617824c15015440540c30c,0x178056045e36e0ce33e0c154e38d98,0x31566024d301e147a98142602b2054,0x511db8445c8c04527824c51128d378,0x38449e38e05e20050c81410285] (by decide +kernel)
private def n_174 : R 2 0x88dd 0x14 12 0 1 1 := S 2 0x88dd 0x14 12 0 1 1 8 (by decide) (by decide) [(0x84a9dd,0x34,11,1,1,1),(0x410c9dd,0x54,11,0,2,1),(0x1010189dd,0x114,11,0,1,2),(0x8040289dd,0x214,11,1,1,1),(0x40100489dd,0x414,11,0,2,1),(0x200400889dd,0x814,11,1,1,1),(0x1001001089dd,0x1014,11,0,1,2),(0x8004002089dd,0x2014,11,1,1,1),(0x40010004089dd,0x4014,11,0,2,1),(0x200040008089dd,0x8014,11,1,1,1)] (by decide +kernel) ⟨n_164,n_165,n_166,n_167,n_168,n_169,n_170,n_171,n_172,n_173,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_175 : R 2 0xca9dd 0x34 11 1 1 1 := C 2 12 0xca9dd 0x34 11 1 1 1 [0x3b838ce10db8cd730e54ee35e38141,0x394438585438e05e3838ae383b8e38,0xe38d78689e38e38245454438385456,0x837278338285e38338e3830ae386b8,0x51baf82789a6cd51775a7dc928ae0c,0x2b7df5749e36e3850c638e0a25e794,0x435e0ce1a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_176 : R 2 0x102461dd 0xa4 11 2 1 0 := C 2 12 0x102461dd 0xa4 11 2 1 0 [0x4382b8e0504be05e38d78e05e38049,0x94a3384c5e1314104b3c150114cd4b,0x6c514be012b84452db29114b176e1b,0x3d404c40c40f58b30a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_177 : R 2 0x8084a1dd 0x124 11 1 1 1 := C 2 12 0x8084a1dd 0x124 11 1 1 1 [0x4be38e38c69e19778078e38e01149,0x2ed577e382c13913b847804550c151,0x6c5e0c451959545e05e012f8e0bccb,0x11] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_178 : R 2 0x4020521dd 0x224 11 2 1 0 := C 2 12 0x4020521dd 0x224 11 2 1 0 [0xe0a70ae0c3f8e38e052782783c9281,0x33814e2d7256e384532b828c3d6e36,0xbcb17870ee05b2c5edbb7e0c25b277,0x4513f8e0b7ce3f82782f8e3830f157] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_179 : R 2 0x20080621dd 0x424 11 1 2 0 := C 2 12 0x20080621dd 0x424 11 1 2 0 [0x175df8154253e0b28e68b14b3ce141,0x3824f3c5d8a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_180 : R 2 0x800800c21dd 0x1024 11 1 1 1 := C 2 12 0x800800c21dd 0x1024 11 1 1 1 [0x1568102cb178e0e2b8e1b3f83c52c1,0x54fccb2e230b24968c2f8e3814ae09,0x14c24a55d14954e285578578] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_181 : R 2 0x4002001421dd 0x2024 11 2 1 0 := C 2 12 0x4002001421dd 0x2024 11 2 1 0 [0x38e61a2ce3380452f8e33391cf7049,0xdb83cce012c1e373b8bf7e052d804b,0x14b28c2c12cb04c2a8338e28e312b7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_182 : R 2 0x20008002421dd 0x4024 11 1 2 0 := C 2 12 0x20008002421dd 0x4024 11 1 2 0 [0xe380453cf2c5e384f8153d19df8049,0x3b8b6138c3c5e38e012b8141e3830b,0x13f82812f83cb3c1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_183 : R 2 0x100020004421dd 0x8024 11 2 1 0 := C 2 12 0x100020004421dd 0x8024 11 2 1 0 [0x578145bf83854f8e05df3c78e0504a,0x3f8e10245e0b278053dc9045cf83f3,0x2cee0b7dc4382c9e0be38e0e7f3d4b,0xe1c05f253249149171dd04cb141e38,0x3717324be0f26d3f740b049] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_184 : R 2 0x800080008421dd 0x10024 11 1 1 1 := C 2 12 0x800080008421dd 0x10024 11 1 1 1 [0x445473578178bf8cf15783f8e0504b,0x309bf8796559045ccfc59a71453c78,0x14124114c24a04961933878f241b35,0x30ee0e3c525127814ae3824e3ca338,0x38527845e38ce13e1e30f28e4d3416,0x30f30e0784cfe0e24ae0f3cc3b838f,0xe0959630a4cc39128e1504053b8] (by decide +kernel)
private def n_185 : R 2 0x4215d 0x24 12 1 1 0 := S 2 0x4215d 0x24 12 1 1 0 7 (by decide) (by decide) [(0xca9dd,0x34,11,1,1,1),(0x102461dd,0xa4,11,2,1,0),(0x8084a1dd,0x124,11,1,1,1),(0x4020521dd,0x224,11,2,1,0),(0x20080621dd,0x424,11,1,2,0),(0x800800c21dd,0x1024,11,1,1,1),(0x4002001421dd,0x2024,11,2,1,0),(0x20008002421dd,0x4024,11,1,2,0),(0x100020004421dd,0x8024,11,2,1,0),(0x800080008421dd,0x10024,11,1,1,1)] (by decide +kernel) ⟨n_175,n_176,n_177,n_178,n_179,n_180,n_181,n_182,n_183,n_184,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_186 : R 2 0x20cb7d 0x4c 11 1 2 0 := C 2 12 0x20cb7d 0x4c 11 1 2 0 [0xe38e10e384975cde35311e38e381c1,0xdb8e13e102b8e381f8e381f8e3834d,0xe07e1e2b849ee38787e0a1cde1dc38,0x67834ae11e23b47e36e2fc38e0ae13,0x1cd32ac07e384b8490e38407e38db5,0x1f82b82b8e1a40de38e2f8c73476b6,0xcf8d87e38419e111f8e102b84cae38,0x38430] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_187 : R 2 0x428927d 0xc4 11 1 2 0 := C 2 12 0x428927d 0xc4 11 1 2 0 [0x3b82d44b7e1c2f8638e012f8e14207,0x34138875d58a3482cee3820ae0a054,0x2c12f8238e083780783412b828de38,0x34d40de3838de0b28b20e28a04d2b8,0x588] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_188 : R 2 0x100a0c27d 0x244 11 1 2 0 := C 2 12 0x100a0c27d 0x244 11 1 2 0 [0x64d7586b81f820be381cb508e0ae01,0xe0a34d3381d9d0c4f828d238287688,0x61870b2b8351d782f8347238df6488,0x38678] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_189 : R 2 0x400821827d 0x844 11 1 2 0 := C 2 12 0x400821827d 0x844 11 1 2 0 [0xe382932872f87cce3850d238e381c1,0xe0720de3538a21d74ca4b4963881f8,0x38e0b2ca3871ca6b67b823869ad9e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_190 : R 2 0x2002022827d 0x1044 11 0 2 1 := C 2 12 0x2002022827d 0x1044 11 0 2 1 [0x2f8e072b82c1e012f81f82813781c8,0x1c1e38287e38294e0e04e371e314f8,0x2c74f11f82cd1d04cce0ee12e386b8,0x38ee382f8e0d1c1e35c0bc6ad78e0e,0xe3840ee382f81dc] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_191 : R 2 0x10008024827d 0x2044 11 1 2 0 := C 2 12 0x10008024827d 0x2044 11 1 2 0 [0x3b83b804bcce04be382ce5cb3b8207,0xe0d07884e2b8e082c82b02b8db7078,0x20ae2145d4782f381d20138b348e0b,0xe38238e34af5ccb05738a4ca21340e,0x30d4ce0b28de38e10] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_192 : R 2 0x80020028827d 0x4044 11 0 3 0 := C 2 12 0x80020028827d 0x4044 11 0 3 0 [0x2b828ce07e081ca2cd38d2f82b81c1,0x2372b1d9fc78e31947df32f823850a,0x288e07e0a1c8d76af8dcc29e1c8e38,0x2d1cc82c7351e0e28b2cd64c35430d,0x2b828ecf8d5c35c50b238c3720ee08,0x1936edb6b1c2f821c478448] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_193 : R 2 0x400080030827d 0x8044 11 1 2 0 := C 2 12 0x400080030827d 0x8044 11 1 2 0 [0x34134a05831b05ae0d050e0d2811c8,0xe012cae0e1f831130e2f84382b861b,0xe0de0d38e38ce11078e193b81d11f8,0x351e383872917b81f8e01e3804b911,0xe382d758b1cc35d35ae0b2c1378] (by decide +kernel)
private def n_194 : R 2 0x20825d 0x44 12 0 2 0 := S 2 0x20825d 0x44 12 0 2 0 5 (by decide) (by decide) [(0x20cb7d,0x4c,11,1,2,0),(0x428927d,0xc4,11,1,2,0),(0x100a0c27d,0x244,11,1,2,0),(0x400821827d,0x844,11,1,2,0),(0x2002022827d,0x1044,11,0,2,1),(0x10008024827d,0x2044,11,1,2,0),(0x80020028827d,0x4044,11,0,3,0),(0x400080030827d,0x8044,11,1,2,0)] (by decide +kernel) ⟨n_186,n_187,n_188,n_189,n_190,n_191,n_192,n_193,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_195 : R 2 0x102045d 0x84 12 1 1 0 := C 2 13 0x102045d 0x84 12 1 1 0 [0x3f8e0ce38e381f8e0de38e381f8045,0xce1e13d53265a553784cde38e07410,0x50c34f4c9df83094f45c9c78e0fdc7,0xe0dd53e07e0d278bc9253e33e0f4cd,0x3cf1cd30d3f3d784f8338407e0c1f3,0x338e35e38338e38e363cb238307d5b,0x38f2f854b3b82cb3cee0c40fe38e07,0xe38e1a38b31a338c8f336e0be0ce0b,0x338e38e381ce3383cb30e2d03cf2ce,0x25024fe0b04748ee123b8e3830f3b8,0xe14278e382481f8338e0be0b716508,0xe1c2472f820be0c3903082532c9e0c,0x3081f83472c8309e38e38209e01e38,0xe07e381c82482f84cce092f8309e14,0x278247e314d31c12f8e0d3382cc1c9,0x1d3e0e04930e207309e0ce0d278748,0x1c82c94f8e0bacd1f8e094f804ee0d,0x201e1adadd7534c20f6472c978c238,0x363ccb24b1ce2c9e383cb2482c9e38,0x757248238d087725c81c12c9e38247,0x1c130720e0473b804d79e5086961f0,0x1f81f82073492481cd2784081cf709,0xe0f788659c9b30de19adde0dc0de1c,0x1de3b804b2490782cce011c8e1ae08,0xe168781f504b74c3c1b36e0c38cd4d,0x76cf8b4e2c934739ae1d2565f8587,0x38b3892f82013c140b05d1f86907ce,0xdcc3cd1cd2cde101c921934b2f824b,0x1f82072732c75c9207c4b1f31f8db3,0xbc9e092cb24864830970934c278c77,0xdc8ab7e2dbcb40c2e02c72094d3df1,0x30] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_196 : R 2 0x8080fdd 0x106 11 1 1 1 := C 2 12 0x8080fdd 0x106 11 1 1 1 [0xd78478e05d78391e38178e38e0d381,0x371c78df4c51450bf1de9d11a71373,0x17838d44fc78e3814f354345455345,0x30d14eb75e38159b67175af5d383e9,0x383b84613f13783783f8e0fe38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_197 : R 2 0x8092cdd 0x10c 11 1 1 1 := C 2 12 0x8092cdd 0x10c 11 1 1 1 [0x33804c238511e0c627738e0f455245,0x7854cd34df8725974b49e01e15212,0xc78e1124e24c27824e3f8e09e38e09,0xcd430ee15e11e01236e37a74e01c25,0xe093b8e08278e12051075dc8449325,0x3127825604e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_198 : R 2 0x84a18dd 0x124 11 1 1 1 := C 2 12 0x84a18dd 0x124 11 1 1 1 [0x3c138a35029c68940a238e38e38285,0x40120dc5f2812782b83890782102b8,0x3820f341] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_199 : R 2 0x182848dd 0x184 11 1 1 1 := C 2 12 0x182848dd 0x184 11 1 1 1 [0x408e38e0ce01425d52e38e0c2b8205,0x351273310278349238e11e38e0ae38,0x40d3c1e01278241e0848c37820a409,0x2483d028134f20d24a241] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_200 : R 2 0x40a0908dd 0x304 11 1 1 1 := C 2 12 0x40a0908dd 0x304 11 1 1 1 [0x541e0124504ce0e34d27704f14830a,0xdf83cd38504839a618041b8830e25e,0x78594856374077e3832e341e1fbf3,0x17834933804c208338] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_201 : R 2 0x100280c08dd 0x904 11 1 1 1 := C 2 12 0x100280c08dd 0x904 11 1 1 1 [0x3f8e09305e0ce3830ae38e38e38201,0xdf844e27838559c477e3830a211278,0xdc824e349349e08345d3833830a5b8,0x649] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_202 : R 2 0x4002081808dd 0x2104 11 1 1 1 := C 2 12 0x4002081808dd 0x2104 11 1 1 1 [0x48290e0cdccbf72a7e33d6f050385,0xe38e385cce383f83b847820ae383da,0x38807840de3824829cc50af4e38e08,0x2b820a341049278d482b8209e09341,0xe0c20d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_203 : R 2 0x20008082808dd 0x4104 11 0 2 1 := C 2 12 0x20008082808dd 0x4104 11 0 2 1 [0xe01dc9dd0281e12078438e0a241e08,0x30e47838e30ae10e0937817740ae09,0x924568ce0ce0e078e09e01e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_204 : R 2 0x100020084808dd 0x8104 11 1 1 1 := C 2 12 0x100020084808dd 0x8104 11 1 1 1 [0x2b83cae37e387cf615e38e0ce38201,0xa55d17814de05278405210dc9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_205 : R 2 0x800080088808dd 0x10104 11 0 1 2 := C 2 12 0x800080088808dd 0x10104 11 0 1 2 [0x395e0ce1d5383b8411e38e15e0c201,0x5383b84b854ee102b8e0c87828ee38,0xe0a38824938824533884e27829a30c,0x96d96db4ac45e1034920d245e12e0c,0x24d30a36030836db6b22527858ed75,0x655250309219578b5db7516d] (by decide +kernel)
private def n_206 : R 2 0x808085d 0x104 12 0 1 1 := S 2 0x808085d 0x104 12 0 1 1 7 (by decide) (by decide) [(0x8080fdd,0x106,11,1,1,1),(0x8092cdd,0x10c,11,1,1,1),(0x84a18dd,0x124,11,1,1,1),(0x182848dd,0x184,11,1,1,1),(0x40a0908dd,0x304,11,1,1,1),(0x100280c08dd,0x904,11,1,1,1),(0x4002081808dd,0x2104,11,1,1,1),(0x20008082808dd,0x4104,11,0,2,1),(0x100020084808dd,0x8104,11,1,1,1),(0x800080088808dd,0x10104,11,0,1,2)] (by decide +kernel) ⟨n_196,n_197,n_198,n_199,n_200,n_201,n_202,n_203,n_204,n_205,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_207 : R 2 0x40201f5d 0x206 11 2 1 0 := C 2 12 0x40201f5d 0x206 11 2 1 0 [0xe073903d0391e38e05e3840e447e01,0xcf3cf6d503f4d92e0fe10e3850d692,0x450447e0d145e36e37cf64454ce445,0x445e31e113585eb593178645e074f8,0x1f8e38e0de07bb85f3e2fae6d76175,0x378e10e381cfb2d9afb7565c4cd438,0xe0e3733f8e381f85b8e1ce3838f178,0x3840ee05412e0d3591e96f8429ceb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_208 : R 2 0x402017dd 0x206 11 2 1 0 := C 2 12 0x402017dd 0x206 11 2 1 0 [0xe38822892e11e38e38178e38e38141,0x645e38c78e05db44d138e44be38e05,0xe38e32e38e05e12678618485e12e36,0xe33d38d77db8e22d14378e384cb178,0xacfe26bedd78e0b2db38be385cdcb4,0xe0e378e38e0be38e11e0de38e38345,0x2cf2dfbf87cf378e38e38156e0b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_209 : R 2 0x4022327d 0x214 11 1 1 1 := C 2 12 0x4022327d 0x214 11 1 1 1 [0x68ee012c83b8e07e13e07e382012ca,0xe1650ee142f82f8e124c1da15386e2,0x503c140e2cbe0f1f84c841004160b,0xe382dce074b858b1f8c36d4121040b,0x38e0be131f805a38b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_210 : R 2 0x4020327f 0x214 11 1 1 1 := C 2 12 0x4020327f 0x214 11 1 1 1 [0xe08e38e07e08e10e0b4b8e38e0738a,0xe381d33b82d0e0b2c73933f8e38e0b,0xe0bdb8e381f8e38e07e38e184cbe38,0x2f8e10e08e38e38e07e3842edeee38,0xd385c748ee1a40be38e38e382382f8,0x38407e0f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_211 : R 2 0x4128525d 0x224 11 2 1 0 := C 2 12 0x4128525d 0x224 11 2 1 0 [0x50a2011c12f804de0ae0ae38e011c5,0x507e0b20d287e0b04d2c734723804d,0x4415cd051208e072cb238e016b8e0b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_212 : R 2 0x24222125d 0x304 11 1 1 1 := C 2 12 0x24222125d 0x304 11 1 1 1 [0x37820b3534ca0735c1e382930781c5,0x2f82b8e070412f8353e3807820e838,0xe01e01] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_213 : R 2 0x4222125f 0x304 11 1 1 1 := C 2 12 0x4222125f 0x304 11 1 1 1 [0x2f83b82f840e2384cde0f2b8e381c5,0xdca2cf2381f83b8e082b81cbe38e0a,0x2f88182f842fdb83886f73f83c7e0f,0xe10e1a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_214 : R 2 0x806028125d 0x604 11 1 2 0 := C 2 12 0x806028125d 0x604 11 1 2 0 [0x238e0de11485e0ee080453b6df83c7,0x2052f838ae01e0fd78af6d8fe01178,0x5652] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_215 : R 2 0x400c030125d 0xa04 11 2 1 0 := C 2 12 0x400c030125d 0xa04 11 2 1 0 [0xbb45a2e30bb0e30d33b9a588b2ed87,0xe0a0452c8060e0e68815ae0ee2ddc8,0x2f8e38e38285e0be17e0117738de38,0x408e0be1a20a04b4c1e0d1782cfe38,0x3453cbe38485e0f44a38d14b04d050,0x834f3c52b844a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_216 : R 2 0x100084060125d 0x2204 11 2 1 0 := C 2 12 0x100084060125d 0x2204 11 2 1 0 [0x2d71414c76c7e0d0783c1e0507814a,0x50b3a4388690388e07e384b84f8e01,0x98f46aab550f1f83c5238e01e1a490,0xcf8e2dd94e0b341707158432b6082c,0x2f87cd1474c7e01505e1ccb2e2fb6c,0x382f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_217 : R 2 0x8002040a0125d 0x4204 11 1 2 0 := C 2 12 0x8002040a0125d 0x4204 11 1 2 0 [0xe3862b86d624e05bf82efc30af1b76,0xcabe34bf8ac8e0e2f5c2fe2fc2bc38,0xa4b2c835aaf4056e0abb11c8588bf4,0x20d8205b804f169927d4b1f1c0b077,0x1752cb28121234f23273848820a816,0x71f2985224beddef44715d348] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_218 : R 2 0x4000804120125d 0x8204 11 2 1 0 := C 2 12 0x4000804120125d 0x8204 11 2 1 0 [0x378e0a178e33e0e44b2b8e38e38201,0x1781f82b8e0e1cd2872f8e0ae38e38,0x2f8e3814be05e381c820fe07e38e38,0xe054c7cf3b73cf7bb8cd61cbe38160,0x5175ca1cd1531d0cf8285e3823828e,0x387e0e37828b40e2f81c84d7e0ae0a,0x432d78d6fe2ae2dcc828a5c8e38e1c,0xe3850be12e38e383851eadedaad1cb,0xe0a378e38150e05378378e082f82cf,0x2ca] (by decide +kernel)
private def n_219 : R 2 0x4020105d 0x204 12 1 1 0 := S 2 0x4020105d 0x204 12 1 1 0 9 (by decide) (by decide) [(0x40201f5d,0x206,11,2,1,0),(0x402017dd,0x206,11,2,1,0),(0x4022327d,0x214,11,1,1,1),(0x4020327f,0x214,11,1,1,1),(0x4128525d,0x224,11,2,1,0),(0x24222125d,0x304,11,1,1,1),(0x4222125f,0x304,11,1,1,1),(0x806028125d,0x604,11,1,2,0),(0x400c030125d,0xa04,11,2,1,0),(0x100084060125d,0x2204,11,2,1,0),(0x8002040a0125d,0x4204,11,1,2,0),(0x4000804120125d,0x8204,11,2,1,0)] (by decide +kernel) ⟨n_207,n_208,n_209,n_210,n_211,n_212,n_213,n_214,n_215,n_216,n_217,n_218,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_220 : R 2 0x20080205d 0x404 12 0 2 0 := C 2 13 0x20080205d 0x404 12 0 2 0 [0x2872cc30728c2ca2c7e38e38e05241,0xe054132b8e381cbe1b31340c28c2cc,0x20ae0a205e07e3814c2b8e0c20e238,0x30f2ce409e05e0f492438e383891f8,0xe10245df8df4e0e3f814b338e09e10,0x178e382c9e38df83f82d12c9e15e38,0x213308e09e072d2e0be111f820f309,0x2f82c774c478e0be382784f8e3820b,0x173dd164a1cf3c9af3cf7e38e1048f,0xe05cc7b87db8247174e33bf5175999,0xe38b51276bb82891f1285cf82f32af,0x4cabc5bf4bf4cc7b69b8a1c51eeb69,0x147e31d372c51492d02f81491f82f1,0x8931f1cb21e0cb1478d711708b164f,0xcd654724c247bcbe07bc5e36e359c9,0xe2ae0a147271e38e384c72558b8e33,0x4782f844e3d13b8e382c51f8d2be2a,0x71138520a27878ee134ed2f82ce2cf,0x2c9e1d4cae093f8151e101782b8451,0xe114db76dc5314a3f8213e1344b245,0xc714783d11493d32c9e093096dd178,0xe38e05278e0b30ae0a171c71478385,0xe05747e38c78c6fe38e0544e448e07,0x1f8e381782f81f8bf8e0e3cc44be38,0x14f30530be38e382d054f1f8e0ce38,0xc2053053c51db338e1b2873f87c7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_221 : R 2 0x100200627f 0x814 11 1 1 1 := C 2 12 0x100200627f 0x814 11 1 1 1 [0x3132f8e0fe1f44ae0b40ae3844a308,0xd4fe38e07e3828c2f8e143dee0c2b8,0xe1128a49da4fe3840b4112b8e0ae1d,0xe382b81f8e371d43dae0a1d1e0b40f,0xe38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_222 : R 2 0x10020860df 0x844 11 1 2 0 := C 2 12 0x10020860df 0x844 11 1 2 0 [0xe05e12438e38e38178e0ce38e3814b,0xe0844c17820f285e08e0cb9ed74e38,0x10178e09e0c3c8e08278] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_223 : R 2 0x100240c15f 0x884 11 2 1 0 := C 2 12 0x100240c15f 0x884 11 2 1 0 [0xe12e38151e38e2fe11e05e38e131c9,0x438e1b28c2c730a310e1f44de1cd18,0xcf82f57b8378e0be05e0b178e07478,0x1c7cf84f779240ce38476338d07] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_224 : R 2 0x101208445f 0xa04 11 2 1 0 := C 2 12 0x101208445f 0xa04 11 2 1 0 [0x1f82071c93c5e3814fe05e3814c20b,0x2074b83053dae3854920de09e0c248,0x249150449e38151347e05e381c835d,0x38e07178] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_225 : R 2 0x108220485f 0xc04 11 1 2 0 := C 2 12 0x108220485f 0xc04 11 1 2 0 [0x59e60d28d147e38e11e11378e38149,0x152e0f1cd28530828748f4b8310e16,0x1f82073f8e08177df41f820814d151,0xc] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_226 : R 2 0x8102200c05f 0x4804 11 1 2 0 := C 2 12 0x8102200c05f 0x4804 11 1 2 0 [0xe122931dbe1448be1b287516288305,0xe09308252238d63e387cce07e07508,0x6b8348e382f854b49435b1f8e072d1,0x2f5ce9c69c76e134cb6b82f324d378,0xcc9bf6c73d9326fcf7df6c36cf8249,0x389a92cbc6cb2d271] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_227 : R 2 0x40108201405f 0x8804 11 2 1 0 := C 2 12 0x40108201405f 0x8804 11 2 1 0 [0xd07e30c4b34b1f8c70db1b131f0d37,0x245b4524be05e0be2dd47e2f988970,0xb76356347307e16a16b28db15f5278,0xd34ced17830915c731e1e5b41c522b,0xe1360f168ad3349b73cebe3114baeb,0x20dcf128821575d14daf3e34e38d31,0x38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_228 : R 2 0x200120202405f 0x10804 11 1 1 1 := C 2 12 0x200120202405f 0x10804 11 1 1 1 [0x2d25d24b3e38e0d1d524b35524b1c5,0xe0aaede2dd49e1041237858fe14e38,0x29bdf82c83d241f6dfded4b8e38307,0x2482f8e2b36baf32cd3c7238e10e10,0xb0932dd6b23836bb7527624824b338,0xbb8ba06f39acdec76fb6fcc8ded9f8,0xe2cdb6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_229 : R 2 0x1000180204405f 0x20804 11 2 1 0 := C 2 12 0x1000180204405f 0x20804 11 2 1 0 [0xaf3e2ebabcedcf3c2dcf6507cf0c75,0x72acaecacc782f3cb846ce05cb0e05,0xdec688b1a230c8f173de272eda030f,0xdf82d1e3825c3cb20be0816acede2c,0x1781783092c8e05e1444f1cfaf0e33,0x70f1ca78d3cfe07238238e381cb247,0x40f1de3c7e0be201cbe0d1f8e05278,0x207238bc74493cb2c714715c53844b,0x411e0c372e3844c4c730779c47044d,0xb6fc6dcf8e072c7288e132f8e38c78] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_230 : R 2 0x8000300208405f 0x40804 11 1 2 0 := C 2 12 0x8000300208405f 0x40804 11 1 2 0 [0xe38e3827824b1f82f8e382c82b81c5,0x6f82472ca278e08e3840f1cb3081cf,0x1cae08e1b407e381f83473f8717e34,0x1d13491cb2c7e293514472cde3820a,0x74a74b349e3821de0de1040de1d2c7,0x349e10e10348] (by decide +kernel)
private def n_231 : R 2 0x100200405d 0x804 12 1 1 0 := S 2 0x100200405d 0x804 12 1 1 0 1 (by decide) (by decide) [(0x100200627f,0x814,11,1,1,1),(0x10020860df,0x844,11,1,2,0),(0x100240c15f,0x884,11,2,1,0),(0x101208445f,0xa04,11,2,1,0),(0x108220485f,0xc04,11,1,2,0),(0x8102200c05f,0x4804,11,1,2,0),(0x40108201405f,0x8804,11,2,1,0),(0x200120202405f,0x10804,11,1,1,1),(0x1000180204405f,0x20804,11,2,1,0),(0x8000300208405f,0x40804,11,1,2,0)] (by decide +kernel) ⟨n_221,n_222,n_223,n_224,n_225,n_226,n_227,n_228,n_229,n_230,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_232 : R 2 0x9240800800805d 0x100c 11 1 1 1 := C 2 12 0x9240800800805d 0x100c 11 1 1 1 [0xc38e1db70cc7e01e38e380781efaf6,0x1c7e11bf8e300781ebc2fb73e2de07,0xe2abf2c2de22ae4b6dccd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_233 : R 2 0x8888800800805d 0x1014 11 0 1 2 := C 2 12 0x8888800800805d 0x1014 11 0 1 2 [0xb38535bb8274c72c6de34e34d78bb0,0x2eb6cab8ab8db4b6cdb8e34cb1a62] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_234 : R 2 0x8421800800805d 0x1024 11 1 1 1 := C 2 12 0x8421800800805d 0x1024 11 1 1 1 [0xa73d75cefe38e38af0e2ac38c38c76,0xe33cdee2bc35b34c38e35c73e2b1f3,0x38c1dcf4e33e24c35] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_235 : R 2 0x8208a00800805d 0x1044 11 0 2 1 := C 2 12 0x8208a00800805d 0x1044 11 0 2 1 [0xb38bafe2ae32d78cf2e21cf5cf4db0,0xab8e2ad38e38db2e2fdb2d78d2ae32,0x380781f8e38936b78cf8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_236 : R 2 0x8102840800805d 0x1084 11 1 1 1 := C 2 12 0x8102840800805d 0x1084 11 1 1 1 [0xbedceb278e0121e26a5ece0caadbf6,0xbb4d32b6dbf3ab5c78b21275b75b78,0xd501eb82dcaab6dbdebedcf8c68b2f,0x1e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_237 : R 2 0x8040a01800805d 0x1204 11 1 1 1 := C 2 12 0x8040a01800805d 0x1204 11 1 1 1 [0xb76ceaae4e2ce38af4b78e141f0b71,0x178078cefe32e2bcb0b34b2cd33e38,0xc32b781cbc2db75c35e30af8cc7e0b,0x894e0bbef345e38e2492fd24be8af4,0xe2de09b75bcbe0b1f85c7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_238 : R 2 0x8020880a00805d 0x1404 11 0 2 1 := C 2 12 0x8020880a00805d 0x1404 11 0 2 1 [0xc38e38c6b245e2b2c7e38c38e38c75,0xda9db3a6be31cf6c38245a492c7e2c,0xa78cc78b8ce9bb1e33e12245a78bf6,0x88e2ef2c11f6d88a78d36dab2c8e38,0xbefaf32f8e36e29c3614124a538245,0xbebe2bbf4e22e1fdab2efbeb2ef] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_239 : R 2 0x8010820840805d 0x1804 11 1 1 1 := C 2 12 0x8010820840805d 0x1804 11 1 1 1 [0xc6fe38a78bf8c75e383b0338c2dbf6,0xb6dc2b1f84dee20bf8b70e33cabe07,0x7ade2be0b048341b6fe31cc7e38c68,0x2eaf824d4cae0a61224a39878916a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_240 : R 2 0x8004802801805d 0x3004 11 1 1 1 := C 2 12 0x8004802801805d 0x3004 11 1 1 1 [0x30ae09e07e0c48c2b894c249e091f3,0xbc926d54b247db8288bc9278247e36,0xa71cb5171e2ebf8accbaeb4b92fb48,0x7b8c0796da2d630b76a78d69c78aec,0xb6bc70db8b8a92de18b72bf5d9e7ad,0x45e0ce2914ce3804d1e2962cb5b65,0xb4b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_241 : R 2 0x8001800a00845d 0x9004 11 1 1 1 := C 2 12 0x8001800a00845d 0x9004 11 1 1 1 [0xe05338e1148c24b378149e13e38047,0x14d4c9e38e08401e38a78178e384b8,0x32baefc78e18ab8c3614c4f8309acb,0x438338438e382f8201e01e05310441,0xd4f82c9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_242 : R 2 0x8000a00808805f 0x41004 11 0 2 1 := C 2 12 0x8000a00808805f 0x41004 11 0 2 1 [0xc33e38e38e38e05e09e0ce30e38b75,0xe05e38db3e2de34e34d30e38cafe2c,0x1d124be38e0730a178e1de09c78e38,0xe0be38349e07e38] (by decide +kernel)
private def n_243 : R 2 0x800800805d 0x1004 12 0 1 1 := S 2 0x800800805d 0x1004 12 0 1 1 55 (by decide) (by decide) [(0x9240800800805d,0x100c,11,1,1,1),(0x8888800800805d,0x1014,11,0,1,2),(0x8421800800805d,0x1024,11,1,1,1),(0x8208a00800805d,0x1044,11,0,2,1),(0x8102840800805d,0x1084,11,1,1,1),(0x8040a01800805d,0x1204,11,1,1,1),(0x8020880a00805d,0x1404,11,0,2,1),(0x8010820840805d,0x1804,11,1,1,1),(0x8004802801805d,0x3004,11,1,1,1),(0x8001800a00845d,0x9004,11,1,1,1),(0x8000a00808805f,0x41004,11,0,2,1)] (by decide +kernel) ⟨n_232,n_233,n_234,n_235,n_236,n_237,n_238,n_239,n_240,n_241,n_242,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_244 : R 2 0x4002001497d 0x200c 11 2 1 0 := C 2 12 0x4002001497d 0x200c 11 2 1 0 [0xe381f8e38e0fe38e384b8455338241,0xe0950c4b83145123f850d3cfe3834a,0xe36e14e385b8e16e146a06a0e14e0f,0x70a4ca68a3783773f858f4cf3783c7,0xe0fe38db8e164ca278cb64c9358492,0x70f70c3734f536fbf31c9e0fe381f8,0x90ddb2d4c54c48c3c7d8dcb43c73d5,0x79c336e0f1dcda41f1cb832488db38,0xe38e0d5c7e38e38e09e095782478b8,0x1144f34c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_245 : R 2 0x4002003227d 0x2014 11 1 1 1 := C 2 12 0x4002003227d 0x2014 11 1 1 1 [0xe38df830ae0ce0be382b8e3804c1c8,0xe1628e078e122f830be0b1cf3f8041,0x2f8e0c3f830fe012f828b30e30e3c1,0x2c1e2004b1f8047e07e0e1f81c150e,0x1e39638be0e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_246 : R 2 0x4002001227f 0x2014 11 1 1 1 := C 2 12 0x4002001227f 0x2014 11 1 1 1 [0x6c83d12f8e385383b8238e38238287,0xe38e122f8e38e382b8e0ce0f238817,0xe0fe0be38e123f8e383882cae38e18,0xe38e2ed38e383b82f8e0ecf7e0b2b8,0x3f8e382ce23883853820b63828b338,0x2d7c62df73b744863870b2b8e34e38,0x2258512cce18e08e38dc84f83b8238,0x4b8e38e0a2cfe38e3820e3f83cbe38,0xc60e3846be16e152f82b8e3848ee0b,0xec08] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_247 : R 2 0x4002011847d 0x2024 11 2 1 0 := C 2 12 0x4002011847d 0x2024 11 2 1 0 [0xa72e01e38338e36e0160131e31c248,0x54e4b8e383b8049335338e29e35578,0x4be09e01e1f1cbd58d78564c8e55b,0x38d3413b804be0934e2f569ac8ce07,0x312b3534c4892cbe01695cda5d85c7,0x30e24759a3a06965b8b30cf6c8b2da,0xc80c80e3891c9bde] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_248 : R 2 0x4002083087d 0x2044 11 1 2 0 := C 2 12 0x4002083087d 0x2044 11 1 2 0 [0x1f8e07e0fe0d3892382073555491c1,0x238e0de0754930930f54fe32e0c3ce,0xe0ccb8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_249 : R 2 0x4002409107d 0x2084 11 2 1 0 := C 2 12 0x4002409107d 0x2084 11 2 1 0 [0xe09e0738f2082b81ce207e0ed8f2c1,0xe0f9f82c73d24b82b82783f8e16578,0xe0b9b82cf1edd54c9ce1534e54de0b,0xe0e351678e38dcbe08e0e37839e2f8,0x3f3cf03b5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_250 : R 2 0x4012081407d 0x2204 11 2 1 0 := C 2 12 0x4012081407d 0x2204 11 2 1 0 [0x2c868c23824752ce08e07278e012f5,0xe14d14736e072ebdb8b78b4bbf81f8,0xcf8238e37b7823391c9187ae52e734,0xcb8baccacb67d95cafc2eb2cbf6caf,0xb88b789e722dcdecafe382332af738,0x34acb1b6fcb61f6e2bc81e27b67234,0x34a21c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_251 : R 2 0x4082201807d 0x2404 11 1 2 0 := C 2 12 0x4082201807d 0x2404 11 1 2 0 [0xe0b70ee0969be0be0be38e38278201,0x1f844bbe52c9e082d22093782c92c7,0xe07cf8d3771bdf32cbd781ca378213,0x4783782f81f6bf3c9bc2bc2bc2fdf2,0xe11] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_252 : R 2 0x84022009007d 0x6004 11 1 2 0 := C 2 12 0x84022009007d 0x6004 11 1 2 0 [0x2c9e0e3c1ad13f1df834bd78e38047,0x238e0be0bcf8e122c1cf7e2778de38,0xa78cf8cf52cce38e09067449e38df5,0xacb275e0d06dd71dc1273073c73df8,0x2f03012c1aeb2c9323c4bc0c04b06b,0xa6da6dcb3e25da9cb6d2ec32ccc98f,0xc34ce9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_253 : R 2 0x404082011007d 0xa004 11 2 1 0 := C 2 12 0x404082011007d 0xa004 11 2 1 0 [0x3912cce1bbca1c9e381f8269b2f235,0xc16b01db438f9812f829a2b03ac1cb,0x4a082cbf4b33c20b3882ee38cecb1a,0xb73c73beee1aa60da9a60e2ccf8cf8,0xb31cedb22d34b30233bc81d7b77bf3,0xe369b8dadbd282ce07071bf3d36b15,0x574c1ae20c74daec419b4bf3e07815,0x20830f347d34bf0c74d2f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_254 : R 2 0x2004202021007d 0x12004 11 1 1 1 := C 2 12 0x2004202021007d 0x12004 11 1 1 1 [0xe32478e38e0ce18e38392e38e08241,0x3f83cc2cfe38a483cbcc83882f85b0,0xbf8cf1c6f2ca3b8e09e0b1cfe0a2f8,0x3d2338e3820a1ca28d24ce34cf8c78,0x24fe0be3834735230c449e0f2479cb,0x273e20878c5124de093d234a35c70a,0x278badc11bafe11bb1e1c6eeb67447,0x24fc47c36aef3c76ebc78b473f1e2d,0x247bebc6ddb8af7c71] (by decide +kernel)
private def n_255 : R 2 0x4002001005d 0x2004 12 1 1 0 := S 2 0x4002001005d 0x2004 12 1 1 0 5 (by decide) (by decide) [(0x4002001497d,0x200c,11,2,1,0),(0x4002003227d,0x2014,11,1,1,1),(0x4002001227f,0x2014,11,1,1,1),(0x4002011847d,0x2024,11,2,1,0),(0x4002083087d,0x2044,11,1,2,0),(0x4002409107d,0x2084,11,2,1,0),(0x4012081407d,0x2204,11,2,1,0),(0x4082201807d,0x2404,11,1,2,0),(0x84022009007d,0x6004,11,1,2,0),(0x404082011007d,0xa004,11,2,1,0),(0x2004202021007d,0x12004,11,1,1,1)] (by decide +kernel) ⟨n_244,n_245,n_246,n_247,n_248,n_249,n_250,n_251,n_252,n_253,n_254,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_256 : R 2 0x20008002497d 0x400c 11 1 2 0 := C 2 12 0x20008002497d 0x400c 11 1 2 0 [0xc523f8e37e385605dd338e16e15241,0xe1057848f2473cd55251033831530f,0x40a1f8e103c979e49568c43548ce38,0x8ca2471c7e38bc7cb8d7734f293355,0x4c726f26fbf3d713cf48a4d074fe16,0xe073ca378338e38e09295247] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_257 : R 2 0x20008002227f 0x4014 11 0 2 1 := C 2 12 0x20008002227f 0x4014 11 0 2 1 [0x5b7e12e0c38ae38238290e14e08307,0x2b7daf87857828e2f8e38e08e38e2c,0xbb7e382f840ce13727408b32e38238,0x21428be33d78e31c75e0a2f8238e0a,0x671a55c69c758503f828cd2b952e12,0x31531ae314cc4cee0a20ece367821a,0x8e0a38e3f83b8e3828c438e0e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_258 : R 2 0x20008012847d 0x4024 11 1 2 0 := C 2 12 0x20008012847d 0x4024 11 1 2 0 [0x20c733c59d38e386f11c9a9a70704b,0x20924de0724ce0ce0938804d248e09,0xe0c04830948c078309e08e0d20d3b8,0x378] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_259 : R 2 0x2000840a107d 0x4084 11 1 2 0 := C 2 12 0x2000840a107d 0x4084 11 1 2 0 [0x40938a27822be385712f82f82f81c1,0x378bf5df75cb1cf54f1f8e0d3f81cf,0xcc9c4d3cb3dd34ee38209e193882f5,0x388356d9de30] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_260 : R 2 0x2000a022207d 0x4104 11 0 2 1 := C 2 12 0x2000a022207d 0x4104 11 0 2 1 [0x20b250207338338287e384b31d32c1,0xdebd8fe1040a2381cf2f85b82092f8,0x1f8d344cc4123f4413cb64133c9c10,0xceb3b8e38231d4ae0c1f8e07e0b28a,0xdf8e0b1d75c72781e1c7687327178b,0xe32e0e1c9c7125328fe08e383142c7,0xe0b20fe0fe38e1be0730b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_261 : R 2 0x20018082407d 0x4204 11 1 2 0 := C 2 12 0x20018082407d 0x4204 11 1 2 0 [0x1cb209e256e5be5275e0ce08e382c1,0x30be38e0a54954c24d1d22b8550678,0xe3134fbf3e33c552382c7d4c1f8688,0x6b464d65634be08e0c27820be07] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_262 : R 2 0x20088202807d 0x4404 11 0 3 0 := C 2 12 0x20088202807d 0x4404 11 0 3 0 [0xe38e0dd714f1347cb250ee38e08049,0x1cb201e38d71c4d1cde381f8078e31,0x2f8e3828c1f828be0a2cc078df8e38,0x547308e0730c30836ad78055ab5215,0x3848d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_263 : R 2 0x20408803007d 0x4804 11 1 2 0 := C 2 12 0x20408803007d 0x4804 11 1 2 0 [0xe07e1334754974e209e08388e382c1,0x27824d3cb2382c954b207e151d5ccb,0xa4b30a1d32de48a1f84ebcf8e0720b,0x24724ccf3df8278e0b1ebc30db3d6b,0x54a20fe081f8e38e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_264 : R 2 0x420088012007d 0xc004 11 1 2 0 := C 2 12 0x420088012007d 0xc004 11 1 2 0 [0xbc81cc2af209e3830ae082783092f5,0xa89e31db6bdbdb8bf6ccc99a22f68c,0xc6f238c47077bdbdb8a2ab38d33e15,0xe29db1c6cdb1aacd36e0c9b7e2abf3,0xd07069c47078e01bb6d29cf6c78daf,0x34a76befa6f4c11e6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_265 : R 2 0x2020208022007d 0x14004 11 0 2 1 := C 2 12 0x2020208022007d 0x14004 11 0 2 1 [0x39b06bdac870bf6c0736a1cec01cb7,0xd90347cc7410bcb42a8d0c01530933,0x69bcc06c3e032cdb376cc1042a429,0x876e34c08db6baaa36c32e21be05b6,0x1e6d101f89b0847d0be38c01b2e3a8,0xc2e1f0e36d38aae7a8e283c82cf34b,0x276c8f3e95cf3e0647801531070e01,0xb2b3c1c6b231bdab2a30c3c8ae8e2a,0x381db6beae2edaaa27876bf1d21cf6,0xbcae083473f32a9af41f8e17e2f2f4,0x2f83cd3411c8e387b8271ae82ea36b,0x22fe01249c52e33a4bd013c8309341,0x34940e3411cf2cc5162783f8e193cc,0x2c924bc344018202093b8e093b820b,0x17208] (by decide +kernel)
private def n_266 : R 2 0x20008002005d 0x4004 12 0 2 0 := S 2 0x20008002005d 0x4004 12 0 2 0 5 (by decide) (by decide) [(0x20008002497d,0x400c,11,1,2,0),(0x20008002227f,0x4014,11,0,2,1),(0x20008012847d,0x4024,11,1,2,0),(0x2000840a107d,0x4084,11,1,2,0),(0x2000a022207d,0x4104,11,0,2,1),(0x20018082407d,0x4204,11,1,2,0),(0x20088202807d,0x4404,11,0,3,0),(0x20408803007d,0x4804,11,1,2,0),(0x420088012007d,0xc004,11,1,2,0),(0x2020208022007d,0x14004,11,0,2,1)] (by decide +kernel) ⟨n_256,n_257,n_258,n_259,n_260,n_261,n_262,n_263,n_264,n_265,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_267 : R 2 0x7900020004005d 0x8006 11 2 1 0 := C 2 12 0x7900020004005d 0x8006 11 2 1 0 [0x238685e380472b82816ca2ea1c8309,0x1c72f8bc8b8a327c47c671ede1922c,0x1ecc691cf9d8e0e40a6f8e265486ea,0xe31e0ae38b4f3381dbb693f8e299f8,0x9189103f8e07e38b4aa0fbb81cf2b8,0x782f8e381c5dc7b31a4f9f8e072ad,0x78e1134ae29b0714f2c734c20c291,0xe182f83c198890ce056882f82f8287,0x238e0de073c59b830d1cd2f8e38301,0xe052b81781c130de3830fe0b34b34c,0x9f79f72ec78c36b307177e0fdd0e0b,0xb6e1f841a14b3952152c13cae103e7,0x2fe2f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_268 : R 2 0x3d00020004005d 0x8006 11 2 1 0 := C 2 12 0x3d00020004005d 0x8006 11 2 1 0 [0xbb1e2ee292ecdeebb822cdf8e31bed,0xbf6ab864d04a34521b278a6ce36e38,0xe0e98cb36b2c60cab82efdf738be0f,0xde75781f8a767b690bc7742e2a4daa,0xa9aaa868a30b2efe059b8db82c92ef,0x7089b894f3f82c92f8e3824f16a7b8,0x9ecdb1e2a9efe16bf8e38aac72c228,0x6aabf6b1ea9be0c9f8a6cab8ab8b1a,0xbf1b1caafbb8bf1e0b9ecbea078317,0x81aaafd8bbcbb2b7969eebea1ea078,0x9aeb2ca8514ae279ca52ce2fe09] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_269 : R 2 0x1f00020004005d 0x8006 11 2 1 0 := C 2 12 0x1f00020004005d 0x8006 11 2 1 0 [0x20aa08a1a338bf7728e2fe38a2cdad,0x3381f7decbf8d6fd782b7e0c278e37,0xd77a67ab6daab366afdb5ad8da4aaa,0xacbbf8e36e38927ddee0e7a46ea89e,0xab73493098eeaf8287e38277aeb3aa,0x22694f3cb1c1248e18e09dc929e29a,0xe01e2fbe7d87618278e2ab1cb08a1c,0x24bd782e7b2fd8ae01e29e2caf89f8,0x90a62adb8078078248d69e2cac9238,0x38e2a8dd8e37ab8e28a78bf8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_270 : R 2 0x8988020004005d 0x8014 11 1 1 1 := C 2 12 0x8988020004005d 0x8014 11 1 1 1 [0xd74e38e2ae0ca9ee38ab8d2de24cb6,0x6dbb38c6de27b2dd2abaeaaae38e38,0x16ad6cb2eb8c1eee0c06aca0b6ce2a,0xaaee2ed38e32aaabb8e05e35e0720c,0xcae04bc47e2ccb4324064a2ee32c6a,0x72ad38bb4cb86f2b87b896eea241c1,0x2a931ab8b2dd2ee319b8ab8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_271 : R 2 0x988820004005d 0x8014 11 1 1 1 := C 2 12 0x988820004005d 0x8014 11 1 1 1 [0xcb4e31d78e38d77d2dd18b78c78b36,0xdedaaeaaee2abb82b8aa6e38e389b8,0xe2ed38e07e10ab828744e9383ac141,0xc6c634a97d2d932b71e19d6e0741f1,0xe0122cc752d1e1ee2a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_272 : R 2 0x942120004005d 0x8024 11 2 1 0 := C 2 12 0x942120004005d 0x8024 11 2 1 0 [0xd3816fb77d4c8b89b4bedc747b4cb6,0x2d898e14b16ab7e2fb7159eab4] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_273 : R 2 0x910224004005d 0x8084 11 2 1 0 := C 2 12 0x910224004005d 0x8084 11 2 1 0 [0xe28e2be31cb8c779319abd71e35b76,0xe1f3f8e29e38e2e8b58b89b582e9a0,0xe2dab4e38b5c8b8d26e2492a938ab1,0xb64d64d6dd32e0ebf89a6c64d75] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_274 : R 2 0x9080a0804005d 0x8104 11 1 1 1 := C 2 12 0x9080a0804005d 0x8104 11 1 1 1 [0xdefe35e2d0413c104fb77d6fe38df6,0xd0ee107acaadde67aab72820ab8bae,0xaa9ca4d2d1f4a35c51078b712c7bee,0x7a41f1a60e20baed15e247a4d2ec67,0x3eebe2] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_275 : R 2 0x902028024005d 0x8404 11 1 2 0 := C 2 12 0x902028024005d 0x8404 11 1 2 0 [0xdb7d2db36e059f6e11df8e2aaf6b75,0xd1abed2c5b769e7bedbedd9b04fbf8,0xe05db8db7df6bd8b31] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_276 : R 2 0x900820804805d 0x9004 11 1 1 1 := C 2 12 0x900820804805d 0x9004 11 1 1 1 [0xd78e1de2cdedb78b38d387ebd78df6,0x3780786906afe2dbf8bf879ee2de34,0x782070781c1e382c830b0471f8245,0xe342b814a5d6e2f151277e38291287,0xe38bb8e3823544e207147177e322c7,0xe38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_277 : R 2 0x900420204105d 0xa004 11 2 1 0 := C 2 12 0x900420204105d 0xa004 11 2 1 0 [0x6aecabe37d78defb78938be2bf4b76,0x82ac753b86b4948a34aa2d0e39a38e,0xe14b2ad5ad38d2cdecb35d38974a0a,0xbead1eb6fe1e9edcaabaed357f8e01,0x92ebade1ab649327afa319f89de7aa,0xcaee34245dedbb115bbedaa7aa7a90,0xc6cb647b4] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_278 : R 2 0x900220084025d 0xc004 11 1 2 0 := C 2 12 0x900220084025d 0xc004 11 1 2 0 [0x575defe05578305d4ad6f2af28c2c1,0x285e0c14e305305238e35e2de35e38,0x16c54f2c73381f82b84f82f82f82b8,0xe369f2b76dcc28e14c28a178c771cf,0xe38d35bf5bf6c74bad] (by decide +kernel)
private def n_279 : R 2 0x100020004005d 0x8004 12 1 1 0 := S 2 0x100020004005d 0x8004 12 1 1 0 51 (by decide) (by decide) [(0x7900020004005d,0x8006,11,2,1,0),(0x3d00020004005d,0x8006,11,2,1,0),(0x1f00020004005d,0x8006,11,2,1,0),(0x8988020004005d,0x8014,11,1,1,1),(0x988820004005d,0x8014,11,1,1,1),(0x942120004005d,0x8024,11,2,1,0),(0x910224004005d,0x8084,11,2,1,0),(0x9080a0804005d,0x8104,11,1,1,1),(0x902028024005d,0x8404,11,1,2,0),(0x900820804805d,0x9004,11,1,1,1),(0x900420204105d,0xa004,11,2,1,0),(0x900220084025d,0xc004,11,1,2,0)] (by decide +kernel) ⟨n_267,n_268,n_269,n_270,n_271,n_272,n_273,n_274,n_275,n_276,n_277,n_278,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_280 : R 2 0x2c90080008005d 0x1000c 11 1 1 1 := C 2 12 0x2c90080008005d 0x1000c 11 1 1 1 [0xd3838be24da12383992e7e1106dc37,0xd2bb6eaedaae2ce1f8078b67c78b78,0x3a6347c651f44b49c522eaabe28e01,0x3c83f10481c5e2b2f41c7045b6be17,0x171e241d29f8792d8f1c15cb20bc5e,0xbae1c72312cb071048c741742ed1cb,0x88914b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_281 : R 2 0x2a22080008005d 0x10014 11 0 1 2 := C 2 12 0x2a22080008005d 0x10014 11 0 1 2 [0xe01e38a38141b2ee34e2ce2eb32db7,0xe2ecb2cabc38e22e388afcb2c348b4,0x320c38d36e2b981ba4da88b8d38db0,0xcb0bcdbcd345e2ebc7bc51c114506f,0x345cae249b22b2e049c34c2be1abf4,0xc32cb0ba11f6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_282 : R 2 0x2908480008005d 0x10024 11 1 1 1 := C 2 12 0x2908480008005d 0x10024 11 1 1 1 [0x54a541945e2ae2d0699f8b41a67bf1,0x34776c1cb44704114d9cacad341978,0x6ce3406edb7bf4cb85b2b459411e7,0xcb4dee7f82b6d2f6efdf7bf8df8b34,0xbed7f4bb8cb7b37bb7e071c1d2f074,0x3013c5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_283 : R 2 0x2840890008005d 0x10084 11 1 1 1 := C 2 12 0x2840890008005d 0x10084 11 1 1 1 [0xd38b2c7f06f07f0d34aecbf8af1db7,0xc6d96b369e341efe2fc30c05bf8e32,0xe31041e17e310451f4e079b2b6bb6d,0xa09b72b41d31dabe2ca6bc78076545,0x29e22636ac7d38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_284 : R 2 0x2820282008005d 0x10104 11 0 1 2 := C 2 12 0x2820282008005d 0x10104 11 0 1 2 [0xaf4be6e32c78c51a45e11352645047,0x16fdc5349205e0f7cb07825106ed37,0x5dbe27bf7e08be9bf7e052c82c1c49,0x30906b045aefdc8174baf06baef04e,0x2bd2b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_285 : R 2 0x28080a0088005d 0x10404 11 0 2 1 := C 2 12 0x28080a0088005d 0x10404 11 0 2 1 [0xe27db1e07b2fe38070bc7b29e32b77,0xb85e07bdbbedc47147078bf8d1db27,0xc6da6906de05e05071dafb74bf2e07,0x3dee0be0a1478a7d38801c71a74db4,0x17128504828554f2f87082812cb045,0x78b43ce2c704924520e2cb20a3c7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_286 : R 2 0x2804088018005d 0x10804 11 1 1 1 := C 2 12 0x2804088018005d 0x10804 11 1 1 1 [0x20cc2d2871c5b6db69281af09edbf7,0xc872c1bb8c64b36876befe1b98a20a,0x1f1bf6e059b414b1f244b14b1d71c7,0x14a147078da9bc7d28dad2ed1cbcb2,0x4018b242c42ec769f62c7bf42873c7,0x2f078] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_287 : R 2 0x280208200a005d 0x11004 11 0 1 2 := C 2 12 0x280208200a005d 0x11004 11 0 1 2 [0x38be0c38ae0ee38e07ab8cb840b201,0x14a1f856d16fb4bdcb1c517824e28c,0xe191c7378e0e2781c740c2483491cd,0x6451cc24d14d34b2c72c8247407345,0x9205e0c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_288 : R 2 0x2801080808405d 0x12004 11 1 1 1 := C 2 12 0x2801080808405d 0x12004 11 1 1 1 [0xb74bf4b70e36de0e3848d178e38047,0xc4b84854fe01272248e0923704c178,0xdafdc5e084412cf70b14b2b7d01148,0x14122ee0a071e34bec872c38e1106d,0xc72bf1dedcb43c5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_289 : R 2 0x2800880208085d 0x14004 11 0 2 1 := C 2 12 0x2800880208085d 0x14004 11 0 2 1 [0x3e2cb8c4731de323228a954788a201,0x33830e536e0c5d244ac5142fdc7e10,0x30aa6bcb8e0c30738e2b86cae0ae38,0xd8914d7c9571447e0cb7241d1cfe0f,0x209a4de0de10d8f147e0ac34dcc14a,0x34a28838520d24de0a270a453c514e,0x172c6f511e0f1473abaf1a78af7e0a,0x1c5bf4d37d37c71dc9e102052853c9,0x7d87af7d2d791cb062dc38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_290 : R 2 0x2800480088015d 0x18004 11 1 1 1 := C 2 12 0x2800480088015d 0x18004 11 1 1 1 [0x40b28138be3838a14b3c9e0c241147,0x52fd9228128c0546412c114be2f745,0x2ca14a289e0c2b858a3819c5e0b30c,0x154e0e07868b34938a17853828b25a,0x2f83b8e38e0ce0e2b838114d271369,0x141a7204a172cade2de30becd31bf7] (by decide +kernel)
private def n_291 : R 2 0x800080008005d 0x10004 12 0 1 1 := S 2 0x800080008005d 0x10004 12 0 1 1 53 (by decide) (by decide) [(0x2c90080008005d,0x1000c,11,1,1,1),(0x2a22080008005d,0x10014,11,0,1,2),(0x2908480008005d,0x10024,11,1,1,1),(0x2840890008005d,0x10084,11,1,1,1),(0x2820282008005d,0x10104,11,0,1,2),(0x28080a0088005d,0x10404,11,0,2,1),(0x2804088018005d,0x10804,11,1,1,1),(0x280208200a005d,0x11004,11,0,1,2),(0x2801080808405d,0x12004,11,1,1,1),(0x2800880208085d,0x14004,11,0,2,1),(0x2800480088015d,0x18004,11,1,1,1)] (by decide +kernel) ⟨n_280,n_281,n_282,n_283,n_284,n_285,n_286,n_287,n_288,n_289,n_290,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_292 : R 2 0xd240200010005d 0x2000c 11 2 1 0 := C 2 12 0xd240200010005d 0x2000c 11 2 1 0 [0xe2de20e38a33e38e2ac9669ee32b35,0xc32e2de21ab8b70ab8e2de27e30b73,0xcb8e38e33b6fe05b6abc5ced2aae2a,0xb20bf8cf0e2d238430c24e09e33e2b,0xcadbecc2db30e2cbf8ab2e30e2ccca,0xe213f828fe0a05fb6acb8cb3be3cad,0xc901c1e38c90e072b8832e38e2f26d,0xd273367273] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_293 : R 2 0xc888200010005d 0x20014 11 1 1 1 := C 2 12 0xc888200010005d 0x20014 11 1 1 1 [0xab0bb4238d2ae34c22ab8c1bc34b32,0xe30d2cc35e35e076a7e22d45d31e35,0xbaab3814899e238aaed35a34b64c38,0xc35e01d2cd38b38e07171d6de349b0,0x72aab082ce381ead74a6eb6c178a34,0x30b35baac35b6ae26626c70] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_294 : R 2 0xc421200010005d 0x20024 11 2 1 0 := C 2 12 0xc421200010005d 0x20024 11 2 1 0 [0xbaee34bb4c30c70e341e18b8aaed73,0x22c175e31247e0a247bd8ba2bacd2c,0xb2fd5ee3833838e938d70d5a2c9a9c,0xc201758f8385e38d6f22cc6f92c7ae,0xd2fe38e0ce35c3504fc50047b30227,0xe35d2cb34ab1d785f5d2ae1dc5c1f5,0xe208b5c35e1c8acd78c2ae38b38e2a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_295 : R 2 0xc102240010005d 0x20084 11 2 1 0 := C 2 12 0xc102240010005d 0x20084 11 2 1 0 [0xa2ce0aaecaafe2daaa40ce26e0abb5,0xb78e34c7117116aab4b78b6ababe2f,0xaafaafb78bf3d28e0a20832eca8af8,0xd34ca4b0c9acb87e05233e2dab8d32,0xbabbf8aaecb8234caf76fd34b78b2f,0x34be0c73d38e2c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_296 : R 2 0xc080a08010005d 0x20104 11 1 1 1 := C 2 12 0xc080a08010005d 0x20104 11 1 1 1 [0xe38b31308c2cab0b6ac2ce38b38bb3,0x2ace2ae0ac2cc38078ab8bb8e38e2b,0xe2862db0b1ebbb8e2ae1ee18b74e38,0xb2be2ce0ab2ee32d78c6be2ee2ae18,0xe35e2ac32832a78e15278175e18872,0xb38b38c38e0a04a06ee0a935c38b32,0xd70d78c72d72329bb8c29bb8e35d31,0xb1ee2dc35] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_297 : R 2 0xc020280210005d 0x20404 11 1 2 0 := C 2 12 0xc020280210005d 0x20404 11 1 2 0 [0x2e6ab8be6becb319ebe38af8aaea75,0xc20ab87eac33e072e7066bdb238bc9,0xe382e9c78ab4c6ee30e0816be31231,0xbf8e2fcf2c2be2aceaaaee38b2ee38,0xcebe0d30c2783331f8d38cf0a78e38,0xd389b31c9e08e38cf8cf8cb0c33e30,0x3451e7c29bf3c33b382f8e2ee38baf,0x278247e38e0122cc6c4a0cd2c0b24b,0x805cb82c5bf82454454cb44b1f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_298 : R 2 0xc010220050005d 0x20804 11 2 1 0 := C 2 12 0xc010220050005d 0x20804 11 2 1 0 [0xe0a30ae0a32d20fbf8e2fe0cb78c74,0x81eaafe38e2fcf838a32ebaabf8a8a,0xe33738af2bb8ab5e202817b8e2ac1e,0xe28e38d78e2de38cb0caaab8807732,0xbcc1478f2b78e35e38e1ee08e05e01,0x24704c238b6f285bef24ee0ae38e31,0xe3870ec6aa35e101451c52c9e09338,0x789] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_299 : R 2 0xc008208018005d 0x21004 11 1 1 1 := C 2 12 0xc008208018005d 0x21004 11 1 1 1 [0x36f88cccfe0f34be38d38e0e405047,0x2f8e08078e0ae01305e05e3807814b,0x6efe3315de05e0b1783f8238281e38,0x301e0123830f1783c514ae2f3f8cdb,0x738310338b74e11e38e0a2c1e38178,0x28535cbcd35bbf82db373d0ce0d178,0x38e0be0fe05141e116d9178e05] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_300 : R 2 0xc004202011005d 0x22004 11 2 1 0 := C 2 12 0xc004202011005d 0x22004 11 2 1 0 [0x4c7e1623839320f3cfe0be0c2c7281,0xe3830f178205e38e38e0827838be0e,0x34b178e38e0ae38251147e1e3153cc,0xe3860fe0734a2c7e0ae0a1c5e1be11,0x3c7e07207396e07238278e071781ca,0x2cd20ae0f73834a1782053c9e38478,0x3cd36d1cf30d3072451d11cb1cd1d1,0x2f3e2d238e2fe34e079c737838de38,0x4c924dcb5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_301 : R 2 0xc002200810205d 0x24004 11 1 2 0 := C 2 12 0xc002200810205d 0x24004 11 1 2 0 [0xe0b1f83383c51756871d0547e05281,0x178445245e0b1cb23828e207e382ca,0x2871474cf20a3f82455893093f8e0f,0xe0f3f3e2d16dd311d12b82912c7e38,0xd132912081712ebd4b26d3c5e0a16b,0xaf824c1c9befb474c8d4be092d8151,0xcb0b49238e38d2ecec285bade38b0a,0xcf8e2ecf2caf3c91483335efbc5d33,0xd2ecef] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_302 : R 2 0xc001200210045d 0x28004 11 2 1 0 := C 2 12 0xc001200210045d 0x28004 11 2 1 0 [0xe38e38d3830ee0b338d38e382381c1,0xcef2f5e38d3820ce0c3f84d0e3830b,0x1d14102cc2c9e07e38e38c78c1e260,0x20ee10e0e37824de0743834b60f209,0x409e0b1482131781504d03471f8207,0x407e1020b1f81cd3c7e0c24740524c,0xe0f207af42c72f53493472e72c724c,0xf255247] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_303 : R 2 0xc000a0009000dd 0x30004 11 1 1 1 := C 2 12 0xc000a0009000dd 0x30004 11 1 1 1 [0xbcb3ccb7834de38e1d3f0c0b32dc75,0x6b0b71beabad7a0ad9441b81b4bbef,0xab0cf822eb51381e33b6bcf8178878,0xbc8c2ccefb1ec30b2fcf0b9f6aad32,0xcb4773e0fa4c320a8f32ab71aafbf4,0x7adbb82382cb2d9e2ab1ec2dc736aa,0xc05e2d9acb733783ed7aae34aadab8,0xbafc78cf8cf1b5acb8ceec38bb3cf4,0x41040ae1ccb0aabe2abe92f3e2fd38,0x20f38be3820a0782912813452f028b,0x37342164d2c5278e0e1552cee0d24e,0x34d371e0817136f3cdbc934a249288,0xbafa6422d14b249c38778230b73373,0xc712cbe0ce34ab0bf114b74b20caaa,0x34e1db6db71bede232cc308b2d] (by decide +kernel)
private def n_304 : R 2 0x4000200010005d 0x20004 12 1 1 0 := S 2 0x4000200010005d 0x20004 12 1 1 0 55 (by decide) (by decide) [(0xd240200010005d,0x2000c,11,2,1,0),(0xc888200010005d,0x20014,11,1,1,1),(0xc421200010005d,0x20024,11,2,1,0),(0xc102240010005d,0x20084,11,2,1,0),(0xc080a08010005d,0x20104,11,1,1,1),(0xc020280210005d,0x20404,11,1,2,0),(0xc010220050005d,0x20804,11,2,1,0),(0xc008208018005d,0x21004,11,1,1,1),(0xc004202011005d,0x22004,11,2,1,0),(0xc002200810205d,0x24004,11,1,2,0),(0xc001200210045d,0x28004,11,2,1,0),(0xc000a0009000dd,0x30004,11,1,1,1)] (by decide +kernel) ⟨n_292,n_293,n_294,n_295,n_296,n_297,n_298,n_299,n_300,n_301,n_302,n_303,trivial⟩
private def n_305 : R 2 0x55 0x4 13 0 1 0 := S 2 0x55 0x4 13 0 1 0 3 (by decide) (by decide) [(0x88dd,0x14,12,0,1,1),(0x4215d,0x24,12,1,1,0),(0x20825d,0x44,12,0,2,0),(0x102045d,0x84,12,1,1,0),(0x808085d,0x104,12,0,1,1),(0x4020105d,0x204,12,1,1,0),(0x20080205d,0x404,12,0,2,0),(0x100200405d,0x804,12,1,1,0),(0x800800805d,0x1004,12,0,1,1),(0x4002001005d,0x2004,12,1,1,0),(0x20008002005d,0x4004,12,0,2,0),(0x100020004005d,0x8004,12,1,1,0),(0x800080008005d,0x10004,12,0,1,1),(0x4000200010005d,0x20004,12,1,1,0)] (by decide +kernel) ⟨n_174,n_185,n_194,n_195,n_206,n_219,n_220,n_231,n_243,n_255,n_266,n_279,n_291,n_304,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_306 : R 3 0x108669 0x28 12 2 0 0 := C 3 13 0x108669 0x28 12 2 0 0 [0xe38e0be38e382f80b8e38e380421c8,0x83879adb8e0be1e7a2e01e252c10b8,0x7804de018b8e20e16e019b0ce4996,0xe337d32c2e38441655e173b82f8e38,0xe3808be0b4c1e34e36078976bf8042,0xe380b8dc1ccde38e022f808be172cd,0xe0ddf8373e2499390d71a9b60b844e,0x378e1337870e4f82f8e1347809f38b,0x56345de0be3807804de3860d4e638d,0x1371384b8e07b2caa449ce24704302,0x307d0c078e3490d73804cb8cd1c1c1,0xe0be0ddc130ee074b82f830dd8e138,0x38e73804be0738de014848982c2392,0x60b0411cc48e04434430d12672670e,0x41830c10ee041d810e04e10e41c117,0x472c22c143808b1c480b3381c41cc,0x1cee1160408b2c12c21e23381d604e,0xc4c04d1c47da40c05f58404b604312,0x10c084e01e0e1c43101c4384057107,0x104df3382102b7738c10b1d3353347,0xcc4d103b811272880cd82e0e08be07,0x70431c42010c71cb36e0b4044a010c,0x412ea55304739a04b410b8c38434c,0x38405130e2c7d8e1381c440e2c2e38,0x3812c42cc80e2c1e0b3076913842f8,0xd9a3b48344361da] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_307 : R 3 0x820a69 0x48 12 1 1 0 := C 3 13 0x820a69 0x48 12 1 1 0 [0x30408408a344e0448208ce0430a1c1,0x2b8e38138e04e0e43811038d08e50d,0x13808ce333b4e3638d284e0ee0c290,0x10d40e34a39fe04e0d138e13344e02,0x3043f8e0f20f3d91f840720229040a,0x384e371cd30720f338347e38e381c4,0x34d1c73773c4e0de1d1f8e08138204,0x52d80f502dc829a288b38d773c7e0f,0x10ce0271c3b860ce023cf3b8e14e38,0x302e0ae0ae1f58ee3828448471f60a,0x1f8a61dc7d961299ca3c73786ce410,0x707e3840ae0fd8fbf8ccfb6fd8830a,0xe0a6e699be38538d544c41c71c7e26,0xe0271508420241320243820a3087a7,0x20c9786d5e13e23df754de0428234a,0xe134b8135853378284bd5bf7e084f8,0x2883441d9e19e3811312db4eb19a82,0x11e118382e0210812d0844cae0f348,0x1ce107e0808c09928421913808434e,0x64d10fe0721a2b81041d911f34fe04,0xe1a1f8e1d378e38e021383474cde19,0x3f8a8e3f8a8e778e38e02288e381f8,0x34d34fe151c8e381c720de38e02e07,0x8a1c258728234de0c1d0] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_308 : R 3 0x4081269 0x88 12 2 0 0 := C 3 13 0x4081269 0x88 12 2 0 0 [0x50e1889410d28d28b54b056284207,0x8a2f0e018043b84415422d028b2ca,0x2c810844b082e1de0804a38d377290,0x28d3633422c1e0434b0781020443b8,0x10234f74b34474b28a34f0b7288115,0xe0a39638838e2c838a59c40a70a410,0x202dd13842ce10f2cfe113c4050288,0x4482f82c86cbe0428128864b28808e,0x8828a10a64b10b784e029c2b7710f,0x40808e2c12c104438b34220a1080b8,0x881352f64881013736732041012ce,0x2822023c85412cee0be112c234b2f8,0x282341e0234b3912380482916c22ca,0x3808128864e3f5e0de0829549c2cd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_309 : R 3 0x20202269 0x108 12 1 0 1 := C 3 13 0x20202269 0x108 12 1 0 1 [0x10c3871c4287338e13e19e13dc22c1,0x11c0b3db8282e117c2e0e44a11211f,0x438e38202e101db1c22b81eddcae0c,0x4843c8e38207e042cfe0fe04438e38,0xe0ee0f31438be0f1083cf2f84523d1,0x1385044883df58f2f820f40b1ce1c4,0x1f82b8e3838438f1c72f01c4404dce,0x2f82b8e382821f8e07e08438090e08,0x31a5041ca58e08a0b83884021f8e02,0x2382101022cf2b8288db82820b8e36,0xe294d028be363f82b82f85cf4d0e0a,0x282e11137dcf2822d368228c2b72c4,0x44f3cf44b30be04df1dcb2b850f20a,0xc77bf8c771c4be5a54e1a1024d170c,0xd8f4f82133f82963163cce0ae08bf8,0x2b82c72080936c728ae0f219502e21,0x1c22923883d36cbe08338a17e0a1cb,0xe3813858ae04087238c1c08722d493,0x8cbbcb9ef3cb9efcca3166d32c4e04,0xccbccbcdf238e18284cf34f82822f8,0x3930b8e184f5e30a8fba2d8b1332cb,0x78f2f8e0720be02e0be0238b50f238,0xdf3210e0808b4142dad4a08b4387d0,0x87e0e1d31ca3d3e381f8e0bda1e07,0xe0a090e0828828720f2f82b8e38e0a,0x2cb388287c33e2accb0882cb2f8e1f,0xe1a38be3840ae04e08e0be048cfe38,0xaf8c6be313f83b81119d13d72ce2b8,0xe1fe382381022cb20ae043db] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_310 : R 3 0x100804269 0x208 12 2 0 0 := C 3 13 0x100804269 0x208 12 2 0 0 [0x8a1d1e1452b47744be38455e02044,0xe0ddc23c7e026026073cae07e381f8,0xbcd2d50942f8e021cb1ed1cbe38df8,0x70f9dc5b8e0d1efdcd08b9f734b591,0x378e380b8347e0b0b8e0d54f3c2bf7,0x34f0812f81cc88c2dee02238cc71f8,0x4f80b804d08f0b7e3708108b3da342,0x8708de082386386072a555a288378,0x881cb20d58805608ae1020ae1b6cf,0x75b0475b820d1d6e16a286b5e1ed82,0x34b0783dbe0b44155385f2cde120b8,0x35d1cb1d55822b8081047e18e16088,0x48c29e7b8d78e0ce3828260b342342,0x22cd4be0d04c69828cd01288e0c214,0x8c2810881da49adcb1f8e141f81c1,0xa12efd96e3620ae025b7d8ae38e0b,0x34d3cf66f65ba6f04b3382b804b3c8,0x20c08121821805440808a2993c8041,0x2c204d490207e1054b3481cb68c1c2,0x598d9c20f0782e6d9220a092e0834d,0x378d4d1d030b40c213488401341408,0x4074c828b2101c81cae0c058610335,0xa884923412f873831f5881da04ad88,0x648e38418052498608e3040808b230,0x28240ae0728d6821c808c2021c1e07,0xe381c22382b8087e38e383c121a1d2,0x23808804d75937845b84d30a3380b8,0x58a4c122d4cae0c0783c8416298e11,0x3830a338] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_311 : R 3 0x802008269 0x408 12 1 1 0 := C 3 13 0x802008269 0x408 12 1 1 0 [0xe380b8e38d0bcd52c4e38e38102201,0xe38e0e454e38e3808e2cee38d8be04,0xc77e382cc2f80b838438c09f31b08a,0xe1b3256d53828783112f8e0a08b117,0x1076981082386871022f83b83342f8,0xe1610d1c80b831258e10408d6885f8,0xe1140d08e3846087571ce34811e482,0x397450110107384e11d081cd538384,0x34244e1c22cb2d11ca4ca4911ca2c8,0x204e0744413420759110808be041cb,0x1f844734430747745534736230a1cd,0x10b1f8d30a5308de0d291288347e0c,0x10810c2885cd2045d711310b217e04,0x21234b54d13808ae3811370a1022cb,0x83848248830b79328d5c41d348b2dc,0x84e35138e081081022f808a6cb6cd,0x9cb56f9e79cbcf6db5b4d4f4e0c4c8,0xa53cf5542b69d4254b0a7d77def9e7,0x11329328808d6d72cb21310ac36cf2,0x7553782ce34e34b1f6cdfcf62ca38b,0x6cb85b2cb2b8e04756d045f820234a,0x6b62cb11f5572f8097e021112c82a1,0x10be1b34b358557108217204e082f8,0x3445110b11f10b0b839b10a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_312 : R 3 0x4008010269 0x808 12 2 0 0 := C 3 13 0x4008010269 0x808 12 2 0 0 [0x1cf04f2b8e0e078287078681202344,0x1f6e015783f8e381cf0781de68ae27,0x2b82c73811d138268e29a28e2385d5,0xb804b2ca1c260b34f3ce08780b491,0x38ae38213042e19455e38e0a0811ca,0x8b0553dc08b44120b28b08c238e0f,0x30138c28a69acf3c484412f8e0ee38,0xa33212688a355336aebae7a449408a,0xe0de38e0b53830804b09c51e238511,0x729cf82022080822cc2f808c2f8342,0x3cd04209a081347e1a2c8e01e0b20c,0x338e0c7cd37829830a4d23073f848b,0x20c28e338201514208e38078513641,0xe0148d28e508e154d52881cf30a493,0xd2ebadd6cc1a58c2f81cd230a942b6,0x2b8e0ce1dcc704e3482a78f0cee348,0x8823838130a7472f3b74e23778dc7,0xe2c5b8e07e0ce0273828738c50e08b,0x4c834730de02e0234e1d434d5022b4,0x1de5c7d4a0b850228e448e07e382d3,0xab85372c8d4e735e171cd21358d30b,0x5cde0120a0b87f6c1de36d96207cf8,0x34704b1eb55106bd781ca2cb052548,0xe1104a34c4483b82f3db820de0ee38,0xa2cc36af52cd0482872c738804a548,0x9e3acab3d6bcb8cf3220b0a4920a8,0x688e0d28838232e088ceebb0caa208,0xa381f3c8807830be081c138d70a21a,0x81ec162120aa397b82223c38acd228,0x21ca2ce08e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_313 : R 3 0x20020020269 0x1008 12 1 0 1 := C 3 13 0x20020020269 0x1008 12 1 0 1 [0x34d1381f840f37834b10fe1848c042,0xe0d4cf2843782841d0e0f3781cf28f,0xe132c4e15d783474f81cf2b8e371c4,0xe3804f3383b804b238e0180f38d638,0xe36e1004d0743b63cd2384012c8e0d,0xe35e0758730b4381d02383b3233cb0,0xe0748128140d101e0110b3901cf288,0xb8b4122ca347e0e13804b1380441ce,0x338e082382b811943864c2811cb050,0x238e162f8281e082f8e3810f2c8101,0x4fe123ca04b68be38e08b7655ee08,0x310e38e012382c1115e172ca101e04,0x2132df05b43820b9619656cb3f1dc4,0xe161db5943f8638e162c123828e2ce,0x5a2c7e38138e041f8e0b3d2378e0d,0x4a544e1558404c2df64a2ca3071cb,0xd7830438b1f510428ae0a1d254a352,0x10e10b04e34d514495e0a10be382cb,0x1f104e587e042cc2d6cb890a34a564,0xe071043012f62c4e31d8764710711b,0x547e014cae07e0f1cce07338e1888e,0xdcddf83c704b10c30c1ed567638c36,0xe1534e1cf3b5078dab04faeee0dc33,0x5ce1c87db3c72d934be0d1c1237dcd,0xd371cf5cc1cb2ca40830704d04b28b,0xe01e012012c7b414012c8db0da3875,0xe19b6d34dc30aa71eb6e1b411cbd8d,0x288cedcf8b8dc6c38e3b8bf4acb2f8,0x37848b484078c7020ee23c75c5ca9c,0x39238a28738f1c4650e0d20de15e07,0x2d010ee38408e0c10d1381383b83ce,0x10d288ce334754d20828a208596204,0x37120d12d5f6d8de2ddcb2041f8138,0xb4b6c8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_314 : R 3 0x100080040269 0x2008 12 2 0 0 := C 3 13 0x100080040269 0x2008 12 2 0 0 [0xb4de1d3eddf877874d078e23dc12c2,0x378138101d733b82b83cae10381be7,0x40e04d355e1e3c4048408508378044,0xe0b79010107811610e04de10e0d6ca,0x10a4472c41ca29a138e0de1e747438,0xc38d785c734a2f01d7378d4a8ef60a,0x2b8e38e0ae0807830a2871041cae04,0xe38e0710ce38e1010428fe1133878c,0x3b820a1c730810f10a10a21028e10e,0x56f6cf20a1ca1c435138a1f81f8211,0xe191c434a1d31192874d0129d5b6f8,0x5e238a8e38a2ca204e0828a1f81f8,0x471ce28834b2017881c704a28b50a,0x2dde1739538c2d538b4f86932932c7,0xe179eb65b6db9eb5f31d31d65084c4,0x287b73b732ca4cce0a2cb213127bf8,0x615e0be381f82c11152cb20b238104,0x6cb0484072c1308e0f1cd2cd2f844f,0xd9620bd5de112cde0a1c1e0b21828a,0x208e387382c1e0829e796228e16230,0x38704ae3804ae381cb13831723806a,0x68a2812872ce50b3cb048d14d16581,0xe1d63820b04730be0d9142012c1201,0x48e382b8de12f8df8df81c740b55b,0x59bab2d4178b238d75a33d8b54ae14,0xe172cb7303b8e081cb1ca3882381d6,0x21734b373e0b38ae0b0445f8e0a04e,0x3012f81f62dd1cb38e2c744123804b,0x2c81d42c72882cf3ca40a1f879ae10,0xe182ee29468e0782c8308cf834704f,0x1ec1820b1cbb6f63128b1cb2b82e2] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_315 : R 3 0x800200080269 0x4008 12 1 1 0 := C 3 13 0x800200080269 0x4008 12 1 1 0 [0x3773c108ddcb2ca2c8e08dca081107,0x34120a2f740e2f808e04b08d288e02,0xb7704d1083773c804b20d04e288e08,0x36ddcf9f89f8101344e38404238dcd,0x74834fcf8237e2334ee081339f310d,0x119cf720434d077dcf408db1437e0a,0x10a08408a20b2f0a77484218402057,0xc4b2e39f8cf704d28844a34258b58d,0x204e3410be0828b44ae38202e082cb,0xe021306dba51c77755e080b8238111,0xe0c08155de1b6f6b2d2f808a138378,0xcb320f2c4073a4fa71df8e0b23830d,0x74e2cd9ce2cd044e01281cc4cc42ed,0xcebe0a042b785edcd70adccbb0bcd8,0xe1044204806baeb3593cf359d5d3cf,0x913e7cca08bde33f72f8377e0de02,0xb75676c33e31dc13422a9af62b8e04,0xcf81040b810828a1089cb20234a133,0x641e02444df5c75b6bd7720822c702,0x3d53822ce34d3cbe0b29554fe14055,0x38830f31120208a2f808a38160e08d,0x8a20234e088e0fe0d28d3c13b1308,0x23430804b0b8ccf44b2c204234228d,0x2d0cc1e15c4d0882f323104a44a20c,0x44230a0a3442381231a5bc717eb34a,0x215c4a47858c28f08f3d138844f282,0x3020a309b295342e0a6412ca21b3cd,0x2193d538b08231b3cc6488b364e64d,0x6480880993f3d4f2db3c22f8238] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_316 : R 3 0x4000800105769 0x800c 11 2 1 0 := C 3 12 0x4000800105769 0x800c 11 2 1 0 [0xe38e1a12dc71c64657931e0b111081,0x9901383d16073781c44440b888be38,0xe244780af0871d1e2de36084e2dd0d,0xb5a6acbf560b46cb78db6e381f3087,0x8b5ef1dd4b0e26bd52cddc2bebb6b,0x2c49982c4e0bb6dcc74c71c4342bcb,0x2c76d534711110b3470b4] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_317 : R 3 0x4000800111379 0x8018 11 2 0 1 := C 3 12 0x4000800111379 0x8018 11 2 0 1 [0x38245c095e02078e0e4775f80512c7,0xe013b8df4a0fb512f8dcf2b8e38df8,0xe02e0204de2bcd154d2f80972ed44b,0x4783423624413f8282e012d528ee0a,0xb8e0237734b0b8051e1504d44a393,0x44e44b54144f3c14552f8e38681e38,0xe0244e3912cfd2bbce] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_318 : R 3 0x4000800942369 0x8028 11 3 0 0 := C 3 12 0x4000800942369 0x8028 11 3 0 0 [0x1cb441118e0b10c28a1c1684e0a2c2,0x28730a1cb1c731a04ad0c10b10775b,0x138710c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_319 : R 3 0x4000820508369 0x8088 11 3 0 0 := C 3 12 0x4000820508369 0x8088 11 3 0 0 [0x3b8107e3504b7cd40d5d33b83572c2,0x438b2fd1013640d38d30ce0e44410c,0xd8e0441f804e1ee2f66b42c4718718,0x38c0430a6d16cd04e078] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_320 : R 3 0x400080050836b 0x8088 11 3 0 0 := C 3 12 0x400080050836b 0x8088 11 3 0 0 [0xdb8484b982b8c36684e38e35e0408b,0xe1ae0ec3669ad04a1ce384040847b0,0x4cd111e0ae0210e347d84282e381f0,0x44e1db08a3023786e136137784a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_321 : R 3 0x4000901110369 0x8108 11 2 0 1 := C 3 12 0x4000901110369 0x8108 11 2 0 1 [0x47838a3b8e1fd783e878ae15d0e084,0xd1630d0562c12873554f82c230e08a,0x6b83f85cee0b0aabc2aac0b0baabc2,0x126813b87782f504a064873] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_322 : R 3 0x4004810140369 0x8408 11 2 1 0 := C 3 12 0x4004810140369 0x8408 11 2 1 0 [0xab42cc2b71c43b811ad01138e012c2,0xb4bb342c4078cf3587d3654b2c7a81,0x2f4044] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_323 : R 3 0x4020840180369 0x8808 11 3 0 0 := C 3 12 0x4020840180369 0x8808 11 3 0 0 [0xdcb3572cd40b3cbe0e5f86ca10d042,0x138e040571d7e385412e52cb6cde0d,0xe0d04b60a1ce54705110f1d01c1e0d,0x381151cc30d304] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_324 : R 3 0x4800c00300369 0xa008 11 3 0 0 := C 3 12 0x4800c00300369 0xa008 11 3 0 0 [0x610e012b81012ca10bccbe38044382,0xbb39b3304bb37ae1013ced8de0a34b,0x40a34a04f3103042b829a138e0d10e,0xc472c148d04707728a298d0e138dcc,0xe30373d87a5fbb7a73] (by decide +kernel)
private def n_325 : R 3 0x4000800100269 0x8008 12 2 0 0 := S 3 0x4000800100269 0x8008 12 2 0 0 8 (by decide) (by decide) [(0x4000800105769,0x800c,11,2,1,0),(0x4000800111379,0x8018,11,2,0,1),(0x4000800942369,0x8028,11,3,0,0),(0x4000820508369,0x8088,11,3,0,0),(0x400080050836b,0x8088,11,3,0,0),(0x4000901110369,0x8108,11,2,0,1),(0x4004810140369,0x8408,11,2,1,0),(0x4020840180369,0x8808,11,3,0,0),(0x4800c00300369,0xa008,11,3,0,0)] (by decide +kernel) ⟨n_316,n_317,n_318,n_319,n_320,n_321,n_322,n_323,n_324,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_326 : R 3 0x200020002822eb 0x10048 11 1 1 1 := C 3 12 0x200020002822eb 0x10048 11 1 1 1 [0x3b887839110c2ce44b444e38e38202,0x30f7cf5f820a3b820c288e0e3f8e38,0x2c8e383d744830ae36d38e10877a4a,0x3384514986385c8478e08291e042ce,0x457e08438e0e138e0e7515c47515cb,0xe3844423765d7611089d16d146228e,0xa5dc69de375da4f2c439638b80a38b,0x208b923847b820a238384dd7e08e08,0xe08e0a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_327 : R 3 0x2000200060836b 0x10088 11 2 0 1 := C 3 12 0x2000200060836b 0x10088 11 2 0 1 [0x40c50ce1aaaad0229108238708a2c4,0xb83122ce49838b2874824d0338412,0x2f84f3df8e0a2e9dc72cbaf7e0ce0b,0x2c7db470d45439e29051f2c2e0a09f,0x402097dd134b38b2875182c7e3739b,0x9b42b840ae192cae0c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_328 : R 3 0x2000201028066b 0x10208 11 2 0 1 := C 3 12 0x2000201028066b 0x10208 11 2 0 1 [0xc69a6ddf138b4473d17cd1f82f8084,0x5db3f81dbe07e02c5b3f31e6b348c7,0x2d22c809058845de023eba5b34d85f,0x2c22f8b698e3a5d1da6c72d22c83cd,0xb45f2cb3483c22c73dfdc2] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_329 : R 3 0x20002400a0126b 0x10808 11 2 0 1 := C 3 12 0x20002400a0126b 0x10808 11 2 0 1 [0x1c808220a09d35bc771c820b087384,0x3cb34e74228768a2c8e3840a2239d1,0x416282b69a773b82a1dcd1f008e20f,0x102c7208] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_330 : R 3 0x2001200820426b 0x12008 11 2 0 1 := C 3 12 0x2001200820426b 0x12008 11 2 0 1 [0xe0468ae0ae042cb3cb859dcf284342,0x284851347e1135944d1c710f2c81f8,0x4841d984bdca10b4782974472c81d0,0xc67b73dca284478348484288288dda,0x29b47e0b20d5ca2c42079e710de32] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_331 : R 3 0x2008202020826b 0x14008 11 1 1 1 := C 3 12 0x2008202020826b 0x14008 11 1 1 1 [0x359e385e764b4f70842ed20ae04dc7,0x6d03a1217133d0e208293e0a2cb863,0x910a38db6f8b73dcb86120de38e1a,0x3b69e72f3cf708b8ca20411138e9f7,0x2944b2c40b3ccb4cd5cdcc22f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_332 : R 3 0x2040208021026b 0x18008 11 2 0 1 := C 3 12 0x2040208021026b 0x18008 11 2 0 1 [0x8b08a22b4cf3481c7c573c708ddc4,0x3482b831936a588347e0f34a08a1c2,0xe1d3483b830c34871cb3808a1d71ca,0x939d6376bca22fa4f314382238382,0xf] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_333 : R 3 0x3000280024026b 0x30008 11 2 0 1 := C 3 12 0x3000280024026b 0x30008 11 2 0 1 [0x448e0a76b7678519f7e0e348088107,0x8aab2db8dc234d5dd75408a342217,0x2882ca2cf28b08d20474d34c088082,0x28b38434b5cd2b8e0a2c42e11044c4,0x6b86c471a20210a3442c428e3789cd,0x20e76a2c43cb2175f83c473658251a,0x64464808de0e08e45f44b2cbe043cb,0x20bc6d44420ab516786482c8084a51,0x840b16f8e1d3ca61820e3dd28420a,0x454e085cd2822c820e3ca2da44d3cd,0xb332cc3083e0ccb10e10809a202202,0x38671e1920bce69b6478e0b22c] (by decide +kernel)
private def n_334 : R 3 0x20002000200269 0x10008 12 1 0 1 := S 3 0x20002000200269 0x10008 12 1 0 1 1 (by decide) (by decide) [(0x200020002822eb,0x10048,11,1,1,1),(0x2000200060836b,0x10088,11,2,0,1),(0x2000201028066b,0x10208,11,2,0,1),(0x20002400a0126b,0x10808,11,2,0,1),(0x2001200820426b,0x12008,11,2,0,1),(0x2008202020826b,0x14008,11,1,1,1),(0x2040208021026b,0x18008,11,2,0,1),(0x3000280024026b,0x30008,11,2,0,1)] (by decide +kernel) ⟨n_326,n_327,n_328,n_329,n_330,n_331,n_332,n_333,trivial⟩
private def n_335 : R 3 0x249 0x8 13 1 0 0 := S 3 0x249 0x8 13 1 0 0 5 (by decide) (by decide) [(0x108669,0x28,12,2,0,0),(0x820a69,0x48,12,1,1,0),(0x4081269,0x88,12,2,0,0),(0x20202269,0x108,12,1,0,1),(0x100804269,0x208,12,2,0,0),(0x802008269,0x408,12,1,1,0),(0x4008010269,0x808,12,2,0,0),(0x20020020269,0x1008,12,1,0,1),(0x100080040269,0x2008,12,2,0,0),(0x800200080269,0x4008,12,1,1,0),(0x4000800100269,0x8008,12,2,0,0),(0x20002000200269,0x10008,12,1,0,1)] (by decide +kernel) ⟨n_306,n_307,n_308,n_309,n_310,n_311,n_312,n_313,n_314,n_315,n_325,n_334,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_336 : R 4 0x811315 0x90 12 1 0 1 := C 4 13 0x811315 0x90 12 1 0 1 [0xe132f82f8e0ae1174f2ce2a5c77347,0x4cbe382b82b8d552f7e0a44ee38e0a,0xe2edca38a84a478e0a478e38e3818b,0x292391e137f1678d4be384782f82ce,0x291e38e38e0628f3b73b839cc75e38,0xe0a05a2c647828b0450f8e1238be0e,0x2c5e0b3cfe371413b81852f6e012f7,0xe1c2b70c5e06e38285e060cb2f8146,0xe1148318e151e1117784e2b848a1b8,0xe11e053d1dc50c314ee383953b7af7,0x14137838ddc10cd2c31432cf2cb0c1,0xe0b04a2c60f704b17844614ddc12cb,0x3412c10cb17814be015a944b2ca051,0x78e0e04b14128ddcde011832f8183,0x34adcd0f818337729ddcd04d07804b,0x772cb17718119d44b14be06141045,0x378ddd14d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_337 : R 4 0x4251d55 0x130 11 1 0 2 := C 4 12 0x4251d55 0x130 11 1 0 2 [0x3f8478e38e09e38e38e38378e38045,0x3c33f8df71c791c3470d86473c9e38,0xe386c93c9365e0e1f88490c1e3845b,0x35e30d431c92430c1243] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_338 : R 4 0x4051d57 0x130 11 1 0 2 := C 4 12 0x4051d57 0x130 11 1 0 2 [0xe09347678378e091f8e38e381c3e05,0x3b81cd3f8347278343e38e073d9355,0x454e383832437b8e03378e13e38e07,0xe38e09e031cd64d387278e1424f354,0x3f63f71f81f825cd784f8e130f80cd,0xc36f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_339 : R 4 0xc143555 0x190 11 1 0 2 := C 4 12 0xc143555 0x190 11 1 0 2 [0x1c54781c93d04cfe03e38e38e38241,0x2c359e0f84d1e383f8e383c7e3741c,0xc9e105951f8e0be0fe05e092f83b8,0xe0f24ee381cb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_340 : R 4 0x205049555 0x310 11 1 0 2 := C 4 12 0x205049555 0x310 11 1 0 2 [0x1d3e3871114b078e38e3858ee38343,0x4012f5445e17141278e0de07738378,0xd38649e383785090592785f8177df8,0xe381d93413b81cde05e15e17e09559,0xd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_341 : R 4 0x8014061555 0x910 11 1 0 2 := C 4 12 0x8014061555 0x910 11 1 0 2 [0x3b8355e38d2de10e380783b83d50c5,0x1c12f8e31e132f8e38e01e17e38e01,0x1f82f82c31c7043409409e38e01e19,0x2cb0f552bc770c13783b1543dd00c1,0x3804f2c35d52d61ce] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_342 : R 4 0x2001040c1555 0x2110 11 1 0 2 := C 4 12 0x2001040c1555 0x2110 11 1 0 2 [0x3b81d540e9153f8e38e37e38e38241,0x40335f40e7eedd1e0e1f80c9e05245,0x398596aa8ac9e38d370c914de03590,0x278e0f3d6e0bc56e111f8e387687ab,0x3cb1c31f40d0e2caf7e0de1558b245,0x40e1450e75f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_343 : R 4 0x1000404141555 0x4110 11 0 1 2 := C 4 12 0x1000404141555 0x4110 11 0 1 2 [0x2f8143255e11e0be383f8e38e38241,0x3c31f834f1450cde095782cf3c3e11,0x2c5e032c31780cfe11d2ebf8c780c7,0xe0f1cd1781f8dcb34334591940f40d,0xd71d112533913784c74c7e0d149e38,0x145e38e15e0534b1e740f0f660d158,0x2c5e16ddb0ce14f0dc5b3df8167909,0xe1ee09e38e072db1450f5e27df3e32,0x924e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_344 : R 4 0x8001004241555 0x8110 11 1 0 2 := C 4 12 0x8001004241555 0x8110 11 1 0 2 [0x60d14f0491cf049e0b178078e050f6,0x3c1bb8c35e14e35e03e03272178054,0xd383d4e380f8e1ec03b54b35c30df8,0xc210e1e38b70e3879e3b0e09e2626d,0xc8e7960573d441b6eacb5e30d78d61,0x58ea833b8df458e434c2acb83b0d66,0x1c1e38c10254e10e23c010f00f40d6,0xab1e3861e278e09e3817814fe382c1,0xe1b14fd38871278df1849347851e2b,0x38e162f8e272f4156e0e1e7e1b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_345 : R 4 0x40004004441555 0x10110 11 0 0 3 := C 4 12 0x40004004441555 0x10110 11 0 0 3 [0x71c720818430610c10410c38e20b34,0xe050f382081c818430410430e3882c,0x930c18530b38bc5e1cbc5250814735,0x71cb20b1c72c72cc2c928b28b28638,0x91cb20918e14b3763741061092081c,0x3cde3174de324770789375c7414810,0x1d30f1c6cdc51d34cf0c94490f3578,0xaf8343c593623783d53c5e03c71c6b,0x91780d91493783cf2ef35fc71] (by decide +kernel)
private def n_346 : R 4 0x4041515 0x110 12 0 0 2 := S 4 0x4041515 0x110 12 0 0 2 6 (by decide) (by decide) [(0x4251d55,0x130,11,1,0,2),(0x4051d57,0x130,11,1,0,2),(0xc143555,0x190,11,1,0,2),(0x205049555,0x310,11,1,0,2),(0x8014061555,0x910,11,1,0,2),(0x2001040c1555,0x2110,11,1,0,2),(0x1000404141555,0x4110,11,0,1,2),(0x8001004241555,0x8110,11,1,0,2),(0x40004004441555,0x10110,11,0,0,3)] (by decide +kernel) ⟨n_337,n_338,n_339,n_340,n_341,n_342,n_343,n_344,n_345,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_347 : R 4 0x20101915 0x210 12 1 0 1 := C 4 13 0x20101915 0x210 12 1 0 1 [0xe38bb03f2db8e381b8e38e38e06045,0x5ca3d3c531913f84d1378e116b8e34,0xc0f4383d25c645189365328f44f2b8,0xc0a8a4e1b9535cee30cb85d33d23a3,0x4923b839069a9cde33cb854f555cb2,0x9f82b45ca497292d9948a4b88e3cec,0xe38cd389354a4edd4e3974975da838,0xe135783d8b38bf8e2f4786ae7acdb8,0x1b8c7244f7b8b2fe2a3ca34ea98e38,0x40d6b8e0ae0ae0ae38e3828ee38e38,0x191278e387f8355838e1140d3f87b8,0xe0ee383f857834f3cd3cde1cc9ae0a,0xe0ae1148ee38e381b84b8e38e38291,0x2b8e381b8e384f8e38e064cf477378,0xdb81b84f82b8e38e0de38e1ee385f8,0xe27e22c75e38a77c57db8b77d78e32,0x90fe1ed38c71c0de38cb1e384786f8,0x28644a3f88f7e343f83512b8362d31,0xe38e38ce82956b838ae38286e15378,0xdc7049341e0ee381877381d2243e38,0x375349446395ab70784371cd05519c,0xe1268f24e58d18ae387111ce0c7251,0x18934154a2467875492463f81c9e11,0xe0904e441181281e38e061c334a047,0x4944a0463c61c9e184c1247e09dcf,0x70b78cb5e383b8e065d738a18e5cd,0x252e121870d2b75e3818304f1cf346,0x686347249a6baf5e176067cadc33b8,0x1c3e370cd351449cadd4d0c635834a,0x78e07d8f0c61c30c7187049278586,0x1cf446e012861c35f71cf6f80c3386] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_348 : R 4 0x8010033bd 0x814 11 1 1 1 := C 4 12 0x8010033bd 0x814 11 1 1 1 [0x2f818fe38e11e10e218014244952ca,0xdf840fe38078678dd23b81a039ee15,0xe0e3f8e103b63b81b84f8c37191678,0x3c1499aef499e38bf56f1d2cdf8e1e,0xe38e382cfe38e38e06db4acf4813ec,0x457e1b4b8078051e013a0e10e38e12,0x499e38db8e01d1ca86decd6cd5fd4f,0x3f8e1ae0fe38190c34e381b60464e5,0xe014a1cb0a5ed78e013b8e380786b8,0xbef571d78d34438d71e31c6fe38193,0xe0e4b84b838b2d34d34f1c784f1e31,0x12] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_349 : R 4 0x8010031bf 0x814 11 1 1 1 := C 4 12 0x8010031bf 0x814 11 1 1 1 [0xe102b82f8e382f8e382b8e38e0a189,0x3b83f8e38e062f8e0e84b3b8e0ee37,0xe38a953b8e0ae38e12e0fe0a4913b8,0x4783cae3844fe383cbe112d3e38e06,0x44b2b86f43cfcf8e0e48f2f8e381b8,0xc78d31d78e3818b391e1973818ee37,0x2cf4f1e0b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_350 : R 4 0x80120b31d 0x850 11 1 1 1 := C 4 12 0x80120b31d 0x850 11 1 1 1 [0x856e0be38e0e2c747804ae0a1b82c5,0x782f80532e0786290e012ca1c1e21,0x286670dc745118a2f8391cf7e38507,0xa] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_351 : R 4 0x80908391d 0x910 11 1 0 2 := C 4 12 0x80908391d 0x910 11 1 0 2 [0xe38286251041289dd61b5d8adc1247] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_352 : R 4 0x880900b11d 0x1810 11 1 0 2 := C 4 12 0x880900b11d 0x1810 11 1 0 2 [0x4b848e4382b8578481e12073541447,0x2891561892782f888ad863b83b8e0a,0xe38386dc914a48e24b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_353 : R 4 0x4082101311d 0x2810 11 2 0 1 := C 4 12 0x4082101311d 0x2810 11 2 0 1 [0x17818a1872453c5e1add21f81462c1,0x447e0fd8949254f178547db83d7146,0x15a2781785d23b828abde38a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_354 : R 4 0x20088102311d 0x4810 11 1 1 1 := C 4 12 0x20088102311d 0x4810 11 1 1 1 [0x416592d763f8e38078e38078e01185,0x4d51c15c92f8e38e350553ce6c1774,0x18924f2c72c9e375b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_355 : R 4 0x1000a0104311d 0x8810 11 2 0 1 := C 4 12 0x1000a0104311d 0x8810 11 2 0 1 [0x550678559067c67bde55eb5be06449,0x3911c5e155553eadf8e0604e19ebde,0x141df8e372c7e061cb151041147514,0x3f8047dcb4451471cb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_356 : R 4 0x4000280110311d 0x20810 11 2 0 1 := C 4 12 0x4000280110311d 0x20810 11 2 0 1 [0x6d928fe3840ee06e3870ac51e38047,0x2b8e05e0fe0678fe3825749319a495,0x2cf2ca3f838a245e38496278145241,0x63ca3ce29124139b2c9] (by decide +kernel)
private def n_357 : R 4 0x801003115 0x810 12 1 0 1 := S 4 0x801003115 0x810 12 1 0 1 3 (by decide) (by decide) [(0x8010033bd,0x814,11,1,1,1),(0x8010031bf,0x814,11,1,1,1),(0x80120b31d,0x850,11,1,1,1),(0x80908391d,0x910,11,1,0,2),(0x880900b11d,0x1810,11,1,0,2),(0x4082101311d,0x2810,11,2,0,1),(0x20088102311d,0x4810,11,1,1,1),(0x1000a0104311d,0x8810,11,2,0,1),(0x4000280110311d,0x20810,11,2,0,1)] (by decide +kernel) ⟨n_348,n_349,n_350,n_351,n_352,n_353,n_354,n_355,n_356,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_358 : R 4 0x40040053bd 0x1014 11 0 1 2 := C 4 12 0x40040053bd 0x1014 11 0 1 2 [0xe0de30e38cb6e38e06e38e38e38281,0x2dee2f4ebe38438e383cde38e38e0a,0x186e34b86470bf5e38e06e38e38e0a,0x486e0ae11378450460197e38438c51,0xbf5e3818be382b8e12478e382cae11,0xd0ac382b83f87522f11b8446e38aef,0x792e383f771018f354e30d38e0f198,0x3d0db7dca7b85c6db855b6f5b38486,0x965371e10d785d34d47f83f834b452,0xe15d782f85e0837e3840b3f8e0fe10,0x838378e0a3d5d782f828be35e38e14,0x38e34e06e38e10] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_359 : R 4 0x40040051bf 0x1014 11 0 1 2 := C 4 12 0x40040051bf 0x1014 11 0 1 2 [0xe0de384b8e062b8e0d2f8e38e38289,0xe17d4b478e38e15e06e38e383f83cb,0xe38378478e164b818ae144382cd2d7,0xdb8ab8bf7e384382b8e10b76e0f2f8,0x3c6e382f8e31d78e38378c2ad74b57,0xe0d3f8e0fe0be385d5e122f874a478,0x38e113f5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_360 : R 4 0x400420d31d 0x1050 11 0 1 2 := C 4 12 0x400420d31d 0x1050 11 0 1 2 [0xe0a3511b81c678d181e384cae072c5,0x781cbe11e3828d1b52c70512f51f8,0x5922ca] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_361 : R 4 0x400502551d 0x1090 11 1 0 2 := C 4 12 0x400502551d 0x1090 11 1 0 2 [0xd4184de38e011c924de09538e01146,0xe38e385a95231cde0de385c5e12349,0xe38e35e363cde05e0f79248f48de38,0x71cc38cc5254e2adb825234940f141,0x3f8e0d145e1c409050cb2bafd9d592,0x738932e24c905acdf8834e0b4d32f8,0xe121700522cf48504b141276e28a13,0x5cb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_362 : R 4 0x400c08591d 0x1110 11 0 0 3 := C 4 12 0x400c08591d 0x1110 11 0 0 3 [0x1d4df8345e0544118a1873c7292349,0x44714f5411b8e06] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_363 : R 4 0x420480711d 0x1410 11 0 1 2 := C 4 12 0x420480711d 0x1410 11 0 1 2 [0x3f34782b8078e10e11050e384ca187,0x2452c904a4781492812f848acb6e35,0x445e3804be1625124518ae0fdf8e01,0x245] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_364 : R 4 0x4402401511d 0x3010 11 1 0 2 := C 4 12 0x4402401511d 0x3010 11 1 0 2 [0x2cae072cf1c9e38e12e16e0ae11146,0x9202475d648a278d78e110454491c9,0x1c12b858be07e38278078e1328f045,0xe0f54f4cae163780452d304724ad75,0xcd13c7e1c278e3854a4962c9047e38,0x178d521cb276e0135c28b3cad97069,0x278b70e2dd49d4f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_365 : R 4 0x20408402511d 0x5010 11 0 1 2 := C 4 12 0x20408402511d 0x5010 11 0 1 2 [0x2951c9353e123c504a256592289146,0x14f04dbf75e748f1ca3783497491f8,0xcefd9024b04b1f815094a78b3d5278,0x78c05c0adb5e38e1714b94dd4588b,0x2765143f6b052c9a81e29c38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_366 : R 4 0x100420404511d 0x9010 11 1 0 2 := C 4 12 0x100420404511d 0x9010 11 1 0 2 [0x449147e0f1f844a287145278449146,0xe37e20badbecd871412cfe3804a78f,0xe371472761781c52c1e2a8372c1e20,0x11dd6250] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_367 : R 4 0x800480408511d 0x11010 11 0 0 3 := C 4 12 0x800480408511d 0x11010 11 0 0 3 [0x15c2872c614a8b5347df828724f141,0x4b1d3517894d175b75d4d146489346,0x91c91f81c65862abe20d28] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_368 : R 4 0x4000600410511d 0x21010 11 1 0 2 := C 4 12 0x4000600410511d 0x21010 11 1 0 2 [0x4511cd3491c7e0934ae09e0f287141,0xe0d14578f24614617828be1c2c9e05,0x190e2c1b51493c61561d02d2407e38,0x40a24a246295e181ea1b8bb85f434a,0xb851c5286e16e3054645218aab1d55,0xbca1cf48b3ca485e0a2f848a28de0d] (by decide +kernel)
private def n_369 : R 4 0x4004005115 0x1010 12 0 0 2 := S 4 0x4004005115 0x1010 12 0 0 2 3 (by decide) (by decide) [(0x40040053bd,0x1014,11,0,1,2),(0x40040051bf,0x1014,11,0,1,2),(0x400420d31d,0x1050,11,0,1,2),(0x400502551d,0x1090,11,1,0,2),(0x400c08591d,0x1110,11,0,0,3),(0x420480711d,0x1410,11,0,1,2),(0x4402401511d,0x3010,11,1,0,2),(0x20408402511d,0x5010,11,0,1,2),(0x100420404511d,0x9010,11,1,0,2),(0x800480408511d,0x11010,11,0,0,3),(0x4000600410511d,0x21010,11,1,0,2)] (by decide +kernel) ⟨n_358,n_359,n_360,n_361,n_362,n_363,n_364,n_365,n_366,n_367,n_368,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_370 : R 4 0x200100091bf 0x2014 11 1 1 1 := C 4 12 0x200100091bf 0x2014 11 1 1 1 [0xe1a3b8e12e06455e381b8e0e6f724a,0xe38e062785f86f8578e381b8b97937,0xe32e36390354e0e1b83783785cd40e,0xd37e0e43738de36e1134d386e15810,0xe38df8e3438d7d06cd2f8849e35bb8,0x34e359438e16d89e38e38e06377e37,0xe09e2dd38e0b478e1225824e44b246,0xe0b278e3819a390449e132f8b74e38,0x4d0e38e38e2b80ed224f8aef8902f8,0x383b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_371 : R 4 0x20010019957 0x2030 11 2 0 1 := C 4 12 0x20010019957 0x2030 11 2 0 1 [0x6780c9e38df828e5c7e38e38e38dc5,0x1f85782781da543278dc32773434d9,0x3832591c9dc725d577256647343289,0x64a247e03475e13e386c31ea0c7e1d,0x99c91f75cedc7dc76d1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_372 : R 4 0x2001008b197 0x2050 11 1 1 1 := C 4 12 0x2001008b197 0x2050 11 1 1 1 [0xdc31832f86f70f72d96914832f7245,0xcf70cbe10e380c624e3b8477277e38,0xe0c6186283] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_373 : R 4 0x20012029317 0x2110 11 1 0 2 := C 4 12 0x20012029317 0x2110 11 1 0 2 [0x18b0f82f8e0a7b5ddb2c7e1d1cb0c5,0x381ce0cd28a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_374 : R 4 0x20090209917 0x2410 11 1 1 1 := C 4 12 0x20090209917 0x2410 11 1 1 1 [0xd534d3d38e38378e38e14e14e11285,0x1cd250243183247d34bf73510f8689,0x371c9c75e381890c9e10246e06] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_375 : R 4 0x2201200b117 0x3010 11 1 0 2 := C 4 12 0x2201200b117 0x3010 11 1 0 2 [0xd78e03e38e384d33837eeb2c0d0dc7,0x2c3d37e381b8243df8e38e38e06af8,0x190e1d54b2784b8e222432c915b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_376 : R 4 0x420090019117 0xa010 11 2 0 1 := C 4 12 0x420090019117 0xa010 11 2 0 1 [0x2b8af0147686bd11e1aef249147c77,0xd7849ac341838054461d36db6dbc0d,0xaeb6f8378193e0a4d14d1343e32b70,0x2eb486694185e171c638ae1744d347,0x2c625328a246147be71ce186a07ac6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_377 : R 4 0x2020210029117 0x12010 11 1 0 2 := C 4 12 0x2020210029117 0x12010 11 1 0 2 [0xbdd7f75b8e0adcddf74d348e3972c3,0x38ae12df8e125f85cedcd40a6ea35b,0x34914e38a5dfdf46ebcd34a57ce3ab,0x48529355bc37e134056c51b7595378,0x4126f8c955f05f834ea97e1b185178,0x1de3adcca48a18b1c66d3b35d70278,0xa] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_378 : R 4 0x10020810049117 0x22010 11 2 0 1 := C 4 12 0x10020810049117 0x22010 11 2 0 1 [0xdacc06c58586baab05545e0d243cf7,0x1e4ab8b32cf6e039f6c0b143475d51,0xa32cb0d78b762a0e22a361e4e2eb32,0x1f81780c6db3e031c31b8a28178d78,0x2432a8ab2d91d90cb30d439438a29b,0xd04074063432c61d725064de21185,0xcc94514071f8e13e0b4f84d1e0b18d,0x2c91784f8bebab86f5b871c7bef193,0x1d2cd0c90cb2f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_379 : R 4 0x80022010089117 0x42010 11 1 1 1 := C 4 12 0x80022010089117 0x42010 11 1 1 1 [0x44e28de0a6d934ae0334d80a351405,0xd7e1b0ce64d6035ef0cee0e29b2a3,0xe10e38e38e381b4374356e38515198,0x43849b1c90f8e0e28dd0dd0d59228d,0x5098d9e1958d0ce27818754d247546,0x515e214b81860ce1d5278455e27615,0x3b82a0450bddd31e10a17d47e3824a,0x24934d2462c96cb0f8] (by decide +kernel)
private def n_380 : R 4 0x20010009115 0x2010 12 1 0 1 := S 4 0x20010009115 0x2010 12 1 0 1 1 (by decide) (by decide) [(0x200100091bf,0x2014,11,1,1,1),(0x20010019957,0x2030,11,2,0,1),(0x2001008b197,0x2050,11,1,1,1),(0x20012029317,0x2110,11,1,0,2),(0x20090209917,0x2410,11,1,1,1),(0x2201200b117,0x3010,11,1,0,2),(0x420090019117,0xa010,11,2,0,1),(0x2020210029117,0x12010,11,1,0,2),(0x10020810049117,0x22010,11,2,0,1),(0x80022010089117,0x42010,11,1,1,1)] (by decide +kernel) ⟨n_370,n_371,n_372,n_373,n_374,n_375,n_376,n_377,n_378,n_379,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_381 : R 4 0x100048113155 0x4090 11 1 1 1 := C 4 12 0x100048113155 0x4090 11 1 1 1 [0x85204e07898f6114f8e0f2b8e110cb,0xc7e3648a04716069871a81a3c3e38,0x4c93d10ce4a017844e3f80780431f5,0x68e0c7e2e3f704e15a253445e124f8,0x1784c916e2b759569c287e375a43e6,0x9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_382 : R 4 0x100241019155 0x4210 11 1 1 1 := C 4 12 0x100241019155 0x4210 11 1 1 1 [0xe2adefcd3e0bdb8e38e38e38293043,0x141e1291337848ee09e38e382b85b8,0xbc5276e381d470a4c5254289045349,0x34d441178e09e161411450699a6c81,0x1be0ee09241341e15] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_383 : R 4 0x108050031155 0x4810 11 1 1 1 := C 4 12 0x108050031155 0x4810 11 1 1 1 [0x3c92c5243e383f1bb1bb6e38e38281,0xbb828f2b8db76f71ca48f60524334b,0xf8e0adf2d77938258db82781c5e03,0x147e0f3d52491f81532d32b898d2cf,0xe38e38bb6e07e07e03] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_384 : R 4 0x300140091155 0x6010 11 1 1 1 := C 4 12 0x300140091155 0x6010 11 1 1 1 [0x98b0dc38abb0bf81f8e3838ae30077,0xe1628d073d8ed33af80cb0cae38072,0x5b60781caaf8db81e63abaf0d0a378,0xbb6934c0534d14ee0ee165a71c9e31,0x2412413890490ca04b241e1b2490c5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_385 : R 4 0x8101040211155 0xc010 11 1 1 1 := C 4 12 0x8101040211155 0xc010 11 1 1 1 [0xc71c6dd4be05e381f81c9e093cb0f6,0x48e15451638ab4a3a6c26e26e03b62,0x9f7c8359639be389f0d32d5665449b,0xdefc05e382f44c92c14cf14ac30e05,0xbea4b7d12e16e1817748e64514f801,0x3b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_386 : R 4 0x40104040411155 0x14010 11 0 1 2 := C 4 12 0x40104040411155 0x14010 11 0 1 2 [0xe386a8e1ac78738728254e128a0c34,0xe4e0a61d918a9a49269a918b9ab6a,0xa1a911460518e142aaa124a289a8d8,0x254e22830b6ea8e15ae38b4f62a618,0x9f5a1c70a48aa186b5b984b7e1cd68,0x48a52e0e252ea924a289a923752612,0x1c51f82c50f8e2062aa986286a4820,0x175cc11c5241e0714bdc12f8e0f2cb,0xca40ce39a9202a0828d70e076071cd,0x618b62d782af8adab5ce4914cea88e,0x6b1501a75df7bb091c68b932ddfdf1,0x80d2c7d692c7e35069e2bc352c1af3,0xbaa4b1920bceadf68acb8e0a90e638,0x72429870adc9245d5cb77ddc724292,0x287e2bbaae07a98bb82c1d5248adef,0xe387f7ba0e2be01733df2e2492e831,0x5d45d45c7451e0b04e3b81cae32e1b,0x735378e0a4f83785efd4b0c32d7e0b,0x3f55052c770d2c54dce0a34dbd334f,0x38f1473c9e22938dc92f52e43b84db,0x837aa2e07e1acaa60a4cb2554d1558,0xe0a2c78073554d1613e0e70d16a818,0x11] (by decide +kernel)
private def n_387 : R 4 0x100040011115 0x4010 12 0 1 1 := S 4 0x100040011115 0x4010 12 0 1 1 6 (by decide) (by decide) [(0x100048113155,0x4090,11,1,1,1),(0x100241019155,0x4210,11,1,1,1),(0x108050031155,0x4810,11,1,1,1),(0x300140091155,0x6010,11,1,1,1),(0x8101040211155,0xc010,11,1,1,1),(0x40104040411155,0x14010,11,0,1,2)] (by decide +kernel) ⟨n_381,n_382,n_383,n_384,n_385,n_386,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_388 : R 4 0x8001000213bd 0x8014 11 1 1 1 := C 4 12 0x8001000213bd 0x8014 11 1 1 1 [0xe06a9a0780786990758ee5d75382ca,0x4ebb85f83f8506e0ee0e65ae34e38,0x41bb8e170417dd538e31c57e01197,0x18e357e0ee0ee171b81814c65c12ce,0xe0edf83cde0e3b7e38e0f1b82ecd41,0xe013b8e0ee1438654f18d18f3573b8,0xe015170545385d75d42f837839750b,0x5cde01cd9378cb865f76eb0bb01c77,0x4d932ba85d204d378e17d7818e2cb,0x50b49ac068f8c786d7d0e3b0ce8438,0xe06532497e0fcb8d8b50b497d32e0b,0xdf8dd737448be0de0fc10e06e382f8,0x1a9bb85d234b1b85c118ee38cb236c,0xe06e064b82d01863b85c1e38d78e35,0x1ac506c9a3b8e32df8c90caccb6072,0x529942c12c141907871a8502ddc9d,0xa54069cb8438412db2b10e104b6c8d,0xe0e875435c1f4384b5aaa4b6cf82d0,0xa788f8e14db2b122ec2f8435e35e0b,0x121b8e35e38536cb8e061b8929] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_389 : R 4 0x8001000211bf 0x8014 11 1 1 1 := C 4 12 0x8001000211bf 0x8014 11 1 1 1 [0xe09e0976e617c575381b5e38e092ca,0xc94df8e17a34e38d06e373b11b8b86,0x4f2e17e09e0b197689d572ceb8ee2b,0xe0e3b7e27546e0be0d4f834b1b568b,0xe13e0d2f82d72ce4383f840ee14386,0x2d674b512e0d409e14c1fc0db10b0e,0x24e18b399e1ddcf7f72d0e0d592752,0x18e897b2cd1dd7538e2f82c93b5e38,0x409534e38c8948d2c6cb8186492406,0x2d834be352ce40650de0bc92e232e1,0x61a3ce3e92cd74b4902f848648b492,0xe0ed494acc8b392e0950e1924062d8,0x382d7e0924b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_390 : R 4 0x80010022931d 0x8050 11 1 1 1 := C 4 12 0x80010022931d 0x8050 11 1 1 1 [0x5dd8ed75b472d71c728d1b828e2c5,0x385c11f8e0a38e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_391 : R 4 0x8001080a191d 0x8110 11 1 0 2 := C 4 12 0x8001080a191d 0x8110 11 1 0 2 [0x27515424e18e1c9178dc515a14e241,0x1d91861c9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_392 : R 4 0x80030082311d 0x8410 11 1 1 1 := C 4 12 0x80030082311d 0x8410 11 1 1 1 [0x2b8e3863840a5152b8e14e38e01185,0x4904ee0e28a650e38650e38678e19,0x28a38b2c72c124f2c60472692c6e1d,0x9187189] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_393 : R 4 0x80110202511d 0x8810 11 2 0 1 := C 4 12 0x80110202511d 0x8810 11 2 0 1 [0xd781b5d577f8b25c776965123d0045,0xe38778778e3849050f297d6ad72e36,0x42cd5e4012d2e09410610046e1d2b8,0x690e150461c73f83d224be07690d6d,0xe101891b527524b18b5c604a510e0a,0xd8a6b82972468c6263189c695c134a,0x4122811e75d0401b535cb2c12f2db6,0x38c72] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_394 : R 4 0x80810802911d 0x9010 11 1 0 2 := C 4 12 0x80810802911d 0x9010 11 1 0 2 [0x68e1d0e0a5c135034140d3b8e38185,0xdd224e1b8d41381e38b5d041389e0b,0x1a68ed8e64e28b4d0509] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_395 : R 4 0x84012003111d 0xa010 11 2 0 1 := C 4 12 0x84012003111d 0xa010 11 2 0 1 [0x2f85da14a68124ed47b4be38e01146,0x3f8066914e35e0bb1c6b8638e01257,0x29725528a5ce16449290f054e05512,0xc05e0538de36e125a4a2c3b8345141,0x1714b70a292d4b2f52da175e1a06c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_396 : R 4 0x88009000a111d 0x18010 11 1 0 2 := C 4 12 0x88009000a111d 0x18010 11 1 0 2 [0x295386d6dc77046d52b8ab8a04ec85,0xd412461cd047186e34c81275181386,0xd491c91c1d49241] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_397 : R 4 0x4080210012111d 0x28010 11 2 0 1 := C 4 12 0x4080210012111d 0x28010 11 2 0 1 [0x24725a98ad4d4cd27538a28e3c9141,0x8a4497ac5246d4e285e17e0a155146,0x152e106466a23b2666a0eab8acee19,0xdc6e38d453781c51781f83491f8146,0x2c52f814a2451b84c9246e09b4f1a4,0x9ca3b88ce557c05345d772ac378d37,0xe28] (by decide +kernel)
private def n_398 : R 4 0x800100021115 0x8010 12 1 0 1 := S 4 0x800100021115 0x8010 12 1 0 1 3 (by decide) (by decide) [(0x8001000213bd,0x8014,11,1,1,1),(0x8001000211bf,0x8014,11,1,1,1),(0x80010022931d,0x8050,11,1,1,1),(0x8001080a191d,0x8110,11,1,0,2),(0x80030082311d,0x8410,11,1,1,1),(0x80110202511d,0x8810,11,2,0,1),(0x80810802911d,0x9010,11,1,0,2),(0x84012003111d,0xa010,11,2,0,1),(0x88009000a111d,0x18010,11,1,0,2),(0x4080210012111d,0x28010,11,2,0,1)] (by decide +kernel) ⟨n_388,n_389,n_390,n_391,n_392,n_393,n_394,n_395,n_396,n_397,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_399 : R 4 0x7c000400041115 0x10012 11 1 0 2 := C 4 12 0x7c000400041115 0x10012 11 1 0 2 [0x49049a41a470c9e0670b277043170,0xe060470f8e1c243e03a641c6c6fbcb,0xc99cd998e0b1cb1f80491e02c92c9,0xaf8c5071c5b72de790bec607e0de07,0xa241a661662f9a6bab8141860e0703,0x62ee246184147ac71c8261a0ba6e24,0xc4eb77e0eace6b1b18a38b8e18ae2f,0xe3829438e286e3762f39ae1669a14e,0xe3844319861c38e29a6a872ee0d198,0x3b8e38b8e79e6ae29659a38661860e,0xe1cb43e2de07e3838904f3b83ea246,0xe38a83e0e38e241e056d8247b8e24f,0x1a47140f7905064e090ec59c728e25,0x186a9839851e714aaa2b8196937905,0xbb1e38e07e06e2fe31b78e381ecb77,0xe03360346ae8c4781eb03e07e2a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_400 : R 4 0x16480400041115 0x10018 11 1 0 2 := C 4 12 0x16480400041115 0x10018 11 1 0 2 [0xe098dcce1bf80efbedcefe1682cd76,0x73028a61cc2ce37cf81ed8339839f8,0xccae0ecf09b0e35a867069b0cdcc26,0x2aa76fd4706dcf0835cf81f3c0d175,0x2dd6ddeccde] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_401 : R 4 0x14842400041115 0x10030 11 1 0 2 := C 4 12 0x14842400041115 0x10030 11 1 0 2 [0xdf7bace10a0eb241b892be37e37c70,0x606db6b06c7379e29a9b60750f5a6b,0x386] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_402 : R 4 0x14204480041115 0x10090 11 1 0 2 := C 4 12 0x14204480041115 0x10090 11 1 0 2 [0x1c90ef04ba86d780ee1aa7b8b86c36,0x6ae7b3c14177143ceccc3cf3e2c049,0x9ca2a89ebbb81490f560a386616386,0xa20d681a4b87183c33e2a078b01273,0xe2836c28719cc202aec06baadc33f0,0xbf82784c14c11ec047] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_403 : R 4 0x14101410041115 0x10110 11 0 0 3 := C 4 12 0x14101410041115 0x10110 11 0 0 3 [0x39e2b89a6a9edb6e166b698e5a6786,0x58e2b698e58e68ae09e371de58a79e,0x5aaba6ab669a59a69638ab8aba658e,0x1c1e01396] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_404 : R 4 0x14040500441115 0x10410 11 0 1 2 := C 4 12 0x14040500441115 0x10410 11 0 1 2 [0x61c61ca0a1a62aee06ace1b7931b36,0x3ae386af8de4414d70bd8d58c6452e,0x71c189e050f3b3071498e286506b30,0xcce19e1a7a3892c9f0d75c2c99a60e,0x38d15e34a18a0c128a39028a19e527,0xcc914ab69b30df3e05df72b815e283,0x1864c52cb2453890472b81b3170] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_405 : R 4 0x140204400c1115 0x10810 11 1 0 2 := C 4 12 0x140204400c1115 0x10810 11 1 0 2 [0xe0a145c4904de353b82471781d6286,0xdc358a38edc928735aa0dd4ee07e38,0x7cd078e10dc5478dd4db814a2c70ee,0x341e0ac202a0d76cf0b38e0a341dcd,0xc78258c2edf08e3ab7d76585378809,0x1c1e38be7e37] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_406 : R 4 0x14010410051115 0x11010 11 0 0 3 := C 4 12 0x14010410051115 0x11010 11 0 0 3 [0x2c3178e11341e381781f837834a077,0x5e2b8c70d8a28ea9a28644319334f,0x1b8d76cc68cf453e3829a28a67318b,0x1591dd44e1f8931d8e286e0e2874d3,0xf8671251364ccdc4d359378cc3c4f,0x7c47e1b28aab6e05375d7883854d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_407 : R 4 0x14008404043115 0x12010 11 1 0 2 := C 4 12 0x14008404043115 0x12010 11 1 0 2 [0xe38e2ee300f604918524a2561831f5,0x5410ce2f8e06df0c49e07b36a60806,0xe20e0538f183bb6e1481bdb0cf81f6,0x1831f80f7e37cecc24b36decdb8e0b,0x6202f7b73dace383d73815ecddf981,0xb3c6e061412491460db3868063b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_408 : R 4 0x14004401041515 0x14010 11 0 1 2 := C 4 12 0x14004401041515 0x14010 11 0 1 2 [0x728e1e938a8e514737aeb7acaf1d76,0x5a0c6fdeca77bdeb2cc5cbaa91c3a4,0xbae1b8538520e2adec9ebaa79ef905,0xd59c377a81a0e385a0586cf87ace06,0x183cee0e8b7806ea753c73cf0f01ab,0xd54735bab147245dc60eb147245ac7,0xdebbf5bf7e27bf5171727bf5877043,0xcf0c77b37b9451c39e794c31d69e28,0x735bdca30b30b05c03cc9c71b31b27,0x514e30a3879a39e5385b8b29dce1b8,0x3b0c281eedc51c3d78e30aacb03877,0x3b8e384117773b03b0a0e6f3c2cc2c,0x241e091b1af1730b30ab3c771c3e24,0x1e890665caeb1c524718d17818934d,0x91cd14b58524114d04d078141] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_409 : R 4 0x14002400441195 0x18010 11 1 0 2 := C 4 12 0x14002400441195 0x18010 11 1 0 2 [0xc36b2ecce043e06e0116ec2cc33c77,0x4304924b0c61469090eee26db0e31,0xc92413c524504318b04324b0f80cd,0x41146e019c60452536850781430c1,0x24] (by decide +kernel)
private def n_410 : R 4 0x4000400041115 0x10010 12 0 0 2 := S 4 0x4000400041115 0x10010 12 0 0 2 52 (by decide) (by decide) [(0x7c000400041115,0x10012,11,1,0,2),(0x16480400041115,0x10018,11,1,0,2),(0x14842400041115,0x10030,11,1,0,2),(0x14204480041115,0x10090,11,1,0,2),(0x14101410041115,0x10110,11,0,0,3),(0x14040500441115,0x10410,11,0,1,2),(0x140204400c1115,0x10810,11,1,0,2),(0x14010410051115,0x11010,11,0,0,3),(0x14008404043115,0x12010,11,1,0,2),(0x14004401041515,0x14010,11,0,1,2),(0x14002400441195,0x18010,11,1,0,2)] (by decide +kernel) ⟨n_399,n_400,n_401,n_402,n_403,n_404,n_405,n_406,n_407,n_408,n_409,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_411 : R 4 0x200010000811bf 0x20014 11 1 1 1 := C 4 12 0x200010000811bf 0x20014 11 1 1 1 [0x346e38e19e0de0680d9f3e06e0b289,0xcda1b8758e067523b87d0e0b3b8538,0xe3818d45234b48be151b848b2951b8,0x34ae38e0ee113c6e12e0bb6bd0ae38,0x2e041177854a40ee33e2bdb8e11578,0x290e0e3d0e0a2f8e38e06e34838412,0xb78a36bb8e34e2edf8c38e10ab8c0e,0x1b6e32e06e3886dcf8b6dc78e34e38,0x7c650be0d29854de2fc34e38e0a1b8,0x2f82cde0ae388112cd2ca51468de36,0xdd12b82ca37639f48d38b48e18648e,0xe0ae0645fa913d23b855b75d75dbcb,0xe1228ae38a8f1b618ae38b52cab40e,0xe25e38e38578e102b86617ea41548a,0x3848b2cf2b8e16] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_412 : R 4 0x20001000091957 0x20030 11 2 0 1 := C 4 12 0x20001000091957 0x20030 11 2 0 1 [0x3b8e11e38e38db8e0ae38691e0e343,0xe1d14de3880528a1c53b8e38e383f8,0x149e14745e0a451678e38e381cde38,0x507e05e38e0e35e4b838d674e381f8,0x14a278e0e2781c947815234ed8e347,0x2873541cf287e0a1c574537774575d,0xe11147d96ca8d8a38e2851c94b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_413 : R 4 0x200010020a1317 0x20110 11 1 0 2 := C 4 12 0x200010020a1317 0x20110 11 1 0 2 [0x14ae380f80ce2c50c3e05147e380c6,0x50ddf84050c341a1c538e50528728b,0xf] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_414 : R 4 0x20001080281917 0x20410 11 1 1 1 := C 4 12 0x20001080281917 0x20410 11 1 1 1 [0xd0ee384783b748645135049218e283,0x1b8378e2bdadaf444f61dd38378e38,0x49862daf8b74e38759e0ee38e19e11,0x185e0fddb3783c627877863863871c,0xdc72471c7146489247e0e25d354278,0x1ef1c5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_415 : R 4 0x20003002083117 0x21010 11 1 0 2 := C 4 12 0x20003002083117 0x21010 11 1 0 2 [0x2780c94051492f8e38dc9247e38146,0x26edebd092f8178e38e37e091782f8,0x2b2c8adec24b0c9acbb71a4f25c72f,0x926c3cf529e0b2b7e072c7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_416 : R 4 0x20011008085117 0x22010 11 2 0 1 := C 4 12 0x20011008085117 0x22010 11 2 0 1 [0x4063c6343e33db3e07273e380f3d37,0xb36d320f81e5143706e20b6eaeccf6,0xa83771a78c6ee31ce9778cad0f8246,0x26a5b2754814e09e034073cd1b82c3,0x3d0345e0b1782d0343e1ab34d31e0d,0xe2ecb8350738346e38a6e8b6346e07,0xc314d18340d146cdd1860c52439f8,0xd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_417 : R 4 0x20081020089117 0x24010 11 1 1 1 := C 4 12 0x20081020089117 0x24010 11 1 1 1 [0x343de6b660d5e09e03195e151490ca,0x65b409255373547cf76cb54bcdbe0b,0x14d1acdb849443869a978e1a686e06,0xe040339054e0cee0318d18714b347,0xf81b4dc9e2dcf8e11dd018e0cd0f7,0x425c50391596592183d83bf61b62d2,0x712490e0d856e1642148d354452452,0xd0b6386101f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_418 : R 4 0x20401080091117 0x28010 11 2 0 1 := C 4 12 0x20401080091117 0x28010 11 2 0 1 [0xdf8378c51df8386aad898a12c34283,0xbf8d38c4de0b67448ee1175d3b8d19,0x2d12ce1b82db6e5a122f094b2dad38,0x28d1c59e7e0b64d2d6e382f850de12,0xe1bbe8df8777b3414a38e3784872ca,0x2c91e56f8738578386bcfe31dcd4b1,0x3492dc49cdf41cb89cd38e166b2506,0xe38189e14b6f16dda2bf426f471177,0x372a1b78e2c634] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_419 : R 4 0x220012000a1117 0x30010 11 1 0 2 := C 4 12 0x220012000a1117 0x30010 11 1 0 2 [0x1d2592294cb252f3f648a76ac8e0c6,0x38a1cf2f4d0b2f02cf29a48e0cd24d,0x258245e05cc3289173e3348760a405,0xd90343176e1a4b81c3e05433e120dd,0x4121df4b4403c92343e10692cb2def,0x34d410578d0baeb8ecbb30d4d058a2,0xc338e48a7f78ceaf3da3d852f6d94,0x7d03352e0a0ebbd665dcf868ebb3] (by decide +kernel)
private def n_420 : R 4 0x20001000081115 0x20010 12 1 0 1 := S 4 0x20001000081115 0x20010 12 1 0 1 1 (by decide) (by decide) [(0x200010000811bf,0x20014,11,1,1,1),(0x20001000091957,0x20030,11,2,0,1),(0x200010020a1317,0x20110,11,1,0,2),(0x20001080281917,0x20410,11,1,1,1),(0x20003002083117,0x21010,11,1,0,2),(0x20011008085117,0x22010,11,2,0,1),(0x20081020089117,0x24010,11,1,1,1),(0x20401080091117,0x28010,11,2,0,1),(0x220012000a1117,0x30010,11,1,0,2)] (by decide +kernel) ⟨n_411,n_412,n_413,n_414,n_415,n_416,n_417,n_418,n_419,trivial⟩
private def n_421 : R 4 0x1111 0x10 13 0 0 1 := S 4 0x1111 0x10 13 0 0 1 2 (by decide) (by decide) [(0x811315,0x90,12,1,0,1),(0x4041515,0x110,12,0,0,2),(0x20101915,0x210,12,1,0,1),(0x801003115,0x810,12,1,0,1),(0x4004005115,0x1010,12,0,0,2),(0x20010009115,0x2010,12,1,0,1),(0x100040011115,0x4010,12,0,1,1),(0x800100021115,0x8010,12,1,0,1),(0x4000400041115,0x10010,12,0,0,2),(0x20001000081115,0x20010,12,1,0,1)] (by decide +kernel) ⟨n_336,n_346,n_347,n_357,n_369,n_380,n_387,n_398,n_410,n_420,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_422 : R 5 0xaebf 0x26 11 2 1 0 := C 5 12 0xaebf 0x26 11 2 1 0 [0xe2ce38e0ce38e38e08e38e38e38206,0xc38d38e16df6538e0ee38e38e38238,0xe385383b8e38e38238e30e38c73c38,0xe38e3630ee38e11cb8e38e08e11e10,0xe16638c8ec12e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_423 : R 5 0x22a63f 0x32 11 2 0 1 := C 5 12 0x22a63f 0x32 11 2 0 1 [0x1f8e38e07e0ee1a38be382f82ce206,0xe381cb30823830e4f833820be38e38,0x2cee0730b3b8e0b3082f8e10e38238,0xe1a2c82c8308cd8388e0b76dcf6387,0xe1f25c73b8238e38e0b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_424 : R 5 0x4081863f 0xa2 11 3 0 0 := C 5 12 0x4081863f 0xa2 11 3 0 0 [0x1c838d54b4b6e0c853e0de38e381c6,0xc1848c3a0c88e0cc0c576e1bdf8e38,0x4aa4a04a03203a0e12] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_425 : R 5 0x20202863f 0x122 11 2 0 1 := C 5 12 0x20202863f 0x122 11 2 0 1 [0xd771e39781d3e1a30de063b85cd20b,0x1f8388af84c77f84f56dde1034d8f8,0x43818e22f4f8e2fbb4347e07d0ddcd,0x6eb35f6eb7f838c4d4190] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_426 : R 5 0x100804863f 0x222 11 3 0 0 := C 5 12 0x100804863f 0x222 11 3 0 0 [0x1f72d4e1844be382f8438e38e07206,0xe2cc77e0d438cc7e3830ee385758f8,0x62cd366b840835670e338e1da6b233,0x78778e3a0e381cd720e3220c348b2c,0xd2d869cab2c1821e347cb87b8e0d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_427 : R 5 0x802008863f 0x422 11 2 1 0 := C 5 12 0x802008863f 0x422 11 2 1 0 [0xe112d1321357221dcde0d478e112c7,0xdf560856365fbf22efdcbe352cde11,0x68d5861e06df8bf8cebacd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_428 : R 5 0x4008010863f 0x822 11 3 0 0 := C 5 12 0x4008010863f 0x822 11 3 0 0 [0xe082db4f8333ddd751dd1e12cb72c7,0x2c6361d4bdd1e0ec578c8e0c377311,0xc887384cd238410e081b7bd3ccbbc8,0x47837823831b755e318cd2ceccb41c,0x3820e18d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_429 : R 5 0x20020020863f 0x1022 11 2 0 1 := C 5 12 0x20020020863f 0x1022 11 2 0 1 [0xcd3e1e333df8e38d8be387f7e38187,0x18d47818b31fcf8306c57df32e34f3,0x4b34f8e38db7e38e24e18a86cf8478,0x6db775e383462f819322e1b1c38db8,0xbd145b451773cd144d45174dbf87d3,0x35] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_430 : R 5 0x100080040863f 0x2022 11 3 0 0 := C 5 12 0x100080040863f 0x2022 11 3 0 0 [0xd4bd21b4ddf8e382f8c74e082f4dc7,0xe20d8ce0c1b7365e158659cbd38d2d,0xe11e3830be06e2adb4e2dd36ab6a8c,0xaf8e0c2f8d4bd0d7533756f26f8d33,0x45b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_431 : R 5 0x800200080863f 0x4022 11 2 1 0 := C 5 12 0x800200080863f 0x4022 11 2 1 0 [0x6d520bb477cccb22f7e38e38e38e06,0xe0bbdb1cba692cd64b771c712cbd53,0x38734744de38495] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_432 : R 5 0x4000800100863f 0x8022 11 3 0 0 := C 5 12 0x4000800100863f 0x8022 11 3 0 0 [0x84be0c5ef238e15e0b3885f82f81c6,0x1d648848ce38495378319e15e3834b,0x338e3820be08e0cbb0538238438e0c,0x7b8e12d7878b2331cce38cadccb40e,0xe072f8238207e0c3b8bf8e38548e12,0x38412e101ded0d] (by decide +kernel)
private def n_433 : R 5 0x843f 0x22 12 2 0 0 := S 5 0x843f 0x22 12 2 0 0 9 (by decide) (by decide) [(0xaebf,0x26,11,2,1,0),(0x22a63f,0x32,11,2,0,1),(0x4081863f,0xa2,11,3,0,0),(0x20202863f,0x122,11,2,0,1),(0x100804863f,0x222,11,3,0,0),(0x802008863f,0x422,11,2,1,0),(0x4008010863f,0x822,11,3,0,0),(0x20020020863f,0x1022,11,2,0,1),(0x100080040863f,0x2022,11,3,0,0),(0x800200080863f,0x4022,11,2,1,0),(0x4000800100863f,0x8022,11,3,0,0)] (by decide +kernel) ⟨n_422,n_423,n_424,n_425,n_426,n_427,n_428,n_429,n_430,n_431,n_432,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_434 : R 5 0x2049e79 0xa8 11 3 0 0 := C 5 12 0x2049e79 0xa8 11 3 0 0 [0x724990e371c2378e14238e38238081,0xccddf8dc723845a41c6909f8777e07,0x54d1d7355cdb3575dbcc7213e2144d,0xe08e380b8467] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_435 : R 5 0x8040b679 0x228 11 3 0 0 := C 5 12 0x8040b679 0x228 11 3 0 0 [0x54bcf3d2ddf809bdc7e082f82f71c1,0xe38097e085d71d32334ce4371d3dcb,0x21391e1d1f0d3820be085cbe18e0b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_436 : R 5 0x40100d679 0x428 11 2 1 0 := C 5 12 0x40100d679 0x428 11 2 1 0 [0x6b8050ab835a71e41a9b5d70e16202,0x4b1d040b0486945076912dc2c8ca4,0xe0704b71448b048d9049a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_437 : R 5 0x10010019679 0x1028 11 2 0 1 := C 5 12 0x10010019679 0x1028 11 2 0 1 [0xe114f8497447238e02e38e18382201,0xe1be370878381f80b848e1f835360e,0x4c86b290e4f81c2df83554880b2d73,0x382d1e382cd238e112cd1da2131ce] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_438 : R 5 0x80040029679 0x2028 11 3 0 0 := C 5 12 0x80040029679 0x2028 11 3 0 0 [0x4c71ed358a8b1d3e38e07e38493042,0x5c74d23b84f8e38e08078e164f3e38,0x3930501cdd556b8e36e1538754d1f8,0x487522f8e0b1c8e0b4cedc7747659,0x431cf8e21bf6e072f3772d53e385b8,0xc33e2dcc8d011cec1639aa4b1c8db0,0x2c12d272d623ce0716aa2d88ddd9a1,0xe1c34e047074cf62d2d9a6b8e07396,0xb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_439 : R 5 0x400100049679 0x4028 11 2 1 0 := C 5 12 0x400100049679 0x4028 11 2 1 0 [0x407341e132c758b3514074074cd048,0x894c2f507d82e0dbf6e0d1f84501f8,0x2ce1f80781cbe1104704e3a4a9008b,0x39138be1858d6100b83871cddf8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_440 : R 5 0x2000400089679 0x8028 11 3 0 0 := C 5 12 0x2000400089679 0x8028 11 3 0 0 [0x1c284d94d36b3654780b7e3544d1c1,0x2384021f8391dc8e0720b851e07e38,0x2f3e38dd72cd238d421cb84d216e10,0x34d2cd7c2] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_441 : R 5 0x10001000109679 0x10028 11 2 0 1 := C 5 12 0x10001000109679 0x10028 11 2 0 1 [0x5659221669005d201e115882c81c2,0x388838e113963a0c36052c36dcd1f8,0xc30890d88073e0b2122d69cb047588,0x1cb2cd1c1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_442 : R 5 0x80004000209679 0x20028 11 3 0 0 := C 5 12 0x80004000209679 0x20028 11 3 0 0 [0xe01e3388b70b0873424cd1f8407048,0x378e38042e35bddbd31cde114f8347,0xe07d0b2ce48e60b08e076394487e1c,0xe0b0b81c238d1c77cd3822c70782cd,0x1d01f4d75c0e0931ce4530472c7397,0x385c12f85382dc] (by decide +kernel)
private def n_443 : R 5 0x9669 0x28 12 2 0 0 := S 5 0x9669 0x28 12 2 0 0 4 (by decide) (by decide) [(0x2049e79,0xa8,11,3,0,0),(0x8040b679,0x228,11,3,0,0),(0x40100d679,0x428,11,2,1,0),(0x10010019679,0x1028,11,2,0,1),(0x80040029679,0x2028,11,3,0,0),(0x400100049679,0x4028,11,2,1,0),(0x2000400089679,0x8028,11,3,0,0),(0x10001000109679,0x10028,11,2,0,1),(0x80004000209679,0x20028,11,3,0,0)] (by decide +kernel) ⟨n_434,n_435,n_436,n_437,n_438,n_439,n_440,n_441,n_442,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_444 : R 5 0x8088c29 0x120 12 1 0 1 := C 5 13 0x8088c29 0x120 12 1 0 1 [0xe0c07807813348d5f8138e3804e087,0x711e38401e0e5e7757d52656c91112,0x4784b84b8e1134e078e15378138e04,0x578e38338cced76135cd448ce15337,0x1383b58eda78d785f83b8e19375072,0x104db4d2ce38315d37101e1ce0dd55,0x67734137774d04d07725660c138737,0x197238e14e104823597d9752402de1,0x460b8101df7e043787c21b7048181,0x34c04964d05534d549304e3618e549,0x246e38081388306bdf1b8aebd2f361,0xe09cafb4dc35df8a34e06215277244,0xce8777206ddfdc944ddc9078e3344e,0x25956dd4d3781b8dc904919cdf545f,0xc7896d24485585130e0a1755241746,0x21838ce35e0943838664d24245c34d,0xe08278] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_445 : R 5 0x40209429 0x220 12 2 0 0 := C 5 13 0x40209429 0x220 12 2 0 0 [0xe3834be38e07e1c38be13e0be01244,0xc76378078e16dc749f4380782d11f8,0x3872d22d34cde07e3804e2f8e014c1,0xe0e3563412f89367e46f52c7e25df8,0xd4d38d1cbe38e012c138b35adcbe01,0xb80473781f8bcb438ab8b73e33ced,0xe380b8dd7b56d8dbe5cf8636ab4e38,0x182377049dc1188e08e060b8c7858e,0xe1218b08d18d24623718934905bddc,0x710a385b804824668d712e0b211348,0xe011cd3781f8dc14860925d048be16,0x1b82d2e013882781e524638b2c1278,0x2011f8d16e11c76b061cb1812c6607,0x3462c91f81cd181086592e342ce212,0x2070781c12c704d898188e38e101f8,0x3ad0622d02dad88e0dd36356a01238,0x1dc1820476070461c60545b4074d14,0x2c9e371c70b88772c62c908b20b710,0x37820934d506e38e3708b378e11087,0x9c378c6c096bf1bef46c892d86749,0x9ca16c12e330a24b0892c11341c0e,0x8247e01092208] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_446 : R 5 0x20080a429 0x420 12 1 1 0 := C 5 13 0x20080a429 0x420 12 1 1 0 [0xe12e38e06d8609668e2f8e3840b101,0x18ce102c209a1872c7e0e302ba7dda,0x31608b2422072f840e2c60862cb2f7,0x46340c09013854c478551e38e02e0c,0x40b3062d5c76308e372cb1ee4c2751,0x4f4e0c0b8b58e2d5951372470912c7,0xdc7d1ddd40b71f830b30c599442a82,0x590e376f8095e13e0be131094c660c,0x1c610b191e380844dd2f71cba77315,0x2c931010b1f87c72f81cb338e38242,0x1c9e07478e0788745174b191e07e09,0xa47e0825d1cb1b5d8624b10c2f8e04,0xe04e046d6c7340bcf41c625f778555,0x944b186] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_447 : R 5 0x100200c429 0x820 12 2 0 0 := C 5 13 0x100200c429 0x820 12 2 0 0 [0x701344e154b845235536637858c087,0x7f8e0de0b404e0de1271ce12052701,0x5932f84784cd07850433854b878438,0x613484e015f559630404b4b8341138,0xd55a5b6d1baa078c74d9dcf507858c,0x3560665b4638318b04e1e374b34cef,0x1b8048e101b86861061384c40480b0,0xe38e0662ce1ad4111a586130606104,0x191e11dcc191e381b72f8201181208,0x209e06e0644925218c76d75bdd1706,0x35830d2d324d0540b749c488e33df8,0x108106044e103117371b81152412c4,0x70154c1892c120435536843704944d,0x51e0424170808c4f8e0910db77341,0x18430d04937845f351af8cc92cddc9,0x2028784cd2410752c12c44dd201378,0x235e0b18994908b4cbc78c6d344753,0x332c84f5202] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_448 : R 5 0x40020018429 0x2020 12 2 0 0 := C 5 13 0x40020018429 0x2020 12 2 0 0 [0x978e38587a752f8494db86381c1242,0x1f858de381cbe0be12347ac74f8078,0xe38541338e38e38338e35df82f8e38,0x1cb50de1c2ce61161ec36e380781f8,0x78e38338e072f8e36e019d139c70b,0xe29c916771cbdb7db2d372f72c7e38,0xe0c31448be38e382f8e011cce36d51,0x2441c11b404ba4180b46fcc12f8315,0x3441c72cc30c336784278dc71c4e07,0x4db51dc1b2f60145560145c10734b,0xe07e351c918e3b820110910be09044,0x188062d8e4b81f7e0bd78e0618804d,0xe094441c418b05218ee072c74b8b92,0x13832f5572f8cf525b447446c0cdcc,0x338e3205120c2cbe38e111cc18c2c6,0xe1680cd55cb337830b5d79f5e1c04b,0x2c124b10cc8b638b77e382d6e14584,0x2e7cf521c1c6506194130e32246187,0x569cb32c1c55cb32f25043b82e1057,0xe0bcb618e1011c910634d85750d569,0x69638610b24e106247549d4be041c1,0x186201047247c38d0e3011b0db4d9a,0x6c1078dcd184c112f83073881892db,0x44124d1c120106668704831556186f,0xe072c12f32d92f8df7ded189e0638e,0xdb8df3d0804831250871230bd37e06,0x33a7872baedd33deb1c1cf7606270] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_449 : R 5 0x200080028429 0x4020 12 1 1 0 := C 5 13 0x200080028429 0x4020 12 1 1 0 [0xe132f82f8078e16547df81f8e01242,0x2f8e011cd34134ddc7e0d6d7d412f8,0x55049004be15dcb570cc754ce383b7,0xdc41f5c3504ba4ddf84b72c7e32352,0x44e2fe1618cbf5cc1e3818c1a54c1,0x30420b34b20718b04624d04c18b044,0x2411f72012f72c4307204d8e1011c8,0x618f5a63a695f30575cd941117cf7,0x6f538e181377106108e38c78338052,0x1c86c81b8e385b8184e041c76ce208,0x20e2c968d04d075df5384e0e0782c6,0xe04e3384c5cb25348e2443b624ee01,0x341e3206cd81e042c62e104b1842f7,0x1c42491072d01c8044378db7e0110d,0x1012c61db201e07341249535049d84,0x12b9b5078e04373d13d01e0e138329,0xd8ee07dc813880920c2381012c7069,0x2d5cf7e15dcd1011cb130c35d81316,0xcc6e071f8709184112e0418c247184,0x15490207e31] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_450 : R 5 0x1000200048429 0x8020 12 2 0 0 := C 5 13 0x1000200048429 0x8020 12 2 0 0 [0xbcbe102f8437e152dd538e15dc9081,0x2c8137e0b333dc8106e0cdf6338569,0x1b819f47731a304209e3810ce3738b,0xce7d781c22cc1898cbdcc246dc8190,0x84e10e0cdb83b868d1aa184cc8e38,0x6f6e0610d3072205cce1b34830621b,0xe0edb77b8b731b86f80b7cdd1f8138,0xd87dc7e0211610c3530954f713820e,0xddb442df4138e04cf7a843029f39f7,0x46c81a902d8927725860c25830e309,0xe341023b8b38102e38e38dcb458628,0x3b8e08138218204e02e3808638dc84,0x37764b1c6090e385841d9e08434d1b,0x24be04e0b10224630660c249cc7dd9,0xe0c24b0b8338db8e3831108755110b,0xcb2b8420c1b83771f8df827825068c,0x218127358436191e36306455244232,0x21144b2c810668c10b31a304e11d89,0xd0d204e381381d8106e383279e7cf6,0xdb6638096e18e383a2e36790084246,0xb3879ee2c358e0ee110b832dd02e0d,0x34dc78578e1bb1b659655cf8e38c71,0x838906102451b5540b0b661009d2cd,0x675199e0cb761902041b8e1d338306,0x347e2dcf8e3374b1c4e2bc6d2087f8,0x13808dd4b2f8106207ccb1b8e0be02,0x182307] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_451 : R 5 0x8000800088429 0x10020 12 1 0 1 := C 5 13 0x8000800088429 0x10020 12 1 0 1 [0xdc612063810418d2f75b4e0b4021c1,0x8b346e022dcdafbf4582e041b808b,0x1c8357dce1175777cd9d75df1b8e37,0x20c27538cd4e5cd118131e04e0c342,0xdcd1095c9184bc8e38091d3518244d,0xe1725dd48df8db724d09d244471d2b,0xa69378a78e38bcb2cb478e040b71ab,0x2d111508dd9410ee152cb4423557c4,0xe09407e022ceadfe0e49a08de15d78,0x378e2add16902f855f48d389e0b5b4,0x108102108247d75af170ba69a712c9,0x202dc420845c34bd77274e1b587082,0x738411c4e5515c21c740d1ce9f8089,0x5d711f2e9618312338637138e10e04,0x82e062d17cb2c92dfe38198277ad0,0x1f718655c242e09bf510bdc6af5af5,0x54bc74bc2d52e1549a095e37ddf344,0x108102e2145fd3843130ddb8315097,0xe0234d34b2089f4ba7188e34c84206,0xe3830d1c4df624de0dc7620d131df7,0x1f6084c56302e0d182e02347bf0db8,0xdb2089e07244248342bc7d09e17102,0x5c72603271e249be0c1c60b5d75271,0x2472f83b8caa49c20936b651bd148d,0x6e07] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_452 : R 5 0x40002000108429 0x20020 12 2 0 0 := C 5 13 0x40002000108429 0x20020 12 2 0 0 [0x275d57e07e38bd3e38d6be381c12c4,0x278241d755755f8e07e09e164f8c5d,0xd49e0184c44974de09e07e071d330d,0x76de38e3838de381f8df7278378c71,0x3b8338e383893383b8dd1389e07771,0x33847834ce1034ee123294f8e0724d,0x782473b24c73387ee4f7e38e10af5,0x1c124d050347e224011cd434cafdcd,0xdcbe02e06e02e37241e0734ce11e0e,0x8d482d4e5cd086e38357e132f82f7,0xdcd65d447e38e02197e38353189d47,0x18d1c74cbe38613e38dd3d38089187,0xe12249e2c2f4af7195278ccb1c22c2,0xe01e15a5d47274de3835d573dc9607,0x60630d1873081c20865784d554dcd3,0x2773021c82c130808d308dc71f81c6,0x8808b54b1d32cc1c2dede0b1b808b,0x95dc618c04bd2edcc31554b4c72f7,0x8c088248089181d5530cdcb0822c8,0x38837730d74d617dd31da18730e1cb,0x24c0860783b84c74dd3822d3dc2388,0x1902d32f8dc21c9e024d7378dc6308,0x2c1237dcb182e0d202d7454b4cbdcd,0x4804e2382012c8191e3724c20704c,0xdf7e0d33808120c31cd4b611e0be0d,0x374a501f86461c234130108108dd2d,0x10047d101861c2046] (by decide +kernel)
private def n_453 : R 5 0x8421 0x20 13 1 0 0 := S 5 0x8421 0x20 13 1 0 0 3 (by decide) (by decide) [(0x843f,0x22,12,2,0,0),(0x9669,0x28,12,2,0,0),(0x8088c29,0x120,12,1,0,1),(0x40209429,0x220,12,2,0,0),(0x20080a429,0x420,12,1,1,0),(0x100200c429,0x820,12,2,0,0),(0x40020018429,0x2020,12,2,0,0),(0x200080028429,0x4020,12,1,1,0),(0x1000200048429,0x8020,12,2,0,0),(0x8000800088429,0x10020,12,1,0,1),(0x40002000108429,0x20020,12,2,0,0)] (by decide +kernel) ⟨n_433,n_443,n_444,n_445,n_446,n_447,n_448,n_449,n_450,n_451,n_452,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_454 : R 6 0x41f41 0x42 12 1 1 0 := C 6 13 0x41f41 0x42 12 1 1 0 [0x3f8534e38778438e04e38e38e04081,0xe38e38138d78478e10daee38c72c38,0xe22e165356b7ca3528e38e2b88fdb8,0x70de384515b2d72d70e38e34de0d73,0xa37532cf8cd686ed72d72c373eecf8,0x41ae175335548f2e35e045b05f0c21,0x3b8a10e32db5e38e38df8e38e38378,0xaf8e10e38ccfb70cb2a38e38bb3c9a,0x5b8e34e38e04e38e38e38df8e38378,0x5473c4e1011514709c4451050835ae,0x1053c459664f1c20f7105a071051c2,0x342e07105df3cd01071050b85b7144,0xc2fd3841ee193451c24d514f1c4c47,0x821c40c40e8638cc31f7d421c20c5,0x34314d0c20c4e03177087e37083107,0xe05dc710f5b46f8d02104083dc30b8,0x1c20cf1c5dc7096347142dc51c35c2,0x3470c20c2db53531c31434c50b85c5,0x1d61071071781050c3e07142ab51cd,0x3831c5e040f83c30c51f8e05583144,0x383c40f81c3e17] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_455 : R 6 0x417c1 0x42 12 1 1 0 := C 6 13 0x417c1 0x42 12 1 1 0 [0xe383c40c2083dcb0c2582e372c4045,0x5c2e0be0b0f80d6dcb0c4e03e11dc4,0xe036b70db45c45adc108ecc20b65cb,0x4417442cb47870b4434ead4be13138,0x4d138e0310de3844b518dd0e03551,0xeed6fbe8e110510c1541e160f7058,0x2d7bcd3b808d0810c40562cb704e04,0x4bd012c2378104e0434204d101042,0x1034ce38b0b8e0b115dc3e38103078,0x78dce0c234be023cee040efdcb083,0x443117110673dc20782f81032cd5b7,0x83cc3c71d73dc4083083df73cf103,0x8110b5f6575e02e044410f834b3cd,0x8b104e22d8b101e11dc4084078102,0x2f844d1013f8dc11021382f807810b,0xe3710304b10b6c404d12f4d704408d,0x5cbcf7e105c32c35c4e1910308ddc4,0xf0833783430cd131376cc4dd0] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_456 : R 6 0x65941 0x48 12 1 1 0 := C 6 13 0x65941 0x48 12 1 1 0 [0xe0de132b8e0de0934d26d773e051c1,0x27855be38e0a349e09378177e38e10,0x733e27e276c9e38e38d6fcde79d4f8,0x36dbcdbf7bdbd78df8e1a3f4e382b8,0x3782853cfe1d62a9b2256e10e3840a,0xe38345e35278e38cc5e13178e0d28f,0xe38e382b814ddcd278278cf824ae38,0x3493cfccf35034a2784382b840d278,0xe142784f7e38549514537e38dc2119,0xe166dc355e0ae02e38bf4e37e385f8,0xb870de10e38e3841d40d2b8578e09,0xdf8e386b87eee14e38778e3855d2b8,0x2b0c1558d92fe2f35034de10e3898a,0xc4a9afcb5e022b8e320b80b8ab0375,0x4f8df8e372b82ac5af810356e0fca8,0xe024cf2a0d8224f0b32b859928de38,0x754e20e38e092b835a40a4f8d78e09,0xc2b9c59ae1cc38e0f25337825764f,0x8f0c35e0a7070c45b86501c4e381c4,0x6d5cc71040e0db82b8283e0a0c71c3,0xbf843864de38e10e38278578e091c5,0x760bf85e8838db8e040b8e38e38378,0x2470c40c91c20840831c3138344e1d,0x744e10e0a0b83d527840ae382b8e38,0xe073421c5104084e0f138e162b3e14,0x6431450f81d31cadb5e091cae3824a,0x8021072b85d50c4178e38df8437850,0x35d3490ca349e3834ae0a08a58a2b8,0xe341cf778e07378e38e09104d78cb8,0xe0f41dbcd0c7e353452b80821c5e03,0x142c87] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_457 : R 6 0x45961 0x48 12 1 1 0 := C 6 13 0x45961 0x48 12 1 1 0 [0xe09e38e09e38e13e38cb84cae101c1,0x2b8e38e133cdce33dce382b8e38e38,0xe38278e35cf83f8e17438e38e0de11,0xe09378c1ce38cb8e0de38278295878,0x42fe0de1028de38e0fe38349e3876f,0xe36e38cf8e38e38df0b5c3cacf8e0f,0x8204da45ee0d438e38e38e0ae38278,0x2825cae04dc310f0b82831e2b1379e,0xd7837840a0b80c4e366172b7e0a0b8,0x83e1b084e3808ae0d54254408f0f8,0x89e11e36e0464d44d107e091f6247,0xe1b1f70821f8a32d58347084e073c2,0x4070890d6409347084d9a3c9d753cf,0x1042473c70840893d58475441f85b7,0x2842870873691c91020c92902871c2,0xc71022841ca6c734ae0d2875440b7,0xc70831c4e0210d1030cd5c2dc9342,0xe38e020c91285872423534c21c3e02,0x28208a0893431f8083e070f80820c7,0xe02c8924a29d0da] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_458 : R 6 0x41965 0x48 12 1 1 0 := C 6 13 0x41965 0x48 12 1 1 0 [0x35e3d6e3858a5a0590538e1adc41c1,0xca28adf5e1a40d0f82b840a126d8a,0xe103b83cf34434edf838d3ce34e3c4,0x1cd28dbdb10fe13378e1b3c3e0a34a,0xe03e20a1539a3b8243e0e438e1e684,0xdd73cd278383e2924334d0f813824d,0x5f80d4e091371193d9511e100f8dcd,0xf8390e0fe10e031381203c3e380f8,0x29b0d5e236dc2833f8e381c43a3278,0x3b7e0e0d51c338727824a0c740f1c9,0x3431f8407e101ca5911d02781c90ca,0x4ca2874381c424f40724f2533d0e09,0xe0725034a7b71c7109d8934a10d287,0x387247dcd2967894205901c91f83c4,0x4c9e0e54d37824ee04347e1b107243,0x107390e0710d4033471070f840464e,0x1cd1f81376d1a750e9344790d8d4c3,0xc754dd4354e1034c32441d1344409,0x24a0eddb7e3810d34a11e584277377,0xe0d2b83443c91383f810d0f30c934a,0x743e16353e0d243e144f5e032441cd,0x6432930c9659e0a109d502b8243743,0x28d58a24d24440a103e38d4438ddc3,0xe0911cd448a2c892b634928324f127,0xe1d0ca347e382b81f80f83d13c3e38,0x3cee0a27838d2b80cf3cd287e0d3c3,0x333432b80c93f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_459 : R 6 0x20449141 0xc0 12 1 1 0 := C 6 13 0x20449141 0xc0 12 1 1 0 [0x2781f7e380b81785f7e02e02e012ca,0x5f7e021f80cee02e05077147dc2e04,0x3ade2dcf8df7517e372c295709ee14,0x5f7044e38e055f75112f8e15e09e38,0x278085e050810c40430c114314b143,0x2f750e151df808914204125a082177,0xdf8177e09e03149e0508b24b08b278,0x2434c3dc25035f7391e38351e09e05,0x54bdc256d5f80f70855372541490cd,0x2cd10de38e070f8e380f8e01e380f8,0x3782cb34360e5d70cb1781f8447084,0x8b8e20e200f85de402e04084e382cb,0xe03dd0384e111f82f81f8dc2e17438,0xe37df8e3610b0cd1152c35f7438790,0xe183970d7de88041788981111d1e0d,0x3754506f7607e1f1cb38260e40d0c4,0x2df2cee38e0e6071cdc382f5d1c638,0x1c74506f838b3b8e05e0be10e0edf7,0x2f8050dd30844382ce543110110103,0x2f82f8250e13e05e38350e07dcde35,0xa3099ac1899ac3571c405e01404e38,0xdf80c40432c535a0d1738604145c07,0xb8701e0424ed04510138e38049110,0xdcb0cd45a34d34b1f81cde381c4e03,0xa07e0412053840740268714be0ddd4,0xd95d04d4d0f78431d92cd04d44b682,0xaa3827023accb6111e071371041dc,0x430e070cd2de2420cd7af10371cd4e,0x40ee38389e0e0b852eca211adc2c2c,0x14704ee0408425308e782b2c71a710,0x24e24be38378e2124be382f8e38e38,0x510094351e3808d70244de172c4353,0x5c255c1150840c735ac76438442e13,0x34750e2781c41074134070c4342438,0x14415e05] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_460 : R 6 0x449143 0xc0 12 1 1 0 := C 6 13 0x449143 0xc0 12 1 1 0 [0xe38e3824a2f8e38254e38d381f8dc2,0xe1b287e381f8378e382b8e38e09e38,0x407e38e0de38e0ae131f8e38e38247,0xcde0b3b8e09e38e382a31f8390e38,0x44a17835edf844e5784f8e38e38284,0xdd51781d1e172896f841a285107809,0xe0b0c3e146d440351b14ae071c51f7,0xe058450f80cee15e102511782f8111,0x34b0d010524b0f8e04438e11e041c4,0x478e0943828417834add1478438e38,0x73860a2755f714b10a1c9e057075c9,0x2cb1445cbd4b1f82b8e384457d4611,0x28510a1d7d6fbf614dc0a64a149849,0x3b8dc3138405290e3814a245138405,0x2871c3177e0b2c5e09dd1e15151e38,0x8289a0a1a37824792690ba37e032b8,0xcb0d4e38478511e0de176851c76ee,0xdd12ca0d871c3b844771834328be1c,0xe050cb287391c71d851ce6b62d1e0d,0xe0b0ca0cb0f814ee38745538e3845b,0xc95cee372c5e05e05e05138777e38,0xdc5e042f81cd88434d3b874b0f8e38,0x438377e0b1c4e10e051c50c4e38578,0x38535a1cd6da64e699cac0dc9dce10,0xe38e04e10e21e38344283e1e3852c4,0xe05507d0bd30cca38be0513814510e,0x10b3b771013843710adf32b8285109,0x25] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_461 : R 6 0x101051141 0x140 12 0 1 1 := C 6 13 0x101051141 0x140 12 0 1 1 [0x34a1f81c9e38e389b6df8e38e07044,0xe38e38e0a2f8e0ae38e381f8e092b8,0xd781f82cae38ab51c944724934ae07,0x71ce2538ddb7e0d2cbccde382781cd,0x1f8e38e38e0a178d355b83785d63b6,0x778e0de38e38278e07e0be38e38e38,0xe33df8e38e38df8e381cbe3870be09,0xb0be0934b2b85f8e349561f8e0acf8,0xd782763b8e0ee37e31db81caab8af4,0x2b4e34251e09e09391e38e38e13387,0x382e0b083e37e09e02e0224315670e,0xe17bf40b83f7e380c50c2242042049,0xe09243097e02df8e03e02e02243e38,0x1775de357089e38e110b80ce38e2cd,0x28be38241081c5a2820950b8e38e0a,0x289e15df8e0b0f80d52c2e380c23d5,0x3960822b8e382785c554be020c5503,0x382a1cdb8173736d380d32787f708b,0x56e383c3e012820c3e010823965b8,0x14ddcfe162780f81c35c32a3378e0a,0x2970cee03278d38381e382973cd5f8,0x2a3bcb04a041e3834b2b8e0a0ca083,0x89629e78acb88b2d825432f8b8edca,0x8a268a39744d25c37804728289628e,0x1a14d38b1d3341] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_462 : R 6 0x804061141 0x240 12 1 1 0 := C 6 13 0x804061141 0x240 12 1 1 0 [0xe01e387b8538e382b8e10e381c1242,0x5385d43c1e17e0ee2dcf1df8e134d5,0x2f83c1e38e013743cb1d0810e0de38,0xe382d71c1078e2dcb75c7073cb8e01,0x1c1befcf3e363b8641741347e0d04b,0xe072d5b77e38e0ae070781cde0e3f8,0x538e38e0fe38e0f3853b83783f838b,0xe09378e382f82f8e09e07e38572e38,0x3cee0ee09e0e1f8538e373b8e102f8,0x2b8287249e0b3b8e38e1538d3cae07,0x5d65542cacf5e37e171cde172cee15,0x1c9e38e388382872ce649433df851d,0xcf8538e0b81d260920e382f8e3840b,0x6cb3d32cae046cbdcd15da50ca05b2,0xe013f80f74c4e0d0c11cf3f83b8138,0x78e0134a3782811c1dc1e032b8dc1,0x383e044385f70c10c55ca0d7dc12f8,0xe153830f7138343e0d105278047405,0x6f8257dc96ca405e10378e0a6d0654,0xe0d0f8283e24e31d818780c12780db,0x2ca6dd2f8e042f874f3ca10b3411f8,0xe375c73c438b2d474527815cd2edd6,0x2ca0c910a10d15d1d42831f828450a,0x2ca113285dd8e1835c2c3e091453d6,0xe1d38ae0510954d14415d3cf6563d8,0xe1f54be1754b0c338b3850c512aab2,0x435f1b2cd3739b70b0542b804114a,0xa0f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_463 : R 6 0x200400c1141 0x840 12 1 1 0 := C 6 13 0x200400c1141 0x840 12 1 1 0 [0x595244e0b08ba94143cc38b83cbdca,0xb83cb1413b7e0e0830970c214b2cf,0x2f83b8dcbe372450f82c214b0b704f,0x58b0b82cb0b73c2e38e02df854908b,0xc4e38e155822f80b8df8085578e38,0x6f70b86b81c2dce08d444e38138081,0xe17e37e383b8e0b0823840f874ecc4,0xe0f58f04224404904324b0c42c70c9,0x9168d0a36538e1b50e25a5382cee37,0x44e381ce10259070439c650384e2e,0xdf6c0ed0d278b18c72132e05c32d90,0xcb6df2db8349b36c4d1d0e103a09b0,0xaa9b2382df2db8678df8e10df8bf4,0x690690e0904e3b56994380cee0d082,0x4381d61383c4e38e35e19d78042dd9,0x6f8078cd0e381cee109b3044d68b02,0x384532d9424138f707e38e030823a2,0xcce177b24c2a71a382b355b8aecaa2,0xac53238e10e59cd779040b1cb86b7,0xe0740958d2c9e073470423b8d41107,0x4381782cd278178178e07e0d278350,0x3564040c170404ee382c5390e09438,0x2c17105d03c4] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_464 : R 6 0x100100141141 0x1040 12 0 1 1 := C 6 13 0x100100141141 0x1040 12 0 1 1 [0xdd738925cd38e07e1cc716371cb282,0x249e092f8e0ba24e2dab42782e8934,0x2f8247d38378278378438dc144be38,0xe381cbe07ccec01c333781e2cef8b5,0xe0edb3d78e38d713b8e30e342f85ce,0xacbacdcde7af4166f87b5d81341247,0x1c1ceac8e39e3b0c8e89cb63e35e38,0x1f8e38e38e0a178cefd4d24b2c9e07,0x1f82f8478e0b7b83cb3b82b8e38e38,0x7f8bf8e38d4fe09e3538e29ce0e249,0x3b8e0a1dc5d724ae3044e3b3e0ecf5,0xe0adcb290e094493b82f8e37478411,0xe381036045b7e0de0be0f285e0a2ce,0xf8e0be03dc3078e0ae0d2ce0f858e,0xe0a14b2783b81441c15912c13b6e0a,0xe3428a176e03e0b04e28314ee112f8,0x2ce0f814bdce14e0c52f7138e102b0,0xdc56b728b0cb39ec2eab6e012b7343,0xc30d4be1739d3b71780f81f8441e0b,0xe0538e6db3906b814ee0304b28d438,0xcb75e3b85cee381572c504b143138,0xe38d1614acf47170ce78e172381e0e,0x38d2b20c3cb6e0d40114be38e01410,0x58a58e0c329628906170ee1de1b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_465 : R 6 0x800400241141 0x2040 12 1 1 0 := C 6 13 0x800400241141 0x2040 12 1 1 0 [0x1f01c179cab84382781f8e011ca384,0x71c81ae382ca27868928176bcf8049,0x4d351e0be38e0b2b859c2da056438,0xcb6e0a438250acb6cbe0b60b27434d,0x2ab441cddb4ad33d7853860b2b2cf8,0xcea624436e36d78dc9e10b777382cb,0xc20cca72ed18b98b36e1145dac1830,0xaf3e38e20c0ec6cd38db7e1de01df8,0xdb4a9ed33c2ad782d1e35e38e38db5,0xd7814de0a3b83c92473649783b8e30,0x1d0e0a2f81cbe05259cf37753c7273,0x8e37b0e38376e38e05291e071c9291,0x772c21784d9e052f82b82893b8e0e,0x6dbc432d7e16dc3091dc1e03dcbe1c,0x78cf724304b2c30c204be0e08e0b8,0xb15f82f7e3838be380c50ea382c30,0xe38e1d0cb26ac0259324234d0f7e38,0x4372c20c23ab0cee0e0b82c3dcd0c2,0xc380c2a8e0b0d9ac2acf73f8377e0d,0xdcfdc50b8e0f44be38e0a04b0832f8,0x472b714a1450c258a08d1c51423c3,0x142278e0227885a60b04ecf8d81e14,0x2cb2c9d0ee38145e0f4050b80f8e05,0x619e0a14e0f8e0d1c2e0a382178e07,0xc7589341df80f838107850a438357,0x80a3823b859c40a35d0ce0780cb0cd,0xe0e3832e534e24a2c1e1a17768a2a4,0xe0d44d28b14234a28b0da68ae380f8,0x2aa290cb61f80f82c1df729f34e047,0xdb8dd628f1607b3ac5cb55aacb8c2e,0x38c75bb1db3dcecf73b8b73e193b5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_466 : R 6 0x7c001000441141 0x4042 11 1 2 0 := C 6 12 0x7c001000441141 0x4042 11 1 2 0 [0x9f81e07a00b89c5805e27b456820f0,0xbc582f0680499c9949371c78dc182f,0x128120be6dda81a2afb381450b809e,0x10aa2abeeb5ae1e9dee03b29af8b9a,0x283c650f86ade38e20b6d410802b38,0xb1ae3828e082c5c9c50f1e18783b02,0xe1c6820ca28a3b8b2fe090c42ac78e,0xaca6b812cb6596cdf882cb78410b0d,0x72a0acb6cb04085e314020ee1432ca,0xca1422830430ac] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_467 : R 6 0x16481000441141 0x4048 11 1 2 0 := C 6 12 0x16481000441141 0x4048 11 1 2 0 [0xd77cca10ad8712cb3310a142b33db0,0x101dadb2ddb32c1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_468 : R 6 0x15111000441141 0x4050 11 0 2 1 := C 6 12 0x15111000441141 0x4050 11 0 2 1 [0xe27e092f3be1df8b4a2eb6e1e2dd76,0x166ab5cf89f88e36e7c6bdf85020db,0x28a29ee1868a29ebaa7a69efe0b0b8,0xe01aafdf8e050b88aabb888a89e9c3,0xb45a8eb82138e2629e78e082e38b75,0x29d513aaa4b2f8e0415e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_469 : R 6 0x14843000441141 0x4060 11 1 2 0 := C 6 12 0x14843000441141 0x4060 11 1 2 0 [0xd662ae298794d54e0ee37ad82aeb30,0xb769f3db1b33c73b73b75e2850a09a,0x2cd6be33] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_470 : R 6 0x14205080441141 0x40c0 11 1 2 0 := C 6 12 0x14205080441141 0x40c0 11 1 2 0 [0xc75bf3790247df8d78aaab386aa0b0,0xbb8e33e1c8aeb297370a9b9c0aa7b5,0x437ccadf6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_471 : R 6 0x14081402441141 0x4240 11 1 2 0 := C 6 12 0x14081402441141 0x4240 11 1 2 0 [0xbb5b29075a41d702b3e35b0ab20db7,0xb81cecd6c3848cac5ac6cda8d82b9e,0xb0e08e08eb821c21783822b8844284,0xc3178e0ee38e1128461c385841830,0x38e02] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_472 : R 6 0x140210404c1141 0x4840 11 1 2 0 := C 6 12 0x140210404c1141 0x4840 11 1 2 0 [0x438e0fd9a378df804b694df868b282,0x53871ae0b6b8e0b69168b2895c704e,0x39c1f6e0ae0b28371c41c9b8631bb8,0xc603a070528fdce8a04233da2cb141,0x24ac30b8a2b02b0c314455092c52c4,0x28a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_473 : R 6 0x14011010451141 0x5040 11 0 2 1 := C 6 12 0x14011010451141 0x5040 11 0 2 1 [0xc713b7e146b86910ce0b814114308a,0xe031f8682aaa6b811ae38d9a3b8343,0xc3504e0b809bdf80b804ee383832c1,0x7a9e2ec30ab3c02bc5cf07eae2ae37,0x14bee] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_474 : R 6 0x14009004443141 0x6040 11 1 2 0 := C 6 12 0x14009004443141 0x6040 11 1 2 0 [0xe02c38b816efde1beb9aee2fc69d76,0xa71c30c60c02b10b2ae20c6ce03789,0xe15b8aa37bafd78d4f382e353ce0b0,0x2ce078cf8c772c5cf0b2cc3556e2a8,0x13717514b281e072c50a67c2526082,0x37] (by decide +kernel)
private def n_475 : R 6 0x4001000441141 0x4040 12 0 2 0 := S 6 0x4001000441141 0x4040 12 0 2 0 52 (by decide) (by decide) [(0x7c001000441141,0x4042,11,1,2,0),(0x16481000441141,0x4048,11,1,2,0),(0x15111000441141,0x4050,11,0,2,1),(0x14843000441141,0x4060,11,1,2,0),(0x14205080441141,0x40c0,11,1,2,0),(0x14081402441141,0x4240,11,1,2,0),(0x140210404c1141,0x4840,11,1,2,0),(0x14011010451141,0x5040,11,0,2,1),(0x14009004443141,0x6040,11,1,2,0)] (by decide +kernel) ⟨n_466,n_467,n_468,n_469,n_470,n_471,n_472,n_473,n_474,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_476 : R 6 0x20004000841141 0x8040 12 1 1 0 := C 6 13 0x20004000841141 0x8040 12 1 1 0 [0xe38750e0ee383b8e33db2e38e011c2,0x27753750ee3804b85aadde0a4383b8,0x37825028ecd4dda50ee38e01278e2d,0xe102685206b82cae3828904950a6b7,0x298e1f5332f240b618e0980be0940b,0x2f807839f078dd824b801e0b04ee0e,0x2b8478049e183a03902f824a289e0a,0xe36d01278078e0a2f804a28b2b1a4e,0x35128e40a38b38b80a078e14dd42b8,0xe38e11e3844a80a40e14e9f3c8bdce,0x2f8e38e07e38e113f8791e0a460454,0x43875d438278e09e38e0be0ee1028e,0xe38e38e072492cae11e381f8d9f451,0xe09e0adf89f8cf7dc73b8e383f83cb,0x4d057828f3f8e38378284178d07c77,0x3cfe0e2b8e38e38df834ae013cf28e,0x3b71ca1f8e0f078e38103e38409e04,0x243dc1e0d0491070f8e10dce1f810e,0x2f8e05e041dce382891443b80c93b8,0x2cb3b8e0ee05dc1dc5138dd63ca109,0x4be1adcae0a3b72981ca40b078178,0x1412ca04a2c540b40528e4387772c5,0x5387772c52cb3f704b383144e38403,0xad32cedcb3833892f8bb83aa537e1d,0x2851c52855342b728b04b3b60c9398,0x2f8e0ae1489c50124ab8a2aed36df8,0x1c70f80477f72dfdcb0ca538d07394,0x71438a2b8aa3b77a3728bdc3df72b8,0xe1a81114b2c128ee1fe29df80e050e,0xcdac96d910432b86b62851cd28b05c,0x30cca6b72c7] (by decide +kernel)
private def n_477 : R 6 0x41041 0x40 13 0 1 0 := S 6 0x41041 0x40 13 0 1 0 8 (by decide) (by decide) [(0x41f41,0x42,12,1,1,0),(0x417c1,0x42,12,1,1,0),(0x65941,0x48,12,1,1,0),(0x45961,0x48,12,1,1,0),(0x41965,0x48,12,1,1,0),(0x20449141,0xc0,12,1,1,0),(0x449143,0xc0,12,1,1,0),(0x101051141,0x140,12,0,1,1),(0x804061141,0x240,12,1,1,0),(0x200400c1141,0x840,12,1,1,0),(0x100100141141,0x1040,12,0,1,1),(0x800400241141,0x2040,12,1,1,0),(0x4001000441141,0x4040,12,0,2,0),(0x20004000841141,0x8040,12,1,1,0)] (by decide +kernel) ⟨n_454,n_455,n_456,n_457,n_458,n_459,n_460,n_461,n_462,n_463,n_464,n_465,n_475,n_476,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_478 : R 7 0x20409f 0x82 12 2 0 0 := C 7 13 0x20409f 0x82 12 2 0 0 [0xe38188e302863381b8e16e38dc8149,0xdf8e38e0a338bf6e06338286e0ce06,0xcae8884e39d39d7d38bf3bf3c78d0a,0x6e9cf51b86f37f266bd37c481b2e31,0x44664adc8e38e33cf4e342921ade1b,0x238e30e38d86d51452e06e0a1b5293,0x936e05c34e0ae0b1482ca37834b170,0x37869b2c84d32ac285148e2fcf8e38,0x28529079ac3814d28d2c56cd1788b8,0xe387cd4cb7eb378e38378438e38e38,0xdf8e3840be382b8e38e382c8e38e11,0x66de1b2edcf8db8e3820be3820de0d,0xe33dd7cd1e3867823828b34be1f65f,0xe3818b438e38292338e06e08b5f351,0xe0f32fe322f8dcfe1028648c6f8c75,0xe38e372f81942d0e38e382b8e0a3f7,0x20be1f4cdddbd4b17630b30ae1bdcb,0xe38478e38e051b8bf520b6f33f8e38,0x43428ce18327a88ccd15830de33df8,0xdd117071c238bb34f814ae05288338,0xddf3cde10e08e382b83778775e1dcd,0xe0845be0a20b44de1a3062cf3782f8,0x2d0e38df8438dcc2c5306e381452cc,0x2f8e38e37e38e0de382c54862b7e05,0xe2ecb728c1b82052d1e0bd33d37e0d,0xe05e383f814530635f285e0865de2f,0xe1e7b06b8e12d78cb3191e0a3f1d78,0xcf82883c52b83c8e0be05e22b77e12,0xe1e2b8e32df8cb328ce10e0ce382f8,0xf20f1454b73ca3ca2cc] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_479 : R 7 0x8286aab 0x190 11 1 0 2 := C 7 12 0x8286aab 0x190 11 1 0 2 [0xe11e10477e0a438df8238e38e38dc2,0x23847769a3f644653811040811065f,0xd44dc6e38e10e38e38338638438e04,0xe10138e04e06df74383387d718a10c,0x7771b0c34] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_480 : R 7 0x800820e2ab 0x1090 11 1 0 2 := C 7 12 0x800820e2ab 0x1090 11 1 0 2 [0x5f7df74f7e04478e0c1b8e38e38dc2,0x10b4f52f65b8dca2ca4b810b13819c,0xc774381934d24dddd2d57404437e38,0xe384361912d02c830ae37108e0be38,0x2cb108e36e38e14478e38db8438bf1,0x10] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_481 : R 7 0x400202162ab 0x2090 11 2 0 1 := C 7 12 0x400202162ab 0x2090 11 2 0 1 [0xe382824785cf7f73f75cfdf810f44b,0xdf1a71d57e085e7dd76f7a69d5f6cf,0xe043d760c108e042112380b845144f,0xa2043c8e026f8e18df1a77] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_482 : R 7 0x2000802262ab 0x4090 11 1 1 1 := C 7 12 0x2000802262ab 0x4090 11 1 1 1 [0x3f830f438338e0275b3cf31040bdc4,0x438e0fe38e37e362cc4d32d42d668f,0x1822f720a74a2c80b81b7bb85d0d8c,0x30b202e3860f1b7310e1019b9f3a78,0x1b728b9b6230d860b89cbdc8c972b7,0x310288e37] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_483 : R 7 0x10002002462ab 0x8090 11 2 0 1 := C 7 12 0x10002002462ab 0x8090 11 2 0 1 [0xe02e38e3360be38cf6e04e33138086,0xe38e373d73f8838810e38e1a4773f7,0x3c2e37df3c4f3f84f80a944f44fdf8,0xe11310df8e38e18e0c2d8e10cf7cd0,0xdf744adb8cf74d14d13d8e38338e0a,0x2c82880b823820410810260adcf88a,0xb282e3710b08a28c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_484 : R 7 0x80008002862ab 0x10090 11 1 0 2 := C 7 12 0x80008002862ab 0x10090 11 1 0 2 [0x66945d3cfe0fc6133208be31a71d77,0x2edc7531010bdb87cbbc608223484f,0x2cf3c8b4a3ca30fb4c090102e1b40b,0xe29a57e0447828f0840b1d4b30218a,0x4041b8116238e16af4e0ce38e0b402,0x6108204235] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_485 : R 7 0x400020003062ab 0x20090 11 2 0 1 := C 7 12 0x400020003062ab 0x20090 11 2 0 1 [0xe06e04df81083f8e1fe38e3858230b,0xe043d1e0fdf76f76cfe386cfe04e08,0x138e38d46e38e387b8442304096e08,0xdc80b8d78138e0a3d1cd13f5df7e0f,0x6c812ccc44b41b8e10e38c4f5dfe0f,0x5c43d04b8e17] (by decide +kernel)
private def n_486 : R 7 0x2062a3 0x90 12 1 0 1 := S 7 0x2062a3 0x90 12 1 0 1 3 (by decide) (by decide) [(0x8286aab,0x190,11,1,0,2),(0x800820e2ab,0x1090,11,1,0,2),(0x400202162ab,0x2090,11,2,0,1),(0x2000802262ab,0x4090,11,1,1,1),(0x10002002462ab,0x8090,11,2,0,1),(0x80008002862ab,0x10090,11,1,0,2),(0x400020003062ab,0x20090,11,2,0,1)] (by decide +kernel) ⟨n_479,n_480,n_481,n_482,n_483,n_484,n_485,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_487 : R 7 0x2148c3 0xa0 12 2 0 0 := C 7 13 0x2148c3 0xa0 12 2 0 0 [0x3f827780ce2a33823833878c449283,0x312320e09e12e12238e383d122b3cd,0xe38512e38338e38e0f211e0de37e16,0x44fe0de3889633830de36c38e38209,0xe38138e3820215120adc9e022057cf,0x34d24d34830a377244238956238284,0x289e0528408523710224d144dca088,0x109176308105144288177102109142,0xe0920a282148c69248089145145089,0x9148] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_488 : R 7 0x2224283 0x180 12 1 0 1 := C 7 13 0x2224283 0x180 12 1 0 1 [0x338308e0b3f7e382f823808b3f7285,0x34c3cde0d20be1a4082d230d08b3cf,0xe38dcde38e382b8e082f823840bdf8,0xe064f7e0d3f8e0fe137f7cf53f83f8,0xe0f5384d448630f6867d7e380c6dca,0xe0d30fe06354184e0ddf8e06537e06,0xe38e1018418dde04860d0346116e03,0x325127d4418c4cf137dcd4d0e130f7,0x6042c22080b8184e02dcb0c61b7106,0x377bf508be384c837708877308c838,0x3f8e043c4e082d47cde020cfde79f6,0xe02e0b1062f2db1bf50c30cf0902f7,0xc2e0313820b1b8e0308b13808bdd0,0xe3734f138df8378103e38e0a084182] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_489 : R 7 0x10284483 0x280 12 2 0 0 := C 7 13 0x10284483 0x280 12 2 0 0 [0x3da3383381b8e0be06e1f3f7e09202,0xe0be37e38192e3868ce38e0640ce09,0xdf824be0ce37e381b0e38c0dc34438,0xdf82c33d135d351e38e10e38e06e19,0xdcd3512f824d2cce09e05e11e0de09,0x3773f82f830be352f7278dcbdcc245,0x3f8278e05150e372cfe382cd2cf338,0xf8673191dcc1035f73d75cddc9305,0x2c9dc83034843044040c61063cc344,0x244e05dcb14b110e1019978fe09189,0x14be1618b2541386f72c85c8dc8e08,0x2481460cbd44431d45dc6344e03e14,0xd041490cb2486cbe122c92056c92f8,0xb377b1a1ece9df6d884336109906b6,0x74634560541650618b24fdde42caeb,0xe16210] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_490 : R 7 0x400a05083 0x880 12 2 0 0 := C 7 13 0x400a05083 0x880 12 2 0 0 [0x15a0c60981b70c669314219b1b7109,0x982185085185183dc5dd13460c3142,0x92238e12438e0a48a6b8238e021b6,0x116283ddae38cf8e1d6c8088102e05,0x5b8438e380c21052050ca23869a512,0xe0a3cbe33636e1360fe143cb4b7a16,0x3cfd78e03e124382b8e384b70f8e20,0xd82e0820ae37088e081b820240a292,0x6882f50cb3cd18b0cf2c537834bdee,0xe0834ddcd177688e080c3604e0319a,0x7cd1b811f34a1b7343210df8e0608b,0xe02e146b809a2050cfe100d00dfdcf,0xdf984c8a4cd44d0f6688488e0b190,0x6c2e0a20b0c43420cbdcfdcd2cbdcd,0x8bdcf1063d0dcbe381b8e12238478,0x84377e0b3cd34d2f744618be06178,0x486e0544b185] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_491 : R 7 0x2002206083 0x1080 12 1 0 1 := C 7 13 0x2002206083 0x1080 12 1 0 1 [0xe09dd22c8278d0808ce38e38277285,0x2f7e0a2f02c92102f8248c73af7e0f,0x2f8d77e30d38e092f8238e09e37e38,0x44f24a1032894091834433c9df82d1,0x7060cbe02e0b2024d0ddd08b109106,0x20adc3e11306e063370f7dcb198302,0x204108dc2e04e023cf2b810a208112,0x203df7e34c6be2f24fdf5df7284249,0x4922b83ebd784c2086e3325208a74b,0x477211e37088d8be02e040cb0f7dd1,0xe29d4faf7e0b12ba4bbd15c2269e02] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_492 : R 7 0x8002020c083 0x4080 12 1 1 0 := C 7 13 0x8002020c083 0x4080 12 1 1 0 [0x183dc8182086233d785f8cb5444149,0x10d1821772044570f80c26cd0cd6f8,0x1750b3083445c130830831341020c4,0x4080b8e02e0d2334e76e1dc4143146,0xdc328810b34808bd881132110882d0,0x202e04e237f80861b85f8084182090,0x335d4b0aa317c57dd9cdbdd0402dcb,0xe02e044d6e1010a2b8d772c45372c6,0xdc36cd9df6c40d70832f74c4e19df5,0x3023058781b3cc20f88780cd6052d1,0xe3830d1832cb3515c541f282e38091,0x28278c34843744b15330d7cc378706,0xdf83061381b8338cf544bdd308d310,0x2d018d48ddf861bd1bdca2840c6293,0x30d1820f730d4ca453dd04460d1dc3,0x2b7e0644d208d77211d37e0844b0c5,0x10bdf73451860a5374dcbdf3c382d1,0xd7c5d4d66ddd17db] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_493 : R 7 0x400080214083 0x8080 12 2 0 0 := C 7 13 0x400080214083 0x8080 12 2 0 0 [0x371aebc4d08228d7270ab6ebc49137,0x5833780c2bf5774d48af5be929b251,0xbf8cabe0c0d63c9e0335e2760d6c78,0x8936134a0e26862890f12b8583c49,0x203e362110c2202c71a4d24d1560b1,0x78a2890892f80995cd44920458518a,0xe0b25b657351e38649c51e38e0d248,0xf1e03e27d38e3131708d33828d286,0x2831434712450c2d031422712dc0cf,0xdc24b2cfaf4c752d3e0b33831ce38,0xbf5c49c4de132890f8e09e2f0cd64d,0x2022c220d30a3461780f80c22420c6,0x890f8146e050c83490c2e0b6c6353,0x24adb4288325291088d0828fe08288,0x2c8596308246857248c782d1c78e0f,0x74220520a14470665120b18b259218,0x289105138089d4b25dd4914808b238,0x42574cc5892afc49084306] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_494 : R 7 0x2000200224083 0x10080 12 1 0 1 := C 7 13 0x2000200224083 0x10080 12 1 0 1 [0x436d8ce1e6f8238e36e38e10dc2245,0x5d9af76e9c8a48ad72d38e08e1bdf8,0xb4bce77ed7b8ac8e08e38cb4b6da6b,0x2820882edaf822d74a74de1fb365d7,0xd4b9573f33cd68d2023c834d237e38,0xccf74db4fd8c20834808b3efdcf373,0x8f9ed3cf2f334fdc8c0240fdcc373,0x21b3d234c20a34808b974acbdcb2c8,0x2ef088cdb6cd20b2cc3db3cd34bdcc,0x438e38438e342862f2bf330a3cb22d,0xdf8d3823842e59420ae12238338425,0xe06278e0c43460a95b6f3e355b441b,0xe2d6d2cc8e0accd96f6ddcddd4de08,0x74626ebaddf3d7575f9733cd34a18c,0xd73ad9ded35bdebdc925b373d5fdf5,0xe377734cadcd2463cfa499f5d5bd4f,0x3133f8dc63efdda338193dcdb6bb78,0x5c910634f34fde53f336db73cca349,0x243dca354309df748310a0c90e3bf5,0x1332c20c93090cc278d35acddc310f,0x86dc230c32bb7620d2781381084f7,0x3772c4083e1724c1b724ddcb188e0d,0x6cc08b09b1b42edcf7113e336db356,0x9f5e27e38dcb2c4584dde49434adc2,0x103dcb109b89ccb5ed2f509b09b1b8,0x1043f222b34920bcc608420fe0a5c8,0x4c2dcb2041373435f53f8e1dcb8b75,0x2efdf8184e0424f10935924dddd5c8,0x2c3184dc918fe383f5bc9086aedd6b,0x1025c9d752421022c628dbf3e04202,0xe090842f56442cb1b72ef275a67bf8,0x385c420b2cb1afbf33c9bf3] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_495 : R 7 0x10000800244083 0x20080 12 2 0 0 := C 7 13 0x10000800244083 0x20080 12 2 0 0 [0x690b1a34a2372b820de084cddc9083,0x24834d2cc28a211b49dcb6942f826e,0xdcb2ad5f5e09228338dd124a20b278,0xe37e08e0624a2cb32969a6c9632589,0x79a231e30c1d308cf8e38538e0cbf8,0xc91e1a320e3568879e6b2cf631a698,0xe11e384784cdd78e0ae38e0d2f2335,0x2df2cce083f834b34d2f7b5f351e38,0x1881b82b74513f83d1bf8e08288306,0x31f67828c59ce0a20b30c18820f44c,0x21ecb8238e32bf31b8bf86f1d4818f,0xdd1144dcd3442881426ed3c8328cca,0x8810bdf8dc42052f710834ae1850b,0x110df8645dcd3c5e38e3832fd50dc9,0x245e0824520f137df8d7710520ae05,0x3c2e3824244b25b30a3f818f3113c6,0x4cadca44d1532df2dbcf5dc6244688,0xd42cb7df84f71381350b72d1477506,0x349e09442e0d35ddc91024d30b7e2d,0x2c210a18ca4612fd785cde06245349,0xd73278309089cb518be142f830fc75,0x8b28d19b34914824224dadfde1cb2,0x8d244346d78cc2dcd275] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_496 : R 7 0x800020002840fb 0x40082 11 2 1 0 := C 7 12 0x800020002840fb 0x40082 11 2 1 0 [0xe09e380b8e38adfdb8e382b8e022c8,0xe0a2f825b3f87c9e382b52b837834d,0x34ad1c28970ce3808a3383f82cc28c,0x3f8378a782b808977824235de3808b,0x2f0d0ae1030ae0ce384500b834c34a,0xe34438e0ce38260c36e0ce092b8310,0x50ae38e0275fbf874ae38cb824b70c,0x47827828d411] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_497 : R 7 0x800020002840bf 0x40082 11 2 1 0 := C 7 12 0x800020002840bf 0x40082 11 2 1 0 [0xe38e0844be38e38e38238e38e38246,0xe0ce0a2ca308e38e0b420e0940b24a,0x3d4508e0984b2b82f8e38e3820a80a,0x21e2092b8210d0b2383342b8cc9e38,0xe0de38bb824b24873834c40c81c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_498 : R 7 0x800020002852cb 0x40088 11 2 1 0 := C 7 12 0x800020002852cb 0x40088 11 2 1 0 [0x284e020b8d8a14a2f80b8e38e05108,0x102e0a10ba4b3452a636a6b4138178,0x34a29aab4e38e02e0d14a350e38e05,0xe383c534214be1e2f8e38084c102c4,0x44408d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_499 : R 7 0x800020002c618b 0x400a0 11 2 1 0 := C 7 12 0x800020002c618b 0x400a0 11 2 1 0 [0x2781841861442ca278246e06189142,0x18a2442df117245e0914ae05276286,0x38257d8a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_500 : R 7 0x80002200a8608b 0x40480 11 1 2 0 := C 7 12 0x80002200a8608b 0x40480 11 1 2 0 [0x30a24f30c10a2443f8e0fe0ae09185,0x3f8e0b3f82512c4a5f4783092cf30a,0xc8f248cc94592022c64422ed759e0f,0x8f742188e0224fe1f1023c4e023cb,0x7c97d124825f478e383c22cb3ca238,0x2c4] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_501 : R 7 0x8000a00828c08b 0x41080 11 1 1 1 := C 7 12 0x8000a00828c08b 0x41080 11 1 1 1 [0x206e04184e0210c344278e38350185,0x24d349288190a76e10304e0b2d0e38,0xe022785cde3808b19040de21106e04,0x381172f8184182e04] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_502 : R 7 0x8004202029408b 0x42080 11 2 1 0 := C 7 12 0x8004202029408b 0x42080 11 2 1 0 [0xa4f7f87022c4e0644428d1b810f245,0x1b811b6cd2c92c86c60822860b83f8,0xd8a238246e02288e38378e382442cc,0xcf50b85c6138e0225b182242238202,0x108e0f478e0b08be296d1e043571a9,0x38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_503 : R 7 0x802020802a408b 0x44080 11 1 2 0 := C 7 12 0x802020802a408b 0x44080 11 1 2 0 [0x24d2f83c63cd1b828a10d338106245,0x10b3493491b8e0c24de38e0d0b5359,0xe383c41083f8678084e08e04238e09,0x35e30c4ba78e062446cbd6f74d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_504 : R 7 0x810022002c408b 0x48080 11 2 1 0 := C 7 12 0x810022002c408b 0x48080 11 2 1 0 [0x186e17e3312bb6e373188af8cc2149,0x8de022081451825cf11b17815b085,0xe331381b8e382b8c5b6f510b10ae05,0xe0421be386f5238186e387cfe1badb,0x14dab8a8fc8fe060b86f364fe1bb78,0x386cbbeb3c55f8e02] (by decide +kernel)
private def n_505 : R 7 0x80002000284083 0x40080 12 1 1 0 := S 7 0x80002000284083 0x40080 12 1 1 0 3 (by decide) (by decide) [(0x800020002840fb,0x40082,11,2,1,0),(0x800020002840bf,0x40082,11,2,1,0),(0x800020002852cb,0x40088,11,2,1,0),(0x800020002c618b,0x400a0,11,2,1,0),(0x80002200a8608b,0x40480,11,1,2,0),(0x8000a00828c08b,0x41080,11,1,1,1),(0x8004202029408b,0x42080,11,2,1,0),(0x802020802a408b,0x44080,11,1,2,0),(0x810022002c408b,0x48080,11,2,1,0)] (by decide +kernel) ⟨n_496,n_497,n_498,n_499,n_500,n_501,n_502,n_503,n_504,trivial⟩
private def n_506 : R 7 0x204081 0x80 13 1 0 0 := S 7 0x204081 0x80 13 1 0 0 1 (by decide) (by decide) [(0x20409f,0x82,12,2,0,0),(0x2062a3,0x90,12,1,0,1),(0x2148c3,0xa0,12,2,0,0),(0x2224283,0x180,12,1,0,1),(0x10284483,0x280,12,2,0,0),(0x400a05083,0x880,12,2,0,0),(0x2002206083,0x1080,12,1,0,1),(0x8002020c083,0x4080,12,1,1,0),(0x400080214083,0x8080,12,2,0,0),(0x2000200224083,0x10080,12,1,0,1),(0x10000800244083,0x20080,12,2,0,0),(0x80002000284083,0x40080,12,1,1,0)] (by decide +kernel) ⟨n_478,n_486,n_487,n_488,n_489,n_490,n_491,n_492,n_493,n_494,n_495,n_505,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_507 : R 8 0x10101f1 0x102 12 1 0 1 := C 8 13 0x10101f1 0x102 12 1 0 1 [0x343e020c930de0d3b854be380ccdc1,0xe380f8e38242e0339ee02d82e383b8,0x3783cadc33ce3cee382c3e0e2dfe09,0x3824c928d58c78e50a478d42277278,0x28e2cae2908d2abaead3732fd0ae38,0xe03e0d2780f52dc44be11282e38e0b,0x2cadcfe0239238e2e95b85034520b8,0x303dc9278e0334a38e08f2c34f80cc,0x892f8d1ce31df75b853758ce0c0f8,0x24c256342283ddc28ce0a0f5083543,0x2a9253283e020f72493340f72b5342,0x28e353dcae13e383b86ced4d0c2e0e,0xddd30b0f5e340f8e1238938bdc32b7,0x9772f7356e0b35ce0b30a2d22cae0a,0xe38d8b294ae9778e0e58a38b0cc289,0xe382b7dcb09e34330974e34d3c938a,0xe172f8e0f5c2e09e0230e4783b808b,0xe0adf8e0a4f73ede13dcd2b8e0e2b7,0x8ce3830d0b84f7c70e33278e0b278,0xe36e384b8e0b291378278e38e380c2,0x2b8e09cf8db8278e382782b8e38e03,0x2f8678e38d49e0e38be2bccc0f83b8,0xe1424ae1e2b82cae0c28ee0b2cae1b,0x7380c9e1cc34378e1f70ce0e0c324a,0x2ea1c6b6d38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_508 : R 8 0x80402011010179 0x302 11 2 0 1 := C 8 12 0x80402011010179 0x302 11 2 0 1 [0x278241ab41f8d78b3527824b07808a,0xd073b41cb34704e30b58c6d3c6b7d5,0x26930ee380b6a8eab88303b8b388aa,0x38ee01d0f1cd516c1fd380780b8647,0xe38e01e34e38b35e01e0d0b830db35,0x38e28e2c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_509 : R 8 0x80200803010179 0x502 11 1 1 1 := C 8 12 0x80200803010179 0x502 11 1 1 1 [0xe38e381ccc317cc2cc28be0f338241,0xc78e0c373e0e3b48387d2e382f83d5,0x28a1c908954c2b1ccb1d270a2b12b1,0x38de121c238e3149f8097355e382cc,0xb7f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_510 : R 8 0x80100201410179 0x902 11 2 0 1 := C 8 12 0x80100201410179 0x902 11 2 0 1 [0x27804a9781dab73e3808b1cae3824c,0x7332f8e3848928b0782b8e0d4ca3b8,0xd4a3b824a0b804ac38d36e35282d94,0x38e20b9c7b3b747b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_511 : R 8 0x80080081090179 0x1102 11 1 0 2 := C 8 12 0x80080081090179 0x1102 11 1 0 2 [0x54c0b82c2e385421ca2c7e3434ae01,0x38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_512 : R 8 0x80020009012179 0x4102 11 1 1 1 := C 8 12 0x80020009012179 0x4102 11 1 1 1 [0x4df06d07828a078e0228206d5c11c9,0x282287e3854e041e352c73cb50f08e,0xcf3db4e38e1a0873d72c13f8e0b292,0x3804a70ce33647b6c7eddacdb2] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_513 : R 8 0x80010003010579 0x8102 11 2 0 1 := C 8 12 0x80010003010579 0x8102 11 2 0 1 [0xe0fe0ce0fe38712e0e33838be38241,0x48d1f81f8e09e384b8311e38e0b6cc,0xe1f24d5090b8e38e38e0734ce1338e,0x3533072781d33491eeceed38e3808b,0x94c378338496394aeed07e133b8387,0xe0d3e5aebcf4e3848d88e092702e38,0x4c21dc2782f8c717c7378e0f38be0e,0x38e382dde38278e38e1ce38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_514 : R 8 0x800080018101f9 0x10102 11 1 0 2 := C 8 12 0x800080018101f9 0x10102 11 1 0 2 [0x27808de14e0de38db82f530ee38081,0x2f838974e2cbe21c228b424a24a3d6,0x2b8e112cb24c2b824a74c378e023f8,0x24a0b8e3124c24a84d34c24234a2d2,0x24be0be09338e38b31db828e7ad3b2,0x25d30c38c2b538a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_515 : R 8 0x8000200109017b 0x40102 11 1 1 1 := C 8 12 0x8000200109017b 0x40102 11 1 1 1 [0x1f8373e3334ae1c747ccce38e38e02,0x1cae38778af3e0ab0e2f8e2db07e0d,0x4b8e321cb6b8e14e38d78e343dc2b8,0x39ce38b6ad0b3471f8e383892b8e33,0xba871adb43b8256e2e1cc333bb8] (by decide +kernel)
private def n_516 : R 8 0x1010179 0x102 12 1 0 1 := S 8 0x1010179 0x102 12 1 0 1 55 (by decide) (by decide) [(0x80402011010179,0x302,11,2,0,1),(0x80200803010179,0x502,11,1,1,1),(0x80100201410179,0x902,11,2,0,1),(0x80080081090179,0x1102,11,1,0,2),(0x80020009012179,0x4102,11,1,1,1),(0x80010003010579,0x8102,11,2,0,1),(0x800080018101f9,0x10102,11,1,0,2),(0x8000200109017b,0x40102,11,1,1,1)] (by decide +kernel) ⟨n_508,n_509,n_510,n_511,n_512,n_513,n_514,n_515,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_517 : R 8 0x8040201101013d 0x302 11 2 0 1 := C 8 12 0x8040201101013d 0x302 11 2 0 1 [0x74278e064602cce06a867f84f41ca,0xe091f42785535472f8e38e01e381b3,0x34b189b0ee0944e4d218c45fc473cd,0x907189d323b6ab8d2cab81f2a86349,0x1cce3878b2781c6381e06e33db2e12,0x38838e2c7b46cd1a2e0db3539f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_518 : R 8 0x8020080301013d 0x502 11 1 1 1 := C 8 12 0x8020080301013d 0x502 11 1 1 1 [0x3b8e0ce381b8e0ae38e0948c7c92c1,0xe3818e3381d2e38e0ce0d1f8497e38,0xe31ccbe0ad6fd6fbca44f30dc78e38,0xe1a34bd4d2d728b18ce07549e38c2f,0xe4ca1d7e3528dd7448be0adafcf8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_519 : R 8 0x8010020141013d 0x902 11 2 0 1 := C 8 12 0x8010020141013d 0x902 11 2 0 1 [0x2b8e381ca3b8478cf8e38078e07286,0x3471ca33838a70ae38338e0ce1704d,0xe3807538ae38078] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_520 : R 8 0x8008008109013d 0x1102 11 1 0 2 := C 8 12 0x8008008109013d 0x1102 11 1 0 2 [0xe38e0ce3871b1cde01e22cc72b8046,0x1f8e01e28d0704ae381c9287247e38,0x3c1e15e38b8b2b82ca5b670a70e9db,0xe1930168c1cec34c34] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_521 : R 8 0x8002000901213d 0x4102 11 1 1 1 := C 8 12 0x8002000901213d 0x4102 11 1 1 1 [0x1ce4c6249e06e38e06251e0f2f81c1,0x2c638e2cb1cae094783932b8e07e0a,0x267cf524be0b2787cfd891d9b78d57,0x3d13b83cce064491f6d072492ca1cc,0x2f82c9e09313] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_522 : R 8 0x8001000301053d 0x8102 11 2 0 1 := C 8 12 0x8001000301053d 0x8102 11 2 0 1 [0x4b82ce4b844c387e38e13347e38046,0x7ac5acce5d7804c30e2c1e382dd7ac,0xd76e24321309e0de38338e0dd228b8,0xe0dd4d51c34704ce01e0725c324c38,0xb8ce0ce31d8d338d07c788b3d4cc74,0x97579e9b805d2c1326d7807827630e,0x1f80782c13097b8b9c738bb8bacbb8,0x730792e0e71307891205539570e1cd,0x70d79cc1e49c6b8e30] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_523 : R 8 0x800080018101bd 0x10102 11 1 0 2 := C 8 12 0x800080018101bd 0x10102 11 1 0 2 [0x24de0f241472476e38e0ee38e38046,0xe383013d12cbe0925124be0b478e11,0x241cc92b8e0c33824ae0a449e3334e,0x39e30c78d07824904ae3070e29128e,0xe092ded8c32b6b6ba43b88ccdb3d38,0x44128b04ee386f0b4a4b625cd1d771,0x3cee0e30c04d7b630b451e0a04d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_524 : R 8 0x8000200109013f 0x40102 11 1 1 1 := C 8 12 0x8000200109013f 0x40102 11 1 1 1 [0xe0ae38e194522b828c1f8e38e38e06,0x447e382c9e3028aa8731f6c928ce09,0x838e0d71c4b8af838ae0e] (by decide +kernel)
private def n_525 : R 8 0x101013d 0x102 12 1 0 1 := S 8 0x101013d 0x102 12 1 0 1 55 (by decide) (by decide) [(0x8040201101013d,0x302,11,2,0,1),(0x8020080301013d,0x502,11,1,1,1),(0x8010020141013d,0x902,11,2,0,1),(0x8008008109013d,0x1102,11,1,0,2),(0x8002000901213d,0x4102,11,1,1,1),(0x8001000301053d,0x8102,11,2,0,1),(0x800080018101bd,0x10102,11,1,0,2),(0x8000200109013f,0x40102,11,1,1,1)] (by decide +kernel) ⟨n_517,n_518,n_519,n_520,n_521,n_522,n_523,n_524,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_526 : R 8 0x8040201101011f 0x302 11 2 0 1 := C 8 12 0x8040201101011f 0x302 11 2 0 1 [0xe0be191f8e38e38e05e38e362b81c6,0xc78e38d0ae09e16ce2e38d38e38e38,0x832d34d381ebe382aae0ae38878cb6,0x20e0a30eaaa3383b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_527 : R 8 0x8020080301011f 0x502 11 1 1 1 := C 8 12 0x8020080301011f 0x502 11 1 1 1 [0x1b1cf8307e38e3818de07e3834c14a,0xe0e338e09311378e38c78e09373447,0xa78bef2471d77e7e2be07c78e0d25d,0x7319f3e38e2a7b5e1f2757c9d4e5d7,0x9e9d93178e1cd493b3c2ae33c34e31,0xad245f1a12c5a5fbdc] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_528 : R 8 0x8010020141011f 0x902 11 2 0 1 := C 8 12 0x8010020141011f 0x902 11 2 0 1 [0x3cddb8e24e35e0ce1ad872b8e38146,0xe0c4b63b82b89ae8a6724c8dc386b4,0xe0ce38e0ee0c2b4934e2d930e36e0a,0xe38e09e381c728c3b8d382b8e07] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_529 : R 8 0x8008008109011f 0x1102 11 1 0 2 := C 8 12 0x8008008109011f 0x1102 11 1 0 2 [0x649e383eee311f8e38e05e38e38146,0x2f830ee38c711f8e05378e0e2b8278,0x34c4b81cce0e2f8178e0c2ae2b8d38,0x78e2b828b31a30a31c88d289e38cf8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_530 : R 8 0x8002000901211f 0x4102 11 1 1 1 := C 8 12 0x8002000901211f 0x4102 11 1 1 1 [0x2f4b78147e381851cae38e38e38189,0xe054c72ce2c6e381461ce19fcf0e22,0xcd3e3815138be334b4d24dad4782f3,0x18f70a28b5543ca1c63383b82b8e05,0x18ce07e381c72b8e053cf2c71a11d7,0x5867d38e0a1f81f83381cce38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_531 : R 8 0x8001000301051f 0x8102 11 2 0 1 := C 8 12 0x8001000301051f 0x8102 11 2 0 1 [0xe0b44f3b8b9e3cee0ce24386e38374,0xaf8346c533933de3732c9e05e05b73,0xd4e38dc6f1c531ed86c757068b81b5,0x1b63accf8c92cb61b2395770da6c32,0xc72e05af3e1f7f1c54c8d7f3e31bb8,0x39cdb090e2cdcf61b81641a231cdb8,0xe073da44be161f82cd1aebb3d9e330,0x4862f816470cba5cf33b8e38e05d96,0xe38392785e07e099245227b88b850e,0xf512e1e3ac88be0e30e30cb8e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_532 : R 8 0x8000800181019f 0x10102 11 1 0 2 := C 8 12 0x8000800181019f 0x10102 11 1 0 2 [0x74d2b81732a514d4b844ae0528d2c6,0xe2eb70e0c89589c8b0731c5de3814b,0x34a3b827825114b44d278449d4de05,0x24ce38896316cf534b2b8289e0ae09,0x4b84b8e0be3844d14ee0ae0ae05e38,0x3b81452f878aba4a8abf3d76d72d2a,0x2783092f82f0db6b4928b14a7b62ab,0x2f62cc24ed7630ee0ee1937834c34b,0x78c] (by decide +kernel)
private def n_533 : R 8 0x101011f 0x102 12 1 0 1 := S 8 0x101011f 0x102 12 1 0 1 55 (by decide) (by decide) [(0x8040201101011f,0x302,11,2,0,1),(0x8020080301011f,0x502,11,1,1,1),(0x8010020141011f,0x902,11,2,0,1),(0x8008008109011f,0x1102,11,1,0,2),(0x8002000901211f,0x4102,11,1,1,1),(0x8001000301051f,0x8102,11,2,0,1),(0x8000800181019f,0x10102,11,1,0,2)] (by decide +kernel) ⟨n_526,n_527,n_528,n_529,n_530,n_531,n_532,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_534 : R 8 0x1012591 0x108 12 1 0 1 := C 8 13 0x1012591 0x108 12 1 0 1 [0x157e0568214308b2cf14ce05241dc6,0x1780b81570963812782c2e092436cb,0xdcc04108be0e08144be0b042e14e02,0x78ee0c15e1430b7dc3e053f80d4142,0x2f82c10b85c12c214304e2c924331e,0x24c2412782c131e1422c9e1217724e,0x33724c14130525904e09638224330f,0xc92c1dd13150c53c114ee03dc23f7,0x15438327727714114b30c38c0c9141,0x38b3d42c168324edc9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_535 : R 8 0x1010593 0x108 12 1 0 1 := C 8 13 0x1010593 0x108 12 1 0 1 [0xe032cfdf847838c17814e4d114b246,0xb7e1238314b3e64833370f814fdce,0x489e0509dc6b54b178e38d383380cd,0x2780cc38f30314e0c92d62562c5e0e,0xd38243e09503e02e382c2177e0e24f,0x89338e38242e112f81433b80a9e38,0xcee1a376e03738383a119a609a0cb,0xe34e22302dcce023c33f850e24b71c,0xe162c2309938d0c30c252e0e0cc0a6,0xe1e782e1a2f834c2f85ce2c2143383,0x74c4b85b80b7e092f8177e38df8149,0xcce31e31d1e16fcac782df8e092db,0xd822454784c53b814cdb8e0214b3f7,0xe0217408c74cd42ab4dc927730b3b8,0xaa382d3714fd02dcfe057f7e0c2cf,0xc257808338e30caaa682caa32a392,0xe0b0f830c0b1e2f8ab2c226bc71178,0x6854782439ce3033c330508f302142,0xcb30e2c23b838b24b0c530954b152,0x3cc] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_536 : R 8 0x1094311 0x120 12 1 0 1 := C 8 13 0x1094311 0x120 12 1 0 1 [0x786e358f1d42e38bb245fd1fc7704a,0xd452c6df7302dc70851430851850c2,0x460830775b81813c608c54d18c35a,0xf4dcc1f80422c1157178042dc6183,0x2c68cc75dd6330d3062f8e38e0c085,0x1f81c7043e010b80831c1078e383f8,0x8ce024b808b378e38e38e11e38086,0x53430810c534d141e38178141] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_537 : R 8 0x3050911 0x180 12 1 0 1 := C 8 13 0x3050911 0x180 12 1 0 1 [0xe092b71b2737ab4b3205a78a58608d,0x1f7e0308ae05e0c086282143078dc1,0x3ca2821b71c60812823b808218a0f8,0x3ca306e3828a1cedd338fe06dca0cc,0x1780f7e0cdc62b63c25cadc6dc73ca,0x8924ce0938fe1de0fe0a0cc6c2249,0xe3817804a187e38e0c14c281df889d,0x14a1c9e07e06305df7df75a97c31f8,0xf828edc11851f73c5385e07dc1e38,0x28128730908ee0c078147e2fdb87d3,0x286e0a0f80c7e381423c745c38e0b8,0xe06309e38e333b808fe0ee013c53b8,0xd5124e3b8047e07081e065c318304c,0x3c3e16] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_538 : R 8 0x81412111 0x300 12 1 0 1 := C 8 13 0x81412111 0x300 12 1 0 1 [0xe06278e13e0f3f8d513b8e1518b077,0xa77071ca2492b82f8738289278306,0x2d731c30314b28a54c2953070c5278,0x1b854ee38e14338e0630b0422cb302,0x30b0b8e276c51920830890b8543445,0x38c2d30c66d70cc1493382c308938e,0x38b1c631d3d10f814c75c5032c2386,0x31c28124a1551420450461550832cc,0x2c62c5255e38e0f1f8447e05e03095,0xe05186338e38e111d11b830338be03,0xe062831781cc44ce06e031c314ae0c,0xc31e382f81ca0ccd0b0f82d5e383cb,0x2aa863831b682ca86] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_539 : R 8 0x2005018111 0x900 12 1 0 1 := C 8 13 0x2005018111 0x900 12 1 0 1 [0x3422782b8278e06e13315ccd4c9dc1,0xe353195f481665f389e2c4aee02e34,0xe382780b8309e0b386e1418c338e06,0x18e3381b73873861c638b08326050c,0xe0b382de0cdb28be3733833718c4ca,0xc2e032d408508927854b0f7e31c75,0x890b7dd41c508e5825f82ce2d7337,0x25c64de11153dc7e384f734c0ce185,0x14d0f7143df80b4453dc928d08918c,0x3380b71433053702ec807dc618d0c2,0x28328d5c7e3834d57814239be15cf8,0xe130b8b2b5147471c21cae0b0d770d,0xe13443e3708ee0d1cb37858238358a,0x2c338670530a34314e1430c9e09538,0x1786771756770ce28d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_540 : R 8 0x80041030111 0x2100 12 1 0 1 := C 8 13 0x80041030111 0x2100 12 1 0 1 [0xf86770f83f759ce153f8e0ddc1142,0xe0b5783cfe0b377e38e01e0ce0de38,0xe012dce0d0f81dc3f80cd3c9078e0f,0xe01df86cd6b82c3303e090d5338583,0xdf8df85890770f83074cb04d2c70f8,0x7170781c70cd043e38e0a1461cb253,0x45e380f834e832d8a3c5e05e38281,0xe380493b8baad89285e09e016cd6b8,0x6cb0f7e03df804a3521784b869338a,0x1b71412d91b70c6e12d8e1b81f80da,0x19775c2cbe0b0782c51b818e1855ce,0xe0de015cbe0d28350b5431cae38285,0x1c52c75cd48b14548f0781dce15357,0x1788055f7045838dd50553ca501e1c,0xa2ccaec4cbf680c738e07572cb6589,0x2b2e360dcab1ab2c8abacaa1cafe20,0xe05378041289305e38c38cb8dacc1b,0xe01141e0d281e05345a1d345286e17,0x14d2c714504de37ccea2e8265a6c36,0xc0ee2adb438c3f738fdce3f80ca2d4,0xd38d38e0c1b606ec30394e37a35a30,0x278e09346e38bb81a12efcb2ab8caf,0x1d2e0a0cce031b8c2cb2ec8d2acd38,0x8c3dcf5835f730a34c38c1b8c78d0f,0x178e38738e145b71b8343e061762b8,0xe030cbe382c6178df825a48a3b8e38,0x20] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_541 : R 8 0x400101050111 0x4100 12 0 1 1 := C 8 13 0x400101050111 0x4100 12 0 1 1 [0x1c51412f8e38dc328e4785b8285086,0x1c22ce2d13c22b8e381412812b8d83,0xe3734538a14a1d1e0d142e22445e38,0x1c528a2cb17728ae2f1f628214244e,0xe38e11177e0d0f7e0924b277e01e02,0xe0c5f74784450f86cf1f7e38e03443,0x178c9acf8e1be1770717830b0ccb2f,0xcf85de3b8e02241e38e031f8e38e38,0x44e3cee16309df830fe030b83f82d1,0x69b38a0b814c5b73021432b70d1dc2,0x7c31cce052c330b338dc13384c138c,0xd0a243e050b86f7e31df81f6e38e38,0xdb78aad7714c5b12b5c30db8cb8143,0xdf7283dc33b72c508514a7b4c38043,0x4c31511c327868938138ee2c68c28e,0x34a7430dbb228aae03de22b404e4c5,0xb343071ca287077e22d38a81e05683,0xc30c6c2782b7df77b1b2fdf0bcc70c,0x31c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_542 : R 8 0x2000401090111 0x8100 12 1 0 1 := C 8 13 0x2000401090111 0x8100 12 1 0 1 [0x24de32c0de2be2ee38e382d1377042,0x305e0ce38b76e38e34e09e11bb5e11,0xe385cd0f7e1c0cb178dcd1c3e28d38,0xe1a0c53574977113577112cb70ce15,0x356e11643355378e0fe11dc52c550c,0xdcde240cbe381c91f5d8be0fe0bdf7,0x27704d04bdc62b8e122831785eabc7,0x377045df8e0944ddc12860462b70cb,0xc34780df44c047df81783d130d3cc,0xe01e01e0a2b82c3e0d046dc958544d,0x34504d2c70c5e0118b2c114a7d7386,0x58c1c50780cad45c8a5cd1cb1472b8,0xe2fb81df8e16aca5f848d1d648adc3,0x1b804de381f824118ae032acace1b4,0x338a18a046147] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_543 : R 8 0x10001001110111 0x10100 12 0 0 2 := C 8 13 0x10001001110111 0x10100 12 0 0 2 [0xc78ba24aad75ca6bb8e0dd528b2d82,0x8a2b9ee382c12f82c15967b7df84ad,0x25330f5552d555545534358c5ae89a,0x54d14f15504b045e0d2cd3cf2f8dd1,0x7b7e387b837869a49d478e01df8541,0xe227925b8e12e1ee1ec894cd078492,0xd86d8a1b8185e0b18a0461431eb347,0x38e9a2cb679238ae0de37ab89a68b2,0xc011571eb178581267845a755b21b6,0xe35d72e07b0ae30df1c38745bf8df1,0x14649228659604a59658a1a22b82b7,0x885caecaacb6341dd569244b6cde01,0xd86e1b0d5b8198a3a28a2e16e1e9b2,0x5a6db2e0bd9dccb15a28534b15ae0a,0x38e28a3b2cb6da62c91c5e1e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_544 : R 8 0x80004001219351 0x20108 11 2 0 1 := C 8 12 0x80004001219351 0x20108 11 2 0 1 [0x7f8294e3838de0b1410f8e012b8142,0x5f2c71632cd3b044ecf3db128338b,0x7e012ca14d538] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_545 : R 8 0x80004001211359 0x20108 11 2 0 1 := C 8 12 0x80004001211359 0x20108 11 2 0 1 [0x5ca45a29114104ae380450783851c2,0xc0b04ee380781f82c569a28a34b178,0x1cf14d3782da3851cee38e11e05d38,0x28de0a1c51d33763789072cd28ae05,0x11] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_546 : R 8 0x80004001254551 0x20110 11 1 0 2 := C 8 12 0x80004001254551 0x20110 11 1 0 2 [0x32c52ccb8e1c34be0c2f84cde0b043,0x34be0b08fe38e0230b3785d130b278,0x24175ae053450b8e013022c1338e0f,0x78742514475178e1325b5192450b8,0x81e072420780b87973d4] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_547 : R 8 0x80004001214555 0x20110 11 1 0 2 := C 8 12 0x80004001214555 0x20110 11 1 0 2 [0x52ccb80783174533c1e1430de012c3,0x34ce12378e3830be1368fe13341312,0x2c13f8e3848c378278e383383f83f8,0xe38e1a2f82f8512e38305e38049178,0x78e0b1c56934b824be05052275e14,0x305478b78e2e9e4c76e38e381782c5,0x68f15a46b7c51f83f87140781c5e1c,0xb64c307e9d49e09d491f830f452178,0x4a8c2914c6a1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_548 : R 8 0x80004009312151 0x20180 11 2 0 1 := C 8 12 0x80004009312151 0x20180 11 2 0 1 [0xce28b3ca44e28b382e383f8e0e241,0xe190b82c32b83f825a14f68b0b8e0c,0x4439432c730e1d12b8242e1d09a647,0x1317828b4c324f28268528b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_549 : R 8 0x8000c011230151 0x20900 11 2 0 1 := C 8 12 0x8000c011230151 0x20900 11 2 0 1 [0x68a3b4483e0a28728e0f8178e01242,0xb751ccb0a2782c9b2ec03d2228a69a,0xd4b8edb6d8ec03bb3396d96db8b70,0x1490f6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_550 : R 8 0x80044041250151 0x21100 11 1 0 2 := C 8 12 0x80044041250151 0x21100 11 1 0 2 [0x68e2b804e28f3852961782ca2450c2,0xe387c91c5e0f2d7e01e03278e380f8,0xc01287e0124ee3864de0714714f659,0x4e07536e681694e055385b0d78e38,0x2c5e01e05e03e14b32078e0b0f8db2,0x1c36b8e03316538681e1a3165383c5,0x1a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_551 : R 8 0x80204101290151 0x22100 11 2 0 1 := C 8 12 0x80204101290151 0x22100 11 2 0 1 [0x3cc48734ae38e38e0904e245e38042,0xbeeab830c6b60c1e1c3b639cd8e70a,0x38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_552 : R 8 0x81004401310151 0x24100 11 1 1 1 := C 8 12 0x81004401310151 0x24100 11 1 1 1 [0x24fe1e39968a29e0c904328ee0a142,0xe03e0ce05e3814a28e3b83f87b839a,0x68ce2acb41452ac28aca02b64aed43,0xd72e012b52aa14c2b80782b870e14c,0x58130ee1f5ebdb3] (by decide +kernel)
private def n_553 : R 8 0x80004001210111 0x20100 12 1 0 1 := S 8 0x80004001210111 0x20100 12 1 0 1 6 (by decide) (by decide) [(0x80004001219351,0x20108,11,2,0,1),(0x80004001211359,0x20108,11,2,0,1),(0x80004001254551,0x20110,11,1,0,2),(0x80004001214555,0x20110,11,1,0,2),(0x80004009312151,0x20180,11,2,0,1),(0x8000c011230151,0x20900,11,2,0,1),(0x80044041250151,0x21100,11,1,0,2),(0x80204101290151,0x22100,11,2,0,1),(0x81004401310151,0x24100,11,1,1,1)] (by decide +kernel) ⟨n_544,n_545,n_546,n_547,n_548,n_549,n_550,n_551,n_552,trivial⟩
private def n_554 : R 8 0x1010101 0x100 13 0 0 1 := S 8 0x1010101 0x100 13 0 0 1 4 (by decide) (by decide) [(0x10101f1,0x102,12,1,0,1),(0x1010179,0x102,12,1,0,1),(0x101013d,0x102,12,1,0,1),(0x101011f,0x102,12,1,0,1),(0x1012591,0x108,12,1,0,1),(0x1010593,0x108,12,1,0,1),(0x1094311,0x120,12,1,0,1),(0x3050911,0x180,12,1,0,1),(0x81412111,0x300,12,1,0,1),(0x2005018111,0x900,12,1,0,1),(0x80041030111,0x2100,12,1,0,1),(0x400101050111,0x4100,12,0,1,1),(0x2000401090111,0x8100,12,1,0,1),(0x10001001110111,0x10100,12,0,0,2),(0x80004001210111,0x20100,12,1,0,1)] (by decide +kernel) ⟨n_507,n_516,n_525,n_533,n_534,n_535,n_536,n_537,n_538,n_539,n_540,n_541,n_542,n_543,n_553,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_555 : R 9 0x8020080a040201 0x600 12 1 1 0 := C 9 13 0x8020080a040201 0x600 12 1 1 0 [0xe384e9acae38078e0b9e7e01e0dcc3,0xe357759e9378d4234b3f82e9d712c2,0xe0d07335d36974b9e92c1867871db0,0x551315e0de38e0d1b8e0c7e7e0cd38,0xd4d34b50d329d71acd3e934ae214cc,0x1813ddd6f2dd7759c1e1dd71e063e9,0xd6f2eb078c2fc38db8e30c71864878,0x346ccde2aadd3487c72f88671cb069,0x321c78e38378e27e0ce21e2be29e38,0x1cde381a1871bf8778ab5c7819d3cf,0x33814d28d285e0d2382ebaf11f2c71,0x8ba5522754236ac2fe36d75c78c4e,0x4cf195d02861573a69cf8cc8cc6204,0xa4f13855d4f8871cf81381025e1e08,0x10810fe383c6e0420be38e043c6634,0x308e042d03c608854ce0f2c22cee06,0xe0ae13ccc38e10a2cfe0fe0b2b82f8,0x2b8094378284e02e042b8586141e06,0x8168163424e77df76774dcf818d804,0x10d5b860c17861730d286138e052ab,0x30830238c5c5078cd7cd3e0e345238,0x75de0e5cb30ce10438e0c1423733c4,0xcc714d348e0b1b8e0508f3782cd2c4,0x2f814204f7563075d63071cd5551cb,0x2b8182155205acd37334518c34670c,0x3b8e0c2cd1ebe38a4fe0430f8975ce,0x54414414d34828b34d58b28454d10b,0x2054c858b14619718534c0812c5178,0xe0fe3833810c178d473b82043021b8,0xe21c2e9f1d46e072c72c738c3b8304,0x36ea71d451cf61d6b87e1c5abb1e2a,0x1c50b8a5f86acf3c785781c65c8345,0x18c0963e23b8307e02e0b54d302105,0xbcf18c18d7732c47732c51f834d188,0x2c65c7e0e2c7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_556 : R 9 0x80100208440279 0xa02 11 3 0 0 := C 9 12 0x80100208440279 0xa02 11 3 0 0 [0x2b82de38fe3838be35e384d3e0a202,0x4cbe38e07238608e3830cc90338e38,0xe0b233d51e0a2f8e3804ce0ce3630a,0x2b807344c2078f33c1e17e27078773,0xce9e38e2ba4de38441238] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_557 : R 9 0x8010020844023d 0xa02 11 3 0 0 := C 9 12 0x8010020844023d 0xa02 11 3 0 0 [0xe0878ee38234974e38af3e38e38046,0x9f8e0f3883c7078e0ce0ae0a78ee38,0xc08307c4c333e38e1c33664d207e2f,0x38e083b82ce28ae10e38e1a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_558 : R 9 0x8010020844021f 0xa02 11 3 0 0 := C 9 12 0x8010020844021f 0xa02 11 3 0 0 [0xd0ce0ee38238e383f844ee38e38146,0x2052f844c207e08c1e8b07b8cb87b3,0xaa891e324d3614d35de0da4dcc52f8,0x207e30e26e30e36aaed38ccf347ab8,0x34bb8c0de0c145] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_559 : R 9 0x801002084402ab 0xa04 11 2 1 0 := C 9 12 0x801002084402ab 0xa04 11 2 1 0 [0x1110b8e0de0d2388084cb20c10f346,0xe0be0b284e38238088308138e0c08e,0x344e36e0b284e0c08c3f1d8a288202,0xa222d36138] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_560 : R 9 0x80100208448a89 0xa10 11 2 0 1 := C 9 12 0x80100208448a89 0xa10 11 2 0 1 [0xe3809119c14ee0640c082e11710141,0x4784cde025cde38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_561 : R 9 0x80100209460609 0xa80 11 3 0 0 := C 9 12 0x80100209460609 0xa80 11 3 0 0 [0x202e38e0138c78c34e10e30c350087,0x5d0397042144885706385072438360,0xe0d10175d5dd757e0408e3882c610e,0x75d5c630215910204e38ce02145] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_562 : R 9 0x80140228450209 0x2a00 11 3 0 0 := C 9 12 0x80140228450209 0x2a00 11 3 0 0 [0x5ce4783e23b8e05093e11205088181,0x1471423c53cd3c75d52f83d7211448,0xc847b8c38a29d71ada7b8e2d138c36,0xe044ca] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_563 : R 9 0x80300288460209 0x4a00 11 2 1 0 := C 9 12 0x80300288460209 0x4a00 11 2 1 0 [0x348188088182e0b197e0c18ee02141,0xe0408b102e082041634cf2384d9147,0xbe7c31e1974810520277874565de06,0x1cc5cc5cf302178e023c71cb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_564 : R 9 0x88100a084c0209 0x10a00 11 2 0 1 := C 9 12 0x88100a084c0209 0x10a00 11 2 0 1 [0x1c714de021c5e0c08c306e08e06141,0xd4e1c25d9e0f5c208f1c5bcc18e3c5,0x6750b876f085d31922d2dc6d76faab,0xd6de2b8abbf40857efb5f56f10d567,0x5f89e7d66da7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_565 : R 9 0xc0102208540209 0x20a00 11 3 0 0 := C 9 12 0xc0102208540209 0x20a00 11 3 0 0 [0xe22e34d0a3b81d314c1781f8e0c042,0x147e38e0504a1c11b874138e046284,0xe3828d30c30522214e106285141204,0xe08e0ee0de01044334e0d04d04c105,0x5c51b51473f85c61051082014414c7,0xca7e29] (by decide +kernel)
private def n_566 : R 9 0x80100208440201 0xa00 12 2 0 0 := S 9 0x80100208440201 0xa00 12 2 0 0 3 (by decide) (by decide) [(0x80100208440279,0xa02,11,3,0,0),(0x8010020844023d,0xa02,11,3,0,0),(0x8010020844021f,0xa02,11,3,0,0),(0x801002084402ab,0xa04,11,2,1,0),(0x80100208448a89,0xa10,11,2,0,1),(0x80100209460609,0xa80,11,3,0,0),(0x80140228450209,0x2a00,11,3,0,0),(0x80300288460209,0x4a00,11,2,1,0),(0x88100a084c0209,0x10a00,11,2,0,1),(0xc0102208540209,0x20a00,11,3,0,0)] (by decide +kernel) ⟨n_556,n_557,n_558,n_559,n_560,n_561,n_562,n_563,n_564,n_565,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_567 : R 9 0x800800880c0201 0x1200 12 1 0 1 := C 9 13 0x800800880c0201 0x1200 12 1 0 1 [0x54d3550cd37828b28e343e0e0c4047,0x7804d04b5782cb04de38081e010d5,0x20ab4d2f23d7ccd58220228d08ce0a,0xe063383c238a34f378e0be38e38184,0xa342f840a0b8e152381b8288e0c348,0x18d238e062cd2f83780b2b8d286215,0xe113052011912383d140d38240628d,0xe38e152c2e1514b18e30be062f8155,0xf32f8e08151e033f59f844b2f8385,0x5c5183a5d20575d3ddbf39e92039c5,0xe020451821410812c114c057211148,0x2f820b30660608d2cb2d10850dd74c,0xe1d1462022c818854237820518c3cf,0x15de0e15060d441e0c14874b14ee05,0xe29d44e38e14e0413850e738e38682,0x1b810137814ad0a88a3c607854dce9,0xca238e0b2b81963d0686205341185,0x183106e170c22f80cbe026883782b8,0x4dc4f2cde0ae010420e53e53cd34d,0x5f8e0614820614da73e0fe3828b399,0x104078e0b1191015d1a4b3cb9f3e0f,0x14504e288e0514114504507810504d,0x2f828f2c534185d799c32bb5bb2d73,0xe0d3c4e385573b8405e213f8e06e08,0xb739f53435e12c3e042f8e04e0d0f8,0xdb314d34d0c82ed9f3] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_568 : R 9 0x8004002805021f 0x2202 11 3 0 0 := C 9 12 0x8004002805021f 0x2202 11 3 0 0 [0x288e38e0ee11e36c352cde38e0d146,0x2cf54b3cd8d12c72ca51ce0732268c,0xccccb65782051f8d0ac591784cbe23,0x7aedb820a14731a69828ce18d2d60c,0x14daebe38b59e11378e0c20ce0f14b,0x2d52a0308e38d74e381782051f8330,0xb73af8cf52382d5e2730d478] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_569 : R 9 0x800400280502ab 0x2204 11 2 1 0 := C 9 12 0x800400280502ab 0x2204 11 2 1 0 [0x34a104e0c44f2d13f85512d144f342,0x19118a3113c428634670629310a184,0x18421454a1081081b860418f44b20a,0xc3221154c54a21f288] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_570 : R 9 0x80040028050693 0x2208 11 3 0 0 := C 9 12 0x80040028050693 0x2208 11 3 0 0 [0x60f14e08518d3c53c52c3e060cd148,0x2d82c23021952c50cc2c30863c318c,0x11] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_571 : R 9 0x800400280d2283 0x2240 11 2 1 0 := C 9 12 0x800400280d2283 0x2240 11 2 1 0 [0xc8b47868f20e2f861c548e38e08085,0xe0b28f338bf87f4e0cd781b8e15591,0x3970cf1040dc50411508c38b8d12c6,0xcb0c2e040f819718a0f818c0f830a,0x20b0cf2cf2cce0f2032025f8302542,0x385f85cf3cb38fe0e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_572 : R 9 0x80040028458303 0x2280 11 3 0 0 := C 9 12 0x80040028458303 0x2280 11 3 0 0 [0xe063452d515a0c41f6c1830ae38182,0x18a4512ca1b844b28614730c28a104,0xc1b830b2ca1c36842cc3442cb144] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_573 : R 9 0x800400a8250a03 0x2600 11 2 1 0 := C 9 12 0x800400a8250a03 0x2600 11 2 1 0 [0x4433cf14f0c328ae022821f80c51cd,0x3c34513c31c345744f083e03e02e0c,0x7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_574 : R 9 0x80040428851203 0x2a00 11 3 0 0 := C 9 12 0x80040428851203 0x2a00 11 3 0 0 [0xb860420310a1cb59a2080d810328d,0x10544f2cf0c51512d61c3e380f0e06,0x138385e38478e3608308b3cb0cf0f8,0xb1f8e0e138085bb50f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_575 : R 9 0x8004202a052203 0x3200 11 2 0 1 := C 9 12 0x8004202a052203 0x3200 11 2 0 1 [0x44f2382f87f1e35e3838ae38e0f083,0x2b83382b83b82b8e0630f2c7e38a78,0xe0214f3f8cebe38e07e1cc38e081f8,0x204e1538e1084442b8184e02e38204,0x3f81930b818c54f3cee383952f83c4,0x5510844441cf30be0c085e0a30c142,0x16104155505155] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_576 : R 9 0x82040228070203 0x12200 11 2 0 1 := C 9 12 0x82040228070203 0x12200 11 2 0 1 [0xe384ccc0aa6fb762022822c808b343,0x334d162cfd473cb378c30b78215e38,0x9785f5bcd0b8378105c0aa6fb761b6,0x34230410b2cce083c21055423d308d,0xe1712d1cb38710a] (by decide +kernel)
private def n_577 : R 9 0x80040028050201 0x2200 12 2 0 0 := S 9 0x80040028050201 0x2200 12 2 0 0 1 (by decide) (by decide) [(0x8004002805021f,0x2202,11,3,0,0),(0x800400280502ab,0x2204,11,2,1,0),(0x80040028050693,0x2208,11,3,0,0),(0x800400280d2283,0x2240,11,2,1,0),(0x80040028458303,0x2280,11,3,0,0),(0x800400a8250a03,0x2600,11,2,1,0),(0x80040428851203,0x2a00,11,3,0,0),(0x8004202a052203,0x3200,11,2,0,1),(0x82040228070203,0x12200,11,2,0,1)] (by decide +kernel) ⟨n_568,n_569,n_570,n_571,n_572,n_573,n_574,n_575,n_576,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_578 : R 9 0x8001000a04061f 0x8202 11 3 0 0 := C 9 12 0x8001000a04061f 0x8202 11 3 0 0 [0xe0f23814815034c1c534530ee0d1c6,0x14d5a17f1e3337838ce1020f345238,0x2383f8207d313f81784073f814f30b,0x3f8e2cd083381733c534b30da9a338,0x30d30fd261d0d33d901d01cd3ec385,0x3c57b2c5fc7334d17337814734de38,0x32c30c73af3b8d345] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_579 : R 9 0x8001000a0406ab 0x8204 11 2 1 0 := C 9 12 0x8001000a0406ab 0x8204 11 2 1 0 [0x344e1347844d30f20e113e13378086,0x8d3cbe13238e02e04e10238e04e08,0xc56a71d8f44b3cd3382cee38238138,0x4cd44e553351e3844f404208a71d73,0x10fe3810f40c0849c458430260230e,0x4c84783ce1383444045554dc38e338,0x2e3e13f0cb070fbb4ad1e08] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_580 : R 9 0x8001000a050e43 0x8220 11 3 0 0 := C 9 12 0x8001000a050e43 0x8220 11 3 0 0 [0xdc70d30d953e111183383cc34f207,0x14220c08fe0c20d10c10c451e38303,0x1083532083c40f830fe0de13] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_581 : R 9 0x8001000a0c2683 0x8240 11 2 1 0 := C 9 12 0x8001000a0c2683 0x8240 11 2 1 0 [0xe14e14e0c23838ce38e38238478083,0xe383f8e38338e0819c3332f8db8e34,0xe043cf3f83911150857add383f820c,0x19718e2f8546e38438e0f184182178,0xe0518ce38121e389e1c6b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_582 : R 9 0x8001000a448703 0x8280 11 3 0 0 := C 9 12 0x8001000a448703 0x8280 11 3 0 0 [0xbf8e100b33102f80b84d1e3830b0c7,0x302406406e0438e44c37856ec5d574,0x10308d3842cd10c60ce0638e338e38,0x387c218608540440b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_583 : R 9 0x8001008a240e03 0x8600 11 2 1 0 := C 9 12 0x8001008a240e03 0x8600 11 2 1 0 [0x4cf347e0e3c71d3e074f8e27d07343,0x3843453cf84c156e021cde0ee0634e,0x3c51d0e384d0204bf8d473f820244d,0xe061f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_584 : R 9 0x8001040a841603 0x8a00 11 3 0 0 := C 9 12 0x8001040a841603 0x8a00 11 3 0 0 [0xe101cb5901c20c60c318714344b10d,0xe232c4e1d2f8e382cee1d20b1c7208,0x4f80b8e085485ac7b80847b8204e18,0x4f4d32e309f4e08e08196e0843822b,0xe033d63d858fe040d03cfe062d6083,0x2c44032180d619068b7161237f8845,0x803c8410f3d4182e043843860b83c7,0xe382075a0] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_585 : R 9 0x8009002a048603 0xc200 11 2 1 0 := C 9 12 0x8009002a048603 0xc200 11 2 1 0 [0x3513380b808c08b0cc0c308e0d1107,0x95586f4cb18d2ce44d08d7904c8c55,0x4f84cb1100cde1034810b3442c314d,0xe13e1018d0cd34b4781430c5857e15,0x4c80c32050cde0410d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_586 : R 9 0x8201020a060603 0x18200 11 2 0 1 := C 9 12 0x8201020a060603 0x18200 11 2 0 1 [0x2cbd73e0e41dd7330833856dd0d0c4,0x9d40833830e5f6e35e275cd1edd73,0x2cc34ce0e2cd7cb23830b402238e10,0x5c7db8cf51c81ce18818d34d238e0c,0x3163b8e0717820c2d01cf38e1e51a7,0x14d0cd30d2021833961850f8178] (by decide +kernel)
private def n_587 : R 9 0x8001000a040601 0x8200 12 2 0 0 := S 9 0x8001000a040601 0x8200 12 2 0 0 1 (by decide) (by decide) [(0x8001000a04061f,0x8202,11,3,0,0),(0x8001000a0406ab,0x8204,11,2,1,0),(0x8001000a050e43,0x8220,11,3,0,0),(0x8001000a0c2683,0x8240,11,2,1,0),(0x8001000a448703,0x8280,11,3,0,0),(0x8001008a240e03,0x8600,11,2,1,0),(0x8001040a841603,0x8a00,11,3,0,0),(0x8009002a048603,0xc200,11,2,1,0),(0x8201020a060603,0x18200,11,2,0,1)] (by decide +kernel) ⟨n_578,n_579,n_580,n_581,n_582,n_583,n_584,n_585,n_586,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_588 : R 9 0x8000800884029f 0x10202 11 2 0 1 := C 9 12 0x8000800884029f 0x10202 11 2 0 1 [0xb7547839564b7eb2f83cb378e38146,0x38a17821186314814dbcee35e0d2d1,0x35014d2b82f82cd148acfacf44f44f,0xe1e3f82a0ccbe0b4cf33828b34a44b,0xd36d3840de36ab2e0a33372ce383f2,0x86f748175bdf3cf2c814db2b14bd50,0x335e1e836d0520514fbdecf31482a1,0xe2c14d158e10598e105883f83cce0c,0x3b820c3a2e362f630c2b8e08178e2b,0xdb8e10e082cb3edbef8f88c51512e2,0xb6dadf2f5acf31fe3282c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_589 : R 9 0x80008008850ac3 0x10220 11 2 0 1 := C 9 12 0x80008008850ac3 0x10220 11 2 0 1 [0x34fe0850d4782183b8e08861378284,0x44808a34514220d1433f078e8ce32b,0xa6dd480880832b82b820d338383708,0x30520f17814f20d2b8e3830308a570,0x8e3cf3ac5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_590 : R 9 0x80008008c48383 0x10280 11 2 0 1 := C 9 12 0x80008008c48383 0x10280 11 2 0 1 [0xe3808c3b1e0a44228e40d2b828c2c3,0x3381913614d133838ce0628be0ee0e,0x13830b1461061111531581823b8daa,0x841952c464b2b870b1022c52c6286,0x1d64a442] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_591 : R 9 0x80008088a40a83 0x10600 11 1 1 1 := C 9 12 0x80008088a40a83 0x10600 11 1 1 1 [0x3e5cccdadb65d7830a238e38402443,0x3a174fcf5b788483b8e0808fe0a3cd,0x451c482b144d45045923818f3f3773,0x762e1a808e2baf5e3808d14fe36288,0x1851444423c644d3cd60c34519d378,0x8fbc23d9e187453ce104165d8d3d3,0x8fe38e34a51e0d459ce18618f830a,0xa] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_592 : R 9 0x8000a00a842283 0x11200 11 1 0 2 := C 9 12 0x8000a00a842283 0x11200 11 1 0 2 [0x4634f3e0a4d031131fe1f4ef08b3c3,0x8e128818b3f87787518d3c55ae37df,0xcd50b83043d17517518d340c4558d5,0x144088e1118614610f3061532c416f,0xadd3f808c2e341d30418f1931a3282,0x454a11d84badd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_593 : R 9 0x80088028848283 0x14200 11 1 1 1 := C 9 12 0x80088028848283 0x14200 11 1 1 1 [0xd8310d2f134d16ec0b34dc453610f5,0xd9fc4d8d1bcc08c18534d1698dc36e,0xaad96cc29d2ccac299d2ee25d38b70,0x44d151e30cf2c0c182d38306144bb0,0xbdf295a9f2cb3434f8461843cd1c11,0xb1151ab0aa6c234513430ec8f8db0,0xc6d343e33138283378182cdf7d3c78,0x10d148c63c0bbcc3515422133552c3,0x870971476b437dfccba430c60cd34c,0xbef874b6fd2f469cf0c55] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_594 : R 9 0x80408088850283 0x18200 11 2 0 1 := C 9 12 0x80408088850283 0x18200 11 2 0 1 [0xe023963382f8e0244de02e0dd0b283,0xac2096333ccbe16776d3874b3700a2,0x34acd1e11931346b32d788abb308a2,0x2c4e0820d2f32b8c4b34ba7364c2c8,0x10a3c644d2cf08b14234f353e31e15,0x4cae31cf8c732cee384f108b111214,0x20b4cd2c62824cb18e] (by decide +kernel)
private def n_595 : R 9 0x80008008840281 0x10200 12 1 0 1 := S 9 0x80008008840281 0x10200 12 1 0 1 1 (by decide) (by decide) [(0x8000800884029f,0x10202,11,2,0,1),(0x80008008850ac3,0x10220,11,2,0,1),(0x80008008c48383,0x10280,11,2,0,1),(0x80008088a40a83,0x10600,11,1,1,1),(0x8000a00a842283,0x11200,11,1,0,2),(0x80088028848283,0x14200,11,1,1,1),(0x80408088850283,0x18200,11,2,0,1)] (by decide +kernel) ⟨n_588,n_589,n_590,n_591,n_592,n_593,n_594,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_596 : R 9 0x80004008240211 0x20200 12 2 0 0 := C 9 13 0x80004008240211 0x20200 12 2 0 0 [0x60be3844de0d2f834ce38e0c448183,0x88e382c223828be3834c611e0f478,0xe0be0a08d2f82b8e1420230d3cb353,0x28c2cf3382824d47f84c8e0b3cde17,0x238308cd82b84083cc8943087ee20c,0x31638a2883cbe0a3cb41a20a0b8638,0x14d2b840a04ce0a18220838a60a688,0x641e2c1a064121d20614815814818a,0x20518de38357e177d3448201281205,0x41e383c2e021a934be0be0b30e146,0x68ce0d43831418707804e3171f81f8,0x3821c82c2341e072c83783460941b6,0x2871991820822ca44b1c51c7178281,0x8a14a2822821c76b84ce085890453,0x7872014c150a20b1861503d828f346,0x2d41563782811b8d5f1852f81cd2c5,0x30204a2813862065cb0451c7218581,0x20d1480781f86012c538504234134a,0x4a042538e0d0785ca21e605341445,0x3026981450423822981c2282e16382,0x147e073082cd28133830fe07286081,0x453850481c52ca04634719d1c6178,0x5cb1ca18be19d8be05e387481dd1c5,0x18d145185d3534708234208a141e38,0xdb8d30acbc75e0b1e12f5182178085,0x146b4a2c7e0ae0ab4b1e2d21e34d2a,0xd4d19787534d5ce2cd2ca08528614a,0x14ae0d08c38e08a1c630c2021c65e1,0xe0a185346] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_597 : R 9 0x800020080c0203 0x40200 12 1 1 0 := C 9 13 0x800020080c0203 0x40200 12 1 1 0 [0xe3808ae0738a238207e38e0ae022c3,0x65934fe35e38087e3828de0e299347,0x3f3aabd4de38e0e1f8e0f28d091361,0x3c838818c1f837844fe383f8e311f8,0xe38e382382c6e0e6b485144b2f8e38,0x3387ca2382b8e08e0640a2ca34b2cf,0xe38db8e38191e0be19e0b34c2b8e0b,0x28a18de352c830c19020628d2d0878,0x30613808574b8782f81afbcbe0828e,0xe383b8e08e04e0860c438e102b81b8,0xe3813839019ae178c8e062383b8504,0x2820b86500b838651934228e382382,0xe1534854c384e15351e0a54c378382,0x10ee0864535d38fe0de0be0c542347,0x645e0413808d2cf64d10d144545e02,0x2823385383382c41d01b809930f18f,0x54fe0ee3864be38e3808be0ce0c3f8,0x3df1383cb77838b74f64519540411d,0xe0428f3f8110e0418230f102185e1f,0x1b82b8e04282102547e0414d2c22ce,0x14c19521d545e0518808f30513854c,0x60acf52c73c7338107e0f2f81f83cb,0xe38e11e113f835534ae02104e0444b,0xe38e0578b44708d08f1cde053cde0b,0xe053c85d744be0220538b4513cf347,0x34d3c578c3023cd286e0208214d1cd,0x2f82e728b34764f54708f2c51cd148,0x14e18b0972c5e0f64de0bd78cf8e0e,0x1b810fe38142308e06206097e02e06,0x434de023d95c43573452d0] (by decide +kernel)
private def n_598 : R 9 0x8040201 0x200 13 1 0 0 := S 9 0x8040201 0x200 13 1 0 0 55 (by decide) (by decide) [(0x8020080a040201,0x600,12,1,1,0),(0x80100208440201,0xa00,12,2,0,0),(0x800800880c0201,0x1200,12,1,0,1),(0x80040028050201,0x2200,12,2,0,0),(0x8001000a040601,0x8200,12,2,0,0),(0x80008008840281,0x10200,12,1,0,1),(0x80004008240211,0x20200,12,2,0,0),(0x800020080c0203,0x40200,12,1,1,0)] (by decide +kernel) ⟨n_555,n_566,n_567,n_577,n_587,n_595,n_596,n_597,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_599 : R 10 0x401007c1 0x402 12 1 1 0 := C 10 13 0x401007c1 0x402 12 1 1 0 [0x30134308d0cc05cc81081d10d8c137,0x945042301103338cf8a0304c0830b8,0xc21180923c234e0c4e050421013c5,0x14414e60430f0c25434c408b0c2142,0x812c50560960c13030c12c24c3302,0x14e38fe0b0c13920cb0c117804c08c,0xe03d7434b30ee381500c50522d92c1,0x4015c12c339bd430f80454854050f5,0x36c58c0cc15030d4450d01433cf38e,0xd0e338438302178e05e0310db38705,0x14b08f2f808b2d60d73c23ce3d862d,0x38e0e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_600 : R 10 0x401005e1 0x402 12 1 1 0 := C 10 13 0x401005e1 0x402 12 1 1 0 [0xd50c10b25c32c30b40830c32c1dc4,0xdcc813b44363370c168b0c2303055,0x70d32ee38738e02e0d06508e050402,0x913893333ce542250e160f8582bb8,0x6d24d1603dd00f530e583e11338378,0x2c10b860e08b6020813dc64265944e,0x89250e3830324e2783032f839144b,0x42310e2b618cf80d14110c238344c,0xc1dc1df70cb0cee01242dc12cd043,0x2c3383078c754c92c10b830260d338,0x395e0b0cce0be0b383e0be0e0b8311,0x93063830e08b08c04b08304ed8cdf5,0x8d3033152d8e03e3808c2d8383332,0xf7343dcc0f804b07730304d2ce0f7,0x3ce078383812da048104e34b302e09,0x2ce3b830b0432cbe0e07844e0c90d2,0x3414033b30cd2cb0c3350278681313,0x4e0cce03bf189040e0430ec62fdad,0x3815f85d8273489d4ee012c90785f8,0x4d34b04db1831c25030d04d311383,0xe3640c2cc0513ce2cd2ce] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_601 : R 10 0x80100240500555 0xc04 11 1 2 0 := C 10 12 0x80100240500555 0xc04 11 1 2 0 [0x3cbe09178e382cedb81cce38e380c1,0xe0f1c5e1f0f839240de050ce3092c3,0xe10278e0ce090f83383091c3e0be0c,0xd85338449483276e0725c30f14c4c7,0xe120c7ae2e22aeb9abe26e38e26d09,0x347910e0c8b6baabdc1d9e12bd2349,0xc73e17931438daa31c31c3269a680b,0x38611e03ba0cb8c31c24e35] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_602 : R 10 0x800800c0180555 0x1404 11 0 2 1 := C 10 12 0x800800c0180555 0x1404 11 0 2 1 [0x38ee12338e0e34ce0e3b835be0c403,0x2dbe101c171b43830be1014e178378,0x60172ec6fdb8bf83c714138d1c11c5,0xce7b786afcc930f247e3304b1783b8,0xbf8e36] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_603 : R 10 0x80040060110555 0x2404 11 1 2 0 := C 10 12 0x80040060110555 0x2404 11 1 2 0 [0x2c39350f83cb7381f8e0f3f82ce045,0xe38e111f8e0c3f8c4fd783f81c760e,0x38e5d1c26383e36e381f83cee381d1,0xe152df2d22f8e121ce5531f8316058,0xe1260d0784c96c93090cbe072f8478,0xc9a24748c3470f8241e12e073781c1,0x452455e382431d20c12c1d923431f8,0x587e12383e0e3ccd890cf24b0581c1,0x6b3cf3ac74c390d278e112f8378e38,0xe03] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_604 : R 10 0x80020048102555 0x4404 11 0 3 0 := C 10 12 0x80020048102555 0x4404 11 0 3 0 [0x4b844704304e30f3070d65871c3045,0xe0961154c04354330b2414911c344b,0xe26bf56900c70c33cc0502514f84b8,0x4b2782f824c3b84432ce2f80c1d87,0xdaf0c726338fe1065d3920f8487e0e,0x70b0d1e383b841130924c1d1252ad2,0xf7f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_605 : R 10 0x800080409005d5 0x10404 11 0 2 1 := C 10 12 0x800080409005d5 0x10404 11 0 2 1 [0x401378401cf8cd6b36e33e166012c3,0xe38338e0ee38305e1038d04de05345,0x5b8e0c04c2f830904948d0783b84b8,0x3cb045e2abb13318a6b1216dcf8481,0x3b854e48b041e38e092ce2f8e0f2ce,0xe0524b24e178e30e3338cbee676e1d,0x3055583013b8309e0504b38d1752c9,0xa81bedcce] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_606 : R 10 0x80002040180557 0x40404 11 0 3 0 := C 10 12 0x80002040180557 0x40404 11 0 3 0 [0x1cc30f3981cbe38e03e381f81c5e09,0xe12e0d303e38e38e385831f8e0b178,0x3834f147378e07178e38378] (by decide +kernel)
private def n_607 : R 10 0x40100555 0x404 12 0 2 0 := S 10 0x40100555 0x404 12 0 2 0 55 (by decide) (by decide) [(0x80100240500555,0xc04,11,1,2,0),(0x800800c0180555,0x1404,11,0,2,1),(0x80040060110555,0x2404,11,1,2,0),(0x80020048102555,0x4404,11,0,3,0),(0x800080409005d5,0x10404,11,0,2,1),(0x80002040180557,0x40404,11,0,3,0)] (by decide +kernel) ⟨n_601,n_602,n_603,n_604,n_605,n_606,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_608 : R 10 0x40124d01 0x408 12 1 1 0 := C 10 13 0x40124d01 0x408 12 1 1 0 [0xb48b8801c38278343e010e8d8cdc6,0xf83c20425b80b80cce02043378058,0x689e38e03e0f3380c20c2093e13583,0x9a8d8cde03033165a0d1a3490f85d6,0xe10049a98e319b03c7e0fa1a368e28,0xe0749835204731624c64f0410b8307,0x595e0c4c10b854c1c294f1f8247081,0xe101c2352b10612338352316278e13,0xe13178df84c52411c93380b8aa0d4c,0x678e2ccf808fe090b83cde09df83f8,0x1021f7e03143e090f8584e030b8e02,0x2783cd2432561380871423554c3255,0x5c409cdc2303c10302095dc2555584,0x9dbef6ec4b8e070cc49c4b8103302,0x423d208c34ca5d7730906e27380f8,0x637116043bb8e0f0f8149e09d74c89,0x270438e0905214210f48f716242729,0x1030c2617084e100aa742e01d8fdcc,0xb1bcd3c4cb636cb90336d7810c304,0x26cb323cfe09dcf3411c9275547dcc,0x3f70ccab5309547d781c5307177647,0x241dcc1373430d0dc4077e15077338,0x61cdda] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_609 : R 10 0x40104d21 0x408 12 1 1 0 := C 10 13 0x40104d21 0x408 12 1 1 0 [0x1cd1f8e011c4e38e38df8e38e070c6,0x49047e10107044e011c4137e09042,0xe224383385d2e384383090cd0846c2,0x33710c27830134225608ddc1089138,0x3073c33d6e0f4120897f5dc12421c2,0xf8e0c1373011c110f24324710d047,0x10f4b8e0c0820810780845cc5c90cd,0xe241c935071025248c04d0420c904c,0x1c430310c3161d208ce11dc32411e2,0xdcc49230f46f3f70cc1070c73c70c2,0x26ce151d132cd126381ccdc2db5344,0xd5334392b243103137e1813704ce0f,0x77304dc3303e0410462cb1a10d432,0xdc41f71073070c9304dc3107] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_610 : R 10 0x40100d25 0x408 12 1 1 0 := C 10 13 0x40100d25 0x408 12 1 1 0 [0xe0f1381ce5f8ddce1b68de1a343046,0xa77243e09e37243e0f0d570fe381c9,0x1c40c7e091c3e0310d1c91c4dcd438,0x7043032783d957724de0d4c73504f7,0x68d34730c591483a0e0773381dc30e,0x4af05731b70c0ce34e1c43903570cc,0x5473c130113768c07711207848d0f8,0x3960d640130958f1c40c70441c3303,0xce0f3458dc4e091c404c3c10c3381,0x1cd0ce1f7b350773412776160cc301,0x3901c73771030472753971c938d1c9,0x1dadce2493383c7ddc1c7304307307,0x34c0c7dc4db51cc1cc24960c3071f8,0x3073091f72531f70f80cc1c1543683,0xcc0cd1c7e1860d1c360d0c7dc9243,0x3b23075c130334c1f738d0d8389] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_611 : R 10 0x40111511 0x410 12 0 1 1 := C 10 13 0x40111511 0x410 12 0 1 1 [0xd78e09db8934c05e382f8e010c21b7,0x3b83422463c23b82c10cdaaa0b0a02,0x3c6085e2c2cf08fd385860c22c344d,0xc5e1769619114719118d0c23b60c6,0x48e2c95cb3ce54f27344e2d324604b,0x3c3e0938e24b0b880b44fd76ccf08b,0x178e11e162f50c2d830cb0862c61c2,0x3461780d114b085043246e0bd572c6,0xe023437d93b87c3247278545e16543,0x6db483487c2dc6a0f5af8276e021f8,0x6873c7447e12e032c93821db58e397,0xd5c5c7e1f1471782c31ce1f844535a,0x62d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_612 : R 10 0x40942501 0x420 12 1 1 0 := C 10 13 0x40942501 0x420 12 1 1 0 [0xe382f7178a78cf8e13df84382c108c,0x10e13838558e111e382c11382f7e37,0x38408604144edc52c50821c238b142,0x278e0be062ce2421c61823b73cbdcb,0x89018e241dc4389e3338918ee0b3b8,0x40b5962422d8e18dd6102390278dc2,0x2c40561824504464772cb2460842d8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_613 : R 10 0x40142509 0x420 12 1 1 0 := C 10 13 0x40142509 0x420 12 1 1 0 [0x773f72cc11c58e38710be38dc5302,0xdc6df82f731058e101338e0bdf87f7,0x14edcc1413cb07838cccee18389106,0x5412cb449449310301dc41c6e38046,0x1411b7306398] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_614 : R 10 0x60508501 0x480 12 1 1 0 := C 10 13 0x60508501 0x480 12 1 1 0 [0x4193b81113b830e4383100903031f7,0x8b0cd40118c24210e30213860ee04,0xe0908c0c4135184e0d1042ce255183,0x30b1cc39524c2c14cb247c7548b2ce,0x1b8e05249245335e0e1cc26f2ce309,0x1cc1824c718755538b68c2c35430a1,0x30e10e04e1422ce2ce24227804c190,0x102e38e0d383102e0244e3893780b6,0x8ce0c08be38e3810227817810b105,0xe03310e0b1c63b82c51820cb384b76,0x18c0d72d7e013831f8385385183389,0xb34d1c6b61cb450047158e1a5f8e03,0xb848c1f80892cde0940c0c44110f0,0x48c1f8e0718b08be383784423aae0e,0xe0c1430820d831514e0b808b1c6278,0xe38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_615 : R 10 0x40508503 0x480 12 1 1 0 := C 10 13 0x40508503 0x480 12 1 1 0 [0xe38e38e3738e4b83b84c9db848c182,0x392dcb18e3924adb7624ce0be07337,0x1cce0c3b8309e0313724538b138e38,0x1c62461050e648c38b4460c40cb384,0x637e3848ce097382523040ce43848e,0x1993502f81f744b0d02d01cc445306,0xe073b75cb24e60b3950c930e3090f7,0x2cee0e3493892d72c91f530b1ce48c,0x1f710ce0ee05e13dce1cb10410b107,0xd1a1902c613670d4381c7dc4178e06,0x1ee0f0b341843870c740e0c4dd018e,0x137e1b2c41c3dd813718ee0b190109,0x704704307dc4bd12cb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_616 : R 10 0x141110501 0x500 12 0 1 1 := C 10 13 0x141110501 0x500 12 0 1 1 [0x38ddf39f72d5e0be12692e0be01182,0x6c930ee38241e37e38e226b0e381cb,0x252e16e1259ad49b3826aab6e3825b,0xe1a338e072d2e0e681dc931a69648c,0xe051b7e0f4b8447e0b5ea1cc309481,0x8472f8178c47e05e38146e3830ee38,0xd5dc86cc5e133066b824f1ce722378,0x6b71b838c6852d2e0b1861931cce36,0xdc4077578e17dc5e03e38078e0be0d,0xe03e372f81380785f7e060c42c604c,0x45047e0bdf81c1144078044e0bdc5,0x3c64892c4dc3e38dc6e170f8246dcb,0x48718610edd148b1b7e341b8e38712,0x14e30b1b82c459a1014993443b8a0c,0xf5384e38e38e09185e050466c304b,0xc6cc1a1867015b71b86b7304d0e112,0xdb3daccf6b2dd73b2fdaac09a8ee19,0x25c104301a8c10c11adecc31c2ebae,0xe1f104307184337304c33181e0e70c,0x101dc934617767670370c10318170b,0x71d39d5c52c43cc1953840786b8e38,0x41522c668b31644b106056] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_617 : R 10 0x844120501 0x600 12 1 1 0 := C 10 13 0x844120501 0x600 12 1 1 0 [0x38e0783b8e38e09e38489547190dc2,0x4863073b83504b8438341e31e26d07,0x3975c95c91d23893f858e04b078e01,0x38940b07360e2f8278e093933521b8,0x38743239d33818ee1058734c2502cc,0x590e0733840d1c6147dc9647e0f146,0x33848bdd92f75851c7147306e15dd0,0x345177e05dd0838278171cf1cf1cc5,0x1b8078378dc13b8e0c10b3182c6cd2,0x19f38171c386df87056627373386c5,0xe1b2c3dd011604918c6d217815358d,0x8442c14380ce2c7545386e01138255,0xe0310633718e18edce3863b7896050,0x2ee2d7383d581385c3606e361382d8,0x8361066c604438b10704414b14b150,0xe3538bdce0570d704e106737e2a836,0x77e0311ddc11b710118e186e0d3b8,0xcf85d211524de1d10b101604dc6e32,0x63830bddc350dd02c614c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_618 : R 10 0x800440300501 0x2400 12 1 1 0 := C 10 13 0x800440300501 0x2400 12 1 1 0 [0xe0b1cc2472f81c11f7e09e0b246382,0xdf718c1cc59049aaf31b8db82f72c1,0xe2bd78438334ddae35410359d7819a,0xe381473b8e06df8435e06b35db8cf8,0xe31d78386e091891506b8190859d78,0xd363b8e38049178e0c278e068c7e05,0xe010c918b406386dcecf83b53cb341,0xdcc1c43d9675146df16866043890c6,0xe0bdc5e0ddcc1f77372d215cdcce0b,0x3ce1892c530410f1c3306044437e05,0xe3804540c1c43381f8278e03184384,0x410e071051011c3e052d91f8378dcb,0x19a307db7404277e06413dd91b791c,0x1013269b3306c18e0e738c38c74e2d,0xaebc6bdb43da1442cc1232ce3b838c,0x34110e174d8ce092ce0d02dd25dcf8,0x24174ecc404ed85] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_619 : R 10 0x4001040500501 0x4400 12 0 2 0 := C 10 13 0x4001040500501 0x4400 12 0 2 0 [0xc0e686138182e31b2d40706f384df6,0x4d7018810cc0cb044e2cb30e04b1a,0xce383e0371a7022c6381e38730a42,0x75140608218b2c634718c087187045,0x4c3c6c34c150a1ab3072c2780d0730,0xa0caf182ed35e3868ee38e0e11a0ec,0x9a262bd2faefab7c6c72662ca34c49,0x6cc71aefdeae0c318bb8acc3180f7,0x40cdd232ce18734e02c74bf1b19738,0x130d6fd341a811cb09e076c4dc460c,0x62ae26b92833bf3bf5baaaf0d70a6b,0x83339cc34dc4737deec35debaf5d6a,0xdebbb3182e029acb33dec7e0b8e731,0x19008ce0460230208edc9258402b30,0x34130468b40e38b19a70b06233439a,0x382e38e0ee3830414410524b0dce1b,0x33704b08cdf719a2f82c2df70c618e,0x3047f5443304ddb04c1c6e022c2186,0x86d0d1c308d1ce3cd083086df8e38,0x18244318318236eb20bac0923b80e0,0x38383e3830d18d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_620 : R 10 0x20004040900501 0x8400 12 1 1 0 := C 10 13 0x20004040900501 0x8400 12 1 1 0 [0xe0e478df804de071c13b849138b182,0xe1626026030ee38e0e46d377e01e07,0x449dd6320e1658ce2044c5a0e3730e,0xe38249e0b341e3838741034e2f8478,0x4c2c7838878e09438e203b33c9e01,0x1e030e3b8581dc907824e332e0ee38,0xcce1cbc50e0144b3b7e0b38c2c904c,0x1474384a938e638e0e3b8e05386ddd,0x83814b1c51b83b8185e383b81f8e06,0x38516030e3b83123b838b2f8cb838b,0xe0bdf804e1871ce18b1cee114783cc,0x15a54be0e109e162ec4a08a2838049,0x1062d52ccdc4dcbdc70463b8e05e03,0x2cc2f843813860b18edf8e1cdf814b,0x463b804e38ce0c40b2c90c42c6e38,0x1c64492c4e112cb1037c92c638c316,0xc0b050db7d9a38b2cb07755f04b304,0x3a03b8b1a40b241e2cb1075f04b330,0xdc504b2c6c0b050db7d36d9a390dc1,0x1812f718c3913871cb1cb18644e2c1,0xc788c680edf1398dec1b3d2cd031b7,0x160] (by decide +kernel)
private def n_621 : R 10 0x40100401 0x400 13 0 1 0 := S 10 0x40100401 0x400 13 0 1 0 8 (by decide) (by decide) [(0x401007c1,0x402,12,1,1,0),(0x401005e1,0x402,12,1,1,0),(0x40100555,0x404,12,0,2,0),(0x40124d01,0x408,12,1,1,0),(0x40104d21,0x408,12,1,1,0),(0x40100d25,0x408,12,1,1,0),(0x40111511,0x410,12,0,1,1),(0x40942501,0x420,12,1,1,0),(0x40142509,0x420,12,1,1,0),(0x60508501,0x480,12,1,1,0),(0x40508503,0x480,12,1,1,0),(0x141110501,0x500,12,0,1,1),(0x844120501,0x600,12,1,1,0),(0x800440300501,0x2400,12,1,1,0),(0x4001040500501,0x4400,12,0,2,0),(0x20004040900501,0x8400,12,1,1,0)] (by decide +kernel) ⟨n_599,n_600,n_607,n_608,n_609,n_610,n_611,n_612,n_613,n_614,n_615,n_616,n_617,n_618,n_619,n_620,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_622 : R 11 0x80080280480801 0x1800 12 1 0 1 := C 11 13 0x80080280480801 0x1800 12 1 0 1 [0x378e3820527815aa31d38e052461c1,0xe084b3385471e11e093c6e11e11406,0xd05e38e10e382b8189c4f15a44ee08,0x13845944de3820e238185205205248,0x206e1218a29d238e38e02278e11386,0x60f30de1060a1b82b830640ae02738,0xe38383e020c818aa91e1be10e3840d,0x3b814308c20524e1511433cee02267,0x38e0851426b4e09303e05388618238,0x1c73f81034490980f8e0c17838509d,0x188284e043c4e06e02138e061c6306,0xe04e0f1c83b83073f8604d671f55f8,0x3cd1d1e3811b2823f8691e046f83d0,0x3cde383c33386cde0ae03e0210a0b8,0xcfe0f3f8143e38385e1720c6976cf,0x1f86c3e3834535b6efe333431453cd,0xe0224a10d0f83034023431060c20c4,0x678e080b8e0de0224d0ca28424234d,0x342374e0408f2842841b820d0f50f8,0xca0c20c6e08445211211e05e0330f,0x748e0ae3824d3050cd3cf44220de38,0x2022470c508aa4f3c334527829a14f,0x24e2061cde09e276cd37864de19e0c,0x10d14710d2881b8e043786f8e0634d,0x34414c1cd345344344278e3844a64d,0xcf89f23ca34f344e0960c1c234738d,0xe269b1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_623 : R 11 0xf8040220410801 0x2802 11 3 0 0 := C 11 12 0xf8040220410801 0x2802 11 3 0 0 [0xe04a70b48e02e05626b66e380a8a6e,0xb2cbe8e2fa70b78bf1bf8127948130,0xb24e17169c040f0e38e31c307a6e22,0x832570c5e04078e01102e0e7021b8,0xe38e380c2088e03170e2b138] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_624 : R 11 0xd5040220410801 0x2804 11 2 1 0 := C 11 12 0xd5040220410801 0x2804 11 2 1 0 [0xe389b80afe35e2ca6fe38a5ce22b71,0xaefb2ee2eb2e9b806bb26bb8e33aef,0xbb3e35e38a75be9d69a087b8cefba6,0xe38133b6b938e28308246178078ba2,0xe02178e07e02181ae9ceca75d6fcde,0x27d42] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_625 : R 11 0xc9240220410801 0x2808 11 3 0 0 := C 11 12 0xc9240220410801 0x2808 11 3 0 0 [0xc6ba65c78ad2d2e7d1d4f1b8d41c6f,0x3c62cb5a2be27baba68] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_626 : R 11 0xc2148220410801 0x2820 11 3 0 0 := C 11 12 0xc2148220410801 0x2820 11 3 0 0 [0xa72bdeb473eb048e2ecf8e29e38bf5,0x7c1cf81046a8d2fa78d2fce9d32cf4,0xcf8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_627 : R 11 0xc0444260410801 0x2900 11 2 0 1 := C 11 12 0xc0444260410801 0x2900 11 2 0 1 [0xa27e386acb28e04e051b8683e380b5,0xe316adca7ca8bf8d27c28e29b6da6d,0xbc28ef9f88e8cf8d1965ce34b69a2d,0xa63c936b2af4a27a2bca8a38d2fe30,0x30a38e278ad101a28c34] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_628 : R 11 0xc0241228410801 0x2a00 11 3 0 0 := C 11 12 0xc0241228410801 0x2a00 11 3 0 0 [0xcf3bf872fb31ce6b2fd738aec2ed69,0xd62828e34c01e34c780f4c73e38b33,0xd67303271078bf8d2b9ebbf5e28bb3,0xaf518de06e01e14667e38cebaefe31,0xbebe2cb2be2f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_629 : R 11 0xc0140621410801 0x2c00 11 2 1 0 := C 11 12 0xc0140621410801 0x2c00 11 2 1 0 [0xa29d66a29e1e82be26a1f234ba8bf0,0xe29cb5829b83cebd38ba9d2e6b5b69,0xa319a9a2fe29a32d74e1ca34ade9f3,0xd33a60b69a2ea313849a6985d6bc6b,0xa78a6e838] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_630 : R 11 0xc0050224411801 0x6800 11 2 1 0 := C 11 12 0xc0050224411801 0x6800 11 2 1 0 [0x2b860824a278246187e0ae06286242,0xe0ae1b607e092473b87b824a34a1c3,0xe090c6278449e110453781c9951044,0xaeed630c50c4289e182473cae1724a,0x1837acba2245b81b94cc8b8698e914,0x44b947a0d60d70d6ed70cf0d1e5d4,0x129c4461830434871c129478320a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_631 : R 11 0xc0048221410a01 0xa800 11 3 0 0 := C 11 12 0xc0048221410a01 0xa800 11 3 0 0 [0x4551c5481cd318718f0821c310614c,0x485e383cf47804354f0787b8101bc6,0x4782041c1085282055084451bf8e0f,0x38354d18d3cfe033788a211c3515c1,0xe0120f20a3c810f20618f1cf543295,0x117dbe110781b844f07844f0453c1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_632 : R 11 0xc0042220510809 0x22800 11 3 0 0 := C 11 12 0xc0042220510809 0x22800 11 3 0 0 [0xe0fe024f808f4f8238187e380b8181,0x34714a0952444782822454d7478e0a,0xb8178e3830e14e0b8204e0614de38,0x14c342] (by decide +kernel)
private def n_633 : R 11 0x80040220410801 0x2800 12 2 0 0 := S 11 0x80040220410801 0x2800 12 2 0 0 54 (by decide) (by decide) [(0xf8040220410801,0x2802,11,3,0,0),(0xd5040220410801,0x2804,11,2,1,0),(0xc9240220410801,0x2808,11,3,0,0),(0xc2148220410801,0x2820,11,3,0,0),(0xc0444260410801,0x2900,11,2,0,1),(0xc0241228410801,0x2a00,11,3,0,0),(0xc0140621410801,0x2c00,11,2,1,0),(0xc0050224411801,0x6800,11,2,1,0),(0xc0048221410a01,0xa800,11,3,0,0),(0xc0042220510809,0x22800,11,3,0,0)] (by decide +kernel) ⟨n_623,n_624,n_625,n_626,n_627,n_628,n_629,n_630,n_631,n_632,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_634 : R 11 0x8002020840281f 0x4802 11 2 1 0 := C 11 12 0x8002020840281f 0x4802 11 2 1 0 [0xe11157e101782782052054f8cca447,0x2062052734f8e11e0a451290278251,0x3051853f81913d118f4d1448cd32b8,0x908cb4bf8478e06449e11e0648e245,0x11c2a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_635 : R 11 0x800202084028ab 0x4804 11 1 2 0 := C 11 12 0x800202084028ab 0x4804 11 1 2 0 [0x4b8e04e149d121143844ee38e04086,0x13821729d2b84ca4d513811210840a,0x717e194d1251302e11211249e0430f,0x1183f8e117f8138e38e145d5514e38,0x4174cc304e3867811f81f7d71365e0,0x309284248448448382e043f8e0f204,0x2783c9e0a44c3c9102e3824e138097,0x1382483c8e0265525139247808ae0a,0x38e0a66ae35bede35bf5d78bf63c9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_636 : R 11 0x80020208402c93 0x4808 11 2 1 0 := C 11 12 0x80020208402c93 0x4808 11 2 1 0 [0xc9246e064556860f8202248e02185,0x1830ce08638620c0cf3cc197206246,0x9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_637 : R 11 0x8002020a422a03 0x4900 11 1 1 1 := C 11 12 0x8002020a422a03 0x4900 11 1 1 1 [0x2b830ce38182e03e0320c0b808c1cf,0x1c509ee077f8438697438097e05087,0x83e041380d7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_638 : R 11 0x80020218482c03 0x4a00 11 2 1 0 := C 11 12 0x80020218482c03 0x4a00 11 2 1 0 [0x1431881501b554fe09112247e111c2,0x1d131f1c33d15d1e043381844891c3,0xe07d43219757547e1fe081c81b80cc,0x20410e0da0c41c3cd71781f11781c5,0x5d05f84505f84781f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_639 : R 11 0x80420288412803 0xc800 11 2 1 0 := C 11 12 0x80420288412803 0xc800 11 2 1 0 [0xd0fcf45c41441c4e07d76106107d2b,0x211a30c78a85457e179f87745f5b65,0xaa8d11159268e041f1820a08474d2c,0xd7189c9efc74a28968084bf4459159,0x9c41cfbe744fcd73cf9f8cb0e389f6,0x8a6475c520788c5f81861880efbf8,0x9555657d0a28c174bf1d4c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_640 : R 11 0x90020a08442803 0x24800 11 2 1 0 := C 11 12 0x90020a08442803 0x24800 11 2 1 0 [0x3c52383c55c344520920ae0ce060b5,0xc2dc67b73e385d1e324780c6e38309,0xa32b32a32b36c73b1914fdb1e38b72,0xbf1e15cabbaedb89c4aefcf2caae2d,0xcf15f1cf151e1170644e4470a7ab6,0xcf83171827573c440224810a108287,0xdad26b1080abb6b] (by decide +kernel)
private def n_641 : R 11 0x80020208402801 0x4800 12 1 1 0 := S 11 0x80020208402801 0x4800 12 1 1 0 1 (by decide) (by decide) [(0x8002020840281f,0x4802,11,2,1,0),(0x800202084028ab,0x4804,11,1,2,0),(0x80020208402c93,0x4808,11,2,1,0),(0x8002020a422a03,0x4900,11,1,1,1),(0x80020218482c03,0x4a00,11,2,1,0),(0x80420288412803,0xc800,11,2,1,0),(0x90020a08442803,0x24800,11,2,1,0)] (by decide +kernel) ⟨n_634,n_635,n_636,n_637,n_638,n_639,n_640,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_642 : R 11 0x80010202400c01 0x8800 12 2 0 0 := C 11 13 0x80010202400c01 0x8800 12 2 0 0 [0x4c7246278347e38e0e1b8e06408141,0x1f8e06438e07188d74d31e383f8e0c,0x348189347d2fd6b4cdd65278e09e08,0xe085cee083d1e38e093475cc346188,0xe184cde380b8e38202106cf44383b8,0x242378360d98e3820271023841020d,0x5ce56025120f138e0e220404208138,0x10c1380b8e204345f825ae0c13808f,0x8de0910c208e0434ce09082338302,0x215e38278889e3838c30d311b843c4,0xe09e3844420e30f23362510d102e0f,0xe0d08474824d12326e46fc70a8e136,0x30710d20d25320233820d0b8278378,0x4cce38890e38e380f8e38e03e0f3d3,0x1cce022061863072081833c81f8e38,0x1c70e208e206382466447206308307,0xe09e1b3c9e0ee09e060b620e202303,0x392338e05e38e38438e3844324ce0c,0x5c324820544838c3f81b8d381780cc,0xd2f143e0638c4101081494863c80c5,0x245398192e3824527862014e211771,0x1d34c75f1d471c334610e18620f38e,0x7d10891c519f444090404253117d43,0x320444391104247e051f1545247146,0x8b0c1bc70570e23b7525c08e4441c2,0xd787f87f87e36d11c34c2171417bdf,0xb93a78bb2caee050b2db8083138dab,0xb81f80b8178c27e2ee38bad1cc34d,0x624db8bb8e32d83af1e36b69af1db3,0xe38b38b2ac64cb2bae898e2969ae31,0xe2fe33cb335b4e5cc2dab9b2a91ceb,0x9f3c784f89f3c71af1bf3e2ebf3e36,0x10d1d125125e4421cd20420d1c3cb8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_643 : R 11 0x80008200c0089f 0x10802 11 2 0 1 := C 11 12 0x80008200c0089f 0x10802 11 2 0 1 [0xc78d53e1114de09e381b1c76cc93c8,0xe38e05645449e31bf8e104f8c49e13,0x1b838f1b814de06289e35cf824fe38,0x4ca70d24e3453356d0e0ae0ce13e10,0x285278d34c4ce0c2b8178185338246,0x27814de183cae061502b8150e0ae38,0xe382b834946338518e4d038625038e,0x34528ee0e14934f3f23d0bc525ee0e,0x6e0ae38193a7528ee0e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_644 : R 11 0x80008200c02aa3 0x10810 11 1 0 2 := C 11 12 0x80008200c02aa3 0x10810 11 1 0 2 [0x3380863c63382381b84cfe38e0e103,0xe12e38e0ae0f538e02e3848440f08c,0xe1ca4c1121b828818f192206214e38,0x54f60f392382e1e3d3e0fe18638e2d,0xe0e39118c0b81921b8e134cfe3830e,0x302e2896acee3f831011c80618208c,0xe134383b84384384cc3152b8e2b0b8,0x1b840628220c08e49d38219208840a,0xe0f6441087db6c875f74f4f8565559,0x8a204e31b78559e0f6f865531f7df,0xbc680f66faf31b8446088] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_645 : R 11 0x80008202c20a83 0x10900 11 1 0 2 := C 11 12 0x80008202c20a83 0x10900 11 1 0 2 [0x854d3db8d9b143e0c282e1de050cd,0x881453f82842385453387dd6cfe0a,0xf3cfe0814f3f84f83c83f8e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_646 : R 11 0x80008210c80c83 0x10a00 11 2 0 1 := C 11 12 0x80008210c80c83 0x10a00 11 2 0 1 [0x248e09489e36e0f8c8e3840fe09084,0x7dde083f8e3841144dd88e38189438,0xe0e0580f2504380c92493b8211378,0xc2349822e03e09250cf88b8490e38,0xe0314621b149e06e1520260e14d442,0x34050c83051853500c2e190b8248] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_647 : R 11 0x8000a202c02883 0x11800 11 1 0 2 := C 11 12 0x8000a202c02883 0x11800 11 1 0 2 [0x6df28fc73adf28fc72adf7f82894c5,0xe204781894e9e387786dd2487493dd,0xd517f1cdd21175029045029044ae1b,0xe1d8df0c90d318e55208e578102209,0x3101913c22840c454f0dd110e02463,0xbebc6baef1093ce54f778e1b4d38c4,0x900dd4481832037460b8086af1aeb,0x88208c5fc5d2204c3] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_648 : R 11 0x80018208c04883 0x12800 11 2 0 1 := C 11 12 0x80018208c04883 0x12800 11 2 0 1 [0xe0d2b8e384c31b0db8e0634d4ca089,0xdd2b8a731380c82b84e00c880a4c5,0x8de0364214a220412e38e0a105c29,0x2020cf08c40850a4a0e0808a408138,0x653092e100dc6054ca2033c81433f8,0x1d75d47811115133808537818265f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_649 : R 11 0x80088220c08883 0x14800 11 1 1 1 := C 11 12 0x80088220c08883 0x14800 11 1 1 1 [0x20a4df4db08338820470d13810a149,0x3b623238a338308c71c696db7cc238,0x658e02512283e024ca0854ed66fcf5,0x5590b8e3108c35940a182108093206,0xcd2031461428d10f8e356df288285,0x178385546e152b0213478d5135f313,0x7cd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_650 : R 11 0x80408280c10883 0x18800 11 2 0 1 := C 11 12 0x80408280c10883 0x18800 11 2 0 1 [0x671e0c278cabd8d24f378b4cab3d03,0xd024c2d89311e123db4c9378282e30,0xaf6e36671e0a478cabd8d24fe08ab3,0xae238c3b849319124ae133c9372632,0x4a8d88545e0a4c24456c5488138732,0x20438e10d74844d15914908a619244,0xe38489142e3848910d1462021494c4,0x138893e0d4f86ca0862051880942b8,0x4782134d51533784514601061084cd,0x659] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_651 : R 11 0x90008a00c40883 0x30800 11 2 0 1 := C 11 12 0x90008a00c40883 0x30800 11 2 0 1 [0x93678404648438238e1d34d4ca149,0x2b5282db375520f08a23808a088103,0x1b10cf3f310630a20c18c76d0f5345,0x3f8e3850a0cc3381880834d30c561d,0x20a15fc33e0ad4f3cf4eb106d464c8,0xcf519439934f20ca351826c33c56c3,0xe0809fadf378cddcdfaf5d8d173e2b] (by decide +kernel)
private def n_652 : R 11 0x80008200c00881 0x10800 12 1 0 1 := S 11 0x80008200c00881 0x10800 12 1 0 1 1 (by decide) (by decide) [(0x80008200c0089f,0x10802,11,2,0,1),(0x80008200c02aa3,0x10810,11,1,0,2),(0x80008202c20a83,0x10900,11,1,0,2),(0x80008210c80c83,0x10a00,11,2,0,1),(0x8000a202c02883,0x11800,11,1,0,2),(0x80018208c04883,0x12800,11,2,0,1),(0x80088220c08883,0x14800,11,1,1,1),(0x80408280c10883,0x18800,11,2,0,1),(0x90008a00c40883,0x30800,11,2,0,1)] (by decide +kernel) ⟨n_643,n_644,n_645,n_646,n_647,n_648,n_649,n_650,n_651,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_653 : R 11 0x80004200600811 0x20800 12 2 0 0 := C 11 13 0x80004200600811 0x20800 12 2 0 0 [0x8ce38838046e0ee1709c04a346203,0x1b8078302e0ae0d18d28630a18c301,0x3591825c63b808634a08f438e0a04e,0x28d188e0c18d046e0f05734c0b808a,0xe0a30ce0f19480ae38389e023b63f8,0xe0a3491b8286e3832240ae0c28c18d,0x3b8aefbedd4a47818934a3b808608c,0xaedb6f6ee34608ab42af4778b6dbf8,0x290e02e38ab408630d1822a0aebaef,0xd083b8e12202178e0d18ee02e02470,0x68e20f207e11e0e50220720de361ea,0x4728e1c8e0808a1c834a1c2e38348,0x8a3855100494df08928204c24a309,0x3cce015c238ce1408914ae056db3c1,0x6d368c20c1b8e0630c2133c130c34f,0x8d1c24c73623021860811c9e0f350,0x2491524f8e02e3820705a04c23818e,0x3471cd146308e0de021c8478d513b8,0xe06046188e382112050422451d1647,0xe0a3c5048601e294861453b8388e01,0x3c1205e1a3a9a5c1b4738930e35e06,0x78c75d70a76c6b79cb75a709edd48,0x1b843874920c205e0e09868e0861c1,0xb3e089efd69ceeaef186e0ce0808a,0x28c3c71f808d4893423ce34508720f,0x28c1874f85c7c781c7beae2fbf46f8,0xe0814d20f3cd1c2aaf28fcf43d0305,0x1881852892070450abaab74da6faf4,0x285051441378e0f30a1c71470463c5,0x6bd31d4518630d30944d45134c20e,0x2381d86121811ef6c705f345e071dd,0x6c7d41e351d4507378305285478287,0x28917537524d169a6dc5baf5e29c88,0x9f5c0cd54] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_654 : R 11 0x8000220049e803 0x40802 11 2 1 0 := C 11 12 0x8000220049e803 0x40802 11 2 1 0 [0x2026c41430d9c6a302304202202187,0x245] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_655 : R 11 0x8000220048f803 0x40802 11 2 1 0 := C 11 12 0x8000220048f803 0x40802 11 2 1 0 [0x8609920a610190202e06e14088105,0x2472430c8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_656 : R 11 0x80002200492c83 0x40808 11 2 1 0 := C 11 12 0x80002200492c83 0x40808 11 2 1 0 [0xe385c6e02178338e08188397e020c9,0x54ce38086304142e38478338e38146,0x1825570c35db44c3cc20f30375721e,0x14c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_657 : R 11 0x80002200482c93 0x40808 11 2 1 0 := C 11 12 0x80002200482c93 0x40808 11 2 1 0 [0x3c520c148309e080f83b8095383246,0x2050f82380ab33809554214508348c,0x110f81603110cc245] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_658 : R 11 0x800022026a2803 0x40810 11 1 1 1 := C 11 12 0x800022026a2803 0x40810 11 1 1 1 [0x288138e33334e091cae38e1be091c3,0xe1f1f81c210814728a18a18628fe06,0x1c4e38209389105e3831f10624ce38,0xe38e382853073f8e0a15e2451c279d,0x363c714f244] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_659 : R 11 0x800022006a2a03 0x40810 11 1 1 1 := C 11 12 0x800022006a2a03 0x40810 11 1 1 1 [0x3f8338e0e0cc2851f83b82381b81c2,0x287e070f8bdb1c3e05e38e0a1f80d0,0x39e73840368e11d3840c7e3863860c,0x3389f414e71ce186f079c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_660 : R 11 0x800022004a2a23 0x40810 11 1 1 1 := C 11 12 0x800022004a2a23 0x40810 11 1 1 1 [0xc7e36ac32b8e38138e06e0ae04e02,0xf8e15538b34c5b3351c47f81070c7,0x1832870d032faf4] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_661 : R 11 0x80002210cc2803 0x40820 11 2 1 0 := C 11 12 0x80002210cc2803 0x40820 11 2 1 0 [0x9d90f8e0225d28e32080a08a08a105,0x1cfe382473f81c97cf21d778678e02,0xe04183107678315ab319f7f808408f,0x75a3c20861df79a1c30cfc73c71ceb,0xe38551] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_662 : R 11 0x80002200cc2903 0x40820 11 2 1 0 := C 11 12 0x80002200cc2903 0x40820 11 2 1 0 [0x1c978c38940938ce3851d5490c2285,0xe0c578e2044f29f3f8e0944731f3f8,0x1c3094287644184084182e1d3c4e04,0x380c27441021ca1dc31b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_663 : R 11 0x800022004c290b 0x40820 11 2 1 0 := C 11 12 0x800022004c290b 0x40820 11 2 1 0 [0x5c519de383b8e021c52841ca105089,0x1d754508a1b81cf16230a1f8744d44,0x18c08c3cf6d5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_664 : R 11 0x80002608582803 0x40880 11 2 1 0 := C 11 12 0x80002608582803 0x40880 11 2 1 0 [0xe12e11e04e191ca3851f84785491c2,0xe190c8e0775de1110e3d5e192440f8,0x1f8643127551e1f44565d75175145d,0x7148244d591845dde03e0a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_665 : R 11 0x80002208582843 0x40880 11 2 1 0 := C 11 12 0x80002208582843 0x40880 11 2 1 0 [0x48a55944e0f8647e0c778238e0a244,0xc22071c338764c2b83f81481c7e38,0x871783b82880c83c214f087203755,0xa151e0520a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_666 : R 11 0x80002220682823 0x40900 11 1 1 1 := C 11 12 0x80002220682823 0x40900 11 1 1 1 [0xe0210fe0230739728ee382382841c3,0x4045d23026445d11060872380b8189,0x6c45ca10218409b0971c9e187c9644,0x1725b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_667 : R 11 0x9000a204482803 0x42800 11 2 1 0 := C 11 12 0x9000a204482803 0x42800 11 2 1 0 [0xdaee2eaf8e07e382042882381380b5,0xc785f3e19aefe095ebc59e1bda60db,0x6f3befaeacb8c73a33676a36aa4e2e,0x1781dd1d108ae070f8bc2aade31bea,0xbdd1221a010338717838a0f81e0111,0x3861c9243] (by decide +kernel)
private def n_668 : R 11 0x80002200480803 0x40800 12 1 1 0 := S 11 0x80002200480803 0x40800 12 1 1 0 13 (by decide) (by decide) [(0x8000220049e803,0x40802,11,2,1,0),(0x8000220048f803,0x40802,11,2,1,0),(0x80002200492c83,0x40808,11,2,1,0),(0x80002200482c93,0x40808,11,2,1,0),(0x800022026a2803,0x40810,11,1,1,1),(0x800022006a2a03,0x40810,11,1,1,1),(0x800022004a2a23,0x40810,11,1,1,1),(0x80002210cc2803,0x40820,11,2,1,0),(0x80002200cc2903,0x40820,11,2,1,0),(0x800022004c290b,0x40820,11,2,1,0),(0x80002608582803,0x40880,11,2,1,0),(0x80002208582843,0x40880,11,2,1,0),(0x80002220682823,0x40900,11,1,1,1),(0x9000a204482803,0x42800,11,2,1,0)] (by decide +kernel) ⟨n_654,n_655,n_656,n_657,n_658,n_659,n_660,n_661,n_662,n_663,n_664,n_665,n_666,n_667,trivial⟩
private def n_669 : R 11 0x200400801 0x800 13 1 0 0 := S 11 0x200400801 0x800 13 1 0 0 55 (by decide) (by decide) [(0x80080280480801,0x1800,12,1,0,1),(0x80040220410801,0x2800,12,2,0,0),(0x80020208402801,0x4800,12,1,1,0),(0x80010202400c01,0x8800,12,2,0,0),(0x80008200c00881,0x10800,12,1,0,1),(0x80004200600811,0x20800,12,2,0,0),(0x80002200480803,0x40800,12,1,1,0)] (by decide +kernel) ⟨n_622,n_633,n_641,n_642,n_652,n_653,n_668,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_670 : R 12 0xf8041021011001 0x3002 11 2 0 1 := C 12 12 0xf8041021011001 0x3002 11 2 0 1 [0xe2fe27243e03c6bbe55b8ae6e38b6e,0xcb206de02e30b6fc81b6de38e32be7,0xaece317f8aedcace2cc6d9b8b38b71,0xb2879e706a1ec6db385b88afc297f8,0xc44102b3856de310f1c28c9cc28e28,0xe06238238238b70e381c30b8e38c78] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_671 : R 12 0xf8021009003001 0x5002 11 1 1 1 := C 12 12 0xf8021009003001 0x5002 11 1 1 1 [0xe2ec03e38b159aec381301818440ef,0xaaec31989255b78b42144b6ec46b6a,0x56cc38542183278e2d96de150f8b1e,0xe08b08c03b42b44e01402146e08b2a,0xc415fa2ac88120c6ce07cb0178188,0x47e2bc2c0d6402382e05b46e02085,0x178048e031170c4204141182] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_672 : R 12 0xf8011003001401 0x9002 11 2 0 1 := C 12 12 0xf8011003001401 0x9002 11 2 0 1 [0xb83e38aede0b1f80c70f83f80f8044,0xaee046060bb85410a5187582050492,0x7141c5485b9ebb00c73b8e2e0f84b8,0x2460ee4064064890f8246042e063ae,0x56b085ad0d618e3864074436c3341,0xcaab71b882020453425b159c582186,0xe2cab84057064381adb30e38e06aed] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_673 : R 12 0xf8009001801081 0x11002 11 1 0 2 := C 12 12 0xf8009001801081 0x11002 11 1 0 2 [0x51018606d24275d2ed149178086103,0x4067c57c537843840de0438204128b,0xaebb4ab0ee1cbf8c02e38c04778a8d,0x34524f20b34906c484e0fb9f10f4c1,0x1816c556d5789b8e2db017843c1186,0x6453492190b8ad9e294cf3b8e0274e,0x978246141184c46278e38acd109189,0xcb2caea4a3aca6dbf2208249a9d741,0xe38ac42ae05d8accadbb8e2fa6fcae,0xb6abaacac12d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_674 : R 12 0xf8005001201011 0x21002 11 2 0 1 := C 12 12 0xf8005001201011 0x21002 11 2 0 1 [0xe381671a7e2a1c608a587178e050f0,0x22d9c1e050f8e2fc78e38e09e31e09,0x2671b8e092473ad2962c5278b47182,0xbb82c3aeca2ec4b26fe091afc78e07,0x9f2e0fb387ebb49bf8272ab8aef2b2,0xc76410e8bb1e2f7831f1b6ae38b19,0x9eaafc6b79f19eb6cbb8b6daec1db,0xe38b88e0a238b881b8732aa0aaaa08,0xe2c238b1c0c221bb2a9ebe08aadc8a,0xe2fe0a3b81f876de2fe2dcaee02e20,0x87e20ab8cb11aca9ae31cb8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_675 : R 12 0xf8003001081003 0x41002 11 1 1 1 := C 12 12 0xf8003001081003 0x41002 11 1 1 1 [0x138e28243e38b26ca8e21278e27c31,0xb47345b2dbf8e2825be09e06e38e03,0xbb0e2da72e07aa716ce29170b78e29,0xc28e2ca382780edba9a38b783c3aaa,0xbf8e38c2de2fe04bed3c9e2a1adaf8,0xaf872ba67bb8beee2faece2bbace2a,0xa6d25656daaeaace2ae19aacaf8af8,0x3c3e2ec38e30b47255e2cb2dbc9a38,0xaf8103278] (by decide +kernel)
private def n_676 : R 12 0x78001001001001 0x1002 12 1 0 1 := S 12 0x78001001001001 0x1002 12 1 0 1 55 (by decide) (by decide) [(0xf8041021011001,0x3002,11,2,0,1),(0xf8021009003001,0x5002,11,1,1,1),(0xf8011003001401,0x9002,11,2,0,1),(0xf8009001801081,0x11002,11,1,0,2),(0xf8005001201011,0x21002,11,2,0,1),(0xf8003001081003,0x41002,11,1,1,1)] (by decide +kernel) ⟨n_670,n_671,n_672,n_673,n_674,n_675,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_677 : R 12 0x55001001001001 0x1004 12 0 1 1 := C 12 13 0x55001001001001 0x1004 12 0 1 1 [0xd78e38e38d6e6e1b288acbb8e2dc73,0xb68bb80e8bb7e2cd78aadb031aee38,0x1eed781c30ec49dd6cd77e38ab8d6c,0xbaae38e17678bf88b1d6a76ce036c3,0xc78de88abdf8a78e23bf1e2fe37bb8,0xbeb46bb37a77e2ebf7e291b7bb8dec,0xe03349a8d852b86e38dede2fbeebec,0x5aa9f5a77be9a78ae7d6f9b8bb5e0e,0x5aebf76efdf86d6bafe38bc4e2e6c3,0xe38e37c78e38aae1811010449f8bf7,0xb78e38a62deae2dab8bb8e38e37e38,0xc5a451ade0a1f80b7137e35e21869,0x1ed975b6326f1f80ede2dc77bee9f7,0xe03b46bed278278243d6de27e2abf8,0x8aab37d5c1380eaa21e2cb67b78b71,0xaafdf8203df80f7ab1e38aaeaf8a8d,0xb6ac78aa7bedbedaabe380f80ef0c2,0x1420efe38a71e2ae310f7e2ab6fe27,0x9ede35e381b82460f7df76a7ddaab7,0xb6daefdeaaa70830c5804dc2821e1c,0x13812edf88b1b69def21b86dbc2484,0x1c5187042df81450f7a430cd0c5e2b,0x9f8bedc78247185041e1e0441b8e0f,0xd453d0142141e05d6dbaeb6eb6a9ef,0xbe7bdcbafa810aa82212bab8b04bb1,0x1e786ac6f9679f80afd44b6daafe02,0x662c6e86db1b878d6ee359cd1f8789,0x20606b86aa2bb01048189e2986de19,0x185e2e1ae185e05] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_678 : R 12 0x49201001001001 0x1008 12 1 0 1 := C 12 13 0x49201001001001 0x1008 12 1 0 1 [0xd350e8a25699d78a2ba358f1d74df2,0xbec731d71d31e31befe31af8c74c6b,0xdf5a2bc6fd2ee12aece29c74be9b35,0xd14bebd545f5867c77e03a62e03df8,0xc6f72bbacb2bdf1af7c6ee16baea2c,0xd2ed6ec75e35b37a71a71bebbabe1e,0x143b38aeebceaece0eaecbb5d2fae2,0xaafbb8e2ee31ba6af5aeed66df4e03,0xaeed71deabf79b1b35d69bf1a71b2c,0xaeea9abb5deca86177b9dde6df8d6e,0xddee35d38debd7582fbb4c67bf5c66,0xb28bb7a78d2ed5da53d6edefe2bbb7,0xd6ca69ac69b7e1fc6eb2f66396fd6b,0xbb1b34e31d43771d74b35a75a75ba9,0x810184735a2b52cc77d35dc46aed1d,0xdf16833afc6cbabb0b0f8af1ba9104,0xbb1d6fc6fc77403bb7bf1decdc3528,0xd6ebeec78beedeeb31bdf7e9b38aea,0x37e2fbb7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_679 : R 12 0x44441001001001 0x1010 12 0 0 2 := C 12 13 0x44441001001001 0x1010 12 0 0 2 [0xa55e388a79e510e720e38e2ba2ccf4,0xae1becc37becd78deb1832f89e96c1,0xb75df7669bf0c5daf0ddebdeb1a7b8,0x8ec42c283b6c82cc319f88ece38e21,0x101275b1f129045a2da7886ca70c73,0xe29b71e38738e2cb29727ce9c30a2c,0xb73b69c30b21a708c48f8e14d78e1f,0xd7786796ce27089df8089e27e3882c,0x27808aa38960463d6ce10244e27e38,0x703b2cc60946078e38ac3e27e38e02,0x101e2ddf54609efc31e30b77661c6d,0xb2ddf87ede38b6c39db69b2bc380e5,0xbefaf7df0c73b78e12a2ce1c6f8e38,0x3b0442b377b3cde16cb7882cc0f6eb,0xe09068e2ce19b381b1c37243107df8,0x70224120a086c2dd75b2ca38a38d71,0xb89b0cecdc340ab0b0cab0a0830e8,0xaedd78e33c2d74f7e88b1c2de30e07,0xe29121c6be22961e10aeca78247e03,0x1c3e271f8e27cf8e02bede049cd8b8,0xe38e2fd7829e0c3e21c33b334c7e0f,0x285e0d4f8c7324314e20526d6b0e20,0xe38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_680 : R 12 0x42109001001001 0x1020 12 1 0 1 := C 12 13 0x42109001001001 0x1020 12 1 0 1 [0xa8619e238e1e178e38dc6884802b73,0x4afe010c3870e38e0681e83812a205,0xe29e38e02a9ec38bc40aaaaf5c8ae0,0x6b4bb7bf852fd72e38bea12be01e37,0xd6e196de382ed2f974bf5834e1ad37,0x52ddf2cb4bcea46c38e321b09b8e32,0xb77ae1b7872bd74cb5b77ca9b72a86,0xd38d5eab2c2ad6fbeb85eab8d54832,0x46ba6dcb4ab7aabc2eb75d2fcaee2d,0xaadb5c409b4606faeddf2b831b7d38,0xb70dc91852ed6edbef72fe01bf5b59,0xc2ad50435b78d6dbf4d06c377b0d74,0xb7f4] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_681 : R 12 0x40811201001001 0x1080 12 1 0 1 := C 12 13 0x40811201001001 0x1080 12 1 0 1 [0xf0738bade38e2ac78e38838b2edf3,0xaf1e29c12bade0de14056109a8b245,0xa9e0e7b6cd78e2cb78bb8c2ae316eb,0x8b89b8ba2c38e2ae03e2b6f8ddbb6e,0xdecaf8b4689eaecbb8c2ba8449c382,0xaec37deee02bb8c2ec2a9c3b78e03,0xe2dd6eb6a09eb2db2ed2dac606b0ee,0xdee892bb8decb6eaadb2eaedb2db22,0xdecbb5d03a778aee2bb77b26d77e03,0xd37c72b37caedeedf1a75ae6cae9e3,0xe380f8e2ee38e2ecb1c57781799b6c,0xc6ddf83f8571e2ee3495a7acaaccb5,0xaddd6db7196daf882ae2ac6eb75cb0,0xc2bd2ddf7bb0df00780f7e38bb50cf,0x138d2cdc40771c1c2ab71c2dba9df0,0xb5b2bd37b2b282e197b848d078aee,0xdf4b4fdebd0606ac2d4a7d41e35ade] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_682 : R 12 0x40405041001001 0x1100 12 0 0 2 := C 12 13 0x40405041001001 0x1100 12 0 0 2 [0xa490f80ebc38e1c428aaaa78af0b34,0xbf0a38838ab8a20c31ddc43866aa2a,0x484252df0c28bf0e04b77ab882dbe0,0xc2e090edaa8683bf8df8243c704b8,0xc28a9be1ba6dbf8a9c8201abb38a04,0xab7e1faa1dc180816db44e30e2ac2f,0xaadd6fb78d780b5bf0816812120c2b,0x683683130a38b60820106be00af092,0x2c72781e8d780c86ada9208711ca12,0x89adf8e38b78e35ddadf8878cebcb8,0xaa39f5877af7e2b869cf8e0909aa82,0xd73b38c37d71de1d71af5ae1a779eb,0xd70e28a780f2b5fb31e27c20e04c33,0xc77820b68d60deda1cdf3aa0de8c2c,0xcb8c2ad6dd7269d737a5fc10730c28,0xa2ddf8e1cb03bf8b6bd50e38404b77,0xaf3af8b70e38af5cf5435e10103e38,0xaefb30c6d6b1cf7d71cf7cedaf1c78,0xb30b6bc2d8f5a1ddf8e30b350ca0f0,0x120709d5cb101ac406b30decc2ca37,0xe33e2dcf8244d73c78244d6c0c2410,0x4981cd70a1cc71b30b2ca37ab8c28,0xe1cab569aab8a2ddeccb2e03c1c101,0x870c6b665a37af3cead73adaaac1e8,0xd71cf8e03ceba30cecdf0665c6bcf8,0x1a107b02e31decb30] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_683 : R 12 0x40081101201001 0x1800 12 1 0 1 := C 12 13 0x40081101201001 0x1800 12 1 0 1 [0xe23e2cbc50f0e04bb80c2bb8b30df5,0xe30ab1e31e38e0496ec6de2db2d0e5,0xc4605be2fc317e106cc2ee06109143,0xe38a67d38727a71e38c78b5d72d6af,0xb2ac166eab30cae6b8b389b0cb8ded,0xb2db2ccb0cb0c37bacb69c385ad6dd,0xc6da6dc29b6e9f7c30bb1c2ed33e2d,0x6e79e66d1ddbd30d2acf7d27b6ae27,0xa2eb34b49109067e34b3786f9f7be6,0x6f395bdeae2ec27bb8478e22df4bb2,0xe33978e022616c6138101cf39f7e38,0xd090eabc9103cdfbe7e38cdebe7df8,0xcb09a9878b72bf8bf3e04ded769e2f,0xdf3cb89b3b8b05b9e7c2eab8cefe2d,0x2460da46d845242183cf79b8e1cdf0,0xcf8e27a78b74a5ac6ad2fcb0b34845,0x6e1a74e2fbb4e2de066b0e2ce2dcf8,0x10904fde9decc77b307aede1b32e38,0x7eea4fd33b69e0e5acb33bb3b27df8,0xe2eb63867bf3aafe3846fd1fba9e38,0x9eebf376ea5c9efd383c447286dbe7,0x32b2a6efcf8be7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_684 : R 12 0x40021011009001 0x3000 12 1 0 1 := C 12 13 0x40021011009001 0x3000 12 1 0 1 [0xc2c2b22faae192a96406492b84d37,0xab3d41e091c4e38bebac8bf88aeb78,0x1d26ebe2bb67cefb78b6ae22aefe1b,0x12eba7b78af8b2dd6ac9dcefb70101,0x7b8aef8aebb242ca847b2e27d464b2,0xe021c8278089353e03138181b8112e,0xe1b4c354d0874430c7e061c8e381f8,0xe0b088e0a2d30880884c12890f81d5,0x28640ae06e0923827828618920a201,0xe38395086089e0459325514e101e09,0x40e3852a38f5cede0e084550188644,0x1aa0b8438e023862014c507818a04b,0xe38d2d7786cb1861b8e102b82b8e0a,0xe0528a0d6145088c8338a19d34d26a,0xe3828b1c308528817820318e083e07,0x4c2c4aa3878d0c528319028a2c21b8,0x4784c91705b8e022780874784d74f8,0x186e386f87480f0875b6ad6d9f1249,0x1c3e1988914508d185e05e052cb6ca,0xe09542e0b2d524ae11390e0ee11288,0xb91409e38e38210278d3838a34ae15,0xa16c4678351e382382041b8e0de38,0x1b838a1380b4caa40a0b8682384378,0xe0e10a38228214418218b545084278,0x1c634e1061022ce102104278e2875b,0xb72ceeb2de2ae388f8e1bb74e0814d,0xbaecb86eabf89f8cae] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_685 : R 12 0x40005001401041 0x11000 12 0 0 2 := C 12 13 0x40005001401041 0x11000 12 0 0 2 [0x8a0e222b82c98381c7d6d7c72480b7,0x4acc0704e80a04e05249e7a849ee38,0x3b2badb75e20d2f1c9b6dcf1a28e1c,0x3a9822d0a288e2038eb347b23b279e,0x289247e0a1c310e4ce10d287103241,0x79a79a10337824be03e0b54f143045,0x204792492e2869e112a38e22a387a2,0x5f4893853c334e21f245045101708,0x2b827804925220e2890782881c2205,0xcd0bf1d0ea385490483ca28fe38809,0xe0725d2ae492e10cb5288c38e2d267,0x1c7383e09e0ac3240740722d20ac6e,0xe0f1432c91442474040784412525c9,0x2972b8e222b8857e03255e10297251,0x24110804b1c564407848be040df41c,0x3882432043852810c88204041c171c,0x4104102471cf2414841c8178203150,0xb903b83481dee1ccb8e1e43872e820,0x408822812b7470f48849ea9c1f87b0,0xc7071ebb40f82cd142487e1a052341,0x4cd710c32cf326acf5af5c1c7ae82a,0xc814d482e1c4830420c84087141dc,0x2783f834d34f3d02420787386d21c1,0x2432cb1c20870e185f2383784ce38e,0x81080d438e0f3ce209284e0d082407,0xcb148b89712247410e382f8687248,0x28808d0cfa090ce14f2c23850cb245,0x14208a090248178282e072451483c8,0x822837204083480d020d21020908e,0x3c738908243814e08a14e2823822b8,0xa] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_686 : R 12 0x40003001101009 0x21000 12 1 0 1 := C 12 13 0x40003001101009 0x21000 12 1 0 1 [0x6cb6cb3c73861a0706705238142077,0x185246e3808e10f08424e28f45a18e,0x37818e28238a085e381f8a1ae38d02,0x2443c46b80b881ae080841b818e3c6,0xd46cf289a5471441c624724214d142,0x1ca3c514f3c1e3838e1c908811be20,0x17840504510918610a1841c6138055,0x2c43c611154f38b045e38419048155,0x393e0f2471785cf18f2383ce11538b,0x20418e10414920120e04e0501f83c6,0x430c6cc6acf86b8beabf3d383cf438,0x21b70d37820125308d04e130a30a38,0x1c7e3806e091234d502104920902c2,0x4413c104d1b838534d2ce1c7278e09,0xb8189e1d4a15c70411c70413b8150,0xe0f3c13c1247182248201e1cd38186,0x74faaac2dd786eac2fab0bead3814f,0xc4f204c2f189c1dc3069a1aa74fab0,0xce8b6dca3d046b2126d38b34cb8c38,0xe06178282182bf8cc2d2ab440b0b78,0xe1b204b73e2ccf47b4cea6ef2e9b72,0xb74ab0c2aca1ca16f2134e0faf876d,0x3f4b4976ac2dcf4c2fb6ad2ab5eb74,0x778e1cb5c106d1cbb212e1b025dbaa] (by decide +kernel)
private def n_687 : R 12 0x1001001001 0x1000 13 0 0 1 := S 12 0x1001001001 0x1000 13 0 0 1 54 (by decide) (by decide) [(0x78001001001001,0x1002,12,1,0,1),(0x55001001001001,0x1004,12,0,1,1),(0x49201001001001,0x1008,12,1,0,1),(0x44441001001001,0x1010,12,0,0,2),(0x42109001001001,0x1020,12,1,0,1),(0x40811201001001,0x1080,12,1,0,1),(0x40405041001001,0x1100,12,0,0,2),(0x40081101201001,0x1800,12,1,0,1),(0x40021011009001,0x3000,12,1,0,1),(0x40005001401041,0x11000,12,0,0,2),(0x40003001101009,0x21000,12,1,0,1)] (by decide +kernel) ⟨n_676,n_677,n_678,n_679,n_680,n_681,n_682,n_683,n_684,n_685,n_686,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_688 : R 13 0xf8018006002401 0xa002 11 3 0 0 := C 13 12 0xf8018006002401 0xa002 11 3 0 0 [0xaf8a00c542cc32c384b0e12430b84,0x6e2022d17d146b0ee270b241b8e01,0x4ee384d20f8c47b82b890861d2086,0x43844c20c2067301b8050182c248ae,0xc08188586c14142cae830bee] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_689 : R 13 0xbc018006002401 0xa002 11 3 0 0 := C 13 12 0xbc018006002401 0xa002 11 3 0 0 [0x8060b80468881c3e3848308504212e,0xac1c2c0846d6ab01b8484c0592019c,0xbe2803144184e02830c2c930a78b6f,0x146050946b10042e0b088482188502,0x43814622a330c388881b8da4416c09,0xe] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_690 : R 13 0x9e018006002401 0xa002 11 3 0 0 := C 13 12 0x9e018006002401 0xa002 11 3 0 0 [0x19081ce011a24830420470c21c112e,0xb6b070b0211b5aac064121304a0790,0xb420d0e01138730084830c2c084c30,0x70159072a245181b10042087e12c35,0xb2b72ddb0390e101881c58de7c8078] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_691 : R 13 0xd5018006002401 0xa004 11 2 1 0 := C 13 12 0xd5018006002401 0xa004 11 2 1 0 [0xb5fc6e4c7e1baf1bf1bebe2fbebd73,0x85fbee0d3befbb1c6be16e1c92ad78,0xb5faf5e1db38bb1256d577655781ed,0x1491f81c3c6bd757efaf87af8b8bf8,0xb71484e057c50437f849f04308312e,0xbf8b2cbebe2192ec60b2f403af538f,0xd62d49078107bf57eb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_692 : R 13 0x95418006002401 0xa004 11 2 1 0 := C 13 12 0x95418006002401 0xa004 11 2 1 0 [0xc609a4daae2bda9bf6124da292ac73,0xb35bc49419388b186fe0183196cb78,0xd6b8b6a60dafb35938b229368efc78,0xaf88b1e1fe36bf1dad0c9c76b71af5,0x71db5c6fbd5acc9aab31d52775c78,0x9b87c4c697c9e01af57eb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_693 : R 13 0x92498006002401 0xa008 11 3 0 0 := C 13 12 0x92498006002401 0xa008 11 3 0 0 [0xdacc1dcf6d73bf88f3e33876d69bf2,0x1b30e2f39ecf5dac] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_694 : R 13 0x9085a006002401 0xa020 11 3 0 0 := C 13 12 0x9085a006002401 0xa020 11 3 0 0 [0x8a0cdfb5cb38d73db8db8cf1cf1dae,0xb35c84090c2971c1b8130b1c704c01,0x35c2b92b8b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_695 : R 13 0x9021c086002401 0xa080 11 3 0 0 := C 13 12 0x9021c086002401 0xa080 11 3 0 0 [0xce18d612506e7ab72aaa4087404bb1,0x7387acda9042d78061cf205cab6e21,0xd70973af0cf28f8070c9cb30e2bbaa,0xf3f86eea6eadd96971d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_696 : R 13 0x90119016002401 0xa100 11 2 0 1 := C 13 12 0x90119016002401 0xa100 11 2 0 1 [0xb73e31bb2bb8e2eaf8b659638edc35,0x95fbb1272b88549b78b70b6ec6bcb8,0x66db6bb39b89628b1773c628ef7ee,0x6cb5a5cafbe3423bc7db0ae0ba3aee,0xcf3bb81f8403cdebb1da3] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_697 : R 13 0x90058106402401 0xa400 11 2 1 0 := C 13 12 0x90058106402401 0xa400 11 2 1 0 [0xcae0738b07f0e01c2dcec3acd72bb6,0x935c30bb0101caed6ecefe22ce3af5,0xb9f7e6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_698 : R 13 0x90038046082401 0xa800 11 3 0 0 := C 13 12 0x90038046082401 0xa800 11 3 0 0 [0xc8412ce0eb22bb8bb2cb843806ec35,0xbf8cc1833daec0e8b3b76c2e96cdae,0x2470efbb3e23763cf38dfe24cf3af2,0x11c104740624f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_699 : R 13 0x90019006102411 0x1a000 11 2 0 1 := C 13 12 0x90019006102411 0x1a000 11 2 0 1 [0x38c2c83c6049185043183438403042,0x7121b83830450c12384d11430cc212,0xc18043e13e25c66e2fc76b2cd83076,0xce160563b3c33e0be131c1953] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_700 : R 13 0x90018806042403 0x2a000 11 3 0 0 := C 13 12 0x90018806042403 0x2a000 11 3 0 0 [0xa69ae5e29970e2bb75bf2b9bbf5c76,0xc3133e2fb297ec970c78e387034f1,0xaa472cc1cb38cf3bb5cf8baeaf2e29,0xaf2e2ce32938d7170212a91cb0212a,0xcaa72caefbb3402404cdde2f871b78,0xe2092abb2543543c75d71c78caee2b,0x120cf3ba4cf3bb8a460a0730b5e833,0x71fbc34efbb3e2ec78c166e5b72d44,0x6eb0ddbebaaec83e0be269787f87f8,0xbb0baec6f833ceabeb0eab8fcea8a2,0x995ccf8e1dbb5a70cf8c30d71] (by decide +kernel)
private def n_701 : R 13 0x80018006002401 0xa000 12 2 0 0 := S 13 0x80018006002401 0xa000 12 2 0 0 52 (by decide) (by decide) [(0xf8018006002401,0xa002,11,3,0,0),(0xbc018006002401,0xa002,11,3,0,0),(0x9e018006002401,0xa002,11,3,0,0),(0xd5018006002401,0xa004,11,2,1,0),(0x95418006002401,0xa004,11,2,1,0),(0x92498006002401,0xa008,11,3,0,0),(0x9085a006002401,0xa020,11,3,0,0),(0x9021c086002401,0xa080,11,3,0,0),(0x90119016002401,0xa100,11,2,0,1),(0x90058106402401,0xa400,11,2,1,0),(0x90038046082401,0xa800,11,3,0,0),(0x90019006102411,0x1a000,11,2,0,1),(0x90018806042403,0x2a000,11,3,0,0)] (by decide +kernel) ⟨n_688,n_689,n_690,n_691,n_692,n_693,n_694,n_695,n_696,n_697,n_698,n_699,n_700,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_702 : R 13 0x8000c004202935 0x22008 11 3 0 0 := C 13 12 0x8000c004202935 0x22008 11 3 0 0 [0x24f2522813d42463891c124c314183,0xe3833518124704c24618f2473c9052,0x1c6d5b6d7bf51cf6db6d73cf1d43b2,0xa386d41281] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_703 : R 13 0x8000c004206455 0x22010 11 2 0 1 := C 13 12 0x8000c004206455 0x22010 11 2 0 1 [0x781b6e79fc76e383d2e384cc4010cb,0xe1d4363014544752386efb78e11bac,0xe386013124b83f5ab6cb8c8ce21db8,0x21230c1c31c12414883f8247e10d78,0xe1020f3f85f8e1115450c7435f83c9,0x4c238d492383092083381c5e38e10,0xe182124b5e13210e0c178] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_704 : R 13 0x8000c004223095 0x22020 11 3 0 0 := C 13 12 0x8000c004223095 0x22020 11 3 0 0 [0x146836e34b0118f2c5049e05078183,0x1c3c1254e182463c92460452c1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_705 : R 13 0x8000c004306115 0x22040 11 2 1 0 := C 13 12 0x8000c004306115 0x22040 11 2 1 0 [0x243e0ce05281e382c52c31f8078146,0x40c141e0328c4b814ae23e07243e0a,0xce380d0305e010cb338e0c278438] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_706 : R 13 0x8000c004a12215 0x22080 11 3 0 0 := C 13 12 0x8000c004a12215 0x22080 11 3 0 0 [0xe080c8e084563cae38e06e1b3ca2c1,0x39147831b28b178e063b56cf2cb30e,0x2033f8e383c314b2070de286675183,0x1b1a922dd5db78387e0e1f50cc383] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_707 : R 13 0x8000c024302815 0x22200 11 3 0 0 := C 13 12 0x8000c024302815 0x22200 11 3 0 0 [0x5d3e0f18ae0104e0f8e09af5e013c5,0xd78e382787cf25121c381388048197,0x781ce0f81c70db1934c904e3cc2ab,0x1c35c820f3880c3e09] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_708 : R 13 0x8000c104603015 0x22400 11 2 1 0 := C 13 12 0x8000c104603015 0x22400 11 2 1 0 [0x501850c50c71c31524b840fe0e048,0x3dce0e143e0e4c5406e0349238e60f,0x4050584b861238e2b840614ec8f712,0x50904e38904e28e3f840e3cb04b157,0x1ca18f0c13ca28a60a18e3d8e1024f,0x6d46d40ca28314a3812891c10cf278,0x1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_709 : R 13 0x8010c044212015 0x26000 11 2 1 0 := C 13 12 0x8010c044212015 0x26000 11 2 1 0 [0x74d81312b75041cd8e012923810c6,0x28b2ca258598243e0338b075385072,0x3830522430522d8045d8c0c32cecc9,0x51820e1ca4872882092496125c1817,0xc36db2638e38e0b0d766053680330c,0xaf0920c1c3b5a07281e2f203cf8e1d,0xc922010ce3ce288e1307175dc5c72d,0x3882925170f826d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_710 : R 13 0x8080c104222015 0x2a000 11 3 0 0 := C 13 12 0x8080c104222015 0x2a000 11 3 0 0 [0x2cb20e2b82cc2c804b2382f82c8383,0x2882c62f823820b308c973cb206238,0xe09673661178e091411782c1174e30,0x1450415c623840f2b8e1004c24b045,0xe1bd592c51c86144083852cee10c8a,0x6c7c88] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_711 : R 13 0x8400c404242015 0x32000 11 2 0 1 := C 13 12 0x8400c404242015 0x32000 11 2 0 1 [0x24c2b640b250e0c221bb623820e181,0xa9ed8a3090f533650c0c8278c6fb8e,0x3853c31984c55060d01ca18c0c928e,0xe031c6d8c60861414e1585033c93c3,0x8eebb3cf3c74ceed2ebb1d7866f147,0xd35e25af1206e2baa8e18e2be1cc36,0x25c70d2bd6cd30c68] (by decide +kernel)
private def n_712 : R 13 0x8000c004202011 0x22000 12 2 0 0 := S 13 0x8000c004202011 0x22000 12 2 0 0 2 (by decide) (by decide) [(0x8000c004202935,0x22008,11,3,0,0),(0x8000c004206455,0x22010,11,2,0,1),(0x8000c004223095,0x22020,11,3,0,0),(0x8000c004306115,0x22040,11,2,1,0),(0x8000c004a12215,0x22080,11,3,0,0),(0x8000c024302815,0x22200,11,3,0,0),(0x8000c104603015,0x22400,11,2,1,0),(0x8010c044212015,0x26000,11,2,1,0),(0x8080c104222015,0x2a000,11,3,0,0),(0x8400c404242015,0x32000,11,2,0,1)] (by decide +kernel) ⟨n_702,n_703,n_704,n_705,n_706,n_707,n_708,n_709,n_710,n_711,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_713 : R 13 0x8000a00408203f 0x42002 11 2 1 0 := C 13 12 0x8000a00408203f 0x42002 11 2 1 0 [0xbeec6de092c73c73cb1c9e38e38188,0x1cf1db1c9e38e381b8b5f3f2e0b3f0,0xe09e38e065dbbec30ad183cc278e0c,0x30a24e1f8e38e06e384491cb1f82ca,0x289e0be3850ae0938b1c71cccea789,0x247309e0918be38bb8e30d5f3f81f0,0x381dd1d1e381ca4781c9751e0a1cf] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_714 : R 13 0x8000a004082157 0x42004 11 1 2 0 := C 13 12 0x8000a004082157 0x42004 11 1 2 0 [0xe03e092f81cc278e032c7278e380c5,0xcf6bf80c9e0c2c3e2f5c938b1f86cb,0xbece31bf5e38e17cf80cbe38e38b6d,0xe2eb2fcf8c6fbf8c69cce7efc6ab33,0xe38e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_715 : R 13 0x8000a004082927 0x42008 11 2 1 0 := C 13 12 0x8000a004082927 0x42008 11 2 1 0 [0xce0c9106e042431b8e38e3810a0c7,0x30e38ee0c6045f8e36183e38446304,0xe1030318a403389e031045c9be324c,0x610c7cf252109e043c3389306] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_716 : R 13 0x8000a004086447 0x42010 11 1 1 1 := C 13 12 0x8000a004086447 0x42010 11 1 1 1 [0x144309449e0ce381075d11f87d10c8,0xe0d78cb6111e38303ab1cb6e07e38,0xe210c5e11338e383c4e38e03e04310,0xe0b2f8e0c811804116c71b1b7f8451,0x37cb1c72cb2ed5632cf64f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_717 : R 13 0x8000a0040a3087 0x42020 11 2 1 0 := C 13 12 0x8000a0040a3087 0x42020 11 2 1 0 [0x1b8285e383d224ae382783cae0e2c3,0x2c510e1243985cb238e38238438238,0xb8a14454f55714938b24b1466c9757,0x38e2c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_718 : R 13 0x8000a004186107 0x42040 11 1 2 0 := C 13 12 0x8000a004186107 0x42040 11 1 2 0 [0x4b818540745d1502b8e0b278e380c4,0x3c730558328b1cc1b829d2f8b2cb34,0xf1f8307e05] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_719 : R 13 0x8000a004892207 0x42080 11 2 1 0 := C 13 12 0x8000a004892207 0x42080 11 2 1 0 [0xa9254ae08e383b854ee35338144e03,0x6463854787ce556d38e057c6548e08,0x2921cfe0b18be0b138e0ee0b1f8338,0x4556cf28f1041192f8e0ee0b1c8147,0xe1c614e56b6cb2c41cb138338e1f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_720 : R 13 0x8000a024182807 0x42200 11 2 1 0 := C 13 12 0x8000a024182807 0x42200 11 2 1 0 [0x457e11e380c83c46445c9e38e380c5,0xe388e156129b278e11e19e380f8e0a,0x3f8af824a1f8e38e083c3e122b8e0c,0x10e8912191385f821918a286284304,0x2785c41f81f84470d1e0c6d1e0c10c,0x109456e04e0ee380c93953841d7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_721 : R 13 0x8000a104483007 0x42400 11 1 2 0 := C 13 12 0x8000a104483007 0x42400 11 1 2 0 [0x24f2780c528be0828b3d55c9e03204,0x1463902882831c3e1f24e2f82f8e38,0x23888ee09e0b3ca2f8e38e0fe2354b,0x2903b82c828e28e192e38e38392e0b,0x18b36e38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_722 : R 13 0x8010a044092007 0x46000 11 1 2 0 := C 13 12 0x8010a044092007 0x46000 11 1 2 0 [0x2d8111206e0b44ae382382c838a1c3,0x23820448b44438e11923838a3c4e19,0x3b824ce3814438b20b20b207e0420a,0x107249cb6149657206e081782383b8,0xe3838b1b830a2f8e3820c38e2f8e38,0x2cc20b1aa2461c43842cbe04185144,0x8383d2e0b7451dd2f8e08112e14138,0xd89e3828cd32e18331a361b847828a,0x989e0b6071492441e6638d8928458a,0x1420f1e2a8420b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_723 : R 13 0x8080a1040a2007 0x4a000 11 2 1 0 := C 13 12 0x8080a1040a2007 0x4a000 11 2 1 0 [0x2083985c86086460c53856470c50cb,0x10a2b8287183e0a40c20ae1dd75b04,0x20a38314e38420a0ce3b8e122451c9,0xaf551c778e1b38a29d38754720a1b8,0x8c7e033c5d57e38e1fe21aeca6bb29,0xaf1769cabd6cb081070dde350ed8ed,0x328e9bb3757cf1749155743] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_724 : R 13 0x8400a4040c2007 0x52000 11 1 1 1 := C 13 12 0x8400a4040c2007 0x52000 11 1 1 1 [0xbf0b0611bc70e03e071ef1c7b6bbb6,0xd35aecbf5c74ba8304c38af0c04a6a,0xd73e1e1c80c6d44d04d21d33d6ed6c,0x904d38bb172ebb0bb5c2cd28b2dcef,0x92cc1041cb38e0c0d051c72451471c,0xb386d9aaee1b66abb3771bb5e21bb3,0x306e9b5bd71bf5bae] (by decide +kernel)
private def n_725 : R 13 0x8000a004082003 0x42000 12 1 1 0 := S 13 0x8000a004082003 0x42000 12 1 1 0 2 (by decide) (by decide) [(0x8000a00408203f,0x42002,11,2,1,0),(0x8000a004082157,0x42004,11,1,2,0),(0x8000a004082927,0x42008,11,2,1,0),(0x8000a004086447,0x42010,11,1,1,1),(0x8000a0040a3087,0x42020,11,2,1,0),(0x8000a004186107,0x42040,11,1,2,0),(0x8000a004892207,0x42080,11,2,1,0),(0x8000a024182807,0x42200,11,2,1,0),(0x8000a104483007,0x42400,11,1,2,0),(0x8010a044092007,0x46000,11,1,2,0),(0x8080a1040a2007,0x4a000,11,2,1,0),(0x8400a4040c2007,0x52000,11,1,1,1)] (by decide +kernel) ⟨n_713,n_714,n_715,n_716,n_717,n_718,n_719,n_720,n_721,n_722,n_723,n_724,trivial⟩
private def n_726 : R 13 0x8004002001 0x2000 13 1 0 0 := S 13 0x8004002001 0x2000 13 1 0 0 55 (by decide) (by decide) [(0x80018006002401,0xa000,12,2,0,0),(0x8000c004202011,0x22000,12,2,0,0),(0x8000a004082003,0x42000,12,1,1,0)] (by decide +kernel) ⟨n_701,n_712,n_725,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_727 : R 14 0xf8050012004401 0xc002 11 2 1 0 := C 14 12 0xf8050012004401 0xc002 11 2 1 0 [0xe38047e051de341378e2b378c410c4,0x6063d64864b25860851efc70047252,0x1c2e1208522e098302b81e01c78bb0,0x2105100a4c264071ace03587af1b85,0xc608940af0c10e11f1c300c5206201,0x2e5e1c6e964] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_728 : R 14 0xbc050012004401 0xc002 11 2 1 0 := C 14 12 0xbc050012004401 0xc002 11 2 1 0 [0x4010c9be00454b80c1e36b565a0c04,0x805810bf1b6ee2d1c3b43e01049407,0x481086056c30192a60e2f58608504c,0x907586824c229824acb8544b0411d0,0x871bb895fb70c05088202052da4c2f,0xb97] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_729 : R 14 0x9e050012004401 0xc002 11 2 1 0 := C 14 12 0x9e050012004401 0xc002 11 2 1 0 [0x2434b84d68304ad0f8b304f03d0044,0x510830d832451d13f8838b4548c24b,0xc22c064b81833518810910eb489587,0xe38c2eb8b041412042192e1fb52041,0x222c3051ebb8be0238b38824c36d88,0xe257e7b70903062bb082c050182181,0x8ae938042d6e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_730 : R 14 0xd5050012004401 0xc004 11 1 2 0 := C 14 12 0xd5050012004401 0xc004 11 1 2 0 [0xb8b8ad138e26e388b592c8b88aec73,0xd6c9edb2bb4d9788af0afade9b5c65,0x9219ebe2bbf18abbb19ebaebaebe0b,0x82ec45d78c6fbade27af5b67d6eac9,0xc78b359ec9adba26229f87eeb3596d,0x9351f1ae797826d4841ebbf88abbee,0x4924871c9078e24c71c66d65e04e01,0x1440874200841c4202e081c81b1101,0x3470b1af834210d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_731 : R 14 0x95450012004401 0xc004 11 1 2 0 := C 14 12 0x95450012004401 0xc004 11 1 2 0 [0xd9b2c4db8db5e041383611047b6c73,0xe2fc669b88a6d6bc76622829bf1e2d,0xe01db87e7e077e9b60db5dafac162b,0x1f6aef0afc76af5d441c4060b0bd43,0x3030c31d87ef61fbf18e6e26bf69e5,0x101a78d6fd8426b10706fc6f4841c9,0xd10210130408208607886fc47] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_732 : R 14 0x924d0012004401 0xc008 11 2 1 0 := C 14 12 0x924d0012004401 0xc008 11 2 1 0 [0x76fc1ab1ec2fcafcb8cef872d73c36,0xbf0c2fb2fd72cf3] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_733 : R 14 0x90254092004401 0xc080 11 2 1 0 := C 14 12 0x90254092004401 0xc080 11 2 1 0 [0x101324875d61773caebefaf0af0bb6,0x116416e07484344422cf0cb1078041,0xe041471f81c4070ceea65e38797348,0xcabae26a00b51eb347084102e20] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_734 : R 14 0x90070052084401 0xc800 11 2 1 0 := C 14 12 0x90070052084401 0xc800 11 2 1 0 [0x416133cb5cf5aee8e39b29b282ec76,0x44865d66ae6e2eae6e2eca2c70b82,0x1ec0909b5c6e112682832e31c09347,0x2c7085045042e0c2f8050] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_735 : R 14 0x90058016006401 0xe000 11 2 1 0 := C 14 12 0x90058016006401 0xe000 11 2 1 0 [0xd50d47044ca051e5121902451c112e,0xd6bdafcd2132c1e184c22c321b3071,0x441a24011301a20561308b68b6be0,0x104c38760b70e2b930b258b1ac6890,0xaf2318102436c20b70b524a2930b32,0x7e1] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_736 : R 14 0x90051012104411 0x1c000 11 1 1 1 := C 14 12 0x90051012104411 0x1c000 11 1 1 1 [0x19f20b3412410c8e031873430c6042,0x3486010461aecb2bb634c1470c3188,0x216422b108b0cf2d6ecb6208692] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_737 : R 14 0x90050812044403 0x2c000 11 2 1 0 := C 14 12 0x90050812044403 0x2c000 11 2 1 0 [0x2070c4acb238c025e9ba9c2bbb6cb5,0x6b08adc36cf84e9a6bdaec02136b0d,0xc6edb6b894e2930cb3db0971db11f0,0xcebe021b8bc8c86e02db3cec6a4b9f,0x9f19b0526cabe339b85afcefda2426,0x7f6ce59ecbafc851c20afc44e3889f,0x19f1131df1c2cf1daec78db3e2c8ae,0x9a4ae5c31c72aefe2cdb28acba7af3,0x58d0912cf0c224240d34912bda2c8c,0xe0d221183] (by decide +kernel)
private def n_738 : R 14 0x80050012004401 0xc000 12 1 1 0 := S 14 0x80050012004401 0xc000 12 1 1 0 52 (by decide) (by decide) [(0xf8050012004401,0xc002,11,2,1,0),(0xbc050012004401,0xc002,11,2,1,0),(0x9e050012004401,0xc002,11,2,1,0),(0xd5050012004401,0xc004,11,1,2,0),(0x95450012004401,0xc004,11,1,2,0),(0x924d0012004401,0xc008,11,2,1,0),(0x90254092004401,0xc080,11,2,1,0),(0x90070052084401,0xc800,11,2,1,0),(0x90058016006401,0xe000,11,2,1,0),(0x90051012104411,0x1c000,11,1,1,1),(0x90050812044403,0x2c000,11,2,1,0)] (by decide +kernel) ⟨n_727,n_728,n_729,n_730,n_731,n_732,n_733,n_734,n_735,n_736,n_737,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_739 : R 14 0x800480108040f9 0x14002 11 1 1 1 := C 14 12 0x800480108040f9 0x14002 11 1 1 1 [0x3cb282e0b24de09e023cf2cde0a048,0x8b05092c90942c204904928cb28282,0x48c30940bd0c2c941b6f1e026c224a,0x28904d07804c2b8a1e04a0823492e2,0xb8284f536cc9582d2208d24a2f828d,0x29440a3cd3d40b6d649b4d75cb6d32,0xe0f0789312f63090422f4309042042,0x242cd8d144c9ac928fa7858a089e33,0x28cf2d8a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_740 : R 14 0x800480108040bd 0x14002 11 1 1 1 := C 14 12 0x800480108040bd 0x14002 11 1 1 1 [0x261e382cd27324144ae0874ab2fd76,0xaec46b3412edaf8ce2293c5dcf82ac,0xc78281b2fbef9815088202f82f1e2f,0xc72cf8189d25b2fbf48209b2bb1d35,0xe1153278f281acf359071c78d35c1d,0x18f2c9189301638ccae0a25fe0f054,0xc32cc8cc9301cb4e082cc4c9209201,0xd11bf5c56a3241d3462c8bb4188d2b,0xc082c8306cf3c8ae383c9246bf0af5,0x246889e062b82c6c41cf33c8c94273,0x164cb4d82412b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_741 : R 14 0x8004801080409f 0x14002 11 1 1 1 := C 14 12 0x8004801080409f 0x14002 11 1 1 1 [0xe0a4f1e3325f24914b28824846fd76,0x18b86216fe31e2faf346b20be2be38,0xd75bb1189d6fd3824a278146e22bcd,0x774d4b2eb2d3b71474d787f4cdf92e,0xd38b6e28832014a6f026d7f83df188,0x205205e1123860d50ace2171478cc8,0xe2f5a8cb8e30b3898d406d38c34cb3,0x2efcf3c88e383c91b8d34d5dd4bc6f,0x1b33d8e333d02102caa2fc8a18c18a,0x18be052b82c62c9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_742 : R 14 0x800480108052c9 0x14008 11 1 1 1 := C 14 12 0x800480108052c9 0x14008 11 1 1 1 [0x14de0580b0b8350294e1061814a101,0x3c43f334860234a20d508344202584,0x60a2161442884450b848229360a208,0x2eb33108108142e0b14860228f348] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_743 : R 14 0x80048010846189 0x14020 11 1 1 1 := C 14 12 0x80048010846189 0x14020 11 1 1 1 [0x2a041804611414104a10a3f8105042,0x958430511a136] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_744 : R 14 0x80048010a0c289 0x14040 11 0 2 1 := C 14 12 0x80048010a0c289 0x14040 11 0 2 1 [0xe0b40b09218634c28c4cc1b6281105,0x659d765b844b04a20d3582cae1050d,0xc542f5088b14138e12c44348056538,0x582f8e232f8898e0428d20405f2f8,0x81174b751108] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_745 : R 14 0x80048011824489 0x14080 11 1 1 1 := C 14 12 0x80048011824489 0x14080 11 1 1 1 [0x18ce1343830d04c4d32cce132f8142,0x4610874d18810818c15a141138501,0xd192e08305] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_746 : R 14 0x80048018884889 0x14100 11 0 1 2 := C 14 12 0x80048018884889 0x14100 11 0 1 2 [0x87823820650fe10138d34478e16081,0x58216185114809d74a08524a104e38,0xd4554910d24a08834d34de2d138e38,0x225ada9d4425976de02] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_747 : R 14 0x80048050a05089 0x14200 11 1 1 1 := C 14 12 0x80048050a05089 0x14200 11 1 1 1 [0x2984b658f2e2af4d8be0f48924b086,0x2a068128b6f060b48f274d492c9538,0x160d824843d2201166996e0a212204,0xa34223834f2042ca04904f08f044] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_748 : R 14 0x81048210844089 0x1c000 11 1 1 1 := C 14 12 0x81048210844089 0x1c000 11 1 1 1 [0x30641828f40a3cce103024d030f101,0x28912ed884cf09020c636206238182,0x3c4e0c6c6305d8624420a50c24a208,0x28424524ad18d9324f28c24211308f,0x2091b82441913c9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_749 : R 14 0xc004a010904089 0x34000 11 1 1 1 := C 14 12 0xc004a010904089 0x34000 11 1 1 1 [0x4b3c1045cf8341c74c45e38141282,0x33830f2c15a12d34383f83cbe0be0f,0xa1010534410f3cd3cd2813cd3713f8,0xe0904824824b04c1881094484c8128,0x3c528121914120128fe1e3cb113109,0x78e20e381086cf64a108101492241,0x10c245204b6d10be2ce1d138b6cd41,0x34f205] (by decide +kernel)
private def n_750 : R 14 0x80048010804081 0x14000 12 0 1 1 := S 14 0x80048010804081 0x14000 12 0 1 1 3 (by decide) (by decide) [(0x800480108040f9,0x14002,11,1,1,1),(0x800480108040bd,0x14002,11,1,1,1),(0x8004801080409f,0x14002,11,1,1,1),(0x800480108052c9,0x14008,11,1,1,1),(0x80048010846189,0x14020,11,1,1,1),(0x80048010a0c289,0x14040,11,0,2,1),(0x80048011824489,0x14080,11,1,1,1),(0x80048018884889,0x14100,11,0,1,2),(0x80048050a05089,0x14200,11,1,1,1),(0x81048210844089,0x1c000,11,1,1,1),(0xc004a010904089,0x34000,11,1,1,1)] (by decide +kernel) ⟨n_739,n_740,n_741,n_742,n_743,n_744,n_745,n_746,n_747,n_748,n_749,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_751 : R 14 0x80044010204935 0x24008 11 2 1 0 := C 14 12 0x80044010204935 0x24008 11 2 1 0 [0x34d2862462891f8281347486486303,0x24704618f1ca04625250924ae092b8,0xa1921c6046e0f28c3c73cf1f8281] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_752 : R 14 0x80044010225095 0x24020 11 2 1 0 := C 14 12 0x80044010225095 0x24020 11 2 1 0 [0x2055010d61412b822fdb8203143046,0x32c10c190b283] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_753 : R 14 0x80044010a14215 0x24080 11 2 1 0 := C 14 12 0x80044010a14215 0x24080 11 2 1 0 [0xf8e144432c61b66c8211588e062c1,0x505db850c1b8e112881b844a3073c5,0xb20a80a14b23882fd692cd] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_754 : R 14 0x80044014244415 0x24100 11 1 1 1 := C 14 12 0x80044014244415 0x24100 11 1 1 1 [0x2c32c50cd30358d3057cf0d0e03046,0x1c1e0de100efe1424b3d00782cc249,0xd86084381cb2101f834705015e048,0x30b0c3e160cc2083f86c81c5e09338,0x1f0e382cf241227d78048e3830be38,0x11e03e0c44c24d2c37780c7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_755 : R 14 0x80044030304815 0x24200 11 2 1 0 := C 14 12 0x80044030304815 0x24200 11 2 1 0 [0x238224886e050f82ab88890616fcb6,0xa33adebefe28b35aefbec9c8a0a14c,0xbf2c85071bebbec618e1a7b8659e24,0xf8c20a6cd6fcf56698294481a38c5,0x403bed178803d4614ac9ecdf81eaec,0x4f0431b2bed7b082f1a8d4614190c,0x1c330814c287141043] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_756 : R 14 0x80044110605015 0x24400 11 1 2 0 := C 14 12 0x80044110605015 0x24400 11 1 2 0 [0x4980c35f84833ca34ddac362150046,0x483c093d02cf0d428114be18376d43,0x509e3834a0f8c383ca0cd2cad32e25,0x3783c748f14ae0d0f80d4619614148,0x4a2052d0e0a2cf20a0f8285e1a14a,0x48368a2a44900451d44032283f8045,0x254] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_757 : R 14 0x80044811206015 0x24800 11 2 1 0 := C 14 12 0x80044811206015 0x24800 11 2 1 0 [0xe0b48c238e0b20678818120b181303,0x51a5052052c82072052f869028148b,0x6921482195b050530c2461494f8053,0x509301cf3a6cc2fd78cefc07b70236,0x53052da1c5316] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_758 : R 14 0x80844110224015 0x2c000 11 2 1 0 := C 14 12 0x80844110224015 0x2c000 11 2 1 0 [0x2ae406e0b1ace10434e2e1aed72201,0xcce0a319192d542d22491b232cd8c,0xc27d4b5ecc131cb2b86873d6c29488,0xd563070d6e14238b3648a21420c178,0xc53472ca1465860c80cb203205276,0x176c0a19a288d4529850d5ca2f0c8a,0x434610428da98e9b3661097876cd88,0x51414c2166ca18a24f2851860c3245,0x2bd5420528a0f8ad25e2245] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_759 : R 14 0x84044410244015 0x34000 11 1 1 1 := C 14 12 0x84044410244015 0x34000 11 1 1 1 [0x596e0a25061879a6907b82ad06eb36,0xe1629a2b891420cc30c30c03608e08,0xc061ef0c8e066f02c61852c6185bf8,0xd7414c04c28c1c51b0bc329b9e7770,0xcc3baeaebaf80f1d71c6ebef9e8a2c,0x9f38386b3d31b34cecce4d30e01d35,0xd33c2cc6bb88068cf0cf86ac303ad8,0x2c5d730f3283e2fcc351ebf1d6ec33,0x5] (by decide +kernel)
private def n_760 : R 14 0x80044010204011 0x24000 12 1 1 0 := S 14 0x80044010204011 0x24000 12 1 1 0 2 (by decide) (by decide) [(0x80044010204935,0x24008,11,2,1,0),(0x80044010225095,0x24020,11,2,1,0),(0x80044010a14215,0x24080,11,2,1,0),(0x80044014244415,0x24100,11,1,1,1),(0x80044030304815,0x24200,11,2,1,0),(0x80044110605015,0x24400,11,1,2,0),(0x80044811206015,0x24800,11,2,1,0),(0x80844110224015,0x2c000,11,2,1,0),(0x84044410244015,0x34000,11,1,1,1)] (by decide +kernel) ⟨n_751,n_752,n_753,n_754,n_755,n_756,n_757,n_758,n_759,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_761 : R 14 0x8004201008403f 0x44002 11 1 2 0 := C 14 12 0x8004201008403f 0x44002 11 1 2 0 [0xe383cb2c7d07e38db4e383f8e0b348,0x80b29b3f82b8c07e0b2b8e382781b8,0x19fe0be0ae0d1c628be0a2c7c22c30,0xe09338338c9ac701ca3382b81d2e38,0x2ca346e0bd14189e194977626501ca,0xe381b848c2ca40b28d3c95e2259410,0xd4baf5e32e384075e9e273789cdc8f,0x378d10e0b3072f5e38c8718ce0b24a,0xd2f1f4c4b8b4c76e2fb38e33bf8c72,0x20b38e20e2fd38daf] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_762 : R 14 0x80042010084157 0x44004 11 0 3 0 := C 14 12 0x80042010084157 0x44004 11 0 3 0 [0xe16490e34e0d42440ce38e0c409283,0xe0be38e0540de09e0c3781784b834c,0x5c530788b2c7e07e0d3203785dde07,0x438287e077cae38e12378e0be0930b,0xc30bf8bedd78e38e05245e0be3850b,0xe05b78cc9e0528524b1491f8e09e34,0x278e053f8338e0b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_763 : R 14 0x80042010084927 0x44008 11 1 2 0 := C 14 12 0x80042010084927 0x44008 11 1 2 0 [0xcc1b824ae173061cd0cce09e03184,0xf224a0c718918c40328a2431f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_764 : R 14 0x800420100a5087 0x44020 11 1 2 0 := C 14 12 0x800420100a5087 0x44020 11 1 2 0 [0x81040ae0d40a5cfe0be383525cb206,0xe05e242d415735d2f8e050f84382f8,0x11715824434a0c3243138e05149e38,0xd20a24510810510f0c5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_765 : R 14 0x80042010894207 0x44080 11 1 2 0 := C 14 12 0x80042010894207 0x44080 11 1 2 0 [0x68d18d499e3823810a199e38205e03,0x48860a2c4e075598846b81b8bb4368,0x2042f820c1c72f8351e0b28c14d498,0xccc28d23862e30b28c2c41f820720d,0x38e38e181852c6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_766 : R 14 0x800420140c4407 0x44100 11 0 2 1 := C 14 12 0x800420140c4407 0x44100 11 0 2 1 [0x34b238e0c2f8378e10e38e38e081c3,0xe3811658437840fe0ce384481b8438,0x34be081051f85f836de0d10be3620b,0xe38305e05e103782f8e3818b204344,0xe04e3618b586830a10e19510106e10,0xe38308e11410e0c3384061501f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_767 : R 14 0x80042030184807 0x44200 11 1 2 0 := C 14 12 0x80042030184807 0x44200 11 1 2 0 [0x334a0d296e382b8e0a2b8238348404,0x28827828ae08cb8e38278207e38e08,0x305e38203316143e229389381780c7,0xe384451c5697491e383c61d1146e08,0x28720314d183178206e17689e38443,0x205585638656e0a1cc] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_768 : R 14 0x80042110485007 0x44400 11 0 3 0 := C 14 12 0x80042110485007 0x44400 11 0 3 0 [0x21020b35ae382082f8407e38e0b283,0xe38178e3840d13864b20d184486290,0xe0de04238e062f8106e04286e0a897,0xc73b78e30d89e0d48d1b8e0be38204,0xe21638666c2db14c7215fe04138e14,0xe381a2a2ca2db64c88e06e04d90e21,0x38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_769 : R 14 0x80042811086007 0x44800 11 1 2 0 := C 14 12 0x80042811086007 0x44800 11 1 2 0 [0xe3820830a20b278e0c2c9e38e080c4,0xe380c624b245e38e380d02b8e07e38,0x1a8243e1a2d1e12af8d5b0d20ca447,0xc528330f205e071c3278e03e382c5,0xf82c31453388b8190e384381f86cf,0xc31b6da06bf1af6a0ae38d46487145,0x430660b48c289b0af8748] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_770 : R 14 0x808421100a4007 0x4c000 11 1 2 0 := C 14 12 0x808421100a4007 0x4c000 11 1 2 0 [0xbaea30a78c699acac7684e38e31cb5,0xb6db38b36af1bacdabc70e30a66ada,0x997188148204e38c6bb76224b2ddb8,0xc34e38e23cb8ca3b2bcf8a389b6bad,0x929c85d9faf3d38a699f6cb8148204,0xdb8e32b52e10e328b8d30db8e389b2,0x7f876eb787f1a78c6d8f2c94b6da71,0x38] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_771 : R 14 0x840424100c4007 0x54000 11 0 2 1 := C 14 12 0x840424100c4007 0x54000 11 0 2 1 [0x231bad59861822eb4b7789b8231c34,0x12be26baf11ab68bb8bece26e07186,0x138928bb1b38238e0a0f8416b460f1,0x424e0c420db3b709f39f09f3b76e03,0x7ad9f820de03c736999a7c78438538,0xe16b4b30c32e78343879dd789ae9f8,0xcf0e06438e2ea03beebf3db8e2dd6d,0xc2082bc2cc71a20c6ed8d19ebb8175,0x10badd6ececa30af3bb042ce28] (by decide +kernel)
private def n_772 : R 14 0x80042010084003 0x44000 12 0 2 0 := S 14 0x80042010084003 0x44000 12 0 2 0 2 (by decide) (by decide) [(0x8004201008403f,0x44002,11,1,2,0),(0x80042010084157,0x44004,11,0,3,0),(0x80042010084927,0x44008,11,1,2,0),(0x800420100a5087,0x44020,11,1,2,0),(0x80042010894207,0x44080,11,1,2,0),(0x800420140c4407,0x44100,11,0,2,1),(0x80042030184807,0x44200,11,1,2,0),(0x80042110485007,0x44400,11,0,3,0),(0x80042811086007,0x44800,11,1,2,0),(0x808421100a4007,0x4c000,11,1,2,0),(0x840424100c4007,0x54000,11,0,2,1)] (by decide +kernel) ⟨n_761,n_762,n_763,n_764,n_765,n_766,n_767,n_768,n_769,n_770,n_771,trivial⟩
private def n_773 : R 14 0x40010004001 0x4000 13 0 1 0 := S 14 0x40010004001 0x4000 13 0 1 0 55 (by decide) (by decide) [(0x80050012004401,0xc000,12,1,1,0),(0x80048010804081,0x14000,12,0,1,1),(0x80044010204011,0x24000,12,1,1,0),(0x80042010084003,0x44000,12,0,2,0)] (by decide +kernel) ⟨n_738,n_750,n_760,n_772,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_774 : R 15 0x802080408080f9 0x18002 11 2 0 1 := C 15 12 0x802080408080f9 0x18002 11 2 0 1 [0x3386f8e304b8d0c2084ace02309db3,0x3096c98417492c2e1ba700ae0acc8c,0xdb5e1fb02d34c38230861c24caae23,0x22f749c784aa48b302a96c01a09c2a,0x53bf834b2f808b04945d078241c42,0x8c1d900b5449c32db80b5c5d4d24d1,0x496c16c9861acd041d34acd36edb8,0x6e12e984dc74e36af820d04a08c40b,0x86f870cb6c49e09081bdb05cbf5da1,0xe08d782c90ab] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_775 : R 15 0x802080408080bd 0x18002 11 2 0 1 := C 15 12 0x802080408080bd 0x18002 11 2 0 1 [0xe38292248a46388e3820822624cdb3,0x30a76a074a70306b8c1accb8e08d09,0xd24924188a48cb0b3826ce1124b74b,0x741cafa8ec386c92f6d7492baaa878,0x45124b25d241c481b0bdd271e1dc81,0xe13bd34d1d4c1a32d3d4e188336255,0x74b2d305126f471751231e0976bdb5,0x270db1bc9d36e38bb6d63acdc71be0,0xbe1db0cb0cb6c6fc899348669a4db8,0x2c986b853078278213076d70cb8241] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_776 : R 15 0x8020804080809f 0x18002 11 2 0 1 := C 15 12 0x8020804080809f 0x18002 11 2 0 1 [0x30e320a4524a27523820be382091b6,0x32a278e0929cc5aaab14acf838e324,0x48c90b18b47024920e49824ce0c2c8,0x4cc64ce1bd70375e16c74730596374,0xc89206aee26ed49835cb4cf8286338,0x14da71c316e466baabcb3453c75e20,0xd2ee09e0aa922a42c81b04f1171cd5,0xe30a387742caab34484b3bb5cf4d2e,0x18b74b25d271e06c75d38306b388f2,0x2ec485e0a16021114be3814d1491b8,0x24b263] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_777 : R 15 0x802080408092c9 0x18008 11 2 0 1 := C 15 12 0x802080408092c9 0x18008 11 2 0 1 [0x34261a582450142405e14405e02101,0x44b14d58834a15de19151088205116,0xa4508a34420221120210be0444a113,0x40a102e050846054512c453860b11f,0xd4514810420a10537829c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_778 : R 15 0x8020804084a189 0x18020 11 2 0 1 := C 15 12 0x8020804084a189 0x18020 11 2 0 1 [0x8510212e6369781095786c5304046,0x9104] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_779 : R 15 0x80208041828489 0x18080 11 2 0 1 := C 15 12 0x80208041828489 0x18080 11 2 0 1 [0xc35241394e09d8d04ee12276241306,0x305248245138e08149e3620443824e,0x31041a088109308c3533804e24c0b8,0xe0504872f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_780 : R 15 0x80208048888889 0x18100 11 1 0 2 := C 15 12 0x80208048888889 0x18100 11 1 0 2 [0x149178e381382841b850c40e312081,0x349d50e36d7885d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_781 : R 15 0x8020904280c089 0x18800 11 2 0 1 := C 15 12 0x8020904280c089 0x18800 11 2 0 1 [0x30ae2ce10536e02e0ce22e10e36101,0x182182634410e10b384aee38b8ce10,0x24d40b4821091026384460b820ae02,0x47618910d6c515249230908430610b,0x31c75731af6b0819f189089d73218] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_782 : R 15 0x80248060818089 0x1a000 11 2 0 1 := C 15 12 0x80248060818089 0x1a000 11 2 0 1 [0x19197556185b044282182942046105,0x5382d2181e0c196306e0a193b9b049,0x5041b1cf12c41b5e18186512484204,0x30b08c08b49860be235424784f8e38,0x4b8e0e4b86d2e383182f8614e0244b,0x58125408860410a3b8bf6525cd250c,0x449723c4b0751b810620b10b24d2a3,0x968a296c46c19b6a76c0b270db0c49,0x2] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_783 : R 15 0xc020a040908089 0x38000 11 2 0 1 := C 15 12 0xc020a040908089 0x38000 11 2 0 1 [0x2c148ca8114105f30be12496c41242,0x48b4cc6db3924eee19bb83813922db,0x3b828e49be13b9d28ee0e48e48ba8b,0x29d2cd14e54136049d04d14d052492,0x378338338592e29758e30bcb6d2378,0x5444d3e1b04630d65814c04c14e052,0x10d4842202132c138124c4c439305a,0x49248138b11330e21330818921d20d,0xe1b14130604810124b046181e0e481,0x5b2c6192304e042dd75b4cc184753,0x2d324ce38e236cb07804419d184384,0x10104304238] (by decide +kernel)
private def n_784 : R 15 0x80208040808081 0x18000 12 1 0 1 := S 15 0x80208040808081 0x18000 12 1 0 1 3 (by decide) (by decide) [(0x802080408080f9,0x18002,11,2,0,1),(0x802080408080bd,0x18002,11,2,0,1),(0x8020804080809f,0x18002,11,2,0,1),(0x802080408092c9,0x18008,11,2,0,1),(0x8020804084a189,0x18020,11,2,0,1),(0x80208041828489,0x18080,11,2,0,1),(0x80208048888889,0x18100,11,1,0,2),(0x8020904280c089,0x18800,11,2,0,1),(0x80248060818089,0x1a000,11,2,0,1),(0xc020a040908089,0x38000,11,2,0,1)] (by decide +kernel) ⟨n_774,n_775,n_776,n_777,n_778,n_779,n_780,n_781,n_782,n_783,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_785 : R 15 0x80204040208935 0x28008 11 3 0 0 := C 15 12 0x80204040208935 0x28008 11 3 0 0 [0x249e38298078078e01187389e0c183,0xe2b078e0918704949030749004a406,0x3013812872582b83120472b81db9ef,0x18a1f58659757c70472411ca249338,0x71862a19c705d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_786 : R 15 0x8020404020c455 0x28010 11 2 0 1 := C 15 12 0x8020404020c455 0x28010 11 2 0 1 [0xe115093382f8d93478e33449e0b201,0x26aa78d8be0931b6d241b338278276,0xe38148e07e051432d224c2f5c1dd78,0x245e14e05e12e38e18503692e142c7,0xe03db80f8305309e16151488e38e03,0x487e1b1c3e3631232b76e3304a3c1a,0x9203] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_787 : R 15 0x80204040229095 0x28020 11 3 0 0 := C 15 12 0x80204040229095 0x28020 11 3 0 0 [0x205e1d2880782034856880c1243146,0x38bc32c360a0496c3043485] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_788 : R 15 0x8020404030c115 0x28040 11 2 1 0 := C 15 12 0x8020404030c115 0x28040 11 2 1 0 [0xf8592e38e0c1cb0503412871c1146,0x1f848ce380f60c5309e03e38283149,0xaa04b8d6ad7107470cbc7e0a0f5338,0x503072c16183161c941774a052e07,0x7047e387c11cb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_789 : R 15 0x80204040a18215 0x28080 11 3 0 0 := C 15 12 0x80204040a18215 0x28080 11 3 0 0 [0x538d8a28d3384cb3382cde38348183,0xcdc50a147047185238d213084b8e12,0x84bd411cde0c14d2dc14b0781c134c,0x1eb34544b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_790 : R 15 0x80204044248415 0x28100 11 2 0 1 := C 15 12 0x80204044248415 0x28100 11 2 0 1 [0x2ce0532c344b07884d0f8703301146,0x54309db32c144b043d43cf12cde03,0xe012382c8e1c37804504d44131024b,0x23880c24c4c90c7e05e3830120c308,0x3382786c185fbaeda4b380cbd41e09,0x327860c209270b0904ce38241] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_791 : R 15 0x80204060308815 0x28200 11 3 0 0 := C 15 12 0x80204060308815 0x28200 11 3 0 0 [0x829e06c1cb33e06e38e01306e01203,0xe0a20e17830c2786d744a253293248,0x210301078389b33d41385185187047,0x60c178449185e381814b81454c704c,0x7df6c1e12601e0a2451c65ea28d198,0x5ce18705f5f8e063b81871f8621bdf,0x2f389] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_792 : R 15 0x80204140609015 0x28400 11 2 1 0 := C 15 12 0x80204140609015 0x28400 11 2 1 0 [0x28b143398e033b8e3828b4120d0046,0x522c92b80534380430f3d45e10345,0xe035c8acb04140938928950adb84b8,0x3986880506056381cde030f86082c5,0x503488e0de12210047498baec360c1,0xcf60c12386080c840a494e180c5412,0x1a2a93856019086244aa4b59f8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_793 : R 15 0x8020484120a015 0x28800 11 3 0 0 := C 15 12 0x8020484120a015 0x28800 11 3 0 0 [0x30120e04c28c76ae0ce083082c1183,0x2902127522123883383b830924b190,0x29450c2450500502852101412ca047,0xe08309db8878312e072c19f396fe12,0x66ed75c35d6f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_794 : R 15 0x84204440248015 0x38000 11 2 0 1 := C 15 12 0x84204440248015 0x38000 11 2 0 1 [0xa4a2462780672491cb5382d0203c36,0xbebaab241af86aee29ba9bf12679c9,0xe09b0e1da216286c5bc6ebace2ce2a,0xd6942bc34a2aa901aa9c1aebac11ec,0xd9b33e03e031ae181e19bf3d2ec1c,0xd74b34cf0d33c69ceecf1d30beea05,0xa210046ccacf4d38] (by decide +kernel)
private def n_795 : R 15 0x80204040208011 0x28000 12 2 0 0 := S 15 0x80204040208011 0x28000 12 2 0 0 2 (by decide) (by decide) [(0x80204040208935,0x28008,11,3,0,0),(0x8020404020c455,0x28010,11,2,0,1),(0x80204040229095,0x28020,11,3,0,0),(0x8020404030c115,0x28040,11,2,1,0),(0x80204040a18215,0x28080,11,3,0,0),(0x80204044248415,0x28100,11,2,0,1),(0x80204060308815,0x28200,11,3,0,0),(0x80204140609015,0x28400,11,2,1,0),(0x8020484120a015,0x28800,11,3,0,0),(0x84204440248015,0x38000,11,2,0,1)] (by decide +kernel) ⟨n_785,n_786,n_787,n_788,n_789,n_790,n_791,n_792,n_793,n_794,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_796 : R 15 0x80202040089e03 0x48002 11 2 1 0 := C 15 12 0x80202040089e03 0x48002 11 2 1 0 [0x86151187e38e05e05daedb3105083,0xcc71451061761cd570db3096146606,0xaf8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_797 : R 15 0x80202040088f03 0x48002 11 2 1 0 := C 15 12 0x80202040088f03 0x48002 11 2 1 0 [0x482e02185544142e05116105142183,0x182e07105e0608d5421041840b8e17,0x6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_798 : R 15 0x80202040088783 0x48002 11 2 1 0 := C 15 12 0x80202040088783 0x48002 11 2 1 0 [0xd8608418c09808b604604086e02143,0x10c1021851423552cca551716c6098,0x184e1a106442382304] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_799 : R 15 0x802020400883c3 0x48002 11 2 1 0 := C 15 12 0x802020400883c3 0x48002 11 2 1 0 [0x8ee0cd8d0a1ce9084e2a10c08b143,0xb362d8102384e0c10214254de0b338,0x544e15345e02c4a6d9a690823a3cef,0xae709550e87217312cd30c6edb8378,0x1266841456c408d545845c78db566b,0xa] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_800 : R 15 0x8020204008aa83 0x48004 11 1 2 0 := C 15 12 0x8020204008aa83 0x48004 11 1 2 0 [0x41bdb0e02c306d9cd6e2c08ed76d03,0xbf89ee5b8c33c212b6c780b6db0d78,0x28ccccdb3c08e02c30bb8c2edb8e30,0x1b8e100b8b1508cbb6c2e62ee38bb8,0xe0e21b630c16578576e38c70e0cc33,0xc73e38499570230e0a33328ae0e290,0xd0c38ab92778ab4238c75c21e31e1b,0x20214808419020a48ab9928cc4cc38,0x820408518a2065db10508c09c144] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_801 : R 15 0x80202040088aa3 0x48004 11 1 2 0 := C 15 12 0x80202040088aa3 0x48004 11 1 2 0 [0x5572083036d15b849be38418e03102,0x543238d18338e34338e360f8218e38,0x3106d00c833822ed50cb65334190f8,0xe1d3031b0e2ac625b3e2721bb8d20c,0x1981883b81916040ca10c0ca2950c4,0xe081b83860c4306308e20351e38e0c,0x28818818a44810320ae080c64b8e08,0x12a13854318ce38e031040cc28c0c4,0x5446f864338c203] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_802 : R 15 0x802020400882ab 0x48004 11 1 2 0 := C 15 12 0x802020400882ab 0x48004 11 1 2 0 [0x41b108e1f3552c8e3831f238444086,0x2f8daee38618e38478108e3831f7d0,0x57875d10d4b6caab9b895e3854c138,0xdb8e122c4e1010ca8443811054ce0b,0xab8e1033043841f31030cc1baaaae7,0xd0c6086c22b808a7c2204e0dd04c38,0x38409b30a08a08830858a6cd088338,0x4b8e0e138e3857860ce08e0408d408,0xbaee389f8204c787559ee38ce11e11,0x28d23809260a33820ae1f08ae02304,0xe0838d64d6102f840d34ce04438282,0xe0cc524902847cde38e23e1954de38,0xbf8c526d212610c221cf6d5513839b,0xe0b082e2e39b9c236798ab98e38ab6,0x5cc4b033828c102e0408d282e38302,0xe1544cb0830d338e38e382c42b8e15,0xaafc0c70428a12c378] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_803 : R 15 0x8020204008924b 0x48008 11 2 1 0 := C 15 12 0x8020204008924b 0x48008 11 2 1 0 [0x108202088bb82cadb80b8238205107,0x34808a14508a08508870d14b5d614a,0x1442827cd288e10285e0ae112c4238,0x14810a148108284178104408445138,0x520a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_804 : R 15 0x802020402aa203 0x48010 11 1 1 1 := C 15 12 0x802020402aa203 0x48010 11 1 1 1 [0x2880f810228a123cdb7f3e217cb0c7,0xcef2f86c3e0ac6fe0be33e336cbe38,0x6f8d4be387dbe352c3af3bcb9f36eb,0xa75a750c30dd9df5cc2860c32d75df,0xe330d77c5] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_805 : R 15 0x802020400aa223 0x48010 11 1 1 1 := C 15 12 0x802020400aa223 0x48010 11 1 1 1 [0xe1b2f875d773ce9d5b5c4e2b6cb1c3,0x38e2bbdb6cbd5785210451b1f8b9b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_806 : R 15 0x80202040898207 0x48080 11 2 1 0 := C 15 12 0x80202040898207 0x48080 11 2 1 0 [0x37864b2cd67857834d2c835c20a1c3,0x3061f688ce38c5bcf8c4a178dabcdb,0x35add14d22114614d1c42ca] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_807 : R 15 0x802022420a8203 0x48100 11 1 1 1 := C 15 12 0x802022420a8203 0x48100 11 1 1 1 [0x38be0b288e384b8a571cb40de07083,0x31739718b1d72cb6c8d387481f86c7,0x2f8238727208d0de1be3840be38e08,0x2c7182e386f87f82f8cc5e0b6f1af8,0x34a146085ae7d786cb6ce09b5cb1c4,0x9f5af8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_808 : R 15 0x802030480c8203 0x48200 11 2 1 0 := C 15 12 0x802030480c8203 0x48200 11 2 1 0 [0xe38bf86785f8d78af46781f8db0cc3,0x2cd347347e0dcc64078783571c72c2,0x8e5c714d373acd28c1ca1c7238e17,0x58c08208be021501591ce83816f1c5,0x5d61052d6087e2fe061381d5642cdd,0x3441841c7084e02331675d3633308e,0x34d7d90881ef] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_809 : R 15 0x802420c0188203 0x48800 11 2 1 0 := C 15 12 0x802420c0188203 0x48800 11 2 1 0 [0xd71beb6f12f82f55713780b8bb6cc3,0xc4de1b338e2edb3d886f83421cde17,0xe081c61cd5f55f5c6fadbc4b74bd55,0x2c5e161c2338d981a11c5102ae11c7,0xe0e102156e0c386e0820b10c1cc184,0x546e35bc7576d952cc2b854b0b610b,0x382cb6cbe0b1c728c13812f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_810 : R 15 0x81202840488203 0x4a000 11 2 1 0 := C 15 12 0x81202840488203 0x4a000 11 2 1 0 [0x4361116ca6cb4036c330c0c410c087,0xc6ea83bb69c3e38a6934a6f330eaa8,0xe0b3022eb283e3835b2b8090083574,0x832f4545c4e18c22c0b823420c0f8,0x30a0cd2c554614a54874a343205185,0xe189f154e08208c6df2df4437d1102,0xc7631a2980cb7ee76be362cd2c2283,0xaebaafbf83469f39ef] (by decide +kernel)
private def n_811 : R 15 0x80202040088003 0x48000 12 1 1 0 := S 15 0x80202040088003 0x48000 12 1 1 0 9 (by decide) (by decide) [(0x80202040089e03,0x48002,11,2,1,0),(0x80202040088f03,0x48002,11,2,1,0),(0x80202040088783,0x48002,11,2,1,0),(0x802020400883c3,0x48002,11,2,1,0),(0x8020204008aa83,0x48004,11,1,2,0),(0x80202040088aa3,0x48004,11,1,2,0),(0x802020400882ab,0x48004,11,1,2,0),(0x8020204008924b,0x48008,11,2,1,0),(0x802020402aa203,0x48010,11,1,1,1),(0x802020400aa223,0x48010,11,1,1,1),(0x80202040898207,0x48080,11,2,1,0),(0x802022420a8203,0x48100,11,1,1,1),(0x802030480c8203,0x48200,11,2,1,0),(0x802420c0188203,0x48800,11,2,1,0),(0x81202840488203,0x4a000,11,2,1,0)] (by decide +kernel) ⟨n_796,n_797,n_798,n_799,n_800,n_801,n_802,n_803,n_804,n_805,n_806,n_807,n_808,n_809,n_810,trivial⟩
private def n_812 : R 15 0x200040008001 0x8000 13 1 0 0 := S 15 0x200040008001 0x8000 13 1 0 0 55 (by decide) (by decide) [(0x80208040808081,0x18000,12,1,0,1),(0x80204040208011,0x28000,12,2,0,0),(0x80202040088003,0x48000,12,1,1,0)] (by decide +kernel) ⟨n_784,n_795,n_811,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_813 : R 16 0x81004100210935 0x30008 11 2 0 1 := C 16 12 0x81004100210935 0x30008 11 2 0 1 [0x50d04f272e0148f3da25469448c183,0x3c631404c19a28f25fb384c11875b2,0x3063f404124f65130179328c289189,0xe244c61b2e1d8b8e0c04a2b2cace0f,0x18628124d1c624d4513463971c7e07,0x3c7e0fe07b0604c1c1d72cabe07286,0x70f35c] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_814 : R 16 0x81004100214455 0x30010 11 1 0 2 := C 16 12 0x81004100214455 0x30010 11 1 0 2 [0xe36494e38538311e12e1248804c2c3,0xbf8cc148d448e3251134106fb78048,0xb5ae0c078d38cc8e1250de388afbf8,0x20924ce297d2596e16d75b882c834d,0xe3234c22fbedbd344848ce0c3d1511,0x4cf3cc538e082733366913495113f8,0x478e08e09892cccc567b820fe38cf8,0xe362d72cb1f2c4be07141e1332d208,0xe0525ee091782f81c97943c9178e38,0x14905248c34114124c207ba3cf8d9e,0x31b20814b445245e38e11638507078,0xe2aa8875db762071cb20b1411782f8,0xdaf338bcbe0c6f1341e144c5048a71,0x3830b0786d3485176a36] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_815 : R 16 0x81004100231095 0x30020 11 2 0 1 := C 16 12 0x81004100231095 0x30020 11 2 0 1 [0x2451b82812490460782b82b6486143,0x50659cb065c5048b1827868a245608,0x480462ca18b] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_816 : R 16 0x81004100314115 0x30040 11 1 1 1 := C 16 12 0x81004100314115 0x30040 11 1 1 1 [0x1b81b81b8b6e751bb5e381b8189281,0x34972e6e86db9065f8617cf8e38e11,0x78d2516cd19834be0d193938e1130c,0x1b8ccb71168b35118bcd94f1c86186,0x84c2cb3c36cc0f80c748c0cc499683,0x2c39070c518a14a5b515b0c318a324,0x68fe0d34c2c34573782db62460d151,0xe096a4b1ad853d60c334a2863113c5,0x31727828b0cb2852c51c66165b86a4,0xe0a18ce0ce38b732c31497c3303289,0x4c918560c1c918a305e0518d1ca178,0xb] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_817 : R 16 0x81004104250415 0x30100 11 1 0 2 := C 16 12 0x81004104250415 0x30100 11 1 0 2 [0xd44f40c132c2c37340432c50c1306,0xd1434b4537031c544e50322c52cd01,0x1cd364934d281de3871471c17082ea,0x51c3c71452c1387e1f91c14d1cb914,0x7386470f80c8e0be080480cc1f81d4,0xead833b804c6cc243e0ce03211391,0xe380c920133331e] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_818 : R 16 0x81004120310815 0x30200 11 2 0 1 := C 16 12 0x81004120310815 0x30200 11 2 0 1 [0xd7870f22e30e338d0c478e3834a043,0x3b824a218c75c6b44f30644ae113c8,0x68a3aae093edaa4e128ade24186d91,0x28a1c120c25744971a38634f4cc24a,0x28928604ae171d114ee0714e1ca15c,0x3b43c5349245388e07208181647707,0x34f6471785863383cc20e1d64ce245,0x44804fe3844f14e1881d8313147141,0x1d1206385e064461c118a24f205618,0xc8a24525128d7988867cde2a91328d,0x6d73c13d3cb2e243c638730f28c58e,0xc6fc6fcab70d5e470904f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_819 : R 16 0x81004901212015 0x30800 11 2 0 1 := C 16 12 0x81004901212015 0x30800 11 2 0 1 [0x281e0ae2ddb8e0b20c23807804b183,0x31420924b7cb4d12c818e581e38e1b,0x3d728a2efdafc8ee36e2ce32cc9e0c,0x2c85081cb1ce1ce88b2381ce05d30a,0xe0c24a205209e0917814e0462c8238,0x4c820c2412c58863062c164914c241,0x3c62c12c905a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_820 : R 16 0x81024110218015 0x32000 11 2 0 1 := C 16 12 0x81024110218015 0x32000 11 2 0 1 [0x4cd24de3838a20944b2de6c820c181,0xe3130ace12962f827890a3164d1238,0x2786f32b82944b8e0a50ccb348878e,0x27850d938356534b75d99873454b78,0xc6e5862c8183e08e161942c80ca187,0x333d060c8294185b32286cb2cf686b,0x36c15a2cdd064ca2c60c30ce2c9183,0x50a205e0b2830cd5050d8508d1a2c3,0xd16a24e2c28a90a0ce38a51860a688,0xd6ee07514aabc6e1d4c861c622bc6e,0x2a3050de5ece2dbf6535d6fcef] (by decide +kernel)
private def n_821 : R 16 0x81004100210011 0x30000 12 1 0 1 := S 16 0x81004100210011 0x30000 12 1 0 1 2 (by decide) (by decide) [(0x81004100210935,0x30008,11,2,0,1),(0x81004100214455,0x30010,11,1,0,2),(0x81004100231095,0x30020,11,2,0,1),(0x81004100314115,0x30040,11,1,1,1),(0x81004104250415,0x30100,11,1,0,2),(0x81004120310815,0x30200,11,2,0,1),(0x81004901212015,0x30800,11,2,0,1),(0x81024110218015,0x32000,11,2,0,1)] (by decide +kernel) ⟨n_813,n_814,n_815,n_816,n_817,n_818,n_819,n_820,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_822 : R 16 0xf9002100090003 0x50002 11 1 1 1 := C 16 12 0xf9002100090003 0x50002 11 1 1 1 [0x1c820c28c14608c2491a830c183131,0xa48e05b38886e073a8e0738eb876db,0x2d7cafb08e1fa02e0729a238e281d7,0x107a6611a32aca676fc9eab2e04c87,0x12fa69b490ed12488c08d0ef1726cf,0xb6f16dbf81282aae38babe175efe38,0xe22ca8b72b2e66de2ee28ba9beea05,0xab2aace38e1cbafe2bcaba329ab128,0x244aede07b02e0c355b45aee6b8cac,0xaabe2e26ee249ddb78babb1c25be0c,0x3246aa6b2a6db86108e32aefaeee1e,0x8c0a869aba8b32e060b8e0812b21e,0xa091ee143b59a6dbaecb8cb8e04b2f,0xb38cb8cafe28e3825b268238144aec,0x6c9b6f7c5e03b6da2dbaf6a8cae102,0x380a9189e090852cbbf80c9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_823 : R 16 0xbd002100090003 0x50002 11 1 1 1 := C 16 12 0xbd002100090003 0x50002 11 1 1 1 [0xe38e05e05befa780c5e05669702ac4,0xc5d1472cdbb15031471cb487a99583,0x287adcc690857c5383c4ebd90aee05,0x1e698a14dc78a4b3cbe0a0cdb0ae38,0xc4ebe8c4b66e0ede05bf168b26eaaa,0xa431691462460c22b1a54bcb1691c3,0x860ed30de38185205a450cb185208,0x19c2021c738a0c928f1838431c81c6,0xe0799a91e9991ee4782781870ab1c8,0x5ed7b6e36aeee0a1ae2b85c71995c7,0x2386ab986382e2bb0b14722c6efe09,0xc78a31e24a38928adce1ae19aeaa38,0x729e312023780c21c2176b470820ca,0xbb8e2ee026b8a2ea7172c19aab6bb8,0xb85bdfdb8206b0d66fbafaae8d916f,0x1d359359e05a766acb85143b177ee] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_824 : R 16 0x9f002100090003 0x50002 11 1 1 1 := C 16 12 0x9f002100090003 0x50002 11 1 1 1 [0x1ebe075ab168a29a5c0eb2d45c5084,0xbaebcbbb524bd6fa78b38d45d583e9,0xaab489267147145583503147e2faec,0xe2d2980ebacb0c529135a2b832c2b8,0xe0e28cac52ed48914335916b30aaf8,0x24622a20508338a175175adc35a6ea,0x36eaf852a185769149182148146142,0xaf6c7e2424a1c31c60860ed30d2b8,0x1c766b1e61ee69a787086e031eb1ca,0xb86b6b2ddbacb78babd4a1c22b65f8,0x1c228bb05dae1eee0216bb87088e07,0xbb57ded9cac52451ee0861c21c50f8,0xad9b69ecb426b808a0ac14c586147,0xe08db86cfe2a16c098678e21bafb56,0x8e7a5c72aa6c38ca82e2ebc7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_825 : R 16 0x93482100090003 0x50008 11 1 1 1 := C 16 12 0x93482100090003 0x50008 11 1 1 1 [0x9f6b36db3cf6ceab245dbd6adb5bf2,0xe27dacda68afa84a6ddb3366935bf8,0xb6ab2fa6db2db17a2dcf5d9bd6cda4,0x8b8db6aafa2f6f3b28db6ab5b04b33,0xb68bf86eab58b6fceda2ab76d76b23,0x33369cbf6becbf872ddafceda2d9b3,0x12cce6b2fa6fa33daab6fab6cecd78,0x9] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_826 : R 16 0x91412500090003 0x50040 11 0 2 1 := C 16 12 0x91412500090003 0x50040 11 0 2 1 [0xcefcaab6fe2d59ccb8cefce3a6fd76,0xe1dc75a9ed726accab9f89e720312a,0x9f89da9f8cf3c6dca70c80899d87b1,0xe1b56f5783b82b8283b67ce7c5aced,0x38c28e30ae1c3049040890c21033a7,0xca7c739c61c71c7271b38af5cece03,0x6adc83d4cc6bab89b8e26cb8c669e6,0xced8781636cf2dab75b73c73a735f3,0xe38e2c1acaa9bc244c1862b5794e2a,0xe0330a10e28d1cd10732a7b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_827 : R 16 0x91206180090003 0x50080 11 1 1 1 := C 16 12 0x91206180090003 0x50080 11 1 1 1 [0xa31cefcafd78cb3ceadb1db5c76cae,0xaf5e33bf8e2f4a1ae8e1ca6ba6c5ab,0xcafdabe38154a2fc78b2fbebd6fad9,0xdb2dab6a9a9bcb36f86c3767a755f3,0xd6bcabcb2c84b31ab1da9cb1bf8b35,0xaf5d84d8a12bc78ce7b366f6ab8a2f,0x28db2aa8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_828 : R 16 0x91103110090003 0x50100 11 0 1 2 := C 16 12 0x91103110090003 0x50100 11 0 1 2 [0x6b8e288e6e16c5d9f8e022d96528b6,0xe038f3ade6852860b867812fa213a6,0xa9bee6a2bb2a5bcebe31a739b1e23,0x6a2c9e4b2e0ecb8caecb21f8c711f2,0xce289ebaae1aa99e1fc73c78af86b8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_829 : R 16 0x91082502090003 0x50200 11 1 1 1 := C 16 12 0x91082502090003 0x50200 11 1 1 1 [0xe3839aa5e9dabae08f2cd2f8b84b31,0x8b1387785ee938938938ba8bad7b2,0xb8410410be2c6a49a8bacd686b6a43,0xe1dda92676accb8c9a9ea6b8bac6e3,0x92abedcea763103ceebf8cf6cf6b23,0xd78a38124e2462fda1e35aaab756b8,0x6f5cccbcf5e6cf5b787f56189b2e1d,0x875b23a75738a21d6fe32a23a14a38,0xe2ee2ea2f161bd7bedcedb6160e869,0x38a76b6ecafb6ad78bb8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_830 : R 16 0x9100a104092003 0x52000 11 1 1 1 := C 16 12 0x9100a104092003 0x52000 11 1 1 1 [0x9c2b2d87744257268e21d84a36af3,0x71cb383aeda9e28bac28813812cbb2,0xdb8a388f88b8cacd6c7ed5cb65ba6c,0xdb2c6fd76af2dac8e9e2bc967eead7,0x8b2c6bc75e38aecdb872e872b6ce2e,0x10be38278631c6caabdaaaf5cb2b2c,0x1032491033c924a2070b828208baf2,0x814430a] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_831 : R 16 0x91006101090403 0x54000 11 0 2 1 := C 16 12 0x91006101090403 0x54000 11 0 2 1 [0xcd7ae8d78e030cccd2bf5cf8d6db36,0xe38e24e1de38314a16c5a91e7e3a78,0x4976a2bcc8b89edb68af53387b8e16,0x735af5cf2a826efcae0b5c44c4ee0e,0xcb2e2cc5f7b3242cb1d73d71baebb1,0xe29cecbb5bb1e2769aba2badc72e28,0x1081c50c2103331bee8a9bb59eee2c,0xcb19f5c6ecda182b38e2eb6de2210b,0x35d72c75202e38] (by decide +kernel)
private def n_832 : R 16 0x81002100090003 0x50000 12 0 1 1 := S 16 0x81002100090003 0x50000 12 0 1 1 52 (by decide) (by decide) [(0xf9002100090003,0x50002,11,1,1,1),(0xbd002100090003,0x50002,11,1,1,1),(0x9f002100090003,0x50002,11,1,1,1),(0x93482100090003,0x50008,11,1,1,1),(0x91412500090003,0x50040,11,0,2,1),(0x91206180090003,0x50080,11,1,1,1),(0x91103110090003,0x50100,11,0,1,2),(0x91082502090003,0x50200,11,1,1,1),(0x9100a104092003,0x52000,11,1,1,1),(0x91006101090403,0x54000,11,0,2,1)] (by decide +kernel) ⟨n_822,n_823,n_824,n_825,n_826,n_827,n_828,n_829,n_830,n_831,trivial⟩
private def n_833 : R 16 0x1000100010001 0x10000 13 0 0 1 := S 16 0x1000100010001 0x10000 13 0 0 1 55 (by decide) (by decide) [(0x81004100210011,0x30000,12,1,0,1),(0x81002100090003,0x50000,12,0,1,1)] (by decide +kernel) ⟨n_821,n_832,trivial⟩
set_option maxHeartbeats 15000000 in
private def n_834 : R 17 0x8f8024000a0003 0x60002 11 2 1 0 := C 17 12 0x8f8024000a0003 0x60002 11 2 1 0 [0xae8b85b99ad9b296f86e75a8a6ed74,0x661b45bb8e07db8175647ba9af8e07,0xb6cba9b2ea787f5d78b36aebd6bac5,0xa87e09117a69aa7a760b87b8e38778,0x7eea2ea75e09e1a20b107dabaaaaf8,0xa29a6caf5e1bacbb38769b36a2eaed,0xb36bacb07bad1e37e9db8a767f6e2e,0xab6bb8645bb6b1f2b8ba8d6de38b27,0x71c3af5a78207baba6bbaba59ab6] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_835 : R 17 0x8bc024000a0003 0x60002 11 2 1 0 := C 17 12 0x8bc024000a0003 0x60002 11 2 1 0 [0x76ca5d675a69144b16b3862caebcb4,0xd6be35aeb86daf2e029b5d85d72a69,0xe32db6d6caf5d6de29d5f7e8dabcab,0xa75e2c218203138e03187b2dab2e29,0xe0ee28cb56e1da92a9af2af6b32b72,0xe0de2c9ecdb2b2db389e7b2aca0e04,0xe0adb5a5d1ea1df0c97df7c7aeba72,0xb75735a75b387ed66bb58aadaab] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_836 : R 17 0x8aa824000a0003 0x60004 11 1 2 0 := C 17 12 0x8aa824000a0003 0x60004 11 1 2 0 [0xe19a72204c9d66a8dd0b8e388f6d35,0xd30caadb26445c2c38ab2e1ddb2c36,0x5e9d16daed305b87f4d99e27d29759,0xa29723d24baca38b8709dbac8f4bb2,0xb32b9f7a7c9fc34e23e380ac8f6ba9,0xd9659745c028eee381c708d8e9db6,0xd989b88dde1fab2d267698f87e91cd,0xdb8e0edae2048043831c2e2edb885f,0xcac204b387f6cb8ab0c2899ae38c29,0x5a9c23a72a2ee38c2eb388c4da9db8,0xd34a76e346c5e1d26cb21e02b34a72] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_837 : R 17 0x9a4824000a0003 0x60008 11 2 1 0 := C 17 12 0x9a4824000a0003 0x60008 11 2 1 0 [0x28fd6dab2dacb67c38c27b6ab70caf,0x569a67b72e35769c2ddacb78b36e38,0xb35c9976dd7876dd69d671e76f6c30,0xa68b38428cb5c328e9b2a832d75b38,0x2d] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_838 : R 17 0x8a4924000a0003 0x60008 11 2 1 0 := C 17 12 0x8a4924000a0003 0x60008 11 2 1 0 [0x9ad769bf8b4982de38e2ae17b67d72,0xb5b9efe2ce38e2cbf8e2fb2975ba6d,0xd29c34e2cc34bedd6fbe9d35a4d1ed,0x2fd6cbec] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_839 : R 17 0xaa2224000a0003 0x60010 11 1 1 1 := C 17 12 0xaa2224000a0003 0x60010 11 1 1 1 [0xe2c628e23bb8e389eae38e28e2caf4,0xaf8e1fe2facaaea6f8af6b2abb8347,0xe28a2b9e012b667ac70eae07bf8e2b,0xbb2babc2ee38bf8aef92b878aa48ea,0x11d09982caf8e36bdca26b2fc9fe23,0xdb8145263adf2f8763aef11fab8af8,0xaf6aeb64e147b8a1c70b8bacdabe38,0xbf81ec0b8bb85b8261242ab89f2aef,0xe19a286e8c870b6aeb6630b2ba78eb,0x2b082ac614ec82] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_840 : R 17 0xca10a4000a0003 0x60020 11 2 1 0 := C 17 12 0xca10a4000a0003 0x60020 11 2 1 0 [0xcb2d29e38a38d15234a78d23a72d6d,0xd38e15c34caed32d74a44672661ae6,0xd78cafcae668ba8beed6bd329827ee,0x799bf5aefad965b56aa57a2ae20c2b,0xe2fe2f0c5d6ba75a6bbf8869c2ae19] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_841 : R 17 0x8a042c100a0003 0x60080 11 2 1 0 := C 17 12 0x8a042c100a0003 0x60080 11 2 1 0 [0xda9d69dabe38ad9a74aebaf8cb4a6d,0xd5da6fe2f669bf50a959658d0b2d72,0x4386d976fdb2d74db2bb2cb6d34bb2,0x5efba7a78e2fd2b674beed34af0d70,0xbb6ad91dfbabbefe1565dae99d875f] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_842 : R 17 0x8a0226020a0003 0x60100 11 1 1 1 := C 17 12 0x8a0226020a0003 0x60100 11 1 1 1 [0xe36e1fcb4bea5f8b6be2baa8e30bb5,0xe36e367efc2fe32e36aedbace2dcb2,0xca6d2fb5c8f862dcab6db6ebe34e2b,0xe1c778b5f7e7d178c71c5cb8af2e2c,0x6823023c515d74516d3575dce1fe38,0xe38e1ab6f2d6d98b6cbd8b4b16fcb8,0x7f4e1cd38dafbd8] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_843 : R 17 0x8a0124804a0003 0x60200 11 2 1 0 := C 17 12 0x8a0124804a0003 0x60200 11 2 1 0 [0x763767db2ae9a6b76ec20e24834b75,0xe2d9b6d34a63b38bed0d7b695edbad,0xab2aedb78e2ce38e1d14e38d124e1d,0xd9d0f8c1ecb0b70b74e38c98bb2b78,0xbd756dc38b34e09a6de2dae3e2daef,0x770d387a39f2e1bd9b1f2c9db72763,0xd07b3816bcb8e29d2de2fbb4db2bf8,0xcb8baf6b0aafc89d3412b174745c32,0xbe9d34bebb2330a178e04db0d38178,0xdad776b6f1ecb05e18af814bac2e02,0xc29405cb88e06d02c70b0cb8e2baa1,0x30] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_844 : R 17 0x8a0064080b0003 0x60800 11 2 1 0 := C 17 12 0x8a0064080b0003 0x60800 11 2 1 0 [0xe32b5faeda5db9cbb6af8af0aeed35,0x1d9e21c38cb8208e0924bd857f4db4,0xbde62a9f8ae8ab6e38e3876bd32d84,0x1701edb72e34ad9b6be0b0b8d368f2,0xd2f099a32ca865ddadaefe03badbf4,0xe38bb80b8bad75fb72a498e7d32a69,0x1f40aed1fc85a5fd23aeba287ebd2f,0xc9db6de2edb4e32adfaeeca85e8e34,0xe1f747e1f76dd1d1c7e2e147cb2547,0x7] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_845 : R 17 0x8a0034008a0403 0x62000 11 2 1 0 := C 17 12 0x8a0034008a0403 0x62000 11 2 1 0 [0xd028e97e9c2ae077f0ae9bb0dabd35,0x1f8e211f8672adeaadbf67f8436ba9,0xe2eb27d2db72247261247261d30db4,0xc04db80afdb216aa831ed247aebbf4,0xc991453720a9aeec2b2c4c32d32a6f,0xe2b3c31f6b74a5bdb4a74d2fe0772e,0x1f0a6db3852caebd2b16fe38ac2b6b,0xaf4b6ea451693071c2102a70bebcb4,0xbf46dae2bd07af2bac] (by decide +kernel)
set_option maxHeartbeats 15000000 in
private def n_846 : R 17 0x8a002c002a0083 0x64000 11 1 2 0 := C 17 12 0x8a002c002a0083 0x64000 11 1 2 0 [0x7ca238202b4f749e0ae1de0ee022c5,0xe1930628b66b3787ef3cf35b20a278,0x3cf378e1b18824f74ee0824c40c196,0xd4ae06303184135643099af83787ef,0x28318430328613218a64a0c943830a,0xe0badd2423cf18c3f8646e29d4330c,0xc258f0d924d23818418b10be19338,0xcaf772bedbadd5b2c308f646184088,0x34f0b8cadd2ea7510fe0b0ede039f2,0xb4925974635b34435b] (by decide +kernel)
private def n_847 : R 17 0x880024000a0003 0x60000 12 1 1 0 := S 17 0x880024000a0003 0x60000 12 1 1 0 49 (by decide) (by decide) [(0x8f8024000a0003,0x60002,11,2,1,0),(0x8bc024000a0003,0x60002,11,2,1,0),(0x8aa824000a0003,0x60004,11,1,2,0),(0x9a4824000a0003,0x60008,11,2,1,0),(0x8a4924000a0003,0x60008,11,2,1,0),(0xaa2224000a0003,0x60010,11,1,1,1),(0xca10a4000a0003,0x60020,11,2,1,0),(0x8a042c100a0003,0x60080,11,2,1,0),(0x8a0226020a0003,0x60100,11,1,1,1),(0x8a0124804a0003,0x60200,11,2,1,0),(0x8a0064080b0003,0x60800,11,2,1,0),(0x8a0034008a0403,0x62000,11,2,1,0),(0x8a002c002a0083,0x64000,11,1,2,0)] (by decide +kernel) ⟨n_834,n_835,n_836,n_837,n_838,n_839,n_840,n_841,n_842,n_843,n_844,n_845,n_846,trivial⟩
private def n_848 : R 17 0x8000400020001 0x20000 13 1 0 0 := S 17 0x8000400020001 0x20000 13 1 0 0 55 (by decide) (by decide) [(0x880024000a0003,0x60000,12,1,1,0)] (by decide +kernel) ⟨n_847,trivial⟩
private def n_849 : R 18 0x40001000040001 0x40000 13 0 1 0 := C 18 14 0x40001000040001 0x40000 13 0 1 0 [0x37] (by decide +kernel)
theorem not_has_4_14 : ¬ HasPerfectRhythmicTiling 4 14 := by
  intro h
  obtain ⟨T⟩ := tiling0_of_has h
  have hd1 : 1 ≤ T.d T.i0 := T.hpos T.i0
  have hd18 : T.d T.i0 ≤ 18 := by have := T.hbd T.i0; omega
  set d0 := T.d T.i0 with hd0_def
  interval_cases d0
  · exact init_refuted_contra T 1 hd0_def.symm n_163
  · exact init_refuted_contra T 2 hd0_def.symm n_305
  · exact init_refuted_contra T 3 hd0_def.symm n_335
  · exact init_refuted_contra T 4 hd0_def.symm n_421
  · exact init_refuted_contra T 5 hd0_def.symm n_453
  · exact init_refuted_contra T 6 hd0_def.symm n_477
  · exact init_refuted_contra T 7 hd0_def.symm n_506
  · exact init_refuted_contra T 8 hd0_def.symm n_554
  · exact init_refuted_contra T 9 hd0_def.symm n_598
  · exact init_refuted_contra T 10 hd0_def.symm n_621
  · exact init_refuted_contra T 11 hd0_def.symm n_669
  · exact init_refuted_contra T 12 hd0_def.symm n_687
  · exact init_refuted_contra T 13 hd0_def.symm n_726
  · exact init_refuted_contra T 14 hd0_def.symm n_773
  · exact init_refuted_contra T 15 hd0_def.symm n_812
  · exact init_refuted_contra T 16 hd0_def.symm n_833
  · exact init_refuted_contra T 17 hd0_def.symm n_848
  · exact init_refuted_contra T 18 hd0_def.symm n_849

end H3Proof

theorem OMA.solution : OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.H3 :=
  H3Proof.not_has_4_14
