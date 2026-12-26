import OMAReductions.R_Erdos436_erdos_436_parts_ii_R3
import Mathlib

/-
Proof of `Erdos436.erdos_436.parts.ii.R3.H1`: `Erdos436.runLimsup 3 3 < ⊤`.

Adapted under Apache-2.0 from the upper-bound half (`upper` and `OMA.CubicTriples.searchBound`)
of the merged proof `proofs/Erdos436.erdos_436.variants.three_three.lean` (credit: @mkahugu /
Nate Kolker, #7740; Lehmer–Lehmer–Mills–Selfridge 1962 bound `r(3, 3, p) ≤ 23532` for all primes
`p > 23534`, yielding `runLimsup 3 3 ≤ 23532 < ⊤`).
-/

namespace OMA.P_Erdos436_parts_ii_R3_H1
open Filter Erdos436

def H1_upper : Prop :=
  ∀ w : ℕ → ZMod 3, ∃ n ∈ Finset.Icc 1 23532,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0 ∧
      ((n+2).primeFactorsList.map w).sum = 0


lemma lift_sum {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (e : ℕ → ℤ)
    (l : List ℕ) (h : ∀ q ∈ l, ((g ^ e q : (ZMod p)ˣ) : ZMod p) = q) :
    ((g ^ (l.map e).sum : (ZMod p)ˣ) : ZMod p) = l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,zpow_add,Units.val_mul,Nat.cast_mul]
    rw [h q (by simp),ih (fun a ha => h a (by simp [ha]))]

lemma upper (search : H1_upper) {p : ℕ} (hp : p.Prime) (hbig : 23534 < p) :
    r 3 3 p ≤ 23532 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let unit (q : ℕ) : (ZMod p)ˣ := if h : (q : ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have hexp (q : ℕ) : ∃ t : ℤ, g ^ t = unit q := hg (unit q)
  choose e he using hexp
  have nz {n : ℕ} (hn : 0 < n) (hs : n ≤ 23534) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.not_le.mpr (hs.trans_lt hbig)) (Nat.le_of_dvd hn d)
  have cubic {n : ℕ} (hn : 0 < n) (hs : n ≤ 23534)
      (hc : (n.primeFactorsList.map (fun q => (e q : ZMod 3))).sum = 0) :
      IsPowerResidue 3 p n := by
    have hc' : (((n.primeFactorsList.map e).sum : ℤ) : ZMod 3) = 0 := by
      simpa [List.map_map, Function.comp_def] using hc
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc'
    have h := lift_sum g e n.primeFactorsList (fun q hq => by
      rw [he]
      simp [unit,nz (Nat.pos_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs)])
    rw [Nat.prod_primeFactorsList hn.ne', ha, mul_comm, zpow_mul] at h
    exact ⟨nz hn hs, ((g ^ a : (ZMod p)ˣ) : ZMod p), by simpa using h⟩
  obtain ⟨n,hi,hn,hn',hn''⟩ := search (fun q => (e q : ZMod 3))
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have hr : 1 ≤ n ∧ ∀ i < 3, IsPowerResidue 3 p (n+i) := by
    refine ⟨hl,?_⟩
    intro i hi
    interval_cases i
    · simpa using cubic (by omega) (by omega) hn
    · exact cubic (by omega) (by omega) hn'
    · exact cubic (by omega) (by omega) hn''
  exact (iInf₂_le n hr).trans (by exact_mod_cast hu)


end OMA.P_Erdos436_parts_ii_R3_H1

namespace OMA.P_Erdos436_parts_ii_R3_H1.CubicTriples

private abbrev F := ZMod 3

private def Wins (w : ℕ → F) : Prop :=
  ∃ n ∈ Finset.Icc 1 23532,
    (n.primeFactorsList.map w).sum = 0 ∧
    ((n + 1).primeFactorsList.map w).sum = 0 ∧
    ((n + 2).primeFactorsList.map w).sum = 0

private def primeOf (i : ℕ) : ℕ :=
  ((0x3c77054b4e51b4651543d0d41d013ecf13bce9394e337cd331cc5304bf2d4b32b4a728c9d25c9522c8920c7f1c46d1ac67194611645313c4911c430f43b0d42f0ac290941f0741704c110340b01c0500c02 : ℕ) >>> (10 * i)) % 1024

private lemma primeOf_prime : ∀ i < 65, (primeOf i).Prime := by decide +kernel

private def maskOf (dom i : ℕ) : ℕ := (dom >>> (3 * i)) % 8
private def hasBit (dom i a : ℕ) : Bool := dom.testBit (3 * i + a)
private def forbid (dom i a : ℕ) : ℕ :=
  if dom.testBit (3 * i + a) then dom ^^^ (1 <<< (3 * i + a)) else dom
private def assign (dom i a : ℕ) : ℕ :=
  (forbid (forbid (forbid dom i 0) i 1) i 2) ||| (1 <<< (3 * i + a))

private def valOf (dom i : ℕ) : Option ℕ :=
  match maskOf dom i with
  | 1 => some 0
  | 2 => some 1
  | 4 => some 2
  | _ => none

private def AgreesDom (w : ℕ → F) (dom : ℕ) : Prop :=
  ∀ i < 65, dom.testBit (3 * i + (w (primeOf i)).val) = true

private def CoveredDom (dom : ℕ) : Prop := ∀ w, AgreesDom w dom → Wins w

private lemma testBit_mod8 (x a : ℕ) (ha : a < 3) :
    (x % 8).testBit a = x.testBit a := by
  rw [show (8 : ℕ) = 2 ^ 3 by rfl, Nat.testBit_mod_two_pow]
  simp [ha]

private lemma maskOf_zero_absurd {w : ℕ → F} {dom i : ℕ}
    (ha : AgreesDom w dom) (hi : i < 65) (hz : maskOf dom i = 0) : False := by
  have h1 := ha i hi
  have hv : (w (primeOf i)).val < 3 := (w (primeOf i)).val_lt
  have h2 : (maskOf dom i).testBit (w (primeOf i)).val = true := by
    unfold maskOf
    rw [testBit_mod8 _ _ hv, Nat.testBit_shiftRight]
    exact h1
  rw [hz] at h2
  simp at h2

private lemma valOf_ok {w : ℕ → F} {dom i v : ℕ}
    (ha : AgreesDom w dom) (hi : i < 65) (hv : valOf dom i = some v) :
    w (primeOf i) = (v : F) := by
  have h1 := ha i hi
  have hlt : (w (primeOf i)).val < 3 := (w (primeOf i)).val_lt
  have h2 : (maskOf dom i).testBit (w (primeOf i)).val = true := by
    unfold maskOf
    rw [testBit_mod8 _ _ hlt, Nat.testBit_shiftRight]
    exact h1
  have hv' : (w (primeOf i)).val = v := by
    unfold valOf at hv
    split at hv <;> simp at hv <;> subst hv <;> rename_i hm <;> rw [hm] at h2
    · interval_cases (w (primeOf i)).val <;> first | rfl | exact absurd h2 (by decide)
    · interval_cases (w (primeOf i)).val <;> first | rfl | exact absurd h2 (by decide)
    · interval_cases (w (primeOf i)).val <;> first | rfl | exact absurd h2 (by decide)
  have hcast : ((w (primeOf i)).val : F) = w (primeOf i) := ZMod.natCast_zmod_val _
  rw [← hcast, hv']

private lemma testBit_one_shiftLeft (k m : ℕ) :
    (1 <<< k).testBit m = decide (k = m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma forbid_testBit_ne (dom i a j b : ℕ) (hne : 3 * j + b ≠ 3 * i + a) :
    (forbid dom i a).testBit (3 * j + b) = dom.testBit (3 * j + b) := by
  unfold forbid
  split_ifs
  · rw [Nat.testBit_xor, testBit_one_shiftLeft]
    have : decide (3 * i + a = 3 * j + b) = false := decide_eq_false (Ne.symm hne)
    simp [this]
  · rfl

private lemma forbid_agrees {w : ℕ → F} {dom i a : ℕ}
    (ha : AgreesDom w dom) (hlt : a < 3) (hne : (w (primeOf i)).val ≠ a) :
    AgreesDom w (forbid dom i a) := by
  intro j hj
  have hneq : 3 * j + (w (primeOf j)).val ≠ 3 * i + a := by
    have := (w (primeOf j)).val_lt
    intro h
    have hji : j = i := by omega
    subst hji; omega
  rw [forbid_testBit_ne dom i a j _ hneq]
  exact ha j hj

private lemma assign_agrees {w : ℕ → F} {dom i a : ℕ}
    (ha : AgreesDom w dom) (heq : (w (primeOf i)).val = a) :
    AgreesDom w (assign dom i a) := by
  intro j hj
  unfold assign
  rw [Nat.testBit_or, testBit_one_shiftLeft]
  by_cases hji : j = i
  · subst hji
    rw [heq]
    simp
  · have hltj : (w (primeOf j)).val < 3 := (w (primeOf j)).val_lt
    rw [forbid_testBit_ne _ _ _ _ _ (by omega),
        forbid_testBit_ne _ _ _ _ _ (by omega),
        forbid_testBit_ne _ _ _ _ _ (by omega),
        ha j hj]
    simp

private def sumAcc (w : ℕ → F) (fs : List (ℕ × ℕ)) : F :=
  (fs.map fun x => (x.2 : F) * w (primeOf x.1)).sum

private def divPrime : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, _ => (n, 0)
  | fuel + 1, n, p =>
    if n % p == 0 then
      let r := divPrime fuel (n / p) p
      (r.1, r.2 + 1)
    else (n, 0)

private lemma divPrime_ok (p : ℕ) (hp : p.Prime) :
    ∀ fuel n, 0 < n → 0 < (divPrime fuel n p).1 ∧ n = (divPrime fuel n p).1 * p ^ (divPrime fuel n p).2 := by
  intro fuel
  induction fuel with
  | zero => intro n hn; exact ⟨hn, by simp [divPrime]⟩
  | succ fuel ih =>
    intro n hn
    unfold divPrime
    dsimp only
    split_ifs with h
    · have hd : p ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      obtain ⟨h1, h2⟩ := ih (n / p) hpos
      refine ⟨h1, ?_⟩
      have hmul : n / p * p = n := Nat.div_mul_cancel hd
      set r := divPrime fuel (n / p) p
      calc n = n / p * p := hmul.symm
        _ = r.1 * p ^ r.2 * p := by rw [← h2]
        _ = r.1 * p ^ (r.2 + 1) := by ring
    · exact ⟨hn, by simp⟩

private lemma primeFactorsList_sum_mul_pow (w : ℕ → F) {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    ∀ c : ℕ, ((m * p ^ c).primeFactorsList.map w).sum = (m.primeFactorsList.map w).sum + (c : F) * w p := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : m * p ^ (c + 1) = (m * p ^ c) * p := by ring
    have hmp : m * p ^ c ≠ 0 := mul_ne_zero hm.ne' (pow_ne_zero c hp.ne_zero)
    rw [h1, ((Nat.perm_primeFactorsList_mul hmp hp.ne_zero).map w).sum_eq,
        List.map_append, List.sum_append, Nat.primeFactorsList_prime hp, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add, Nat.cast_one]
    ring

private def factorLoop : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | 0, _, n, acc => if n == 1 then some acc else none
  | fuel + 1, i, n, acc =>
    if n == 1 then some acc
    else
      let p := primeOf i
      if n % p == 0 then
        let r := divPrime 15 (n / p) p
        let c := (r.2 + 1) % 3
        factorLoop fuel (i + 1) r.1 (if c == 0 then acc else (i, c) :: acc)
      else factorLoop fuel (i + 1) n acc

private def FacOk (fs : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ fs, x.1 < 65 ∧ (x.2 = 1 ∨ x.2 = 2)

private lemma factorLoop_ok (w : ℕ → F) :
    ∀ fuel i n acc res, 0 < n → i + fuel ≤ 65 → FacOk acc →
      factorLoop fuel i n acc = some res →
      (n.primeFactorsList.map w).sum + sumAcc w acc = sumAcc w res ∧ FacOk res := by
  intro fuel
  induction fuel with
  | zero =>
    intro i n acc res _ _ hacc h
    unfold factorLoop at h
    by_cases hn : (n == 1) = true
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h
      have hn1 : n = 1 := by simpa using hn
      subst hn1; subst h; simp [hacc]
    · simp [hn] at h
  | succ fuel ih =>
    intro i n acc res hn hle hacc h
    unfold factorLoop at h
    dsimp only at h
    by_cases hn1 : (n == 1) = true
    · rw [if_pos hn1] at h
      simp only [Option.some.injEq] at h
      have hn' : n = 1 := by simpa using hn1
      subst hn'; subst h; simp [hacc]
    · rw [if_neg hn1] at h
      by_cases hd : (n % primeOf i == 0) = true
      · rw [if_pos hd] at h
        have hi65 : i < 65 := by omega
        have hp : (primeOf i).Prime := primeOf_prime i hi65
        have hdvd : primeOf i ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hd)
        have hpos : 0 < n / primeOf i := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
        obtain ⟨hr1, hr2⟩ := divPrime_ok (primeOf i) hp 15 (n / primeOf i) hpos
        set r := divPrime 15 (n / primeOf i) (primeOf i)
        have hneq : n = r.1 * (primeOf i) ^ (r.2 + 1) := by
          calc n = n / primeOf i * primeOf i := (Nat.div_mul_cancel hdvd).symm
            _ = r.1 * (primeOf i) ^ r.2 * primeOf i := by rw [← hr2]
            _ = r.1 * (primeOf i) ^ (r.2 + 1) := by ring
        have hsum : (n.primeFactorsList.map w).sum =
            (r.1.primeFactorsList.map w).sum + ((r.2 + 1 : ℕ) : F) * w (primeOf i) := by
          rw [hneq, primeFactorsList_sum_mul_pow w hr1 hp]
        set c := (r.2 + 1) % 3
        have hmod : ((r.2 + 1 : ℕ) : F) = (c : F) := (ZMod.natCast_mod _ 3).symm
        rw [hmod] at hsum
        by_cases hc0 : (c == 0) = true
        · rw [if_pos hc0] at h
          have hc0' : c = 0 := by simpa using hc0
          obtain ⟨hs, hf⟩ := ih (i + 1) r.1 acc res hr1 (by omega) hacc h
          refine ⟨?_, hf⟩
          rw [hsum, hc0', Nat.cast_zero, zero_mul, add_zero]
          exact hs
        · rw [if_neg hc0] at h
          have hcne : c ≠ 0 := by simpa using hc0
          have hclt : c < 3 := Nat.mod_lt _ (by decide)
          have hacc' : FacOk ((i, c) :: acc) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hi65, by omega⟩
            · exact hacc x hx
          obtain ⟨hs, hf⟩ := ih (i + 1) r.1 ((i, c) :: acc) res hr1 (by omega) hacc' h
          refine ⟨?_, hf⟩
          rw [hsum, ← hs]
          simp only [sumAcc, List.map_cons, List.sum_cons]
          ring
      · rw [if_neg hd] at h
        exact ih (i + 1) n acc res hn (by omega) hacc h

private def factorNum (n : ℕ) : Option (List (ℕ × ℕ)) :=
  factorLoop 65 0 n []

private structure TripleFac where
  n : ℕ
  f0 : List (ℕ × ℕ)
  f1 : List (ℕ × ℕ)
  f2 : List (ℕ × ℕ)

private def TripleOk (t : TripleFac) : Prop :=
  1 ≤ t.n ∧ t.n ≤ 23532 ∧ FacOk t.f0 ∧ FacOk t.f1 ∧ FacOk t.f2 ∧
  ∀ w : ℕ → F,
    (t.n.primeFactorsList.map w).sum = sumAcc w t.f0 ∧
    ((t.n + 1).primeFactorsList.map w).sum = sumAcc w t.f1 ∧
    ((t.n + 2).primeFactorsList.map w).sum = sumAcc w t.f2

private def mkTriple (n : ℕ) : Option TripleFac :=
  if 1 ≤ n ∧ n ≤ 23532 then
    match factorNum n, factorNum (n + 1), factorNum (n + 2) with
    | some f0, some f1, some f2 => some ⟨n, f0, f1, f2⟩
    | _, _, _ => none
  else none

private lemma mkTriple_ok {n : ℕ} {t : TripleFac} (h : mkTriple n = some t) : TripleOk t := by
  unfold mkTriple at h
  by_cases hb : 1 ≤ n ∧ n ≤ 23532
  · rw [if_pos hb] at h
    cases h0 : factorNum n with
    | none => simp [h0] at h
    | some f0 =>
      cases h1 : factorNum (n + 1) with
      | none => simp [h0, h1] at h
      | some f1 =>
        cases h2 : factorNum (n + 2) with
        | none => simp [h0, h1, h2] at h
        | some f2 =>
          simp only [h0, h1, h2, Option.some.injEq] at h
          subst h
          have ha0 := fun w => factorLoop_ok w 65 0 n [] f0 (by omega) (by omega) (by simp [FacOk]) h0
          have ha1 := fun w => factorLoop_ok w 65 0 (n + 1) [] f1 (by omega) (by omega) (by simp [FacOk]) h1
          have ha2 := fun w => factorLoop_ok w 65 0 (n + 2) [] f2 (by omega) (by omega) (by simp [FacOk]) h2
          refine ⟨hb.1, hb.2, (ha0 0).2, (ha1 0).2, (ha2 0).2, fun w => ⟨?_, ?_, ?_⟩⟩
          · simpa [sumAcc] using (ha0 w).1
          · simpa [sumAcc] using (ha1 w).1
          · simpa [sumAcc] using (ha2 w).1
  · simp [hb] at h

private def unpackWord : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, w, acc => unpackWord k (w >>> 15) ((w % 32768) :: acc)

private def unpackTriples : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | rem, w :: ws, acc =>
    let take := min rem 40
    unpackTriples (rem - take) ws (unpackWord take w acc)

private def mapM_mkTriple : List ℕ → Option (List TripleFac)
  | [] => some []
  | n :: ns =>
    match mkTriple n, mapM_mkTriple ns with
    | some t, some ts => some (t :: ts)
    | _, _ => none

private lemma mapM_mkTriple_ok : ∀ ns ts, mapM_mkTriple ns = some ts → ∀ t ∈ ts, TripleOk t := by
  intro ns
  induction ns with
  | nil => intro ts h; simp [mapM_mkTriple] at h; subst h; simp
  | cons n ns ih =>
    intro ts h
    unfold mapM_mkTriple at h
    cases h1 : mkTriple n with
    | none => simp [h1] at h
    | some t =>
      cases h2 : mapM_mkTriple ns with
      | none => simp [h1, h2] at h
      | some rest =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact mkTriple_ok h1
        · exact ih rest h2 x hx

private inductive BTree (α : Type)
  | nil
  | leaf (x : α)
  | branch (l r : BTree α)

private def BTree.All (P : α → Prop) : BTree α → Prop
  | .nil => True
  | .leaf x => P x
  | .branch l r => All P l ∧ All P r

private def BTree.build : ℕ → List α → BTree α × List α
  | 0, x :: xs => (.leaf x, xs)
  | 0, [] => (.nil, [])
  | d + 1, xs =>
    let p1 := build d xs
    let p2 := build d p1.2
    (.branch p1.1 p2.1, p2.2)

private lemma BTree.build_ok {α : Type} (P : α → Prop) :
    ∀ d xs, (∀ x ∈ xs, P x) → (BTree.build d xs).1.All P ∧ ∀ x ∈ (BTree.build d xs).2, P x := by
  intro d
  induction d with
  | zero =>
    intro xs h
    cases xs with
    | nil => simp [BTree.build, BTree.All]
    | cons x xs => exact ⟨h x (by simp), fun y hy => h y (by simp [BTree.build] at hy; exact List.mem_cons_of_mem x hy)⟩
  | succ d ih =>
    intro xs h
    obtain ⟨hl, hxs1⟩ := ih xs h
    obtain ⟨hr, hxs2⟩ := ih (BTree.build d xs).2 hxs1
    exact ⟨⟨hl, hr⟩, hxs2⟩

private def BTree.get : ℕ → BTree α → ℕ → Option α
  | _, .nil, _ => none
  | _, .leaf x, _ => some x
  | 0, .branch _ _, _ => none
  | d + 1, .branch l r, i =>
    if (i >>> d) % 2 == 0 then get d l i else get d r i

private lemma BTree.get_ok {α : Type} {P : α → Prop} :
    ∀ d (t : BTree α) i x, t.All P → t.get d i = some x → P x := by
  intro d
  induction d with
  | zero =>
    intro t i x ht hg
    cases t with
    | nil => simp [BTree.get] at hg
    | leaf y => simp [BTree.get] at hg; subst hg; exact ht
    | branch _ _ => simp [BTree.get] at hg
  | succ d ih =>
    intro t i x ht hg
    cases t with
    | nil => simp [BTree.get] at hg
    | leaf y => simp [BTree.get] at hg; subst hg; exact ht
    | branch l r =>
      unfold BTree.get at hg
      split_ifs at hg
      · exact ih l i x ht.1 hg
      · exact ih r i x ht.2 hg

private inductive EvalRes
  | zero
  | one (i m s : ℕ)
  | other

private def evalFacAux (dom : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → EvalRes
  | [], unks, ui, um, s =>
    if unks == 0 then if s == 0 then .zero else .other
    else .one ui um s
  | (i, m) :: rest, unks, ui, um, s =>
    match valOf dom i with
    | some v => evalFacAux dom rest unks ui um ((s + m * v) % 3)
    | none => if unks == 0 then evalFacAux dom rest 1 i m s else .other

private def evalFac (dom : ℕ) (fs : List (ℕ × ℕ)) : EvalRes :=
  evalFacAux dom fs 0 0 0 0

private lemma evalFacAux_ok {w : ℕ → F} {dom : ℕ} (ha : AgreesDom w dom) :
    ∀ fs unks ui um s, FacOk fs → s < 3 →
      (unks = 0 ∨ (unks = 1 ∧ ui < 65 ∧ (um = 1 ∨ um = 2))) →
      (evalFacAux dom fs unks ui um s = .zero → unks = 0 ∧ (s : F) + sumAcc w fs = 0) ∧
      (∀ i m s', evalFacAux dom fs unks ui um s = .one i m s' →
        i < 65 ∧ (m = 1 ∨ m = 2) ∧ s' < 3 ∧
        (if unks = 0 then (s : F) + sumAcc w fs = (s' : F) + (m : F) * w (primeOf i)
         else i = ui ∧ m = um ∧ (s : F) + sumAcc w fs = (s' : F))) := by
  intro fs
  induction fs with
  | nil =>
    intro unks ui um s _ hs hu
    constructor
    · intro h
      unfold evalFacAux at h
      by_cases h1 : (unks == 0) = true
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : (s == 0) = true
        · have hu0 : unks = 0 := by simpa using h1
          have hs0 : s = 0 := by simpa using h2
          exact ⟨hu0, by simp [hs0, sumAcc]⟩
        · simp [h2] at h
      · simp [h1] at h
    · intro i m s' h
      unfold evalFacAux at h
      by_cases h1 : (unks == 0) = true
      · rw [if_pos h1] at h
        by_cases h2 : (s == 0) = true <;> simp [h2] at h
      · rw [if_neg h1] at h
        simp only [EvalRes.one.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rcases hu with h0 | ⟨h1', hui, hum⟩
        · exact absurd (by simp [h0]) h1
        · exact ⟨hui, hum, hs, by simp [h1', sumAcc]⟩
  | cons hd rest ih =>
    rcases hd with ⟨j, k⟩
    intro unks ui um s hfac hs hu
    have hjk := hfac (j, k) (by simp)
    have hrest : FacOk rest := fun x hx => hfac x (by simp [hx])
    unfold evalFacAux
    cases hv : valOf dom j with
    | some v =>
      have hwj : w (primeOf j) = (v : F) := valOf_ok ha hjk.1 hv
      have hmod : (((s + k * v) % 3 : ℕ) : F) = (s : F) + (k : F) * w (primeOf j) := by
        rw [ZMod.natCast_mod, hwj]; push_cast; rfl
      obtain ⟨hz, ho⟩ := ih unks ui um ((s + k * v) % 3) hrest (Nat.mod_lt _ (by decide)) hu
      constructor
      · intro h
        obtain ⟨hu0, heq⟩ := hz h
        refine ⟨hu0, ?_⟩
        rw [hmod] at heq
        simpa [sumAcc, add_assoc] using heq
      · intro i m s' h
        obtain ⟨hi, hm, hs', heq⟩ := ho i m s' h
        refine ⟨hi, hm, hs', ?_⟩
        rw [hmod] at heq
        split_ifs at heq ⊢
        · simpa [sumAcc, add_assoc] using heq
        · exact ⟨heq.1, heq.2.1, by simpa [sumAcc, add_assoc] using heq.2.2⟩
    | none =>
      by_cases h0 : (unks == 0) = true
      · simp only [h0, ↓reduceIte]
        have hu0 : unks = 0 := by simpa using h0
        obtain ⟨hz, ho⟩ := ih 1 j k s hrest hs (Or.inr ⟨rfl, hjk.1, hjk.2⟩)
        constructor
        · intro h
          have := (hz h).1
          omega
        · intro i m s' h
          obtain ⟨hi, hm, hs', heq⟩ := ho i m s' h
          simp only [one_ne_zero, ↓reduceIte] at heq
          obtain ⟨rfl, rfl, hsum⟩ := heq
          refine ⟨hi, hm, hs', ?_⟩
          simp only [hu0, ↓reduceIte, sumAcc, List.map_cons, List.sum_cons] at hsum ⊢
          linear_combination hsum
      · rw [if_neg h0]
        exact ⟨fun h => by simp at h, fun _ _ _ h => by simp at h⟩

private inductive StepRes
  | closed
  | cont (dom : ℕ)
  | fail

private def applyOne (dom i m s : ℕ) : StepRes :=
  let a := ((3 - s) % 3 * m) % 3
  let dom2 := forbid dom i a
  if maskOf dom2 i == 0 then .closed else .cont dom2

private lemma cancel_mod3 :
    ∀ s : ℕ, s < 3 → ∀ m : ℕ, m < 3 → m ≠ 0 →
      ((s : F) + (m : F) * ((((3 - s) % 3 * m) % 3 : ℕ) : F)) = 0 := by decide

private lemma applyOne_ok {dom i m s : ℕ} (hi : i < 65) (hm : m = 1 ∨ m = 2) (hs : s < 3)
    (hw : ∀ w, AgreesDom w dom → (s : F) + (m : F) * w (primeOf i) = 0 → Wins w) :
    (applyOne dom i m s = .closed → CoveredDom dom) ∧
    (∀ dom2, applyOne dom i m s = .cont dom2 → CoveredDom dom2 → CoveredDom dom) := by
  set a := ((3 - s) % 3 * m) % 3
  have ha_lt : a < 3 := Nat.mod_lt _ (by decide)
  have hval_win : ∀ w, AgreesDom w dom → (w (primeOf i)).val = a → Wins w := by
    intro w hag hva
    apply hw w hag
    have hc := cancel_mod3 s hs m (by omega) (by omega)
    have hcast : (a : F) = w (primeOf i) := by rw [← hva, ZMod.natCast_zmod_val]
    rw [← hcast]
    exact hc
  constructor
  · intro h w hag
    unfold applyOne at h
    dsimp only at h
    change (if maskOf (forbid dom i a) i == 0 then StepRes.closed else StepRes.cont (forbid dom i a)) = .closed at h
    by_cases hz : (maskOf (forbid dom i a) i == 0) = true
    · by_cases hva : (w (primeOf i)).val = a
      · exact hval_win w hag hva
      · exact False.elim (maskOf_zero_absurd (forbid_agrees hag ha_lt hva) hi (beq_iff_eq.mp hz))
    · simp [hz] at h
  · intro dom2 h hcov w hag
    unfold applyOne at h
    dsimp only at h
    change (if maskOf (forbid dom i a) i == 0 then StepRes.closed else StepRes.cont (forbid dom i a)) = .cont dom2 at h
    by_cases hz : (maskOf (forbid dom i a) i == 0) = true
    · simp [hz] at h
    · rw [if_neg hz] at h
      simp only [StepRes.cont.injEq] at h
      subst h
      by_cases hva : (w (primeOf i)).val = a
      · exact hval_win w hag hva
      · exact hcov w (forbid_agrees hag ha_lt hva)

private def stepTriple (dom : ℕ) (t : TripleFac) : StepRes :=
  match evalFac dom t.f0, evalFac dom t.f1, evalFac dom t.f2 with
  | .zero, .zero, .zero => .closed
  | .one i m s, .zero, .zero => applyOne dom i m s
  | .zero, .one i m s, .zero => applyOne dom i m s
  | .zero, .zero, .one i m s => applyOne dom i m s
  | _, _, _ => .fail

private lemma stepOne_ok {dom : ℕ} {f : List (ℕ × ℕ)} {i m s : ℕ}
    (hf : FacOk f) (he : evalFac dom f = .one i m s)
    (hw : ∀ w, AgreesDom w dom → sumAcc w f = 0 → Wins w) :
    (applyOne dom i m s = .closed → CoveredDom dom) ∧
    (∀ dom2, applyOne dom i m s = .cont dom2 → CoveredDom dom2 → CoveredDom dom) := by
  have haux : ∀ w, AgreesDom w dom → i < 65 ∧ (m = 1 ∨ m = 2) ∧ s < 3 ∧
      sumAcc w f = (s : F) + (m : F) * w (primeOf i) := by
    intro w hag
    obtain ⟨hi, hm, hs, hsum⟩ := (evalFacAux_ok hag f 0 0 0 0 hf (by decide) (Or.inl rfl)).2 i m s he
    exact ⟨hi, hm, hs, by simpa using hsum⟩
  exact ⟨fun h w hag =>
    let ⟨hi, hm, hs, _⟩ := haux w hag
    (applyOne_ok hi hm hs fun w' hag' heq => hw w' hag' ((haux w' hag').2.2.2.trans heq)).1 h w hag,
    fun dom2 h hcov w hag =>
    let ⟨hi, hm, hs, _⟩ := haux w hag
    (applyOne_ok hi hm hs fun w' hag' heq => hw w' hag' ((haux w' hag').2.2.2.trans heq)).2 dom2 h hcov w hag⟩

private lemma evalZero_ok {w : ℕ → F} {dom : ℕ} {f : List (ℕ × ℕ)}
    (hag : AgreesDom w dom) (hf : FacOk f) (he : evalFac dom f = .zero) : sumAcc w f = 0 := by
  simpa using ((evalFacAux_ok hag f 0 0 0 0 hf (by decide) (Or.inl rfl)).1 he).2

private lemma stepTriple_ok {dom : ℕ} {t : TripleFac} (ht : TripleOk t) :
    (stepTriple dom t = .closed → CoveredDom dom) ∧
    (∀ dom2, stepTriple dom t = .cont dom2 → CoveredDom dom2 → CoveredDom dom) := by
  obtain ⟨hn1, hn2, hf0, hf1, hf2, hsum⟩ := ht
  have mkWin : ∀ w, sumAcc w t.f0 = 0 → sumAcc w t.f1 = 0 → sumAcc w t.f2 = 0 → Wins w := by
    intro w h0 h1 h2
    obtain ⟨s0, s1, s2⟩ := hsum w
    exact ⟨t.n, Finset.mem_Icc.mpr ⟨hn1, hn2⟩, s0.trans h0, s1.trans h1, s2.trans h2⟩
  unfold stepTriple
  cases e0 : evalFac dom t.f0 with
  | zero =>
    cases e1 : evalFac dom t.f1 with
    | zero =>
      cases e2 : evalFac dom t.f2 with
      | zero => exact ⟨fun _ w hag => mkWin w (evalZero_ok hag hf0 e0) (evalZero_ok hag hf1 e1) (evalZero_ok hag hf2 e2), fun _ h => by simp at h⟩
      | one i m s => exact stepOne_ok hf2 e2 fun w hag h2 => mkWin w (evalZero_ok hag hf0 e0) (evalZero_ok hag hf1 e1) h2
      | other => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
    | one i m s =>
      cases e2 : evalFac dom t.f2 with
      | zero => exact stepOne_ok hf1 e1 fun w hag h1 => mkWin w (evalZero_ok hag hf0 e0) h1 (evalZero_ok hag hf2 e2)
      | _ => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
    | other => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
  | one i m s =>
    cases e1 : evalFac dom t.f1 with
    | zero =>
      cases e2 : evalFac dom t.f2 with
      | zero => exact stepOne_ok hf0 e0 fun w hag h0 => mkWin w h0 (evalZero_ok hag hf1 e1) (evalZero_ok hag hf2 e2)
      | _ => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
    | _ => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
  | other => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩

private structure BitStream where
  cur : ℕ
  left : ℕ
  words : List ℕ

private def readBits (k : ℕ) (st : BitStream) : ℕ × BitStream :=
  if k ≤ st.left then
    (st.cur % (1 <<< k), ⟨st.cur >>> k, st.left - k, st.words⟩)
  else
    match st.words with
    | [] => (st.cur % (1 <<< k), ⟨st.cur >>> k, 0, []⟩)
    | w :: ws =>
      let c := st.cur + (w <<< st.left)
      let l := st.left + 512
      (c % (1 <<< k), ⟨c >>> k, l - k, ws⟩)

private lemma readBits_lt (k : ℕ) (st : BitStream) : (readBits k st).1 < 1 <<< k := by
  unfold readBits
  split_ifs
  · exact Nat.mod_lt _ (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos k)
  · cases st.words <;> exact Nat.mod_lt _ (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos k)

private def readTid (st : BitStream) : ℕ × BitStream :=
  let r1 := readBits 1 st
  if r1.1 == 0 then
    readBits 6 r1.2
  else
    let r2 := readBits 1 r1.2
    if r2.1 == 0 then
      let rx := readBits 8 r2.2
      (64 + rx.1, rx.2)
    else
      let rx := readBits 11 r2.2
      (320 + rx.1, rx.2)

private def checkStream (tbl : BTree TripleFac) : ℕ → ℕ → BitStream → Option BitStream
  | 0, _, _ => none
  | fuel + 1, dom, st =>
    let r0 := readBits 1 st
    if r0.1 == 0 then
      let rp := readBits 6 r0.2
      let p := rp.1 + 1
      let st0 := if hasBit dom p 0 then checkStream tbl fuel (assign dom p 0) rp.2 else some rp.2
      match st0 with
      | none => none
      | some s1 =>
        let st1 := if hasBit dom p 1 then checkStream tbl fuel (assign dom p 1) s1 else some s1
        match st1 with
        | none => none
        | some s2 =>
          if hasBit dom p 2 then checkStream tbl fuel (assign dom p 2) s2 else some s2
    else
      let rtid := readTid r0.2
      match tbl.get 11 rtid.1 with
      | none => none
      | some t =>
        match stepTriple dom t with
        | .closed => some rtid.2
        | .cont dom2 => checkStream tbl fuel dom2 rtid.2
        | .fail => none

private lemma checkStream_ok (tbl : BTree TripleFac) (htbl : tbl.All TripleOk) :
    ∀ fuel dom st st', checkStream tbl fuel dom st = some st' → CoveredDom dom := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkStream] at h
  | succ fuel ih =>
    intro dom st st' h
    unfold checkStream at h
    dsimp only at h
    by_cases hbr : ((readBits 1 st).1 == 0) = true
    · simp only [hbr, ↓reduceIte] at h
      set rp := readBits 6 (readBits 1 st).2
      set p := rp.1 + 1
      have hp65 : p < 65 := by
        have hrp : rp.1 < 1 <<< 6 := readBits_lt 6 (readBits 1 st).2
        have : 1 <<< 6 = 64 := by decide
        omega
      cases h0 : (if hasBit dom p 0 then checkStream tbl fuel (assign dom p 0) rp.2 else some rp.2) with
      | none => simp [h0] at h
      | some s1 =>
        simp only [h0] at h
        cases h1 : (if hasBit dom p 1 then checkStream tbl fuel (assign dom p 1) s1 else some s1) with
        | none => simp [h1] at h
        | some s2 =>
          simp only [h1] at h
          intro w hag
          have hbit : hasBit dom p (w (primeOf p)).val = true := hag p hp65
          have hlt : (w (primeOf p)).val < 3 := (w (primeOf p)).val_lt
          interval_cases hv : (w (primeOf p)).val
          · simp only [hbit, ↓reduceIte] at h0
            exact ih _ _ _ h0 w (assign_agrees hag hv)
          · simp only [hbit, ↓reduceIte] at h1
            exact ih _ _ _ h1 w (assign_agrees hag hv)
          · simp only [hbit, ↓reduceIte] at h
            exact ih _ _ _ h w (assign_agrees hag hv)
    · simp only [hbr] at h
      cases hg : tbl.get 11 (readTid (readBits 1 st).2).1 with
      | none => simp [hg] at h
      | some t =>
        simp only [hg] at h
        have ht : TripleOk t := BTree.get_ok 11 tbl _ t htbl hg
        cases hs : stepTriple dom t with
        | closed => exact (stepTriple_ok ht).1 hs
        | cont dom2 =>
          simp only [hs] at h
          exact (stepTriple_ok ht).2 dom2 hs (ih _ _ _ h)
        | fail => simp [hs] at h

private def initDom : ℕ := (1 <<< 195) - 1
private def dom1 : ℕ := assign (assign initDom 0 0) 1 1
private def dom2 : ℕ := assign initDom 0 1
private def tripleWords : List ℕ := [0x508042016c81860c06016c06e097200ea0b600ff811d00e401501134ce300920f700ab06a409f417b85b600b91ffc01ecde002c903fc055d7c344a80fa014cc06bc4a72d8c0f9c2990155,0x1c521c3013e0020132047d83ef003aa7103c78230055f020605e024f834d15600100645897e081445c005d08fb009608bc25201ed06c6026441d05ef2954d5e01ff07e70b46027c0ed85b0,0x5a091c15f004a02041acc042820f11ec427c0cb04360790a9fc443883b142e089532400730bac032c450009a005602a80f6048303dc08b817206800260036c2a9bf2898bc1ff804c002c,0x1584235001f840b0d8000d0f7001d4003e10a0a54831e015c011018601b803c002a401a84980290cff80088cc20da804701b483c009f25fe001280d8032a024804883ff138666c8992024c,0xa93403d4b51805e07b44d0003b015e00ee0c9001900ea687e01740b90297691c018c22802100d22013803400af595c0b7c0958b207ec02354090812058281001acb01da019e09bc1448784,0x2b781e4025c023e0c7c2d209ed022036bc56a865801122bf009f83250ade07d001b8100064f2e005bfc04f0860004e3ffc0544de50098067809f01430424084475e13d20bda02e182b0738,0x16d60650bb05b4d5f0e01582c59d8f10848f2c02d0015141cb6300b80a2717e510c40389aca02d60210043031f2d290a680fd00531d7b2c6c1cdb8c654fc3cb94c0591e01ac050001c82f2,0x13d8015c02a80522cca2528024072005d841500f201e303840718021028801683c8805d80b63008a68803c935f11ca1640ad595d41acc1ed809f84d714d0069c04a0080420016904d004d8,0x27a234d00680262011e3a3064500e617a06b6d4bdcb8f09f004105a48f4007080da83c78f49023c0d481580126004c049c35f821a1f78019c3ae81420594724851f1d000afc0548192c4a6,0x14817d00d601b3012c3cb40f7ac6e119c01d003856520426085002f804d21124440457886e0af80ab02b0086123f0496400c88432a5e4ce05e0053506ca14f8170005c04fa02dc13d8ddf,0x16a4c86434f0109070604a58a31b1106a22ba4ddd0ab14e7619c81b2011f62d01ab81bf834f069c6f885a503b014d42eb040483db14d2058c06f00c202ec02f06e7060e136610806fb8306,0x3b211000460e8b1ce5003e80a3595122406a40c9870d310d095c0580da8869236706ca817119b092400651a084f691cfcd230c5748c619800721a8097d6205918fa36764f00ebc5b100fe,0x29a00949d6c12c576008660907829eb3b00aa027a915c005486c110880330ec400e0262058c098400f0022aa7d116e0160164260044dc01847e70fbe092001a82e1006d3f7a081003e81f8,0x239800848fbacec085e10dc00e9210244016d8917125a24f4ac402d115622a9612e4a7f84d954d015f499180140024003c27b051d00169af9442800a5c091fe04c883c1907405a537f216a,0x61b02feaae807c00f01ba0037806c2dfccd900330064068001881ab31470d4a0166b36d84d61121a4034786882c14c07c021803e20ed636801ba45c21980fd8ae98403082600a52c18028,0x1ee82f407b0b7f173e03c40770c1e01d8e7886150c480fe209ccd3f8c640520038066aa1881a440a64ca737c69e3864027ef8e40012ed8b80498090011c5f3c75302d02f760228b8da2ff,0x13687a9cf0789ae3d0479100ce94821565519c0d04209030e25a04b381a8139675900b601b2149e051009a1c6203b8fffc2a30111041b251cff84a9702148162573810101fe089c07c0230,0x7bc0044cdaf8ad4022c045c55f27303e0c1514095012c37c670dc5461c4638b300423a9406a0282239a03f1cca1482732c51fc5438a3074600a98164141a74c40d59d5f12260600f680181,0x53031a8632b7ff18b1342013a4c5d04e06af1c3b20f304b6302012d4bea758003c8d744b6875946bd05c70242108e08d8d7a8229763022844513d000218805858f9b2a16166d41edb8af8,0x1d3e894c163875e44a40afc04d8e2801406078c2b00a701561dd0f1f02ae9f2e02c805f4f301b28364cc938d736ea00a686a50d4801881ea0cb100c601901ec80664ec39c4e691406d00dd,0x48440efc82ca3b746fc0e88b0b1014b1061a687f830ae2d0c3f881bc8350067ecae403496a41f11561918f231d0dce1ba437c07000102d1d8043871a2e8ad65076f0721a6dd4c0839f35ba,0x9bc130c00b059625b0127800b92bb25744a2424b85a800344909594922d56feb0e800dac844bc810a88e70604237e46b0ab7002200460090894041e496e00c487c84015b1c00d884b1481,0x2b3e56188ce12d72a984ba0aa515332640544899114f826ec536ca06940e283c5118a2f147eb7d8001cc7f94760230a0b4a55a6a129ac4f6c004000db5644e58a79a6a026bc15b8009aa67,0x1c8a5f98bee97d81d4a3b58bd597a02f123be8baf8f011e1e3d287aa8f602dfa5b407b096b01f123f6c7f08fe31fca5908b0e102c2096580082a908821c85748ae391112b5a56b088d112f,0x177c6b705df8c1f187031346270c7c195e68a0d139a09199867c0cef99de19ae6694cc20d071abc6534ca10d8f320e37746ef18f6316062bcc5718921be061e0707983c303e3868c080e23,0x12d87a584b68973130c26c8f0209df3b1a75944f009e53a9e75384f90006144673485200a4214b429ac5388a76151c70005520aa637c26f0455b8ac615aa2bf05850b0d363c2d045b38b8f,0xdac8c7118d870e0eb61d703b4076f442088190ef21c80eea1e143d787dd42a8854c404080b419c2155040a066115c805c45888b63fde7f204639f933ee47d70f9b1f12119e234c49f1ec2,0x50109f782a3a7a44f3015302a705520ab015782b0a6984d2e15c1323a62e0b4017e12f1861c4af094a031624b60cb0923d234065c0cbe90d8330a3fc0cd68ee0337a3800ce21b2036706d5,0x808b6296bb042e086210ed641845708d811b96022bd5571c121d5a204880932ac3d5861480556a126825584b754de13742712a66544c139027b852252a4a4b1484a908515814ad4298536,0x65ecce598cb30a65decb0819c0343649cc8841a631b663240d9d8b1037806fcc4cd88db100070cc2701c9b05e075cc0801da2fbc5f3c0ee81e12f475e72bab971d83c45bfcb7f41e32d8d,0x73ee0971ca838de04c0e1dc130b87570d8e0f9c0db81a701c0a3814e82a66e6cdbb5b3802c66c00d7a9ae702cb05a80be817d83076a28d43da7b830b062e0c8da1a343368640cb99f9b3df,0x84ea06080ce41b38202067c0da01bc80ae07280ec01e17feeff81fc281e27e5207a1f5d3e9d7bfc07e410abd7f7a9cf51810bbc077722eda410c823404880935d64024e7568e991d11b9f8,0x1e003cc07a00fa020e043e51f0110927124b249149200237208c09147c0025a04be38147008d991a1a2fe81478a8405300a6816202d11232219016a88410ff61a50177862005f213d4279,0xd601fea8fd4d20104020ea270088011602369605294a3d5473a8c85158a1ff431680a809d01593e7e7ce80ad0182030c066ce929c50033a6f300d29b30038a68380e501d003ae60100ed,0x2ae4b6be0030007001eb36f65c8017590600760118023d847ae9d5ac8028d655aca60182b0cd618]
private def stream1Words : List ℕ := [0x7cc98fc92d04fc6449888c8fb2c41fed629ad92fef47a16e893980e04c3c7bf65a1abbe3616fa781d701197b22382c7006205771f620f750570d087a1de88f84,0x5b826f8ad6daca2bf4722f8e9980eeba15b816eb20a0dbfdb36bcb27723d18738dc7b7095e61813b901ddaaf395d4af0f7c0c72ade31a76e02f8c8fb2e09867f,0xf826327875e3f7978e3c7a2bae656c345045e0a6ba3fa5d3943e0fbd730c7fb59d3a50d141cbdeac8c0a1f040496e3207b2c55f26bd35f811c78f3cbc45f3a61,0x59ec0ef4a645f7c6c434511ce12fceb66668dd4610ae2abae859fcad6e71cbcfa745601fca98898e4db97cee87f2b1efc00ff4742f958e5e05ba2b1d0ecb479,0x83ef12c9872e7d9af33bd7bf78bda271dbc1bfa06523a2639a1e5cd81887f12c7476e39f64bb4ea98bbf146fecd8a8a32114dc1bf8f643b8fae28c04f4b604cd,0x2dd158e7bddc1f43ff19a1ce7cb8ace54f830e06bd83026402cf6c78a422232da37769ee9a77e7578c5e51f874e007f337e624d357035db9f09fca0f392456f,0xbca3fa96fcf998933130bfb9d4b392408ba34e54c6559735dc63b225279391b1d5e5e11f537cb97573d31f363c99f0ffdbd97b595c43fc86622027f1b9f55ec3,0x6d3f0945f36ffdd4bad672077dfb3cd97987e7fbef3a6614f86319bb02668a078f225a96c7d7390b3fa9daae90ee74c29f0defad8c8be8a10601d7550141113a,0x8f46c9970b3cd6b5cdb42760ee4e60404fb92011fbe33760eef615a13185f841277c7da24c13f0a7d34cd09800e79fa7ae4a3b22e5bbad5eac7a36e1fbc735c6,0xc08dee7248f373773a3a38a675b68cdc426e5d5f00dc8b7131e8dafba4712d1da2b6531919d677d027479c68f0eff91f08d1f92c704fe9b383febcf922e68789,0x19f46c0985ce8ed15d8b28cbe3af94ae50f83ee3acd4b501a1be24ea1b4b1c62917f107c298ea61ee9394eec350ce98e3ff752c9e73c624c0378e63b39a3e26b,0xce82aeb8c02f675c7582aeb8c02f157d79933204ec4d94980f1de1c896995e527b4b3fdc1d816e8ac4d8e3b19114b6c4056e11782b7b3c7b8c398a8eb5a9f79a,0x9d2e7dd650fb5bd97ba9678cc51af361c1d985f90c4db298926bfc72f00fe1dc8aeae5ef89b3c62afc2b6a6bcc9983fff0c737b372a2a53baf307ffe1816e1bb,0xeaec31e2a2821ecdf83fe3178ffe56fc4b14e7f8afe007d8b28afe8ac749982ae3a399dda88ee37b782132a017a7dfb0ea5ae32a7db90f75b3b5d2e3c44ba728,0xe2209daa30b9c51c8a28c9834111550156756c92f1d5c1e7163c8dbc1e0db85b23de6582fe0a384ae3ba8cc1d48e8e7861203fb333162ee6414676b41df11a0a,0xac5d908b5e0d3836e48c29b3b615135ad2114443d6b4d6921a75b33c1751118bac1127c9c7e7143d3775f7c9170f5c0b745652cc1a08885b0b1e5db939125866,0x87cecb7ac3e647884f32c4a7b860ccc4f30fc8af6b5cc1f251c52f7c6cf7b0eedf7bc2e5ffc0b49e84781ef1ae69834f9edf194b0a7c238998e1ecec64a0ffec,0x9d5b6a1cbdb2b1c75a421a2806776658d2419ccb1964608e9614dd7325f85adae367679fa43f017c03f07bb5dec17be1ec93bc6f047c1fe1c3ae6e953b52e1c7,0x565af7dca3101fadd5bbe6befa4852bea2a69088b0c6921c791ba91d403c1f724638c9d2a6934e41f8d4e317ac7e86bd5bc062bff48932463a3995908bffbcc4,0x4b2078bdc303dfd1dab377c84f1bfcae7267d37ee046ff28bf3dcd320c22ffdc3af648d447182e0ccc60b6564228e0dee037d6b5b6208874d619544404727611,0x3e30fb5bbf676ce97423c4cf00bced9620bc25714676fb87e8079bfe52b8e8e3079f32821381ce36f9db4a5d44f3e7c4b777bd01f123e05f5f10bc237029e89b,0x98bb90eb87bdae3178b3e2b7e5b8b6a8f8b0e6eb885f7302543921e03b9f3017fa501998ae6cad0995b21b77faa233faa230784ae0bf9d2e5ff8c3fd2cedc0ab,0x9498779dc93f57dc61f0c5dadbe303bd25770dcd3f2cdc4274abdcdc096737ca775a5d73f591c3ff0fbca878d693f8c3e18b950f28c7309cbe36fbb3e467bafe,0xe76f81efe8e35fe9b2e1c3844e6b7c13fab024bf93b2c53f855f38fd5f534b48454f1462d3885e0c7dcebb01dc05fe956e32c7f8b3efc7a44ee6e04c778b71ad,0xcf17b876adb9aab12648c747288c8e32c6122379e0b656a8c8434500ceeccf1da833197264a120cccb71999632c13feb6247935fab02d8f966ea9fb7eeec797c,0x4cf5ac426b0c70cc582855e64e855190ba9e0cb89332bc0efe1e3712df1afee0ed846554744bd95aa32131fd898e37921dc8afbf63eb806f16c1975ebdfef2b9,0x67b9ba652c70bfe06facb81197c2e75960cee739b29af13e97364ecb3c345216cfc45fe93a6867c1b69642a597898a30676ec05a8e7b9b626c715b45211437b9,0xc9b13097424a1252ba21e7cee584a1f42686c11c2a2a696988e7efb02e4ccb7f079dd47319f89924e2e788eeb0c48f59610bf4b1d70287b815e1cbc5b290e3c3,0xff72c71843eaccc7f6268ce85c5e53471830f3bccc49ac948e9c5e587c5b2964a38d4e4d3bfaeb2f44d49e7115db9cdb6d1d1c58c2441e3b5e93a3c247916d8d,0x12e36a5bc7566a3bb29f2ec25908e33bdf32961e7c13786b2c840df43622362d88cf52e5d84b4b6c2b8aba26cc3cdb466e220842976e660db47063992bdc1daa,0x3e133850e0df9737e1c0e7263c407f46b31edada6309692221cfa5c5b6d67bb94b10bdad888294b347c222310af61700dc1a9b1f620c32eb837d22acc561879e,0x7a2d4670d926aad69a8948e8e2040b84fe58dd909a11e9b9205d2dc0c330060979c3110504bcd18884943c76af5793ee13bfc364dcbb7417ce17dd6c2bae538f,0xecaf73661a0ec2a70c7c0190a89dcedad85c085be1cd55845ef477c7f70a1d55b4b4d5129203cf5b53e0a7a30e113cfb61702b4cd9880d203ec55e72ddc96736,0x2ff68bdc6f1f7c0175dbce3711fc59fb578ac859f1f46e098ab1d6f9c1df0f63203780af4ae7dadb0909698e65244535863dd01b1512f696fb4868db4be97364,0xc258838623c0c8df3d605392bb54521bc39f816fed69a7309782aa0256bed3952cbc03f8772a293d9ab1a61282cf9ba88828c1add75927eded2bf4e9da7f601d,0xac298e51410c18eb4504b01fde9b337518bac54120335197f672c95959f3a0ffec3f86fec76d4f58eb0b77610db480d3206f254787ce46f90df02dfd8c3196b4,0x4f8cc80a3c062b7893121fadb4deca3d5bc065a7834eeefa4bf80f3db4bf34c8093e24c918e9501650c198c98cd0c48fb2b1162f3876ec264c3424a9ce95efa,0xfaf3eb64b3833850c64e65bcb5f752433855ec8e94ef7e3648c765400f89622380ceeccc98acedb38a35a1d848f7007ccbf003f1dd0b7e753aec05e733a3f398,0xbc1bf5ffebd92319fca98c94a170ed31daa09c4ea8c34523ce7ae54fef2d31043f85d9301bdd1a630c629ba6b38b6c2588685d017075ce180869e9a6a3a3ae0c,0x34314fe5a1e7f283cea4b86bfd4c96f483d6f732dc05917e90d951afc67fa2a7a431c4b789ced4cab7d772a0cd45733c79b6a1951e7b9b676bddb51191c1a71d,0xf1d5c2f7236bc7afaedc3968ec0f986e20b87bea2cb509961ea8507e1764deda630c7c6c247b5250d2edc9b13a18979367ebd6f7d96bd50e1c9b7d52078fd615,0x7109281d7864e18f80ce29ba6b993862c14a372d7c35f821f3992dea67926e71fca30f7d2771f1c8198e89f96ceb2f84eff6c5cf5e1cfcf079e1da8b2d4d3cb7,0x4bc21f5661a7e6a332c6e24bc6c247b5250c6bff93976e4e8625e425acceb71fcae83c0de2fbbeee4cf8baf64e25b2b31e5ed511563a0b3c4b68e56772e5da33,0x297aec87924ed6fa9973e467834ec67cd3cf776caddac6b13624db565863510d14b0c0df1132de5d4fa96bab2e78b9a8228345f7be650b8bae99f9c5f72ce473,0xca194b74fc1876a750c71a68a0a3c577806a6c7d883b50c043eeb346ba51758ae2828e5ce3797b4c4e9973ed850ca34313c284e3751a6865f70afa60cc7375da,0x2eccc620bf50d345375a61a0218d0454537961f7901ebbb8dae297f0359684c59be84b2f784e6535863ddc98863eca46417818b37d0c792120978480f037d139,0x41358089fe8a6ac1462731864a16f35fd861add758aa730969af76147376b652ed1f8be953806e0c118641045eb99435918de018fbb15141651d35795dcd8e8d,0x82cf14dd198389291c477eccab533e6ea0b4ac959fb15743a8c39fe5166f22ebf938a6ebaee5461ec988817dc2de68a3d62cfd5059f3ed1561ee8625e4107256,0x85a8bd3e53430cc5469de2b3d7a390c3dbcb6b1b1d107ed041564c6fc56dafd3bc8702d05bc98810e7cc24a27be0a3e135a7e0615b3b3864ec60a2f02eb56984,0x463c7871b1c1afc460955b99e74386be64793bf6ad7191b756123fdb256535185d9daa8c5c75a30c74428a0bab765c24779253e61251450427b68594d6b47424,0xb254d6472e3fe4f445f78901a12111052f636ce6d78dd09ac63946b278fa08f74e398931cb2f463421fbf756f01be35860ee84d3c8ef22034f4fc1778c31b48a,0x813dbbf361fd9a9fe59f925e14fd13c56a2db472db7b68cdc41d904ec8ff531d5ce99e86efcaca98e3e5f7da98c3b05011801fb1320772297acb145f41847f1a,0x960cfe2b8d89596d1dc4f46d7d40462c307668f4776664f2433ebc88657cacbeff8614786be327b7b045e34c5747af6b0b99bf64e34f4c4277055d14722dd4bf,0xaecb193b01ab7436bc6e84e572dbd1f76adf5db03612860e3fb34cdca17d774ec33fcdb5258ed64a418f263c544873f9d5c732fd23f28de36a5654e7157c16f5,0x7c177173c40f8d3d1c76c9dbdb71051c3a7fd3d7e666780beeaf34c582808cc90ce4d898d1ee2f0c8d806e0c793b121d15c684540400fa9d5614dc40624700ce,0xd3e89f13d1a975bc65853051877b90b07743fa14c4414a371b6724b8d9930cf2208672d3bbcf4c1babcd5764a26c8580bf9b5ef99d93a93d6bdc9df059cccf33,0x3b948eb0c6587fefcea674718b995505194312813877e857f231cfec59b8ec26a50f7db534571421cc18a809257658c23fd5626f962404bbf11bd40f169c1770,0x410fb26f6d0db8b03056d2d3c299eae383ca94bf8a2ab4780b41287039034d0ce4d8999ae32fbf313652ded15c4ddf213cb1f031d59c06e11fc2b2165afa26e3,0xaa949819b866a50b869e523a20be28a80b84e777a8b3d8b610b87b6d3067a3a395da6928498b52dda9a59ef5f9a9f2b013e28a9d8e1ecb5b7b1929ba71ada3a5,0xa6c0dfce0d2b3979a22013ca30dfc4d82b00de399cf3bba686c34537325d37f3839acddd8b396da406ef127c06fcd6f24cbd6863f9347baea0a30e871e5c7db4,0xfe735b6b37620c7184e1b78d3517a2d5db0b811d6fa0af67243081e2c7a935769234c77358e396357c1361c96227e386fe1e3f3b683c6a74366a1a29b9b281af,0xc5c6cf383d9f7183c519b6e32ea195b1361be4e95a433571b3b1ee94077297fa6acb98c63619f97956b4c436bbc646c807623dc52d8a3e4228a0f39207b3ba34,0x9f933e9a13a6c2c15846e4386740495eef8ceb9bbf718e998a3667c20beafa5aa43ddb412e6033a2874243026e41bbc9ef8ceb1b0c6053e5b6364af74755af6,0x434c83ae72e97c7756461d4eb4c4168a163db5a93a599465c8c73ffd1f7606826a47383df54de1828c5d2365bc8ef5abb4d618ec5117261c02f0f5dadbeb20e,0x86921977fd07d39a94785b169f45a8bec078d2e697ba6e02788fe7222cafa6ff921290e07f207c887406d80a7103c117f278ae95b6ecba46ca22bddb193565cc,0x4fe766fd8dbefd3d3b7a1fedeeb606ba2dff43e54119631fa490bae183e83a06aed727231c36f20bc0ef2c5ce4449051e29fe8b9f60af24242de6a8ae2d3ff34,0xe1b7893075d19a43357fae202339d8aeeb21a19c6760fe95cfb257ba3a1a20c73e0ef8bd4352618c51d4f2ad6988dc62bf3b32aec42dbe8e923dff8ac928a3e3,0xc7dfe541995766cfc7f1899e4ee49c6828e1e7bd33c69232c44d5943356023041fa869f629faeca9680c136364af74743460f35632e35fcf759d59a7ce937a05,0xbd9d8a36662ec146d9c80803a128628bfabd3e5a134bbb25bc2c2c307dd31566277eab3c7cb6b4290c04a1a0828c090c09b9ea93d91441be6b7947fc517077,0xf79136dfc6efda754e75b3375183cb8bbed2aa52621071adc04a0f04dc8d9eeed8de3507b27a2e7da3181c6d72860a3efa0abb59492860a33d484323fe093ac3,0x686383ee303ae375dcc6f1d7c63f4f7f4e59d68881237d1a7cb67878436520e0bd037bfc750c76ebce7f583cbd70c9d699c4805ff9b7118feb42755a83710c6,0x730d618fc7073f4da83f90c3cd679478ed3d8490be253cb3186206ef054f72ceb599f025d9441722fc417d1672788bf90e9190b181cd17593f2de431df4c0df0,0xb4772f06998ede0df85ce922d7b031d1025b975e96f599fb22716e35820faa40637227f31c03706fed4d9e3b50c3366c5437f5561cc243e73c3c3d9bde44c818,0xf52769a7b96630d165588f95f61ac5e7053c0073cdc39f3f78cdd5bbb6d2138e4da8325663c9cf147ca988b5071230e5584884d602ab3f0afce85f99eeaf7e9b,0x33185ec01a69284e68c80a83c595702dfd8a81df7186b5f602fe83146eac85e83e54d14c23938a30bff418ec1ce23f958e0af86b74660c74707b007824a12c6f,0xa9286d37821879ace84d3d84829fb777facac6d2405558d5eb314de5b0a0a7bda6ccc64b3806b4c6188da6029eca184cb380630f1464946303bfa193b6f64a7b,0xacff9a2e6ab86fe1ecbcf6119c8f2d8e99ee563864e0af86b776e8c74711de00c94243b7053c5e79c6223c9b4d605fffb053cbcf139cd9851e31b815e78c19d,0x1d3216c2]
private def stream2Words : List ℕ := [0x64afe50072e1c2d72467a8af49a20fb6cad82391210c3c0377d5d07f0c7c85cb36474b22422820f84692d54042079363e78d3e2bb8606bc1114e287ac0e90b84,0xe44760b496d21a28777f56e0d4d81b16dc44146d808f3450a693b0c59c8843b6670cc586ae313deb3d099f44918ef1750fc646b414cda2a4b691480c54961b62,0x5ba0b3564bdae41803102db841f08c69fdd0c83b8d7f88c29f8c4920e083823e10d52f0a9c87b588bc92d16dd941076968ac11ff1cd62038438e63bfbf36d640,0x5445b48a716202b7496aa0a306877d94670c8190889bb4915c99db1294e7237ac7056e097828f9e60cc435d1d4deb80620fe5e4f125ddf72b63a78c8a8fee227,0x18db01c18511613f2ffba2efecd3f7ca792e15d23137c73f067cfdc2bc67f4c127009fa18ab2033fc49cb0662a8ae2047e5312fc8d8e27fc4af4915766021804,0xd51903e89f9bce2a7849fdae918c883e60ca549b48a38712226f3903eb1bacdef73bcb612e656fbf7e903fab011d51a29ebed288d018d31524e2d39bc88083e1,0x4fc945e91b926e7dba6de3fb829ee8f93efacc9076a6404bf1ffc5bff562ad14187209ed98cee47b8efe0f3829e4ab89bec2326041fe6652bb3824e713808ef0,0xcc8f9e2dbdb305fc0df6364a1a96399fe38fbb30d0d1ee31c0b7863ce4759a5339601392823fdad352990e2666bb1b43642e4561aa33454bc831944634c546d8,0x79535ddce71c1d8194bb7710ca6033dc76ef39eac2a7c4f787702d298bbf5d9911454bf7b90682d1187b093e8991fe08f84e8c2b486b79688c698ab8b1b623d5,0x87e77bcf0190db3ed8d3d041e0dc439c694c61c8a9de1f3994ec37a80ec439cce427a0376fc0c7189c58f401d197c769cb9cee0f78b7e653a16e77f8a3609cdf,0x288aa734df9b96e6ffea3d6664c35d0be571a3e3e6e1b7b686d3494459b15247f05b230474ad21a286579d6ea3089f155dfd86453c977048e78043bd11f6c9cf,0x886e237dcb3f60eca28b217c2380172c6f53962e49f932f68c49f4861cc6424f311511556a638734b5f95d0b3119bc4ff0e64f79209bc28f043c03fc372ecb19,0x93938e07386ba767223bc1b7a6b0c5670cfcfd7235f1dc933771a0cb963e42aad218a30e74eccd9735d6ddc64fff397d84f68fc7a76e9c2f76d3c36794688c05,0x111490762379b7e14f85ee07ba8bfd1cd5395b7adcc9b02c673780feaa028eb98aab6b7cb8ff66bcd1489e89abf60e619f6e1af05823690d147ecd1cc82b98e8,0x35563cc59c2913d5057d458a466e21215f89b4e600c408b751814b9a6e3ec41823693266638e6e56df7f04690c29f03de91a482be257eb3057c46f093d9dbbb2,0xe459fb207a7857f78da43457cee90301fd240671993c66e4bbe9f18f5990be15fe3b3260ad5775afcd4f1c7dc9fb06d2ef1a1b693514eab80325021c24d182f5,0x17c317637d1bf4b6293810ec0cbd8cfe0afa6b4258cc134062a6a3dc32761d7839e02fc1b64704ce406d5f0862e0ad5466f8c6f4d91a13197cf3491ac4355073,0xdc937566efd992be0e3aab78fda47527c26f3d9eddd931cdcb8a4e043b032902cb79484a473163e3d03655cfd7aa63134771de499bb2366201f802fe2ec5dff6,0x78e0b6424f7d5bea7aacc5808f388666d74a9ac8c8a889dcf02eaec585b39012488cfd80b35be998aceb2b0cc5f0ba0730c477133e04e4042d9aae593a2235ed,0xda44da0b2b64e3d0360671ffcb0afc0cf9509bc11869e27fe0d638d7f2e19fa828c1a7b2aa60557f0786d34943046e48c4102e41f37835f11e733d5ddd8cbe0b,0x6e734dbd7009f4df43cd1979604b839fb6cb588bd5c90c9c31fca6b83912e573819e23fd7b8e6b17940e643ccb0d38a4c712cc990e4cc153ff225ca072d61a66,0x7cb842e12f828c24bc29f717ff1c331b3eb1bbb3d2f768c81848f5f76e143009ff4d16fec6a4c70f6fdeec1bebf06e0d59818e92303bf3357e19ffb0a5eb1deb,0x7d8310a6c2198818fccc4b7d945fda454e5842e49385af2a3cce5ba8c1b3db4f4a57997b60dfcda484b3ce0c3acee90c329aebafaa6e737881e72eedc2f9b5e6,0x915724ebf832f7f4c6495f4162ed5404b6f0cdc99ddb097c146019f72fad3d2ced8ebe9676c998c4e644c650580d2cc821ef6c659b1516608f661434561b0c53,0xe007bd748c04f0565dcaffb5646d3d862e187819f78c71ecb4f43c11d676c4b7be7b6d39913417ecf04e419f013f2589ae7259ff9b4ebd41fc15e6e36d88bd5c,0xbe6f4f8cafc20249f1f994f1c397a9290a6eb2b32ce3e53b5778c59b4f4b3b644c5563a672a76b80eeea0a2cc5dc2b4f63526ca383586789fbdbeb065c337089,0x93011b81af60c9181b206bfb131e1d7582825c7e7ff6c2397b4f72ceb1a932266228e45593ae40c0184943851763252f8b2e2bdb5a52fbcb15612de7f589dcf7,0x49b916aaba40e2bff8bc9516c6aafa1ff8b5a8a1a2a61c286b09639c18f625c559c90e29b7e423d6a4bc545147039630461ae1f8a2840f26c19852f34c5df552,0x39c960f38d5982b04fc15a2ad8e0c790aa808c13bc2d7d96583a17ef33889fb6c53ffe53382bffcf498608734cc276d65aca5808fc28acb1ec5c70578a92c046,0xbba05e4df80bcd24c339ece28390b511c64d25f88a081e4d94b05101e3dc73171e15f445e8f882bb9ad337fad258a177e458482a88eaa80fdcedb047e2fb8a22,0x2fc53a7c79913d11e5ce587330b6cd18c7d634f861afcd9f038f6ea020ac5c77d11013378adad44a61278579a46795de0270791ae023db36e7ca4272399ff026,0x3ebd86ba31c53780af86dc588019c7d88336ddd172261acbc769656c37c9e1386720c3efb15b3c1df7f1db531a488e93b3634d95b6d1c2b267d3d8c858e16fcf,0x61c7913d5a36d2c0d901962eca7fa50d142ad2741c23077bcfb443f4c6f4bb4aee3f933e4e39b4e067b1af063a02e75b922f4cc6182f4ec1273072a42cd19b02,0x3f89ae92997a45e233864f32de5d73a50d1448780b46668dc46152efac0184b61e5b38e1e66c0dae9c2f08c4d8cb121c047896a2023a731169dcf7f0bdc3873b,0x9c50f711c78f054e692e1450eefeac24977215c6875d66cd4274adc0cf6d1d31f4cfb7169ac2c337047cf5c23b16e0d4dee84de21f8d33144bc8641c231e7b27,0x613fea8a3e3bf900e86cc5929e02f8c0b62a02357844f22dcd965cbc9cf419c94f1bfdb40e7d861cf817fbce643476862ccb43453e7e00c34ab716c4fe440222,0xe4596b4dba638381bee6cd57de0b6865a1a2809f081f31e1b936122232c1405b1b13ed47a73e3a3d539d63385c8b1d7aa267bc343662c55c1b011d1e759a8c2d,0x455f7580b437ce67435c2a780fc5ef2bbc657155db1873039c0bf2a6d4c3597bd26a0cb98730c253a036119157511090529dec07f976f7784bf36ddd85b1b704,0xc80cd9f0b629396b25803c06f62bdfe73502ff5409f250c2e3a8305bc01ffdcc66a05f86b0d185f3d8f5fc8c5afec60b7844fd2e6186fa7faec1868f82da18a,0xaf6f6ec98ef7798f6d8088bc9277c36f153c05a9f7375351831fbece1cb812f1ad50f561c4df2bfc56fb7724cf4a4967113c4bf1973a6a1b3dbb747fa3871963,0x7a2d21b635061cc3192e0cb8cc967a34b87ee2243fbbb51bcd1f57fca3f0e9f4586affcf49c6bcb386c202b6c4731b69e8e33606c65c8b350bbc097ca632cfaf,0x45029c8e7a5551843781b101a3b431475fa31e4bb8d8f88c9e740613388b32eb2d667269c75f8960ad06f6474a28f07f7632b803fc2e4592feb2d622d642ef1c,0x20bdcbf21fc3b7113cbbf149ee5fe8bcf3222257f8880a9f9504872605bfb956fac19f01d461a021a9579802e057c17fdcc70f0ddc6deca12fe22ffe5bd50d01,0xe018fb1064ab9ae33125c9bf341c21e8860fa4c3df296a178bb339c177125cc0f2abd7409751710d54a4c1f7e08ec4b655b932d5fe43213e85390ae88c25e1f,0x7cd2731636d86cd8fb551944666c0d82cdbad60214bc4883dd9e61251e51c7453c78706bc1239e4538a1e019681cebdb1e62268c0446dd9532f7ea9a28cf76a,0x19e8ec14e622c6783bd6e2c95883f3c7770d88c5593b211cacf189c2179266ec8d9e9736c7b31220c0433fbad55752d346bae03b43eadbba5fc2ceff387c8070,0xc4f7117921a6e78b336698357c364ae35def431d6ca1839c31e68a3021a6c480beb25640c278196fcb94714d05058280c1bbe642df434167a92a617f8adffcf9,0x32fec67adff923341da67966a1ba4ce197f632d7737a06c814dfe0fbd80af7adc58834dc9d7177e79d4b0bfc9efd2616f9880823c995752d6b64cc2184ee03a8,0x2bec8d1dd2a3de3f7c6a2243b75de82947d6f2943935efd7f63467c13f029fa1e135b6b270dfdf193360b7210c79f5b73782029c39e3e8b386a08f1ccf77669c,0xf6b29233134bd3a8c09abae24f8e2e2c3f2815e54cecf0f6323cc0afae6327e1350fe0affd7aa1dfb89e17b9db781fb9fa8a5addbb7193e61815e24b8e2eadfa,0xa7a573ace1baa2ae9ec05829424fdb840f26d6525718b2f14d0404e1b14e187a5b3a65cc72706dc2ff02610caef553c9576d0bfff5a690317c2df892456bfcb4,0xc058cfcb2abe75ba8b2e028cf82ff74c0274b7dbd4e0d96b7a6c6c5dba955ff6c35a2ee083d4f68b5e0dbfdb055d07cb1863af54df703bc2195ae1838f3289c7,0x3d7ac75224781ffccc1373d426fae77b40e25385ce31b867e15ff73141db82cf5207f9eac317f05b076c609bde9ea3ba91c33c1f7b7164a20e1f45bfe47a7289,0x3811f94c2570f60b791317bfc5f2a6a08a3b3c597093eb58db03deb1d4c48e7d600de5d5a9ef32cc077d477dbc21ebc7bac75239e99a4e82c6db882b2341bdf4,0x3be00f8bdfda88398af42c6df686ce74de1ce9d31e626c50c0cbe49de9482fedefb58e76f9d84de0cd9cf59fe6d8bb55445dec736bc06f1829fc19e14f9f5e3b,0x98e7515b594e2b7b306722a313a48ef17152724e97e19b30e9d25ba8c93658c0ff50638c3106f9ad89bc835e0a11710dff5ae33a62efb6b5b417c5a1b276ba78,0x86da9a1438a95b1e61ef448045f84c6d8c0b1e15e44012ea2db9986e8afb5ce5a385be08ce45709a33c1711141630e2184940c3638d7f88f14c469ecb6b52653,0x68e4361afac95c831f620fe774d18298ae1f7bf3b11b5db9e13c147bcd580bbd85252b6107d6b6ae7a2cf886e8ec7002e1a483ff3267a2ca8ec3af6e6bec1c79,0x1db30767b79b8e1dfba3476392ef3986708d7deaf8b9c694c618a07688fa484440641a5312bf59b023fc12f047d4192bb3f90c343dd373644ed9c6811fcedd1c,0x2e65d55404611fee4de447abcc6e0d4dbe5e5d7818ef6fc02e96f965fa6c6504e456067049c1773360ec05a2321112473baa8081ff20c71a2322bc059edf9cd6,0x62ccb4087b935147ed51813350cd459f3e26bab34b7ca1539cdb3545ce4f071e6181362fee5037616224822f083e118db050fff146e7490968ee2472f34d1669,0x70164df8bb63dc15d8ba5720d6d916fb2cfdc2a06e2292f04046025e4a1280d85884f62c4f7ce616d91f135461eee4d466fb86ed7d8b419c21f08fc399caa34b,0xf99281f2694f8f077da9b430363d7a3be22bb0fa39e646ca1fe3df604f96359c94d0db0ddd9cb6d203a792097dd4146058e03fcbb7906bd75821f9d71724dc17,0xcdcf11dea18ebf54d6863af5457e32c6e2523838f30c88f0f606f7d8d33909010c62d54827fe7c8e91b6383bd65b43d81b137c2dfdf61cde98d3893915119c09,0x3e853a38ebad87f5fbcfdf7b3cf7f035c99850e0cf476674e5a934d311efc9b7d8614c9cf686d25a2874f815c940531efb2b3f8581b3c9c10f1d62ce148ef2a9,0x6ccf5813f767ec35acf62dcf5f76dc83f055ca45489fbd410c30bda3541c33f5e9ddd7294c1c09fe3c9676c3d8a8c7e447cf34467cca068e00bb437d6f275fa1,0x3d4177477a38a6f1c3b046d372c2efa26233afb0d1da1868a9e622c300af0cdc5b9310f2f845f3add462eb0264ac1d8034c6f4dedc731b9ec5af31906df1949e,0x8ae55fb60866cfa03066d255f87ef3b10ef7ad981e6cd74f5b69063bff1c0be5ab813ee0dd9a9bc515f55f1e299f3cb77a8ec7d8839909a164ff865f6acfef36,0xc75f3d04f2a3c9ff451d01c16e22f865e8278c8e0b3d0b2afcaa7099d38f735dabf9a762ab7993fea81f800eba2a82047a8adbe6cc3f73e76260fe4b8528627b,0x8123e07fc3b4a65acd435839e94c61b4d7b477eeea9868a1f620e64bb7001e7195bd144dc8670abf94512ffe6e9d9eb5d027e799ab20622c3058e677ecb3f9c8,0xea3f89ceee3aeaa4e333d1b28a479f4f68e81c2b476e17828e2239e0ecdb8b0e87b88ae41f800eba08bde8eee648a9f035c0d81ce38bae921fdcc117bd1e7d94,0xf376cb38a5ef378a7e81f800e00fdeae81b08652782b5d08dd299eb026427db83766a6c0184c14e8b3897e88793ee9e7970e7c3b0aeadfe0f786ee322a38a8b0,0x1186176d25b3a523b3d1346640c4f70d21fc2675f632c91a8803e92a604e2999b0377aa239a1a731e629097fdb1166c6c29a88a8a682033ccf99a3dd054a7cc9,0x177d1b026e57fabb9e3f78a0e0b7b29f32e65ef54b05b3a7ecd8731503fc7d8830cdd24f491eb5e8f030b640c8970cdd9da537d199d31923d776d744fff773cc,0xec97988e5cba41ede7b27efb79b2e763911e17796b51602bd731d663fefcdb7bd52fdd4a7319d32734fd7b75bbdf9f439e0df2fde319a65fdc0f81e7645f8a8e,0xb0577b620f785ae2a3d130b5c4efc06ad3813207a38cce98e71dcb1c7a39218fbf217c057ad11b4d91d28eb257c21f4a610c5621a0ae9eb20a6c15b66eb6ba5e,0xb3535606d29d6958e277abbe83f99ceec398ee6edb6f09dd1b707bc73f1edc4370868438a8e553951e227855e283ae31cd8dc1bb3466a6ec45509811f1ef298f,0x29]

private def runCheckAll : Bool :=
  match mapM_mkTriple (unpackTriples 1381 tripleWords []) with
  | none => false
  | some ts =>
    let tbl := (BTree.build 11 ts).1
    (checkStream tbl 200 dom1 ⟨0, 0, stream1Words⟩).isSome &&
    (checkStream tbl 200 dom2 ⟨0, 0, stream2Words⟩).isSome

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private lemma runCheckAll_true : runCheckAll = true := by decide +kernel

private lemma covered_cases : CoveredDom dom1 ∧ CoveredDom dom2 := by
  have h := runCheckAll_true
  unfold runCheckAll at h
  cases hm : mapM_mkTriple (unpackTriples 1381 tripleWords []) with
  | none => simp [hm] at h
  | some ts =>
    simp only [hm, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨s1, hs1⟩, ⟨s2, hs2⟩⟩ := h
    have htbl : (BTree.build 11 ts).1.All TripleOk :=
      (BTree.build_ok TripleOk 11 ts (mapM_mkTriple_ok _ ts hm)).1
    exact ⟨checkStream_ok _ htbl _ _ _ _ hs1, checkStream_ok _ htbl _ _ _ _ hs2⟩

private lemma initDom_agrees (w : ℕ → F) : AgreesDom w initDom := by
  have hbits : ∀ k < 195, initDom.testBit k = true := by decide +kernel
  intro i hi
  have := (w (primeOf i)).val_lt
  exact hbits _ (by omega)

private theorem finish (w : ℕ → F) : Wins w := by
  obtain ⟨hc1, hc2⟩ := covered_cases
  have hp0 : primeOf 0 = 2 := by decide
  have hp1 : primeOf 1 = 3 := by decide
  have negWin : ∀ v : ℕ → F, (∀ p, v p = -w p) → Wins v → Wins w := by
    intro v hv ⟨n, hn, h0, h1, h2⟩
    have negsum (ps : List ℕ) : (ps.map v).sum = -(ps.map w).sum := by
      induction ps with
      | nil => simp
      | cons p ps ih => simp [ih, hv, add_comm]
    exact ⟨n, hn, by simpa only [negsum, neg_eq_zero] using h0,
      by simpa only [negsum, neg_eq_zero] using h1,
      by simpa only [negsum, neg_eq_zero] using h2⟩
  have hlt2 : (w 2).val < 3 := (w 2).val_lt
  interval_cases h2 : (w 2).val
  · have hlt3 : (w 3).val < 3 := (w 3).val_lt
    interval_cases h3 : (w 3).val
    · refine ⟨1, by decide, ?_, ?_, ?_⟩
      · simp
      · have hw2 : w 2 = 0 := by rw [← ZMod.natCast_zmod_val (w 2), h2]; rfl
        rw [Nat.primeFactorsList_prime Nat.prime_two]; simp [hw2]
      · have hw3 : w 3 = 0 := by rw [← ZMod.natCast_zmod_val (w 3), h3]; rfl
        rw [Nat.primeFactorsList_prime Nat.prime_three]; simp [hw3]
    · exact hc1 w (assign_agrees (assign_agrees (initDom_agrees w) (by rwa [hp0]))
        (by rwa [hp1]))
    · let v : ℕ → F := fun p => -w p
      have hv2 : (v 2).val = 0 := by
        have hw2 : w 2 = 0 := by rw [← ZMod.natCast_zmod_val (w 2), h2]; rfl
        change (-w 2).val = 0; rw [hw2]; decide
      have hv3 : (v 3).val = 1 := by
        have hw3 : w 3 = 2 := by rw [← ZMod.natCast_zmod_val (w 3), h3]; rfl
        change (-w 3).val = 1; rw [hw3]; decide
      exact negWin v (fun _ => rfl) (hc1 v (assign_agrees (assign_agrees (initDom_agrees v)
        (by rwa [hp0])) (by rwa [hp1])))
  · exact hc2 w (assign_agrees (initDom_agrees w) (by rwa [hp0]))
  · let v : ℕ → F := fun p => -w p
    have hv2 : (v 2).val = 1 := by
      have hw2 : w 2 = 2 := by rw [← ZMod.natCast_zmod_val (w 2), h2]; rfl
      change (-w 2).val = 1; rw [hw2]; decide
    exact negWin v (fun _ => rfl) (hc2 v (assign_agrees (initDom_agrees v) (by rwa [hp0])))

end OMA.P_Erdos436_parts_ii_R3_H1.CubicTriples


theorem OMA.P_Erdos436_parts_ii_R3_H1.CubicTriples.searchBound : OMA.P_Erdos436_parts_ii_R3_H1.H1_upper :=
  OMA.P_Erdos436_parts_ii_R3_H1.CubicTriples.finish

theorem OMA.solution : OMA.R_Erdos436_erdos_436_parts_ii_R3.H1 := by
  have hev : ∀ᶠ p in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}, Erdos436.r 3 3 p ≤ (23532 : ℕ∞) := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_gt_atTop 23534] with p hbig hp
    exact OMA.P_Erdos436_parts_ii_R3_H1.upper OMA.P_Erdos436_parts_ii_R3_H1.CubicTriples.searchBound hp hbig
  have hle : Erdos436.runLimsup 3 3 ≤ (23532 : ℕ∞) := by
    unfold Erdos436.runLimsup
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top 23532)
