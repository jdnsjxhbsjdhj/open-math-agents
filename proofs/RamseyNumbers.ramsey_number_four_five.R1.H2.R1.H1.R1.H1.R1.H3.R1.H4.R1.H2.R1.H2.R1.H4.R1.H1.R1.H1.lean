import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkAll (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

theorem refute (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat)) (chunks : List Nat)
    (h : checkAll depth bits mask perChunkM1 steps fuel m L C chunks = true) (a : Nat → Bool)
    (hL : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkAll at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h
set_option maxRecDepth 100000 in
private def cert0 : List Nat := [
  0x8de36002478e23500247765d9001f691df77dc0091df67d8008c24791234002478da30002478c21c002478d201002478d5ed001ec86deb91ded8061c5d976001eb91e1b86c007ae477b1ec002477adeb,
  0x7ae477bdf92ccb3001ed7dd76871eb766388c235841f691d07415f8031f9420974cd2e0e1342e48a41c0091e3c8e0005d9df765e502c0d2563700247795e50024777ddf002477c1f0002478421000247,
  0x1e83d1fc00021088f43d00079647799e6002477f1320020280d2f001ec8d2307dd767d9d98d61c8da107c2478dd07919ee914b34b9f8261092d03e10d322dc8e10c007ae478c2102d12f234b4001f6,
  0x919e87ba452cd2e7e098424b40982e50c95001e5765df79a017b2307b61c5d89579c0c8dc97695fc7ba094ea087be064bd05001d97961c7b6017ae305d9e6699050300d79d0825dfc4dc2c4ecbf22c97,
  0x4be0425c118dda75dcf50e43b0b14732086254005da307ade5765ed8709510d2f81097046374e8f40840c4f4c02590622c96001df795e67b2348c2107dd767d9d98d61c8d9ed80637255e7416044bd07,
  0x894f500096260b50d4f40021c7b6304e8b5002477acb526000842308d52e25c00255dc2580010d76255db254007664776895001767b601870434be042541f0893710c005da1c766388053277c9625443,
  0x42000795eb334cd001e57acce338007b63053507002017b63650d060009625cf42d4f50bc0389cc02b805414007d80a024ae2b80010d7602409000435d80a02800765eb300c0001763d6263d4007da47,
  0xc84b8c64e81208a2d50d4c001f64c8092b143001764ea2c4e8004ca478ad3a001df794c63180077c095e12e001df4c8c8320005da1b875090010507c222d5060981e41cce3350824505001ed8c14c,
  0x2f800872014e539001050e82b5300100c2253506079775e0cb0f4fe070122749d001df2749d0000a024fe3f800324cb0a0cb001df32ccb001df4c8c9324005d80c5e0000240a3e5770021c805ed4dd4d,
  0x842304c130002017b409429da001df7940926499001767b1ee69c00415090ac3c274968794d4e4be696186989f23c9d001e57ac0a27c9f0000a7b630445a600176696176940079647859a5001d977cbe,
  0xb55342b76c00275a5088348609676c9f2eddc011344e42f0acc02ec00842354d134001a627c8f77000258b92f8bb0b4bb002472ecbb002477d8b92e400089a58603569c117bc99768f44c08876c00,
  0x324d30e603001e534cd3001786a81526d0d215aa002016a9aa0000a8c23546202001eb7d80a295fc001783dc1526d0d215ee002018e10d4340077d3226c9b000093dcf70001f089447b000805ed51144,
  0x72030000a8c11b46c008054a52800520c9215aa0003c2eddb2581f418260914c079777b09d6a8123f9fc8083d80e040a148324892740080638521480014b330888100077ccc330008054b52c0001008,
  0x2449b000bb76c9607c245301e5ddec0f1ee048117f2022748f26c9b000bb76c960901e5dd7807d06531ec80c3d3f8125e41526d0d2149b001df5e579000bb76c9607c24531ec6a82833088528808091b,
  0x9d0209143480224c90c83132938811490020152538001df328ca002305510d0009d258973382f41c00300bb224ce0021c805382ec00535060990733891274002eddb2581e07d060989b41cce33508,
  0x6a5a90009b2207e5312e5501174dc71a203001eb71dc70017602d54000097214c002018d9465180077df031cc7002018da38515490009d0841d099493500422548434320c484329388110d001eb350d4,
  0x3d90d0c4163dcf6002018da3842d0d000093d8f6001eb0297d41c0027507084fb3381e3ec00274213381d435490c8c751a036a412046043ee063ec0010c0f81800028fb3ec008d638025208100002601,
  0x215a800009806384310c001df4c8092689a001a67f178070f86a0003ecf62d5070bc302ec804e4315f49f7f178070123e0fb000170453c5f400806386a13c0021c8c2354f107000960781d3350705c11,
  0x3d8fb6a0170457d4349a4301680c045e43111108434002f4cb2581e2215680c008c15655800765df2f4bd001a680978070123e1a8000fb3d8b541c2f0c0c02eda83d8006a012045fc6a0006a0172690c,
  0x7ae358c1314cc3e7e4ba4d5f829518244a5000f63ec9b435793257d011a671e024f0123d80080dd04f206054582789c728024f00077c092709c001df2789e00201741d00017603603000320a14d5e400,
  0x8618918b94d1dc2e4000bc3d4190d001768d2453ec003ecf643518421350bcf6002308d5534d4000942725cb50bd18000f63ed7d294ba0950d0000a8c1ad2e800028a5294008d93291e38841f75d9f6,
  0x4d0804d4000240a6c534000960741e328c901118000090297f32400255dd25400520c9460c8214c8002018e147460003d8fb434b9535182581e2e4004354d4189607440510c65dcfe7b8124600069433,
  0x39ce7002108c15e42800025d1034005d8097b60102c0d4280b000b94d54a460960741e2207e330044f2060710b7f016044f742c00806388d97642d1c02d0b0000a61d3c001184d4854d4002581d07938,
  0x4c8ad2b400029b9470002581d0789502c0d4e134461ca2108f1a051429de1e85b39ce70000a61518000960741e2549b4610b02c0d4e1a94d084048117f00433002728681450a7787a16ce742c00765df,
  0x32554048110214380a2e23d4b4e07e74c681441c37e2f16c6c39c18002018da385b4e7002477acdf37c00842308d55d070002e50b32c960741e26c0239c885294b2011c6a206070112b4f706018001f6,
  0x7b4cf538903dc00765e52fcf60021c7b53b37c005d8b9848b9001df91e112e4003d8b90614d2ecbd329392f88a060000c437524ca000b93d896074c85e43806018000b92581d3213a0789b0614c4b8ca,
  0x26388da102fd3b4e090541d4218521e079721281b45458138001e5028098e236840d172c86148781e5d14a06d151604e0007d9d9028c16143d015824d400871404b800028092047d6c50b001f079636,
  0x30c2052000029d9614c430c0530c007940a024a228800764c351c00764c4510000602c3ecb926cdf3d9440824684ca54ea2d2690c21ca5000f637cf70d90b5dd2e5e203749354e1440021c765e57b40a,
  0x765f63096d001d93155e0009b5048c4b95d0001826c80229472315054cf51f40b4894089c205040002a1c6dd41500815000002a3502522488008714154c00872354f9500001826d4451c05004a280e18,
  0x26388da105fdcb218521e079745281b454581a90000a026388da106c5d4218521e079721281b454581a800235871f67653f3088c61c005520302c99219850001826d534b8811f40b4894089c205f400,
  0x311353100061c300b9ad6b4000240a7661c6b542230c56e4806c5a8219c95fc056b400871d910dad5088c31482749b56a410015846d88e6e4007644342dd26a1a9240c50100660c10611b6239ad0000a,
  0x508822b1d16cc106e5d873c8e2b000870561ddc46e4005da367b4094c9f610e1c5088c0307e219c86001a4501b2b00f760561ddc42b0008723002a367b40942d42230806c51144c860598044400765ad,
  0x7c1e5026388d4433148c031d16c81a2841b4800f659d873c8e06c00158761dd27658005fc05241965fc00029d9025b16a07e21996719c8159960000a764095fda921803005967459b1597f0021c02443,
  0x10c7e219c83697e6583003dd82b0000297610dd90254030cc461dad3f0300b80c038ac4457f3141b018866041b001767640910cc33100c61c300b9112b17f3140606c7e219c860596041d8310005d9d9,
  0x610c4001f03657e000435d9ed8d4090380c068194592320925000098e1254440010c0e314008d95831000028fc2b000500c306c312b01b000438e0098d4ac745596c1960c00f73dd8238ac001f602532,
  0x20985310802f02006c362b0c56d4194941a218af2f0007d8092bcaf000bc86213008992f00091cbc2f0000602c69548614fb3102091a18698c4000180b1a55209b06c362b0c43147e239114957e81805,
  0x280000263548d230007e1f48650812045438191a6e81a508008c11a468002649a5e2066d94200213861367687e4d800841364d800871423ec00872354fcc4000180b0b926da55215d5796d3d42e0c17d,
  0x29400872304f4a0000182e49b0b0a5694bc520c43ecf50b8305f5854d82006c362b0c5509252801b000a0438a00010e7690c0550e000098050e438000481180a047f123204156d4a0244a0001e57aca0,
  0x150295872d000765f6304a50001806d072802d294fb2d07d06c000601b41c2d3d57d2d5a55202e2d020280fb43881044ba2d0000601b41c2d3d57d2d5a55202e2d020280c02008a2e95e05c110049a,
  0x25764dc1f0802c4ecbf3dc360dcf903135311870f538725d222c0c002358700a4f9b70f4816d0c4000b90bc3d104df3d8873dc2084cba26a3f2f0c1001762f23e2f0008e2478f4bc002108da384c4ba,
  0x230152709e0089e000098e23548101064fb001f04c8d73e4008da3855cc4000b5030370e0ba2fc00100332d40c0e0ba0cc00060b926c1b2d02f0f4c12d40b032132e90c8fcbc06c00805ed871e57640a,
  0xc00e0380010c0a026367c1403f1253ec0f038c343996481bd35c83639b656002365842240e002018e2364c9f05141f55cd7234d70000a1ec576899f49c7948000761cf2390e0000a3fcff00206439da,
  0x2d507300a03d42d0c0855f49a1fa0605cd705c008c1ae35c0006c1802c332fda50383741cc0280f50b57d5200f4309e0380004811809fc2240f0001b02cbf0c4330609b310f92e8202b0fb278123fc2d,
  0x7f0203fcf50b42e0c17d30c7e21943818d743837658ac310c51c5d77389105c007d809628c40000e06c1826c170b0370e0c43e47e2189926978056063649c3f14105c00805103f0008050f3640003818,
  0x2581e05c1b2fe095509b048ff0b4210f4d9340f73f000795f0340d0001ed8d94f3640010e072fc0010e0506c005d92f05c000609b06c0e05c333055029585038000381b060b926c1755012046132fe02,
  0x42d10244d3378a6348030a0106100f0004304010001e5348d2001eb298a600132378de001ed54910000fc0600e2581706cbf8260a82c118320d5e20e83d0f4400f43c008c1ac440007ad7c43c000600e,
  0x8255403db40498237a0681143218de000180389605c1b2fe09550fc26c1e0750f5dd786080f6d011468a7238de001eb29ca70000e2581e0750f5dd783f01805c1b2fe095509b048ff0b82d045fc8080f,
  0x780110015480c9903c0026c180389605c1e0741b2fe0955012046027f0ff0b42e3f10f5dd7803db43780534c9148d191f8104680e0023046519001ed54523000fc26c0e2581e0750f5dd780601706cbf,
  0x44800871ed8c16543c0079409620fc001df794ed3b400794f23c80008c2134cde001e50257a34c005d9f77e0a3001a626c91284007b6304489b001e5024a306000795f02841200176045e10440077e47,
  0x2c0002bc9c28d23044b878c1d7e8c241d27000365243830896074c2000bb2f4c2308008d61c7d9d94fcc2228c2001327da478ee3f2e0b80017648e3a48c008d6478e523001320258b46400842368e160,
  0x1540003c7b18c763c8ed530fc131e41601c43dfb15512465f51acbc055d27252701808229182c0a948d2f2e1f409cf911000080271113909c005d92f7c92f001f091df14bc007c00a2a4a9001f6028b0,
  0x7531301e9011ea4d8f23b45d4dc000240a63136000967a1314d40003cb549d4d0d9e22e8114e89a8b5310000c2d52700176799e748c001d0702e0f3001f64c8f32e0001805f138552a400842358e162,
  0x1119f2a5ca530f368c3b3f1234d5371b81d0553141d010b4312f86e0014c4d41d301374e0781b9363c4051b8003ccf11805f2e0f1001e57c0f13c4000258d4e00053135074c001937148044d9370014c,
  0x138670713b00049108463693a001f64c8da368000380f74dca43a06041432c4a30508d4449b3c47e69c7d2cdc6528f30802c45da31e49b0000a6891700230554f3001ed45cf100132024b12c4000380f,
  0x292e1e240d2745c321cd2d4b4007882040c000a54d0c107308b80000e03c9b4e9a31d4791bd3b5313645cc42e02928c1419d034f5a72cc202ecbd22467002308d5734f4000290340c001d46f3f0b8,
  0x4fc1e42cc93cc05238d5504007acd535400280c022d3f0002c0e4c84f8000ed35074a03008b4f400871ed5992d000751406d26ce1002477c0e126c000380f26d3a68c6767d78264114b4d30c03236867,
  0x380f5044467d422a542001e562542000771b941001e5290a4001781106e10d3d0000e48d7803dca74c6767c561dca93852d68d3a4f53e4fd4110c43000438cc43000435d9428c8430021c91e3150800,
  0x24c9300028118f625000038d35e0c603cda0b8dd01c94619824414f22c8b002385714f00132374dd000300c8da524008423057d48002477ace0514004f4a2509420000e048c52900850819068af50800,
  0x29010000e167c761a051514e00000e5e125048df000240e8f40e80008c470fcb62d80091df02d8b600096074dd001e55ec940013a19d4c1a051515485248b0a09437c9322c008c2107ae471a05157ce0,
  0x4595290a1590d550a400805ed5b155001ed8044c13d6c54800038a44588d45800025ed45916002108d6384cd330017654641544007b64790151000731711053c00806385bd100000e81810811110508d,
  0x1ec5767ce818461001d9794e83a000025bc458007ac0a2a0a8001f0028ab2ac000240a6ec74002388d4701d175120000380d02c480a449734f653d510c03241d874cc360ccca3f4fb2e4203149e85117,
  0x560002ad36009570000e034102ac497344853d572ac000299255c00038102ad25314a80580d438487343b260241853315c713a151180ab002358e17554400025bd4cc000380d121cd11c0b2088d45995,
  0x41cc00b55c47cae04d9515c5d574d70021c805c257400038890112247c130599564c7c47c008d80a47d1f002016ad5c0000e034100a50e121cd11c3b1d1575608e3cd302241d30157000983541d224a0,
  0x208832a1a72cc270311a225b60c828118f609c004d11c1241d0c8f6468004f00c0c80c0013c334280300c000a84691b224a80000a7b409455150000e55c0d0402943848734470ec02238073cd3035c1d,
  0x1243b54898075070b4c77d1f511c9b12027002477c0e211c007c0aa0a4000381002c0d0a50e121cd0ec4755cd72ac98355580102407522455075e02d3e02704c15185934cc7c09c0043204404a304d11,
  0x91dfd20c004fc960781d42d0503cc924061421345247e3cc820000a6dc610000e048c5290990440f4e88b251cd618dd2e0304ec0740d503fc27234193c5d21f43a0000e2d83a02cdf380270a5867292f,
  0x741e03cd4099462b02d824c53f8112c41920ca8000838180f530a819da1144e11d46d2a89320c0084236584aa000761599f1b45044860800a87fde4321e32a000795d977ce52a0005d8837f88300132,
  0x8c1712e0000258e2d8007b6305c8ac00236478ab0000f414960781d3254c014a81f9d31d8681b4ab2a0007ad982ac00144e11d46d2a8931b400354960754c03ca801dca1d868145482a0002581706cbf,
  0x6846d1e5362e00003905758a8280c0014a22b978050fa2b07e760441b8432b000038a22b8145e00f74cab110166849c1b48a4d9c01e0ac0009c2bc1319da11b5381e86a188782b0b64d8b82449c001ed,
  0x1d476159d310d2d2b0a94959f350007b636450ac000671a06d4ac75001052e005300960754c1dc751a52b074000380f414ac2e005300962a01d6e14c1f8771a4d42a0008c1c535000288ae5e01450467,
  0x41c302e00419cbe0c4824ed2b4a8582a00003d78406060549c2080053c741b800209052a01d3514c1b867548dd2d507301a53d405288ae862198a21a8a8ed07058074001b9783f06017d511b8000380f,
  0x530dd41c2d03cd4288ae4d9185e123051a11e0524dcd73500091ce435c001d54c374c0280b503c8901061558be1f831454823500053024374b541c30300a003cb82246e2a0200b5405587e2a000300b5,
  0x19c752094c25df94d4f528d238a4c43f22a13c1d0000e074671d4a8531cd374a041cc03d4d4114e4010823f06213cd720800288ae4d978208148a08a68478148e28a8e4002108d563388000381d73475,
  0x4800038a2048c5060a169c08058af28cb3379420681a0000e28812314a40203a0641a2bc1a0000e0e81d28812314a40200f13c3b374947355e4ec31685018183a0000e03d3e531863800713c0007542,
  0x4400029d41d40028812068c506008284162bc1969ca32ccde2641103cd30e9490883120d0113c00025800e800038ac06890068007b6360291306800038a2048c506008285a7058af28cb306824088d3,
  0x1d8681446d7784413c00765eb3a444001ed8d94e06800794d106000045234d423048000380f264a2044120141a31418020a169c162bca32ccde065c94ec4f37424300bd0ed03759a3240441d4931e138,
  0xe0494c0457803c1708425319270609506c08010bf34a090a82e098fe0681404c8f2c41513dca74d1743883158773dd2d700a91f19006000158773a06017c552084d190e720c00872308d56720800,
  0x7047a1a8620a82a001e57acef0a8000453d19d781b468145c907148514047ecae28c14409a169c8b2ccdd7e9502948e094000452303c12060967a033318b52d1090b0f50f4c1878d934227489fc24018,
  0x696194f4675e00f0182a0c01d0ec363f4c52d8b116e063b5a113a1a0180003806045230954c4d4dd4f4675e00f41cc25403b0d820230fd3fcc50502a2d87e1e9160a80003c8c0182a481962d82a00067,
  0x115e00f060250194c054dd26943465014c4130c8312c41d0203b4d8b81c8544a0060001148d7803d3d0954c375354c406608a5010302b9364601d05020684ca1e1a4018000381148c255313537531,
  0x5e00f37535060124c4154f49a50d01050130c83173cb1074be01c3b080c301c00045234d4230913d19cdd4c5782bc1427030540a506068145485148e060004e0623b41813018000ed16c583c90a23418,
  0x2581e084c9094da0a01203dca74d0e048007d8dc0a8001043d364d00689009400060070181103c332f8b40e8b90bc1549c9a84c1d0000753012045784f44322c6d68418000118181450c120000604523,
  0x942a1001a048760151724083014001d8561dd174b4832a46017c050e85513405001d977ce60e8000601d258210780601cc90942a1001a2554c048681444f1b5de2243204800872305a0320001d01c18,
  0x5259db694350d218018b90ae134c0f47688801800259392f9dc69def41d0d2f4bb228060001148c05018967a1db014000180507c223180600005045234d4240180003c0601d4c0601d2581e084c9,
  0x1d97d8ea048000140e0182276c1e5de035e1ec01c3c07d060987f1f8882accc314080108f2980f73816819d573c1115c712080f002388d8651986a5d011001322c80f00006089db0781f420cd27407,
  0xd0007d9326682b000094002a000051ec571c4120748609400872355a41d001ce75c91060000140e0182276c1e5de0301c3c07d060980f52c8f200843314a00803434293f8c5051d77607b15c710480f,
  0xd4001686c0ac2b001df7c0ee0ac0001406089db0797707d06099ec01c3c7b9aa434fe04c2a0542b0d482048661a01d074000259d074000141d04886048000182276c1e255de1504a0d035000090299c,
  0x50182276c1e5de037b01f060434347e218c82b5798191c0600002a35490430000a8d5af0600001406089db0797707dec01c3c7b9060980f0a1aa434fe04c180941d1686c0ac352200f002018d96e,
  0x5e51c73c881300001406089db0797707d060982a0540f1d5ec01c3c0adce02408730720d44d44864521452204c001df4c9970d4000145d1b02b0d4880ac00014711c05f02483158874b4430000967809,
  0x9480211be09400029cb060000140e0182276c1e5dc1f7b0070f1ee5e00f1d418050131301d5e4394707f221d6331cf1e408010256400f000050182276c1e03c755dc1f7b0070f1ee418260501310c4c,
  0x44001c8110d545134110019475492130000140f0182276c1e5de037b0252c0860084c03206094008d6384844c00005038070e40607d79089db0780f061777b03c7b978050134f003221cd471d852c79,
  0x7b1775e2037b80f060256a81d434fe0501310c2b0241100803220e16fc8563c4f01c0001406089db07d060981e5ddec01c3c7b8256a90d3f81303c18074430add77382a054145e04c1e0116447e215bf,
  0x8fcbc0240001c0903c07000053042d03c112180f0000654d2e1f41100006014073042d51d440040f0000501d0d2f4bb2140900006015502948601c0001807090060000501c3c0182276c1f4182607895,
  0x6014dd2e42d0240f5114700409000060b4f53740702c0f54d2e500810812289c0f000050180e0082e0b4b93740702c27004c00d8fd3152560c8d446062798484c3049c0f000dd01c230fe132e90c,
  0x454803389f2c0168a01905018050001d8e1684180015245a2a0706a0500001406005445340702c31114be4600404c005d81188811001f091e21044000140600544534f90c4452f80f0100f001f03600f,
  0x819f388c145e21905418059528921a4489b0647303c00795f03c019000052f40101cce01016680e11d1521e06e35c160000e1ec7a685933846e058000180e0140702cbd004294bc0f7cc133ee06728bb,
  0x8c709c110d9d32600a1d86804c09001eb664130000e09dd35481389223028ab2040a0000a8d91d0280011c9b12013000050380637409434bd0054d0c1a53d40702dca510290ecc54bc0f0443e04cfb,
  0x3d1768c79024000140e018dd025070d8b40e0ba4255001c3b02cfd494a500827004333ee0629e1f278c22e6147240a54a1588110555451800f000761b40a00005018dd01c0b0254d434302f4bb0040f,
  0x214010501521816001d93b0150021c5a814000090140f0343a0448504c00872015901100009034072581e0d0957784b03c000140e018dd01c0b025072d1502943b0d8330e0023f4c22e82749420005c9,
  0x415000053845e1bc874b41d000090140d01c960783403c12058791792d3a087058000140903c0d01c960783404c5c05818218190510b058008716b06400764eb0600002405034072581e0d0131700f,
  0x60141202dca008165144719015000060141202dca008161584a14c47050000580725895049de128120000505812074141643a04485048000140905812074072581e054860641442c140000506015,
  0x9000024c04f8230021c7b5c3088000140603809058151dc1202c1407464410c52a89b68c19728022581e4d0905f93c07c26818390a820001eb3581f0001c43c5f074001184910818064008d63856418,
  0x20c0c381cf060210643d3640c0000e0180505815140140480b498332d0410bda33d86900444074000180e014140480b72802058151dda30641d1911226d04180014bc2008823085f309015002477c0b7,
  0xd0521343a044850500003005024062581e2547613c681440a04148778320088802d344608904800030761a0515141000005018090581202dca74c02050151401d2581e4d1171343a044012250b37c10,
  0x4c44160150000e025cd02c0f0d0151e45c0e80b0000c01406038761a05104148008886180b02c000243403c151e45c0e816000090140d0d0851e4731701505400806385c015000090140f034072581e,
  0x104224b04005c00795f033c22000060241d4f828354200023856c1d0000c0180e2581706cbf0501c160185500f078163a062388d77a89b7d5180a48f020c54bca47d123069e902000825d0060000300f,
  0x3ce8188d705c040348518c0b514580445e02086060210753e0a01f01000024223342c0dd29060000300501809050960781603ce8188d70340b05c1b2fc15178e2070580615402002218612008f08021,
  0x7593e02c0b0010500403300cb3542d0644602c112180b002358e15a044007d93236c0b002477d8e30200002405030960780d03c140589b3a06301002220085206b160130100003005018090509607816,
  0x8000101001c0001009034040000101c040009600401000090300e0141e0480d03c140d0160100100c870552d758a917878514e20205802c211052c100180688f004000380901496078120580d01087,
  0x3008010253e0040000803014060112b00c000100c1d804000040300a018000200110805000040306800c0002001104020000200c06005440040001c0500c030000200406294080000701402]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1.refute 10 10 1023 63 697 43 0x400000000000000000000000000000001500000029400000000000000000000000154000000550000000040000000100000000400000001000000154000002d4000000f5000000294000000b70000002d4000000b50000000000000000000000000100534f74c00000295000000b54000002d5000000174000002d5000000b54000002d5ff04ff100000000000000000200002000083006370000000000005ff1402c06c25004ff000000000000000000000000000020008240041000f3f11000a0000001ff1000ca28200100000000000000000000000000000111063e6fa0dfc39ffffffff5ef480400c0e000003ffffff60f8000004c0000000000746c20d06000000000000000000001005c0a6d72b6abbefffafd67f7bfeff7f20d1000000000000000000000000000000000ffff0000000000000000000000000ff000000000000fffdfffdfdbbff07fdffff8fbdff000d32830e9437ff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1.cert (by decide +kernel) a hF hC
