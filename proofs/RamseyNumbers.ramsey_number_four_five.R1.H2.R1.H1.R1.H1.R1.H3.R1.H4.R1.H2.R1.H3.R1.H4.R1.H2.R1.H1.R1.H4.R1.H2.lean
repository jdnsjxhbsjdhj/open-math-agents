import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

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
  0x72ce001378a465cb3b9f4f5ca00a35166f389b8028d459bcdc014291c8c0128a14a65200a14ca6400a3466291e1008d07470050a29140050a33190050a51280050a3d1e0050a5b2d,
  0x1232a7a0091c525a2a15a2294008f4662883428ba9200a3466294710898768446806900096c8e65449450a291953d1d14aa9dab006ab4691057089e8023d149190096b69d8026f39,
  0x1ac69800a24ca8514a350e8e08022bd183f1240e9600a14a26544289415450004a63d19a2cb68923a14ca5114a350c180a334a81d4753cf6585695aa1414850822934a468051822,
  0xa3a29f60c05038cf4b55404a43562a3002c5004a63d45a34ca512da250a3314280301466954e01e0e33d1e584f1f4ada8a0a428696aea612486b18400e948da58025b44a12b96049,
  0x2737cc200a148e88c2a2d19527693c964cc50048e8524610028b288a50e471e8cd1c140c074e0cc0f9e9418a4229bc210d127528368d379b806086106c011e8cd165b449950a5114,
  0x19a82563195214f204808023d428fbec011996c528661a3a35142b1ca103748a4bb808d1004b68d198f4524743a2cc83747738261c8a0080d1826110910686650b0168108314c061,
  0x30d1d1a8a15a0c172090c89a12c552ad78522229da000994b6294694d1650d10d9868e8d450e5a0e708280750195b2e54193d340012d9951a53458cc52872830d1d1a8a158e5081b,
  0x30a3456391d211a2a0683ae492c80cae547038810330a2810960fe2906c0132945125b23a12a9571f2929cb4446ec900132a24a284aa5597a3e008a3ee8b469947a3328a24b64742,
  0x494ae54783d1e420160c81196ef189e001328c8d066931a002892d91d0940a72d96888dd2d002651921950a4be500025b4297184012d8a51a5345a1ca23d23a250a6519a3a28370e,
  0x1868d4491d0a6514a2cb54f31984bc18cb0401cf8640b024fc64003ee8b2d91d0a51448cc523d4653c8016a82b115792224485074a1621d3a051243596008cd1a53459950e500b,
  0xa151d1a8a1586c683a1c96a58a73c15434e124868011e8a48d6c1a1e86801238f3cde8f20d068011930c528d4491d0a8b4396a9e6347454c25e8d158e5083a0d82c18c73f9e0c878,
  0x4ca853368002331491d1a87288f20d0c217626860cb0051687198a47a8c0c05c1c7f0f1089906c7119f0014396b0a8b1e8a48e8c0c059d0fb2504c990c2211b1cf0008a5125b23,
  0x3ee5b4230d12291e685168d288ccca4e7897cc262ad3e024a5360ac80180b16c8644c31facc844768b242880894d06d35488d80146a1d284220833647ed10050e511e7bb0c9ec3,
  0xdd1d148d158e474842d068a0b0020d834001b1e06c008f48e8728391c0dc173c001f661994b68545a35123d192849e400c3c4be613156ab8f8096588847211b01a1d222114d7a36,
  0x1ca9e63309799518053c1fc181a005125b42a34a23d23a2c514e551308848354d015703d860341c0932994012da3516281a0dd1d144f1b0151824860341c09328e4012d8cc528942,
  0x98cc25e643e9fce8090385e0ea81f959ea170051a3d14a1d1436781c898442473328125a004b6294494508341ba3a29180546aac563a2d0e40123a15128c618a50e5b450dd1d141a,
  0x574c6612f3d9f82c39004b68923a129d525b2e125c01b0051c341a0051a8b14a14a2654496a28361a5516818178739c6c53048e618240d0028c6196d16294491d0a87280629e76a9,
  0x328024714a3b94c6c80918c01468f4528745120884ce665024c80096d12851e162740c070d940b4ae58c24925a005128cc2a2c8e280b939424c3992824c65a0050a894630d16652d,
  0x31826187f5013ca6aa689fc012d91c7a3328a15128cd0a2cc94ea83e170acbc551226cd29a85268803f8025b4491d0a8c65a2c7a6519539163aa88e0223667349ac2c7c00466851a,
  0x464d0d73504011442418435981c3ac964d27539f090555e234011e99464ce690b23001468cc8e3d1496d0e8b44994a2841aa3898442441a19394a43814b4a2192901064058319c15,
  0xa5084408a672202a9c8d84c291c88c740ac50380d04759a4966b265149c48a786920aabc098028923a14651a0254bc4849c003426543615168d4496c8e851e8cca27009108819c69,
  0x22250821163b41ecc18430a84f29aa9a2570048e8b1e8a4ca5142a25290e05059fe1a86a38318e090d430b45f2baaa6cd13004c2600a1c50cad0615166546a24b647428f466500b,
  0x86d1c18c70492098a757168105f0030a8b2d8cc524746a1d126528a115d112793494180b63a10ea2107b39981418236193627aa8b400a2c8e3314a350e893294508180b639407208,
  0x4e0025b2899512853732d1554ae2b2bcaac603ac4928a04ce5ca8d8da280132a247a3314a32fe3b1c41a10448d0047a64f879bd82c8a004a23d195e2f47a6000516474496d08167f,
  0x8a4303c2421908a0b00b3e07e8c7b8280ad142058012d9450a33449950e3ca0282c15caa2a93d80428ea280a9c7c3d8e4160b0026e65a2c66291ea30341c099cb96371c418884705,
  0x51647149447a893296d0a940ba3830fec704a190e058684c605f7d182007c2a8f55a16098028d438a47a33450b4303c251210c843f7b820085a4219da20a0b0028d44a150e8b19,
  0x63826401a1084d970f90c882d1d2311e391b461ac0cc457aa0a6d109801f745a34a2893296d081747061fd8e099004e43220b1f1404282b4554ad2a84c00160b0023d148c9816616,
  0x18a444a007dc663d1496d198545a1c8e8932a102e8e0c3fb1c127d0a84d072090c882c1a93a806c4261a208e34933664a3f3babc0e25003ee874632d16331e99512474205d1c187f,
  0x631c121341a104a05025250a911c0c51057168e42f242c165c813003ee3d4330d168d44a148e5b1494466641341c8243220b02e8e0c3fb1c121a3ecbc4aa79891660a8440191749,
  0x3dcd859349aa980a0443a39562d2eb85c4310b80289428ccca2923a31868b288f4b54f310999cf07f42014094942a446288854c0252f389f83017005163d288ccca4714969fe8e0b,
  0x128d0014632d1689329450a87198a46e391d05084404f29aaa0c511fad44a008cc8e872d685168d328f4528928a104cce0a3c1fc35475385c434a3e05890495481d50732b05154ce,
  0x4201408b009800cb1e96b428b438ccca89460ba8026678d828f07fa3886391d1a01010730a1ee68ce1b0b17ca69b4d46800a24ca51422993d54d11b0028865a2d1a331b8e474a0c0,
  0x68680547939424d253b0402215351d59c06160955cb1821701c00a2d1a331e8a04e8e0d070258e2241d28c687008340145a39fc260d070258e13004662944a104cf07f0b9414034,
  0xa284c3402a38984464418329487008394ea90dcecb82c552a19c55030551a178d83801288c9b0d06d0e85c01148f519854599466474396d12842241d290e1300990180b31a184826,
  0x343c48ac2b2bd645d1280289422d97164240051284b15816c3a0091d12851494466640e4204c021a012a6771f2d970aab2035250a91720e03600a34663d1496cca514491d0a8665,
  0x55ac25804032c87cb77ec88772148c82567095094013296c8e8744a1466280e4204c021a12ab54e52282c0080687ac87e477c89401198a50e5132a25081c840980434020d9403a04,
  0x552d87a5586a34171b6a4e0cc0f120023314944ca89420704c3402420044a1b280740c24561595eb22906c012d91d0a29448ccc9f746a1ca23d29a28941c8409805061a56a9ca450,
  0x1282cec6a0809400c2a2c528d199448e3d2da250a7024938391326929401a130d008cc0f378195cb12d97092366a094012da24ca8514919968b1e8cca01c0d0986804a754cecb849,
  0x615168d238a4b68932945084927072264d252804c3402a3b1cec1008ba8ea32033f15cb120155543400452333260afd6840130018514a35128b23994644927072264d25098680538,
  0x98680547448924e50934944b1b8e4744c3405988dc36041bc280f08b39982c188c14cca17c4c72ad2f101b4250047a33282a9217839004b63314a24ca5142572c56a55202a86c00,
  0xe3543800a1ca28932a109826010d0100d0f182a95e5618002283f2ebf46000994b64744a1452861300ab54e52282c1fa041fc3c4c00611968d458a48e3d43a24ca5b42a50841c0d,
  0xa306c380a0619a700fa50841c1a030c0de89124964f26070028d14a250a65238f50e8a0e09868054710d284a0143898608e17074a0a99dc7cb65c24c2cab1172064583879339980b,
  0x7835084416c8340119945163d14a248e85320706e948e438b8380a0619a700f09868041d282a6765b2e126171169864320012898014291cb688ae539404a008cca23d238a30a8b44,
  0x78026f390783c01379e4e81e0007512300e000341c0e004de8c0ea2ce62f160700229428a838014594512851e8cd1c341301034374a0e02819383303c1c260c80448505896cb849,
  0xab3d9a331aba43a00a34c82719112505c2f4ba54061c000040a0009d0c340900815d8010003e8c65a2cfa391b0d8001b460f8680019a2824120006cde7219000368c1e098001a0f,
  0x940368a130486a87328c894a0b58e9108a425806c0a1c4823d954c0189c18e06f93c3a1e668542e126b86220374a2587805004646a3a4b078000da286426090d50e460b139d82011,
  0x74662932a15128c1994d1650055b09490b800925529047b28040b0605c89085a9289aaa6c4b2561095358f412080023d23a25081d1402ad84a485c00560bb2685c000e8a512851e,
  0x98156c2524aa4200276048200096c8e8932a147a332853a41262e17a5410a82e1588aaa5e37894120047a47460746629450808c0ab61285c89085a8289b0e08002471e0d0242743,
  0xa34ca89198a08440693d82a36148343a38801f81a3ab5038023d4607d141d198a4ca514491d084a055b1255210104f8360a8ead4944d55438ac07540140144a103a3d14918243543,
  0x685165a09993b2180803a4dd01227aaa6d359a1ed0014038000a1aa183a331491d0a8809685168c13994b5d80802430371d0b2d0724c56a9e6c5303cd26aa5510b00e00969968b43,
  0x60028d1e94069429a1184800050383a3d14a24b6474253ad892a90112170040603001458f4a286793803018000d50c0b32a24a284048780554ab2e840001aa181632139450a8946,
  0x3a2807a25081a13944ca331e0286a5b23282b5724b0101958ff278a052dc488dc62944c8105a9f080025b1e0745247420281e8929a2d194eb62412570a902008212c064aa5612,
  0x80d74060b0a052948908822ca4cb141612004a2320d0ca4a262708c482c000746628050986a471e2804072b400810245429371b632172602000074525005a250976ab031596412,
  0x48a506e120003a5b14038143409a1d12840d944ca321328040861256ae49602032b09f0323ac82c011424528371ab8c20000383a280506cca33460c8681213a1c8e3d45241248a12,
  0x99040a650213709c128102a4536292ae5816144d4642e7fcd194980102c08810900253328c8143523a1ca23d467dd15232b1b8c6549402260e12190058000706ca265190080dfe28,
  0xd47a8cc2a2d0e5b236502d3126929d0ec15090002728a24b6853207466281a91c780a500814c84dc092a95afe2a8c85cb44c01020009450a880da3465a00909d0c35238f01e8a05,
  0x80c2c2814a4528221ab2824cd058202a764cc964c10005100e0e8a4a2320d09824354302c8e3cc2a2d1820b321adc060193a5924221a89d94126682c10153b2664b260b0001213,
  0x85001e000806c1f3f07800200f9f06c0017a248830000b47a2919072cc2e000b5123a16000403616000302010005101d140383651328c84c121aa1816471e615168d27082cc86b7,
  0x3814141ca1832501a91834211e7701804124d2600227152780200065124e0c000428c200e0003745050280018a282c160007d0c26090d32830000c5181efba2c868320078001e1b,
  0xa3072652d158a99a990a850528289cd00535518080005a24d80a000285c960600016852d995115a05000142c390280009148c8581cb4028000205040040001028100800078040200,
  0x2800071e9183c029901800200d09824354301018302c14b36261501800040701808000202808000d8f4a01e014f26c4e050004026090d50c1f238f060360d058100206685140e05,
  0x280a460105810ea010000832110100006020202c0cc5010000b45614940a0001d181926]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2.refute 9 9 511 63 215 55 0xe30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053dd2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295000000a5400000295000000a5400000295000000a5400000295ff9e00000000000000004d00000008000000000080144e30000310100ac100004516000400823000000000000000000000000000000000000000000008884c1d0c00000404644c000000074242080600000404049f36dffffab31fffffff000ff7f7ffb2c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043dfefffef3e0000cf6bc70e95ff00015ac30e94f5ff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2.cert (by decide +kernel) a hF hC
