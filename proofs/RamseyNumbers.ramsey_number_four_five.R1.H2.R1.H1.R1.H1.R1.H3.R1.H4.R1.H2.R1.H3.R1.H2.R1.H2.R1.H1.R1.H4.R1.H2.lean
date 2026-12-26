import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2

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
  0x5e57b15dff000bb7ec11044007e5fa03c10144595e459001fc2f00300c007f0bc00802000017e5fa0400f2ecbb001fc2f0010040003df97e810048bc2f0007edf804812001fb7e010040007edf803c0f,
  0x107280d74000033d8f502e03000bc004bb0480200c107e5fd7f80d020597fc52134f03e8f86160002c5704d1a804fb1cd954a42a80800048101585a46a010001103dfa0340b2fa00000107e41103dfa,
  0x7cc4409c2610cc33741702d0a3784530c007e0127f5fe0080100c1a0752d448644c0271142a378d336c0b0c8dd810002f1f800c1103dfa049fd7f81d0340849825098db5d16e4c0170811c3692d1b477,
  0x68a0430d2481530150661b4775f5223ec040280b2fcdc3501c060320957330c007f80200dfc7ec121102709843375a102cd83799e1159f42a05001f87edfd7f9fc0441200803811f7069f6074647d130,
  0x2c300a4be4241302400009f9098383397d000bc004117f5fe7e4bb0481000803020ca6540d14c54669300c8cd8000b04d081142c124de5d0007e0127f5fe041f9008032f01103dfa0041a0740d02174,
  0x1257a024db13c5e0c92f144007e9fd7f812041fb004037f0ee38851138ef4b42407c234a1c4024684ac2841d050b1c334dc2024007f5fe049f87e40100c1103dfa040bb4b5246341d2f409034dd34cdb,
  0x4810020ca3360004d094203030c007e00f7e810004127f5fe008032f1f9034080741a30d6c5c0ca05d74470514c06d1cc773ec0a02cdc33432144002f01203dfa00dfd7f91c498080d97d4b51201030,
  0x2f01003dfa005f900dfd7f1fe7ec1104851034085b0ca5d0c3084328112d330db6d5b1125b46c9111440003dfa2f001041fd7f9f900d3065458020ca5b0210c92d330dc1c804030f6810002f0017e4bb,
  0x480200cbc0440f7e8011440d5d0084c064150664b4eb5f9b3011b16c9191b4773ec0a02cbf370d40601c0c8255cd73000bc0440f7e9fd7f803021260942636d6e371300812d368721c404030f65d000,
  0x1886b47205000037f5fe6152916204000107e41103dfa5b16e0a573000bc7f5fe004bb008037f0127ec0d020515d1a25cc270982a684d336c323760002c13378d81159e42d9f144007f5f97f9fc7ec10,
  0x7eda00cd871d4731320344d9e67e02001ff134c30017307c6e000bc005f92ec120400200dfd7f80d02202145730902334cdb374310a60002d955c0c304c1905d080b0de116048152f4b92c1b85100012,
  0x440200dfb7f0d50c82d6bd0e379ad6b20800012045fd7f80100dfb7f12f0e4344450c4a830121c434dc370a07001fb7f1fd7f92d4c1f47cd7d49a06001fd7f8541605549a02808007f8030080f049fc,
  0x7e0100440f7e8bc008030501506d092fc27028de8280000c027f5fe0cc3661d2d13a090000f7e9f9040127f9fd1440d1b930498330d0260d97d5b12d818047d40941c5d1703a81d2c821b002400005fe,
  0x3c127edfc00c0d30c511ba024c00968853184626697b825a18283c1181e5b0ff09d9f678d93600b8080003dfa00403009fd7f8112ec120417b668d561c310c84e829231a12c4802c09c134220a000bb,
  0x119f5d41506d1d2fc6a028fb338000400f7e9fd7f8027e4510346e49833825305b0204b4ce1c80480cce0000f7e9fd040127f9fb009f97f02a10c495b12d41c1e735cc339cb824007f4117f8107e9f9,
  0x112edfd7f812040320b5114384904d3046855828002ec140551b80800048104691b1791b001fd7f9fc7ecbb7e0120440f7e8bc00803034c31446e80a094c05416055499a0338255b8204b47280d9e,
  0x7e5fd7f81204403034c31446e8253033979130e86541e0812d190721c45c498340952f809115d43a011393da0a1c800008017e41103dfa7f5fe2ec120405a6c208828d632c0b038262f93004c5546a0a,
  0x1dcfb61c0a0f01e0ccbf3fc18310007f5f97f9fc03dfa7ec10048112f00200cce5e44c5f995034c31446e022094c0725b825498644b4eb6cc046c56d6c816061193106d1dc0a3ec72000020041003dfa,
  0x3c127f5fe7edfc0040313c4e61c3c07847408ff4bd9f0c59e34575000107e5fd7f8030097e1b8c44e4641c52661c33310007f4027e410049fe7f1fb4b4eb465b36c5b24e40000c022f0117e80f0486d,
  0x41f9004037f5fe655304b53909c261785a3452c0b8ff0000f0483c078333fcce0001003dfa7f5fe009f900c510346e30cce65579130723113002427099a2189a15d52d3ac44010d93600b1c80000811,
  0x1440d1b8e9010ff142023a9198000c178133e51b19417658340992e3fc0003dfa005f97f5fe04012008035f0e75e5955f816338ff0a93016452808fa4640b168fb3fc0000c023fd8782cff0005982c00,
  0xc5915cf882c002f00f7e8017e4bb048107f5fe1c8510346e021955e4e75f0ff13c5c3aa0004c1946d1a05c5a6592c4b8273fc00048340f50a6580003dfa004bc7e410048bb7f5fe020725f0e75e595,
  0xdff3fc721440d1b80813c524b60911036024533e4f70100c3660e000037f1fd044127edfe14c633e0f7164767712d48ddd77a0d0001103dfa3fc510346e5edff14e09025ff000510346e8240983000,
  0x4923464573fc002f1fd7f811004031c8510346e020ff82d308260c7fc538359a3e0090c44e0d0f734404024002f1fd7f803839ff3fc721440d1b8084bc401112c1592d8244e024f814c09000bc7f5fe,
  0x8092f085118283a4b1ff000bc008107e5fd7f81103dfa020725f195024510346e190663a57e010167fcc44b4205b96d094c40001003dfa005f9008031986439d79164523aa0202cff3ec6d7fc0004410,
  0x3ea038000b678133ed9f1cd1d024002f00f7e8017e4bb0481000803024721440d0217939cc47fc59148ea8000b04e01468fb1ccc4000100040f7e9f9044127f5fe39d951b9260cc340956e6685f180ea,
  0x4b02d31000004037f5fe1c8f0160704c12d0d872001fd044127f1fb7f85f1705e3dd2d48ddc775de1c8002f008144002f1fd005fe7f0bb008037ec120200d1446e1c8093120b15058155263c0f868060,
  0x8110240867126064be028f83cd8918037668f8000751d0f93e0002f1fd7f8020041103dfa024081b9260cd89358723dc501d17b1c8007f5fe498340cd2f3102f6c055819307d609820f7001fd7f92f,
  0x671740656c328be084320b40a438bf06c7200173091ff000012f01103dfa2ec120400200c72021973e1730902334cdb616040a4587fc0a2f8134202c114de3e000004f93c4607fc007f5fe03dfa2f001,
  0x259c1c806021974a8192fd6c098254c100160553e0f502a00000010b44035cf8000017f4027f9fc045fb0882135928384320b5cd72d0e730bf001fd7f810005f92f01103dfa7e0090207265cf84a9ff,
  0x4b12517c5c1782648d0306e0600002004112edf87f5fe0401203c72018093bd9c4981d800330d0d63dc5f1705e4b5230d82f0541b4c10964904160550943a0813a80000041fa7e5fd7f81103c032f126,
  0x70a0c000bb0441305520828002f01003dfa7e40100dfd7f872018093bc08802064a8246516c0acd36142f1392880000041fa7e40200dfc7edfd7f8120440f7e03b0f81f5b0290ad00409f20f0de7c1f1,
  0x47920634196717f81817329090b98d00011049f87f5fe03c107e9f92f00100d2d8302407c231685b48d246345f0752f2f430020d3634007f412041fe7ec0100dfc4b52b07c230a12841d057102c70cd3,
  0x634007f5fe00c1103dfc7ec5b1805d4adae83859148f5451ac6b60f000bc03dfa7f5fe048017e4104acbd0220c4b4280ed08329090c20e001fd7f92d4ac41830002f00f7e811005f90416c828093bc08,
  0x498264c0753f9897703365c194b5dd481de1c80081a10840007f5fe0a02b4960409a10000010400f7e9f9024ef16c5d5b18d8302163400048bb0400100c093bc5b1805d82908634144260f0d4480b8d1,
  0x4992d098356cd30160753d4fe765b16c9234806b76d2c76a00000bc7f5fe008090206e49974098334c1891d58d000030a42b1b8db1b8002f001009fc7f5fb045fe024081c8063be001746016d8d8419c,
  0x44123bc5d182000a4280ad374953a098351612c0346b48c0d001fd7f8bb7e1fa7e40f2f01000c110052e0501506cbd410080802107d090a4db64c0d17cef0340000403009fc048117f5fe7ecef1805d,
  0x2f00f7e9f9004037f5fe041f8044125b0090205d1805b828db0902307d0834c2c0c12c4246b0692336c0003dfa7e5fd7f9f80416c671264b41d08435424db000011c809634063bc0d16c0d000017f5fe,
  0xd4340e4da36800044122ec6b17c5c4752305537001fd7f92649dff3bc00008017f00f049fb7f5fe024ef3cdd00186a13113749d1499277fcdb000020041103dfa1c809034db3bcf30184c1d17b03400,
  0xd43481cca0543042137000bc7f5fe0040203dfa041f95b00d1c8da36c0902024084224b589359711704c3dd7a5c0163bc002f1fc7edfd7f80236c090219e010063bda067d373692f7fc21088e136800,
  0x480f2edf87f811009fc7ec6b17c5c48d160501506dde131933f8557720e77537000bc7f5fe044bb04810005f90347236c083bd274dc6b17c5c48c14055084243d0c0ca3bc007f5fe005f92ec120412f,
  0x1fb7e0bb7f89a25494258a3274b65a53f2809b001f82edfb254942589c2689b5a49a0014c2a4aa588a9001f87edfd5714c2594c0000100c30120d3800007f5fe004030492d8382b1a0d3648307fc00,
  0x4a833270007e011004bc03c107e9fc7ecbb7e4027f8127f5254b03405414839f57d1f32f40833026028d40c01b0e50d66d6f3859c088194a9921a9212a4891f94e550aa1f8007f89a26d434f87e5047e,
  0x289c2749c001fd539542a89d001fe7f49c4bc413e09c001f82f00f041fa7f1fb2edf97f4117f8150520e7d5f47ccbd0201b0d0393302809d302719c4344c4849a26d434f8a127000009fd7f8f838527,
  0xa02b280165fd7a0644e631984e00a2a59b22089274962455e2a088000117e1fe2f01b4349a26d412449252d682c4910000260121064a0000bb7f5fe0080f00cbc050356713062419160a9454f51f889,
  0x3502f0c82d244dc40911018243d87e1f8007f5fe0b4304b091000bc0206e5d089001fd7f8bb0480f7e8112f1fb7e0ef0347236c0902127098254dd2f0d43481c140541b67503434da7fe006486a1a09c,
  0xdfc0440f7ec261002a611af360240a5ac401ad26c007f5fe220ef1f826101251f8002f1fd7f8110480f3bc8901888034081f8584c12e09029801021f80000c7e3d47e000bc0040f0441200c090200a,
  0x7e011049fd7fa0c0bc44084c631c350940a40cf506c5848d2e17889001fd7f8020040d1c8db0247e818f7498d60cc7e000bc7f5fe0441203c883bc09020890187e6c05526d304b8240a6004087e001fe,
  0x107e9f90440f5e51415c7e000010400f7e9f900cf0842065b18508c72000110480f009fc7edfd7f8091c80d36cef2207e1ac5f17123459de130fe011dc225dd6c12d26c294dc0d000017e8bc03c03,
  0x4409020c31346c0187e391db029d9769254b0340e6000d5114ac1b7d5f47cd7d4357806489000bc0441203dfa7f9fc008037ec0d15c56164081c8c3134066507e458e408ddb1a9d961d83768374e888,
  0x4a90244528089f57d0e17cc9c000012f1fc00dfa03dfb044127e0027f5fe164f57640a224083c0091f97a459db179da4952c0d2000d597445280641606c5d5e1774a84726c007e8bc049fd7e1fe7edfc,
  0x3e09b000bc004037f5fe04412020593c009270a03e12a4bc3a17990270007f5fe2edf803c594e92c1709d4ac1406c200d90428000044121e05c17923274002f00f044127f5fe7ec027f0090203480035,
  0x270250e437358322812c1709d828144240d001fe7ec12040bb6b82c6b5081f8151489d310a0001fc00c017f5fe7ec593d5ac349250c9ae49dad1487e270002f0037f5fe164f5028890249b1489c49d25,
  0x3583226d2c4bc2c149081f8130dc0000403040bb1646c18cf08289d4241426c007f9fd225b7224007f9fd6d889000c382c88000bc00dfc008017f5fe2ec100240803459158572208982cf0018f56b09b,
  0x248a1001fe2e8b34f0a1000025c977058a00000100c110480f164310b09b1b0633c20a1799245852270007f5fe048102ed2f4b85209c7e4201326c002f002005fd7f812040bb1580d14c09020250e437,
  0x3c12b2742010c1406d04270002f00103cbb7e01100dfd7f8122240822006158590345414c090dcd20c8312712c1b0633c20a1789d4581406c5247cfa4a9920f0a00659843ca16e09a0dc007f8a151142,
  0x3c037000bb7e012040110541b4219309ca0000bc2edfd7f9f87ec117f002048100dc561640d15053024086313a04c9c0c02e4ad117341b7319372c2a3850811c9c0000100dfd7f8bb7e00f1652c1b063,
  0x4b0370000100c1f08cd3270000a4280ad3a26c007f5fe004bc0080302088018561640d150090dcd6348330e12935c61028fb0dc002f0110480100c37158590345414c082702d0b190281110b89b1b05e,
  0x6149b184623edac281ae0b1ad421140560a13d074bc2e280007f5fe4e92c128a0000bc03dfa7e40200cbb7f012041fb7f5fe03453020591583726d6c0901f08c9c6144d1b0611f8fb04ddb7650876830,
  0x49f800cbc0dc0d1505302408188631da0465d230981906cd86040a2a000041fd7f9f8049080c02c4252c0741a18c76490a3000bb0440f04e0a4504e28400008037f1fb0440f2ec10049fd7f89c07c24,
  0x459901383048c1b64c263600a3d05b4a92f188a8000012f0031a05a810f10980a360a3000bc7f5fe049f80440f0209c07c240dc0d15053280a128c290a06e630062a12c0c02e4ad111381b45ca000011,
  0x30818070b1420de0b0a8000120e04542cb100011049fd7f8020044e48c681692a3cc502a8002ec120401405509420302a40003c127e01100cbc005fd7f8a00209c07c240dc0d15053024290a06e018a3,
  0x16ca0000bc00c02005fd7f8110483703453024080901f270a02a185184621a0f316d2f0c04a6409c0001103c012f1f904810008032801f090083749c0dc0d15053024a82a4aa459171a05a810f10280c,
  0x40973019940dc0d15053024a80f83c280de029f07c49b4b04e1d92306d8147c192a0002f0107e5fd7f80f7e8025b1940dc0d02408800a0811974a826114505b599058a800002005fd7f861188f34b12f,
  0x440f7f5fe0345414c08271945b0290a102401f22a09b11c3c4a6001892e270000040200dfc7edfd7f828354de0bdf07c49b4ac4e26c000400f7e9f9008032f1fc7edfd7f8127e0112716c0a428401f2,
  0x48c68169853c4aa0280c45cc5070c5001fd040127e5fe7f1fb124438252d41ccc735cb730c6001f97e80f0416c2e8007f9fd4c0a80009c270002702b270007e5fa03c100ac235b02b000bc041fa7e412,
  0x440f329cd7a8633302e0bde94252f2a5e813cc245c1c33000040127e5fb7f107331cc72ccc001f87f5fe041f904803004bc0440f008085c09c02437670193280d151303181d14d2d0b82f424cd2a60a,
  0x9713280000402358c500002624bf001f803dfa041f9008032f0017f5fe27037034544c0083196c0259c0745332970064c518ccc0b0458012c624de1840a2fcf44bc5b02000005fb7f5fe7f002041f9,
  0x42d15001fc72d0b001fb730f700002384e100011438f6001fb724f4001fe728ef001fe7f52f390007f9fd4b0de001fe734dc000013d0da001fc720d6000bc0280a00003008de334007e01d330007e410,
  0x3004f03c00003c1145d170001004908420002e81e3159c3303a0c0cd028d6369154842f2a50948e0a16909000120452348c0004109424007f9fd4b521000c537063174de390ef0c8213d0f6384f7,
  0x27037034542a053024512e8c60201e2fcc5328614252d370632a43208530384f742c0800012045114c000420a90710745c2e13ce42a4000481041d07001210b82f420a98281c48d17168503c0e41d92d,
  0x174e40c42e4c0e13dd0b550001104738538315410c94b4c138001fb6c94b001fc6c541001fe6d138001fd6d537000c5328ce349094b4007ed9f424007f19e34800004d2328007f9a1318007f5a22a400,
  0x3360d8000e43785b3ccda1400a570cd0796200001008f33cc007f9ce550007f5cf4e00018d374dc004dca84e1540795c4084f0c4e44dc0003c1204502408007e80f6515c001372a138370cd028da,
  0xcd9364007e01b06c000209c0dc0d150a8098a9318094b42a09c5314537485380b82f550a058a0d018d8028da1791648c153dd6842c503f815000023f8fe0001264968000bb054150000f0481145916,
  0xf045002cc00334cc18c5e485230bc1b3651f0650f2009226880000896e092000922cd374f13b20080001fe4ed3b001fe4f53c001fe4f1370013750892248007f942508007f9444dc000451f47c00,
  0x2a02a400270259c110470c921384bf3710b184f765cf6064dc00003004d3400000209c0dc0d150a8098a93182a09c09670531452d054450c0bf33461028d6368f901880379623bc440c8f4484b345415,
  0x4590510000540827037034542a02a09c09670531451565c4e065164513d28c0628c007e80f0457b4f40003c11451140000361515000bf33461028e13685d43c007f9fd4a8e100015144082703703454,
  0x400dc43d380b8a065ce128c19550f716cf3368500293d360060200045120140f73f90b3dc000452048000370151440827037034542a02a4002714c094850f114a328031511301a01b4e9171390f00012,
  0x1f93a8ea00008034510ac28400de0b8e9000120411939c007f9b3370007f9fd4a0a3001f93a49c001f9004e70dc007e5fa03c105e415001f904195034000245103453150372719c2a00809c2a09815,
  0x1fb6b50b001fe6b8fe000bf328382a0d71dc0a3ecca00003008fb3ec007e4023aceb001f9004023a0e8000080245165c37270a3504dc52ce71785a3a59c06520180ea3840c1102f35cdc0000135cd7,
  0xac2a0302f35c9c000033e8f70000837061188e83285b16a0239cdc00008034ca484e90a0ca001fe7f52b3a400020eb010e8034094e0e9551393282e378c43f827180f742ca843c773ecca001fc6b10f,
  0x1fe7f52e46400270080544e190fa184e813e021340d0245109c2a400fb11c45280310b930450000080361cfb0000803451371150a8fa001fe7f529370000201503409144dc1644d149153dc9c28ce1,
  0x3d6f4b8007f1bc4a4007edbd4a0007f9be450000ad9c2a0bf33064078ce48418109044100003d04410007e4100097e3e80002015034512706418c4e13cfa134613a202450a84642b0a600401300b89c,
  0x378f43bd2e00003004d134400184083e86227015025044b84e4e0772a1190f9040000d4e4e70a41f06d034e00003c1140d03000fa4500d3ec3c078ce0cd024a0180a4464a52e2a0d9030643ad2e001fa,
  0x4101746c6e000bb04d040000803409144fa058ce2fc6e07c0628016001fa03d6d280007e4105f0620009c2a4080540d024611890409c2a098c65d4eb010d8344d64b8bf484470b8a0010000a41f0f8b3,
  0x5866194508086e6712d330192801e200cd0180a3e4190019c330a93192d2801e404f61102e58880200002a4c64b59c0c43220162404002cca00c4a00000f404a000051020620dc0d0a46e07c062cca0,
  0x64000a42807c3e2ccde4120105800270080345101037064160ac290a01f40d0206c3c334d64b863178e70100006404144081889c024a8198162fc330580001051020620dc9c2a4150340909c2a098c6,
  0x104d148378089d0581906cc50f01e408040009d04ce40f42e4c01b0002f04c1300012044bb7f5fe0c82d4450e0c0138052b4b05c04c00010080544d1443714a022749c034162a409094c64b4310c8e4,
  0x454e10a822118d7189030280c0186e2001c8042a000033d480001f9040023086e001fa03c115b8620003c078334081911831000193901b0d41b001fd7f92781c1b001fe7f5270640002015034091449c,
  0x1b80c3a8fa13051001fe7f52628000010510ae064009c0005c178e7188000a804020510dcdb0dc00010080540d1444d148378089d06c130a82b059000a800020151484d14437808593dc040340931431,
  0x50140003702015140e80a80402606280bf0cc09001fc7705100004020378086206c510bc320b5303d8914105a27037000100491a270000a8040201503409146022719c280c5330260942246cd740c1c,
  0x3f014000124900d00006330090000602008001f8068080000401806001f97e81003cbd018000200d054040a83713d8d140063a0eb1805b1460a024ca188142fe0f30804001fb774c2001fe778bf000bb,
  0xf82e400cc000090203701c2b0345e819001881b18120330bf128ca3786200008480bd2fc2e328de330007edda328007f9db2fc000458e2f4008302f188007f1d90dc002f00701c007e4023b02a00002,
  0x32062001fa320c8000dc28ce1110e700009020cc0ac0d178070dc62195202fcca378e90f82e400620000436ce5028e6001fa398e5001fa394db00009010080ac0d178140a8070dc6214d202fcca378e9,
  0x280310d0f53e400009883d40010c36110a03ad9d14ca13b00000d8a3ac00024080198f034731a8a83983611050280e139065658cc05cea00011478cc00008024040345e330731a8e61406239c1f0f83b,
  0x1350d400008018094820a2fcc13281737a000d4fc304000490a3f00001008018091880d178ea0519c02c3701d8f3e4604820a2fcc132817379963e8007e410304c100009010146700b0a8ec2a054,
  0x8299d04c440855c1884d028f733014304c71ccea39cc7001fb750ea001fe754c7001fc74cc1001fa004c7188007e4ed18000024040200d178626718f3a8140a8070283702cfa304531801b3b02f3505e,
  0x4041b05c44659191940004118404007e80f044be2f80000cfd3f400314310cca94b4c63e8000b8c431000010e705007028ec310e4350443b4001082e400ec000731a8e739c0002004178ff2745918057,
  0x4037f02407c234a92f7104a4450c0c1c334dc208c00020090105e3fc9d194e930cfe0e8a339c4d0507e43d0b194000491230c000100801809178ff2745931ced310fa02c0e050fd2f8c31cc5719504,
  0x1fb7a45e001fe7a8540002308c00010081789d08c52054db1f8e60dcbf150ca378e91943508c007f9fd4946500008178ff2746508ced058230001607cba05800020e908c282e823001fd7f812045fb,
  0x1745c01c0a43d0b1f84d3dc0b39ce4104f839c0001808024541789d300171745c3b016658e7001f9040c0300000245908c5d170c4378420d4c7194d101d144a5004a016658d300003618c7001fc7a09d,
  0x1059038fa180573f8002588258d602b083578fa001fc20882001f87ec9625800248896e889000896e4890001c060e93e000020061b8c03dc173a504070be40c0e118c53b4000491d3a40034cfe16423,
  0x345293f914191283393637044338000201b0c44408446371031ccf83f80000c01008d53540002004050db130591505e2746e310e410444085196ec641cc803b4f840c46314893f8fd2f8574109c3b400,
  0x7f1d03b400310a9190e7184ed39119110e700004050073b03e3e4ed0000934c430d844344c6384e4349090f99639c002a1193703e34c000200408c541789d1b85d170c4164d339c1436c4c3b4420d4d5,
  0x10047378650e4264c05e0c039001f90040232c5e000080100908c5d170543105e2746e338e706c440855c1884e028142004c3b4d33f873354f90ad012810a150007edd1428007f9d2404000491c3e400,
  0x6c540e4d31c45e0502a01cf71c80b67072000090180808c5d1701b150731c4f917817274c48184b32c5e00011430cb00009670a080cc432cc4001fc784cb001fb788c4001fe78c9d001fd7905e00008,
  0x1fd538e7001fd68cd3000593f4be15d04270ce00059310f7038be22104270880000702cf731000010590502a01c0a82cf735c0e2740002023174131645c0ac161050031c070580002004024231745c,
  0x5d80a0148020000020040185906e03310883380e180573dce9411983e8e720c843f5602b0983f888001fd548fe001f826098001fd544fd0014c39cac39c003b4d24050942865318fa34da4530e72b0f7,
  0x1c0a3503a0f4de04c00020090107208c5d1701b150130584d30d5c36c7e088372fcd53284837813001fe7108000008024231745c06c540e47204c1630c80464dc0f472000090205906c3927473220d7,
  0x35407114143704c134000ac241044b408de31c3d800070e4000205408c5d1701b1c88004c248184112d02378cb800160dc13001fc70837001fb70c16000080240404c231745c06c540e4a830c5e24414,
  0x7f1a7174000459a150007f9aa0e4007f5ab08c0004c13000231705d15013190e6138393904d17813000080253030d070a45e0004d0c04d000080243930c91134390004d379190fc4d000043983d12200,
  0x4594413830800eb3ec5d038451c888244cb07035260d10a09a1fc8c234935249d08c007e0a5274007f93f24c004f13b24c7f2d14a1fc002489a268000410626000045932440000980220007eda81c800,
  0x7f9e70d0000200904c5a16c1b3911408c391a4e10f5960d05e4a0420b92934423000080240d0a864120302a0d511439000126442a000040240804c5b3901b1682b1283e384231a4610e40d0a86414c54,
  0x3241d0000611c1a068007e1fe049fd0681d100444b1126c0498201a000080102304c5b0f4480c0d5118450886240c7f1b80c18056154a81580004c5a16cf8070398047f0005e1082e084d5408460f400,
  0x158007f9df100007f5e00d0000102304c5a16c341581a464551809c4102d118323140e02cbe0b4000210410021088f60b47f31488038be0b4007f1e5220007ede61fc0001008075030301c1b840001fa,
  0x8c13000081682317c5c48c23000090100804c5a16cef08c2d0ac241044b408b3410f48049c3580d154c8334340f830114404006240cdc0dc80058cb0d4c2344511b89a1593b288b424c230008c23893,
  0x3a0511605600034100550d00004c771cc511540000c01008f214400010e6134dc1784c3b01401c40000681b4dc0d00004c080243e0ac3d09030570231644e034761dc4d370680b400004036082300013,
  0x8140d05c7032c230b85c0000404c09018080b43e12834160dc100690345a3a051138e54585316cf9014171b85c06040000114345c001fa004e216c000204c1851606c7416800020561d46606c5800013,
  0x6c000f43e17c583845c1a4000b42b0f4470c0d50f400018d1180625214723060001f829062000bb278600002d0ac30114d5100000f82d1005c384dc17c2d000751585f000090180804c3e1282b1b06b,
  0x34909318d34a5281dc7f571a6705a52015d55ca71dc002f1fc20480001fd7007f001fe6fc77001fd7b875001fe7b473001fb7b06d001fc7ac54000130201b184e814453164543cc0e674a11a1234584e,
  0x3b40532d0a1b8c00b89a150d51b4451cc751dd3c1fcb92dc2720508410882f9472c9467bc8e200825a81b000bc23c8e000bb27c880015c1a42d298ad2b958204004f13b2d47f0000904c5b3b4f94050a,
  0x170002f08a1680059d6a5ac7c15000140744584d0003d1701b1a85a06c000105c1a43e06c6813414178073b01b000040241301808144593a05c0f44a06c690b43e0ac0d13ce639516028533e45b40417,
  0x24130180806c3e0f4e11a42d1282b134e8144593cc0d13ce63951614cf916d0105ced0159732d0a1b82e2049a354771153c1fcb92dc274208851cb25188e240542005a1706d150007f5501b4002f086,
  0x1fd53c79001641d4791d4007ec951e4007f5531d4001bc73524b22e1675a87a1e47c1d473001fd534750008e230905ad6a1fc8b09cbe421041cc004f05c2305c001fe5005c000801685c1b45a00004,
  0x45c0505c6e2c41c150000458b044000200404c1514c5b1a4e50146e2681b0f83d384743986f3cc510295c1502d1282b0b8353b081354451685c2e4732dc7521ca72bc795607a21556150007ecbb2507a,
  0x14014488e82685c2c0b5168a72bd662ac7b1cc7f5948c234b25241b000033807300008025221d4ae1685a000131695b1e85a001fd5545a00004018081005e0d42e0acd13541b1a43d0b43e128e515011,
  0x6c0004c0906c420b83535423344594a531450394a0763f1960d0450b40004c080242b1005e0b8231641b1c0760341b000040200904c401782e0ac231643e3b007129020d4603441b0f4e11a42d1504e,
  0x1b0101a114e4160cd13c0a3941a001fd6c0340000904c55190a03e42e0c0d242430001fe6803000003004ee0b800010701c44e2a0e5124450fc0a3342d0001306c2d178480c0d508c451653248471,
  0x130101b164f001c230b0c8334c7078221bce10780006c04179210b4302a0491141a0cc63098a0068007e40233c330001306c09018084845e0b4230b0de0d01a4645519058280f98203205c3332c1a,
  0xe82c268a3370c50d4900e43d2d822001fe5143d001fe50c390003524cb60d4007f93e0d400008df0080004c0406c083c007178340f0a3370631545f0b8e10884607503014f81b822000491143f33434,
  0x164511982c2482e154ff160f00dc35231c70e43d058cb04025118324dcc5240100001041410001fe7143d001fd71839000130b8f02587a5655a20c2c000130101b02408068591786c3c0070d02200910,
  0xa80d0b41000013144611a84c0b84d5700f3b421404194280f0001203d1303c00008020001306859144021a84c0551615c02000130101b06859178f001c100f03a008020001306c080685e0784908919,
  0xd8a01d80f050163a0f514c453f0173311f068180886e0a8007f1f3088007edf4068007f9f6058007f5f7050000241b0100203c59670101d8551a06a2a0de0504409c0b0480f001f9340120000802459,
  0x241306c080400f3c0070d0020d8fc05c43110e44d06319ccc0a80006c04024021641067076154a81103610ce4280a93182a140744f4e50380a36434348fc42410000130101b0240602010154592a002,
  0x1bd3d1f8840a94c050002ec970a8007e099088007f5d7068007f9d6060007f9a90580004c090400f3c007008360d0fc0a85f05014000130180805c101440f00814058501d117330180686e0881400006,
  0xc018000130201b01014040511980f0b08917c5500923458306ec21080e10641e0c5440cc250580006c0804c140400f3c0c1174512a11937078058ea1c8183311f068630b82c7606d0895a5807d3f450,
  0x4c020101b03c56198553e50117c2e3b50a064100904b321332ccd63bcf4040007f5fe49d2610410000020ac0f0001306c0203c101441417c660b089058181e05739015085bb0080002009050550400d,
  0x281605800004f105800020131352345851138140001303c021545617c6604059050234584c0b01e2245e6ec2f07ce10400006c0217c551e0573909c0904112d042cc1400008024550400d1c41000009,
  0x38f336850031171b81c0300004c0f00859144230686a3c01e01c5e0bc184d4e10a4501bd081f90401c0004c0f0085908c51135161301e179440bc29384ba07c1a000020101b0ec1f320180001304007,
  0x380700003374030000f0180206c08040dc0d00c0a41105c28334b14d47317836360073781a138502a85a0701c0008722d6157cae0700001010021173941c0146e0680006c0404c100200742012410be,
  0x1c241044b570c813c0a2f41d11007000130101006c1401c6a1ac68144f5464de2844509d0801c000581801c0700010008060200f370070d05e0d80c0a029334d81cd35044172c5441d8a10681c2a803,
  0x7e80138c010001b01c11390141ac17458070001b04c08044073904c1ac5148c7005c0004407058e1060140000406c0203c241044b570ba320b30280c0749b11c11001fe7c80c0000701c0006c0402002,
  0x1c130400206c040545316c010146e2680a15d5c090111d0513cc14464f5398340e0681dc7f09c124200e410be04400020091ac70034140000204c0706c090545316ced15d5c090e4066054290104400,
  0x18170a401028281cc115701f090e11d01515cf30380314c5b0146e268dc0d05e0d85c1fc8d230b552542188050001004c070081b010115701f090e11d01515cf3370010283404908039042f81700008,
  0x230b5525421880300007004131e0050444c0505101400058e1060110000700413020091e07413c51034760140004c0704002570150041f14c0a044dc0d05e0d8170a005194010000801c1004c0203c1b,
  0x8024010400401c1b03c02014e41d0f54644513c52034de00c68058be1cd040a50800c000400700413020090100203c1b018e4464de1d05213cf33d5220340e0e09a1a0123647f058292341800c5c,
  0x740400008028090000104ce80040002401130010000805809000050181b010c80200000c02104060000300824014000140300c000101b04c0101c10391191d0523ccf51140309c124200b039042f803,
  0x10080714c010000401802194020000200c05008007edf1014000200300c007f1f000c000080c0080001406008b30080000c0212c02000040242601000014ba024000240506c04]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2.refute 10 10 1023 63 723 60 0x7f000000d480000005200000644800000000000000000000000000000000000000005200000014800000000000000c480000000000000000000000000000000d4800000052000006548000000520000000000000000000000000000000352000000148000019520000065480000000000000000000000000000000000000000000000000000000000000000659000000352000000d480000035200002ed480000000000000000000000000e5760000000000000000b8e208000000001070411840000008040001000e2500804c00b000aa5000000000000000000000000000000c00020a0104000387b8a00848dbf40600a01000dff1ea98400000fff00000000000000ea5601a87c0000ea5601acfc00003cf9ff5f9380003cf9ff5f9180000150001c4870000000000000000002210c80a001900000000000000000020006c0280029000c001290190004c0c000000008004c000000000000000020009a52000000014009a520000300000000000000000184000000000000000201900043ffffffffffe007ffffffffffe00846048c700012a60973300000150 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2.cert (by decide +kernel) a hF hC
