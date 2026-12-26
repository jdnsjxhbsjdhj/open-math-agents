import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1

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
  0xcec00cb412ce8002ef2c55b3900333cbf2a2ecbb0032db86e10032d047380031eb82e00031ebcb370031ebe2f800330c67190031ebaaea003330133600330c47110031e00b350031e007340032ac7b1e,
  0x199df77c00c7b2ac7ee80032dcb81104da3b9000bd2e2b9ee3ba2e4ba5ddb8c00caddd77400cc2e9ba400cc2e4b9000cb6f3cf800cac64195d0cf400cbf2a194650032fca86419000cb6e6cf000c7ae5,
  0x58b1f69da30782609c167369c551df301d3c7c00cb865caf2a19333cbf31cc962b9019069ad6941e09816965cd741541b5df74cc07a0bcba6759dca721a07c7c00cb730cacd1388ec86ee90032a1b06e,
  0xcb32acb9a4b91561b06dadead69c19adc00cb7311933277c120595474eb73015858c08adc00cab33cbf2c1b46c7a0bc1a25dadcd635ebcb2e7922eb7000bbae6b72248c22d8eadc00ccb2e19731192e4,
  0x8da56901c0d1dc1b5cc1c06f315e75846b145d9c7c00ba32dcc72ecb0460e2e4c8026c85540d0166931f000bbba32ecb32d19464b9156c8321c7c3469012adebc07827736b70032e6b5a7066bc000bb,
  0xcc0460e2e4adc025895858cbc01008c7dad69ebc5355207022062af1b5cd730121c06f315a479d610d06b145d9c7c00cc72fccf32c78bbcb865cb32acc0460e2b70096356008010bc58ae4c7d4d54816,
  0x89f460032a1b3450032a1af200032dba320ba000cc06576f4400330cac6576343003325634200332573410031e00f400031ecc84d1304e11862c7c0100d58cfc00c7b31ccb2fcccbb19065cb72ecb32a,
  0x1ac0b040030053e034c44ec1c089cc50e630600e52746d1f4834f49adb4a7e87fd1800c7b32004035d74a000861d4857df4900064caf32cc62589d7e23b480032d19730340dbadb4700064cacf138cda,
  0xd1ef296f4808b496ab4a5d0431ec977e5740031eca865cc32ecb464caddb3186c02c1000dadd1812d2c1173b46000651932ccc41c089cd5094a98c1803949d2c00c7b2acb8bbcb331cb465cc1ad76c6c,
  0xcca59bc800cc7329d6669dc865d000c7b2acc0bbcc865cb1db1b001573465d13e4f4c40a01f7315c0032acc32b19464cc72dc7b32cb9db0055c3186c1add8bd00b040035601104816055ce73542bcc28,
  0xd1721ba334d0410570375d34cceb4d4f40d313464ef4b06ced7315c0032c195cc730002ed3b4ec00cc8bb4f53d000bbcb13ed3400bcaf3d18edd2f4c00330196b6d2c00cb4d1d180019065ab2f300331,
  0x55400740226ab500032e6a9aa000651932b08424741d00032b191ce73800d1345c8341d35a54f40d3113b06c2273143d1f48d3b463b74bd3c009997f21b4e003325fd7f0033299a660032e695a500344,
  0xcb414d3800cfc4d1304ecd340d07420400b0c743c8744ba320d14c65703614b4fce33a73b505555706cc473142d1f48d3b463b75157000caf301961c8688ed4400cc542508002ef2c55d57003322ed55,
  0x58d630034ec8744ba320ce735d4c1bcf54dd500c06152d54002ed5254800cac6471f54000bb5354d00344c8345d3f50d1f48d497f29c8681f53003463b751d480019065737500032a1906b1b1c5d3c00,
  0xcca689a000d18e286f5a28b5b0032b197308735a0032bcc21b86c00195e178400ca86dd6400d3b500a1a706357728c22f9e0d6000195e078000191ca72800cc554d5c00cb9a769c00cc73258b5600332,
  0x1a9e50032b795e50032c196a9aa400cd668059add7a7036270003329c27000335038bed76689ab46388a2d6b5e000d0368d88775d003308761d0032d340d00032e6b5ad0035774cbed7000191d374c00,
  0xd1e5d15df979e10275cd09e50032c97a5e0033ad3b397973d534280300d5496f0605269f430c670003325bd6f00335ceb4e06f530c742d5834d6345d65e12f542d6e6877f5c058189c1adaa452d75e5,
  0x63b6000064a729c000651932b0ec367bb5f0033a5733f1304ed5431135e5adde5002b758f35adc00ce95ccfc4c13b550c563d583a7975e0033ad395ccfc4d1304e9c2e8c8431af01605428d5ef3cf750,
  0x301d377f52d7b603d8a7b30f600065b32cc00332cc42c0b675d8000cca77d7800d395ccfc4d1304eceb550c75ecd7397942dd7ef3068276da9c74360d5f52301df74de5003322ee7735e07810892308b,
  0xd45f6288f60032d34f62000d036b4b7d088d8400cb9a368c00cb32e691a40034e0df5fd5b35ce6e8c84f6094266c81a6d9d3d4b45d66ad3d800d7b603cdd300356cd74ece75fbcc1a09db6a71d0c8357,
  0x651922bd9000cac641962ed8c00d3b392348a221890314d618e238e1438c00cc586618002ed8962400d88f1d2df47d89badc00d38f6adda5691a306739cd7560d343d135514b20d1761d2268d88f1,
  0xd9c000a35298d6ed78f3d9800cc7329d56e00331cc96e0ec001972bcc03b0d9d80d800d3b39cd744d1720695a40ac43adf48d84e3d2f63d934623f658500d3114d06ce1731520a00e52361003329db65,
  0xce82b6c2b70033296de50015ccfc4d1304e794f60c743c8744d56e8d17610dc3638c516c7525bb5ed24a781ce30032c6c5b10034ece735d1345c803b03b666cab738f4838c00adf6738ce300064196ca,
  0xaf01609f5797809dac00cc73251b6a0036608b3d5380cce6e809f21af031da400cc54e53800d56f2addb069034c86e8557660a422ce54d0336800332cc553743660033a6c02b09555d54000df5fbc9e5,
  0x3156728c25603110f43780521a067db8e3003307736e001635845256000d15dfd11e1d70310455600332c7b2c2ef2d560025593e0441100350db345db400196aedb000ce369556e806721da8310d335,
  0x536f231037dc769071cbda400cb1cb72c00ceb44d17436b5bc05451149ca7836e19f71003329324c0032fcccbcdc000ccc05dbc005733f1344c138e3adf55bcb68ce36b6b416057576f36d09f39cd40e,
  0xda40854b69001525474e54800cc8bb545510033f13344d1721ba0e3cdb705704d13b41da74ece54d3101b731cb0a35208a666b4370d96ed27690004c13b41cff44d1721ba0e3cdb705704d93338ceb39,
  0xd076900345c81cb718c40616fd4051ce9b1dd40004c2971b740032d04c13000200714ddcc006c33a05af26b437dc800d1720cdb70d3b395341b085cb718c406341d4008ce96f6c451dc400c86e838d5c,
  0xd14187854c2f75800011dd735ce73804daedd400d5b710dc34061a4ceb50533452f5e1dd400cc54c53000cca4fdc40038f36dc15ccfc4d1304ed0f21d12e8c8345da771dcb73dd33953421dd5cb020c4,
  0x6d837d7f7700375db6f30643768da705b760033a09426695b20dc2406b5f6db750001d07b72af34e06c3753b5fce9b20901a6db7200358dcf72d381b5375800011dd74ece735d58370d1a4ce816d61a7,
  0xbcf420d33597aa30036f0df78dcaf3d5b4e06b35d5e9c020c0576a3146a300064a8ea30032b190657bb72003302ef24c9000d635800358dcb757437608f77af378d6000ccb310b02d967780002806abc,
  0xcb24d93400d5b35d7cd10ef757a359d4b603ce0e2098e21c8b85082000bb6398e00333cbcbbccb30caa772f0085d882216198806d20800c80c0a93750032d344d3d80d100336dbf58a8ee4af35709c08,
  0xcdb6fd6370ba322c92a3ce8256c1b2697770dcd1d7f72d5b25cd4821464d023793b75ade897a8c002ee729e838de800d81883cf7583b7621f79000bbcce7a63c05dd8002209c83b75003322ed8862000,
  0x56000da4e3d38f6ce556cd5eb58c379c37900064195eb7ac00ceb553db690033804f4e6bb3f000311144975aa3003445734575800cc0657595c0004e1304dcfd5c38f6fcdb690c758a8c115480838c00,
  0xcd756168f63d8003d862c7cf600031561523db6fcdb583d80056152da5d0555573db35d59630de703d80004408da5587415555cf6cd75658c379c158000110236901f79adf68bcae4daf396f3355600c,
  0x571d614c3912059562eeb91a8ce6eacd55e3d800cc55e57800cb6eb6a000cb32e6a15800330bbc3900065caf300e43576035000f63d8003d8481673fd5b39cd4f6000e33d9d616c62c7cf600031cff39,
  0xd5c3b06eef1495d0032c6e1b9092ef00372cd568dbc090ec5114966bac00cc5685a000ba3210dc5a0d2bc5601eadc0038ea3d0b56cd037168f6af270079d6560349c00018b1f9c00038cf60cc3517743,
  0x6bb6b73cd10935ba9360998683cc85de55d00330883790032c5036b0001d079cf06db0de33ada400cfda668c1ece9cfbc81bd6000cadcf73c00cb9a6698000641adb34200372d03359355dce809bc9ce,
  0x5ba702f54bdbd4ad78f3a9000cb14a52800cb14b52c00dad74dbe7000065711c4000e3a8e70d00f6ba321add5d16c62c7d5d00335cff727af45d65df786eb2f55d1443b02742d635fda5b36d33a09426,
  0x3408d8798e291740033087a1e00065892240033adc008d5c1705aaf998005ba665d2b721486dc3795d000cb4cfadc00cac64a82a000359d15c419aa473a53d6cbd9c2a40033194e5300066d642673f5b,
  0xcea4c710bd52f6f52a04892a09ac8e5d000cc66b9ac00cac64afea0000e8d88f363ca025e1b890002ed8f63c005bb5e3ce040001a06759d1756d0335cfea4cea53a835b5b9742f666d788629e04890d9,
  0x150bdc7d6e3a37a79604dec00d8b70022af620f3dd60ed60872318ede8001973087f58002f2a9362aff6fdc2af3cf79288a024d83c7c0079624afc00a826b23aa400359d1756cd558698540641a5d2f2,
  0xc8356d033506f5b7316e9c06a3a362deb5e29f7b8777c003301972b2589c8737b00064789e2003595d01e69c1adec1bcf6a1ce854691740032ba86a100174079a70681dd6745d5b40cd6f2ce9a4931c4,
  0x1973086b7d001e2c837d3a362d447f288a17f18e22c888777c00026ce9e2c8356cd6a1df24cdeb7dd8abfd477028b793ceafde800a82bd23b7d00064af6bd00026d5b40cd56e3a37a79604de80009b3a,
  0x32c9765d000590e05b5d270001749c2f2a781e06da7cf41a5d0001929ea78005d1e2c8356d0335ce82568da4068547137a19f7c5b8e8d8b7e9c375dfe70001888740829f5edfc00df75ad608fdf800,
  0x6924d068bd6b9e0a58d11ab25dfcedd688e25e1257400d837fdef7583b7621f7f001ebd5b40cd73fbcaf3069b306d4e73b361986e975d0d5f805bb5eae086ae000d18edd6b7c25f800031e008099eb7c,
  0x164530e558bb9a8ba96859b6f3d80038ce3000e35743393721d02e83d8e3000330d45dd0d5c758530e44816558bb95e6a2ea9340038ea35746116756cd7403dae8c8722c9270baf727ac54d16b8ce9b1,
  0x935e29c320dc1c481069ae2bd238928b15d0032b1922c8b000d88f33c9f7ae000cc1d59c000d1759711d7db8bd1537059a4d00330cadd775c00572ebd14bd7115d000e30b83c100351764d75b4357335,
  0xdfc701ec8e25dd77f851a6c00cb06570dc30032b195c1704001a468dfc7b239fbd922822380000648a228003638b0a1dfc00d00e30bb21ba335ce74e04c403d83ca8db50a829ce34d166f25743816da7,
  0xac08ebc2b1a6c00cc32bac6b100270dc2f41473e59b37ba9a8bbaf0e06b0bc6f0000d21e98e61c9ee0400cc2f0bc000cc2b0ac000348731e98e2789d80f800032d348d200380705c371021c80716aa9b,
  0x76a9b00330769da0034e04db50a5ad6982ace270dc29bd78efbc7818b0e4259c18c068a6c00192308c0001a4717138100380200a7ac203382f100270d38136d4296b5a60ab38a6eb8d99d0cf4076ab80,
  0xd676edc1d7d15da15335d01573d8290ab389374d57400cb25c3d80038ce3000e31003c0baa33d95dd596316b709c36ed64e3000f638c2ec86e80f2a310335d0339ce34d575d60e05ba6d5d0029bd1759,
  0x59435d5b35d02eb3daea04f4e6a1b56e42a57400cb1b96e4006ad58b91a80faea595685780959400cc56559400cb32e6adab00039bbb59d1721ba0e3769d7db84516454dc15dd595f0d6ea561a857400,
  0x51d47001ac6a423059c3a8c00cb9a96a400cb9ac6b000cc56058000d00c05c29b003315c17000330bf64d00330751d400345d655d5945b769d71555d001d6d0c55594000e6ee38d5d16c5a75b4311454,
  0x671bea3e1400c806a76aa319f8400013b9382698425c020be1aabe7830032dbe6f90033804f4ecbb820031ecc80100d3acb8005705875063155e275c6a19e9b58336a8f3804f4e70d470aafd00332,
  0xa8c00936fc6b1a96af85a8c2305af975dc1be05414c217696f55cc4a8c00570587524dbf2fde0dac6a5ab08c16be6f8e11e2109a5e15da75c535bf86cd339034c4dcdccbf400d174d4f4c40a01f73386,
  0xd9b3501ef016400e0a70dc2f0390dc9e6b01eaf0003319425000382e0ebd37f84003319ef830032b191ec7b0005755c16c460e321ba0e3bf670dc1d41a2a3ce013d39a6554200a9c470720085e26a859,
  0x8a1d98ebc000e0b3837ce0ae2c99f1c12feb8000dc37e2cae000e0b4e04eb8dab35e02f1ac1f738250000135755c0e04669820d385bc86e838efd9c3705542ace3814f5a7a8c597b054e12b8cf650,
  0xa0c3544590033557d64018c503a507302808d51ac0000541f4f6500015d5705b11838c86e838efd9c370ce013d39a669d3d554200ab8116650ae2b0cd55f5900616400e0b64ac0d28b2f07ee0b1f2b0,
  0x9aadbf400d03353dab06e42abc400cb1b8ac000560340c830d59a6cd74004f396b15d09aa30033197d5d000e3c86e85755c0e04616efd9c370a8c596b1ab145d7ac157ce734d034d94164ce817d41ca,
  0xab4284f551cd00801e04e18f33ca7fe1c00d9f832878600253576aa3065300064aaaaa0005938ea30e0377af59d142cd7efd11430ac1b90a827aaead09653574c1bf4007af59d1772d5af1153426cc25,
  0x1b9db054e20000a42a6e76c153870002c17158bf400164e3a8c370e35f0b1ebd16fde1f56cd740baf39ce013d35b42f4290a9c4a8c00bf45938ea30e0377af59d142cd7c450c2efac1b90aa53ce82b,
  0xe2c00cc8bb5daf1002a316c5a7af45dcb8738e530af880933ad6459891abbc75611789e29d3dbc085a1702f43e7862400386d88edd688e25e12e28006f1b00fb89000560c170d5808cd604ce624e1a24,
  0x38e53d64598938be18f3d8b8ce361b8788e25c9d8458f0c335d5a24000a2280932149e849770c335d5b8d000bb5dd77001ebd676fdc379288a024c855e612cd430d5b8c0016e810f3d8b70de48527af1,
  0x16c5a7af45dca24e1eb00c054d59b4cd413d0b396d0007af45dcb5f155580c1a6d5813d0b35ce787002a3166fd16c5a7af45dc8e3e1e2494c55e302bdb02489000d7c526a78c002a316c5a7af45dcb87,
  0xa8c00bcf6c0ae53000e30dc5a6b05a0001e94250000e30bc370d1ab6933889000164e3a8c5b169ebd66fd6d334d0382d5a5311430ce9ab6e75fac38bbbc2be24d13b75ad9c8e25cf3845b4002a3166fd,
  0x25f8e00359d173494382bcf6cce81c705cf19b87001ebd6745cd250e0aadaac1d070661b8c15a36f3d155bf6a3bcdc1ce8f40016ed7ac329efd001ebd16530aef2a8f5eb0cf43d000d18ed37b5a84897,
  0xc1ebd17593d387e3b8f73eaa06f3a4e93dd08f40032dcc7324e9460493a001ebe1f451b8c15a36fbf5e5a8f8f00340d5830e09ab7af340938e6f6aa0f9dfe3800091ebd673ae2c2be24d13b4ded6a12,
  0xbc486a6c00cc8bb6358d001ebd6786e376286c8e1ece17f78d000647c5f1001e67c38779800d583b3038700064799e6001b4164e3cd340e0a5016b563d030d7dab3d000cd1b494382d005938f5611446,
  0x6a756dc9ebcd455d1759ce425d0b6c091e61ba9b0238de1b623a38e63ca025e1be3c00200a7dee00e38005bb623a18d200a7dee00e34006ac30d5b35ce5ebd65ac159a9575cf7c69b72770e356e3a18d,
  0xe43920007b238977fb91001f17af59d3af204f56e1f35721c9dc157e37868b48e1ece17f5fd00390d68d21e98e8b49e8b400288a18b7900032b8b62d0032b721c80035f3d05938d5d6adac1583016d70,
  0x7f44616da7b1400d3af2d7f727ac5215745d65706f2a5db06e0a9f17f430e496ed8b8ee52c5d60a323e127f40039cf0850a39e2c530ac50035a86cf027b9363736e50002ed85e4c007af59e1b91d8b5a,
  0xcd40801f3955c2ae556e3cb623ce7c634df1f49d7f08ddf758d17950038f3cb62e527c1eca17f35123345d6395000f2d8a7cd68a1e50000825005783e1092d166b710bde3c00d7cf46d05938f8f04c20,
  0x94eeb11756e5800bc82b38c2a0933954b3503808d5a0411446e1b893c8f39ff95000f46d0e3b141e07e50bcb95dc9eb14855d1570021550ae536f024b1400b15b407ef29401ed7cf438c4616c58d5970,
  0xc8339e10f2d88f3dfa0f2348822a7c624078b4006d25007c1507ac53d395bc82b38f45d65c4198bd7b3960e04616f56cd62d145707c4be8b40007ef259b708b56e3c8f3b362d0001ece78fe462d8b400,
  0xe30e04616dac69c13e5800b14f46d0e30781507e508b555dbf360216adcd705445108f8f7ad68d14bd7122d000e30e0466adb504f8f003315a96a001b407ef29401eb14f438e2d7ac4616f5678b35,
  0x34e06cf60300e53f8a001ebd67458b4f46d0e39334e06d5d3d9cfceb351986ed59c11178a786c35b83e3c6ad930007af59d162db14f4bc9e5ceb6fdc168abc3e6c64c2f5e1117566d73fcd41ace64c,
  0xdaf86dbebf930008b6c53d1b4164e3dc9ebd17591a830144545c1e61ba4cd381b73c6a002f2795b5ce808d093d930007af598b6c53d1b438e4c5c38a79770a9aa81b9f13086a3d9c904c6a0032caa2a8,
  0xf46d05938ec58b7967ac6ad1759930450c2530a8245773a0aeade241be29cf5c1df0f86a001ebd6745dcb56cd6eb9315d3d82b1445494de60906e6f1cf06e4c00359d1738d38200aaf2710bd4f78b,
  0x224cd9966000f23cecd93000d1738081c4940bd19ab89ae2d000598906a0b0e30c9abce1a46d020e0b4e04f727af457136c19845154f40f9a7940bd5a15edbf35598f4002a95c1f1308be9793a024f4,
  0x712c50fe0b59b3557b6a018f29f1660038a018bf599660027c9e0a4e2800348df3bf7e82c8d82c005c1e92fac5000647a5e9002500a820e0b4ece345d65c4198bd57b358b5660fd707c4be8b40059b70,
  0x55770021705483f08dc482f358b78a9e0bf1e8a428e1e16c00348dfdfabe29a2d001e2c815eda8063cb629aa7cdf88d82c00166241a82c38c326af38691b408382d38130a8f41185be5a508b5e2e1320,
  0x166241a82c38c326af826d38337e0b3c08d3d20a118f0000598906a0b0e30c9abe0b836d0df3485bd1767d60462320a82c00598598906a0b0e30c9abce1a46d020e0b4e04debe104616f967881e94320,
  0x82c3ecd57051d3a0205900359d15abce1a4e0b4e04cf482f3551d3adab70023625c03fabcf287acd29e2d001abce1a4e0a78348df7f87d2018f847700ff795c0850217782c00d67451e8a428e1e3d000,
  0xd5b623ccf2cd713de582dc1660005913359d144dab5da890e3557360216a5c1521283f08f8fdb16600330c48f00032dc346a0031ec305b000e3165b48906a0b0326af3804f4ee09a45985bd64f03d22d,
  0x40100002c3bf4a7dc2c482c000ab59d14591344c76a2438d5dce82bab41e07e50e55b40005b1ab59d14591344c76b0f0e6ed6a2ea3c0f4890e36af38d3b82081a4ab41e941660aa5371046199ec12af2,
  0x4759800331cc99866000cc73267d9f00109435a2a1d3043400cc8bb689a20002bdbf36a21444350336a4190400cc544510004c11a64e2d003322ed9364c00ca9304c0004110940346378ed8d5040032d,
  0x29d9f00166d67451644d131da0b224d7c380e6ed6a2ea3d0e394c2a091b4cd34094356ab6ab0702b1b9dfbc9bd82f46378ed413588b4a7277769057b434da2bd440310d001988b635908af2bc0067d98,
  0xd60a7274f15eda236b345122d2bc0da1cb62e9a02bc00cc9a068000cc065caf2dcc61c051a297da20032b1932acc0657ba1a84aca1b06d12e1f264f185eae13428ab5a20002cde1e5d8b70abcf287b79,
  0xd67451644d131da0b224d7c3838f4e07c1babeabdc0661bafd2bced706f3ce8af0001f43566d67451644d131da8935fabf70977350b35698c0e0ed9838f4eaac6ebf4ded19dfab41b0e039bb5a8ba8f4,
  0x131da890e3bcb78129ab7b33804f821986e6936a5a9c2cd7360a678e025d3b83fb2f8e2798f2d800d67451644d131da890e359838d7c2c4359fd381f06cafabeabdc0661bafd411c1bcf3a2bc0043566,
  0xb2ec32890d000ba1644ad8b3a3d359d144d130e329c9d3c6ada94263c86e4f61bde6c923f702318fcd57b6000641000d8b3ad67451644d131da890e3dc9ece58661b8f270a1e3c4ba000f4d67451644d,
  0xcd966480002ed9259800d3b59d145913362434283cb6c878f143400d67451644d130b6d88ba12904b2f582149e3c8a226e07e5aadbc5888510d0a40801c3f98cb600359d14591344c38eadaacf11bacc,
  0xd00c11b9df0a22dd594282eadd18edd6b5823cdaa111840e352bc002bf59d14591344c76a2438f4e401ab0e35f0b372436f3576aa0a109cd3403046e77ead50a0bd18edd6b5823ca736a355ed304811a,
  0xd14591344c76a242bc322daf2d88ba41051b2f582889b850af000afd67451644d131da0c2240cb56d033538f4ece55d0990de58b600359d14591344c76a2438caf2db4e481ab0e35f0b10d576aabcf34,
  0x9b35d013dce4ee411c42f50d60b6f2e800cc58443400ce42a08d575480841000d67451644d131da890af5b8e3b2ca2d9f5811879d5b83d01030033ad17832db341986e4f5c2094ba00064b20b600359,
  0x70b835a8ee34b36b2f582889f2998d2e800d67451644d131da890e3ce8ba0b04a0cb727b1abe58661bb82099c25a829cd9552e8002bf59d14591344c76a2438cbace96e40c94284a5d9f6311b9625f56,
  0x19ac94c00019464b2aac3b520000bad3b59d14591344c768e3462242bd6ed1903e0ca1e188c11b5a0e3961ecec7f1030002c0c9ab460002bf59d14591344c76a2438cbabcb78128327b1ab1986ece382,
  0x12918dcb2175c46e5ae82e96007c28c8336733501bf3a40f4d160c55918200330765030032b191e42e8001644d130e3d175976a242bcbad39185bb5b40f40d5846d9d203b4a22873a705302bc00ca86d,
  0x5d9620032ca9d760016ed0356118af1644c38f44df8306af5f1149d22b65d28102197f58800c78bbcc733cbf30cc80100d765888521830116772f010b12209d87028ec611400d0334d38af1644d130e3,
  0x6096ed035611b72d38af1644d38f6258b4b613492143614b8c649ace142307da2730700d800191ef68800cc2b464800cd34abc48a610005bb6258b3ad0356cd059130e30c1abd7c453a09dd3765310c6,
  0x28b52d6e1b879c1238991a44561000cc2191140060b40d5846d38591344c38d6e0daaabcc286b35f6d18421875d78450409dd943600334bc584276ccd94c661000cd0591344cd134931af1d949d6d000,
  0x973acd34dd00591344ccd80c0367f98e7d2677b2c19842d0e6811b2c000cc99543800401088dcb0488b58fd2c43ada6d1132c000caf30b3db4000c7438ca9250e0031e328ca0031ecccc731c00d1b51,
  0xd4aa91bc4a1c1f0db025cd34d315b1d00692c13b06ce25f48822a1d369c64392d415904b91e2c0002ee894b800d033464d2c4b52d0032a4b92d003326452c0012c46d2d8fe4342d0e0032acbd2a42c00,
  0xcc8bb67908001058dd082c66343b362c400cc68a43800cd059134ae64d004163759908cda632b800d033442cda47a3f4b0ae416372b800ca93436800ce8af6105913346d44a1134e31fca280838d1030,
  0x12b40d5920ceb5f2db52cd04cd136c94c30096a96c74d610701bcc57c0b0704e22b91b45cb14390b3691e8de3c418888e88b44cc7328cb8c8ae0031e32ccb002da6d11344c004200c5f48822a3843800,
  0x48a378d8da31c00d033464d2c478cb0034646d1a2ae3423a1b31c702ac0044e3831cac2c10bb70b1444c7000648c4b10032d3e0b00032d3e4ac000ac2ae442ac00d18afd44a11644d38c7f28a020e372,
  0x2da020e35fdc92012b3ad58aec807131b48d048822a15146a92accb400c738897239c18a06736b6e8e132914b44d8b0b66db448ab000ac2c10f2c4b00005942d218f63e4c8da0021b31c7031c0086cc7,
  0xca6db42c00cb501431078e5060032fca92a4d133900f9000591344c9f67f040f80033acd0591344c3a09dd34ae3167d9fc1031c001644d38e1ede6c91c4ae00340cd0af1644d130e3d4b46d44a21fca1,
  0xdbe7f31779b247142c0097a79dbd0e00036d18afd44a11644d38ca21fe02d7cabd2582d03560c046d4aa921af331f3acd04c2b8701bda23e0c5d365eba025dbc0fc8b6c97724c80f941b272c198ca100,
  0x45f29b6cc7000bba0513000461644d130e329ca3274f17dd77db030aa4c498b6f9fcc5de6c91c51200036d18afd44a11644d38ca21fe02d7f5260b40d5846bccab1334921830aa50b28cf1db10e31262,
  0xcc218480001644d1306f3161d9f4c44780097a5ddbcf80010b0db462bf5128459134e32887f80b5fd4982d035611af32af344484c7d830ce9b1aa4ae3e0c71c0c5d36e809722db324c80f9c9cb044f28,
  0xdecf847a1b87ac925c8ec80c41c520abcda3083b44d17228cba0e80400b24763b484b04ad2cb68a83f1112c43600330b392c00330b452b0032f4ad210011b469178d117001134851b44c002ee8b48400,
  0x1344c6a5032acc43956f7d84ad0eb11188f9ab7d220b000330ac8ab000591344c769d73104a1456f2a000d03342bc591344c38d82d58460db52d1b512aef32887f2873a80b5f42d127d830aa5b131cf3,
  0xcc97e32c00c7b3200c011d0771e57531c0038dab1644d2c2f83080e030b16a4abbe6ffbf0b22c000cc2fe2c80014443584b1000e36ac59134a8314b014443d0d6116336590b0000e36aca83146f2bc59,
  0x31ccb340fc2a1001bcc522363d908f42c5110cb1d0f36161640d8001644d130e36a503394c49f50b00331cc98a40000c86e8d34e36acaf1644d130c20380c4ecb16a5030872071871b062c384fc00331,
  0x4ac00d8b465b91300335d38af1644d38dab6b05110c1f0a1cc3f058445d7314b1593364480038e244635644400dcb43890fc0034e2bc59134e3cd3400d8378905a6af2107c28ba1ccd433ad34b0d8b46,
  0x3a106661094d9325852242400cc5a158400cc59d4c8002bc5913351df75adf88f257654b4c44b800dc859128af1312c26c9ad477dd6b7e4b48f313654b000196c74b4004af51d9d882792c000a227d88,
  0x270a629d2e5bc00cc58c4b800448380df721644a0d8e3d395d44c514b33ad7f352bc4dded2e42752e18a1aa67c317792bac9e04f142400d395d44f7bd5b721456ed7b6fdc336b13791c2a95daa839d52,
  0x2748a3155287a1b2bac93108e21917481826131762b1c3228ca353843c004771da00c843edd32000c78c832000cc31a62800cb71561000c7b1460800d2d6f5bc005bca226c9f6216f000591344c7ddf6,
  0x2748a5491d0354d06c2147aa9aa0280637050e605fc062193843c00cc9754e000478c48791e0033262d1d00109448380df721644a0d8e3d395d44c514b35f5bf35d5b3a2bc4dd4b86286a96c5899f0e8,
  0xec3c8e5400ec00036d38af164e3448370e15ddc84a145134b10943f51d9f7dd6b7e6208f3a11d5480d4794d5d81b0847172d0900109448380df721644a0d8e3d395d44c514b35fcd44d43d6e620e8,
  0xdc80703f5fc9451daf52dde0409370208ec00036d38e32a0f6ce6e8c86244615d0ec26147963f0a800036d38af1644d38f3542570950378905a6ac1f0a350730ec2c0a8d8b46e14c5400cb9f10b230a8,
  0x38c591374e980282bc1f730c20316a12b35d595d44c265344c68870d6d6e3c9920c1abd7d09de75edc10b0037b29e14424000d8e3d395dce8a82bc591344c3db39ba02609721c8b96981ac4603034724,
  0xe4f702658d07c002a036d38af1644d38d5d3b3350380c9816a07c280984a7314d44f561190b1490fe18e2e50ec0016e3c90fd791ddc070b110f00379d7b70474001644cdeca7d951e43c003b0a803836,
  0x224c86e80dc1f2bc591344c16b966b413083440af20555c6dc036000af1644d130e3d38362a0ec0de2416b2107c28ba3507333930b350380c448b05ad4d6a503d8b4612821c80c432f6534077225c6,
  0xae22c448e440228704be4e000db8701bd0bb1112478002589cd8d12000648bd0b00362ce81fc86e84f7342bc591333532cd0dc446d1320310b00ad55dc33671b733b000cca5a2c00034877ce4cbcd4a8,
  0xdcaf1644d130ecce5043493850d1e10b3f69446dd344c80ec0033a07e24c86e84f7341644cdc155da02b10b81d7a2c448e440230704be50c0007e24c86e84f4af1644d130e3081b01091edc3815575e,
  0xd922922081266008045163000cd059134e3380dc9f18b2fd8c0032b7018b0033a07d3dcd0af0ad5572f36dcd750033a07e24c86e84f7340dcaf1644cd55a5cd82bdcdcb5bc00d8b3a07e24c86e84f734,
  0x6a5ab145750001f89321ba13dcd0a82bc59134e36310470c672fd909f1123809a8a58c003342bc59134e34022801ce09f1900001f89321ba13dcd0a80dcaf1644c38f35034cb618d01db7111b44c818c,
  0x33a07e24c86e84f7341644cdc143da10410b3558d8c00362ce81f89321ba13dcd0a80dce35d77050d5508c2a6a5ab14575000ecd8b3a89321ba03707caf1644d130e35bc42db9752c18c731cb08c2a,
  0xd44a12887f8096f000360dcaf1644d38f623b0791ca0224ca2d90ec00362ce81f89321ba13dcd0a82bc59134e33b1753f1d71198c5bc4258dcc70c672fd905ad12cdb5e3b000cd02341152cd40858d63,
  0x4f408cd0591336810b5e556f813423be42150efa7076e6446765400decab64400545003958c000ec0db3a07e24c86e84f7341644d38d929f0072fd5108dc3704700869755442dc2a65d4002bc59134e3,
  0x1440d5ad63000ec0dd6f0db3a07e24c86e84f7341644d130e35d4f263008557680ac42d7b7b655aa58d43db91e67543000af731c3640676740058c2a10dab58c005d4363c8ec0dd6f89321ba01f6333a,
  0x7e24c86e84f4af1644d1316310b55dc0084018cdedf61149458c003b0375be2458f7b5d75edc16300330ad575001433b0375bf3a07e24c86e84f7341644d130e34000801d55d782b3bca52c1abce5f4,
  0x58c005bcaf1644d23f64117706348927c7e7f143000ec1644a0da240dcaf1344c3cb627d9f25bc8f29c9d1158ddc0f100036cea2407c591344c3b14358cf27d8a53c5f76c0423b00050cec0dd6f0db3a,
  0x7e24c86e84f7340dc4d130e35beb158f7b265006540801f205556b3900c67b3904d630032ba699e00330acd95000ec1644a892b10dd6f3c4fc11836ce81fc86e84f4af1344c50df6630086349127f64,
  0x2a1a06327c84c072fd5108ce1704360011207caf6309b02364634916300007d3dcd059134e32a10001d6b03104675a00019d1c06f42d9d000af1644d38c791ca0224ca2d9195000f13b059128fc11b3a,
  0x58c00ce2b73c4d051b6ace7353c400c7b32cc72d00f2e5181251800d28cbce7353c400168ec1680004c36890371644d133966b7440834f3b00089321ba03707c59134e3ce93dcd0363b04a75cf158d95,
  0x19623684003f3960dd950da24c86e807c59134e3cd18c2a27c84c07544233873d680000dd950da24c86e807cf14f7342a0af1644d130e334076dab3563af0d8f642467c01d51400e1cf75408f20e5b44,
  0x32f3589321ba03607cf14f734ce4ec4133d2a059134e3682f46327ccf807cdd51618e1680003f39689059135d70dd950db21ba01f2bda04f650ce016addca1bc676874a32f39cd5a000076221a168400,
  0x128f1cd76a04dab6a4513c4003b0375bd000da24c86e82bf3941338d41904e0be70cf10003689321ba03707caf1644d654f14f7342a16332f35ce4ec41350681904019d2f9d770c4a4e0ec001630dd95,
  0xd78426400001c3689321ba059134e3ac56bbdf3703138412f5cf73e58c00caf30bd938000ec0dd6f4000789321ba059134e33c5d75ac0cce504ce19d3c4003b0375bd0002224c86e807d550d9d0164e3,
  0x544510300e5ad90000ec0dd6f89321ba01f1644d38d003c53dce0166ada9ce4510300e5acf1000ec0dd6f4003689321ba01f164e302155740f158c4a641ab6a4513c40089321ba01f55459133383bf68,
  0x36f63d908f7d8d6246f1358003b0375bc3689321ba01f2bc591344c3c77b6413d631f67dc426959d12b68cd808dcd51d40233c4003b2240dcfcac44650d9d00224c86e80dc1f1644d38f38059ab6a739,
  0x26d2b480082f98d70ca63098e214003589e0dd6f216f1cd05a89321ba01f1644d13023410f55473503b4b021631198d59052e38db0005a0da24c86e80dc1f2bc591344c3b16f3c734d01464f65032f50,
  0xce5fcdc335c2626da89b36c940031ec1cdb0032dc209b000d6890372bc591344c38d6f215f629c9d7dd8d10b70cd84523c9484f9312b3404341214000dd6f3585a0d8af2908527af1cd19036f503837d,
  0xdb84a1c765d70c4e0071000658a963000647452b0032b196223d40054588394f10008535a24c86e80dc591344cce7803b000214d61cc3689321ba03707caf1644d130e380e0229c9d348c71dc792518d,
  0x1699089321ba13d250d6278851cc591344c3c471020070318d2c4a780071000943589e16a24c86e807cf16413d0218d29c5913037214731d5fa109550d9d01e8af13496270f52f92b728e058c7075dda,
  0x942f15dc1624ca2545ca58cc20d800250d62788516a24c86e807c711e4375458939437000eccd41f0db6a04ce30ddab1699089321ba13d1644d02007031552c5d06a437000eccd41f0db6a04ce30ddab]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x460b031836bc962d9cb628471000a02890ed9cf316800e0b40cd03607caf1644d38d3dceaf2129183f1d711b965825005b36545bd7285830d640dc0007caf89321ba036168d6214751e89427837cd13d,
  0xdb2a96c9ab318c4d7eabdae5d1c06f6885a1c7623a0f3d458f41a7f1fca325c0f3e5981cc854dcb52b63702c002ed942140046d1a1cc73003316687300037ba321d03824444607d460685913019db0e3,
  0x6142b28e5a0365c0aaae1cd2a4d13390071000bba3a8f428730032dde32e0487100036dc8591280b38d6ee18370003607caf1644d130e3cd340e09460dee806819c8518446f22c0460c33a099620400b,
  0x276b0200774e7fe18a03a18f168001644c0da530982b135add7ee8c87721281f2c00b2bce3aa4c43da5e43813dbdd3e185a1e0973a2bfd447f2847116800cc4bbccb2c1972fca82dd7c2cde07196e7b,
  0x2c00d6b75f1c56e81362dc1064b379b1198315764d9611cd221cc00cc59c1cc0002c362bce3e1b62d44a1627932208e5ec45dc071000261644c0ac4d6b436d7ee8c877212b3a02ce316830147565c335,
  0x47770022c45443b1c024146a925000d44a12140007d3d02c59134e39f0ae01cbf54424085c11cc000d85a1cce83af6716800168240db721644a0ac4c07dbc144e302c2a3db350693a1342698006dc40e,
  0xd8b3a02caf134e31693d2509c63751214a29f07301c0628d8fcd40d1c45a00036dc8591281f1336f021510ec2414653aa65e3109c0005a07f3a4f437d8836dc859128af1344c2787d27603d7c7321604,
  0xd44a21303729c4d7d88502ce39f37b200864f407019510ed891448aaa070abd9f86c23c808e25cf86c5e848117cd58236984c5d8ac70c8a3108a14b41c4000dc5a3cc5a0002b0db721644a07c4c2c037,
  0x1307142452145e5dbf70a9aa81c2af0990f4f5049787100037d8b7b16836dc85912b3a02c1f2bc4d38d6fd4485d7ca29f1e5dc3361c4263a2af6279330c8e480710016f0db5f07f721644a79770a98af,
  0x2e8c84591280b0d81f134e3dbf70a9aaf1c2a80c051d59b65c33506808dac710007116837d8836dc85912b3a07c4d4f555023700ec52146a6aa070abf793c8370005a0df620db721644ace80b07c4d,
  0x2d70cd96a14770ce4af1644dd8b8a114df1cc0002c362bce3e0d6e654851c4000df960981fce93d02c36164e3557360216a5c04a16051e3c5a0033a0d81f1644d133721285a0dc26095add7c7179437,
  0x1cc3f5c0086347d276031c4000dc381c7625bc5a0d87381073000370e071d896f168f30d846d5b3502f960981fce93d410af1644ddc008544217064c2fec41cc707307300037e582607f3a4f4080d8e3,
  0xe582607d3d38c0b5c0be5a80cce7362bc4d63473e0ea0250d250d8cdfa031f89c00064b089400037e58381644d130f21f49d80c730005a0ac59130370e33a697960981f4f40b0d84d38c71d88f23cd6f,
  0x2a37e27c8d83c5a000711644a0d837118bac805ae582602caf38cf3e0ca829b7e168001c4591283638c0b5a85a0df960997003339270f33bf83270001682b1644c0dc386a824ce87112836118bac81c4,
  0x3f0381344c2787d276031c4000dc3638c0b5741307f6acd6f21644a3f0381344c5bd95e005a000370dc000dc381696fd89950dc001c459128360dc462eb2038c0b5ab36e58262bc4d270581698d1cf83,
  0x128133f16a0e046cda9cc805a1c783a80d2df8a66354327c7e80c0b0005a0dc3607ef21644a3f04638c0b57413a7320dab355ab360e0af1344ce037e1c58d29c8029a03638a41c4000dc3607ef21644a,
  0xcec1a0673ccf73eb8c381343306c4cd406118b45db059000380cc4c2c0611340002c4613000cc8bb5c446000360dc340e000ce33a574370000b07c36000bb5c81f000e31644c134af07c3602c37bc95d,
  0x192d429c00cac64b4c9c0000b2348d000bb9c88d000e93ae7e200000e033130621845ace339ce81d1366206dce77f52d9471274903af641cc0002c711c400cc8bb9c4710002e0bc3716800ce335ce73a,
  0xcd873ce9ca05f500e033130611885a78738ce44dbc8342007123478d448539d208749328dcb8c069200001e2f8be49323b5a86ce71c21d7c0a3becb2c009c440a7c049300330b40a70009c29ccd27000,
  0xd65da29c00ceb4fce335ce6f8d408009cc072af924efa40c500d8379806027000beafc935d424c00191c520000ce334ce73a02b36168380cc4c184621cf4f784bd2fb5020352d9471274eb243641cc00,
  0xd42c2d80098457179aa1303a2d400ceb38c6735d3c9cd64a82b44c2bcb42700014c32171d72d00002cae2bc002ed732b800184630dcad000a7d105717b1840c4c6083a189846a4a80035f0e83a00345,
  0x2ed5b3800002cd657426368002ee57358000c8330d8cd0000b0c43007cb500009be00acdf3601aeacd6e0cd338b87391647327015075a8bb2ee0e55c24ef92d4ad130af2d85e32073001a76b44732000,
  0xd64a70c8343c6f2ba4f1000320d16e3c400cc8bb568ec0033494382d00530cb4375c351775938f3a05b50729a90a0271604355766590c3394009434d09827d40e30000be0b342b8e0100426af5f38000,
  0xd3b593c8530c9d73a800cc8bb954f2000bbcb25639400380e53d4f2278e00000bd0334394463b0f21087d2775fd5a0311cf50000be0b40cd0463b0401083fd7f566a447058f1d34f20002609c1ecf750,
  0xd3829d34f214c320d7436945d3a4e90000b4127ce0c421185375ce92fcf5549c1084e9000bb960f50000703f6bd34273a40002cae3941f1842609c1e18b6dd40e9d1759b2cae0000b3a89127ce5ce764,
  0x4f4e348297deb1162f73d938be2f5cf9af7044219dec25381bfc452c89037efc7d9ccbe4471c19e74b2019c002ed6d3d8002ed693d4002b8e93a40002ce917c54e0f721845d118e90000b3c557ce738,
  0x3a80c5f11c54184ba7f202c807722b583a80002cea2b867118e9ce4f2d3867000263c45f1855dbcb4e3a4003a8e92b8530c9d7d64670982707b5019c0002c3214f43174f5cddd7d6557ce42a3bf38,
  0x68da60b82f0f43669cda2b871380d2214fc0000b380e0000bb9cce00000b19ce3cd8083d4f6144ae0006719c003806719c0002c672787d274ae3a84614c320d74380c5d17c47808ba7f3201dc8ad6067,
  0x950f0000b3c90e00013ce41a065c4428003344c0e8b5410fc1846304d5dce509364e8837834190400071381064240021479418002d44c0e8fc04f390681998b50694580982f9843d7a5e2e1d04000b5,
  0x42511444000db39440dd3a03daf511001ac6a4ae059100034e080b043c00cd734337361303a2d4730240a01904d14bd429a36990f0b82f0fc4b7b0ba1b8c068904001a36982e0bc3d69cdad38b043af2,
  0x7302b36cd7342d4cd1303a4110f1845518f727b0ba160c06886e425e944413ce55d3a0d983783419040003668c3d69cae444000e8cd2d50fce41d078b06941b0b82f0fd11d1759799cf1b90f0015d,
  0x68d1d003322ed6c46c0002c7d274ea118530c835d0e031745f11e022e9fcc807722b580d4002791145c0027c91d9111000625950f1410f000400e90f694130673943c000e840189a5d134f0ac2555d0f,
  0xb2c49110f640cc3e167c349360000b80c89240cb7f335d00b529d2cc8344124443d9334d000cab301acc076533000648952c0032b192274a800d132029ee447748cd467ce6bc47400228898274badcd0,
  0x1383cd7a0714874add1b851a4024952e1244a6924e000ccb31a4295a50b82e00002f3b2d6e7cf0907d8a707c433d8094df396b0dd09827d413800338d38d29f0074f76b37427d3dad095370000b7dacc,
  0x4deb7ce5acdac272dc0002cb5125d6d0f671383cd78ec81c52add1b690074a54356d2547e92664b72dc00cc69456c00cc732a4143001244a6924a40002cb529d8d4d07ed90904d9f6d8d38125d6d0f67,
  0x8274badcd0694223a4f2d87730a3500880051548088220003a0d51f22889d8f643a88e1f0b73a8004a92c239342dc7c47c0002d8d4d07e2d4a7d90907d936c8138d20d01d8772dc1f9f0433d80703d79,
  0x2c460e83518c34108a73b33408862160f601e7c3a4a5cd53319cea6b2e40880029f486026ac80a62953629400224777d8e90000b118423b3340d06329c3a0d743d1051c811b01d1d3ab350334822889,
  0x3c800cd84c0e80acd10f0d8ead17592f50a3c85511dd768da60f4f20034529ca81834e118b0438253c8000d90945c22118a53a10e3a74e3a80002cd63a4005bb83418a50015dbcb4e118001802208800,
  0xcd4530cb4375c5d3d40c3d85810d643152517cf135952ce013d38234e9c32fcd6003832e925c807722889d6125003319a525000e0348853bd8d47c0002cf547400cdaeacd04c3c9a8bb165bb8620e4ea,
  0x250d6529160b14e34dceb507282830d514e000d640e31551730284e00010cb1593362c40002dbb4a40002dba49400170530c9d7d64b63a51dce013d3b365542947cc82b8d6358003589e0d4d60000b,
  0x42d250000b3d90b0000b394e50032c6fce50000b394d6000b614c321734375f5935b34d03826b1259413805823d353dd41cc314701bd4322362ac4e12ac582c488000cb42c883876322000d18e2ac543,
  0x2287e2d853170f5809fccd8a111c354d134000882d9abd381335b35dab62ce13d69382dc3360211d42c4a0f852560e50a8213cdc1292cdd64bf1167c37d510009e291382900002e174e000395550fc08,
  0x2f4b179f67dc55160f53d80c4d0002d87e229346ac4fce1a40bc4210602298d27dc4f0000b2d81f6af3513cd2284a65ff70cdb793d75912845560df13c002db8313c4f00201808f41784f7ac4f0000b,
  0x1ef588057b230f6000882d9abd381335b35dab62e09553cd8d5fc9e13c890b0f50035ad6134c83450c9180b37dce1a40bcf537f831f601808950f9ff0b00002d340c82c5604adc8f52e80c110f63d400,
  0x196a2544002d9abce1a4e0918d8f912383d12b64d64664d1180032b7b534000882d9abd381335b35dab384f782545553d42a084f3704f6289183d80013ca138118001abd3813dab62d475ad14f42f48e,
  0x335da8e551c26dc2afaa0c55840034b257df243bd5b396e85800002f2356c00220b66af4e5542ace1c14f5a4e0b59198bd56c4a5613037f83b24414c0009ac421066c4c0ef4c000545341795b0032b,
  0xb0003d88835b352d9abe0b4ece1550a8217051832d3047c890af83348ef0b02c0002c13c2c0004f2d8366af35ce013d39a44eb6a0bc421056080a7c1f7631f1610a82b588c52fdc30ac00b26cde0562,
  0xe0b4e13d115551f13c00220b66af4ece13d69382dc3360211d42c4a149589c3840bc4f000f6220b66af4ece13d690d6cd7820b370cd8084750b1283e149583942a085c1460cb4011221ecd4e3590af84,
  0x1042c0004f220b66af4ece13d2f466d142c3d9a435b35e084a444cb3980842d001491226a114e0910b000d39554609f244899af58108d29b230398e6003823818d3bd1800391dfd110002c3d8882d9ab,
  0x6912504f35dab923d4cb463672284f000882d9abd3b384f5a4e09250a8293d84fd17597102c199822f89a6110b12b16c5d110bd8a40383c6cd20b0004d1ec1049a0004fd64882d9abce1a41982c4d1ec,
  0xce13d01c086903e5904449413da84f0bce6d88f3291f713c0013c882d9abce1a40bc2ce09523580c4744ad393d02125cd51132d182282b2474b84876398000b0882d9abe09523580c4744ad3b384f408,
  0x30a707a42f3d400d1466710e60002c220b66af82548d60311d12b4ece13d02007691250a829cd43e14964112a93084fe04a40bdebd146e7484f00270dbb59290000b0882d9abe09523580c47452cd74e,
  0x2f4be7c42f107103c1184c191c4e6c0b000e08d2d88e08c09144a6c4c000e09929f0d24600013c882d9abd3b384f5a4e09250a42c6a9523580c474551282a3d40847d170adf1b14c270cf600381399ea,
  0x4eb59d15470a8e67109a2f44ae20883bcf34492e3d40013e6c374880000b13c4f000bb9d04f000b6221ab35b3804f4ee0b356913dda9250a42a0b15201c080311d1295813daa154f53db45d645b7106a,
  0x37b3bcf38c0f3000420fdf13d800e0836cd413d3b6a0b0260953a2db3869359d150b0f83f69c443d76fdc336abf6e4742a0bc4a711682f4f50038242cb6ce1a40f836cd413d3b6a0b02669c440fc25,
  0xce3450b0b669036cd53ada825098f501c08030f3515474742a128e6711582f4be3d8883bce461c88003820db3504f4eda82c0953a2db38693450200c51d1d0a84a399c4560bd2f8f64c0f313e6c374f3,
  0x14c5cd0cf316350068270834f2005f40cc0200000805d139eb080002db40cd436574530c85cdc9a71104742dad4cc2020020000263bdac04cf300025099ad69c473bc002db592d1ab2208800382d3813,
  0x80003d740cd436170372db4d38d186b02504dad69c4738c00d011804c1a576f3175180033538c20460001744e7acf5000b6cd4802bc532d05cd0f591742c3cf5009e6098c2a200002db3543c2c0d888,
  0x1742c0d81d0785f6b420000e33d740cd43614d1dcd85c0c9d77b0372d82055f3946029b91a511c2000340cd55746339460000dc290ab819c03fb15e970c6f460003d740cd436170b63cd5da781307820,
  0x4611b3741d1341b5459e3af20b33642745900350d3cebb309d2436446c001c48d4189762504355180000b815040032b195de3c80002d1b1cc00cd806bab35cd3191cd043c8b6201a8bb2ee0e4205705e,
  0x1785d0b0362210b3cc4316130d433d0781b98f66080000682769d300034312853594af4b8001307316052d0d250002002b37cdb35b83342d4cd130730e83f16052b93723cb390d0632f5a4ceae1d5c59,
  0x70003a3623d38e63cef0003a2d42e186e469739074da003343344c0e8b5167452f50a68da60b82f0f436119a73bcda43b4e164003344c0e8ea3f02e18413697390645900006cd734cd820165252d92e,
  0x2735978dd3af7cd937d1e934003500691b1c506e4d8e25cf6003452f5e116400cd0cd1303a2d6ea165a8368363a91d0d3450e4bd1445411aed429e668c6e3db8762c1c06daa43b8d3bf83dfc9238610,
  0x74f2159183753dc81511f88a4b1557e0e121875480681141c0032baed5500364df47a1d60854400db0ebd92cc2753d00335cd0cd08338ce85a0e0adce54e188593d81bbc8344d0712350625f934e000,
  0x334334b50e8581483f477723cae4184342f7396915597b3a3acf6544dd55c001c48d4e0975540002d384e0002ee6d4e000cd734334b50804c0e81cce33a168382b538ce757538621cc16164f614abc,
  0x3647451590000233433473dbd57dc0b5ce33a16838ce54ed5c175841bbcaa66d43406aa89787015e6658800ceb3402338d5c1705b391cf70583599985715859ac05058400d429f068506d8f615d60,
  0x5bc000b96a2d4cdcff391cc230994f288507ac575d1604196d627936389528800419173a187af48e5b400095a56c0d158106d44e22898728800d80713a160003391cf57d41d008d6008c000d02d6916a,
  0xd14bd4281c000cd1cd641402e2d73fce5eb15d74581065b589e4d8e2556d00334334732d4060bb3fce56a28b45d64bd429a36b96f0996053f5b28800d67450bb3fcd14e6cf5b143601c4592749e15ecb,
  0x1531840ca860b4e610a2439bc095570035928957220b4184af28800132f218d57000a7d105e132f2188600d8a20002001b35cd0b53341cdbf700207355d625902e28b3f5ab390741e53c1b6c2f26b96d,
  0xcaf33cbc65cab31cc31e2ef325c4bc7616cd3ddb12dd5bbc6d551dc0043e568010005814b435c000cd44c4955718965bb1a85890f5bc00c6735ce33a2b49cce41ad43452a16200125c64363a91d59345,
  0x9c350140f604f4e0a9613d800cb32b19730ca9b510c446e1d812ddb1ac6c71961000735933908cf6110f60001c08006bab345bc081cd70cd564ceee0ce33ab86e258443b9c44cf0015500002c0100400,
  0xc90735c17b3a325d190047b7544b63b18955fc001c5734197b0008de4c975cc00095b01cf436c851d48713a0ebd8d009e895584001cd70cd1643db45d64bddb90a0f857158011673f12001000735c164,
  0x19699498001cd70592700f05025b4e439b009496000735c270590500f339094266c14f58496110960007315ee856f245c1645fc5150c7145ce8c966e5b90025895dd60e1dcb849293a452625800ba15b,
  0x428000702001aeac47345bf70020735c0016a2ecc42701a85b004000702001aeacd16f020735c33559370dbd5400496d17592f76e4283e15c5649859358271233f6b94fd6c713a0eb4027ad8c9500400,
  0x480d5def5c11469080000244c0eb34cd4b50054a52c2a09339069306983d68f3a0e0add3c62784bed71ca77c1c00335cd31101820070012d90ad0d2e14c4adc310596705606a16c010005e1756b0d853,
  0x3a82e3686118b3fce815ce6bc074201a434bcaf306f5206b541c7203753d05400075aa027354d25e1c48d25c78d687f39e0022ca37e12a350c04806900335cd339ce852158f24d0be1c48d25c78410d4,
  0x301a205400118361303a074f3694560f4efe366be0c9236800438e9d38a300345027352d42e3686118b3fce9dfce5ce0741bdb2f20d020374eb4377c3d06900071234f425f7f080000704c0eb34cd4b5,
  0x738203acdd0e2cc3849d1a01500331604680032b196c00e000cff390773ad5cf2460dd4f551c807e229f84b07535486480451a01c0004c0eb34cd4b50041c054690d8380d04628cf336856155ec2e86e,
  0x6b526b838000735902e2d73fce43a16052187720d16a97955ce81a3ad4ed5e6f9e8e125c98402cc3d34f0702000334cd4b50044c0e8151cc581483fdc8f2cfc3418d6ace73ad5c175281d0734519b6c,
  0x75a56c160344de41845ded891a0e83440053af206c9800008cdb6fcd0201cd640b8b5cff39dc33a53b570841bbc9b5a983406aa89787015e661a400080735902e2d73fce54b08c1ace8fc0e16008c00,
  0xcea6653b571585705c386d450d6c713ae7ab30f42410d34400cb2520e00005408cdb6fcd734080735902e2d73fce77000423074695a898344505b6eb78c57c817458038710bfde8545ece83766b08c00,
  0xcd734080735902e2d73fce7700054b068d15a9a36b8de44d603b75a25c8e60cd10033909f591cd4ed5f5b740715baaf3acf4158579e8de0033500415dbd4b02073cdb345902e2d73fce41a08f59d1420,
  0xcff3908023d64d1078695a89837850bac575d16039ce9146a1c7c1b054005cc792846c3a40002c6c1b000caf2acc0658735125c6c85e1f2646c000e83766b39c0007759695dfda4de0002305408cdb6f,
  0x8cf6ce86b258960033a1cd709c03c1401a5842515c491af6e2fc6b0032aa62961ac6b0010ece74e08c0005401cd734131255283a5c0070256252d0f0902a6a42000001cd7342d415dbf36020735902e,
  0x49719c603a2a1a915463611ec6086e688a800345ce0ad2a096001700e8401846269533d0f3abd33ecf754068380001500735cd020dbf70cd80852c735917025b45d676e158570e3441402000073cd164,
  0x77190204c55c3a10061189ad69738ce896260605ed3425800cd42307736cdc4c4943ac64090e0363ab4516c6ac38962a34e344a2108e73687138055a90df284f460c3800338b91a511cd10034513170,
  0x6d41205d533a800cbf33ccb1ecab302ef2e5c4042f24f6b8020f9dc1b5d50f1695c85139c00c7b0237800cb7033680008c5615d7b978eb3755134400cc3062a000cc30b2880008015007340e33508c1e,
  0x1cd7008001cd038cd56408c1e074a22a2701403cc14d1db8ea6c34e06d4e53c6b2fdc10e000497701cd70ce33a3694ed5dd03781ba9870aa0431470a3a9dd26cdb3a80002cea3a8002ef2dccb315b0e7,
  0x5735cd0cd2d80101c084b85e1742c0d8090741e080c804c090005e1766008000cd4cd4b85d0b0092014b2701a0240000735054202587349570dbf700e35916f6e1a85615f0e59c150009605525dc36f,
  0x50809003500691bdc471d480900334cd401054b6334091ad2e2005e1742c0d81d079ac3201300400334b64b94a1785d0b0363cc80740800033152480000cddbf360e10b5906b0005d13b4359c530e000,
  0xd58340d8620bd6a2b73a08c0907407cfc2d164150294e5ec1b45cddda9514f4d91fb20d21807e08602800133342d401d58340d8620bd6a2b73a08c090744d06f3dd4a681c76522415000010274516742,
  0x5c0a0033a0573daa41bda86b1c48d25c782835a86c7f1c06f4ac80350d54806b001f87e88b2000045cdd36551135801f8867e06b003315e84d0001d06b7106f52d5071c80dd4f41500008133342d401,
  0x8cb5d582f0d02d5ab3f0db3a02873d5c161ac69130ad188523c81c19b4573b4206f710280056050af00915c6b003342d401d582f5ab3a0d036cfc2d08c070204c2b4620241e0286bd15dfd09e1d7148,
  0x344784312f8110440000750d4a681c48a22765b30c4d3de0060be728660003a007340251d1541cd58371183009426691586b43d0dc000bc345a9abce01c000010b83118462d58095ab3a0240000734,
  0x16052dc8635a81cce33a0c409d5d0e0581719818d433dd1759d6e681c48a226cc0240000542520061980002801cd00c0dd0e28f4e0b83118462537560d16ace866d1759165560475b50a680635ddb411,
  0x2845a0033a0041ccd16a6935658044e18e8d88e01b0a1148000b8315ab5607000007340442e0c416d596a05800ce33402408d5c161687300431d58340b46b058001182d0701100001cd04c0e8111cc3f,
  0xcd009dbc081cc164395228c2e0c41cd5b3a05c343945818437165425301802400d4018d4b4f9a07122889b30370000902073cd801cd03705b3a0711d144520bf561105a1c56e3a016003863a3623806c,
  0xdcdd365517ec7e0dc001c506e47930dc00cfc1d184620601a0577177c1b738150033daa76c06cc42c0180033404431007560d02ecfc090781d028070200c53c4c06c61188b0da81ad0aa93101600001,
  0xe84c1480842c2d0002f5a816000090740a007340442e0c41cd5b3f0d02d05873d5dd00544cdc336aa14e06f6aa981a1c26615c18140371b858374d99a1fb4447d05400133361c791e4f901e46c16000,
  0x73b3d1306177f529a071d9489024000240a007340741e0573a07016d58300b437130081cc44168715b8e805400007340e83f6ad0b04f4e01c08031475151d084556f03700015ce816007560c01ccd1a4,
  0x1cc0d0544cdc016140482933f15857d5eef058001cc0d0574415c4929f3fd435706827741b60580018462d101500345d3f500680d00013d3b6a0280000734028090550e28f4e06c2e0c41c5373acd80d,
  0x5c061188401cf530202d0000102809cd00d058460704cdc3360211d1cf5714564742a8ac04bd105729ddad40c509e60058000e97018dab40c60e15da0700003409cd01513370020730583c0f8a405800,
  0x18840055ad694736ab43d1407021d0bd14806b3dbcf3e183370617b45cddc94d960151add7d1f9fa2642d0000102809cd016ce42d1337002073549d039456145d72c759315cb0580005b3428d0e02401,
  0xd5dd0dc2a61cee80255bc901d060561444375ca42c4a71c03c2fdc3777200c517c94d9ade0f832b926431000714e106385890c40013370aa070db8573e01806000ba00956f240581e07401cd03a5c061,
  0x160006adac18031000160040a027340b44cdc3360214e1cf5706f6a0c450122702903915eee6a2ea148dd366670b4001c437627933845200065cc079286b60dc000b44ccd80102b345381606f6a06808,
  0x56f240b4460c43a13370cd8084754e1cf571441b742a8daaa61c01adb8180f85712f056c4529c0da377253643937ab7bb8586a09f1faea99c4d274f4165984a11949e4006000485314d63e16400196ba,
  0x94260602d1546347756030470d818000185c073c6718be03a6a9a56b6f9610420f582689f124c6e0b4000e861101a50600002401cd00a0581843b3906d4dcd80c49416000160040a024a8cd2e80741e,
  0x2252d0602200065cc1db9f8c40600005b3a02401cd03a5c07301c080610e28c23d3861188400540c69320d154d149171602244c1500117d2c8a60348e3858000710dce2e4c52000095c07305b3a00734,
  0x2e80255bc901609415130081cf70dbf3a0073408857124a429c3c6c0583a325d1a684011e21d12b18220004cdc071d19065d589dec58002e856f240973ad11d6d143c6c1b2587521c4e83af2532c76,
  0xca648918fa018004153518b28ca648918fa198002b0ca18462b78aa18800192d51880019065b58610032d404590000b39c580001609415130081cf70ce809004221585110ca4db8b10f0bf77698c8022,
  0xba00956f24058260544c02073cdb70dbf3a0073408850120a49c3561583e15f59ac1b1cff4306858938062f54f7829614b5b3a325c98eb9a10021c7744a7a2e2c44a10c165071b8664212265d2f18b28,
  0x56f2405826dc33a0041815c44db8a7424e8c945294458317469a1001d912b18620001306a60730c5148000544ccdb34474081cc51592e80255bc936f05801d1320d15093a325d208a224760612d06000,
  0xc94ebd9f631a4cb400761dd128492d2e2c4245284305941c6bb7d15184fb2a6481b0ca01800430fe92a4b4d46c000fd3f8611ac001e08e848690007138037198000181513336cd11d0207314564ba009,
  0x6a058baaa31c4e8374eb4342100015130081cf36dc009007340190e08d52d394d084e515b6e2c759315cb018000544c02073cdb70dbc16ce80900734ba15bc9006475641446212ca4ac03e15db1198e8,
  0x6a109ba8e83750d1348a024000841513336cd11d0207314406dc36f05b3a024181984b3a0dd292700f8396c6ee3ada8436ea0600001815130081cf70dbc16ce80908850120a49c0560f8570e5b1bb81a,
  0x2400e08882d958024e03488537f7d29845dc18d024002d958e0836cd413d3b6a2202c45c2b3a38402400cd015133360180943b4e06d4d0180001815130081cf70dbc1602401cd021060572936ebb359,
  0x80f30241800015d0d651282100006058152d801cd00a5741c0c40d07818000151744e59416000b60c833025ab05400e0b4e04f382202c2d9a40db35da8260243d129a7477360314742d1f111170af72,
  0x20a4105a4b933ad5d4e06f6a080dd366670600001815d0c532d9a45700108022620f4354230800002e0608c0032d0036022000060574314cb6cd037e479308000018152db345c01642c07060260845e,
  0xdc008291521041769001000062d8182202017822098f36b009024000600622020178b60040a6b01e09f5008800057435704a0800006006054b6007341744ed0dd65705312039562ee6a2ea5795fdc336,
  0x4061004cdc02e0f2700e6ee2903e10759cdb6fd0dd65a054122ead59a8cd7406e6b0bbdb7e2ce93a0ebd9c090000b3b00600334004062d8150242c1744e05b43081d614c39120e5562ee6a2ea5795f,
  0xdac249c359e2c1a098250f83b4cdbc7235b08c003a4e8c94eb1e36323a108451208800004061004cdc03c0b8a41075628b0ad003e0ef19c6270d1736bcb4e261b76cdd06109bac18236d032e85406000,
  0x45233114cc08800196d711400cb72ccab30cc4651901234d403ae2b1b5dc0f44182a7bb28490cc00cc93f0c80000740cd53825d8e5dc79211750ac000040912418ce8061004cdc03c0b8a410756cd76f,
  0xb7cc2300001024490633a01840133700f02e29041d5b35dbf6b09825d02e856f240f83b9c359d1736e2c2a08823150ba301a21b9cf0af5b3a3253ac32a92a0250781e46b5e48e390830ced822516,
  0xf04cdc0a41040908849d5818cd73ad340900001024061004cdc03c0b8a410743758481535635b3508800004061004cdc03c0b8a40f841dbee856f2402449d5b350633adac1a089b544d75c9423dec09,
  0xbf7202411bcaf3d038206aaa5101b508c1a7b5212c7146c2b000010182fdc8090e83f1541811825099aa6b43d7adfdd15abdb3420c02479a9b1b822000010182f02740e0b566ac3006000004060b840,
  0x2735d00b50d964dac541cc1a0b83d7af45d65e61b9f13029d7238b0935b6f02e00001cd42bce8221336fdac1ad00090d8060bf7215336590b509825dc1306d960093866f0e82082e000010884ccd806,
  0xbb560c0337ad68d643b16b82040c10c9cfd6c22000715b8e80ec000042e0182fd58300ac260973a0884cdbf720244b0f5ad5805a0403298b52d1759ab433000010ac260973a0884ccdb70dbc060bf72,
  0xe0818d583a0c044131bddbf70cd810742a80b833d675b0fd4406811003315403f00352d433d06c33000010e84cdc071d809d2782b21875b13791c02e003325e02b000010182f024221336f0af3a09426,
  0x1044060bc3b024180b83d1003011745124e0e0ce8060001e4922875ad607b231fb1240002509294e811400005ab0d813d3b354e84000001099ac3cc13d38364eb350b800004220182f02411bcb40,
  0xd6c11000010603a13336dc36f044060bc3b09825ce8220244547745d64491443015073d59e6cd46edadf1068c0a75c80935b6f02200001d64090db35d58441cc2e4e53ad6c4900013068e65d9f13082e,
  0xd5ea874022000010db3502b59da81ad42509800e31766aa02200001024060bc11438a3d3b40063560c0110000b060180032c6f818000010182f0473a0943b0603a1336fcd822d00100c941d481ad6539,
  0x274de0bc303e44948f2812932598b914102ca64891cce15800cb4ff140002ed9b128001244ab48490032d3dc4a0031e3244900286a091a0c000491194723b0bc00d6436cd40a5382206f5009e60038c5,
  0x105dc1b5d57143c301695c84b145d915c0000409118061084cdc0410476ecd822474511cca412d33cd759426e856f24c972645eecdbf04418721e27c808c340c0d075a8375bcba9633ac8adad2c36ab7,
  0xcac64194bb34e7504a715680200d3e501725a4eb17c518ba2b23e14255791d0b8471074919400c001cc1115db5075d06f0580000b15c570032fccf1eccb31ca8642ef305c4084e8025195a010bc9674f,
  0x5f802b9403048594ce2716a2500800cb464cac9085375b9ee6715c73705a0032b190658ba2b5e48f2561416400cab2d2ef2c19065cc06d1d0cf4f940068eb8ac913767cd3cc37641200332cc72dc7b2c,
  0xdbb360891d144732904b4cf35d6509ba15bc9325dbde71c0561601a3676b00ab7274058537500800018e81eaf25e442dbc4c0140002c02008002ef2accf2fcc332cc71ecac642f1dc1b56c0227101005,
  0x3741d6a01b6f2ea4e8170149f1f88a898084b0991e8f90bc3048c4a4c9662e45040849ca32992247338080032b88408002e856f24c944cdc36ea99c61c0ddd91631e8050000102446018421337010411,
  0x1337010411dbb360891d144732904b4cf3bcd719c63594276f00ae7cf0579401d321bc74184015823ad03dac0800800c80b60e84cdc05f1803429e70bb36e01b04cdae856f24c9726ce8daadf4fd50de,
  0x2cc1200331658120000102446018421337010411dbb360891d14473d673500b4e5381b034080080002c0802000cb465193312ef30051d57343d0f0287725f5c9699805f144c376408000010244601842,
  0x202703a60008000040202809118061084cdc0410476ecd822474511cf19c6359426e856f24c95172904bbb36fda81a064d9d41bc941a8375846b260ba84d6080e1f49dd247a40c2f0c0f948c4a4c812,
  0xdaf461cdbc4cc1a3ac24014030000b00c0300001008260973a044090183a5c0420b4401cc4515447d649a2eb561b8c0688080000104409018461084113370cdb6e47759088511cc020294e0481b03750,
  0xdbaecd65093a32500c124e53ad18cb228772e11c41d935990500c0000759068d94f36b04852371a8136ea04800cc57c0480000408133700476ed6409426e856f24c94a4cd91d12f6f00825ceb3500d64,
  0xce93a068e6dadf10b98215184e24120000100c02117590204cdc011db8060f8730ef360251ddbc260973acd436dac5406933725c80935b6f012000010204ccdb70dbc0209b3aba01156f2402406104a4,
  0xd19821c56e40c9d31b6502000be584bf1822c8abbfc0300001ba01156f24018020204cdc0030ec45d676e0f812d1975c977b08c02000010480300845d6408133700476e0183e1cf19c63360251ddbc25,
  0x50714e10625c170480002e1605c00133700476ed6402ba15bc9009c9517364dd31e133920f89b0936c9b0500013370aa2a61c01200001e0b40044090183a5c0426ada91cf56bcaaa11f19be31800d84,
  0xba01156f2402406104a4dbb59048331c72545cc7053650ac4bd261332d1e340765101717c12002a8b18e405c002249d32c14000010184100808133700476ed64a4043360254606819d433d2c04b17c12,
  0xce802e0b40044090183a1082d6af5611c1900002d02e80455bc90081337004b56bc819d334611175c9423dec1200001048020204c04340ba01156f241c56ec94141d42b06400004020204c04336dc340,
  0xb4004b3a094191336fcd810504320693905c3bd4b5bd6402000010644cdbc12ce825008105041acdb404e432dc2e80455bc90061076ed67521c4e8c94143accb47b65d8c7617c1705c000041209825,
  0x29f46d49435d5cc145911bc120000243b4e0241828f40044081301004b5611c431cdbdc66f8c6003d1871d94140200000402024a30204c0410ed3818d00110184117ca70cc71d9414048000080200001,
  0x2054030000904402438a3d3b400600801b5644c431cd29c66f8c6003008000040243b4e0241828f400184217c4c040121c765050060000101842133360233a0093b4381bdc0410476ed38090605f]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0x80b80476131ec7ccd8b701400e0b4e04f3829c2a0a4092b9ad2d84c2c36f0136b1440742c040000b01004003332ec040416901000cd40e4e90b145d7314bf70c090000b02008000bb56408000022d806,
  0x4f823827c0103a10a02b907d1f843d910b2400e03df64d93701000e0a7c3834e04c04017350394742f361451d01000e0a7c38004d3813ce0a72b9b610d0b01c0fd353adaee84cceb56f24c94052d853,
  0x14c08cd80c01506025170380f014006b5ac3b8d27d80f0000b19c1f1700e0000101d8d210090000b01c07000bb9940700003004020181610053108085c10b030211788838117440040140017c600d0a7,
  0x561a8ba9d612008dbc38cdb70d1407adc09decd721189aa393308998740b0000b7d409000af57f350200000803018160842c17805e09ab0c41c0780d3cc050000100803018211781622063109701010b,
  0x122ee6a2ea0236fdc3360e0a4cd4414e9a402c0c0500d342b79900b0000200c20d6745d2e1e27c0d0000200c066904017420d644e0df916187d278f486df9adc0c000020180100da41005d0803913aee,
  0xdc34501eb735009d2f7b99c8635c811a2a87f8c222e1d01c00008030180502c532d05c17f43d645d0b11dcd80c45c353c43103c0401000004e013d06212f1030000080301801014401744e081d656039,
  0xb0f30c41a07b50010000080600c0451b82d00056ac5d13820759580e45b122ee1a9a8c42ea3c008dbf700e0a4105a401c09d2f1322a6701c00004d0ade64024000080100c06690200e6ee561a8ba808,
  0x200c060134e014401744e081d6560391201bbb9a8ba808dc3362914e1073a6900b00003008060134e14cb417343d645d0b0f30c41e09f5001c00010040000600803013825180714cb417343d645d,
  0x140001003018021005d138163d5d656039122ee6a2ea5a008dbc05000020040600c050134e01dab02c5d13b40081d65635916c489401b1a9cfc40c13c008dbf70cd8a4105a4ce83f5134702667c4c04,
  0x30085d00c0001003d0c030000100853010000140201803004046ac5d138f5759580e448bb95e6a2ea004000074000400007820140000c01008060100514cb417343d645d38c2c3cc0a5740100005,
  0x200500c01d400100001d640100001008b40040000c040180101cf300c0001407078050000501c270200000c020b0070000301805011ac014000040217004]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1.refute 10 10 1023 63 1423 68 0xffc000679d3000036f4800000000000006f4800000352000000d480000000000000000000000000000036f4800001952000006f4800000352000000d480000000081000000001080dd40041000010027ffe0651896900f7ffe0c7197690000179ca9760b50000efff1658e8d0000efff200ce980000a000000000214852040400c7235d000400002000000000200000000014ef0f89000eb7d847f7e6fffbd01cebffc9000eb71cef9fc9000000da17c7c6fdf0003db1b877000000ff7ffef3000000ff7ffef6000000f7ffffff00000000c36100c3283001f1000286596406484000084080046950c1050900404a98008080000004aff8cfeddf9e606e0000040a000003700e0030100a6900c31084282003cc44000800000000fffffffff5ffff210407029d1800ffffffffffffffe4fa5bc70e00ac200d30810e8434 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1.cert (by decide +kernel) a hF hC
