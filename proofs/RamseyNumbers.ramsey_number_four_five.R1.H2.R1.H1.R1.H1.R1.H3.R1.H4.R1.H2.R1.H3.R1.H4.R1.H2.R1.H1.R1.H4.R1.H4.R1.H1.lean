import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1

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
  0xc370e000b14bdc4c3400c1c40c3000c1c3bc2c00bd52f3c8b1bde85bd800c1701bfcb12c400c1b05bfcf23c800c1f05bfd2f4bc00c1f06bd6f6bd400c1f06bd6f5003010070a0030101b090030101708,
  0xc6400c1824c6000c5714c5b17000f24be03c5800c1c3cc5400c1c3ec5000c1822c4c00c3af6c3f0dc4311c4800c1b07bd7024bcf20883abe2fa83afcbfafdc4400c1823c40002c4f24be8ac3c00c2f0c,
  0x304c0eecbb0004bcb13cae5b94002c4f26e31d0031ac6f08c65d8c4f15c72f9bec00c18f24bdff7f823be400bd52f3caf7be6fbbf2fdbf9fe7f800bd6f7c7000c0403c6c00c0407c68002c4f24be89,
  0x9d59b002ec1daee6119bb7d30002ecbd701c1f024bcf22c706c147666aee60ef77faf608c027fc400fae9a258466cf4b7cf300305bfc761d800c0706c1f054bcf22c4b23cd30a18b200304c0eecbb6ec,
  0x70dba08eed05a963f916c7a7526d179aa0758d63000b21d92f3c87f3fe4e81d43c7800c1b02c07074bcf22c6890f83a7100301dba090230fdc56dc520ae18bb400bb301c0f04bb802024d42fdf634cbe,
  0x8a890f83a7100301dba08dc30fc280ae096dc551101f729c80631f002ecc0f04bb8d42fcc03567ac7800bb305c1f012c706c0b03c10b21d92f3caee16d83668593cc22a243e4c43a4c19b7100700ee9,
  0xc8000bb303c12ee350bf9eb23002ecc0f04bb8ff45e7ac88003cb07c052f2c702c1b1ebd822a243e0e9c401c03a69c36e823c7c5ac8321003064bcf208a078a4460a609c8000c0b01c1f064bcf22c6f6,
  0x9ff1003c0f9ccacc0415a8f80000c0707bd7064bcf22c5fe08ef77fc3e0f285005cc00dd18000c0adb674400bb0f2c1f014bcb1c0b06c86ee08a89a6c3e0e91840322c8dc401c03a69c36e82316b20,
  0x3c8b1c1b02bd822a243e0e9c401db5c7e9a1705a7ee00002ecb97063cb02c1f014bcb1bb9638018567063c8ef608a89a683e0e807711630020080000c0b012c52fc1cf2c1af5c8720bddfe746f608c24,
  0x4bcf22c707c1702c0f0458eee16d83668593cc22a25b54c4283fd174c2243f9169d4f3002ecc192f3c8b1c1f05c0b03c1163bbaf608a896d5310a0ff45e0016d83668594c2243f9169d60000301c1d2f,
  0x3c8b1c1eee58e00008f3c805c169fb300d502b21a25b50f83ac8af93cc00c1af5c1d2fc04f22c42508af77f9ff0f03e730036e1b60b3210029ac80003c92fc1f06c0a9aba4250883b101ffa6800bb306,
  0x3cc01bda0058c3e0883c80c2b8204e100b3bb87d1f981c8ac467130b2d9ac8000bb303c1117bb8ff3f9169d600003074bf012c401015c40f1c302c1e019ca7205072000bb2ee46100c8963002ecc052f,
  0x30e4e60eca8a45cc9000bb305c1b07c04b14bcf2c0f04c08f3004057103ebd8220f20308c402ceee0a0ff45c2b6e2081396372056803209d49926998c8ac461530b2d83c8000bb305c192f3cb07c0702,
  0x9eac48499c4c056b2d9a1f400bb305c18f2c1d2f2c701c0f04c0b203cc06014017103ebd8220f20308c24709c3035b80a40c7144e100b3bb8992699845a7ab12126153015acb60c99000b21db021fd82,
  0xf03e70e0308c24c81c2035b80a7241f49b361999a99ab2a291707d002ecc17063cb074bcb1c0703c1302c80f301805005c40faf60883c80c23091c270c0d6e029031c5138402ceee266751f47e604fe,
  0x8f53f57e751f800c0aca1705a8a49a002ecc0703c107e3cc01bdaee461009e89900306c07074bcf21f43a3cc01bd822581178187e002ecc1701c1d2fc18f22c4b21db023cc01bd8222cc06016ee71040,
  0xe83b1f82858e00266ca172cb10c418505c002ecc1701c087e3cc01bda000a0b3bb85b60d9a1653089099002ecc1706c07074bcf2c0f041f87d0ec3a3cc01bd8222ceee81842500992685b60d9a16530,
  0xc18f22c47da240501801712e40f16370e0308c24709b80349b002ecc1ef5c192f3cb03c12ee0eaf70887eb2d1840163819405827a26400c1f020ec43106141f8001707d00302c1f06c04f3006f60887d,
  0xa6f1f46000bb301bb801a6cc0357224c000c04f22c49b3cc01a6db5c7918002ecc1f013c8b1bb89b0faf94610058cf3007236d49b003012c702c192f3c9c401c03015c36e82382607118f300301c1d2f,
  0x26499000b13c92fc0b07c07062651809822746f6be44e004400fa12a1c56022b326400c1f06c04b14bcf226d180f03e80e89b2c23014016e1c3035c86d85615c2b829180012f2c70126ef94613071005,
  0xb2d40581415867a46000bb307bd7064bcf2c0f04bb8994603abdc2209e00b2e0650561501609e8990011846000c08b13cb01c1f064602509822746f6be401008400f03e76003011b8a3c0a15ab346000,
  0xa6c2309207116327145307e8f60400b9701c1cf2c192f2c70218c62a240501801b91c40a0291003c8a6cb80dc31bc23091c2031c57a4560728f4c000bb307bd7064bcf2c0f04266ee0eaf7088280a606,
  0x4c025098220e1fe746f6be6bb0a82c004021003c0f8507620100c566dab3c7899002e5c1f013c8b118d18264621f5300f83fbe4280a6291bd81005b5a6f1e4c000c07063c92f2c7027100700c0570dba,
  0x7a06e1b800c1f06c087d26518606f60e83b08aca26400c1b014bcb1c1f02462e408930015c41003eb298100307c052f2c518b9e9a0f807711300030100402a6918002e5c1b07c04f22c47d1886326518,
  0x886cf10a06800316fa240386b7998500301c1b073cb02b952f2c43c0883a80c23a24050eee92647d0a02a819b68584206c1c1306e174728ee3d1206b74de60340e72d8100301c1b020902301805a7228,
  0xbe2faa26fc016fd6068a08efe8398100301c1d2fc18f22c43a08a89018052647d0f20308c24605b807985a71e81c58100301c1b072c6e54bcf2c09810e822a24050f20308db8078240183b2647d17472,
  0x6da1606c1c130507146e7284b176a403a873f9169dc6e00307c07064bcf22c70208a89015817103c80c2370c402647d7200d6da000ae081384ba1ec403868a918500307bd7014bcf22c706c08220e83b,
  0xc12f60883e71005bb41600c076e823172ee405190a02a81db57005304018a985ea9047a1cfe45a771f400bb301c1f06c0ae54bcf22c703c11810887dbba8901406710400f2e980c23615b8405190a02a,
  0xbe422005baa2499172000adb705a96a1c681ac478b98100307c0706c092f3c8b12645cbd9811b8220f9c401c03016e96eaed090161f4f3801bda5a8704c6811ea41b800bb301c1f06c0ae54bcf22c703,
  0x6de870bd81002327be3119999002e5c08601862866000c1b07c04b14bcf2c09811b802ba4400eef9088016d40900dba08e890fc9917209156a01c8738c58500306c1f01c092f3c8b100c6e00ae91003b,
  0x170090319b74aa06dc6b0a0358b847812021198500307c0706b97024bcf22c46e00ae91003bbe422006890fc99170036e8230918181db514809c798514c2a7019805018664731785f1c5f387a2e04047,
  0x1b802ba4400eef908801a24991705d1c9856d59a0a20011e248b86b61400c18b14bcf2a2823089b574028802028144666800c1b07c06e5c08b14bcf226472175811b802ba440a28230eef9088016ce89,
  0xc1f06bd52f3cb03c12f70883abba003f916819405827560400c0b07c18f2c052f2c45c2646e00402ba43b102f908a890fd81a28236cc04616b41c63115453749d00246e0012fc1b07c06e53c8b1c0981,
  0x6d829a284ca1c500f001018241b8631885c8e2eb05c157041c7a1e91999a002e5c0707c1af54bcf22c6f70883aa24050ef1108db8078010185c1b8627a28a1404c0f063a1c7e8e2b8198177a585002ec,
  0x586f70ef110a981bb842501608515f4fe7557c00bb307c1af5c092f3cb03c1181bdc220ec3abba1661428819405819a585419e961002e5c052f3c8b1c1f06bd702606f70883a0ee1661428c4423a2405,
  0xc07072c52f3c86e1885c0e83bbdf110882309289014060068a0f1610a9b8079e857e060ae081396057c00b97024bcf22c45dbd86e18c621720058e12a1c7ebac4b05e347a46658000bb307bd702c0f04,
  0xac0c6d9610015f0a49b26c00c0707c18f24bcb1c095fbe4d57100700c0570db3a271f0f423090f381c457147d07e8f35400bb3013c8b1bb801c78c0355b5c88d5003014bcb10140171160002e5bd706,
  0x81c290a84585dc51341fbad85002e5c07072c52f3c83e57dc4014470fc5c6046e1d2f918c620a163c7e09bac5513e3258c00b96308b85d60400c0707c092fc18f22c689014017103c13a0e70e0871423,
  0x919b6cc03710be34e7567000c1b01c1d2f3c801bd82266806017117243c0fa0366c00c0707004060143b101c966800b9707c07063cb024bcb157d610faf90fc6e18dc401c03015c36cc230928f58cf3,
  0xc78316d601002ecc0f04bb901464fe45a7746400bb3014bcf22c707c1b02c0f0457ef9bb9c461403015c36cc3d0919c848f33f916465019ddc9002ecc0b063cb014bcb1c0f0457ef9bba0045cffa1e12,
  0xfe8f84804615b308d85002e5c1f01c192f3c8b1c095f5843ebe49b6140111c3f171811b87418e8a00db309201156090a02a6d617c784dbad85002e5c04f22c55fbe49b0046e18c621723213eeb842d1,
  0x2c7024bcf2724016d409a243f008d557ef926c6e18eeb1885c465850b5ba00c0ca29d26dc551443280631a561904466baab70d84f83e041202d00307b943a0fc5d17a3180400c1d2fc0b013c8b1c1a89,
  0x1885c7240100a890fc2d8019c614471344f091816e87400c048c9e21540b7482d002ecc04f22c703c11c90055fbe6ee6d409350bf0b6e46d0fe45a750b400bb303c12ee2fcd42f8d39d6e4002e5c1f01,
  0x94194be0001d700bff03c11855098eb5a466b879725439e2e7000b25c1629adc9002ffbb0b2c02e5bbef0602d290ef462af1bcaf361400c16ff1d475002e53cb07c1b02c052f2c4d557ef926c6e18eeb,
  0x1d7000f83a7100370c4401ef9088056e8238242a7002881c62ba46e2d1319d51ebe8e638e7499e64519ae4ceddbe800b9703c12ff1d7001d8621ba78541429e97cbe079996716bafa002e5bfcb26024f,
  0x738286d62b041ea1fda36b2621fc00c16e5c0b063cb014bf072c4b21d83e0e9c400dc311007be422015ba08e090a2071886e4c6e7404febe87f50d459324a3d87f00305b9702c18f2c052fc1cb1c0f04,
  0x8b8477100301ef9088056e82370dc50587f199e3041b57342811a091fc00c0b06c0707bfee54bcf22c4b2c003a7143e710161762e11e8700c07be422015ba08c61b361f129c38c98017c628bc6e11209,
  0x17009bf28711d811d23214c557420900c236cd17002ecc0f04bb8be34e75bf000bb2e5c1d2f3c8b1c0f040fd5f1b8622645cbba8c6d0558c6321d07f2f8d39d6fa00302c1b01b97072c52f3c83e1743a,
  0x7482300dba0b4000b55f1f4f31f400b97014bcf22c706a242d3555fbe49b1b863bac5845dc471403059b3a1c2358d1700307b96ec4bf01c18f22c6ee57ef93fd170a2890b4d526c6e18eeb162fa0fc62,
  0x801196d9b80347d002ec4bcf22c703c115fbbaf9582890b6003f9166d47d350bf9d42d002e5c1cf24bcb1c1b01c082d3555fbe49b1b863bac581885ca243f45db51f402026e4a1c47604748c85315607,
  0xc1cf24bcb1c087d0b43c0f8408382457d6184a8708e8900405019b226dc31b8631885c0340c6e1c50a85685aeb14015a99c10709b00306c0b014bf073c8b10b43ea24010f15f70c408382301406091b2,
  0xc1cb14bcf2c0f0457eee3543e0fef9670f3a2204350bf3f9169d4d4002e5c0707c18b1c092f3c95f1b86217206a2405006f6712000f202a1dc308c240ac0e6e2128201e02c4ba99c7140d5002e5c0706,
  0xf001101d801026a3dd11584e1b863bb80a02cd6306eb70434a1cbe34e771f400b97074bf06c04f22c70257c6e1885c0b4400f03e83a895842309005018016c87d26db60a0d46e21407854a982d002ec,
  0x26e871a02eae42d002e5c04b1c1ef54bcf2c1b027f823bddff102850083e0f00173004091bda242ea3403ba4620a82c83dc213050046ad26c00bb2e5c0707c1b024bcf22c703c102d0895fbe43ebd802,
  0xb6efbc15a63988b4af14727d26c00bd6f7aeec516499002e5c1f02102e918a0fa3450046ea1f400c1b07c07024bcf22c45c2655f0b42509822746f6be44e004021003c0f9d800c04a3c4b1f7216e2e4,
  0x368e098e652d9ae9c02e0002d2cb00bfcd85ccdb98a611dcd4000b21d4762f98460e4e638c2976562dcd300307c142d2cb00bfc754c89bb5a475e5a556159b5ed292139308c31e25a26c00bb2e52cb00,
  0xc06f5c08b14bcf2b96ffc0f040b475c003e0f04000402a25d8ba4263d022c84380106218ef77f9d10328f0b02a1385612dc11f42ea1e04022b326450151dc0469f1763419aa126cbf2f8d3ae97f35275,
  0x760002c52f74dc1000b13c92fa1d9c00301c14b358c00b946357c00b946246400c0a8f45c00c09c145800c0ae935800c17074c8d500302858d4000b13c9b626c003c92f8187d003028383800307c1706,
  0x9e275382e400249aed0492400c00b290ebb0030092649000d550141839705ea16a154e1e660ae800bfc791e400c00750b665a1400c13039e21600304c0e7a83800bfc777fc002c52f70dc3000f24be08,
  0x91e450030091591000d5644cd516d3485679faf75b967003001d42d99ef70002d9fa7e003000b6d3b4c00356e4859915bad564400355ff4ccf8aea4932cceb92166456eb56f5003000b6d5b5400c0f04,
  0xa154e32afa1e67e9a2523852e426fc38400c13039f2fc003001d42d9a268002ff1e2fa0004c67050356eab16f559d405060e5c17a85af7329a99faf500304c0e759f80035567539919154759c00c0075,
  0xbf40057e45b55476c1917fd707ada45e97e2b6ba000762ca6a5f800c00b20b6625e800bfee55f97000313c5714c30380ab19c2718458150a4d657eeb45c56760d40a07d3550150141aea0e4cd705ea16,
  0xc5038c6319c25170a91635050131630a09b1f4293559c03815bae9d6ec57159dc705d8031c3bd4e1ae94e6564959e36636fdbf88b516e422c00c00b290afe001ff5c0f87ae4963495bf649000762ca4e,
  0xd657d19716c004468ab5ce00302a35c5000b14bdc559c00c3f0c3595fc742ebdb13c57140e318c670945c2a3504c0a6eb15c56515d80382f6ed4e000b14bdce51400c3f0c3595f4671d0baf6c4f15,
  0xc01a469667c8000a36f5c770f0baf6c4f14c6563c2715c30380ab180a0d5c4570a706489b1e916d56448e205ad63ef1a018f001956498dbf71e002e5177110002dbc2f50002dbb2efa3400a9aad16649,
  0xb2c0303c10fe41ad29d105c94002cb0041501b4b230015fc770f0baf6c4f14c6563c570c0e02ac60290a0d563ea416a2b1931e89b21c898f0002dc8b22000b21d700b4a4763b220002dc832100075,
  0x1da769d5152349395093002f63f80c59c28c4f141f448c6563c570c0e02935711c8725a9326c911e9fb24003002c82d987260002d95f25002ffc0303c10b21d7231dcf6989224bb259d10a9365763a57,
  0xb444873a490498fc929c8af1116aa404800bd8fe4040c59c28c4f141f448c570c0e02ac60d5193248985aa91704551d692549911ec9000c002d9926400304c0e7795000c99224797a24cfd45400c0f04,
  0x759df030d81097459c8b925723a6fc5e95854d5a2e98f738001d65f63c000b72322c00c3f0c3595f4671d0baf6c4f15c5038c6319c25170a916350501302826c7d0a48b53815759df0304215d67b2e38,
  0x77ec58db1eae9015025fc9b244cd2e63e7451d4700304c0e749d000c997a7ff24001a3c862297c001ac591a1e677c00c30d657d190baf6c4f15c5038c6319c25170a91635050130281f429356cbbac15,
  0x9916e97efaae90540643bf8cb4272704800c13039e727000b21d70090e4822a43002fc9d109ae800c002d98e5f0008bc90acbf274424ac002f60a313c507d5971570d19c30380a8d41404cc6563c60d5,
  0xa29b81001e85e901414700302848cb0031dc3c2ebdb13c5714c30380a8d41404cc6709c602826c7d0a4d53591645d1957c127385715945705d803815030e86eddca754e595478a49a2b11d68ea878d70,
  0xf1bba4c1aa485f192a8738004bcb174eac1214e002e5c1b02bd822184728a6ca2686f1c1e91c000c0b014bf063c8b166c230168a66a1714006a3c01bd9470a2906d81c51c00c052f3c8b1c1f0201805,
  0x6d81b071ca77842038705380d7382f82048a9e3b198627a45c16a2b19299c832395e6124ca32891e3aa629f2773f55823253230002caffc02614891e988fd24c783f8ca41a4424c00c1d2f3c8b1b968a,
  0x4645a7a1d3003028a19a000a2180648e060002e518060002e517ca200057159c124c00c24cbba1472308c00305c1f06c04b14bcf2b94b2c0303c1001bd82766c230168a0f83c4c82217461668060a206,
  0x1f42970e281080e704567641553a9ca60a2192a853800bdb13c507dc33111c14e538002c52f72e28002e5185e300012c770f0baf6c4f15c530c0e02a3505013318c648c0a09b06c9307309a706066a26,
  0x304c0e7bb1000c0ac495c000b63b90c00c1f051d7004c977296678ec00bfee560180000d539cd85f9aebdd6e2b6855eafa2b40004b1dc3c2ebdb13c5714c30380a8d41404cc63192302826c1c06f09,
  0x38154bab7a4a9948aba5dd79bdd0a0002ebdb13c5714c303822de30a6cbbac281c3110a8d41404cc65631f4d57fd80c9aea8e0fd19ab77a44890c59b02ad4880e055f2182990be57c7a534250ab1109,
  0xa71404b15c30380a8d41404cc63192302826c1b24ecb539632b6eb07070c447d3548b4257a42a1f7c80e671450bc42762496bd7e2baf75e57bbf15854ee1b793b42400c4715354601ac718daadba866,
  0x87df20399c5142f109d89244828a34199a5a66f735cae5de851e5382615b55551a0c98002fca4953262e3be0c226000c0f04360d79e2e300076b8e92001e3c54d5c84718e12e001d378f1dc3c2ebdb13,
  0x481b0708c24dd378f111c2cb4252e87df22600e671450bc427604b92634601a59a01200109c770f0baf6c4f15c530c0e11d74de30a4120a8d41404cc63192302826c1b24ecb539632b41c1c3111f4d5,
  0x4e000c07052d0b40031ac4b15bdb132b70e0e31004b1907b091c85b1cde842400c6870c5098c34ad003070e898003010087000302b281c0030fc5315c331d0baf6c4c280a438c647d26f180a8d413050,
  0xc31558d55b5844e109d81f42b74c00c0acf56c00c57130e310bec12c641e0a02a26cd403450aa1550030216c598914e00318c4314c311935870bdb13c641cc2471a7138000b44e0d5c3cb400305c18f5,
  0xbbaefbc24240a44b52464688920661bc67d5dca599c7800307c16ffbb0b2c0f041d700bb8781dd32b4a4246a63994a52867c5609091e4200303c111b46a78c340049d2585aca003028868300313c5315,
  0x4e4e79c2d8000769c671003000b6669980035577282f799c005c0a5c99836a24291c002cad890800c00b20b6d2294002d10263503b2b0d5eafa3ed8f9648a60c7820400c1f05bfeec2c875c00781dd32,
  0x4e000b958661800a36f5296f1bd2f2bcf200011b3fcfe60f0da0083bba4d2e2ee000b29364d0010d40a50bf480bb8002ca5094000c3f14c6563c570c0e2fa99ad846cfb9c2d80030fc531958e711f49b,
  0x8d400c52f6c4f0c07319bed9c95c0e77dd3000b40aef6c4f1476028c301c35909c6710bec1207963c27184e29c7a29f1ad4e0c5f574c27a0c0e191706ed9a2064799d1a692f79909c6a2d8bbafec8186,
  0xca0000b58561400a8ea10872300138c442bbdb13c51d813b0c070d6426fbc56358ce57bb800c4f14c67100481ec27180340b26c280ae83760311204ba41e01425700314bdb13c301cc67158d62877c0e,
  0x26c7d03628aa00e126a7cb000c5315c330a1c009c65cc73f13ca9d145c4815a34cac00c0404ca8002c52f73dcf000b14bdcc730006018560efd34af81e7295ea426bcd20002dca32900075c011a69665,
  0xc6315c255f46634159c845ccb10c27cb431ba947c8d02c372e3fb2fc911f47a7ecb8002d178bddb1c9efc2a72f000b4a36f51e2f15ea7d5e1b1bdf2e0002d9f67d003028472d002e56218800012c641e,
  0xc00b21db03c12e5141322ce618ee7c9e4eb2a66a9ed49566532088fa05a06799d8e4b300303c13319ed5952653524005614894f3100309c630c35917cb84bcc0006218ec444e40c2bc2af60a0892281e,
  0xc30d44090313b1958f0978c8922b245ea437fefa1e327bf1323ace62a87c4f57e52659678bd64c27852eb070e715b2e780481f000c0f0448cfe9d614003028519e000b29ad490002d2cd3200301c1f05,
  0x291ffbe87839a816108e3ac7c00076944eb002e567ce6000d5bde685bafaa14bd00050c4f14c30d4409037604ec641e63955c45e3c60892287ccbecac8ea109c21670cb6780e15c4baac7c00050c4f14,
  0xbf09e36616aa102140d41f000bdb13c51d813b1163b10c572cc6412cc10307b09c3155621e3c60892287c8e236baaa8158310340b720cb7784309c0ecb61f77c481a86c071e089de540acac917a2f643,
  0xc4d19072331ca5770e351304e351d80a82b56c7d1087c0018ec45e3c4012c5315c32f6c4f190787c0ac9b1f72c03561aa041126341f000bdb13c5319c40120798ec448922b15c31d813b2c40c7c46e67,
  0x35909c6710bec12079630a02b7604e4e1e3c46830c5d309eee19b23600a21c69d06821a65e73490240c7cc357a6bd7e2acef8594985079278d2003001d64627800c4012c6314c570c78f1163b2bbd87c,
  0xb10822080046718c429c7a06416a264e000c72f6be40a0b8d2002f6c4f14c6710c32fb04b153581c424d226d320355b0a8d41323d8a1df0381c002f6c4c12c531526c7d0344270d3200314bdb13c301c,
  0x4e04c06f1823082208002d2f60a713c530c3504cc5710bec9b0480d8a319038500781c466eaaa07d57d63199e9adc5a120568add54b860c781a22f22a650a61183c917a2f6fd90ca47fcfd3990494e81,
  0x9c2f8ac64c871ea672206984501833faebbf5411f18f231392ecb729cfd39cea33292208001da5b3f40083a7e29ca6998a7000761d65623000bdb13c530c35050c541c46710bec9b0480dc641eaa309,
  0xbef19c43180ab09c289b048d40701d0341a1411945aa806c824e09a199e92ec002d310c530cbec9b06c120371570d32bdb131f41c57d19c641e58f093504c14228aa00e4e311199e9adc5a122e62099e,
  0x2c70200c0ba29c00cddf000b13c9b774c007054505945003070fd9f000f24be07584002c4f26d555000bb34b130281ac4b1ac6f083310a0a92e003027010a000b13c9b333000348290a313c3315c5316,
  0x72c4760471196328bc00c1b07c07023cae54bcb100aa0ba4400eef90880177c2714c52025b502a890fd181a06b886308b830184476de0abac46145e717e2f199cb7a80f8bc008b232199e7003014bcf2,
  0x8be30890471a205884460c60284c2488400c1f021003b53873890681ae2e8c0001c8738c47300307c0702c18f24bcb100ae914c52a80091003bbe422005b5a243f461df6e8238bc2ba2a096dc16119ec,
  0x4bcb1b9402ba4400eef908801a243f462a00240a6d621740036e8230ae096dc55059cd11e30604271c46b8c5ec18466bae3216221003072c701c092f3cb0600aa0026e91003bbe422005b5a243f46053,
  0xa2241ae2e11e048084689000c06e5c086100ae97da1a02066ae2321622400307c0b063c92f2c70100ae91003bbe422006890fd1888473154538268c08c096cdd000e210005b1cc7300307c0702c18f2,
  0xba4400eef90a022005b5a244a14e2481dba08e2f003063c92fc1cb1c06e500c3e0e9c40040cbe4226de8a0d4234600d74a24178718ba2400307c06e5c092f3c855024020f83abe43f8c45d1c9f3a8011,
  0x81e2100ae91003bbe428088016d409a25b300e240328a748476dc460d6026cc00c1f02c07062c52f3ca2100ae91003bbe428088016d68981c236ce24030476de040d607000b1c1f014bcf2c0b0688402,
  0xc0707c1b024bcf22c40100918ba43b102f908a890fe210a0296d4098bc736cc230902aa29c066007050681adf387e2e040476de870bc0200301c080301dba7daa00502a7000700306c1f02c04b14bcf2,
  0x408fdbe97a494e985a330018460efd8bc002d0a5c8902638d127a07bea21003001d64881c002d1ba694edbddc0001a5ca668be9ba00305c1d316d4002619f8c5e76cc0026314be713581300094e09000,
  0x2f8bf40239c917a595662ea7e83a70299f9001223a72629cf88e400bfee55fd7f00074191f98d400c4314c3f1b8a014262f9c4cad5810a0a9c309119c619f84c166d459b0e3619ab7702212fd8460e2f,
  0x47c4314c3f1b8a014262f9c4cad5810a0a81670c085844812955c619f84c244655f6cc5a8ce9b7ba358ab1119df9881f900310c530f05098be7132b5604281674d611204a555b519ab77e5c05fe21,
  0xc4d605570fc6f182b59f11c4a1214511a2870c080581474d0a0a9f909c2f6f0118e6cc8ed308cc737e40046474ade3b00098c52f9c4d602b59f78f11a6e1f1cc718ceb71d23900302a8233003026f1bc,
  0x2fcfe47a3d92000c0f049d6775d23d0030ac6498462294645a1be328e400c09bd6f4004b8bb34828c4f12c6b1bc20ccc6555c402a7e59f26161429c306046115c10401f771ca14dca00314c4161262f9,
  0x7e71867d55ba1bda43119201074c2fafe3b9464800098c52f9c4d602b59f4c0731adf6944002d1e314c520a428c4e39c2b192619f1cf117e7106d5551c2e67ceac464466cea816a2bc871e22f25c8b26,
  0xc53105844626167582f9c4dd367f18b31f95570fc6cad020144282a945191d23b6cc11169bc7542f14622ac06a9580026314be713580ad67d308cc7394400c4028584531482ac4c70c290ac3c18c6f19,
  0x70656119e38e47396d198edb38ac5a8e4001c0027d85996c00c519fc4318b3098be713581552b5d395a578ed301cc6b7da5600310c530f262f9c4d602b4110610a0a9b46f02f95c002c4f26d1b4001c1,
  0xc6f08333185559fc68d65842909e093cc5411809751b4044100223b7666b9e4001484f32e6b000f24be0982400751dc11a480002a34b1372870c290ac40bbc3c180a161c649867c084b829148539201f,
  0xa48bf852d4000b46d71e26314be51a692f7b54a08beacb0c002d102a48f9c9c8922245610fe232ac00287611833f692003000b6d4a1c0026314be4277e710c4d6074e560bc4f8427b0030fbec98be713,
  0xc7ac70aa093cdbc119d4b0ed4aaaee29645b5502224ec38f273b00026314be5b52fd8460e2f408fdbe97a49616ab0e8bb8002d1700a898c52f9c4cf3c4161581556d647c99026a1225f97a5c5b0bead5,
  0x468a0ab22fc82fe618a00009f280002d09f282f727c005c098c52f909f131695f8a5b5b5247c988665592488fd5eafab0c002d098c52f909d5f5831367f18ba01fa6d5504310b31f95870fc6cad6d464,
  0xb3ae857f10c530fc6ef9c4d602b63c888279ec1fbaca01350a3b0187b4ec0002ac43148256111b182619f4663116a22be427c4d5f8a63cb3acc7e5605570fc6cad6d6eb13c4d958ec041eb6f1d45c2c3,
  0x638fd230f93b00057d197e714c4161262f9c4d605570fc6f182b59fb32313b0160525642852115d470c11021ef28235164a00009867d198c45a57f14be7133b0598a42909db43b0002619f4663116b18,
  0x585c3024ec152357042a13d0a8a0143b0002c4f24be8c8d4002d30fbec98c6dc3be713c215502410044ccc631a359196d59f584a08eea8c466b13f21192280510a8d42ac7a09c88512fa2d611838bd02,
  0xb551e404fe950ec000b45c3266a1a75f9156c0feb5515000b4c848bc9722c98fe47915950ea95800c0a1785c00c3efb262f9c4f0855561040ec1184559dc1024ec0030fbec98be713c21550431b3331a,
  0x262f9c4f1bc20ccc619f840ecb32bfc4515000b4c3efb262f9c4f1bc20ccc619fc6917554d657d196d679584ec751c511a097702a074090810a85e9ba8def0504dc7864672568985aa9170455a447664,
  0x6d08b1501f0463b6d4bf300ee8f54b5314a2ab263e0b69725e1e65c0012136efcc9e0e2a8aa000b46d56c5ad7e6c2f7374ee2b20e3b8000a4276d279002f9c4f1bc20ccc68140210a3cc2a77000c3efb,
  0x484db698dd979394da6e320001d66e9b800c002db5e5e000b4295b563722916d5280c86c1915f9ff5d57a320002d0110bd9fc60cb0811926054118a0aa1c3c84086d02a85e5c297226365c000080bc20,
  0x4d800c3efb262f9c4f1bc20ccc619fc69170801374c2b7e5dc4542f320cb32000c3efb262f9c4f1bc20ccc619fc691704dd30bca5410200ad55045613595f465b40aa17136cd971c1114c87b6345c326,
  0x1d8759bcc80030fbec98be713c6f083331867f1a45c1374c2b770209e5f94542f6d02a85ccb134d657ecd55561971c1115c3428c822cbf300ee4d8e55c8ac2b0009fa0e528e5858e5000db9f94c528aa,
  0x5c2d3ae9864172039400080e5c72f6be42e0b8002d02004f09ca89fc4c280a501c64cc74d557e71467c982b710c602a4741135b0f45617ae91957ddc0bcdd32ef71349db3685691b04d5ed321a939400,
  0xa710c602a7e70f5850ac6c188e4d69211545e1757c102b1d327d1d0b82f32c4db365c70445395a4bded53759563664aeafd7fc96aec2e000b41351d27d5f466347b4e5375a6bdc9d6c2853213539400,
  0x20cb2446474004655fadb11866c01984fadd050030ac649867d3096c733b800359c52b11904444ba8dd0d8e50030283cdd0030282cac000b14bdd2258002d1cac28d2c4f196d59f0a155020704b8bb,
  0xc6cbbc3c350219c1352e25b19154ee1c32a6f43211d9f0a505046e6c460116ab41923f6d55f8a71e5c0e527da4bded5990a1404c02fd8460efc4d9c1704002c8761d6df938a4226e2704005c57c83936,
  0xc4f196d42e3331b2ed2e25855020ee0a155031d3c3c351c32a6f4326704767c2941411b9a011695f8a711ad31e191703944d8fdc191f2630da85f9b04dad5301c1000b40b8d2c4dcac28cc0a155031d3,
  0x46e6c4570806b416a294744d7061d0d90a82cc330ae38e63f5fe923917a2ea596419260d910b8005c247c98c36a17e5f1365255e5355c4dd3e83e39000769620f001708bf20bf98682c002d1cac28d2,
  0x4b8005fe92279a2638a5474002c52f740d20002e09713c76f6028bb00306094250002e0b8002d0d2c4c280a4bb4b9cac2870023195559f6d42e3331bca80cc3c9674c550d59c6f4470c8e53b91957d05,
  0xc6f12ca97f192b461dca294c26389e7280061cc0610ff4d9a23098e705ca000761d65d704001d8b2b65a2000d76968561c0057f2a165f4c4619af97f4758460e2f3f4c247400474c24bb2047400b9587,
  0x8444372800c66cbc2b12c3b15cb71615c43c41c8c74570032ac6c2ec519f6d4982b712c3ef95800a02310096359e5b4154330d4ee429d34655f030d255446830ac144586cd1d871cab207419ab447400,
  0xbdb13c5319c430cbec1207b15ae0567602b26c0d70e1c96000c4f14c670cbec1207b157647e09c2f6ee1c00050c530c353150e02ac602b1f4541255bcb45a0be2284400ba1c8729d0002e5c085d186c0,
  0xc1f02b943c0784e00406224b31706e801e818e121758e12e3418c001d65a96800bdb13c5319c241c46710c32fb0481e7d40e7a05ac62e857f15962117604e12c56756eb03427ac99e1525d0001c57d19,
  0x7a1fc7e20b18103140dd18d02c345700310c530cbec120349bc62f6c4f1907b0907119a7c31a706b7d40e7a05b845d8ba04bb99700ab2d16a5d069f85fc5658e4740903316ca5e8fb4f65a18c6300301,
  0x15ae6c45e87f1f81806414237374632cc570017f468b3a1d2e40b202cc000ab181ad835385a61222bf4ff40b0d2cc00c670ac6f12c5716c430ecb5320add8c741e0341c57d19c6163ca85774056b0311,
  0xc670abdb12c3827c5716c43180731d4655f0341e26c2b0c5d8a7dbe13b1105ccba845619a3418c00c6cbbca82e4771958f0abdb12c3b15cb716c43180731d4c91957c1a0341e0add81385709d9c32c0e,
  0xca82ec519f260adc4b0f5800a023108d5b4154353b9d34655f030d2554460c51db445213ddd4f40026314be713580cccab1b67d19b42bd1d066ad11d0031b18f1426312be40a0227918c00c6cbbca82e,
  0x97e5500075956120025996993680004e8f75eb26370a328c00c0f042cb008026147a753fd03b48dc002e5680a8000b46b8dcbde852749d0009d2a324274002d1ba69578bddd0000b14bdcd73400c6cbb,
  0x2a07c4098b954f93f9842309d000b49149e566fa81e550007c409c12798462c002962f2a000c2b127401cbd9635fc9d5f8a89547c40d8b9689e28cfe274005fca53f8ff28da04ba4264e7f84923478f6,
  0x58d403fa4d930972026093cf731e4b9bc002ca4b92c002ca4f93c001d8b29324c0007c40d02c36553f8a384a6e00031c641ec2b12c571607119ba850c38d4c442b7615fbd963721c715acb8d1d0276a5,
  0x469d09fa668d11e4f1395065f981ff3d95993559000b4c2b1bc49632972027cd962588bf64533d58bf26e002e56258900311c2b12142f6be8795fcf9aaa6e9bca5c82bb46d1a20d5485954000b4c2af6,
  0x7349d551591f10340b0d27a5a3f8a3274002d00dc431b26c31c601ecab0ac481c4669fba95fbda6e500fe564a39bdff3da7b5ea4c25d785cede564007fcf69367b003263711f9bc002d140c471527d1b,
  0xc3b15c5b10c601cc751957c1a0341e26c2b0c5d8baa9f143113509d0381771eaaa857f1d06679a3462c561f959780570000dc670ac6f12c5716c409b0c41e07119ba850c38d40add813b18caa9fbd99c]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x26d630791957c2b7604e1204bac5cd45dc832de0c466e0381709c503f8ffa4031a4c747a5848befd932cb33cb8504a33651b9520e388cf001a218cef28c002cada18c00c6cbbca82e15c634f719c2b12,
  0xbe428c4d603304a11cad67c310c1591197877d1d4c2331cdb9000f24be025e0003c92f829590000d031bc3bc30550002c4f26e4ef003026fce200057c6cbbca82ec4318c3f1dc33140281a03719bd81c,
  0x810a71e87a000762ca4a8100011c98c52f9c4d603331bc3dc75540d0309674c355e202119c7000f24be048080026314be713580ccc6c472b428550d26e5bc77d786fc4671c003c92f815bf0004826314,
  0x5555f1c0e2c3c33429fe9e53d0d5b5c46191987a5fe278bca8c81a5622051e800c00750b6d6814001230ac6cbbc644a0200a3b9190ba35119b367c47ca870775b538987294c03f8ff612fd931a251971,
  0x8f0741ac6a89ccf00057c6cbbca82e33f17c4b0fc287002808c64e267c47129c70cc353b9de464111e9fc8f0741ac6a89c7a0031b2ef17c4b0ac644a11d9f0232a779c7044d21200a3b9190ba35119b3,
  0x231938a359e59f11c4a71c330d53d3b9de429d34655f044c2310d255446121b3474cfc4619639fc82afa1e57a89d274a4e44cef79cb272bcaf0017ac98df89c007049e6120a0009f35f277f000465fc,
  0xc500a0680dc641c26c1e4642b40dd81384812eb1735e0c447c05c0e142900c6931d1e933e994098b3bafa15c000ae0a5fe99c36ca5e8ee000641aa3633c002d07a15f1b2ef2a0b9fec5f12c3f0a1c00a,
  0x9c48729330001c46714c32fbc4012bdb13c641ec25e8c4715c609b1f40d790667a41006de645dd41904979658068af000bb0bb12c3f0a1c00a020e2428331e800c6cbbca82e15c7a2bf10c630fc7715,
  0xc5317c6710c630ac76f60700d0791957c5a1bd3326de87a4500af1105c21789d86f45612c27b009d1e80015c6f16919c6cbbca82ec3314c5f19c430ac76f62bc0d0782bbaaa67a1e97603105c4e671cd,
  0xc3f0ac40cc4cc007f87ac4c3d3319b27400c1c3d0f4002c4f24be861e8000bb1b2ec571e80b0571d8d5b4c40357fb173be79c480cc28d2c645411a514f519169b3148482b05700057c6cbbca82e1eb0c,
  0x9c667a45a8af21c7b22611833fafd4087c3f48c3e5e4000b41c82ac4314c32fb26c12035320715f466f6c4f1907963c56a8199e9adc591684eb18278af21c7b22611833fafd4087c3f48c3e53d00312,
  0xc4c7d1263419b19079197a44e761320ab2d0bc50c2718409041f2556f91c46b27410006113f501c1232fa5fd7aac1732de166f9256f8002d3110ab10c530cbed320715f466f6c4f190481e58f1567b2c,
  0x88064c79e5c89844fd83bf5021f1c1230f96f800c4710c530cbec9b0480dc55c3bdb131f41c57d19c641e58d3d125e410634199e9411d02958460efd4f400c4314c32fb26c120371570c410715fc46f6,
  0xc530cbec9b0480dc55c3bdb131f41c4671907b09c63111c93d06c1045dd412c49762a8870176f9bdc842f8813d000b4c3315752f6c4f14c6709c611712dd81cb110a9c307163c42fb0481a05dd66f42f,
  0x1f5327904e1219ecb42f79000466b78ec668a9e4000bb15d33c5f100bb1dc57147301e466a8c2af6c2718c315f8a04c138d47602b26caf169be8a4276f41bade3b19a2a758001653d7d5be000b40ab10,
  0x353150e02a762b00ac741f55b1515b0031499d1c7611c001254697a4940082d025c2faa4a4a8292322a541e0ea502141e000c00fe42d069124a001177504b8d8002c4f24be8b79400c5f18c4314c302b,
  0x2abdb1347327c531958c1cc605916a92be97f256ac21f0d4f62221c002d05b16714c32fbc4012bdb13c641e58f0907119c622fc82bb626fd256456229cba1f5974745681706ab756c9500050c530c,
  0x496d5be98460cfd248002d31e8bca8b55a4254002d1775e6f724800bd97082d021e125ab08790f261e0002d2f6c4d1cc9f14c32fbc4012c641e58f090711921de84f42bc35d840c923fd58bf64564c87,
  0xc71057c9a33e0b2561f2680040903a4887b2afa5e8cf00318c411a494a8be88162e9c268002d04e16af6c5f10c7718c5315c315f4647d26d321219ecb4278ac9a33f1e2093dba078aa89225502ab16e,
  0x5456268001819aa611957c15ae015000b42ec574cf15c51ccc2af609c31c330903b17c623605f100bb1d069c358d5f26acb15ae8c446687f212e10240d8b1f2fa3b89a000a53f9845064c28cb82e000,
  0x58f09c630c57c5a791e513a36248312699e1f8cb1084b906e682f11a7015204150005a758172ec574cf17c402ec7715c51cc07919aa30a791e5c330903b188daea069c358c920c6f609c9a73b11ba29c,
  0xbe5c345c0a02052162289e618b44470c6c024800c4025330810011915c2e2ed33c5714c5dccc4309c2b1d07aa875817055e87a46605400758bb15d33c57147300e05f17c402ec741e466eaaa01ac29c3,
  0x91125000b43b4a9bded56c4d0bf11c0002d1dc77000b2c02ff46ce947e61988771dc00262f99e561b44316f21004047734ee00308bef19c2f13be49a00015c231a57d1915dcc1eb1467c98805b3c4318,
  0x246fd9ed97992c43b541001b5bf27465d46bf5410002b0282e3bca5300fe3fe1483a6f9fa165f4f03d8f79ed1e246fc84a74240f00031526898be50351102c361648e149f9064717a7fefa4951c00300,
  0xc695f4642e24b150f49a8249880446be63158713c7ccc02808c602b38a7945cef3b8588c8748ba1f11dde734181dd16470f027d6446907c3727334920010b5051e9f8bf41ccebfa7b41c002d1b550557,
  0x57cef0ac2f585558ad1595e3b1489200015c20572071a4642e2482007e353bccd7307ac519f261b30aef9585f9773139e452605d4555159702000308207151189a584980aef933313334000570815c81,
  0x70c088a0470b80ac68e21e820168812481fc619fba31145f14be679c4e096d55f465615562b8a452040746f2a70bc64c871e256d0c898e3f9842feee232c83d935c9a0a479518f50700098c52f99e713,
  0x50400300fe3fe0e9f96d56800294f0611716894100098c52f96d50340b0d4196b48d7e859714180041b263d9155c5369f94d418001d8b29a5150011f37e7e5e9063f9ffbe925418002d0570570873098,
  0x55ca1342fc56c002d057057087309870c088a0470b80ac68e21e820168812481f67f1845c5241c2bba311c52f99e6096d55f46431baad0b441819916a9d065049f46d5ac8189622fd8164555ca1342fc,
  0xc52f9c4f1a42ac806064aa177000b40570815c817309870c088a04702b14be6798402ec68e21e8201689207f1867ee8c46bf41e094651bc855aaa0184595b40d02c356e000b427db5c8189622fd81645,
  0x7f1867ee8c4517c52f99e6096d519149416f2bf840101d051b416e5dd7949d71c917a5fafa292f7a15ad38daa7dce300098c52f95692329579001036d502b2a165e923be8fb9fa5952d230030873098,
  0x2480026314be56e5e52349efa5e9aa0010263a0a5e400294c03f98468a4c5f13718d6e0007ac63087319fba311a9ea80401878141000b441c571e82b057087309870c088a0470b80ac68e20805a20492,
  0x60747821f1dd1c41c00b297a7fefa3ee0a9648e494eb610e3000b40805a0570815c81c695f4642e7307ac519f26318825c3028088a0e211c9207d17ba31141c2b38cee1445850466b4031afd776ab21,
  0xc603dba0465871f0200ac68e257d193b90746d5a56d0340b0d41c0024b150549a262f9c4f080b85720609335d307cccc603dba31111961c7c0802b1a57d193b917160e29e4446d4205b903408e3baad0,
  0x11961c7c0802b1a57d193b81f0f4ccc6117162e83882041dde734106f0311ded0470f04695b300fe3fd8483a7e9317c478f93d925080001da6c4940024b150549a262f9c4f080b85720609335d307ccc,
  0xc3f1d0700a07c0015c2e4655f0571ac208124b150f49a8249811844336f958713c7ccc74c0a0231807e79ba3110810a062ea7783111e1faf8641a9ed0540024b150549a262f9c4f080b85720609335d3,
  0x3501f57d190bb1d07b15bdb09c607d2bc49169d4039bd6f8278a4920001515f1973313c571cbe4200000a15c9dc402ec505582415000572742e0541fc6b0835b0bc32f926b139440ac7cf302800c402e,
  0x76310c3c4e0bb0ac399ebd827c56280389207d5f4671d07b09c632d0c69fc8f1119aa7300000830815c9dc430fc570ac38bbc2415c60920add813a368a00e248000830815c9dc430f02850c2b0e054bb,
  0x46b2899663a9ca1479699de759d89401400c1d2f3c8b1c0ae52cb03c13000ce8a0f03e80c2a0be08819b61084806ea719c66b3c627a6a1173289852247a769d48d435409105c000572742b083082ec15,
  0x8a00e7986f1209202850c38d470ecb8f97f62cb827d1b46a664d005018000164a01400c0b06c1cf2c052f2c475c0303c10050ce8a0f0220fa030a9b87201e0be0813806ba28f005cb0385c8003137290,
  0x6108c0140015c9dc6020c26e8c4708c430f02850c2b0e054bb352f607d6327d1b46887ab10b8bf20624839327b3e405014000830815c9d07c74c430abd8270acbb055d812f18c26e8c455f87f0f13b15,
  0xf0000830815c9dc430f02850c2b0e054bb3501f58ca840d0238c06000572742b083082ec157604bc6309ba311c2af609f10c3c4ec56280380a1430e3501f57d631d1e687c06014a862c7c408f9954fe,
  0x85948728314794797d02bea4f9408f20c004e55363c7c003100959bc6462002c4c9d0d1700015c9d0ac20c20bb055d824b10c3c0a1430ac38d407d630189f468cf21e2f43720aed887fefab620597ca4,
  0xba18f09cfe1ef26949487291f3707c0031cbd9c8025cf21c001f05604883c4f1cbd9c8025cf20c00c3f150487c9153c13d5d160560e3191f718c2563c29c80b11b32db2ba0273f8ff9f98f8387b29a52,
  0xc3f153541213d5d4f07c2408992dff1ee509815321f130e3191f718c241e0acff43ccbba1176142778d96a8ea1084620013c162fb15862c3f153541213d5d9147c20c87c4c38c647dc63097202c3fccb,
  0x190620009208420c205727710c3c0a1430ac38152ecd4c55c307d5f4642ec741ebdb09c602b7604e8a19e09cc01204bba0057a6a11683cb2e3e5fd8b2e09f46a664d25f5a45c5606217000162fb15862,
  0x762b05fc648a904740a55013f4018428da23f0e729c780005c083082ec151f40a1270ac382ecb45727710c3caf07c5ac630970892140d4c55c34671d0781a58d094f4596fa9ca7e118880e76078a9eaa,
  0x15c9dc430fc570a70c1f57ef62ec15c602e170af168628a47809c741fa2a8dc661700017020c282ec205727710c3caf07c5a2ec151f718c25c22482102850c38d4c55c357f1d06af68a4276787e13a37,
  0x4655f70cd42482117132150430add813a28038057a6a1168319043c01ae84684b33ee682c050005c0830815c9dc430fc29320acbb055d813b158a00ec381fc27181d29cc4466a9c4b014cb0140008308,
  0x38c150000557c0ac6ea91585813ccb028000155f4670f04b0cc504e018cb0b05667a38aa454ca80dac9cf16b0a079e802800c0a0d018000b85727710c600a05420c230958f0a2ef0fc741fc3b151401e,
  0x8a00911dfb75495145035dd02c34e307c0074713c53177602b05400029d1c4c15c3f14c5dd80ac0a0000574428c4d5f4671ac6f08275ef731ee0ac1867db51ad597950aba223154136cdeb82d0340b0d,
  0xae1e8754501505a0340bab83c00005c6f08275cc0af1467c98ba2f9c4dd304c160802e001cc8a04713dd5080000155f465d10a0158270fc6b1bc209a2759f6d4981542bba1c3b39b37943116813059bc,
  0xf1ccc66b3ca80d02c43c4c6bc79cf7e31cbda231505a1c031ae2b9785c55c057365a4992d5368c12fa54018002d170c9a2737da82f0bd5f97b6c2e1b54c115c00c17063d0430000557d19c270a0780e,
  0x82c1840d0a2cd0238c06000060180001b100947ac5b2a67ee801800018060000602b1bc202e7301567ecc01800c3e9cc532ac25cc02800014b457d190286407c2ec3c12c331413806670cb0b04b1599e,
  0x9ccc826eba6c2b1545174ece8c4130c69582c0a42ac7060647bc1f0010340b0d38c0a0000557d1901b150f6e8cab09274810b02b8270fb30461131a269b526055be6ce8c713169d38fc13191eb7bdee,
  0xc5f1bcab12ba30a67f1907c000155f07c2ec3315056fb138120f00bcaae815aeb09c34bd9161c01f00005733098a2e80384b159d50f000c3c9a0b8000155f4671467db5260adc3ee8b32f95831bc4c28,
  0x429e2abc3614c64af43c000052771bc5f12c2b1967f2aad0981c30f7f82857d1909c3577eeba6dd38d46b0305534a318f0461684f7d11d03c316f026003060981f00006018000181f0180007f100949d,
  0xb45c32689da8be97e8297c6c08a526d54dd3e2f98483c62000b4254c2c78d7691fca4ad5224b72f9842305c003182771b07f17c4b0ac64310c11d15c002771bc5f12c2b1967f2aad070c3c0d02cd2,
  0xc5f12c2b191559fca919ad8113480f74c988c45a13447ad1b5c3c64c78957e0c217062af86bb56454a1242272717000c609dc6c1fc5f12c2b196d5fe2f8ff61183b90fd5c4b75f86b5ac6b00076b706b,
  0xc6c1fc5f12c2a9b0997813f1911d9fcaab4261b51c30f7f82846635388558c6b615cac6f05c8661d82c36428c2188d77f292224882de452f9842305c0020b5c06289d9564afa3f462000b4c609dc6c1f,
  0x170c986047da69fa0e5314a49b27188006d4de5cb24839752c17e18000466311805a7e05c0031807c265e09dc6f17c4b0ac64707f8284644f1343c8d4e2170550e45774dbc03c57000052d15fc609d,
  0x618c9c83261acc5188002d3182771b07f17c3d2069af7491b0a14c84d478003182771b07f17c4b0ac645511c3974c0c348537f828cb55902c70428c13fd00188d91ad4c326549d1a61880027cd9bf06b,
  0x3106b1e0de5b172c927e5d56f52d4aa086b001b5bf0f15eac4be93a5594f9647800005c609dc6c1fc5f12c2b191557811d5fbac3974c0c348537f828cb5db03c703880b42b0f0d91986e345c0621e2d3,
  0x6894c6ae7e8596a180002d3182771b07f17c4b0ac64557f8280e55974c0c348a5304ff400601e0c91ed7a7fcbc94c7c000f137e741ec002d1a36920ebdd2b1e800c609d0331b07f1734b12c2b19630c5,
  0x2771b07f17c4b0ac645511c3974c0c348537f828cb5596d46b180a5c81a4626f7bf52055a64aedff18000c609dc6c1fc5f12c2b19155fe0a039565d31ac0b1c10a030d2c3cc13fd001e87c1819543078,
  0x4643c181f51aef71e12b480ff4007a83b245cc7a000b4c609dc6c1fc5f12c2b196d6f7b552063595992fd7fd56aec78003182771b07f17c4b0ac65b5c3d24691b06a57e455754d724a15201ac002d318,
  0x67f2aad0981c1fe0a15f4657811c5776eeb0e5d30300f3880b0f05c188641e9f80f000014b415d5fbac39c609dc6c1fc5f12c29d309978c644776c0f7f8281c0e202c0c67f2aad0981705534853cb50a,
  0x1c31967c260f0571700b8d45511ab634954044060009dc6f17c4b0ac659fcaab41c30f42836abc641aa1b17000017182771b07f17110966fc0d134d2bac450e55915c000141fc60262771bc5f12c2b19,
  0xf168368db18b2229426218c33e9a0098002f8ff9f862000b4c9b244d0b52d9274a6f74aa66380262f8ffb6c3c000b4c8a5e4402600310c630fc68146f41f0015f46406c601f7f89dc5c28c6f2ac4b0a,
  0x9364c2448083a4f5f5469d02600046c6f153487a1f08338216308cac824c6247c000b411b1bc54d2c3e7e32a16b8d7ac88a52a510512fc20c0030d0faec7c000d849d7a1e8002d1284aaf70f0002d187,
  0x11aa23480c1f000c541f7f826c4c26000050f71501b1157d197f89d66c28c6c0bc670fc4a356d1b52b455118d25500c045d3ae2eaadc300d85845cdd0e69b86426be8792dc3c1e87c2f8ff18ae4368c2,
  0xb2091f0000143dc5406c455f464261f310c602c0af0f8242ec6b1bc2018155b5261177beb8baaf9160670c71309e328829b19095b200a098000143dc540657dfe2759bc4c2809f1b02e9bc3e351c835,
  0x45fd7ef21c78d3c8886000052d09d02dfe0a235c4f161571bc5f12c28986d55f466b5baeb88e32109e795e04776c0f045d3348302b05279c5a7ef1e34f2220c00c54261107c7f89d0a00b8d42600310,
  0x2b4986d59fc45190c5b94761d13c587740f7c464c871e8b72234c870000620c9d02dfe0a235c4f16155786d04713c860c43047486000052d1197fb13c589879c5a2771bc5f12c29b5c455fb9abc03eb7,
  0x57d197f89dc4c28c6c0bc5f16c3f128d59f260adc285520c51218270cc3574c0c21e958640f235e7b205a191fd20c0013c587748d000052d1fec4c9dc6f17c4b0a74c0c3495fa6c8302c288d451c5855,
  0x12c56aac8700005c631467c982b41fbe51709c58bac1f0000520c2b0b31009806c455f465d1055597971307f0f0b85505827c6f08061b526232b4228bae9b7bc3111c4dafd772540a218000142601b11,
  0x7604e32c27c8dbb0c4210015f46412c4b15bdb0e1384b1588dc45e8a7c5a23dd5ae2eb0342909eb2678542340004817086287140d0c49b23c0012c4e04b1521ee606817086287680d1409bba83123400,
  0x2181f0bb0c13afb0480b065cc8a30a03af608487a84cb0c427a540b0030cc52fbc4012c6309c281e6c81cc4c8d0842100319c230ac4b15c3838c40120781c57d19c62f6c26e845f1106c2126df10ac74,
  0x73f1cbd8541c09945831ae6200289506400017100bb0cbec1213b150b318066f61c117458560d2eb0640001711c4c27c66eb07856a8dc80c6957280e122287340d0640001406c455f4642620f10c602b,
  0x8cad06f51602827a6e2f2a15b028000142bc631057c19c519f260adc3ef958117c4dd316016badbd09c19000050b318c431157d190bb0cc544ebec12065bf32d9c1588712c0e8d1ccc66b319c0d10f13,
  0x50289dc6dfec4f17c487002f0a42b0f0cdbdc659f45c3601b1157d1903c0ca54d20c053b401f0031b154538d4d2034150000502c0657d19c43180b02b065d10555979713c3c2e15416c6b086d498,
  0xc7895ac322638be3fd006118f230fa4d4b5828a7c99515d0da9501f000050289dc6dfec4f17c4b0ac659f1c11702d0ac3c330d89801b1157d19baea38741f74c30a5411348538ca131684d7f6b01901f,
  0xdb1967c2801b11465176f415b421307c3011c0fb981f000052d00a2771b7fb13c5f12c29d30c01f1c00b42b0f0cdbd0db19261b567c2801b1157d198caea84c5a11ee6044d27edfd1c859b061b19321,
  0xc4f17c487002f0a42b0f0cc36c64986d42801b1157d198cad0168300e43c7edfda56191c85903f21c7895b14e2c88c463847314ff60efc63ec15d8fab80210000a2771b7fb13c5f121c00bc290ac3c33,
  0xc64980a006c455f4641f085d30c039a5619bae9ba8c1119c268c85a165fdb1464136b007c0012855b04260000a2771b7fb13c5f12c2b190a00c348211285514d59cb43008400014b40289d0301fc6dfe,
  0xb4c88ff400c10e1ff3dd7a63c7b420380032689d1f482fa83a8549838000b4c47218d03400045148482b0260009dc6dfec4f17c48700a15404421000050289dc6dfec4f17c487002f0a42b0f0cc36,
  0xc64550a2356d55f180387ef1e09800015fec4f172771bc3c330db12c2b196d59f1c02857d19ba821348451484809978af5170c04f74eb5baddb0d00f38838c790c635957eca5688ff401ab85a0e49821,
  0x2c00014b401b1157d1902c0a7f89dc4c28c6f17c4b0fc2870c650a67c360cc1f0844a154158d59e45de2cb40d13c570c0d2ad6eb8d1db0d1d303c26a5c6bbdc784ad203fd0083b245cc0a00005c2b13,
  0x8045a0d000c56f9c4d600f4d64c23009eeba39e30c6ccb387109800016e6a544709d9c084000140a02f09ca8810b898be7132742b74f0f058131f05501b11464208a2d011c31b981f00309cab15c51cc,
  0x3de4d5e8d13b6de0d000128472b498baa490c4096f034003158244411561c3c98be4ad0985813cd6715da6711957c3106027a8c26003158245558498be4ad0991957c34baeb8074276d0260015faaeb2,
  0x3331bcab12c3cd245c09031d30d432809bc0a034000b42b4d657d191284726315be7135803dc4318c3d6132f1b0b02b09e0974e9b1101685dcd0d01d6f0311decec45eb702213fcfe85216371027fcf6,
  0x20718b32ce1c41500098c52f90a0550547c2740a000054655f01b1102b2ac249d207180b02b02c7cc3c2e15498be71374c130581f118210c6d0098470d19c16027bac060004726315be713580ad0f434,
  0x98f70d0ff60edd098006160563834000769b426001805e9af5f97c2ad491e4216158e4082670421000b49160725c26000fe3fd839bedd3dc21002e51781f00098c51602b69abe7133599f9463077c9d,
  0x302a5038000052d03026314582f9c4dd30c4062b69a0a0d66d59f11dc712b10c607c9470f84f1b058278a046111cd07409baa9107ca21c4587a9f0b307fb20215911bca5ba694f92e5afbdcae3211e,
  0xaecc794167b064b2044c9a476a1235f9a75c63f07c002d17027da4bde64270a4112d53418d9f6fe618440011b3f8ff60e7ec36805b48483844000ad018d602898c52f90a19f055c709b180e2ce07c43,
  0x2d02146f296e9a51e4436bef70d0ae3fd83c3680111022164f084001dadf11000b95a110c00014ad018d602898c52f90a2515829ac4db567c430c43807d708046853a3c09ddf11e8e274814cc5813718,
  0x78e516d63009ddfbac9d1607cb405128a2db2059085ec084002b40607f110983807c00014260c03126314580062b69abe428c4cd66d59f78f111caab8cc585645514630b41df2889d7ae2db202109800,
  0x41cd099b9c600f00302a78260001f2b4063580a2619fc5160a6873be42894713c46830c1d303c1008447671cd77c528a1591182100005c44062b4d60289867f145829a1cef90a2830c31374c1f03c31,
  0x56fb35870bdb12c4c1cc5c060030bc32f958313c641500006c519f260adbe56035b130a29a02a511cc1f0840fa0e01539df277180ac2674c1303c002b4d602898c52f90a313580310c01574c4704c0f,
  0x67c0ac4c28a6a5107c9d20533c602b1f1d3058217b06d1a46c165eb00a2e041c311c467340a00066196cc0840003cd6c2f0cbe71358015c6ddfc382407c001c31abdb12c4c1cc5c0f00006018000180f,
  0x8810a0581345dbd06427bac51780468a1e741a2f2a15b04c000140a0186f1d15f4670cc571402efb7f41fc2af6c4f17c431804a9c0740d199ef02c00c65cc0940d0481f000050180f35b0bc3015be560,
  0x10c00c2b13c66fc0c4a918b2436c43001b5bf25e5d97d3f1490c4002d1286c6f70b000af17811c1900005028061d15f46710c602c0ac7cc3c2e1571bc219f6d498b3021be7117b9ef7af131cc11061d3,
  0x5195715d2d5f6fc12c008385736c5700304c0e7315c006d64293d661e4fcc90a749c4b001b527cd7592fc55d5e93c793f266110000171b028061bc7457dfd0330ac4dd3034288d4c330944b8f2710ce0,
  0x1d15f7f40c036b524f2aad312c2b1374f0f0b311c64980a23510c4b1122e295842f8ff401a29317c2d60ec98db10c000171b028061bc7457dfd034288d70ac4f1915519046ea031d3110a52f8ff4004b,
  0x3ecbeaf87a5fca701800014b4c2b13c65b5c6c0a0186f1d15f7f40c74c4b441976590e63efd2d9468104b000892205715c00014b430b1b028061bc7457dfd30d8f914fb2f87ab905700005c6c0a0186f,
  0xb01806000061c31ac4806000052d00a0186f1d15f464137f89dc4c28c6f2ac3f12ad5fdc29540340c047198d5d324c55144350c2b4ba8e2c44660da194283945c1910d14441964385763e4512cfa,
  0x12c0e041d8351d06f457178a5901404fd006117fbf5a231ce7810a73e019000064105e000064f45700005ae04b000057c443000062bc3000005a7428000061f419000064c813000057bc0b0000626c0a,
  0xc40120281d0711957c0d02c641d013c502809c296fc4e1324004c0001a290a000c2af6c4f08c4b17c40120280dc55c30741c4655f02c13c63140670e58f090a29c09c29c446619dbf1f83010e201384c,
  0x741c467140c05a04c5916c4e15cd413050ab45e0380e000059605e00019c2af6c4f08c4b1707074c40120281d4641b7a45a04c2815d091642a13828000059744e000062082800019c2af6c4f08c4b17,
  0x9ecb05c007471367dd80f7160af10c670826c1bc2b0e0480d7507d127120711907aa870f09c629c7a1381d0640aa1c05e287d44c166400c000016eb04c000a309c2b08c3af6c4f12c5f1845f100480a,
  0xc489b1f41e0700d06d1957dc375049baaa80c31105df1ae21cc84410a48b8a1bb068e12972263417000e83a965ae81a003130f59fc5b10c670826c120370a70f120715f06f09c601a05d168a1bd4f441,
  0xac72f90480003b0cc5714bef1907c250280a00308c270abdb12c3b13c5317c4318070120291957c1d064740a117038290a81335056142b704017038002d19f0f5d1c4f16c65d8c4308c282b04b0e,
  0x719c5165610400016950f4005f8306b830000751dae20c0002d3220ac002d3210a00001a2609c00016a307c0001a2b0780001955070000196106c0005c980680005cad064000480ec641700012c4c12,
  0x53427000067e44e0000e0298e0a311c402e262f90a413c4c1cc3f1b06dc31184550d670403d10447125714d84c53441001b52327e4dd6b5b54913000018ec124000380ac402e262f9c4c2ac3f1a42814,
  0x4b2b06f4d3140002d2e1140002d2f7130002d18f104000380a1645a57d19c43180ab0f0b81bc6b1b6d498be7130a41c4281e04c14061ed07c951931e09c286382b61030104092fc4e124535c536ab44c,
  0x2b5b5c4b2a1645a464951931e0a0c36382b105840c1b01405613eb7ac01134c3d6f4320c00001ac2158000280e130277f901c4c1c2740c74f1bc3c35034960a55f04c51c64ad6d712ca8464ed781404f,
  0xb49145e00305c1cb21d83e0eaf94c4bf404be60e3d5ad6d38056361719a85700303c10b21da849e08030a4e1580001a15140000280e1d31109dfec4c1c2740c74f1bc3c35034960a55f04c51c6455,
  0x68360d7b8c6b3296d9f8680002d1a46b002ecc0f042cb00bbef09ea78210c2bc6d2bcaf3bd0690000aa36f5c6f0f2a0c21898864c89bc67d4a121133246b8e9a00680005e181111880027a07be860,
  0xd578c65b5548c331afd8114b2d64c1a0000280ec44277fb130709d031d3c6f0f0d40d2582957c1314719154ad6d59fc4b2a464740c21d864370c90a45dbd1405811ab75e0571a15230efd64d9217830,
  0x57d190a41f0df192b50a031d3c3c3525813144556d59fc4b2a45dbd1405811ab75e02c15e8dbd4681aca83086262196bc67d07c00360d7b8c6b3296d9f86b0000a039fec4c1c2740dc6c961180c74f0f,
  0xa45b57d19c44307c81107c328646c198e5adc471206d07c0001a021b400014621b0004bf072c6e50f83a71009748550feb41845d199f1bac11162b7188000280e0c05b09c9dc6dfec4c1c037117c811,
  0x67db52b40d0309674c551443507c30ad2b61723c0f032044470f5c55c20b30cc2b8e39c9a3f6a17f5fa0a6c11244c4cbf12c07c0001a220c0000280e09dfec4c1c2740c74f1bc3c3503496c64552b72a,
  0xac3f1b2771803cd60559fb319a1903d00302a58300015f07c3007c000380a0c02e262f9c4c2909c300000ec40257f8270a43000005a6c270000e0285a57d19164277f89dc4c29c6f2ac641c04f0f,
  0x2d50d826142d00180055b50b55050936be0791357a5f9af0b400589a5a144d0002d0b4000b56268e160b400600156d57a6bdac5f82d8593660dc9570793f42d0002db9c2d0000a11c4d8e864b2048,
  0xc0ae5ba461176eb7cc58046b707400c0a1a058000380a07c0f35b0bbe713070290559fa685b1670f06f1b01c5214c9d0740959dc6c602a05810119980c1ec04c210f7110e02f1224928871b201e0b407,
  0xfa8a3d4044c43f0e17c5f56d9d54b32a7835e69b48b791a592258e2293b9f2b44a18db843800303c127a1a55e534e08f438000050b43000307c06e50300400c3f0fab41886617eb00b4000141d07400,
  0xa283508d1801047ba46e16c59a81f6868290202dbae0c18432a7804003063c92fc1cb1c04030f83a7100814801032f9089b7035d2144380b464196b00b400c1b05c1d2f3c8b1c04762c875c0303c1003,
  0xc3117cf1296db5118685e0570d0016b803004002c876361719a803003063c92fc1f022c70100ee91003b71001be422a24478900400400c18f2c07074bcb1b97020343e00dd21183a71001032f9089b7,
  0x6b82b1811002194a0408002e562808001806bdae9a0040000f3581567c031403200c00c0a1e00c000380a78c1f03cd6c2ef90a41301c81c4c1c0371b25851031d30d69a1671005858198151545b07471,
  0xa5b567de3c446604df30745814411288710c0011b4030de900f0042fcc3614010000e011802040860c220100002b1bc48be088d835e7e1596d088005ea425f8c22aee40880003881614341acc2638e6,
  0x1ae47c998d6a0081781d4498664281020002d19107400b959d0200002970c6f122fcc3c82fe6180400005a38030000a038072041f03cd6c2ef9c4c1c031d30d69a167100580dc6c960545516f1296f2a,
  0xc2c15be59f6d7130a41c01f102071bca80d0331225a5b74c550d416006b4098711903c0cab68f1fa044477cc03144040218315cbe8fc1d30a47bf4d85727e8396d0040001170b8ee4c99a70740001170,
  0x10000282e2619f06c4a14d81124040000a0380103e9a008d6bdb12c2c15c4c29c6d9f072ed27481043180a81b6610a148530620100dea1c43d1fc02000056640300001004000280e07c0fa68d61645b,
  0x11c4f8ba321d0010000e02804c6f0f0941c03496c64550059f2600246631031d30d7107f82957c135e1e713c070000a0380257d190049d2042ac3c2e06f1a67c98be7130a50a04c140600400c4f11628,
  0x4c00015db03c0001808020002c4f24be88020000100702404000120381c01c000680a0041200804000063cc020000e028010091957c04c6f0fc40257fb19070292600d03013259d315435804071186d,
  0x34d8e178160000e0280106c810200d097192b5bc031d30cb2a67ee8c471b8d4559455f10c13144500d9190d7101906a86c15000010380a06c810200c095d30d46dc6447036351565157d19c6c4b03c11,
  0x40e0281306c810200c095d303635c64a5c8044621101781a0000e0280106c810200d097192b5bc031d30cb2a67ee8c471b8d4559455f10c7404c351b44f261198c8511403638b126d7101661b2571e,
  0xc64ad6f00c74c32ca99fba311c6e351565157c431d0130d46d13c984663245ce2c481a6101c2f81a0000e02a4c04c1b204080302574c351b537c6f12c41fe2fd00070d89fa0e5b41c001a218d7c07000,
  0x8d4559455f10c7404c351b44f261198c81a30cc2512e30717ac92fa07521829840c489068000040e0281b204080363509719156516d5ffbe8eb3f60a2381d000e939216070000380a0041b2040803425,
  0x3425c64ad6f00c74c32ca99fba311c6e351565157c43077120d4e22f87404c6d13c9846632610c263a0a230b707c000a0a50ad8d074000380a004080441b2040d097192b5bc031d30cb2a67ee8c471b,
  0xaa81609c1a07ebd054000380a0041b2040803425c64ad6f00c74c32ca99fba311c6e351565157c431d0130d46d13c984663245ce2c4b107f828075842f90007da29317c4dc6307c000380a0041b20408,
  0x38010201bc402520719ca80d0319f8d5d3154359446d4644704c51056ea0d8500e432414080000a0040e04c1b20408036351440c095d30d46dc64471565157d192b59fcab10045bc0c850ba036c4415,
  0x68000040a0231bc3c2c0d712090ad034e28d4c2b8e0a6588abf0315d0beb9016000010217f03635055a0b8e92828b62a0e06588ac9a3d2a94d054003092e8bf20054000280103a098d481034130000a,
  0xbe8795e929131ae5f9495f01f000a88bc6b06c0001a25058000040a03b1bc3f13041d30b032c64adca99f45c35c482457c0d389b55fc1509c16068d835c6b998be3e27e97cda05400020a56110068936,
  0x15446aa0150000e02801020107f89dc4f1bca80dc65d3c3f128d59f6d4982b4351544638824baab65e22c57c36c44471684baf04f0cab745c680541606cc2b8c1f829a065993228b63f726570aa05400,
  0x28080380108b1bca80dc3f128d4efc402511835c65780919f57eb612c6613eb703400038010200a27481c630f8242e0504667dd70882113eb708800015d90880005415000080280105710c3e090bb1b,
  0x27191525157d1912c51054ad6f2ea67c460340c274814cf1801821052796d02009c2f00c5a0782807577bb803000050802000006280060000e0040a0201310af9c4c020271915251464100540d05400,
  0x15251465b3ca917ba1b52a01f30cc26801c2e97a034000040a0380804c42be71300809c64549455f464ad67c460544b6f003aa31bca80cc3eb674c35c44329ac438ec0300008028010381310af9c4c02,
  0x71c0f9ac46465b35e0e245db5034148bc1bc8152622fd17992034000280800c1804c42be7134ccc330ae3050000040e0280800c1804c42be7134cc0c74c1100809c64ad6f02fc3f1071c0f0c99f9ac46,
  0x45db527cd835c1499a853e25f292719c0ba0546b4d900050000040a0201310af9c4c022fcceaec15000010380a020030601310af9c4d33031d304402027192b5bc0cb2a67ee8c44549455f10c2fc3f10]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0x5d27e03400038010280804c42be71300809c64549441a294bf054000040e02808034030630f0d81310af9c4d33031d304402027192b5bc0bf1071c0f0c99f9ac4615251465b3168165fd5f09d7838b2a,
  0x6381c1057a2e802000010280e020030601310af9c4d33031d304402027192b5bc0bf0fc41c703c3267e6b11854945196cc5a38b2a45d5f0d80d09c165fc14054c33081c82b242248a487270c6fc380be,
  0x4c0900002048190390a00c0001c0200800028010200e04c5410846be713c640267db52b4099451957c03044186f30f4cf10ca80c71dd303c320bee845ce29af116cc43036bd0a01d2fcd309c153098d,
  0x5c14048020185c06c000681a0000205c0404c0d0684e01aaac441a0001700818275c7caaaaabf110680005d9f0600004d5f0580004d1905000010170040d94413000090205403400024081180c00007,
  0x71c0f0001b03881088000700405c4e080000771107c000701701013034060740006c9d0700006f1b06c0000c0c0500d05c070280905b0fc40360cebd5e2ea11c1103c510681b1931110c1b0000d04c04,
  0x582201c05922a714452068026cd7f1905aca41e054020000402802064080500d05c0c04c030697fc404e01b0f76b11c6c52a9db35e4020000405c0c03f1b274051380500005754050000a05f0f03f10,
  0x14189ac0500003050160344b00c000181400803036b7018000080704002000040880502818084060001cc6005000030501606c0b010000080704403000190101f0801b024080500d05c0c04c1c07403,
  0x200c2207c0400620004000101d19c0400005028030802212403000060205201400014020bc02000020381274c020000602003]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1.refute 10 10 1023 63 1095 74 0x37f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064dd20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000196590000000000000000000000000000000000000000000000000000000000006d16163301416007e00b9d8a7f68808c00a9ccaa338808c00fdd0a31e00000008c00001807f0100230000511047fe853968007f8000fffffe00ef80002bcdde00f70000fbdfdc0000000056eb2fff087000fbdfde00d7800016ebbfff6b700054ea21fa20000000975120e7bef8004970020c7bef8000000000002600093ecf7dfd180980b2ecffdfd180980e000e8ca400001e63e0470f798198062e0630f79819806000600a600001e7168ffcff18198010686a0bd981980c000c888600001eb1de5739810e0095e81efacf4e00008001800e000c0fa7a0f8ff6a00e4f77b470095f3240d73e70094f1e4ff7bc70095f3 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1.cert (by decide +kernel) a hF hC
