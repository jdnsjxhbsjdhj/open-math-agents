import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1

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
  0x1785d3f5f3884a67d222781e0001e58d8a47b21e001e67ade9001e67a9e80021d825e67a5e6001e78cde67a1e6001e68cde779c0079636799e600233826090021d8ce1e87400796368761d00236795e5,
  0x1220b75e070960841d0a8b04b8ad0c33c15830008d436118483820b0021d79e0a8360a0021d79e0a8320a002098ce0a82e0a002098ce0a828008d6340c42d6402d001e6875e78da358d1e58cca477dea,
  0x422007fd18291742a0793bd6c1720e43c138e80082a33826384360e8dc148e400875e744a0d8de38002098d2337950d0450b33e2c8ae370021d79e098cd1243414834008d5e5826338d1ee7b62488c46,
  0x94135223c520008263343e0d1723a8ee3c001e6875e78da358d1e51eca477dea1785d1f07e6006268047691d02a23b002098ce3479444125088ea00100587fce73bc038e8008d9e7796348760a82633,
  0x79e07821df7a85d75c2541e2689408178fd1842d320cb308150c00c431c34390112cb50b86c50dcf2149f5f00c001e579a098ce1d79dea1785d0b62488deb8781606a0c71239110498e9084607c1f898,
  0x8d63642d12141ee7b4e038c053080079a347961d8da358263379c48291df7a85d179a0164460da2488d3f5b02d1e4a55d0e012405388083744238c0c0581a4f90e2141c50c0c001e67961d826338d634,
  0x1e6875e777dea1785d0b4167113e2623d001e6876368d1e78263379635291df7a85e174361184875da01640c29c7b1f07e4f18018462760250581a308441250768a08006073800c00209875e78cde5,
  0x8363a030008cde68763679de58d40c291df7a85e1762488ca71ec7c1f93c6006118a3d7623e8fc1b64c012a1e47243511c34388d003a3d002398fc0079a1d79e368d1e5291df7a85e12458691d02a23e,
  0x8d1ee7b5ea1785d0b5e018861892237ae1e320150c0c90100c8f0461220b75d9a376070960832d074304412dc33890b2408f2500e2f202789473fe0119c6d0b866405b41a842729a2734b8030000323d,
  0x83a1084db4001e579a0a875e7826337a85e1742d892238640c83c360d6124614806c138e50f8e83b8ec0c002148621652000799e58cde7875ea7ae1e5200c884a6889be0300079a3679e1d8263379635,
  0x1e682a36795e7876098cdea1785d0b5e018861865eb8780c839b46f610520792944512416709cd070a78f4e12100581dc4626081410a03000875e7449117881a442100021d79db444a14069e20020a,
  0x888c888618001e68d9e7875e5291df7a85e175c129c7b1f07e7618018616001e6875e78d2337962488dea1785d0b40c736138e41a0c114322228840c000588ea3b84c0079a358d1ea1785d16455681cd,
  0x7ae1e1785d29c7c1fa3d2618e345736148f2506c611721986f11c42695d78f02e6380079a1d8d9e7795e0291df7a8621845e508a71f9937240e0d1948f0006d21184a1100209875e78ce347950d4502a,
  0x8d9e7876357a9eb8780c859cd711e01862488e1917548452186d211889ee83e217b4c8054c90198e4fc842456d531c523cbc1b5a13904c0fd776380079a337961d8d40c8583c7362488e39781ea18861,
  0x7d01b7cd1811c35518dd7b4a57b9bd5e4008d5e68d1e506c18781ea184624b86d17556686167ae1e17a170f215575b41ae3c2a07d1e5c5655935e41529c94519460021d21ca25b5c5001e68ce0a79634,
  0x11c35855465180079a338d235795e7875e07a8627ae1e17a157b8147b595374a80d5c285400829e7876357960e6f4dd29615001e5765e42a18e001e68d5e58cde78740c859cd892238e6197a9eb8798e,
  0x7ae1e179e01880c859cd518588fa138edda1e8144ec0c001e68ce358d1e50322488e197a85e17579519486d014044c8640cf0082f01cd15180079a3379579032167362488e39781ea18a197d01b7cd8e,
  0x640cf170580be2b45dc134a2c04c066dd8d2d0b4001e682a1d79de58d2337a85e83911519cd161ff76a005e613002098cd0841c2b5e40082a34875e7796338384d1005839d107cdf45180079a3479dea,
  0x82e0881e15001e679635875e7826338d2361144484dee7b4b41262488dea1785d769901705845c130b90f34a0b0158d001e68d5e579e1d8d23682633124451100c892237a9eb8785e1742d84c14045da,
  0x8dd3134858268a35792f5d471044bd7709a002098749c5a97528d6a0021d79c1c0bd188f40082a1d79e338260e83e12865480d835054144c1186e90f06c1c0e10d4c4452709a59617002098cde543d0c,
  0x8261d79e0a796358ce3477dde1785d89223864350da0e83e12521f47ccfd18a17769900ee3d4c4d25a89a1163706dd9790bb85c008d5e579e098d233875df7785e7698f7d1f3174fd188616e16706019,
  0x77dde1745e3f46285e2488dda6423d348058fc1b8e0451605c5a89a90167444960592f2680079633875e7892239004511912836379000082635875e77963358c43110e0449ed7ba40001d9790bb8fc00,
  0x18a178922326a418e01b0d1e44c0a326800796338261d778621844411579801ff5aa078b6088be326e2302708b8c56f5784090400826338c9b88c800794ee378015a800796358d2368261d79e337d1f3,
  0x75ca000209876347963379e357d1f377dde1745e3f46218617892232684911e380601a06d3f4b86d68641280b764c0e2e4d072434268008256872c9f904008261d79e358d1e58cdf47cddf7785d178fd,
  0x875df7785e1751488a21320fd05430189303250f8e05a17040691742e8a0001e582633875e78d63485ddf7785e1762488c9a4c4170713e2813f06a381263d461900c49a0023382635260956e9640bc43,
  0x451ba888a1884fd32462018044f96612c3d37c9a002341245c691d02e93e0021d79de58d2098cc9a865486d21777dde1785d892230b5146e8a0888988852f320240c1088e0442800079de58d6098ce34,
  0x1785d84dee7b58d05615171a01209a6e908246006e1ff820ef81cde00c383f4e7594611009878ca00021d79e33796358d2368261777dde1785d892238649a4f1486d1ee7b4a04fc8a2312f048114c10f,
  0x91e385c8f8f54919896719490023467e3d001e57fe170020958de300233801a40023382508634008ce096e966002348d5a04fc00795ed4f8008cdee4f00079a33796358d2092d04911444031ea7ae1e,
  0x21d79dbd8300082a0e52400280b4114447a05e1753c4f94990642170258558d04a0c280008d235642420023476a410013c4f8a02d0451100c7a1e98785e17430056151713f1209a5998d24c9169025,
  0x5ed765ee7bc1b071256f5f07c9f14940090e43001e787633796437b5ee4491106a43002348d5e58ce0979e1d7d1f377dde1745e3f461380e281e2d8222f8c9b88c0b58c5c36c01a90c002696621215,
  0x865e87a61e114b4281496d20c5221573448910a00021d79e348d5e58ce0977dde1785d7d1f33f46118a431255e19c6d494e081e2d8222f8ca308c644002358d1e58cde7876097d1f377dde1745e3f462,
  0x8864c002334ca4b0023388a4a001e787514924000681b0624651c2791e48920002f0b734248002334de47001e750a460021d5b56d000a0031e87a61e52610831cd85645001e588e4400233890b40000c,
  0x83e500009a598912d2448e6154f13e5b49423e4792c479341b9261892a4c04e4e3243f93ce4854008d80693c008ce096e24e001e787518934008d4e292c008e6489261892a4b9302791cc92f247001e5,
  0x22539525595a4e8ca57184b58c6586c0306c000875e770e58002098c2570023432256002348d4fd954008ce2f950008ce0894c007962d9480079607944002d24486639856500d6119354806e150020a,
  0x96c0079e1d4465a001e57ce59002337d257001b02d244865e81785d521b40501190a159582f01e45950008d0d2914008d0cf854002800c2d2447a1e98785e176454f13e855cd118361220b90e4b94652,
  0x9725d97a5f9826181606978008ce096de610020981260002338b25f0023380e5e001e58ae5d001e58065c001b07a05e1742d2800c2d2447a61e734460d84896a4396c140442f8565691407914008d5d7,
  0x7a05e17655185b00b645280b4912390601b1892e1b5e98780c2688420d765d49023c4792260030008d5a198000875755d400875765d80095257965e81785d95462914a02d2448e41b6c00c050118552d,
  0x175cd6c02d059bf9101c14245950008ce0941a4500233825049100079d436fc0079e1d455b00021d79d13850b40021d79dbf28000796098ce018ae028b104268007a1e987a5e031498300c0025495e59,
  0x2d257965e81785d95462185497a61e830a020c84842637341a06c185d92e2408f1b6649204c982480020959264001e78751298c008d235406620021d79dc497800525e87a61e8300c28083211b42d05e,
  0x23601668001e529e6700265136139980082a34875e779633838520f8e5441f37d265001e529648002486d00c2d257965497a1e987a0c280832105e175665d42d105b099058598008d0e5990006d00c,
  0x979b42d2635d81b2c5c792c8c159669143c0a6440a4008756f59800951e87a61e5260c030a02125e1785d0b5b020d756d0b495e59954621849a98966921d51ae6698c1b0623c71e4b99c56318e49a0c6,
  0xc7a1e9878a01785d525b4830b42108395e599546118a54979750b5b0318ad0a44116858518e859a41024560d16f9142f0a4008d4c75bc008ce0941566002348d4e83a0005260c280ad6c08420d75,
  0x29031e8178c64f13e2685d989e9878a02b4b49283c8464c91250954110486c978b22109124ddc3396d1aa4f2c57e3e86d3a00010058134ad9065705259634c669217318008d0e73180079e1d44cad,
  0x638e9002353a4e90023465d9700257965e81785d95462184294f13e0309a989e9878a0979762c88424c1b061dc4b86a1b4f85fcb171c008d4f83e0008ce0943576002097f175002337ed13001e57e4fa,
  0x1742d0301a0c0ad909291082e934e900029031e81785d318e83a42d069763a0000a40c7a05e318fa44d752685d989e9878a095e59954611886c71c14046429102f0f2454a197145fd93d667f8e904c56,
  0x6600b001e52a0f800234654e9000294f13e0309a7a05d17a627a61e280e86c02d978b22109124ddc1a8761d57e1c55b3a5764a0ad95e599546d3e17f2c4e8000410f64d91013091666344e4a0007a05e,
  0x4a0b2002343c12800236010cd00235334b2000e87340c6c1e81785d0b4fa44d750a49a989e9878a095c1a05a59912550dc50184621b24556d57071fd1ac6a7f98e16966056413a45202cf857dbf1b4b2,
  0x280a002348d5a0380534a0008d4f32c8003a1cd3e913031750a49a7a05d17a627a61e2800b2b64a93255184621b0b2140579113f0485c5980b000ad92a4c1064556dfd7f98e04c2e598b21385c93ccd,
  0x7349a9886c56cfa44d757f5e9878a07f9571ae451880b6c02d4f13e3926893d021b5db0c241908530b8e13a6673e1296fc84028008756c4a4008d5024080002ce80a53c4f80c269e81785d140572c928,
  0x1846c391db56d579a24f1c06b40809002338250b0280002ce87340c6c1e87a61e280ad92a4c028b10265809809000092c51396009002340c01a329130000c2d2110a650028ad92a4c7a05e17655184e8,
  0x23c420fc3f0004c5dc3c0fcb15e0990fc00875722c400068302b65692a4c1cc00961db2509023c6f1c07360c0b000294f13e0309a7a05d17a627a61e280e8735b002c0995c1a05a599600a954b10dc50,
  0x7343f95c1b06259954611892e1b660130b1912150f01405664635666903b85cdc0fc000441205e4d59a4516cb1001d62800b1cdb04f13e268ad2d24a0f211932442ca5004412978c92109193d6d39094,
  0x210984a43b001e7500b2002098d233794370e9043aa02804b100257964090a53c4f80c269cd8e41b2c6448544a0f01405664635666903b85cdc0ec000240c758294f13e269e87a61e2805e1740b1cdb0,
  0x40a44090cb5d442689775c8730021d5d177001573b06a5c9ca4a4845d400796332dcb829d385c8001404b37d0200234400e800009031e87a61e2805e1743b6c02d1cc168e658028b1250509141c6fcb2,
  0x7a05d17a627a61e2803f0ecad2d24a8464c94255958611886c050153264f334e8198737363997a180c084244935b49423cbc91dc852e3c99c2e3443b000ad92a4c3240e3364f598a06c0738e658250bc,
  0x2338250734400024290309a0fd660ec5c1cc512824f138c66c1e81785d6902585cd18f466318008d592344000ec29031e8179cd318c6002343b4a0002343a8730001504a150fc00024294f13e0309a,
  0x96657524512b40079e1d44051001e52983f0021d79dbe0ec00794030a4008cdfa03000024090000c268290243b0fcc614409000519664c95e4a2b451001661709a1cc512824f9144e990c90f81934451,
  0xec3f7e10252df75980c3e8661d1276706a1d8723e6681d0008d4711a4723d872001e500966002097d94b002337d5020024c929e87a61e966570ec5e176629725d2c0c697de1344008ce02318009324a,
  0x498740765b15d721385c56474002363acec01972000090424c92a5995e497353c4f9e87a61e0ec3f7e10252df75980c3e874499ae1a8761d44e3e4eb93d26000090424c92a5995e497353c4f9e87a61e,
  0x5c4401616e394a61d000100589903f000097a1e9878299664c95e4a0ec3f2b40f1d015048d1974b097e610ec008d0d9344002b4090424c92a5995e49734d17a1e98783b0fdf84094b7dd66030fa1785d,
  0x60062184a7110451263b8f9a2171d8578012a02d1b5e44200f08424839d531d2c0386b68cb00023379a368760a79de5291df7a85e175fa7e4748e82d041c18393b1e8a58f9d517ca60023687634794a4,
  0x344008cde679e36875e58d4a61eca477dea1785d1f07e60062184a77e9f92c16e100410f99c7615e688710b4012a1b37400f0845c31ceb038b0001e6875e78d9e58263382a351eca477dea1785d1f07e,
  0x7947b291df7a85e1747c1f9801886129c498f848689d72a021790b0001e679e367961d82633291df7a85e174a629c7b1f07e600612c01e07c233456e1104541ca6001e6875e77a85e17440105d84602d,
  0x1785d7e9f9298b01d0490d84875da0084597096c1e47400233799e78da1d79635298a477dea1785d7e9f929c7b1f07e60061188b05b840105a2004a8791d008c0f0845c31ceb038b0001e6875e78da35,
  0x170525848622581220fe014065a8f41040239876002348cde51a06c560fb88a212200082636796348cc45124485e56a6e82401607220853fa08605351d8b67707600233799e58da358d1e7874a477dea,
  0x1580082a3682634875e779633838052259f1bd237c5f07bded3783e39d107cdf4224008d9e501805170523d16a0084139889001e682a1d79e338d6098d236795de1745e641d7839110b5eb7b1bd1d99d,
  0x8ce1d79dd7839110b5f2778891585c58486580a6009f3884ec7d22215d142240082a358d2098cde58b22b4060e3f46c4006f48df17c1ef7b4df3703d298008cde58d2093c05615cef6e803214e75803d,
  0x79633825ba839de81e2d8222e8bdb88ca302da31771ad1a489001e682a1d79e098cde58d5de175d7839111782d7adec6f47622445124485a9ba4220721424821b7505b88b0b58acd81d80082a35825e5,
  0x1843d56c750020a875e78d209796358cdd7839110b5f27787515d72008fd1846c55df11adf057def1c1ed644c32dc164d8750020a82633839ba224751d400299dc1c4691d5551d4002b8b8384a60020a,
  0x1704e169a01596a014560020a875e7839bd21c86709401041644076001e6829e7876098ce358d9e58d20e779eb7b1bd1785d7e9f908c211d84413971584865822c8ad0199475220fe014063d0023ece6,
  0x79e35796098cdee7b41003c44114494604882dd781c1d821071d40079a0a875e7796098cdde7adec1785d7e9f9839bd4442d1d47615844114495a91881c488211a41c1d1580082a098d6348da0e99561,
  0x430a600209120575888900234794871483e3bce700c8800236796098ce355a80581cdf8205741dd707487001e782a1d8d6348ce09839df7785e175cd0d8370e971581da68098054574e96228c760021d,
  0x3f4e62e01f184621b00656d57400691bd966600e22c008261d79e338d1e56e90f450a1054127d14a365f32e8e62b8007961d79e098cc757b9ed0400f709181d8881396128c89589281405481d1682012,
  0x1e6876098cde58d1de7adec1785d7e9f91580f040755c4a6168415856e229608b22b2b85022d7214802394560021d795e7826338d6368d16e5c48a5822c8ad01779fa7e437141625c88e22c0250db8,
  0x175fa7e456011ff8960089a276da288aa292288b03c218391175dac0b45f4215c1205c5c4eb2cc560021d79e098d63479633779c245daf0b45f189083f476885548888b00236874041245a5c4eb2cc8a,
  0x20c94245cc2c25e0e8b3238be74cbf749d43048e000c02f9d22f8008756b2cc008cd362c0008cd352b8008d0ca2980052409030fa96a6622c00024741588a001e68d9e5829e78d6098ce1d779eb7b05e,
  0x3a410030fa39a4f3359729819238963e0b01588e000f82ea4e738912549b2c0008cd3326c007a05d17a420241d1892a198617a61e725bf2849b739472589600058170097a1e98785d2c8f82e8562b892,
  0x950700e2635225094008d6098d233794cc0950732a2689425000a62c098298008cd382c00079d412980079e1d45c96000157a05d17a420241d03c3b954624a86690452170611615f568711bc124b46c,
  0x26cb09204e5bd895ca4f2dce65dc4126c008ce09424b0001e75108e0003b7a05e17655188097a61e03c1005412906421601d23841934967918e0e85620c944a4a607c2515800826338d1e50c01a76853,
  0x7c46755c33002097c0c1002337bcc0002343fcbf001e5004be00009030fa995490ede87a61e5bd899a24f384de2dc4e5dce6104b0001497a1e987a0c20c846fc090845d96e5e15c232388f7343b030fa,
  0x144832102d069bf0cc8e084bf2bcbc5bc5100233825bb2fc00159497a1e987a0c210830240c3ea650ec5e1765518861979bf734230843323a5b2408f15c9b692172c0be4fa482fcc07c9e3198c11395f,
  0x2f03a94c1f944e1299b11a0663a051000cd30083250ba4a48e298b8090d5298006fc844a4982e0b20582432cc0002338250c2f0008ce0943caf0003b0240c3ea64170e60fc8a7a1e98785e175498308b,
  0x8ce096d8bf0023389cbc001e5894a6000097a1e98785d2f1dd07c6b2398626088000097a05d334ba220bf138680003b0240c3e83f229e81785d954617a61e9905c148e693ccd1453c03c101593e2bcbf,
  0x188610f809030fa0fd5e1b53c03c101593e93496791d91a2500de1121e1405856001e78751621c0022892251e8174835fc097a61e179291a0881385c21d5c85ca6690bc2fcc18aa291a0008262830400,
  0x23530c510003b0240c3e83f229e81785d95462185e9878510f841578671b456525b48308b850832102d069251a1779788e0849023e5b5bd7b15cb7139720f800875e770868000511043b7a05e17655,
  0xfc8a0fa160b4331453c03d3e6384116a64398af0e8cd158575ca67301291e43300235374560003e0ec09030fa0fe167a05e1742d229e9879498308321248979bf08c2123a5b14457070b026e1769051,
  0x77dea1785d0d846121d7680210881d1656c1e47a2957450ce2668e02140817e07501873f4dd726081b0611083b41dcf0489f2710c5f04b0f800875e7449110c03b00009030fa7a1e98785e1743b95462,
  0xc0a470ddf7a85e1742d8fc390edee055ed66c690fca8289962f40d729011ac3b001e68763679c0677dea17943610bd199990fc0079de58da1d291df734740f9710f80079a36875e579e348d6098cca4,
  0x688a80ec00875e708c0f44851001e6796338d6348da0a875e77e9f90f8a7291df7347b7a85e1747c1f9801859c760621d1da6803015dc33b57a25c063ac3b03e0e4483b001e68d9e787633796358d1d8,
  0x68163083b0023379636788427b9ed384e3014050023679e1d794a4709a22a056001e68ce3679e1d7943e1eca477dea1785d1f07e60061734a7760621d1fa7e56e0ec3a14c51789ee7b4e1014ec109c2,
  0x858611898e0f9bf211295b47e1ee672608f724b36719b61c15014421a46c14ca07443f0f8001e4945b43e001e68d9e579e1d1d0a477dea1785d7343e29c7b1f07e60061189d80ec361184814456015be,
  0x709430d439169cd0dd715809819c008263379c1003d431590d43d420d012284985285a00209875e78cde58d02d4341e068304211489a228962132856001cd4f13e0241003c33030fa7a1e98785e7803b,
  0x233270994dd350487a002095845b12d62580991d80082a1d79e3382634795fa7e60e03c1019c764610d0d4390796143d0828c348996289442350032e8e619c008ce0a79e1d8260e0400f77dde1785d,
  0x445bd5204a215f4701737ce0205cfd80461189013cc6c2e524655931ac342ddc81d8008261d79e358cde542226895186e9de7b9ed3899a17c7a21d6910914375f47cc7a002348ccb9654d3054b54dc87,
  0x8261d79e348ce357963619c5177dde1785d158760402008912445d76401e130345e62e8b4c536801010d301000825e787633796358d1df7785e1745619dc5145ba4610d0781f4221c1d84786e1a1e9b4,
  0x8d2338240477dcd19e107b9ed041c5145de1781e07c2545c760d0127687a14d0790d0a1204b58487002098ce34795da14d0789a25350ca00c7a00233826354ddbb4e85b2716958846120e2380b51d800,
  0x7b9ed041c5145de1785d1e8154dd3a1d89c225a0388b92d453630760021d79e358cde58d20921db9011df73467841ee7b4517785e175da64053075071ea2690e2512057351622e4bb3907a001e5875e7,
  0x2dcec0fc007961d79e098ce358d06777dde1785d7140473610041ee7b4876e48d1da0881d2812057225615c50e278970653d2656012db60759051415010007961d79e098ce348d4876e40477dcd19e10,
  0x27c9928540614120fc1e07c256e22e14ced018bd1da2d36c02094008d6341785d3f4ce1846c05db21d800875e78263350c9950210049df7785e174a127d856e48c25d80184621b18455d5b1bc6a76c3f,
  0x9400875e78d1e58d6338240419c51709df7785e175cd840107b9437b425680e24a05381c08820dd6e042270b55a4080021d79e098ce348d9e577dcd19e1004004145437785e175fa7e44815c895c49c,
  0x19c51011422614007508870256d111129605ce1b25e1a4d14805c250021d79de58d6098cddf7785d75c226e85e15851508982849d61540709ee168127b45b3899a5a5bc17c6b1a8b705d27185936500e,
  0x1785d159420405a6e90d2601e5810812c080021d79e3582633021df7785e1745619c510114275c22075ba435082749807c252713225d7d1284b8405a094008d5e78261d8cddf7785d75c22021ba17856,
  0x1bc05760b72e1a51da4f014000240f7a1e9878106fc3e0cc08211cd4a4982845e174936156d231801b0612cc681095b189c9030fa0c00b0fcb77440514c05001e7876098cc2501067145c211c0877dde,
  0x64d9534dcb29c342d8a25300b000842516d020000cc097a1e98783e0200520c945b4050003e7a1e987833024087341003c5e174686fc8424d295b48c260a123d802ccb26146118a4a108121b1849315b,
  0x79a367963479e1d82633145e0291df7a862178a81e5956f60d0401e4203e001e68d9e7876098ce358d1e5145e0291df7a8621845e1745675c22075c44350807e264ba251b5a15595d1ac6a7723c2a07d,
  0x1896e6f96b7d079295f3790dd11c3f001e67963679e1d1d051780a477dea1883b1785d15a1602c4c0f9421f07e7260d0d03f7917011c0b001e679e1d77dea1785d260957118404022199bd718860fc00,
  0x205a9184b2603b0f09123d4701400875730f000875700ec00025e87a61e0200b01008001e6875e58d9e70ec74291df7a85e174568585102c3c1283f0f87b5080b001e68d9e78763379635780a477dea,
  0x1785d5da5e934560781f0e58d168af0f015048a60f8293e25519c611889124c944b8ae1b49872c3f130120021d79dc10fc008d0d40f8008ce260f0000241003c337a1e98785e174055da5e1581e07d8d,
  0x8d4c5034008ce2e030009798d214841283b028000cc09030fa7a05e1753c03c104f805048370ea410a53f1cc1515e5c280c69a24f01c0d0287295599078621992b014008d19d0a4000241003de87a61e,
  0x7a61e02c250280002451015e87a61e1785d04022830ad96e5511c62638680108301000025e87a61e1785d0cc055260c84263145cd0781f0282290a5b0d04c4640c9480d054be334d3014008d4da05400,
  0x11490d81201000014097a1e98785e1745101008734488425b0293c0753e4a25194c0b5b48420dbf010002509023d4702c0001009144057a1e987a5e93576020470781f028842456d51c8f02000025e8,
  0x401405001e7875df014007a004010001745e7a61e02405010441147584d498302d021cd1208a96c8420c216fc040000401445110097a05d1d6131782d525e987a0c6365e6908485c8a5180800005,
  0x188643d51c7cdf40540002012048008ce0977812000050200c03400796368263381e2d2aa088b9b803000014080280b001e58ce25026260280079636826337fca9801b60240001408020008d9e529008,
  0x951e19425001e6825e78ce368d1e57b1de7ac300d11e4dc612acfb34002094007960a8263311845892238643583a0f849480750d8dc1407400875e78d01a06d1e460650518f074008d5e7796334845f,
  0x3b8010b40079a33796097b1de7ae2488c4511a2e8b41d09490245680a40079a1d79e098d233795ec779eb0958f180656994e479ee1dded3dc02320160690b33e2c8ac25001e68263379dec779eb83430,
  0x8cde5892230a5b82a8902442d0da0e6e8140450a33e2c8ac29001e682635875e58d1e78cdec779eb892238642d120e07b5ee6d1a6520607d18f7ccfb1851e0c0314e02d002098d9e55a044125642a4de,
  0x1dd4e11045124ee0ac00795e682a098cc297b1de7ae2488e190da0e83c1d84948060190cc344e48f58c44436370ac1d002368d2098cc822b167348380ad656e8990d0008cc81241390cc008da0a82634,
  0x900180a91b3218f18462008031811e40c261ddb6538440600079a36826337941d0a60881dec779eb23ca90adb911045124de3b8010d0008cde78d1e58760881e2488c180a91b3218f184620080318103,
  0x1e68263379635075ec779eb8922386418205310642c521b47b9ed86046120e00600079a098cde57b1de7ac2982207074340609024426074008242d114465a02600234795e7826338760881dde89223,
  0x18026001e779633825de05c1c4bd1d35a068062b816038b20405c0079a098cde57b1de7ae196e0814c41911c4341e007fcde3b801064008d5e58ce1d79ce062ded0bc2e7b9b46994817c1747d211a819,
  0x7941d7b1de7ae2488c1806446094802041700c2605c008d1e709a380691e194613ec260023479d1b320618351e0c026002098cde7796344c5de05d1b184624782640c023220d0c0170021d1b86d6094e,
  0x124093b8de00417001e6826368cde50301d7b1de7ae2488c171fca94c01811a380982b09c3200cd305c0079a098da1d79e3379635030172a41d7b1de7ae2488c190ad128e1ee121ed38018001e682633,
  0x628ea13c4b4541d67c301bd2209400874601954d074007963679e1d82a3304ddf291a88641d05d3083c82849315201c064008263379636875e777ca47780c054726a01782c3546018001e50301711045,
  0x6d5057f9fd7f1fb7e4b109459170534541d378e13804b00857410160911c3251318806488e41bc0e3fc06002098d9e58ce1d8d1e77b9ed0601977ca4030726ae0b269b57f9de7f5fc7edf92c4134140a,
  0x1e78d0694886f1c19f67852058007963682a1d79e098ce3501a0e699df291de17db4031a8268696ad212d01c41857140543c4130021d8d5e5826338d9e78d1df291de0280c7b9ed06013064726ae0b,
  0x280c83912110451256a04c008da34795e7876098cc0677ca477814044cf8062b80e2c811a96de0581811002098cde58da0a875e777ca47780a03006839b46985f1801386417520694841b4481611006,
  0x460e699df291de1805f04df47cc1406817480fd18c13001e718462480170021d79de58d2368ce2488c0677ca40301c06c137b8147b4d282cac8e5314e449110450cc8f2517b050007963682a1d79ca4,
  0x28140701b419120f546411150a00a002098cde58da0a875e78d634839a677ca47786017daa105e205d203f463050008cde582a1d79e2488c11838136d11085013002098da0a87633795e78d63489223,
  0x6d5fe779a87f5fc7edf9268060c42833c060020a796338d21d79e098d9f47cce5838a40701b0cd129945c59ce62ac140020a7963682633875e704ddf291b57f9de6a1fd7f1fb7e4116d0b47d1f383806,
  0x234875e58cc65184fb53e218880a0000401806002368260a8cde58d1e7875df291de04db56a1fe7f5fc7edf90460e6d1a62d0697d1f3028e50500645417165500180079636875e7826338d01377ca4,
  0x7e9f901c110284411449379188381001c008740a5480a001e58ce34829e7875fa7e44d1005839c037ccef7d0494519d04060839a604400876347960b0295213c59101513a99d53ce51b007180023e407,
  0x4441d0c428768d714a2b42a2c044008d1e58ce1d79c4d10058518e703c10008037cc077d1a71846240d211c402001e58cde7876347e9f901ded87dee881a617c606a8490299d16007001e58ce1d79e0a,
  0x79633829e7874027e9f904e0e6981d01c230580a114495a8140020a875e704e0e6985f01d211a4070023579de58cc0f7b8077b4724845f188643d51c7cdf404c0082a1d79e358d1e5826330402008a0e,
  0x1e26894d33100100400829e58380c0258834c0101c0002c0d0101201802008008ce0a79de58d634875fa7e4020441301c14839a608c211104e0745f028694886f3fc0100cc73f00e184e654c4100800,
  0x189200240079e35180651e1203d86402400020010347202000014070040404815020000053e004000053c004000040604007000010180f014000080502006004010020a875e78cde50320e448510781f,
  0x79c173ec60194f548064024000200d01c0500402010120180901c00796337e9f90280982c0900008008050040403407048060240c0021d826337963479dfa7e5ab4341e07d0889a2534c0344c093ec61,
  0x30070040200c01002098d6348cde513c591550b3ca02804030000802c05004040341201803004008cde57e9f90781f34c030251300c008d235]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1.refute 10 10 1023 63 526 68 0x3c0000152a0000000280000152a0000000280000000a0000000280000000a14f7fe4940000000a0000054a80000000a0000054a80000152a0000054a80000172b06cb7f14000000000000000c0400000000000017e00000000000085c20000000000000000000000ffff4b020080106af0045b0014c0180000bdf0000c0000000010500080420000000000000000000000000000000000000000000000000000000000001c3920500000000918004cffffdfc8260ce127e000bc124000ffafff586c91c0ef8000000000146dffff64a82bf20000008dbf6fff000000be7ffe77000000000000000000000000000000000000000400000000000000000000000000a0080000000000000000000000000000000000000000063e0612600e39b700000000000000000000000000007fdd7fbcff9ddc006c3b870e95ffffffffffff0000ffefbfffff0000200c1183009434 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1.cert (by decide +kernel) a hF hC
