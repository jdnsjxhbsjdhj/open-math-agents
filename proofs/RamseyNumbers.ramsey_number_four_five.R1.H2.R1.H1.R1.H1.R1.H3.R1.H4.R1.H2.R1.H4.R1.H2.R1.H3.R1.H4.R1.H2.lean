import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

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
  0x3d4f63a0e639de139c00a7a9d4f4f53d400a7a99a74f73dc009dd3e0040100039a6e9c0e83c4f93e0029da643c0f0004f69d0ec3b0003aa6a9ba70394f53d0029da64390e400a7a779dc00a76990e83a,
  0x9aa6b52e239294e9c05d99854582659cc00a7c4d5398305e700029f1744d6054e002774f802008000053d0e43aa729b4fa238a54e0f84f4fd4c01d4c0029d9be709bc009c6759ce710029ea653da74f7,
  0x88e769c66f52d4c9aa6b9ce751545e12981128000e69c4f43c0ea9ba6a9f9dc010094b5326a9ae4a9c19d0fd9e17a2305e6660e6512960128000f03a4f59d6783f9d4000e839a729ba6a9f004029dd4c,
  0x13ea20013d0e69c0f03a4fa9ba6a730f83fa813f6786c01c6152aa10013d0e83e0fd9fa80000e69c0043aa6e239d8499be2a9c4e79d4000e839a729b88c5214c4a9cc00a6839a70010ea9b9de9f8a8e7,
  0x2540aa0000043b0e69c00c054f141026a70013ea7c3b0f0020069a01d855f42b1a17956c2002d31a9800a7c020069a03c10865850341d4c2a5000130480e63aa40029f04023616a30000100a9a55553,
  0xa7c3b4f43c0e80788c4f126a5a814d8a14aa924a036a6aa2a907021609761743d67aa8000020069aa7c3b0e69c4f43c4c1310640903184504691c03d686a90003b0f001a6839a702b5e571080444c6a7,
  0xa8d85aa01d8712e036ab0003a0e69c4fa9aa6c02a7d3d0f22313c52146a41264a01d4a5345fa96a8864195feaa1a4700f5a1aa000a7c010ec39a71805fc1119e4b00c054f141026aa0029a0e69ca6d3e,
  0x2a685f19951ab4000e839a729ba7c020069aaac1003e759ce2353d8513c1dab130aac00a7e759cc1103580ab0000e69c9dd3e0ea9ba7c0100a9a9ae6aa862988c515101003e759cc0750c40a885f,
  0xa2a2536655e85d120446913fa9c685605400039a729b0e83ca7c02a6a779d62360d9d5f94e1525f54e5eab800a7d7e60c0eaac000e69c0ea9b9de9fa86759ce230426b9aa29146ab19aad5f65796229,
  0xa686866c1304818039855e52e07eae0029f5f18619d9b00001a7c02a683b0f01987011034326152e5e4201a000a7e770f2990ec390ea9ca6c028a6a19d67388c4a6744fab19b5faab03a5f152ae97a66,
  0x536af0f447a92aa036a792d4019c08940680013e0e69ca6e9a0ea99004029de9f0f14b17e2314aa08a8e79da719bd4f01c5192aae140686799f17448582659997b608675fc0e0ad71abc00a7c3b0f002,
  0x8480a84800004024f82e066194e40692c000e69ca68014f83aa6e759ce239294b8a84a1a05117c4053c078a2ae140680003a0069aa6d3d0e69c4f94b17e2314aa08a8e79da719bd4f01c5192868ab850,
  0x4e53a0d6a7002990e43aa729b006770ee9da7d3f1144888c4fa9049929501a40d0a02b616a96093a08669995769a2671a400a7c3c4f43b0e69ca91800457892d7f1a4706843d11e120240c5046900215,
  0x670004f43a9cd785d43d1119c5d400a643c0ea9b4f53e0ec39a722313c1304629a86739293f540485e17a1a44010d9c8a03d01aaa5041603212848004fa77a7e759cc0601e5ea9e5f04580aa80000801,
  0x2c3d506110003b0280c846110003ba7d3d0f03aa81766083d1759ea800000a9a0ac3507d2eaa0004f83aa6e9f9dc01a683b0e69c04c1188c518a6a11a04f84807aa228101785d4449981c995315040b,
  0xa85799d67388ea2aa2a0072110a12f844000e839a703b0f002a693e0069ba7d7906c289ce2384435aa13001c1153d8013e11002770f29f0069a0ea9b4f43b0e69c5e41b99a6592817614114c6115422b,
  0x602a61a0000e839a729f0ec3c0069b4fa739d585a8623928148457913ea853c0784800a7d8061422844000e839a729b88c519299c050158459c0029b0053e8440753e12844000e839a729b0ec3ca6a29,
  0x70cea3c9e172cbf72c00a643c0e69c0ea9b88c4f9cc54146a48a6a11a13f1217aab178a8a2817c401a469002774fa9e2c4b10003a0e69ca6d3ea7c5488c518a6a19d67301ea217d9c8497d1a064ab2a4,
  0x14629a86759ce4a13eaca91785e8f639c6901a5eaaa5f9801606d805fd304c59c19c7017ead679cb0f4479909e2689f50663701cc2ca613a8f22f174788c8445da1a4000ea9ba7a9d4f4f73d4e73da4a,
  0x2f000a6e9f0e43c0e93d152759ce4aa81820505d5959e0f469000020ac35864680005415000a6c01a68541a06952d4f17c5400299a6e9f00801a683c0e93e0e69c9de9ea753d0ecf52c4684fc4815223,
  0x50680029a4fa9ba7e77004020f03a0ec3953c078a22a1014b152759ce4a1a1851a666995601759e058172f0470cd6a1a000a6e9f9de9a004020ec39a703c0e93d52e739981b995315800b175416783d,
  0xec3ca643a00a9a4f43952c5f88c511a05053c07152a19d67392969060145e96666c481a4160659f00d2c0f4205a0c8000010ea9b50d44100690013e0043aa6c3b0f03953c078a85492a28100685a566,
  0xe94b17d4f01e2a88c51152759ce4a1a050322a844608a800b058179456a1204767c680003a0e69ca7d3ea6e9a008013214b17d4f01ea89ce7561623144681424a060140cd9b87019444004fa9c0069b,
  0xccbc645651743d6786800001a6e77a7c3b0e69ca693e0083c0e8689ae6a52c5f53c07a84698aa23144549d67392a085a405aa20661415079845a92019c47021586785d320004f801a6e9aa703b0e699,
  0x69a0f03a0ec39a713d9281888c4f9d673018079795097d80078310cd7f4c4700319e5043d2f000a729a0069b4fa77a7c394f43c0ea2314454a86759ce4a52c5f53c071a26b9a8693201805166aa185,
  0x6793a72c9a27dc030cea3c9be785e23cd1a461e62f0009de9f0ea9b0f039928149ae6a152a12f069321662f0000e69c9dc3aa6e9f928189ae6a88c4fa86759cd4d1a6a86141e0cea9320004fa77a6e9f,
  0x9625f5f41e0c5885a87011d9e32000a7a9d4fa770e69ca6e9f00a9a0f03a0053d3dcf5a666b9aaa1510e73d86888c4f146759ce4a060142f05f19aada897d5f00601e5e078310cd3f97d8885d311c030,
  0xa25e60967a885d0f59e2f000a7001a6e77a7c3b0e43c0ea6b9aaa15122313c549d673600315fd6a1c047679110029c0069b9de9f0ec390f03a2f26b9aaa15106888c4f144549d67317c66ab6a295e5e,
  0x9de9f151691a22313c519d673928c897a5f6017f0ca4b320000ea9ca6c3b0f039a7c545a4bc88c519d67392aa2aa05fa8184058c80029ca6e77a7c3b0e53d0f03a1a223144549d6732f1693211197c2b,
  0x2f22314454a86759cd665e8484fc07a886917c0347c2108185444000f13d0ec39a729a0043aa6c022f06888c51152a19ce4a5a4c819c706783d5d81606d6a480475100402959320000ea9ca6c3b0f039,
  0xa64c8928189d41466c3d2f06888c4f152a19cd7d0cc214c5304811f02004841415100b030f639d3f5414d17dcb2689f700c33a8f26f9e1788f346918799180003ca64390ea9b4fa9ca6a9f3224a05018,
  0x608162f0004f69c0e53e0ea9b0f4c892814060bc1a22313c54a8467058325d607594061022819c000e839a729ba7c6888c4f9d518198675fd840ac670029f00a9a4f83b0069ea74390ea9ca6d3d3dcf5,
  0x97e5e5294d1854e028160a120611690804a00039a729b0f03a9de9f9d67388e4a1446813cc844467678702f25e97d805fc3392c6700039a729b0f03aa7d1119e73678681c2231467592aa2aa05f17584,
  0xa70390ee26444001285632000a7039924bc00054138671a0000e43c0ed9819c00128020069a1304e13555138001284b150000ea77a6e9ca6a9f0ec3c0e64a88e739d6a1150675304a6766a13c709ad7e,
  0x29ba703a0e53f67800a6446674004f43e670000e676620000f03b699750029f5ed650029a00402555500013e0214f0029f9994d002779954c000020056052c001285b5280012858468001285746000,
  0x724694a52d4c5354f54063461659bc4e19d75620556719d9c59e67ce70140b72e180cc18842120013d0f03a0fdcc5be100013d0e69ca6c3a4f83e0fd3f5c007aa1cc00001939cb0029c0e43b5099f,
  0xa16862691690228001c8718c932400a64390ea9ca6d3e008011283c01d3f11448019605845c1cc6e69d610003b0f0391ac4f662230014a4687252d4c53612050258618f6400f84800a6e9c0e43a81618,
  0x9f28a88d611646a619a666037144525ce4f8e21787cb217c0c8b8f639e8ba30c93c4f4784e971ca428c7e2012079d177909ea35e829628a8c9e0013e00a9a9de9fa74b12792c95e82966835f65ba125a,
  0x1141f0d5300ae54908e3394d8352453b96c339ea7c104290002789e0029f1289e1616188c726009e0003aa6c4aa7c3c0e43b00801a7a9da64f54f69ca68f72c6774f8074fc4512287a227a9ed7f9f689,
  0x4fc455126a9ac9812130769e81d47878493290a834cd621cec3b9d7225087bc8700001a6c3a0ed4421dbb6c1b6218870003a3d4a62ad0442daf759ec21c87000020069aa6439a729b4f83a2c6a801d3f,
  0x31cc51d9e1761dc24c78774b578cf02263e90c882a4867d487000020069a1281f0d53034cd675dd2420890029f9dc39a70010ea9b4f69da6402a68b13dd3e128f509c3507d2caa09a3a0e67783d39c07,
  0x4f8b10ec3caa0074fc4507c354c2548f4e3394cc412486f0d8290009dc4a0043aa6c3b4f839a713da769900a9a3d4b13dc270d41f4b2a8268e8399de27c0c0194139c074fc455100a4c0321625026087,
  0xa7002a6a9e3dc4a3d4270d41f4b00caa006504e701d3f11544029300c92016250260e63a048269de4551621c94241e12e4a434cd67c507421f73edd93c1d474482411bb21c0000801a6a990e43aa729b,
  0x1250e87d8e9c560140e8398e75122e0280c4824f09d2c62c8777cb345c94290cc34cd46b0870003a209b029000128f741d087cded209046ec82000f52990442deb250004f69d9de990043aa6c3b4f839,
  0x7b9ac7a884290000e83b2c43c6f1b13508b219737d1bd3e8a4002719d272250004f84aa7a994f69d0ea9b0069c00a9a3dcf50ec3c0e6a80d41f0ac0601d304fc32120452784c43e6f85c4d6999818276,
  0x13d17c602443e0fe3a24400a653da753e0043aa6e9f3dcf52c677a783b0f0e7260e63a1449aa6b290917847529a3d2c90493dbc350910013da76774f8f52c498399d876876298000ec3c0e4b129104,
  0xf0014fe2112041031b46aa2e418a9000390ec3c6b1bc410a40013da64b10ec390f03e1196b331ac7aa3d3508b218775d1aa754eb1dc004f6990ecb10e43c245a60f8465accc6b0d422d747b9aa3e091,
  0x34e54245df1dd4469a6a17c609aca43508b2364f5cca92d63a6d441134004f83b2cc02a693d3dcf50f4b601c2a3508d93d762b81b7f12e3f8e4918b50029f2ce792cc009de9e9e0b30003aa729ba6439,
  0x2188b002994f69d9dd3e2c4f73d498398e84110b7aa3d8fc841d48c7b9e17b0931dc0012a9e0e402a6a994f69d4f8b13dcf50043aa6e77a7c3b0f26f43c4c21e7612671251553a0e6260e71364e0a832,
  0x218846ed0442e3f8f1eb23c757b1e124c840003a3d5b04110b7a49100039a729b4f93d0e84a4fe3a2b03d6e9b269508234000e83ca653d1286017ce7290776c48b1223a0f5b869508230000e83c6c5bd,
  0x9480a0252f58007162201d800a76774f93d0083b0e4f5a669e2ccb13dc60260e63a10442e538fe3c3f4d52388f2207587dec6b5fb785d32ac95408901e9fc774961da471d800a653da74f73d4e7398e8,
  0xf72c4cf958e4378e08047a0029ea74390ea9b0ec3ca64f73d53da68010093e1284e6604d9da6f9c4e71264e0c82a398e8131552510f21d446985f1808c23448244841d9bb424852222e6e23f0f4d0,
  0x4f4390083b2ccb11283e4fc071184e662769be7139c49938320a8e63a09443c4c2b1b21e92e06cd094e3f3f0e123c886b8858648140cce060507e5fa6dc9746d007ee018ed1d204000ec4a64a3816085,
  0x3344d0004a0043b0f2994f8390ea9ca6d3d00a9a0f93f01c46139989da6f9c4e71264e0c82a1315521e194b81b2142521a391958b6245e21400128571618921800a7a9d0043ca669ca6d3e0ea9a3dcf5,
  0x1647a00277a7c521458519aad5f657960760003b0f039a784e6604d4384d0004aa7a9d9dd3e0043b0f13da64392c4f7139989da6f9c4e71264e0c8983a10f21c4d1d83e119cc5ac81950851e8e47aa56,
  0x23400128572208c0004a0085816d58220008494a46918625651526f138675d5881267139dcb0cd8a214860013da6439730460f84d21c760d96b0680f204850029f60c7a140550a18020400a7c4a60583,
  0x4aa76999dc3b0e69fa729a0f0010ea9b12c5a95e585f0130e02f5a60859d7b016911613fa40481168fa3aa748c340a81f5a97f4806a011a05104324c0023c8f0018a2348e23c001345423800a7d7d,
  0x854c8414d2ac705d454188b52a400a7d822d4005291a63d9003cab0029a009512a400a6a9b0052625c009de5725800a7e58254008494a469182194d5308c52c7023c93251750159c678860000258894,
  0x9dcb233000a68014c4c70029a004024c0c5000861bd1a2541409c2525897230a90854c2d94d1504e64467124b90029f614b60006eab4a90008621800218272a4860014a46918254140949686097230a9,
  0x29fa4cfd0016523ce3390e53ba5c3e0fa39e5d701be30cfc0029b0e801510fa002779a8f80029f9acee0029d968e50003c5e8e40003c8c0e300299114e100299120e000002574de0029f964d80029e,
  0x4a451140004a44d13000f576d090013d3a8ea0003c685080014d530940159e4089a271c3734c33cdc440c00a64f33cc00701be30d020029da78f63d800384e040100001783e8fd3f90000277a48fe,
  0x378e0384fc400f639d0240e5d2689c971c3734e530cf32fd083a8f24251336d1479915464797947f46c92348a72bc8a41479000f57c905000ce229d0749052280029241348d2000f57811b000f578915,
  0x594549bc4e19c8f620339c5cb39c79000b92186f4607023c381e48a150921e400a7d7c248001285a228001c0b92186f4608f0cc2125cc50643831d4a4686788c495959b5354c23094258cc0140c3619e,
  0x3c8dd030029e438fc0029e1290f348001284c2e400620790e0210ccc531dcb25ce7066719bc8629c5c154505854b378092bc001285c170001285929c00a7d86218004611a528861bcb91e54b5314d,
  0x84007014035106939d7a681a715866899849da6f9c57a002990e83b0e69c4f8481117050447022505e800a6a9c47d1f0029a0092c4b0000f03a4f56e5bc3f5e0004f43f588004f43d47400a753d39919,
  0x4940d494004fa9a0ec3ca64072a58e02d5218a3869846638000ec39a7002821350498e00299a7c45121845fc6c2a58a62c000ec3c129a669c5a62800a7d845fc6c624004f8010ea9b0f04a0ee9ca7c39,
  0x4996f0f43f5ba6b9a869656a26419b6923018863a8c5b0004a004029de9f174611c057582659994e6097b08d9b0029f1bc5f615900004a0069ba7c5b160110401c4a9296058200ead498000069ba6926,
  0x153f4a8480357f1b46c195a064000a7c3b0f13d0e9266105f1846269a350f83f08570498000e53da643c0e83b12a9f5901d0816e0fc465be3804c5a619260004a4f43aa7e770e43b0f164494571605b,
  0x8401206da6188745480916c00004024cd3909474000390f03aa7c02a685b59125499846416f04d861b47454c5b0013d9dd3e0ec390ea9c0069ba669f0f05b611640f43f5ba6b9a9441a4479400850540,
  0x6038499640012613989498004f84a0ec3c0e69f9dc010ea9b840078297a16c4b9bc4d661789da6b9c66a39d4449800a7d3e0e839a729b0ec3ca69845fc6d618656258b2a53f01d8e060388152816d25,
  0x2a63a0f5a50944ca88089952f88a66025684d0cd42d0a345b933400a7a994f69d0ec3c0e44a3dcf512c4e662769be71398e84390f8fccd33de9334004f6990f13e004020fc468de50178085817a00037,
  0x1ea243da6510a914a3a0f5a5335412c80b266224b40a4d0d194e3f388cf95491350480003b42d0a345b9344004f6990044a0f13e9de9aa7c390083b6184e12da6660529da6f9c4e71264e0cc4d8d848,
  0x9d8499c4e7938330944d5e9a65105200e371203d0812f4b40802d41120004fa9da644aa7c3c0043aa6d3d0ec39a729e9de9a008f73d5646184b139989da6f9c4e71264e0cd261363612025398e84384c,
  0x29c0e43b5050a000f53dde13a000a789024000a669d3a0e60013e2b0d4000d43389133c003d65333400094794b11f0640d120b20029f128010ea9b0f13da693e0ec39a70075918612c4c9bc4e662a2,
  0x589753e85f3e0ee5e018390e0679a500ca72c8d1334e233ca43509095499428aa4390b41090000396ad0b0027726499000a4464e6240cc3a10a1d4aa42d0e410900003b6e50e000f58f10b0013e2a8aa,
  0x1868cf000672bd4f2a8b2170515d5628425206009334aa00001878cd0000100a1c2c80019c79291751daa80810325c47066502a80019d62215032900019caf620b934a6f3f08e5427140d1939d1d,
  0x42c3006578120004112c0349642cd83950b000390f16642c00a68024b9040016267503940323440019c79170515d5628410306032218cf0016119caf1e4aa52ccf170515d59c58a1067903058480a048,
  0x4f8074b8000f23643c0021c2a2d8cf1950e0029f600cf000672bc795844872ccf5414b53cd15d4fa17c763e2a80dcee40ce4474e0694480016119caf1e4480948f96ccf52d4f345751daa80810311e50,
  0x1200019cb2315411441b5d50358944000020053950400241cb39c67622719bd0e2a8aa0013e0190e000672bc901210e29c900002523c671e65b43903589751d8200dc8643ce06792e42c300657843800,
  0x60795108696c32059641d0e5258d8598000f17259000a7c140617c510005414b178aa001cb334e702e7167e6f53c860641650490000672bd881e49072ce79c66f120a72a944291751d8200dc9721819,
  0x11d890029b4ad2b0029b0ea0d60000a6d285a000a6801558900007919d882bc48148555d59c5899d8419e060905a14f67e5002c325e9943f8fd120000045514d635e800060792a8b9219660656800014,
  0x638004f83aa729b4f44a0ee99a6839a7c010f0021185a12d445a83e4fc070fc88941860480e05d374d57f0280b548631899a6144faa1638dc511aa1b4d4008610e53c0949421081686012b0340b72d9f,
  0x18c1a05d524d13302407002990e43aa729b4f53e12a9aa7c3c0ec011684b5103e4fc071183f05535022149400b1615218c6294985aa0228dd741c0a039e2e6944401c00638a06f9c4304a0001c7700c1,
  0x4d400a6c014a8580003aa6d3d1283b0e69c12c5a0f93f8414401c051620801c00a643aa6d3d12a770ec39a729f4f8021684b5103e4fc4695c05961425f008048174ec580004aa7e9a0084b168075f57c,
  0x402022059a80a9b1289b40d5b9390d99000039a729b0f03a0ec0100a9d9de9f8141104c100841c4a9299f8039fc7aa04a9a01846096e5d8369a5399a26599d290003c69d8e0003a0f16f5bc000e970,
  0xc91d5bd26000c81508a512181e4970842001c584b80b4291d4d56f3801b639411b92703d900003a0e69fa729a4fa9b0066e815254a58461452181460219049d380352700039a713e9de9fa6e9d0f03a,
  0x12048000482285432144498631898925c21080b6120000cc25235890004832054229448607924150625900cc25034920dd266792b3800c6510a1051d5b5260003a5b56d0003c68194002180340b4990a,
  0x52d4f9404311d64498002d8b5640600582d8416f6511d62400120611744e1e52618c60624b5640160b6105bd94475260003b691940029f61190000481383709c925945c5354b531890008d2d82749800,
  0x694c853d4442941474365bd260029a551a5001111495c5694f3e1413b83606578684005341606d4c5bd0a475a000001875950029a006166240072c481387917461498c8624200dc2721cc525c192185c,
  0x814b53d264800d62400a6a9c481200029a4bd26000481387949838084af314c725d890645d184862285c4454b02d4f524af0029c525490004813879499506245c1cc20240b6641954b80b681911a9a1,
  0xcc4813879626184940d081682d9902d432535a05bd785300c474ee2a9a13e05c14963624000056358c00a7039895a1001612bc251204e061890c819058b55942096d0b62400584af1204e1e4866405c,
  0x174a72406a2bc33138796954f5a01821819059664750a6ac0c035375a000009374dc00a703981dab00218035686a80c0c90a5bd1d5a000a7d7f6a800121616246c1847369d890029a0095369c00584af,
  0x5e11d03d0a0312b4d0200dc9661d713625b39448000024d134001686b5af1204e6246a1e5aa2bc324b99e3810e29c2506144064165c65b1d0e5258d81d0000f1715c400a7e5f6bc009de5e6b40062448,
  0x360964cd2c0b9a0841784d0ee030f8944693812e67968000024cd3300025090975e021094000c82d0d9412bc000843325c74000791204e2bc330958929c6a174905a10e4b9ad679af381aa0c8748616f,
  0x3e83711d876792b3800c8b476624c81c48d4ac000e43b665890010a4b8051a54061c005a168001680c82d50568000252496896d68002185a1713819e4b9250856f4750a500055a000a703950140000e5,
  0x840481e4255bd783b8f83e8475a04f14c766948d2d8c81857509400a703989d680007484218120af5bd784ad1d03ca7229a1652231487633c20034c54ac001d210860481e4255bd78474ee03d0a3e168,
  0x2e0d5084716400a7c0100a9ca693e5558461432148604e5460217b0027712a9ca683b0f0394f80100a9f2a46e17c6695d559617b5f459148715f1466600e0206c4e57f0c9550012b43a184942053c74,
  0x55432091304e41d4a061189a60f83f5c03e0003a0e69c4fa9aa7e9b02006815541b46555d7c0240e4a1280029b0043a831420029f128010093ea683aa6c3b0e69c6118560832178598312a4e40855c09,
  0x392954c401944f550250029c0e62455000a7d7e54c000e96c4a4000e839a729b815254a57806c7a49d2849c009dc02a6a9f2a46e17c6695d539606d5f12800039a729ba68010083b0f13d0ea050400f,
  0x51946002ab54ca70a1705f800a7d815c000196231c4622352b515555b0009de9755400a7e9851400a6a9c5152b0029b0ea0b164001d210860481e52b4394c4954d080250c8365ec59508580fa4d49c03,
  0xa1412194f2294619c61164001661803c79095901d2101204f1d9aa6bc0d038286b5412194f229a55d461604001e42564074860481644f1d97e164001d21016618120795b17e17ca95180416400a6a9c,
  0x86074840251656f5e11d3b8f83e8479414f61d8164058035aa13d6c09400164745e21803c251e4200dcc5494860348a27981000251d0791643721c8622859000251d218120796405903d815b1aa0340e,
  0x1d19c5899d291035ad391b40012a9f4f80100857196505fc08034284e539000395ad6b0029f5f57c1547400048190c819c4e095186a819058322bcc54394f0805951873174b51640000a191640012079,
  0x611947369ca4000c844467460bc1640d0a0a402ea753d4652461164003206713825061182f02b0342831c211b4af53d46174612d4a4000250501812079219902285c1b5aa6bdad4a1a7184675d453,
  0x6b4af6bdaa164002f0c819c4e165390b466194735f98c03c2d000c819c4e460640c82d0d8af3154f07d462d45d0b4004e44e461906aaa81906a584640004e461af0ac286b4a42d5901746a2bda553d39,
  0x53c042548d01caf3e8921c4431000e1216c5d0000ed745b0001508a09544510000b45919c64150624ac9624c95234071c5505286e5198a010e01a59e4b9390003c0e59619000138611b073541a71c10e,
  0x801a683ba744aa7e5895ea80d41f0ac23979305ce600c8119848712c56988885fc870017419c631508a0b4644e4bc5a1496752e1a6a83e1902d8ee04d272481549c0019c542282d190bc4ad4625893,
  0x9625721d30130150c92a114000e43aa729b128014fc4c158576358b88c651361d0444c002990e43aa729b12802a683b0f0014fc452218b12c4c1384d635516981188c5f8744c00001034284e93000277,
  0x114004e42d19c541151a5284c2314b134720b4001509624c952344d0010e532a8534b51300019c2d511392f17449c6353c45114001508a2bd9021aa804d2e23445114009de9fa64390ea9c0069b4fc45,
  0xb427000c8511650b42315c000ac67321441902d1a4fd3f8450003c0ed790b4000ac2b001390b44e1142b53c4c5185d0ac000b5391144e2bd90aa02b4b9aa1586a0ac00a7148158001391a528701314b,
  0x80b6180000eda249c00a714722000a6c3a50c630010e53d465a19d114611385715c0053d686750e115461754c5342b2f1492d4574440502c2718c2d0dc2021c570029a4b4870000f0752c18c0009c23,
  0x1a56408c2464060000570acbc519494b845175a1474600b4ee040f81a56408c24640880012e1145d6842b0941805060110e45c4ee1a4f81800009414060484b8451ac5d18c03220c84452702c6021c21,
  0x4f8a1284004f4e93a40011c43591300002d43ce4060e400027640240550f4a8000e83c5b90f000570acbc1812e67856380a71745e43c6704cc82d88d09c60000570acbc1145d159a11811d0b4ee040f8,
  0x4ac96360641a88d6a8a2428bb474165bc56000024ecbb000c81c490289bf7209d288003309f2eca2708c4284674e4da288002c5da4e4002c5e819c002f067320643965c975bf2edc9728e9285c619000,
  0x17033084863141915c000e59a190001582b4a86015cbc3b81003cf84c06962564228c8474922350a038714dc90030570002b4a860220572f12e6b59e159af380a7390ee0400f3e0fa39d30624c851092,
  0x180000acf83b8e43819e4b803114612912b15c000ac881812a158573e8f8028043b92b0b50f390c8120183811188d9e02da721c5c084864d01915800158450ad2a180570b50f39048060e01ac6469d30,
  0x67589190c8188074ac9311400114450005615c451846c1cda711400158570ac602f0103e92e6b59e6bce009d306248a3206223471540731b98e15c00254270909616c270002d43ce493418381286792e,
  0x5b2151106e000390ed97288000f03b8d48800068a5845529182f08a01c130441024c562306f15c60190093f86b1b8000053c1ac00a7e94190000095918000a769515c00a7d83158001a045114001159c,
  0x1a10e5306953554595555142b0006e0ac451e42d2f00f5291a221921c14d52d4c1bc00114795291a460680acbc6719d6786e22111288700140b5414b1859b53d4c1bd4d180b559592088a0048e772c26,
  0x2b2589552c9413c530148d6782e0bce06a9710a071000711346f0002b17051248680bc532346e00001578680002b2e44952c45000454611a5286f0ac8c52c4d1c82b0006e0ac451e42d3b8f846918,
  0x23dcd70c470d4f3318c33a8f2280112e8584e4bf4410919d1336c807991b3e4580003b8c48f0002b258955287952c701c84f38c8f13508378af06c2f24847030c7280111c8000e43b5a8a00000256c92,
  0x4996113c531bd5333daa1442f0447963094400cc39d022709b269cd318ba19d39440580002b25895360fa3d8e71b94b13c6f14c94234cc0142e4082f67a5d270e0970e51c5711e4721c028269754218c,
  0x1bc511c4481a0723f8fd1c4000ee331c8000ac581bc516511d1704f14d27110713b8f83e95f8b4400322c1c4000ac511723454c291c400009581bc00160580002b160f800c043b99e380e42bc1b0a120,
  0xa1ad5c52a290710002b14c4f6a8cf0b86e00058160000ac582306f170511c44f248ee3e06e08c2416c860a4580005654c29248000ac71510581bc511708c584683e0ee1582d0a4afaa05b1c4000ac58,
  0x1c8fe3f4290002b161183204f14c6e6bc290a1ad1c451198943792a030923819e01487070b60801d0b429000e45c4ee1a4f8248000ad181b9af6b4280a44f321945d52711071390693f4fe1c400461af,
  0x15724fc421a4420003b0f03900402a7d3ea6aa218584175691184f141609c1860201d0392f198000e69f0f04aa643b5a6a4a95865e45a11a38118000bc1784058000290a4000ac58320291214b14468,
  0x100a9f4fa9aa885d185840f453155609c1860201d0b12f0b000a7d3d1283ba88616105d19818109860f43f169a40f400a7c4a00801a683c0e43aa729b06014081861405a5755b031314c92d0cc0a,
  0x2b0b82c11429a5857190fe144586719e674940140b2306b0f4330fc000ac450a4586719e674562285c14055251530140b0a08c0b02e0703d31c330b0000ee380f4000ad9c6792e58a1040c160b02c,
  0x170860fc000ac450a6100599c6792e5894ba884f14ccf0a1031c061640421183f0002b114291619c6792e675620b0521452852c4f0fe1033c76844160a08d321180f4420b0000ac2c1443f320931bc3f,
  0x2d4a900c00070456719da599e0a4a0040115c02c15cfe19038000014e02c000451e43308438218c72285c02c940a4001141c070000a59c6742c0fc2e070102816b0cc303141c000450a458840160fd4a,
  0x29c48c6f0002b07045aa0355846613d4a6a86e0000286c66000390f03b5a45a0001c5040315aa70c02d00c000053a158000714100c1007a180fc1a02cc700c00a71220fc004b81c1142d5c02caa003,
  0x5419595644ce5b39496360380001c114032bc310d1700b1419b8f80642943c3300c00a766d0cc00a7e6c0a4000703800c330a54167856a9ce00c0e400c000e01c114030443f1682a1b86f0148c16c03,
  0xe0030724c474455bc3f068305c0521447640d4b1c04f33daf6b4424a0460c00003c301686d0c0000ac1c9311d00d6f0e045199415285c14566219701680e3b9aa3e04f1a03f000030724c474452bd6f,
  0x9de870e00058c0b678e03858e0c0000ad880700000c030002b1141c0e03000c665054a1442a5c1aa3b84f3e06800c000ac300e0030724c114351b4b51d8595c0ee03cf81bca04b99d18d8a110030002b,
  0x1f87c1ec9d2847119d17458872328d24c230013e9dca524c002c640230003dde421c003dde71c400a76841b800a64f41a000a7e8319800a768915800a7661118009de8211400a7e8810800a7e600fc00,
  0x5b44708c000acee3e00329d1a219410a9aa1a84f988482eccc0c0521455017d90aa01f08d2e6b4384b19e0fc42114e111856198fa5b28a3d8e710c47a2e8c325083c4683206e3a09ea14e904e8671d20,
  0xad1a6a84f122621a8a70a02f110466383f145ad542a817d900e0000ed730bc000ed760a00006c2805c58411aa4a5ad988460fc170000329d1a218ee3e02306c280bc17161046a8253e9ad9883f1196c,
  0x2b0e0661dc8b198002c642198002c5dd160003d4f7778560029c48445000018b843000390ed67108004fa77260380003b93c230002b00ca74688608c175042a6a84f12038674a00f4113200705c00,
  0x6766f9c4e73e8f83b8b92c82a0bc23330fc348a61d519398e8238dd1397563499046180e0aa540a71091d1104302d9e1bc4107d0848004114dc158bd304581e0672d066358d3225d2208f03b11746c1f,
  0x120b2044e6464e708c3d0a8cc2659d634a65d4fa1d4f83a0ee0bc1f06d044812e0100a6792c180e0104dc1994034c4519c91208843ed177d8040013e2b4670013e2a0450001c0ac1712448150034683d,
  0x5ce01119e6ac0506d1f500dc158bd3ac58068c345c71068003d4f777c1a0002b39ce6198d534c172448405c003de4405c00028120001206a18028000702b00d1a05c542e4d29bc4e124fc239502aa71,
  0x1203d0699d010000ac1c0101200ca7468869be7139c4972c2a1204e151753e8f83b81a0bc1a0002b070480103500d1a1455017d90150d29bcfc238239c4cc264e64643839ca672c750a8113a18d860dd,
  0x29d1a010120685a06c8604c2d038ee6a8273e06a3e8884c0c85b0e3100040019d29d1a0685a0f4863201301c1b0004a0ec3c12c4e8d41a0002b29d1a1204921825060120002b00ca7468040488615049,
  0x738c409c0001003469c2704c40d4000ac040c424234523b8f85e8e72bc034684038d641a91d4280c4ddad0fc4698e64709c1310270002b0100329c481244f14c250581950434598cf4740d6ac1f00003,
  0xac042bc2d3b8f83e8e71680f0c41a00c273208808c6a33c8f1497a0d40c9913798dad1183f00c000ac042bc2d3b8f83e8e70905a03c310680329d1a234531497a09c634b99e3818e1a83527dbf1f5c8,
  0x2b1248e068480300000d4f010000101f00d9c6780c84016054192ed33014030001f010af06803a585a0b810044131e82c15cfe1900c000042bc5a0b4ee090f800daf039ad24863380446798700c00,
  0xc40009c0307c2b03432098743202c3b80f3e1044dc1d024760b97a194cf0b000a7c01a69856085514c5e5582e0002b09c1f1e97814476066a241020221921742c00003438270001f5341f000035301f,
  0x4903d00027aa020168380029c0e6090b0000ac0409c1f0342c498311e8521d8cfaa020141360b4866719d06d1867a0f01c0b0d6511101b0003b8c8350002700c2b3b80f074f84dc760257a33c4f14163,
  0x409c2b06e180b83209819168741e4483225b14d0b0e0762d8a45d4d106c000101f09c2b06c2c4819d0e06d1d83d1683f108810140b0a91d3b85b0b8f8460591a57a4202e0029c0e43b8203f0029c,
  0xb000010030981f09c2b06e180605a0fc420caa80aa910b0061d808674052d45b1654a5d6a2188060029da40080013ea7006022a8490060002607c2e09800a7e8f0b80000c26098009de8e0980006c1b]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x6409218de1701b00006018000100309c1b02806035044dc310242c468a70482e0c85e17578344180b4060029a55c2e000260101f4680804a50a459d0a0120002b09c1f0297014476aa0370b59232007,
  0xf03b6b03b0004a448450019e338b02b841104000e9b3104005dc01110010000184c010003b68c370002b09c0c09414060743204814c762d8a440d755882e0002b00c27030250604814c4f1e406314c7,
  0xdd9e3300d064c5954b7388df2e03b118ff4704b138d90ec003d600138003d60212c003d60311800678454503b24cd4340d71190512c830ec000e5ae12c002cdfc118000ec464183b000b17d04600039,
  0x2c5f812c00a65010f000a729b0f03a0e53e4fda86a4ac0e80012907128006780b014c81204f1e43714c0d0941931414060400ee0e1183b000e73d825300be28dc33bced4550945046000f63204813c79,
  0x28dc33bced715c83a07f0ec00674c81204f1e4371019c6780b014250601483962104cc14c0d064c50ed0c4344a1183a954ca32cb7388df7fd1e3fd1c7f5fe3403c12c56368451383a000f73d60415800,
  0xa703981816000791b425064165ec181e8ee3e00d5054f315af6b4141204f14c74694b63206156975671626759e948370140b004e71020e0e83b0f1c170dc22000d000c23bdcf720c40f00039cf61e4c0,
  0x29c163bdc2704c400400721c5310160002707c2b0351a52aa21846222175648850500009c040ac1f030061e4480941413c530607433cc85701b080762d82e1640d5d59c6759e0dc0502c010584003400,
  0x1d87a3b8f82d80d004099491d588423e80f11c0294073055751d0c80040000a1f008000ac0c0180113c50334010002b09c0407c0c1d87a03406694611897508d9c6759e9403701415004e71020e11035,
  0x280d08d756719d8419e9400b0548d194cf0dc0e10a91110088bd92170010000407c2b09c0c1d87a2d80d018015080211e500903e1d0c829088004000ae10030765bd35164e0628020000307c040ac0c,
  0x5386a694020002b01027030762d814004611b1a500400010270ac0c2d876050060048a320071884d62802694e013d9e72c050040000c040240b9499f11c050029a548020002b0980407c0c2d87605001,
  0x74ab0b402220c801c020002700c2b0340c01801aa01d0b56294903024054611a1c08d0b0cd0885033c010000409c2b07c01aa00d0b56240d9d5e00c940150648d32002146a26485d0140007c0409d70,
  0xc040ac01014ee3e0525e80914c0c019cb1540d0fc2367c3132047039801d086054070002b0981f00c271545214c0d0300664d8f0280817a91240420240e4dc050002b09c1f0045214c0d03006aa038,
  0x30010040007c030100603401314970640a4800203c0901652475620a0010029a4c8020002b07c0c0045200807468142d4010002b01027004053b8f81497a0085514c0c0180702c30654611b1a501c00,
  0x146a217c0621850378060002b07c010111a1e4062d449069910c811480060001f010271e51a462a81681a495650881549806000010d0c525c19014000ac1c004049bc499c44839c1a72c320452000800,
  0x4050080307c2b09d701466ea885f2d44c0e02d044136719d0cd9e67c2902cf81ac02000020041e018000080108405000040041f008054801004c061e80200003004040ac270152004c1131c0900852,
  0x1c032e449068b20d803000030043401c000ac1c09c01010060141f00c542e4d29bc493f01a08ea29c6a8330e7265cb0442a108a00f59d02c720bc4405c43648a700c0000c03000060480200c0001804,
  0xd9e00c000219c00c0000806190020000900857008000040600c1f1e8020000200413004000080507c420080002003a5809000020140607c280200000803a440200002098080080000c02008000ac05,
  0x8013f80100003004070186b0040000c0402c03000050119f010000219d01400]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2.refute 10 10 1023 63 764 76 0x7f0000000280000000000000000000000000000000aa8000002a2000036288000018a200000000000000000000000000000002a2000000000000002a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000000000000000000000000000000000000001dd2000000000000002aa000000aa800001aaa000006aa800000000000000000000000000e08e5d6002000000000000040000004000000002000000000000058020044101200eb8c208400000008048002004ead00f07051106000000884c0a1004ead0000000203003000000000450007084863046107b000000000000000005a20faa2211000080b404002400060220001048fbfeb560178f46000ca5601acee0000bded1400000fffeb5601acfe20003ff9ff5f938000000000144a70003de9ff5f9b80000000000080202802000240860629030000000281c6b80080010901900000000002c0200004c0c0c02d8380004c00310000061840000080000800418000f30100061878022924822041be0002a00000000000080004000200003003e081a14000010434008a5600003000020020000000040018c00000801a400410f9c80000c8006400d4058fa3affffffe5f846049c700012a7fbfffbffffe0060953300000140 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2.cert (by decide +kernel) a hF hC
