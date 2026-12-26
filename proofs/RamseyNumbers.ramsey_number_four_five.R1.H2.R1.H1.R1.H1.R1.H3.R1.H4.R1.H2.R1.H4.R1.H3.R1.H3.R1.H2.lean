import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2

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
  0x9b2719b000a1c34a3400a168744e8c002870ee8b002870ea700027c9b8ce9bc009b2859c26e0026da1a6c9be6c0026ca1a6e9b400a1e7c9b26d9b000a1e7c9b26c0027c01a8a0027c01689002859f27c,
  0xa1c37a5000a2022a4c00a201da4800a201ba4400a1688402900026ea20eaa3c009f001a38009f0029cc009f26e332720027c9b2879d0060143a0ed569c4009b2869b6739b0009ba859b2729b0009ba85,
  0xa468ba3670646969c672746999be8fa32908329ba629262e949ce8aa24330a22f6300a11561a7000a168744a9b002852369a0026e1b6990028807e9800285a20ffa5c009ba883a69600285a1d11a5400,
  0x3a2a000293a468ba367064697a498ba52909c673a3a8aa300a03d615f5646011aa7c00a2021a7800a4e91a2e8d9c191a5a719c9d1a666fa3e8ca420ca6e98a498ba5028a718c10845741df1f69d00293,
  0xa160b8408eaa800a148aaa4009b86faa0009f26e342a700288a16879b9123f6a50d03574dda1aaa6002889b98a730e5a94009ba851b46f2248a832a40026e1aea300288072a200285a20fba84009ba88,
  0x26e9f287339ccac6b00eab10027ca226ea1cce015ccabc69ac0e80edd1ac4009f2889b8cd39625ac0009f2889ba87730cd396258983aabc00a1489ab800a1687442ad0028523aac00285a20fdaac00,
  0x9ba8839eb70026e1bab6002870dab50027c9ba88a14ce015cc1a8cdac42039cfe06a26a9a0cac88aad000a1e6e0f03aacab37686aac800a1dcc74c34acc00a1e889ba850e9141b46e39e01ac08b7eab2,
  0x2f92d0ce515302809e526b4613085b719b6aeebc909394e23909c004dd3a6e2bc0027ca148a22402005334d242aec009ba7c33a5a9645f315c4710009f26e336ba002870f03a8aeb900285a1d14ae000,
  0x9098710963141df12e2c7102c2f9334d5b52b0009ba7c33002005d058cd61400004811ab68e9cab7ac6b5ada9974673ae693a4a8f9c294a86a9aba6fa2a8910041761631e0d303ddfaa96012c507122c,
  0x90861002879ba7c338380f03a7686e96e607a45f3146172861002859ba87a227c008120441f0e81d338380f0ea768e7650363fd141b8671b6014408933c060142206d00912452ecaf8edb80c8ac2b99d,
  0x6e4b34d4009ba87a22859f0023fd14338380f0ea0e9da1b8671b60124c050198384c1f074e7650364408933c2206d000cc2c0a19d6314c1084034dd058d8d73cf020da411dc44bcbe184566d9b54e938,
  0x77c787384011dd271c8379987140420ae2d6b9b03bc5e19a5c69000a2022075b86e52b61c00a2022076596a9a91793a002870e8428b4320ad3a0ac00a1e85451236e9bb2bd2b9153a002880881b6ddb8,
  0x71c5b4d85872de87a53790a474e0ff8e5a400288a16879ba7c330383ed104e9a44e800a1688a1e6e9f03a004380083c56cce3a9da1b86d4401d332b40d805450bd028fb24c944bd84044be5222c3344b,
  0xa1e889ba7c48c420e838570ce019110d84a135140f110008cc8ad6173cea07422769d91b46e1ec83738475940b524cd8213a6925a964604d858791e91753778d883585d0027ca22850088a224bd2f92f,
  0x8b04b4addf58638140428b4328fcad4d42b0c000a167ca1e889b8420e838570ce018361284d0f0fb441230ac5d4ea2355d8d670e9070303a9df505da1c0780340e739854882b002880781f5113a00285,
  0x929061c000a1e85a201d4513548dba6ecaf4ae45184009c2729ce8e7416303c3063d923c05d0026ea1e88a167c3fd14338380f0ea0e9da1b8671b60124c05019830481107c1d39d940d91033c022b061,
  0xa1688a1e6e9f094338380f0ea0e9da1ed1019dce0b4e733c6e1b405074fb628360891488d5202c113662c12c4777d6168450028428b4293bc6183d191c12b8e6452e8610027ca226e39ccf8e0ad4f23f,
  0x6362a0b4470027c9ba871b46f33806014360dd567683a4f000a1e7c880042b00501cad3c18b0f03a56cac00287a20380e58b6441c3c000a202207820528ad0027c9b2879d22000d3a628380e5562b000,
  0x8d1da010cd19c478901160c9382083748401052c761631e00f03a108d9862482d2be2a9311d11c00a166e9f287a201f0e83889cce0f0ea76867014223ee343a41d440ac0d84b4addf8d478045ce10047,
  0x241e3f5414e8fc018af11c00a1e7ca22853ed10074ac4444700c062bd453f4470027ca1403021685bc892bc00a1e85a227c9b81d3ed102b1110d8223a83a0e1140f08a88ce93fc1f89d35014ce4f141,
  0x6102d24e082060e2757a04d4d0a5854912c6e1850023c6f2402e985002859f287a201f0d83a0f22b0881d0e15b018053ed10520115482d09992524410416357000a1e88a167c0e8380f0fb11e2b67004,
  0x2501181a2c3644b61d6277c0a1402b0ac00a226ea16879f047008380e83c56d10332b1570cd3f41f33a2b3a9da1b86d444360881d01805450fb22840105d87416363c7b1e00f039df82c4b24a2c04552,
  0x36608738941744a10961028308b5920cc618b2ab0ae0a464704ae39914ba09c00a1687a226e9f047008380e83c56cce8acea7686e1b510332b14443608806015143ec1f570cd615cf648830b60854893,
  0x741631e08177eaa12dc48b0be4b433795ea3085b161c67b461af02700056aedb5184009f002006429253d1740004811aeaada3a72adeb1ad6b6a65d19ceb9a4e8f9c295a52a1aa66fa2a8909dcf20c7b,
  0xa3a72adeb1ad6b6a65d19ceb9a3e70a52a1a281109c2c0b62c12ddf58450135926369809c0004811aeaada3a72adeb1ad6b6a65d19ceb9a4e92a3e70a5694a86a9aba6f09e0624e0820c5d74840105d8,
  0x12c923340f039c48212d2045d1c135490b193245474b88a9bc0b4b100285a1e7c4b8020e8010f1630380f450702b8ec9162a4b11d930700026e9f0cd0080158de57a85b160c27b5c6192bb94c70002ad,
  0xae41d06c6d450cc018053fc1f8058324cb1635cf0b48351a08334b100287a22859ba7c3fc050191460ccc0e03a0f0ce7686d804932241f444e700402ae41d06d0010041631d8741630a078041df84174,
  0x1c0fd0ae0e2b9344764396d33315c90ac00a16879f2889b92d2492e39c0100ab90b03a58c0f1e0cd074fb4406e1b58c3b1011c1e55e935308c14ddc61c000a1e85a226e9f1110e03a0f0ce768e700402,
  0xac4361b9d21006d74402ae4ea0dcce7607822aaa248410e96303c22018055482b6102b0026e9f287a2285440cc004e7ac4361b9d21006d74402ae4ea0dcce7607877c4b1043a58dc44b82c03c8901492,
  0x2c54758c2d135920ac00ab68e9cab7ac6b5ada9974673ae693a3e70a5694a86a9aba6fa2a89ae8272c5520b59210041761d058c7b1e01003eaa2498224e08174810ac27002889ba7ca1e85440cc004e7,
  0xadd09be8faa5d81e1dfaa84b409c42f92d4bc5da602863070002926b68aa2693a3ea1ab6a9aba73a398f6d0f116deb6d9b5186bc909384e639174009f2879ba880881d3a83a0dc36008010157402c10,
  0x9eb75181152033a56ae5cea10ac94a4e899ce8a59010525d0a3ea977eaa12d17409c483cbe4b52f35c5d0c030002b6a3a72ab692ad2b5a65d1ae027add46045480ce95ab973a4e899ce8a59010526a1,
  0x14511004157d64040500028e9caada4ab4a56b59be8aa86a9aba73a66b6addd1742b89c0270ad46250115cc70101cf1ec301407e5860f45c9f5f43000070a3a72ab692ad0409bdcf1eeb6ad699746b8,
  0x76050aa6aaa7aae832abab01134d4803e2f14c4c308c1711c62f92d158617a9b64d6bc4da4715800a226e9f1d07447d3a0010162f54c4c044d3520cd710be14de514c002f8536bc530027ca1c370ec06,
  0xa4a8fa86ad9ca73a3ab4ad69459030041da9c191a5a9e745d0201d2146300c85651d5103c300028e9caada4ab4a5030a3e6f76a70a86b5a4d91a59d07448074851a2673a2964042300c87d77c4563828,
  0x9f070010cd7306b399cd8843c0e80156c810027ca1e8855001008ad5603a0ed8b6441c1c000a4ead9ca89a2a6f0c0561769b186a4a59d10c000a1c380e62e18400a1c3917400a1c38158009be8aa2693,
  0x230915bdfb334940026c9ba7c9d0ce2b8c500287a166e9f0cc008011ac340d51056d1225178230915bdfb334ae0026ea146c1ac8f2420125000204810027c9b287204340d6740040256c81002889ba87,
  0x9324a2e8ba00272300c89686070c581800096a5917c606c0600027c00d170026e9f285a1cc53386c1ac370d801008cc251d14483a56c940027ca1402004942248a5e094002859ba7c330020046b25178,
  0xaac81ad694a549456e7064696a79d174145a9c7d20117ae9dfaa9d2590452485103c0e5658e7614b0a0328c00b36183598932651d824d418255984646c0c2305c32eabc4d030002a9aba73a3a4291d29,
  0x24840a818e6442876051a7aa2a56abab2a7a3273a3a28515590c2ba03c0e0b4ec52e050c8998c20702cd8180d459a559851d190652e9b06b2bc4d06000293a4a8fa86adaa6ae9ca73a38305e29aab29b,
  0xa8a95ab29aa328eae80f8bc4c711904b4f119493266091e642926472dc79002baa8299a84798152e794c2305c64dd346e5b84f8790020560cd319400a2e70a367274699a8ea4a86a6105d01f6a8aa6aa,
  0x28b9c28d9c9d1a82a16469ea8a99a8ea4a9a95a6aa7a328e1018e0a060040795d14824c115c460000600428b9c28d9c9d1a9c51a8230a85910ca99a8ea4a9a73140417407daa2a9aa9df1018e0a1d8,
  0x1942a266072493e8e23e4a44c0028aa26448e8bb24800a4e91a2e8d9c191a5a719c9d1a666fa3e8ca420ca6e9aa7a98a5e9262e95a5273a3a8aa25835989a5d29f8bd511082d74164634801811d80879,
  0x109d01f48077dd211450738652689991a4b81d3e13000a4e91a2e8d9c1910ca969c672746999be8fa32908329ba6a9ea5e9262e95a5273a3a8aa2548aea9f8bc42741641f480039df748451305073990,
  0x8e0b82d8bc705c241245029615fd1a2e00091a3f2e09400273a3a8c90a494a8790029da4e91a2e8d9c191a5a719c9d1a666fa3e8ca420ca6e9aa7a97a498ba56949ce8ea2a890c8790444c522baa7e2f,
  0xa2a891323052451ae9cf201e1844981e4b804583266071fddfaa91a13000a4e91a2e8d9c191a5a719c9d1a666fa3e8ca420ca6e9aa7a98a498ba5273a3a8aa2630145cf634800b5e184442a709449d2a,
  0xa268da328b9c28fa4291a4a9362d91a5295a5a97a61d1a660ca6a9b1300b0418359180264416342d51eba81c7f77eaa4684c00293a468ba3670646969c672746999be8fa32908329ba6a97a498ba5694,
  0x1e4baa84c836000a226e3c0bb3a0c8002879b8380e5cd744692ec009beb4730b82e8009ba88394b80027ca226e1e469334e5746263a079002879ba85731cd4486f1b5fa8308c1e4009c6729ce8e9be8a,
  0xa7a974a695a3a8c9be89a6c43a920c8c09102c0c041834ae2f53c294ac00a1e859ba7c448437e9a333473115467f5a04052b0028524491002a2a4a314a400846a9800f1002719ca8ea368ca2e709be89,
  0x3c5e1a829e4a695a3a6fa254f042325252d472ba80e07a689960e05044f22d8b60009449d2a8e1c12d8b6002378f52a4b400639ce3b52c000d8a504c9c673a2a8b8c6969c28d9c9d1202a878442a8299,
  0x7c8066d6178423028428bcf20028d9c672a2cd8a504c9ce8a8c69674a7074480aa1e110aa0a626fa258d4b045585df66c7f2d80a0a62f2d80036294132719ce8aa2e31a5a70a367274480a66a8a5e8c,
  0x578d48ccb249e388f9254fcb0878b00013e4a0bc625270029ea604c9c673a3a8a8dd256f9c02c8b4620b20007b1e873ace05a551c0027ca1e6ea20e81b46f06c1a00402abc360dc4076a3173c3a114e9,
  0x10a9ea6295a3a6fa24b63c999738ed4707367a0308e9a2609966e074687f842042c0a68c94e4b40a578d504e332512a4fe38921262d1bf08c001fc7381045a8289a2a8b9c22ea7a71a380b0301036966,
  0x3a01e2eea507800abcf025000a36719ca8b3629413273a2a31a59d29c1d1202a878442a8298a252b08c310a22f6680a1156108c00a36719ca8b3629413273a2a31a59d24ae7074480a66a8a5e8c3c5e1,
  0x74aa8a8080784428bd9f028455842f0002e0be719ca73a384ca368b9c28aa26948c529a5832745d2aa2a0201e110a2f03d46520112c0009c672a3a8da328b9c26fa247907aa1250000781e002889b894,
  0x2c01164d661102f002889f0050694852411091472c0009c6729cc4ca368b9c28aa26948c6960c828745d2aa2a0201e110a2f67c0a11561250009c6729cc4ca368b9c28aa242f252942c2310c428a59d1,
  0xa7a98a5e95a3a8c9be8974880784423c4230c82f8bd4f0300a0a9055859e46a9b5c2a47eaba08c0036294132719ce8aa2e31a5a8d9c9d29c1d1202a878442042a0a7a984a68ea242f2503267a2f03d48,
  0x2500090a4991cb72440008cd81068d9c672a504c9ce8aa2e31a59d09c1d120299aa297a568ea326fa26a4831fa80891ae87529a0d60cab045730bc0036294132719ce8aa2e31a5a70a3672746a0a66a8,
  0x294132719ce8aa2e31a5e70a269a2456660d1d24400a6851a2410a504c9c673a2a8b8c6969c28d9c9d1a82300c850a669ea5d29a568ea301105148ae80f1949a29891251242e49287c91002408f8bc,
  0xa6c60665ce808282442e0a90614d74304c2ae9c670c651551d94023002889ba7c2480201a313a5d0006b97447d1bddf8ac455901f070ce761990a05303d465201114c00a1e6c9f0340d674004028ac92,
  0x7682f1328f74eb58c698a799c0bc009f26e3484c0026e1a82f0026ea20e40b8009b8670a8009be8aa2670a2e8ca3671132739c8d8a52958c696a5e98a79d1a6423144401404174164200108c8320be9a,
  0x20cd98221324c940027c9b8cf2440015694194ba1be8e1f4009b2879ba7c9d0ce01805558360e555730cd1bc00a1c3c19400a1c351540008e6f0aa720b82f1429474cac2e0530026c9d050000239be8a,
  0xa047250470027a9e494002859ba879f26ca201b08a74016220e271074ac0dcea339da33d3c45006510213fce9504cd444364e81125040631d80a0788b1df12c4b0026c9f26e19c060156d9d0ce73d57,
  0xa167c018059c46f0f1140e19c5b41f22d158c5690104b0026ca2285a1e6e9f0ce018050881d06cea9d2769e2712b1415113a888360dd11334e93fc21450385b53c7686733e7b12d8324e0820dd21018c,
  0xac007edfaa68940007d0beb7244238ac47a468aad529a56999beaeab5cf7444dae03009c2c0ad4824c115c4930004ca3e2b12c00a2a8911c6f12c3ca843c002879f03a0e03c8ad9c0093a0f000a2287,
  0x41a0a6007877eaa0f44a409a58b5e10f80a35d4d76c141016004800a14901340024e951f42fa666f252baadc9108e2b11e91ad68a73dd11004dae02b739d0592012a075042ac2aa0e478a758171850d3,
  0x1f42fa666f252baadc9108e2ba4e90ad44ba2a89806ac136977fa2e04971274a7829741e01077d631281200297a268a0beb7244238ae93ad62e136ac11e904a69512e6f0441252173525740cc2c27ca4,
  0x39c1aa98930027c9ba88334e5ac22608047002880681b2482b00295ad47d0beb72442312e999be8aa262b4a690a4c93252ba0ac12a6ab87fa2e28e97a618180010524326743d585df358120002b24e95,
  0xd225008355983e1119865dd60c82c1fd5177e1003d8158d1a298009ba7c338dc36e63290009ba88a16873a900831123f6a50d0357689d002889b820084e7186b326800a1e859ba884401d394fc249fa,
  0x378aa2ac00a18be2f5ee2a800a1e8544a639950d2a000a1e7c9b26ea168824822400ea9d0010d2250083565dd60cc7f77e100f62f03d8158d1a29c009f26ca16879ba8824822184e90e438400ea9d001,
  0x2789b7f97e82c802080a1fde08004325d98778324662d2a0dd2acde426792c0847da809fe7e6ddb86e4b321000a226e3a4843e5f59aa182188400286a1e6d4350e7de6622219a12838721a4ecb0000dd,
  0x359dc584461f800a160175c8f20c9d218009b2859ba7ca1a87a20ce01805268920881b400ea24e74004348940d9f6759dd100d6a6275da7e8a423c900e039184e907e01298a711195752810b0d3a0a0a,
  0x7d129d0a47e8390e01b400ea24c010d2259f4020d444599957542c34e0a255fe218820fc4358de11f9df8411b280b098cdf436151f800a1a87a226d4210a7d2809fe7e4d51f4861b2c000a1c390e07e,
  0xcc2c6583e21a02254962c1811e00f77e2f0f47e000b02c000a1e6ea14b07f48a4420a1a9cd730382c000a2287a148d448fd7fea5440b00026ca1e85a226e9f0063380526892088613fc841b46e44201,
  0x2d0ea0742276a2e07d9439cb200287a203524a31084b40026e9f288a14ce0141e1e4fe2c8009b27c9ba87a22852106e1b4ce01805268920881b400ea24e740043489402440350e039448617e8ff1f997,
  0x2c8009f287a16889b8ce014b22248a4401e730e71aa0c228009f285a1e889b8ce015fdac8b24543b11eb37e9cc1b46e39cfc254358adfe3a8867603e1259565c2c2c8009f287a226e33806014b20d035,
  0xf58103e2f0cd972c8b5099980f9d559cd31f8009b285a1a87a21080f48b9d1965483e34d9875cf576d1d37a677cc85a02689fd039f8b66e1b92d5286f4b50011f481bd2d8009ba7c33a63990df43e15,
  0x3a8350d0010f83f10d9658de10b00f65d5e119df584d60fc00a1e6c9f26ea2285338939d002005100d4340180526a2524a7d3a90006c222106d1b87e6501f3f48aac9fa1ec788b88b80a1076601258a2,
  0xfd980c8861b4802760023c9b25d7d82c0a1fe2f531d60a044659d4598f3405de464a42a109374de866173e4f77e0887da809fe7e2aa796ddb86e4b30fc009ba889f2870e4022d0220e22e084e907626,
  0x440350d19474c1f3f46e1ec787e9fe7648b2583d805814500f8ba2f578490cd97124009b27c9ba85a1a87a200233806014380e512320340d5109d6777f4b43a9000742289a2e3367d3a4ff07dfa255fe,
  0x1fe0b77d1a078009f28523c0601495258a96057b04049002879ba88a1422075003a9100d434124380e5128b9fa3a4ff8048f8307b1e20277c960f58103e2f57831119970c400a226ea1e850881d400ea,
  0x7994228fd014009ba6c9f287018059d0cc008010d03811c7e2683f078220027ca1e6ea2285338060141e0d035442b08acea4001d08a250c46d768380e5128b9fa830e93fc497f8801ea00785d4111d6,
  0x781e00288a1e859b27c20512080fe3c1109d0010080607800a166e9f178231fa5bccd01800a1e7c9b2889ba74004350d0220146aac1da39c05002879ba6c9f288a1422018059d0cc24c02004341f89a,
  0xe4380c43e1119865dd60cc2c1fcee52e2d545d707c3d02cf4581a21203100287a226e2b4390e1d420822805d73a4438b9630583100287a167ca226e448390e0d020061598e9366005e49708800a201a,
  0x10615281f0fc00a1e6c9f288a166e07881448c80d0354427400402ac22b019fa3a90023c905d49526dfe5da0b0c46d1ba010c400a16879f26ca2274028010d03500a2b0762500d0044975254adac110,
  0x8c51300d6f0e8009ba7ca1dccabc69334d05603a0edd10e8009f287008010d03556c48002879ba7c078920e0392ecd00fc08005560fc00a1e6ea167ca201e248bb340390e07944ce844ab07e8fc89403,
  0x23cad0e4388b8e98046d298a7111d434e0a2789b7f9770880a088000c43100285a203106cfb0fc3a1a8310026c9ba7c9d1cc550cd1a8009ba88a1e859f00206c010694a3f4e607cad1203a0d8374455b,
  0x40003034067e88f242010586e5d96126c3d2c07c75844754d31e9657f80f25981014009f002028166049625d79058009f287a166ca226e9d048448ae00402440063f892074348940d00eb07e9003a890,
  0x1726007800952624c8220016177cd607800a148f0580014c7d0482fad8120026f1f42f246b70f273048052e8120026ca1e889f2859b8340d5109d02b004023300524c310788108892896b00e039448d0,
  0xc400a16883f822000121586f9ce8ea6c5d08e6fa2a89a66b6addd1156ad0ac052d12912dfea5690a4c948babaa5e01058a36060004075524320783d8bc0a5f4a25cc11599475c51d0b0222fccb6a85b,
  0xc698278349dc2b5f6aa04d5e5e9040d679300bd95656178649825d19863989b23bc2b00135489239061d6ecb30d4009b2750d000a66a89bc310d065159da0c400a2a8959d661483400299aa04e111da,
  0x2c0c0414758d810b1480ad1a285615e8130ac00a28121586f9cc5d2d28f9bc1ea429b832ad7f8a9016957eabaa24165d01008e8e1556310a930322f8b83202d2951c2c089480b5660f84d60d1d60601,
  0x124d304000a168745831000561be73a6c5d9be8aa2690a460c320162a694a54417e964ae8105d0100001e048561be73a3a9b174239be8aa2455ab4052d1297fa95a3e90a4dfa832ba0584d088a927974,
  0x9c85055810000121745608e8aa246fa3a73042968ba93a801e24a2b2ee9404000a202007800078121586f9ce8ea6c5d08e6fa2a890add2746a8a82a48b9fea5e9e0422b0c69413e0cac1667509e7ea0a,
  0x430520d400a19f0148009f0db2ac49000129625a4c0c116db36c4c617dec714630f400a166e9f288338fb370f698c350028806834002889b8bb184e80ac00a2a899c8535585604800a2a890485617410,
  0x53d0503000a50122ec102028aa242ba59d010ea2a8056660c8090230d19513956a3847a65d61fea80c66faaaa11e49ba6e0a1ea978491a65c2813c32895faa603503562029530f4be2f449796634c0e0,
  0x60d5e4600c00056a268a55a73a38230322b8c69e0300015a89a29569ce8e0481008e6f0c694320bb0ac470d2a1aa299a8080a5a97a887974212894436603209195139d665c7f0a2aa26c355300c03d7c,
  0x9c2d520300cc426742b00295092b409000a16883f02400012040239be8aa2456a6d56a3a730328fa4291a4a9332191a5295a5a97a79d1a66a42020c7e9e005aba1cc427f49b5f40a8bc335201104d66,
  0x6482d5481109c94805ffae84d27d73030009ce8a4a42f246b7ae6b808c270c148128420cd618b40a09c00030121f42fadc910f273ada99746b9a468a4a4101ee6f738ba102b808c4ba5e982c60163411,
  0x9ccb4a3eb678442ae87b7628e08eb8129ff8056127c4d029730457159518048000300c0000cad45d14c7d2e82f2440c000109be8aa24120307d0be99ad891adc7b744242e83c73ab89cc40ae691a4c2b,
  0x8c000326f016b5a28509ccb4a4e8f15529a5672a3aad04023a242fa66b6adc7b251d8ae8747844204a2ea5e988059da68160cdfd5201159971460120000c1542fa666f01695ab4509c89404074ad68a,
  0x26d7d02a2f0cd480441359983579180300004a9b0326f0169514272ab5fa04074156b5a2a732d28fa4e891869678443108737f697a4212aea9e15929a3a01058a08317d20c0a7762f0cd48045665c518,
  0xd191140c51227301a9b018000781104400a4ea0249d104400032a2a629e5141000289a2a6f0400c156ad14005a3a739cab5a55292d28fa429304856a6c617ea96a5e9eae8741cde17f44208e9983016,
  0x1568d04aa3aa02251d720b148064155d49e405fe8a480461e159442054000441e8b8220000c04ea774450120b4a6e905e01613601078009f00904c00031d11404824a73a6e905e016136010480003022,
  0x430e37c81500295064ab378dd99e1638c8542df98648708daa6a4623242406400a19ee0900008c591682408c00a19f10900078dab160230027c36c190000ca4945aac11a45419ce905e01689a9504191,
  0xa14c806cfb0fc190000c04a99a8ea80402204690a46926454189945154489ce95aad787e8161341502d495d026094a9699fe0f8801cde1849fd108a526d76aa80a1fe2f5e433050d95215f4601998e64,
  0x644190041500287a22859f0fb06d110dc010088d448fd8a00402569004009ba7c7e96833402002879f036004020680100288a1e859f01b0694a3f41f0dd118ae3144c035bc1a000192043a1a81900288,
  0x1fc14365fc5f2052700b0000c011170280f5697d591804680a0000c194569c15b054009f00401000018060000c01865ae0569c15b5627304e955a406000100440604815a9c060000c0441004aa305492,
  0x266071fddf115590340f7408074a024740b0000c104425740f0000c018040551708a9ea6227a341e5580b04aa3aea99ace957ea8ca514aa4690a3e972b54b0ca30145d2634804b1e1848451089877d5d,
  0x15a9b746a3a900b000060180001917012ba05422a7812a8c0ba6c14018007ea95014140000c0640501400030060101545c22a7812a66a3a614aa428fa5c1eaeab389e94a568ca35fa55a9a0280b59983,
  0x180ba8481a5694ab6a9ab81174591aa299a9ea4a5e98041da88a9a45c04ae80a0644103dd26352c115df1fe072660560cd9010000300ba8481a52ad7416420060748190000c9cc048856faac12002ad,
  0x7684c004000100a01695a580b01801252a7a822e00400030040280500695a5aaeab412644ad004009f26e3440b0026e1b00a0026e1a406000040100003006abaada840b206950481574404a8c040000c,
  0x74c030ee2300c00a1e7ca143944a2380c0322568018009ba87a227c2b01d070ce39a210e0393c2230800302155528090100000401000040180aad805a5401a6c1480eae004000100a01694ad8019c015,
  0x4400a4297a58f83ea6a03c0031c5497c0b002721402e9364e3280a0000cab8169c82a0b85000e952be23a5e9655aa75ad572a6081ca137891d018009b868010009ba88a167ca1c042b0fc3941c01870,
  0xa9cca30de697c57050000300da429b04d7526c04a5aaa1c57615aa702c189ca97ab82a0b85000e952bd6c29505a3016a882903e669a411388e10481430c11002867bc140000b6b93115e5e04800a1d07,
  0x1595604e23a629e52a905e28cab816042ba2b6a2a5e96a9c041044255c180356c5d5422789b0a176aa8171c6245404478872821052960e3647a5962a7702d1180a02c1105257720c415c666c011002ba,
  0x788721de084141502c123ac29771a51182d064ca79a5f15c0e0025772057199e706400935aa6a05e05400a1e6ea148923cc51b06b444370d96e55ca91060878476050000329b006720a82e14003a54af,
  0x7021024075014a400cd5e00e44c09002879ba7ca2285398c533a210e06b0d86c7446819d124443788d563fc1c0840901d40528ad4017823c890500d0396a509635b09b0a04110976840171c5438b044,
  0x108112789b0a0095da1030c171c6245404478872820a50382d3b00a7700b11a4f7202916e570100003013a629e528ada9da78a80f366699ace203800a226e9f287a14c5398ce4443688438448af88d56,
  0x20060027c01c040000100400030010aa720b85000e9501221a62ab88caf00400030019c82a0b85000e95a500415a9b2bd5688c13a9e96a5e98a78102b54aaea905e016aba8c01818035635b17550841,
  0x11740400001a2c020000c0040401a8e14156196b815a7002434a442ea859c5b4070200a008010028522c0a0026ea20e6020009f285020072348e5b4070000c0068e14004019561593a884090027c,
  0x10050080c0040600c010000514006000020a802000029c805000020b8040000c0080400405206a3020c50d2916519c2e0657340200001ad401]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2.refute 10 10 1023 63 418 84 0xf0000000000000000000000000000000000000000a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a480000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000bde27520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000850c00010006200000000000000000955000014002300c3250a000009000ffd000040000000fbb00000000d00037f100046187300000000880080000000000000012880500004100000d422ebfa6df0000808034c10000000000000000858819c0184060000542eaaf269b0002951000092000021801804987000a012151c887000e1daeef2fdb00090800000420000f4eebafa69b000f46eea02603000ecc260f230b000402c00800000000001300000018e00004800000005180006c285000271804000484a600007f00800002088588440000cc0400006f130000010000001c000cac4600007f00c00020018018540004c0e400007f2040282001e7980fa210029706400c6dd7b470e95ff0900000030200004957b430e17ff39010438ddce0024e733c30e95fff4f850850015ff200532870e95ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2.cert (by decide +kernel) a hF hC
