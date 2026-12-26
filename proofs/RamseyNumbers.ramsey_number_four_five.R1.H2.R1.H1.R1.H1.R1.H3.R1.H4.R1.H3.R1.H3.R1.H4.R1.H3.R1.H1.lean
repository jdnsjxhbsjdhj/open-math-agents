import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1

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
  0x900023f1a84c123d236b4d801318fc262ee19a802630984802631f8f80209178ecd001318241001328dc7266008d4c6371b004c6351a0045e63187946664008bcc63118004c62f17,
  0x8fcc649240046a3f0484b9a5e008945e5f2e004ca5b2e96802513196cb4011a9441224e79a80263128900263289400266439a4d66d2090c8801098bc8a42009948243200047e6320,
  0x854ca3f170a461ad0d85c32300098c7e131786b861a008c412351921851eb1800426630a85002131f89412511a7339ca737004c82f360046a08f5930021317934940132924964800,
  0x9d88678a3500de7a008fa8140009428d46009906a78008919e76008499a74009427e01390047d3d380044a511798c263f1a8200404833e0c4667d41012320084be8c2610046a1304,
  0x984e5fefb9f4ec733c504fc01048d4a224839f002131f8d41225288bcc45e30419f00a03411f46430004123537743a0012297c924b278c49a6c619acb65d308c80405389cbfdf73a,
  0x974be4925934da6f1893cc0c33d740c272ff7dcfc0685341343e945181477402680263178fc24f94000411289400448d068004c50a85004f644e897c924b278c49a6c61184d65b2e,
  0x2248a4d369acbca9378c186700101c01d0854a249fe05073ee813a9249476201a165a6a12034c011f50a84010449c9401048d4a2248492002631794448fa920041124850048a6b2d,
  0x7fa152892800180e0592495a9402410082cf6980263178fc24f6d40034e45269b4624e017e351ff00698009a459149a6d35979526f1842a501d2492921e8db1c09444a3938009a45,
  0x8d345a2006993488459125e6b2f2a4b41e929f101a8070749a6d378c3a24f251c921412e92802641c0d2fe5c008225d2e00822565a00269148922934da6b2f2a4de30d37d3ec0203,
  0x9acbca8d39f4b52e0f0724a48406a01e4ad1403d00a472450272420649da60082262720084c7d0080004d65e549b8d070d1938e4193068802091a8fc250330004c62f28891fa4e00,
  0x8203c1c7d3d0c41683300003c1f1430184602f304bc00990767200893e8c26211c9401123134800d32691489229acbca93774215282f07b4924324280234d2690009a452248a4d36,
  0x8d4101e0e3ea60620b4197800d38cc8a4d368c348c222929348a449acbca9377a4b97d3917178c12d3182c5c008d412131f894a22f313020866323e2e01a373f180011798c4a511a,
  0x190cd25404c0481a64100795e2e004c82e1f10abd300069c8a6b2f2a4c0c0362f350c610192492e008246a3f094118c01044b18000d32691489229acbca92d4b9788a008bcc62528,
  0x824dcd2930724c00fa7e3f48c436ca5c01318fc262f1170a1400fa7e365fa6000426630e26802641422801a6858c8b9f42e0034c9b22934da6b2f2a462322e239208a0b3025cbc63,
  0x308005c459b17a4a600013665098fc6a09129445e62fa7e3f5e66030bfcc5038788a031042a5c8e487339dea546d2e8381a16a4cbc82358cc640b3e1f5020d091f8c83a0fab8bc00,
  0x304666c4530bfdf6019f00a6b2f2a191a2269d081422c1a900ca974903c58008d411d29700424ca65004e458931600046264989801285124c01383108cc8009427cc40080409d503,
  0x2310d38ba1a8d0964953a3c400436a7c004621ba938008225dc0762491042bb3b8312c9c2925801328fc26511a8941028156b35ce2234b8005d3622985fe607dce94220320005d26,
  0x97950c11975cd8c2ff7d8067c0290485a23592350c923220382063490f4cc009947e121700a5c05197ca5836446a9986a341029c880099411f2970d06c509f4a92488ba220026417,
  0x7dd0082421a18d4a040f884da66000ba5f3593480a93622c84c001014667d4030bfdf62c334e0c4f49191c88ba4acf05a6b3603c1c21494908042540b001320e254002e164988b35,
  0x98c263f1a821f02e773f03102781f88440a83b80084ed531206eea3b80225288bcc6131f8d410f8833b084ee0c408fc40a754108ec00894c6266d004126305360005c459b185fe60,
  0x2d16dccc6230d46ca462cb8925b004c8361b001b2131298c5e091a851b6651f9420e0d070b9d8347786b85c47884430a91574c2e289e510d0da008bc4a513171458f0009944a5117,
  0x7f981f62c99cd23c464e008026692110200e4918c7aeb2d9b4ec4a08002248b368005c2c99cd23d3622a70c00233185fefb23004da440d96db876251100128639d801098246a3e54,
  0x7d8404c641b10140924a810ca10000b8c2ff7d88c4e26341040863130005c2c99cd23c469b11538600119820d41a8d9d6442d95cec100047e64a462870344b24afc8800171166c61,
  0x11888703b9225a721b4f27c1ca200410e69f00410e29e00469629600412251a9435cf0008bc7e2077004c89b0f3b00209098d47dac6d000b859339a4d88a608f18402024e3fe7d40,
  0x2132c34008fc6a13328225dead62188ce21a5d1c8920c4d26ca41a004c83018004a1889e0047d8696004f8f06d118894527064c072a71a4912d390da793e0e0d80234b053800f06d,
  0x3a2400104391cc01320c864000b061724f24211c40132820582a144b9cc1c5c000ba8010369d8ee8516118f023798067c1b752593c187e95174fb0d12c925c4823ca4040724a4840,
  0x600225287228801098fb8d36003c1b446221a8d94f301d8324e0c004c82c9a0006a8071081e0da230c064e6904d018b90000bf9f8730006430103c1b4467348018b88000a680104,
  0x981701601000b8206d3b1dd0a2c231e045400d1c66073062593cf429be9de011ccf80200171cc354038cc13410369d8ee8516118f0220606c6ed400849f49b5114d7c5d4893ca0cb,
  0xb80319301b4ec77428b08cfa0d030a6103c08cbc021106de02f0600234b20d80224870d00224fa0621ca81000425f486060026415010000201000b8020206be9e727400e06f24,
  0x8d44a511798b59ae22409d0e40e410cc787c58834747e0680265098fc6a09129445e62160a8d4687b42170241a3e92c9231193c42a00894a22f3184c7e350405849107d070c9041a,
  0x61785e024d034203207a481e00821c020008d2d01a00821b8180082469b00b000b858018cbe8c06d3c1d846772f214049a2304018157a060320d05cf92e9f1883d240100412131f,
  0xaba267348f1188b36110ac2c181998c3404162499a2f2a86000311933c5e0099074384b262f058008faa434008faa830008fc25ec1600004da78058882a0017004c06d3c088460b,
  0x942ac9800008b85e0f18055d1339a4788c459b058a61a190cd303a263383c4f5e8680128561300050293407400008b82ae899cd23c4622cd834cd160680128893dc5e00008b81e30,
  0x188c8341a0047df0ad9b91858cf6615434000083c6015744ce691e234d9e8180d094484c18a4806042e18c7e180044a511a824263f17988241481420fc787b3f81c7e00891d4b800,
  0x170601e300aba267348f11a6cf4261708a925700c081f144f8c6331f874f21d004c83a1c84118583a4e92494bc0e8022f1a83970013236418980017004300f18055d1339a4788b36,
  0x4204c0c7e3f8dc6a813d8200c00894a22f3184c7e35041a0e0fe7e03824f6811b0240001078c02ae899cd23c469b3d030f80d2483a030205a7c6329958aa3f1d06001124c8e80001,
  0x100751c4f282f47400008b82ae899cd23c462294cac1a5e93c3a00892303400170042c18078c02ae899cd23c4622cd80604318ce8006328b11e8d2a82001129446a09098fc5e6209,
  0x7f82400010c03c601522cd810921918c0b401d3ec12ff0400225288bcc6131f8d412003019825048402038147d3f9f8623e1ba0cf681088240001170582ae899cd23c4622cda7421,
  0x894a22f318fc6a0909183e26e173e9a8641e0fa080a8a291457a310044a511a824263f17988c044241299c067d188c96a821b8e1028408838f67f1a82800010c03c601522cd9f609,
  0xb80230744ce68159b1163c460c02012030218c674003029f069160751e550400212890e8005c01040601e300aba267348f1188b36490c8c605a002414f8350c43c1f0e8240132,
  0x1700410634ace4580a762988e3c468754853118bc14009ca546e361cc9da93e0984425243d240781f138a16c0a00020da654ace540371b0e64ed450cf8261109078f4090003c1008,
  0x300264690e2e8964947860002e00ba267340ac788c0f160751e8d2a8480005049d8ee120c02400850c000022e040141263051a41e22018bcd092138f5d65b090000269358901e00,
  0xe002373284c7e3504894a22f318e4763c432305cf80541019d6ea1ec00faff01bec30060046e651a824263f129445e627c02a0a391d8f10c8c17180c8fa030c0195c1f5d940a4d0,
  0xacce691e230702c654a8b1408d1b94cac240e00250c812000022e043a267340ac78c61201a487a1c258b0d2251128c5e372d324380000ba267340ac788c1d4694c5e1a1108cb006,
  0x17020020504ce0c476111dcd285162726e94048000a6304870832409c9c6e1204800101232a812a12000045c08744ce68158f11838630909806921e911d65b2c0682400008205ce8,
  0x7888062f4916c7aeb0780010011718c1340209d8ee85134e458937688890130e95c300084c7e3504894a22f31410606603759f47a13000045c083b1dd0a627a088906976ce42400,
  0x30bfdf67f220e46e835280c3e6a0c00002089302c189c1d8394b241a02c002e04248ec77428bcf0623416c3e2875a8e763e1bb52601109000022e041d8ee8504d004c63208483069,
  0x18023f1726cca091a894a21f104285cc2ff7d96dcef723089b6032b9598ec81c00c01048d4ca3f288905cb6e723185fefb0c0d468c66397c948c4580c06009945e63129446a0817,
  0x42bac7c3d0983a48421a2e5381e9305c0001063740d37098022f048dcc80d1c8ec7886460b84c0a043507d7650292440c00041d8ee85a0098069c97cd4a803000b802083300e480e,
  0x224874401dcf96ea377044822b2c959beca6d9380600040b80209a01d84c774283c0812111a8540b0181976130bcbe6e0e9c965bc03000045c0807810134013048446a15248ec77,
  0xb8100101cd83326369e02a761108cee06062141c46080b11a1d299581224050ee80030044a50e504802086f03000060300004102e04d00061636ce0c93a1b0844130502567865,
  0x1268da781108c200c0201d24d41f10036020000c06000080c8a024d498da780a9d844233b8401885028101c46a024a48061d904322906bd080391a2e4122d0180234b3048000603,
  0x9446a2504963c9ae14030000408173cc0a000201408008945e56050000c0804004c8092a0200251319481000021702144030000c0402003ec0404010005c087e985fe04000040645,
  0x3680800023c01c00023000800030394c0600010b8109b038000e0504bf80a0001019f8090001c1100038000c02042000e00013e80c00020140c04004ca091a0a019ea46030022f31,
  0x100a060180404db008000e02110080002]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1.refute 9 9 511 63 288 53 0x400000314000000c5400000314000000c5400000314000000004000000000000000340000031400000000400000314000000c5400000314000000004000003ff00ff00000000000000000000000000000000000000000000000000000000000000100800004b9000000000078206030000000000000000001980000c090000000000381010000000000000000000000000000000000000000000000000000000000000000000000000401085c6bf8000000000000000000000000000000048000342e0000d411d84ffff800000000000000001e13f87fc218200000078000081f3e13f87fe21800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000883b13ff2083ffffc00000f9f0000019bbff0003ffbfc00000f9f000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1.cert (by decide +kernel) a hF hC
