import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1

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
  0xe1ed8782208c10045910dc007b2247aa1d7b000869ea7b21c7b00086a2486dec001ea891eb7b1eb001ea891eb7ac00869ea7d1f57d000869ea7d1f4002247a9ea0021a056260021a04a250022486a1a,
  0x4257e0140605975614007ac377b9ef7c1ed615b3009ed000047b400011b401000891ea0dc3c0ec2609d1e7b0007ac377b9ef7c1ec471f3470007c1f17c9ec000376cdb46d4fb0e000891eb7b1ea86837,
  0xddee7bdf00141104d8c01400891eb0ddea470267b9ef7c11d0f43f7b0277b5856d0030140101ceb01400869095f805058175d405002247adea0de1a470267b9ef7c11d0f43f7b0277b5a8614126cc01,
  0x470155d91d001ea090294811c002248683e0f0390501644d09002243ae1a04c3c0e4380f9ae024e005016458e00021a3adea04dae0081238010644280a575380006cc02008007a823094053ac007ae1a,
  0x483e471ab0a4225d8050951d002240de1a7a83c0e43801c014741204c2a619ac08823050165d90c09d1c00224869ea04c120f83c0e42a099764702a002240ddea8683e0f039425126b0100442a09913,
  0xa91c5d9ab0a42a002244243c0e438010095ec2a002240dc3c0e4383803f0582a01002024fc058008921a7d0370f0390e1200251d058107d98d058008921a0dc396b01647404008fc480008921a7a813,
  0x654280550c3ec0089037869ea42405095ae008047ece004024024fc0ec3d44cfb64414054060a17544800869f40141104df87e9fb424007d1f87e8e0002240de1a3adea059090f83c0e5120401144c15,
  0x9039002240f43b0e00800c064182a002240e43c0f8380580800c0641816002247a9f4868eb0f8390582a0fcfb089f60401164416002240ddea868057ece004109094246b804009126d4fb0ec3c7b11e,
  0xa0290891e418006d00300c00891ea868163ac3f0ec3d0aa2305c390459145829055950f8000e437886220e40086a240e6200e40086a2487c390021a05c100e417001eb7d2240ddea7d9ee7bc397c18e,
  0x301e38d7107c2c42ce1001ea86a24058eb0e811654240142b050290401a0791a43c420cd9407800388e1064e10021a3ac11041064250c424007a837059f4098278011e7ddf97edfd7fd09001ea0dc16,
  0x6d4e94542e0651f5e84c38c00868160dc150504510d1b4001f38d0738c0011847450e30021a3ac11040080257338800890163adea8683a045ae010100f995090270a405429700500802db56f9c93b0e1,
  0x7d037059ea7d805638240f80005415001f4055f6380057ec150021a059ea7d03e00d0905015385a8091fb64c2638df77e415000eb86837058050f90905411654e1050104197b389b36d9c8724386f8e3,
  0x3ac150483e0401300c0509424098286543a0fce16cdb56d8fc3a42e3a80a035730940089016869ea3ac37014240541204d950fc3a094280f81000c08389733f002384007a837890250911e6543f09400,
  0x72a072b0ad2816228000868787287e1f48822560448008687e1f4781b0711c92e42c00869ea42a0242800869ea8050a000373f0ea001f47dce90021a04ce30021a040e1001ea088280021a7a81689037,
  0x75c9c31cba2393724c008690a094150483e1e07d1f8ca72a03812058190b448a014c87581612d0530021a72825054120f8ac1a86e1b4934ad3066c5328cb459c530021a729451ac702559a524db2b000,
  0x5806d1cc7a4cc960021a7286b1c19a24c0086882218872bcb02b093258b4224820015a580802d000568801ec7f580b4584a9591a7340964dd3630c960021a1b07175d9a2b000891d724cb927000891ea,
  0x27cd5310a051c960005327015208962080086853094150483e729cb73096220d836ca6288a3579641e4ad5a4960016d1e5cd594a6001ca2b0932588935560584a625800869ca0483e68c7b5688a22d4f,
  0x3c008690a72a03810150483e09605819cb73096765db280a62116527ddc1b86d4ac96001ca72dcc225d3749d1281cd739cf28000869d976dca094150483e27ddc66c6e28000891ea2e48d2393168d36,
  0x91fc7f80f09a0064c1403c007aa1a058eb09043128150483e04025089ab1184404d0c0511b64c1907d1839d7406c1d0d0f6438350b8fa0b1b203cf461053271ca2087c204cf258af2c15e590da2a563,
  0x725c86f9b66cc2500c4441d8811c2c4018910c300021a7a8eb0ddb30a8033f038725c86f9b66d425088150483e040136ad730300d3f44441c464000f3b4f13c03003c007d1ea05a1a094150483e7ddf9,
  0x6800868120f813068183981a000eb721b66d4f33e02f0bc00868373ac306cc033f42a3f00c0380f0280b0e1c9721be6d825054120f8136202c3bd893e5770ac430c819069795f421084000dc0f02c38,
  0x64c4a0021a05045000eb43035001ea05a1a09a0064c140c0003ac166542f001ea09021001ea0dc0f02db30a8033f038725c86f9b609422054303f40e03021115890b02d3b82f0c52106908119b140049,
  0x37400530001646c31000373f42e001ea7d21a3ac370581a054250483e7ddf97f1fe0902a0c013088104301464c0f6cc033f00a0e1be6d9b53ccf50b82b0c4f70cc0e440fd070445e11b07c1400016,
  0x1ac701bd292a400271ca18868280a353d4125462000cd338c43092f28c00891ea2e4ba2395028000729cb731cd739cf0941524d6022d5a1edd06754f2489f002243189c270003ad10258003d9780d082,
  0x281d976ca3500ad5484e138007759d779df2b4007356827c00058eb7aa1a0949e10c150483e0640b6c82c1102404d95134220b526271ca72dcc734cd0d9101f90b27c87189661eca953d45248620021a,
  0x82460000163adea86843054120f81902db20942c1102404d95134220b526271ca72dcc278a5735ce73c62138af741692884e000eb7aa1a271ca72dcc734cd0d81304824441652887b5a49f2a4b71808b,
  0x1ac620021a729a46646b188003ad0a869ea72a03810150483e096058183604c244408621caf578aa288a757e0d2ba0c82c608207a189991b158238902693c1800009415264923094a1bc744e8620020a,
  0x483e0640b6c8250b044090136544d0882d4989c729cb730364404e180621f0a21ed5e2a4b52dd5f285cd2659953cb91380026492518990021a72825054120f96d1f47e3290b57485188c4248c25152f,
  0x1ec50000862bd6c339361f07b5a8c60021a2a8a1679691a8942bcb72d5e35095636465540c30006e1d1334c47b2c0001c4bf51099000da364d830cc43095918800338cd58460000163adea86a2410c15,
  0x328940992d0f0007a9f486a242841d0b42c7d810089112c0aa1103b0f1270981108d0c048c320c88224d53195131c652e95475cb52cd9b6710e2005122998098002c050544d931c00555531406e4cd31,
  0x1f07d22ca75956f1e83c000701bd3f14400058eb869ea0942c110240541204d95134220b526271ca0d9102643c1f07d68c3c000163ae1a7a8250b04409015048136544d0882d4989c72836440ac58545,
  0x30c5700215858a00021a7a88383c830021a7aa0e20c00058eb869ea0942c110240541204d95134220b5262803c0f000058eb869ea0942c110240541204d95134220b526271ca0d9100f83c254931452c,
  0x2ccd8364da180620f0572e4bb238831f4ca5843c001ca4d93d1f0d158483000163ae1a7a883054860942c11024048136544d0882d4989c728364403e842112645184a1984e1885ca08506e2512b4b457,
  0x110240541204d95134220b5262703644136098a24b52c26826000163ae1a891ea0901204d952e4bb2388313800058eb86a247a843054120f81902db20942c1102404d95134220b526271ca0d910138ab,
  0x310c251095000163adea8683c35443054120f81902db20d81309110220250b0446544d0882d4989c72860448892acb31884e7649976c261c09524c5150d2c1f0861b8a77716615c00058eb869ea0942c,
  0x81a072b8a11e55f2540042a0315c003ad0e0f000058eb869ea10c150483e0640b6c8250b044090136544d0882d4989c729cb730364403c2208935512180575747a734952344e310c253424001ca18199,
  0x72dcc29d5e738a273dd0674a7001ca094158943e2847a57d5d2dc8922d5e520a229c744e8a7000af2d5462b8007a890240007a88e238007a88d2b000890bb28000890b92680072857810158943e09605,
  0x5008922c9f5690b21d4f28c0079cad7a1e929c000942c110210562538c2f134280b52627095729cb7303e268a02b08e240ae29c793387f739cf2bca258cd53754555c861cd9f288007419d2bc002b9ca,
  0x28d991b4731d5dc29cae218871446d001d976ddc729cb731ce73cad2007b5748922d655210b2b800729984a5d61f07d2b5d2744ad001d3755d42b400765db729e4795cb732250f8791fc8128ca929c6e,
  0x135070c4470641f14c436c97c0b02d06d26208362589c728240f06d2108c3688a188602544e264510980f001ca1f4ca58495000250b04408415894e30bc4d0a02d4989c728362583e254a2765e4795db,
  0x9d95040008903a0680009428056250f8e138c030a80f020e2050ea0080f000eb5cc140002a094158943e3a5f90a0e138c036cdb56d9be721c90e0ea03c0b0281a085fc0bdfe0c0351144a0500c0b844,
  0x4440e0b0f209c0005919098003ad0f090000dd0108c003adae088008903d04c003ad910200003c1a0562538c2f048210942800c08018ed018007a8270480005810040007d21a7a8130482208df60410c,
  0x40456f8ec0f8e102013078e40880208c460988a6b0330908c1f0c85682d001ca2288c1fc815682a0000f0682505410114288943e384e3020136b0066d42f048036f8213b0330901d0d02b3b40b724e8,
  0x384e3020136b0066d42f048036f8213b033091b60880208c460988c3b40b078e4229ca1442d72dcc4d8711c92b50c7a2008927c3a001dc29c30001ca019b66d40f06815894e30bc1200c21094283b40b,
  0xc0920e83a001d976c0f0682505410114288943e384e3020136b0066d42f048036f8213b033091b60880208c460988c3b40b078e4229ca145e4794ab0c06e0e92b1f83a0000f0682505410114288943e,
  0xf0ac2403d52c731d1364e07e0b4008686c0f400890b80f00003c1a09428056250f8e138c0804c066d8220082311826040456b1b50bc1200dbe084ec0cc243b40b078e40a9ca2288c2add9791e5145db,
  0x48036f8213b0ab2cc2d75c3a128ac241a10b4007a89d128007a89b0e80003c1a09428056250f8e138c0804c066d8220082311826040456b1b50bc1200dbe084ec0cc243b40b078e40a82d228b32ac3a,
  0x3b01e390200cc240741b100340ac2c3c80e19d803d03265cc1688d73795b0c8007a8911380003c2575c3a1344a0f0ac2413212800890c51340009c0f0682505410114288943e384e3020136b0066d42f,
  0x600f41086c6286d121bb65dbc2d4986f5495688819c00891ba1b4007a9b91b000869b819c0003c1a09415040450a2250f8e138c0804dac129ca72dcc734066d82200823118266d42f04803084ed02dbe,
  0x6bca81218a1b0d222d51038007295a570dc1b00003c1a094150403d2b0450a2250f8e138c0804dac129ca019b60880208c46099b50bc1200c213b40b6f8ec078e4080330901d6dc6706c400d02b725c8,
  0xf06815894e30bc4e09410114280f8e1020136b0902b03c129ca72dcc0b427019b60880208c46099b504803084ed02dbe3b01e390200cc240d181725c84c9357347c32056685341cc740c867038f2,
  0x1e95d0800003c1a094150403d114288943e384e3020136b0902b03c129ca0b427019b60880208c46099b50bc1200dbe084ec0cc243b40b078e40389e1e95d2148922d45520871cc746993a1f4c85680e,
  0x1ccb4544d20c80003c1a09428056250f8e138c0804c066d8220082332010115ac6d42f048036f8213b0330907c038a5129ca15e04816060b4270803d2b03c3b40b078e42248b5155a21c32001ca81c85,
  0xf87a1f93115800038066d40f06815894e30bc1200dbe084ec09410114280f8e1020136b0a5129ca15e04816060b4270803d2b03c6d82200823118260cc243b40b078e41f0c80c95d1e87e2c19e4cc88,
  0xf0682505410114288943e384e3020136b04a72857812058182d09c066d82200823118266d42f04803084ed02dbe3b01e3903c2b03d038a5080321595d2248b520731d1380380003c1a0941504225,
  0x738702f1cf0c8d22b4ae1fc320000e03c1a09415040450a2250f8e138c0804dac129ca791e5799d976c30019b60880208cbc6d42f048036f8213b033090700b427118263b40b078e4660511fc872b832,
  0x665401e47f204852248b5a0a95690b21d4f038000380f0682505410114288943e384e3020136b04a765db729e4795cb7302d09c066d82200823118266d42f048036f8213b033090ed02c1e391e677030,
  0x84ec0942b040450a03e3840804c23090420cd9409c000591a08c00019b503c1a0562538c2f048036f8213b0250403e0a0e102013078ed02db611422009ac08ce40cc460902609c2d129ca038321b892,
  0xd9b2158000380f0681538c220340c019b58942f048036f8213b0250403e0a0e102013078ed02db60082309c410602d0c82610c475f04a0003741432000373fc2d000066d40f06815894e30bc1200dbe,
  0x6d9b50084819c53110410c848000373f8670000e03c1a054e30880d03002100480c8480000e03c1a054e30880d019b58942f048036f8213b0250403e0a0e102013078ed02c0208c241284106c2d6c043,
  0x60db0338360906d53cbf2f92f07c0021dd05a87b1b400094066d40f06815894e30bc1200dbe084ec279ca72dcc734100f8181fd6809c8142d5a53c871b0008686a1a8000380f0681538c220340c019c8,
  0x32026740a61b0003ad901b000056250f86e7286a094066d40f068e30bc1200dbe084ec249400408907d99279cb731cd739cf038220340c0a0e102013078ed02dc86d80206c6c0984619c5310c41335b2,
  0x104180b4320984311d7c07c00094066d40f06815894e30bc1200dbe084ec279b60410b1f54f21dd05a8c8291aa1c800094066d40f06815894e30bc1200dbe084ec279cd739cf0a03e3840827ca41b046,
  0xf8283840804c1e721b6114220086714d1810c23000158943e1b9ca1a825019b503c1a38c2f048036f8213b0925001022599279cb731cd739cf038220340c0a0e102013078ed02db60081f1b07208c27,
  0x7283e1a999279cb731cd038220340c008100a0e10206e5008907c8b17c5e1282310046348d60b4320994f2050b1c4bf5a5654b955168c83004f4a81f000066d40f06815894e30bc1200dbe084ec09410,
  0x19c803c1a054e3088026d8536d46710e250bc1200dbe084ec094100f8283840804c1e3b40b6c82c1082b121282cc23114310385c22c8654d541944f00025019b503c1a0562538c2f048036f8213b092,
  0xf8e138c0804c101143107c6e13c0672022009b614db519c430bc1200dbe084ec078ed02db20b0420ad282cc410380d08c1b6c0360900c0c8ab2486a7299b1e87e201685ac88354a52d0994d87c16800,
  0x729cb7300e0880d0301e3b40b721b60086714c231044306c326c1b20d82413c5a2246c4ac2a098da36060168001200f068250a0158943e384e302013040450c47a1f88027c6c0004803c1a0942805625,
  0x1000e0880d0080c0c8066d42d0bc1200dbe084ec2ac6e2486a729cb7308a0a92b1e87e2006c5a8d51f0994d82a0004803c1a09428056250f8e138c0804c101143107c6e019b50bc1200dbe084ec2486a,
  0xa0158943e384e302013040450c47a1f9ce73dd074565749d31c40003c1a09428056250f8e138c0811826060277287c3215a180001680f068250a0158943e384e3020460981809c4804c101143107c8c,
  0x54c65194000a85a03c1a09428056250f8e138c08118260602712013040450c41f230066d42f048036f8213b0ab1b892729cb7302b180714e09e205ce569cf164a4741614346129566184001200f06825,
  0x250b319489541a3300c84a85f2841f0000f3481a09428056250f8e138c0811826060270700e0880d101b012013040450c48917d505a4c02a92a17c00038066d40f06815894e30bc1200c21094283b554,
  0x24c7c204714ac2a0004803c1a09428056250f8e138c0804c10114311b86a7280e0880d030066d42f048036f8213b01e0aced02db60081f2ac5a100460b4320981809c8c0a8611705d2c4d2264955c90d,
  0xa0158943e384e302013040450c46e1a9ca019c86d8220082a0984614c232f4d822d4316800094066d40f06815894e30bc1200dbe084ec2ac1f120280f8e102013040450c46e2486a729cb7301809c8c,
  0x60c809c711c0814b8590001f1200f068250a0158943e384e302013040450c46e019b50bc1200dbe084ec2486a729cb7305a665402788522c5e7384a08dcf1c0bc348ad164c859c4a0001f1200f06825,
  0x3b0921a9ca72dcc721b608802665402245914c232f46f1b1984b87f33426164001200f068250a0158943e384e302013040450c46e7286a019b50bc1200dbe084ec24940215991281f72dcc118bc09998,
  0x5950b128008686b0a80072806721b603c1a054e308802094288943e384081a81f128590a8261185308cbd3606f4fc1f0004a07c4803c1a09428056250f8e138c0804c10114311b8066d42f048036f821,
  0xa2250f8e138c08128462f026060271c08c4fc4a000150a9d976c1f77025019b503c1a894e30bc1200dbe084ec2adca120280f8e102013040450c5c86d8220086714c232f46f4fd9f350d32c87b52024,
  0x765db07ddc729cb73025019b503c1a894e30bc1200dbe084ec2adce73c0e0880d03002040280f8e102040118bc348320981809c70230ad164cc1640075de372dcc7356159c7c164000542a7280f06825,
  0x38c2f048036f8213b0ab07dca72dcc038220340c0adc86d8280f8e102013008100a9d976ddc739cf1285d2c45919c5308c42104bd22886494320983336024680992547c679d174dd2128001285d0542a,
  0x3c1a0562538c2f048036f8213b0ab739cf07c4a2bc300403d120280f8e10201311431721b60880214c2313cc92288b2c0261f8d85804f002242e859001ca765e4795db0c03000025019b503c1a05625,
  0x16800729cb73025019b503c1a0562538c2f048036f8213b0ab739cf07c4a2bc300403d120280f8e10201311431038220340c0085d13c40118d2320320994551c18304274cd1213c00729cb73025019b5,
  0x84ec2ac1f0c0100f5ca72dcc721b608802739cf2bc4f1686714c233247b5a8d434d4513c0013dca72dcc094066d40f06815894e30bc1200dbe084ec2adce73c1f128af0a03e3840811860098b223024,
  0x3b0250a03e3840816846180262c88c0905a0004a094066d40f06815894e30bc1200dbe084ec2ac1f0c0100f5ca721b60880219c5308cc91ed5a350d35145a0004a094066d40f06815894e30bc1200dbe,
  0x3248a22d60098d8168001684f056250f84803c1a09428384e302013040450c47a128066d42f048036f8213b0ab07c300f5ca118d2099450608909c8c1f16017400019b503c1a0562538c2f048036f821,
  0x66d40f06815894e30bc1200dbe084ec2c4252ac2b721b60a03e3840804c220085308c42219252cc905185d0004f056250f84803c1a09428384e302013040450c47a72806721b6088021685d14c23,
  0x7c301709e0f44e165ca449374d85432c755714c16c5b0000f06825054100f4288943e384e302059019b50bc1200dbe084ec2ac4804c450c40e0aced170b11744634826515a50608a224664356f2cc5c,
  0x3840804c450c47a171481000e0880d0080c0c8c111826060272302d165ca1f4ca5693b32c5d0000f068250a0158943e384e3020460981809c8c1684f12013040450c47a128066d42f048036f8213b0ab,
  0x1684f0f8480a0e102013114311e85c520460981809c8c2784e165ca078ed02db64dd36150cb1d4975714c5c8b61780016c1f12825019b503c1a0562538c2f048036f8213b0ab0c0100f45a13c3e12028,
  0x1684f056250f84803c1a09428384e302013040450c47a128066d42f048036f8213b0ab07c301709e0f4460985b5205d4d85e1cc5b0005b07c4a094066d40f06815894e30bc1200dbe084ec2ac300403d,
  0x81c202784f0001f1200f068250a0158943e384e302013040450c40e019b50bc1200dbe084ec0782b3b40b721b6088022ac4a0c05913c7a1685c16c6714c23108436c82c4a0b32414b1d1394e86612800,
  0xc0711643d2405a1d14822512574b02785a0000e019b503c1a0562538c2f04803084250a0ed4e53a1985a0004a72857810158943e096058184803c1a0a0e138c0804c1011431019b50bc1200dbe084ec,
  0x94100c05a0f4c91ed5a350d35145a000067200f0681538c22009b614db519c438942f048036f8213b0250403e0a0e102013078ed02db208c1b0380d105b00d8240b0420ac484a04a07dca72dcc11431,
  0x2013040450c40e0880d019b50bc1200dbe084ec078ed02dc86d80219c5308c4110c1b6c9b00d8241682a1bc5176598350d376c7b521dc42d6506c0008c067200f0681538c22009b614db519c4f07dca,
  0x2e48d699481cc51000cc32d3b10c0006c0f068250a0158943e384e3020460981809c4f1281f729cb7304804c10114310a8702f14a6608821cc8520a642c360004f07dca1200f068250a0158943e384e3,
  0x6825054100f62538c2f138280f8e10205906c460981809c40038220340203032019b50b44a7281200dbe084ec04c1e3b40b6d948514c121c435687d2059e4dd36144541d49757d4c5c8b602c00891ea,
  0x6825054100a2250f8e138c0806c460981809c360c03d02c60220875140b0001b03c1a09428056250f8e138c08118260602713c4a729cb7304804c10114311c40b224885815d2040b0003613c1f0c00f,
  0x6c5308c4222c6f2b9942b4582947b2016e5986806c000542a765db07ddc729cb7304f739cf1587002c180380f068e30880d0300209410100bc0c8ad35ccc3216706c0003c15218d208c180004f07c0f,
  0x6d42f048036f8213b09e1e95d098000c1450f41e0000b0604f1281f729cb730560541d1200f068250a2250f8e138c0804c1011431038066d42f048036f8213b02b3b5c86d8220082a1c1d976ddc739cf,
  0x7856120288943e384e30201311431448300f5311f088680890bc4e1644a038066d41200c213b55154c681a452538030001b02c1813c1f03c1a094150401e120288943e384e302013114312244a72806,
  0x2b03d4c4030021a1e006000561200f068250a0158943e384e302013040450c40e0880d0300207c4f02c1806c300783d448264c4032c023100c80c93335cc151c030002607c1b02c1813c0f0682505410,
  0x3ad8b03c00059ad0100000c050a00b3840d0041a088080080904c0e0040000c0502c0d384286a18f010130500101c0e004000583740c0e0021a0440d001f47d80b000150940f0681000dd70e84d0183c,
  0x597f0240000c01894040083e384e30240705007001ea0a402000010040000c01085fb012260080b3ece003d09004008903f03c0002ce97e40b0000306a2303c39008103a5f9008000dc1661c1000016,
  0x4c3805c088962637d16034080000100c0b0e01704c0f0f8040340202008000016d410000016d009000016cc07000030062538c3e010e1048020d44501c0903c0b04c10004003ad24040008903b02c00,
  0x3b41a0000f084180000801c030380e000110500d0543505c00021060540004c0d0340004ce10500002c3e04c0003c120440002c030100f002258980b02c0001c0904008424df02c00004100240703c0b,
  0x1b07c4b09c00060050980005c4509400005c908c00084010e0220001b07c410840007c0700c2107c000583740821000017201f0000a01c0306c1b000370590406c000680e0280a000110400906015,
  0x3841b1a812008350183d4c4020021a1d81b0021a1dc190000c0202502c310580001c1b1300c000030380708821060230240b094080981309c0d0580c0b844620310b0190a007000eb658280001660816,
  0x100075c0200800760020080076802011dc014060f08e6a1b418c02001dd779df78131785e201800014050003d268056a5b519005001ea23c050000275c6a2b0e0015fb0100000dd7894e30642a0f804,
  0x8409061a8044000440d050150900d0001204033044000441002419060ec04000005be06400018180840809d2204800018260b0060000c02423060216200600005010027300500002011cb01400009ca,
  0x29c57199971c01001c37100a000010240a00400891c202800030230242106507024000041002801001ea7040a000030040a00400869c002800004196fc010001b028030640b394030000d0441c06c00,
  0x6d06306400050011641500018054140641b648140000907c4906c00040260ac190000d0441d06000088012680c0000c060210182748c06000120403403000048012400b000130046a0280000402011c3,
  0x14020280b05c0d088060680e04c110580c05419021cd0601e51889448d51a05001400028190140803411735ce73caf1f0861b418000180941c0201b45c0800006024470700000419064000a83c239a8,
  0x20100503812040170580b0281907946224b35740b0000304c160140205484080130001504c26818150002604c1581415000150100281015000020105705400014260409e01400014130587a03800,
  0xc7300c000180805874024000180a01c0c04d480180002c110208601c0005c160880e010110300d0081006412014070181f02414225123555d20c620180001c01280120000b0440d21c100001302c0b,
  0x100c020101001d5a0040000c110347c00c0000403154010000900c0e064054e0030000903803014014f8010000f0044e0040001808]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1.refute 10 10 1023 63 431 71 0x1000000000000000000000000000000191200000000000000000000000000000000000000000000000029300000000000000000000000000000000000000000000000000014ac4a448000000000000000000000000014ad4a44800077dd20000000000000000000000000000000000000000000000659530000065900000000100000000000065977006596594000000010000000040006d4950001892540000000100000000400000001ff1c0000000110b5f2f35d000080083100040008000443100c79008200140000b4b0002004800000000003187fbff080018ff3ff0f9001008f724b1fde00221c2603000502620c2002000342220120000000000200eeff00001099f5f21800088c401a020100024000a5a88860000404024a880600e0000005a888604e4240202820619806240202020619934000002420618b700000008618618600000008618618700000008618618700030000000000000810000000000000010000000000600050be0000000008000c411240000002900003000804a41c70e01ff000d22830295ff000800830e94ff7b0000000001ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1.cert (by decide +kernel) a hF hC
