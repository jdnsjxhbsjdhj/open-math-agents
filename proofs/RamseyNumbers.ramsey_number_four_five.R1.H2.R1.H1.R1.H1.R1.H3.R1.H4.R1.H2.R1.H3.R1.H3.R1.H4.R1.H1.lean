import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1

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
  0x7c9f2000340d6214a8159680086a1b9640083a0f960008365483a0e0023c8f657001ff9523c8f0007fdeb7e09d95800951f87e000835eb7fc9f954009520d834007adff58962002547fdff002547adeb,
  0x9a5b984000b02a0a1519800081e138365494cf83ec7797c009521384c009520781c007add4978007e5fa974007e2547e5f9001eb7fca02800095e5987a2096a5b0a4284a65c001f87adf23325b00254,
  0x3221500214856140021395214850007adf258160002137ca07296640025e97c5315057986107ee6210c44326630100146a61001f84691a001eb7e0d098c009520d324c9002548361332262002604a429,
  0xa151544009520784cc69a0007e1eb7fc3f11ccf99c007c9eb338d70d666001f87fd164580015c6985a65002547fe0d3d6160014250462580009602005a6458214886158825987820002138365484216,
  0x78420001f881ce382400822098200081e54822080020d48d23001eb591640022e8c23e001f29522e8b8008f23e5800058a57954209580d2800e0625e5825f99453151160100599a6710c424a6680b02a,
  0x988394f4200012393d3d002139524e48c00942520e4009596295c0d2800e9765596261544200616097a41842157ee4298a1496c53150431123e0d0c998e3159004018019911a48e081aa0a4f60919839,
  0x9624e94802984007ae0d28652002547fcc593800835f87adff344cf0ee020020d7fe5480e1030e010015180951001f27adf802c0e272000015180562001ff952005440058a5595a579600d03a5c84020,
  0x7c8cd9c0007adf858561002619a42058a009aa6c0a0014a40d9b66e0526f001eb7e09e9b8007e1eb7c89c9b4009aa6b0a26c001eb7fcd29ac007fdeb7e0cf9a8000a42696e690002058a005460380602,
  0x9524390c00951ff834c39840089e28970007ae5489e270002058a00986599a61e8826f5840d9712958c281325b4aa2105161001eb8356358c009be619a42058a005866d0a0144aa6e0d4019c161001eb,
  0xc0f1001f2951f332c00951ff310a00021c972598025595a589740d842157eca0986628502f10c44324048242d0ba6f3c645004b732c060bc00950cb32c0081e132dcb70020d3c4f1002439126f00207,
  0x1cbb3100f0682e0c9d85bc5d0151b770570c80089e1986a1b872290240a8ae2d14c548562b00024095b8854007ae0d289f30022732deb81df884df28a2298a89c7d0147d49e3602d120d900c0137cdd,
  0x134dd76801780736b057161545105d0b40081c08018b83100089e077e20d7ae2b8a2298b22d0c8ae070082889e002277c9eb84e0d7fe5481df88acc38a2298a89f14cf12703a0ec0b03014314a127803,
  0x19f306c1c9902d0302d002277e60d7ae077ca1332e2b8a2298b22d279fa039fb284c4288190b4a57d5f40b40089e0d90e07951f284dff7e22b30cf18a00e150d80b42e9104836645008a53140c05030,
  0x7ad0c4e80084d7530c0084dda288007fdeb7e09f4109f001eb27a0d89dff9521c8a2596820030e499289f15c584e93b1a80d284f127c000e83b554a10020d95248278000be5c5461c966019620094a03,
  0xc40032df45d4007c9f8365610002e0dcc33c40081df27e0d830c0027a4927c000b42d001619721c0be009655180e019865894802938330c03b282683c42d018480349f7cc1c288c31c8730053a0b400,
  0xe6507cc328b18303c5815d3b0bc007adf860d830020d84cbb8b00084e0d9524d94cfb7cc003c6376b0007e2548d4f10021c972590bd51806588025280e610b4f12800701a4e7cc3106c1c586647d575,
  0x2c41a0002f081625442d80c319a9ac0ea389ae6d030149b8050c8b00680c001f82c0b0001f881cae0c800835eb7fcd10c4000b65c8702f8025954603806619609f94a4c0c5ac0ee38938072802e9a13d,
  0x302f9a42058a000b66a9b0284a4100340f9b4b0050059b80f0002058a5987a209a6002c42a0a0e69aa5b9683758cb1001f8398e60002058a004a4100340f9b4b006816051634aa6e0d8059c0b1001f8,
  0x800a0bc00030200242d0000c040200000f7b410001eb951ec03c000b42f081628000c9a4b15900603c1096d29030007ae077ca133383c108da4a40003c0c0bc2058a5987a209a600884350512a04000,
  0x81cf93e4009520784cf880400952073e8fa00183404637b0007e1eb7c901404007fdeb7e10460c0002c0e8852f89a2588d64001f87fce1384007e0e558c0087e1d4ec00030202c52a0000f7b8b10000c,
  0x23935062558d41b045c37108b958007fcb6954000340e6ee520002f7b06f1621e91e46880028b6359081890248878007fe0d2ce48002072ea35002547fcf78b40081cb8880003ea0100c803e61e00254,
  0x802f9ba429024806255008039710b9188091e6d9b8000802f85a5a1a8018b4029710b9188091e6d9b80081e1347e6d001eb42d0b001f881cae2e00e970007adff41e5a000200bc0c0b5dd949e500848,
  0x380000802d4080d4e2740646b201e777d0b2509273275001f284daa9d0000812a0bc0c0b5ef9653b09424592208d4129c5490c06c9ca73001f87c9ab540020a0d99c80004c124e271001eb7c90240800,
  0x19c68909539004495671958000b4204a82f031ef096099bce1582594ec24591de58d2f8ae1e1082e958260366e1590200673046750c0445f8e039c12060069da560020d84cbc9d8007e0e739c007c8e0,
  0x84c330c1b36ac0089dff81df284e28769850c00b789ae3b9ab04c2e0d1967a5e525596002077ca131e06643e73001eb83508420007ad0a428000812a0bc0c0b5ef096090b8e1581de0922b9590160c56,
  0x3b0110b9e17a5b20c275049856540b65800789ea26a75001f284daa6c8266c80081df83b0e30a4ec0022781e137ca2886a1b8700a024240957700996049e22e9870cc306ac1102de96a895099e565800,
  0x84c0201c967a813048c03640081df87c80b0280961412789ea774290992f360d95400d064901204a709c34d49123016734d8001f284d856540b614007ca2175677002277ca138a21a86e1c0282565a5c,
  0x200671f66d9cd851c1ba6540089e137ca2886a1b8700a0261d87c25091969dc0b528330c1ab6a95e6c826794957a411059324d448614009dc0b028093627209a2279624365e204c125280d4be2652800,
  0x6ac0354e40734449c4e1001ff2d5cd00005005776ac007adf8415050002f99469909089000292255061960012a0802f0302d7bc258266f385609653b09164779634be2b8782e9580200e5c4290842c11,
  0x7e2021383b6e8cc0ac4109d57138007e1f281ca35100b868000a02a0b12f6540084e0791650645910012a0802f0302d7be598ac240953b4bd63385de82564035600ba6f879952145b6590160d051a242,
  0x5b00010c475761b001ff7e20d7ac9d046452b595020d410c475759100213020044a11f002077ca137fdf8835eb2740a0253f1a91f43c6664595868112b54802007049e28084e3504311d5d138007c9eb,
  0x9b4a39c81104948138007c8ab66c219c8008ba3002e316f8279b4007e1eb7fd9133c3a0fc3c576560021381e5410c4286cc665591001ff7ae138365481df82749b028b30256c644d410c4286cc85a828,
  0x320bb0f4027896c0020d7adf87ca07350ce77c360d0d79b40528e4508595771270020d951eb84dff7e1f281c9d26c0a1500914d3f5186a160572cc4e1751f5b2563383635c054a12701d1e1c5b780834,
  0x2749b028b3100d133c3a34805010d73383610000836547fe077c9eb7e09d26c0a0253f5186a2cd27020042b413044a35b0450d1e376ccc101e27a890100007e1f27ae5484e0d02e6d774cc334280ea50,
  0xc0179914264667a5690020784e0d7e1ff7c9eb2949c044ad02219024a7028d15a4280a4d2004450f0ce35c3649c0084deb7c86a021da5946b09c360dde635899009e945466114009520d7e1ff7c9eb,
  0x7c9eb7e09c86409294118ae781845e5209c002077fdeb7e20d84df227219028b3024a7294112b5464fe4d15c6a49d695c565098270dc457980300499451e919a780020d7adf202043110ce350d709c37,
  0x1454024534fd461a85815c3e0fe6d28ca4046452b427271e604891269e467c21268007e1f2835eb84e07008a5331d5338291983c358d33ac4d125ea7a49a26800835eb09827358d36fc4d2940081e13,
  0x7adf87c89d26c0a1500914d3f5186a1605733c4311c420d66d3196a340a4270a50499b001f200c012ad9b084a50020d951ff7e1eb2749b028b30149a33cd00d49a0020d951eb81df27fdf82749b028b3,
  0x274112b5307a421265987248d741d1222780020d7fdeb7e1f284e079509d26c0a1500914d3f5186a160572699b0f83f0f0d29b44228ca4319b427012268007c9eb9c8cd008266d1b40020d7fe1395207,
  0x2b413044a35b03f11ccf0fc00836547ae137e1f281dff2749b02854024534fd461a85815cb3268cc0f83f0f0cd3684b10a02540669e0a302de57767904dea5b496268007fdf82b5e925679001eb7fdf8,
  0x3ac6b9b42728ca4271e604402048ad021b467c91085e411c00836547c9eb81dff7e09d26c0a2cccc5a99b044082b4470020d951f281df87adff2749b02854024534fd461a85815cb31386b1009a02004,
  0x335bf5c0281465031cbb00c51000cb7d26d7d42927000835f27fdeb020d43383a0ec3635c05349b60d0073549a0020d7ae5484e077c9ff7e09d26c0a1500914d3f5186a160572ce6711c3e0f15d368c6,
  0x7c89d26c0a2cc0914c545193f15c581a83f91047144cf3316a0d434044d09b4ad014a4020032951404866520a81ac2177c3f001ff7e1f27ae07952138349d26c0a2cc09268ad04c1128c9c338da0103d,
  0x835ff48e4384e547e1f281ded7b9f07c45414c0a024d133e02926373164a932382cd460fc471a86993c5831a4412645328a301c9a02ddd99c9b001f83c5d68d8090293f11c008365490e077adff7e213,
  0x2b408314cb334ce0143c3684b108f14c0af088f10001107d303c4007e1f281c9c09ca37981f771e4244cb001ff7adf87ca0733ccc0d4343426d014a37701f314007e1f281c11058a32940003deb278f1,
  0xa4285c1315b0273340465cb82e8022e0008640a024290a1315b12909d70002024c531001ff7c9eb7e2190280933ccc0d0275b16d001b84c8415b0007fdeb7ca1381df88649d0240a11ca52b19515c58,
  0x5c19b0149135ced715e40f08e1e93972c19231ca6d0007adff354b52d00766c007fc08010b45c0007fdeb81df284ccd4a40465dde638b600402774d61547613c463694f108ba001f27ae078640a0256d,
  0x3c5466d0007fdf27e1eb150533c6190381805c09028b8045b433ccc0d0270d5de6e0d00a80566cf1001f87c9eb81c5414cf18640e060172e011028090a4284c4ba09c35779b8799be104551610d4385d,
  0xdd0d174776f1f4001eb7e1f281ccc0d0270d5b86f8d00a85516005435dc1dd300000f7b4090340e2ecbc001f87adff84e0d81df2344cf8083a4c413049302ecbc12437008db2ec0003ded0280914c54,
  0x199520021383654839f0322107c60f14c5451a370000f835ff7e1f281c5714c547b4090293f0380d3c5b42cc772f10d4c0557d544046360020d7fcb35c1f47d4007e1f281c540a4284a4276f93715458,
  0x1224532a7a3127a002437ae2e7e1f281e4491442998ce0163077231034a39e8007e1f281c0b038a38dc0003df983613951eb7fdf87ca0715ded028097b8531513f7ea367ecc831a3733c49104775490d,
  0x28097cc53150f1518b30fc0d038bb4c1f504c112e1f30000f48ded029ee7c1f126c3993d529ed2300254836139ecc89ec0090e1381e5427a0d7fcc6912458de49928b39ea7b0020790e13950c691049,
  0x28ac0260f294ad020c593e4b924d1350429f0c50020d952077ca130f03e320cb36a7c001eb84e0d95210350c80f24f001ff8b9eb7e20784df233ccc316300d5958c4d0940a30141f2a0c50020d7fe19,
  0x7c9ff7e09d7b40a025952b03c109915c4da1ac122702728ca479811008ad0227267c91085e41380003df87adff90c54275ed0280914d464fc6a1605714644138401ac400000f839f8279ff835eb275ed,
  0x49d5019a7828c0b775e59e413789ea258960000f7e1eb7fc6a275ed028ac2702749dbf049270000f7e1ff835f27ac29275ed02809655464fc6a2b0d134c4e3505101041335b809c510000f7ae0d84e07,
  0x15cc51003c144c8932491440003deb84df281dff7e03c275ed028095193f2b0291443b9586b258da270270dca3799570445d2b5e9264510000f7fdeb7e1f281c29275ed028096553f1a8ac12c4234804,
  0x9509d7b40a2b00914c544fc57160c55186a144cf330350d26d340a32900500c11450ad198089c8122a1480846b77c43109713183709de9798991440003df87adff84e0d9509e14c54275ed0240a4fc58,
  0x1a8d04bc05105b1770d55a8430840777d1e1c644001eb81df2864290a129770270d405358d701c422993202e430020d7fe19028b302453150515180d039307d413044b83140003deb7fdf87ca0d84e07,
  0x4a5dc0d405358fe01c7d3fe43001f27e1eb7fccc91035064d06600500cb593c007c9f87ac778640a0241304643332440d0270d40e341374c805121dc90c007ca137ae077e1ff1dd9533ccc758350d027,
  0x18d872740003e548362e7e1eb81e137c8fd3e0fb1dd1f7b40a026443509a3386a8c0366294035c0304c11014a644a328d18a001ff8361381deb950f83ec778640a2cd1f3f40990d48504121c64f0a428,
  0x269500f037578c5001ff8365481e138640a2cdf3024c594cfb3e05c174773f51f90c0d65644629910a5290f04209ceb7695e01c120dc9d4dc0b2740003deb7fdf881df2275ed024a32ac11085405046a,
  0x86db1768122d805314711b8f76207d065e02ac1561c00950fe3fc7d31400835f87fdeb7ce19028092cc9d344cf75e020e8d201005314510340e2ec9d0020d81e139503a94cfb3e05d1dc713f4fe1f464,
  0x835eb84e077e1ff86409029f3274f192e533ee493e0d1174fd61ccc0d0270d4d33400601cd410c42768e304805910b505c9d00207835eb84e547fdf87c8f83ec7734619028290a0d3018074a4d40d43c,
  0x8b9fa035fb2a0cc8c630144001443f0fc0003e0e84e54835f97fdf87aded0280983e10344c810c443501765cac7e8187ecb63400338c0084df202004278175c0a805817001ff7e0a52b49e0009e951f2,
  0xd991001eb358d6001eb834d348c008ba2f38c000416002a3f48c9d4f67b548bb001eb7e1f27e5ff8340f275ed7b80902a507c1f114c5438cb30fdfa0340e145fb2ec05330d00d49d001f984df27adf8,
  0x3ccd54f5959440d038c17cc0084cc1304007acd535400835eb84e0734cf33ac483cc007ada769c00964248721d0240a87ddb5dd64775ec168741ba169950c969ee001f27ac0401503430654300048cd6,
  0x7ad846100089e298b80069e5e7b0091606e1bca786e34048194fa1c001f27e0a486c007ca1329ca7000e309dee6465e0240a86c2a354052c17c039ee001ee69dec1625e028096addb7cc7497e5a86c00,
  0x5cd030020d84cf03c0007adf240ca000010028b17bd9199c340e0319a8a00d9ac31cd78e26f0203291438001eb35cd70025481cc731c0038e3e7ba318ce1c8ba2a80184608558d182001eb7c98260800,
  0x58152e41f5cc7118d012806f010087a8c2048b900213308c2001f87ae0e835ff83d044186941c6a1606e8490c845735f0ec3a01b0a4424bdc006173001f8835ff2b0b30341850973002072e4b90020d,
  0x3e4802e40009991042598761f09c0a02564775ec162218fa328d06e2817c0106f2e4370d8ed5f66f120159d81291dea91830310f02e40084cf43c00081ced3b400042598761f02809591dd5f0f040c30,
  0x20784ceb3ec004be263d0009520d84cfb3b4000423e02809008030e259098276461d87d648857c776327b0581ba342800440a651d1e32e4902e4000400a02659098276e1918761f591dd7b0582e601,
  0x7b06f099826457300c638b46f000e30280909982644017cd0297d73000e3028090998209e598f8244ecb959221889dd5f232891ec8d06e1bca08b4041d1021a4ed860f40357a30614066176e4fb12903,
  0x340e5b999045ee6b45894e01664007e2076b5ad0005c175ba7b80081d6e5b80002809014012c17c03984000545cdde0a80535582000100280914c546e173000261bda77b05840c000990369c6f1bc00,
  0xd6630400a09d035cdde798060a84101498770578d9ad6085d039175b473045e83081d610007e1ff45d17001f875982000e30280909c2664503609847cd9997d030026902809355f348d950a8280dc48,
  0x85579b5464f05d86c657488e729cb22d24001f881d6a5a80017e6a2ee5b09c540400a7783598c055cc410a90314c09611dc15e366b5821e877039464916d0600206d9f490008352449000150539aa5b,
  0x400a7783598c055cc410a8530d009035825a85815c1107d579b5845185d86c6a4a1695a40084d284a00084db1610009a8bb96c270400a151e67783598c985cc4140c530d0094900d6096a1606b0441f,
  0x5a4009aa5b0d6630d0100280914c542ec2740d73779e60a8410149849169770578d9ad6085d1e877039225196d008180441b2a8157208e729cb22d24001f22a8aa0020d84d22488004926a2ee5b09c54,
  0x5b800791dc235d6000278ae690400a025950a8289a83598dab5cd698045f94e181799100df30dce601d99002690400a0253548c1801c025b61751614044c06440084cc030000836133bd6d002013e85f,
  0x17d5c5700000e2b9a4d696c3b0a2708640a0245c175e32408d5b9b813dd1125ee5701317dea5b80084df281cda744001745c0ec288ae698640a02454178ed1ddd67440d1a940046378816e628490f15e,
  0x995ea1d4007e5fa0a1fc949fe161ea001eb7c8ce5b8007c966598007ca13370900022b96c3b0a2698640a024033596e24053180f91d4828595019475001e32415c13d736e20117890001d1126717a862,
  0x5c8750022b96c289c2698640a0243b1d402241db5983c14c5c1800b5ba0136404179e5460b01d2657a860001f881d18460008ae5b0a2709a619028091d49076d660f0531700b5ba017740417874458b0,
  0x8045f8605e3c93548d9101c02068a53c8000dc363c8d5359ab3c80001c021d4e65e43d04dbf3c80084cf23980001c02398750022b9a6190246048c070089076d661d53d14c5c05a0130253944600020d,
  0x38605ce63171db78db82388f179c83c96607412735720021365166002013b4773c800864098ac603c8286666a1703576e6300c600022b9a619024f2171db0080348cd60d8f2000275ce2b9a61902809,
  0x28096512f044418dd327e4007e1ff2b594000ff2f8032f800834be2f800950ff3fc0002809804ed9ccf25e5dc0180d5ae44644007e16b5ac00952133f5790026c0d50338c0a02427099950a8286640d,
  0x834fc3f0001c47280599000f21790309c261dc69665694366b00c6001c661051746d571d11b001f846d1b002077c9f84350d00160028090352f608411ad6a0441f084be019f906a4000a428b4be00010,
  0x7e0280a55d17ded028b3108eb3684e09c37799bf56413174ad7a4992f00003e0d7e1ff7ae077ca137b40a2ccd133e020a428348047e8722f04716127338da25896002137ca735755e18c376a9fa00254,
  0x7adf87ca070a0293c5ed028b3150535745f1ca5211c230ecd31389a350ad01011334a39b4230000f835ff7e0280a55d17cf17b40a2cc5414c0911cbc268ad04dbf7002708cba08c0003e0d81df284dff,
  0x14ded028093c4b3258233302609c356e1e63402a10405260eb6c5dc1cc0d11d2e160119b557748ad2905d2548e72c230000f3c45414c967b40a024290a0231613f0340e4e5f5048112e0230000f835ff,
  0x3bcd40200405c9e0480d2d5dc00c28340cc0d4b5001eb7e2077ca13290cc368282b4ad0020d7c9eb104424d4d409c04334ad0002609d37290006d02308c006d23608c960000f835eb81e137fdf87c854,
  0x2b4000400a024ad2d5d1098270d4fb4c81107d702e03e771bb0147418c76314bc0083e001f244cbc001950f82a060ba5b40500dcd0f8007e207390ba001eb834d42e00003e13835ff7c9eb7e1ed10442,
  0x7c91434800835d933c0008d990400a0243e03a37654ad04594020b899c423ec07314ff0145f6103e000230400a0f8ad92018954cd96dd10a44148d6d0083e0002609d7c778071845e5e4cd001f87fcac,
  0x7442609cfb7795b01c02010171d0632796d350120342a0599b08c007c9863500033c1002841108b55b55a2b4021d00e670b5000ed17c5e664fc3e85c349d110442568d20002609d5b77863010d234800,
  0x18c035b42b118415602b00023549993b4fc178730f8411096d56803170f90f80033c10028097442609cfb7795b01c02010171d0632796d350120342a0599b0f8000400a024236643e3b4fc33c5e348b5,
  0x3b4fc179460fa6f12441919ba04c160ac2b001f281ca60ac0008c2300023549990ad69170773b4fc33c5e0f8411095a08c000400a7442609cfb778060101727812035cd0f80008d520f8771a47c434f9,
  0x81dda6843e7b40a2ce7347cfd026430358a65667109b13ac0501cc50f80003e0784e54839f27e20d7adff04a733f4f8849ed0280983e11345873302634c0601cb69124f0343e0016991c5d1701002809,
  0x1084827a66020043c09e00003014e60f89e001f27ac0801cf399c343383e000230409f02809665691705d0ae4d1dc3e92c5e17e483fc080109e744270ddb86d42a0ac00124486d49e0000f835ff95213,
  0xa43b4e5c0064230020d648b6001d1098270dcfb7780700804398f00a8b50024d92e48279d12cc260d8771a47c4355818cb300199744260dcfb01c023982a3c1fa014041cca62cc00950fe2980012441,
  0x258972580038d600d64074c2310c960001002896664230c66a0a4289ac2b010053f0a61cc7c7e823000ad9200d061310ac00259990400a08c9f0acb33b4fc1785f2d4421209e2d8ad7780d0381809e5b,
  0x7c5f009c966ac0510609258002585e491f1040b17c25b40c275c99125800491f1040b17c25b09e6a0d663029de7980526096258009b03598d7240ce3028270999117c5e779e62f9dc46e16909991ccfc,
  0x96c968f9a73323f8c67b920ad4f4189425529c02330000bc272f9de40856330008f1f27e1eb7523d028092d8cc09835530d00a9ab09cbe000290a14c2d8007adf868cb300010028092c66a96c3598d24,
  0x80e1258b396e6a0d0cc7f9608fdfd2b65d3380015c58330cc0002d0bc200312a331ef964240953b4bd6377a09592521582e1204a775e59dc754d48e06016709c4956352301b70ccc0000c0802f0b560,
  0x84d9334400834bd2f400080291585b151017a8d0001ff3a8ce000cc330000bce196e6a3382777a0933041330000302d0bc203865b9a834258b33316009d778256b9bc0e878d0330009b996340000302f,
  0x7f0d4858e3848078452334c007f8e160c6138c00951ff3d8e1000290400a920d32b4f116d837a8d4001ff638d3001ff75cd200010028092f4b0344d2060198d0ab8c8d1001f22acab001f284d1134800,
  0x1c022f05c434ea7a811068bc00207760ea001de350611781b3860101c0617198314013900081d6f3500034810028092b64803818954d396c2609e095f0410097734c000400a920ad062559625d34c29,
  0x1b86b574e40000a14c54779e601404244d779043034471606b574bc000279a562028092f053151de798917900d11c586f9579b5d007a371761b23811729cb22c1e002695880a024e40140498ca631465,
  0xa8270d6695880a0241e2f0ef77a0935061178113860101c5c3ba2d5203d0ec7d074eb3d9e807c93790930020d5d0f6002073b8ee00005010d710ce43ae2d01ce11e066434ef0005f1f4a27801d3ac00,
  0x779b8798050102a244d635c2210e654fc0d039395b1be7141c0445524d0d2385d1e9ca72c8b2f0007c9f8438930002a09d620280924e1614c547794679805245e40341f088af088007e2072bcaf00041,
  0x6d2327e4b2fcbd02c0135844118357452c108ef0020d2fcbf0021695d608fe6902405010d698cd710c423ae2d01c0238478198ea3bd0d0447c7a81a3a80081daf3bc0095d608fc270d6690280914c54,
  0x344007c4102c5f040c278f80a7786117979804ed01c06170d1004c51c4d308a02338bc002575823f09c35028092f216934ea3bdde1845e3860101c061de2d089ab35ceb10c2200162546039a40a0265c,
  0xf7fe0e84e0d951ed630f583cf13221032000835eb7fd063e0001a87d1f8f8504771f8007e207464f8001ff640f600010034ea734183ac691dd835a6363a8007fe0d630eb001ff634ea0003155037,
  0x1cd1001991cca6314002f004015f1040b17c10325828804ed3c85d5e407314718b46a344221f8f61f8007e1ff620f6000100380d0a02934cd2028ea010054a66609c3c109394c812044f61f8f83207e,
  0x7c9a23ec000802d0bc0c330296b03640c022c2393407e8ecb12f000405ec60d4d190b1001f1040b17c1039a496028092f0050107e17c5e316168b4d101c021e0663e50d1f1ea06813045451f8008b4e1,
  0x996063f4000b42f08024330299bc410c6029b09f124ce2f0fd0c8b0918010097c02cfe1586791cf92f0007c9d53f8000802d0bccc0a0290340e3417c008072f41892d2d934163b5e1178683ecfd001eb,
  0xb40d4a4355823f09c1402c289a666780434e4120650e4443b451ea949ec0887e14c7666111000200bc2d03129214821f09c661131d822450007ae0d695130002f6fdbd215110007d20c814890e00057,
  0x975608fdfc035298fa320d4289a511771192c51b434931e511000200be34150552711b001fe15d190002f0825d5823f7f12909e695460444405779141505b159017a9110000c1fa067f983450000800c,
  0x8c83509c0b0a269546042c51b43515771e445054799de24511000200b42f0305d171608fc271dc7a3f1151505f799de5b01106ddf10d220dd247a4994540084db349000836136c122001f24551500020,
  0x802f5d5f640e693f515160b69b454454000b40c819f78586a3462d9cc7801c021ac1a281141851500010028130454545000081608fe69975fc445ea46511000200302f445295823f40c02975fc0363e,
  0x3d58345670010ef0191745861454000321640df6019f745d0d1e1150020d7fe5490a4d3d4f5000200bc2d031608fe69546044a63e0d632445152c51b4345c4fc541787e3c912444007ca13449120000c,
  0x6e9d112519000040191c470000bc2d4645414d1865c5d1c4020051c190739d03d0f0db53c41470007ca0736cdb001f84711c000fb2c4641104641490005270018345854464000800c5823f9015181206,
  0x302f0802d444145d40b5823f0a269455198f82740c358c8062c51b15053434937796c7993f1741b25c0d45c717288e715c822915000200bc2d02e700111949c5414d1865c5d0051c48cbf5f41611046,
  0x69919000200302d5823f9a460118414cc1133404020d506802334000802d0bc0c5823f900f5334b09c0023bccd000200b42f032697a80b0a0582d9dd1500627270010322c011004b2270007e0b22c800,
  0x1ff478ef0002d0800c545608fe043f6697a89c86c28902063d6161aa2d0090335529010ef334000800c0b42f5823f0a2409a5518100b05111454fd7a89c818f58586a8b4cd464043bcb00089c001eb,
  0x818b1858ab2ac0008a575823f09e3e9a40a77861178e18045c1dd128d2322acd548cec120ab00112196575823f01c063bc6a444a20481c2acab000270d6570280910cb80dd530a03d7717e0341350111,
  0x89c06c11778274a670018012c81d4443d0f0db4b041118007ca1359511000200bc0c0b65c0465253123354b0150532ec01445033585d11046745ba1244600207481110002f8fe382b4e10000c330cd,
  0xd831448000305e1f8f2771120002d0bc202f0ec33028090292b4b0544023ba021403d811d12ac5611854404ab0000c1605711a5b2583453046000200302f0b45815d606b0e19a5ea2d8462b4322c054,
  0x808bc000db3804b0f15e350000bc20330292fd2392c9f2f0000bc0c0802d33028090296b0bc350ec044ab9740d8e4d07f23b44a707453d0f43c36d6e0080738cc066419945e797c92790ab001122c435,
  0x90cc0a2700a5ac0340e8e4d08ecbc214843c85e2c4fb7b18349d0513c501a1a70c4017453927c492f41292d2d934163f1e10185000020331ac8e4d08ec0e0a029949ec1845e3b579934bc01c064a4d4,
  0xe0bc2ae0614000951ff680ab0002d0bc2033029090282ac279c0500c8b0820012f0bd008d613dd182e0c804f9200500008182dd136c3d2f400830fa804f92048100056150fb2f0000802d0bc0c2ac27,
  0xb42f080e377827330292b4322c0ab820cd2f431008d613dd182e0c804f91b073994a1284000802f331ac8e23a2ae3b38c007e18b2ac004a82d0bc20030cc6b0507bce18e1602b4b08095193a0500803,
  0x65e398ed164607038c000800c0b42f38dde09ccc0a0296b0a10340e8e63b459188307046912008bd8223504c12062644e6485189c0f4771e03136dbc124a10002f0802733029970d68204f82dd144800,
  0xa0240a4e34551265c58154ab459183f80d03871175e4759c9228897295f064874e5cb0f43c13c16541d35187d21c003ed4c155150005a1645353112000200bc2d141de331ac38c240a0279c0a1004b0,
  0x444870002f081de3599c13c0b4451c001d136c4f008d646c000302d0bc1165d464681f008db125bc1885d46d1a002074851b0020d4951a000200b42f3f95002c6a6ed4607cfe000200b42f141de09ccc,
  0x225e57b05517e7422c000bc2d239c97288b225c6224000802f0302d330280902938d1214197778279c00145487948ad0c8ab0441b11831808fe4686a1946646c497a5e19d4125206b470065b99e0f014,
  0x971233599c0443b13dec1551b17674125e917de19d487000200b42f0308738c57141181dccc0a0240a512518ab0607a0380d65dde09e7000a558d59d0441b22c3c5b9e7250927148b00112744410c449,
  0x27e4e82a4a008039a0382fc3c02d2c02c004a82d0bc20331ac141de21def38638580322c2028224e828039a0c713c500002d0802f030e3141de330290902809e70449970048715cab4600e1dd460608b,
  0xc02ccc0a450180022e4d669cfb1106321c8b001eb7fda421c000e00321c380000c02ccc0a450180022e4ec46c870000b3b8db09c380012a0302f0802d140cc6b1ef38638580ad0c8b00c60206e08,
  0x330289c02777a6c140465cc56404ab0000c0bccc0f40b0a05022c812ac275cdde338561190122c000b42f0800b330280a512141e39c0bc235de13cd6238922ac0d039c52ac0002ccc0a0291605774092,
  0x2c503307e180bd2f4000bc0b330280a6709b0ab09c35778bf2c45e3c9842ac000802f2ac0b9b0cc6b23b336392b4bf0000b330280a43d0e20b22c0100e709b0352ae0c5a4fa804b11b08b0002f0300b,
  0x7b81b6e452118000302d1417302c27330280a51278c462483180888570460000b330bf160572d8bd000200bc8b2ac0102ccc6b0a12f4bf8ee392b4cd8083882e0c804f9200a10018340505190bf0000c,
  0x17038000200302f02ccc0a02911a37880320080d8d4130481899139920142703d0f0319b0ce0e0490044f604d731038000200302d02ccc0a029140118208b2ac012851278c8d2f4545cc464591808c71,
  0x65a148008862588c4f0002d0800c0bc3802c259653b14164330295f177008ce5817e77a2b6b239340188ee4860e4090846000200bc2d0300b330280a4506b0382c1db5de39448278ec9013cb118169,
  0x4ec2514164330295f177009de8ac300f0ce5f84404c46898ad0c84f06c141485616d02004b25fc06118000b40c0802f118328200b0e2594ec2514164330295f177008ee82cad339609022b9088160e65,
  0x41d5e5506b1090c2b0ae5f01106de177c06204007fe0d3a0320002d0802f030460e00b9653b09450590cc0a57c5ddde8ac283405616cad0c9019dd023901105001280b2018010002d0800c0bc3802e59,
  0x8761f09424028094be2613c818922220400835f87adff89e1381df28a00a8a62a090250252f0a5959661d87d648ad044186941c6a368dc0b8811e0669cd101ac024317c20400835eb7fe077e10441869,
  0x68446002168b46a0e0006646428032000bf3e53a6647b1ba1642c6a3440b0002d0bc0c080cc1400b964290e22b0953b5dd645f00211801148330ee710ca555824090983206657a801002278a2298aa59,
  0x200bc2d2fc501490218c6442cf94e8700187b1a07851a58206152da639b25b0d4060026284081002544007b001991b65a148009965a14000004bf0100b0ca160e065430021ac6e6c8460e00095213,
  0x800c09016054b29740d0608823551810900b83330de22e433001f87fce2240007fcb4234007f1fb220003ec889b035134000bc2d2fc5018c6842e150088844c4d1303622c4c001f237c8b001eb6a488,
  0x2fdfe0e050818063c8691b0c51cc083e47b1e433018000ce629a04c124330025484cca130000800c0b42f9644c134240953b9dc334d4920cc00248a174448248007ca13374a1000360dce73c02824800,
  0x7f8523f488734a054408810901ec00080010303396449120a13c23e098360204d4ee218ca34404a01484d0026c2c44214838134007ada80e0004a8207be629a08127c489624c9acf55823f9043300001,
  0x744260d8371ee6c2c5601485090a40220f0464081a4921ec007ae0d424920002f0800c0b5950a80d9c5cd220000302d0bc20004060144d744370cc278fa5900c244ee71886228ca248d0f4405029740d]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x98278ca214ed139b0ac194356542a0a14d038ad18cac0020d7adff951f8411061a5071a8581b8f7430e55f0022b400099139b1190d4692c4ac0010128052148006645260cab00020004060143300c4d,
  0xb00d065354acc2058b4002342b0ac000ab405023c8691b1132b8241e55a2c0007ca07440ae000010bc2d018052ac7b0cc528d0ac285d16544a0a82c2e1df4d42e0652b4e0162b4000302d0802f9663e,
  0x2b8244ec795922178e220581523c8e891c73d097035cf3081901800285d1128bd0002d0042f2b408018052ac7b0cc032c0ac285d12d02a0a02c4d9e74b25b25c160b9e6784682d0000802f0b4a16542a,
  0x2d5e11a04d001f22a47b000012ac3301901408a01a4081bc4d74437398f00a86f0016d44c241bc0001806000200042f0b40c0180500c339647b2acad020b42f42609c6f2b101408503c8691b07344ccf,
  0x180600001018330100502cbf43832858654306b1b8469cdb234406000060cc6f1356d2b02a28433000200b40c0042f1be340ce590184d7463e098270de3286e2129c0d0393b048194ca6c2a87b0443e,
  0xca2b25828118f26104d00001030040cc0501a2b2587e0a129744311244619466298f9664775504600001030068ac960107e4a6020a0059d05f31550858771f0f911800858fc664330012a7bdf00c800,
  0x914058e0af118141340081df27e0a311800018060002d03020019f10ca2b118969a5ac3cc4d1785f1be163462d1987800807435148ec1a8e40600020030067c4328ac469b160908239006f0000c019f1,
  0x7fdae1f800030200bc2d004061be2b258289a453150577a8e432e1a2841b07c04661d6791c92447c0002d080ae4340201c57069ea1ec00160554346f0012a03020004067be629a0bb25a6f1209b9adac,
  0x5547b0000c004200bc2d8ac960a269018531505d1bc7b3cd0348ddd0103b039294fd5515c3b000200bc010302d174061bc544522b258289a4531ec66321461f047039be79427284044a6021f8d91ec00,
  0x4b5e90587b000010802f0303b8ac960a269018531506f1f05745c470200d039396f9dd0482701d2978a021f0000186f0a2691ec7c3ccef1f8071f0007fd1d1f80000669010054a66609c4255c7c00202,
  0x108c6368f14c0277d16c0440f0002d0bc010800c8ac9614c5415e361dd1711c9c51808034184a503088072a88f0000c0b42f0807c0ee2b2582801853152020c5561ec2715c777451711d461240d06275,
  0x9a4967a8280209a4a44209d030d66d32de601c46518993bc11079e91383707800004200322b25828018531511711c080340e4a5dc03c2203c0003dff952077ca13321d77b40a024531518e0100599a67,
  0xec1d2c9e8260420020d84d710ec00005dc7909108800004a14a40407800004200bc0c8ac960a269018531503b1f07b23c0f161ea3901e1f8044a66d088461081103c007fd8f108000802d0bc010322b,
  0x8c9c9a4530880d4fe1b11842160e40081106c1f0209955d9f174127a43b0dc3b0002f0b40c8ac960a01e09c065cc4108c9c9a4531513f118580455d55c731744278442000200bc010a0270d4cb0dde6,
  0x71bf788270ede5774d90ec00018551da74678730ec000802f0300f8ac23258289a40614c542701e09c3b15c470340e4e5be0481c154764f81e000200bc2d0040c8ac960a01e09c065cc41151e640c0f,
  0x30200b4010bc0614c548ac969a42803c2307a029b031010050ed3f160573915d1cc1d1081486c46444110dccb139461140f002135d84e000af6781b108000741c6781d000200bc0c0b40d039390481d,
  0x1362b2582803c5f9a4551be7424c771e82740d464893c798160dc91225c50ec000800c0bc1d01853150470344d8ac960a00f17e6957422155e69d027078000304d8ac960a00f17e690185815d5d07400,
  0x3c0084d2610800080010302d0bc1e0740614c5411c0e0344d03c5f288128ac960a0629a4040eddd6f9e509dd14a56e8084b4b524255e904416511461dc3b000200302d0bc010781d01853150470380d,
  0x41d03c06014bf160b62fa6a078000066903c0616c5915cbf2c6600166c2843507400030061362b0780f8d80f00020030010740614c5411c0d1340f17ca2048628ae692581c0ee6c3cc9c2a83e00842,
  0x1ac80431de114000040443092108000b4200302f076594ec250916403c0640855159be4282909961285d10082e2203b0002f0b45b16615078000b4200bc0f01a690741e40919154566542c039be07400,
  0x12c0084df281d0f11800030200042d0bd950342803c42014bf1ac061601d9653b09424591e66f891099cc585d11204a0b9354884542e741188e114000b4a2488191992c70c16231e91180084df2195aa,
  0x2a81106c1412c8e739cc228140002d70dc42304b000010802d0bc1d0942403c3b014bf1084b390290992f5840d758227083b0000c0042f0b4200ec0f108052fc6b288120199503445158461c4f85086a,
  0x1585b404a01ac865781b0000f0181d0781415901408581086b218461c4f86146a050000802d0bc0c074060783b9653b094245900f855e6169be0a4264bd617440d0b8229c445129029690a1907000944,
  0x18430f26a03c000802d0bc0603c149a0819be589163706c1d16457519ec1dd44018004a8010802f06c149a26f91637988487bc0f9e9199a887109ac1c4768e21a074000041498a681244c0204803c06,
  0x9653b0942459042140691b0740cd47451440201f308450000610a699b04410cb153857140733c83b00001030061b4bf60c056645911c1b07a699b0b11101d0012a050207be501441b000060813d05000,
  0xe41b97c5915c4707400018140302d0bc200041d10a590ec240953b078308556497c821e6513e4457b1be51029098114bdad5840d00cc222c08128e0078000802d0500c0bc010743b07a5f946151e4f2,
  0x701c0000c0bc2d0741e8ae36164960a2699b27027027125be070551bd3c1e81c001f284ca812400004040156e2e0d70d8450012a0800c075ef0c8967c5ac164578e047078000741d0000c0501d1081e,
  0x101dc0344b00010025993f24d92e2c009696dc5c1747717ddc6280d12c000400a2e004020179c0a403a37650110d8000c66a0a03c9ac2b010055b8d70d82b00006030200781d8ac960f045164470340e,
  0x100240805e2c009f9035707341305c000a4230400a0ac434f40927c4b0100805e703562c0dc02101691705d6d5791dc5e51837000108d8407700d1000008c3d0a4100282b10d3d998053544b3c636,
  0x1001701c4b5985e17c726e0ff14c17000230400a0ac4410d3d024360de5b98c2609c05354171000712ddc0352f1056a07c210fddf6643600236664fc5a47712c00040097e40d1248d04c167362c00c40,
  0x762b2583c114289c0279b03d0725f3ca5117dbf04c230353f1e569564601041c00006030018ac960f0459a4283566c124c22700705e2d08c0008c100282b110090d9950b02a0a00d03a5b98c26014c1,
  0x1c3e3553d656510340e3041d0025b0d66300c0509c260400a7e4400340e9448d4f4114c8412796d074000701c000140040c0181d07a2b2583c1166c07057994cd97c179441c00006050200bc2d0301e,
  0x265105c09000f69941d0a0290400a025f34641e1a8ef01d941f8131854302400859b40780034cd20400a0265b09c3598c05074ea3d9954bc415aa65770ef07c6a3ac1d0025b0d663014260400a0241d,
  0x10c0a01005108450cc0b6646e1ac6a9cc656140a00006030200b42f10c440700996502968ab19063538240953b855641c1be804f90a4261b1613e80302800018200500c0062b25a690f1ea1166c3349d,
  0x10c450e0ab02400018010f09a02800030200b42f072590240a02d0296a6c19063090254ee15590706fa013e4290986c584fa00c090000102404014420cc0b6646e1ac6a9cc6521d8502c000180107009,
  0x4009070178ac96170280f0471140d770170002f0b4100241c60dec1c2152ccb605c0005001030090c8397c6532fd83804051c01b11c100012a050010181c025ef0c8397c653804ed1e06a5e51f02a6a,
  0x5e0194e51028bf7b00506c240953b0c1646f9440a426045826b56103403770c21280838009001ec2ccb606c00050060302d05e0194c109441c8ac965a45f9a4280f11402845300d50080a0000603020,
  0x90254ec30855e65905a6f8290992f584c30342e0884812935061bf20c0a42c02040e005408780901100a001f25a0100000101805260032a8e0054087a0901100a000140182d0bc0c080010700904259,
  0xf2611143a9ac0e0000c018200042d0bc090700a8ac9614e690a03d0f045355dc9c00d4fc589b4cb86d460086a6d80a0002d0802f0241c02a6906c58531950b00e6f80a0000c0802d0bc0101a590241c,
  0x11502968640243a984c944c4402066539281c8090012a0180a7bc0f1140e0725a408640245596e6a0d044534090012a0380a7bc1c040100000146405108452fc6e99d4c040004a80c0180a7bc09258bb,
  0x16c842143b52c0e000092c40f1145019c6353410000140240103c450a4340e4fb2f12994c6897c084a00e000090040c0800f114547c461178323ca010a05c7718a0340a0012a018010700a7bc0e0400f,
  0x90170000a038250400003c0c0293b03c00038209640f0000a4a9ef0380003c0a02800024060304502a5b9a8960d0440410216c842143b52c0a0000f1140a038319ac3a02800018091100f1140e04102,
  0x5c2003c1b0402f0380c4bc0d30e3e0d2214ca320441e088000241c0790215a34078000241c038140045b2125f8d0a0944083081e0000a01830074000280e8ac1c0000f040170bc2d0816406c000280e,
  0x8f8138c81e05400080060282d0402f0501b05c1c038090882e10c445812f035350602316c8597e51124c1058151d5c12c068054000802d0402f0241c038174bc0d40a5a158639090a90075734230002d,
  0x10c1501005108bf060ba2187f1b82e5241206578600752e50b4201e1f46736015001f259c1e000852105b298180002d0402f028090501b05c1d0800c0392f034220b815121dc16e5f944493047522d7b,
  0x428567dc684bc0d7712852407048192a9805d44a7d8c304800024200381d0400c03c170041c01005108bf060861fc6e02c56528461a8713e00b0002f0180a06c2d0700905c200381d030010412f03444,
  0x4bc0d4086800c082419a0b8130453400c000b4100bc09070140800e05c1d0540b408562adf719d2f035dc4e81294e51125757d96130c03128e000c000b4170402f0241c06c0c074200381502d0296863,
  0x97e51124c15d41102007248a0048771a5f76b5f6128e000c007fce9048000802d05c0e050090280c074100bc0316e5f9441502d2f034903082e04c114d011000200b417070090040a0301d0402f0540b,
  0x6c070241c0500e0801d02c0605d7a7705b97c5294634126328f88b04402048007c8de0440000c060f006000030382802c0000c0e0a4070002d05c100bc090501b080010700e0752f0341502c0316c84,
  0x1586818cab6d50a7942e2513279c210280004812000170180b0741c038090800f00c120362613d7505502968567dc637d90a22c110081200020024060345b2103377c771a42105415001f881d8905400,
  0x97e51124c204c165ee2c0080800001080030240e0501d02c1b04808036260285b97e510400f22c029d8b707c0a0000f13e228900f0002d0301a8b0a5040000040902c1c0281b040070bc060480840a5a,
  0x247f030000201c108080000503c050000500e2601400028070380400c207a8050000502401060040000800404004000141c2fc0a0000800405014000041b01c09038140301d02c2d048080297a7705b,
  0x300404008010000406c0777404000080286e010000141700406044010000502c0c024040041d00cd400c00020092180900008]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1.refute 10 10 1023 63 894 54 0x4000003d4000000f50000002d4000000f70000003dc000000f70000003dc0001df74c000002d5000000b54000002d5000000f74000003d5000000b540000035dff00fffe0000000000000000000000000000002a800000000000029f0000000000000df000000000000d7f000000000000438e0a201c4ff0977bf407e7cc2300fefa7da25ec2f00000000000000000000000000000000000000000000000000000000000000004000000000000000000000f8eee0c0e0020000000000000000f4ae61c02800007ce628d0600000fdb6ffffffffffe7fdfffffff9dfffffffff1f90010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fff000000000000000000000000000000000000000ba0000004000009dffffffefffff945f7fffdfffff200573c38e957fff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1.cert (by decide +kernel) a hF hC
