import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1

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
  0xec5f5f00e3ffe5ebe500e3ffeae500e3ffe4e5e400e3ffe4e400ffd8d800fff4f400fff6e200ffe2de00f5e3dddedd00dcffdddd00ffe3e300fff5f500ffdcdc,
  0x5fdb26242e30396d89eeed7100e3ff5fdcf5dddee2f4d862045c215a5bb4b5df3237392771070c6c63412223a84100f4e3d3dad300d8ffd9d300e4e5f5dcd3e6,
  0x6de600dcf5e3ff5b31daa8a31ce100d3db262f2d3f6d8009da00dcf5e3ff5fd3dee2f4d8db2662045c215a5b070c6c632f23a8d900fff5dce3e1b9b900d3f5e5,
  0xb9d9221e63900c1c7c0b0a6018ce494bbebfac51ac00e3ffde5fd3dcf5f4d8e2db26240162045c1221d97c0b60e1e68a18d900d3e2e55fdb26248a8eed2e30ee,
  0x898ced2f2dee6dd900e3ffdee2f4d8d3f5e55f045c0162211241db2426ac898ced2f2dee6dac00e3ffd35fdddcf5ded8e2f40141db2904625c127126245be035,
  0x5a71d93567d407d57c8ae10a22636700dcf5d35fdee2f4d8e3ff6204d95c1221db26245b676c312f931c23a3631e0c5e6700d3dee2e3fff5e55f5c1221db2624,
  0x5fdcf5f4d8dee2e3ffd4d5db24268a315c5a0e60eb1ee1985d1be10090eaeb00dcf5f4d8070eb8601bea00d3dcf5e3ff5fdee2f4d8db292624ac045c5b622112,
  0xd3e2db26241c188ab331ec005fe3ffdee2f4d8045c211fa51c235e630ce100dcf5e3ffd35fdee2f4d8db2624045c5bd4d58a31e1211fa51c23b8630cb800d3,
  0x22630cfbbfba4946c2ca535300d8f4fe5251c1c249fb00f6dee3fcf600e2fffbf600d35fdcf5f4d8dee2e3ff047167db2924ac5b35b8e15a0e60ec5d93e6dab8,
  0x5d23a600d3e55fdcf5e3ffdee2f4d8db292624ac045c5b71b8d089d9edee662f8c1f178b531c235e630c7100dcf55fd3f6d8f4e3dee2ffdb2624045be6a6fd3b,
  0x60221a9e4100d3e45fdcf5e3ffdee2f4d8ac045c5bdb26296771e7111312e89ae9a65a0e07605e18155d630a67005fdcf5f4d8dee2e3ff045c1f175e600c0963,
  0xdee2f4d8dc5d61221e630a653935909a00dcf5e55f6589eeed7100dcf5dee2f4d8b4b570316700e3ffdee2dcf5d8f45bac67b4b54137393531e16eb65a0c0e63,
  0xf5f4d8d3dee2e3ff5f67db26611424713929359e5c03ac7c7c005fdcf5dee2f4d80304616b220a63ac00dcf5f4d8d3e3ff67db262461141e9a5e1c9e00e3fff5,
  0xdcf5f4d8b473373700d3dd5fe3ffe2ded8f5f4dc41615b22631467db242671e03529b97c066b6903315cd1e61e1c9ebe49c383598300d8f45152c0c7469e00dc,
  0xb4310205704500dde3dcf5ffdfb04100373700ffdcdd372b45df643700e3ffdcf5dee2f4d85fd35b4161142263830137db24733700d3db2629716b390a7e7300,
  0x2f7e760f07635e1d30005fdee2e3ffdcf5f4d805610264631d195e5d07095a602064005fdee2f4d8dcf5e3ff020f065d5e1816605a086400dcf5dee2f45fd8b5,
  0x5cac0041249e00d8f4f5dc6183005f0505005f0202004127270041297600412b7000415ff5dcdee2f4d8e3ff2b3745242729056102657113145c036210649530,
  0x390227767013ac03b06b7e100f09b8ba1d205ec307ca00ffe3f5dc5ac300ffe35e5e00d8f4f5dc60ba00d8f4e2de63b800d8f4e2de62b0005f030300ffe3e2de,
  0x8a00d3f4d85fe2dcf5e3ff6113db2624711ed4d58a31ea5a7a212fa4ea00ca7037459e058330353902271d9019df31697a07085eba1bf600e28adf0037058330,
  0xf4d8d36114db24269a71ec8a00d3dcf5f4d8dee2e3ff61db292b26245c1371358a392b00d3e3ffe2dedcf5f4d85c6113db2624715d7eea69318a68182d60810e,
  0x27300f73032b7c066960312b00de686000ca7037459e30390502f6b80f7381032b7c292900d3dee2e3ffdcf5f4d867db29266122630d065c8a600e6b2900dcf5,
  0x3134df30193500e28e30005fd42b004126290037307076270205393545839eca292f2d2bb8221da49019df9b313f21698fc3071a5e2700297037452dca9e0502,
  0xffe3e2de5d390067299e7183b81d356937b039201ac35e07370067299e7135692bd5df32831dba8f083f7a390027b867299e713569831d03782d2e36eb7a3700,
  0x67299e71832bd5df311b1e1dac03b037201a92a12d1b00271b831d2bd5679e29df7131ba91083f7a37002bd5679e29df713231370a39065e1bba8f083f7a1b00,
  0xd07000313c6166296800dc666600f4f5d8dcb4610027455d37e6236000f4e2d8deb55d005f040400ffe3f5dc5b450027679e29711b693135371b00e28d370027,
  0x606845296a2d2e533238e1929323530027291b040560686a2e2d4570d97376b01617ba7c0e8153791c0c5e530041288100f58b7c00f58c7600dcf5b17300dcf5,
  0x2705046032317645b878232d2e3893e18a0027040c0778792d8900276a6e0c7600f5896f00271b0504606853616a320c6e5300d86e6e00d86f6a00271b0504,
  0xe2a08c00e2968b00615d89318900f49d89005fe853005fe4e72b001b1b001b2b9e615d3132761b001b054504ac60532bd5d6d76f313276898a0a391c5e981e2b,
  0x2dba78180a39340005451b1104ac138929122b533334e9a6c38e082fba9418813f428c3400dc759400f59f8e00f594340005453133348b8ce9a618c3ba083300,
  0xdee2d18c00f5957a009b693c6900e29769002734831b13ac03b010144567296964992d7a0807ba5e201da24200271b2b530405ac45131189293498e9a6c3a308,
  0x5e966597311d00dee2b29700dc65650009ba20c30796004234831b13ac03b01067299e142e7e38707a3c8c518e954946ab4d4eae3c00ffe3bb9500f4d8c08e00,
  0x451db01c1a39ba0b3c0002451db01214ac830434005f011d001b1b001b2b5334831314ac4503b0101de9641b004234831b13ac03b01014456729692d3c0fb81d,
  0x3f3e0d917d180b393e0027340292a29e685d6b00271b3402451dac048322649e2965716b6838a16700e214228d650027615d64316400f49c64005fe5ed420002,
  0x451db0ba0b3923649e2937916f31813f9221aca1042e7e71001b3442ee1db00267213e8389049e296068a32f2d6d670027c33442ee024522646b9e292f2d656d,
  0x1b3c649e34711db020922d2967376f3199981e7eb92fc302ce6d490d818d96529600f4d8c19600f4e2d8debf8d00f4f5d8dcbe810041dde07e00271b3c673402,
  0x252500412525001b202000412a20001b1d02b045343c6720222383890429e6d998311b0027711b1db020c33c673402b8649e29376f92322f3f9608067d200027,
  0xd3dce3ffdee2f4d8f55f5ada5bdb266d090a0780632a283b229f7832017b28001b2025438304ac058ce61211348b387052518e954946aaad586700d8743f001b,
  0x24001b20278304ac05397f3f432e6740940138211fa52400d3f5e3ffe4dee2f4d85fdc5ada5c5bdb2624282e93e7111312e8a8622a43010e757d3107b3e90100,
  0xe2bd3b00d8722a00d8f4cf2800251b202739241422656fb83d407e310a0f7db9ce0c494a4b818dc55159cd263c2400d88626001b20398305240a0c739732407d,
  0x2acecb067d054a834614c64b00818d514a0027494b818dcd512a00272025392429615d283f7e320ab92a49460c3b4383525122ad64583c842400dcf5bc4300de,
  0x5535eac1f128b5a703338a2802f240083055152955a49aa5958885a00d8855a001b252024231c6429404b6f941405834b001b2025403d24231c6429b87e31b9,
  0x3412b00ec31f5e0cb8233909686ab32912002725245d652983df970411340908ac39c3231fb85e0c3300242400202725241c23b864294b8c653797832b340604,
  0x16d1f2e90120004ac242c090839c323211fb8b00c1d5e23001b04ac05334024684b1d0bb03921236b642c2d6d2c0038b3294b00f4d8b638002704ac05332411,
  0x12001b2720251283221491b833403d241c1a39b0090f03ac1e901f2961287eb949463b43c7521c00736d3a1f001b272533403d240405ac12231c3c3909687629,
  0x23001b1240317a1f004a8e1c00251b2012450502df3d4014818d4a52265958af1400256f7eb94649c614001212002533128314221c64296f7e31b92ac6cb464a,
  0x8313ac03b010021c5d8c245157fa26492300f5a926004124f9240024d8e3f82400f4fff7240025141245058313ac03b010021c95d2464969ab4d4e1f5d2d2eae,
  0x124502051429615d287e3231b96a6e4649063b43515284ad5812001b2512450583021413ac03b0101c23401f7a9b387e3a2db94649cc504fae14002314124505,
  0xe9f014080012420700123414e910085e060600120607b8c3191739ba090600121615c3b8080aba39180800101000111045b0050383ac131000532b1400272025,
  0x12192239450f11002027121b250609070ab8913717183d40c339900d0f666d3a1000121615c3b80d0cac831e0a000607ee07000825f109000708eeef08001207,
  0x90242efa78464935c7c47055230012270625b8195d1f302e1f00de771f00091b0620251c7c8f7e353db9d28c4656c81600250906616438351400100c11831300,
  0x1b04058a1f66401600271b06250714241cfa4946160c831137c93d4cc723540c00dc822300122509061cb81617c30d236138351600121b27062507091f3db819,
  0x83041f40010100250906272013100a0c1683221c030db0c31a217c8f35366a79a72f0a001b06251220271310190a1f3d908f171ac3b00e3f7f2e1c0006250709,
  0x4647480c0c00d8870c001b062512202701b81939151f3d908f0a2e177fc30e0bb05e1a0b00f4d8b70a00092508f2080020121b27101939130a020b45ba3f2217,
  0x3e39145e0f2d1e68a1080012011b080620250709b8150b0304b0832245025e1a7c8f353d8c0cf3c8c256020020062501120b0483b8224502155e03b01a7c7eb9,
  0xac0583111e9137183d390a0fda030006251b0907081d0305603d40686d762d050006251b0907b00883040560406d6c440800200625120102072711913717181a,
  0x96d0200041b400b00080225066004000204020002830200030211020008020f0800053908000312190500202527030612919217030020270625121b01020803,
  0x205012e01000403010a010004062503059005000312150300041b3d04000b070802]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1.refute 8 8 255 63 270 45 0x4000002a400000000000000000000000000000002a400000000000000000000000000000000010000000000000000100000000000000001000037b9000000000000000000000000000000000000000000000000000000000000000000000000014e50000000000000000000000000400000000000000b94000000000000001940000006b007c00000000000000000000000000000000001000044b900020000000340000000000007830007000008007870001000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000002200000000100c800000d7d9305ffff80008012804c00000ffeff87fc000020000078000081f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c3bf00023f64bbffff0203edffc00000f9f0009a800000f9f000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1.cert (by decide +kernel) a hF hC
