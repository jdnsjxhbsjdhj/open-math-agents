import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2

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
  0xe5f3b7600ddfbf73cddd80397efe66ec01cbf7ee7158a006e7dfbaddee801b9f7eeb7400c272f73efd378f4ff0f26a7cb67f8803dfa7d47c001b9f7f2f0984007bf97cb007bf73b9,
  0xe7ec0723490d98c611e6f38018ac26231c95e68035fbaddebb61cfdeefba5d3dff5399af0062b0986c624f9800e5fbf5fd1d780397efe86bc01cbdcebb5fae0072f73aed700377b9,
  0xce73f60633bf43a2248c5b218363a48a3000d76ef97b9f7fc7098ab5992cfcfd80505a1f7a8d46cc44c60efc8946a3a31180072fdf07840b7a200e5fbc2e128474001aeddf2f73ef,
  0xf300afc9b83867a400e5fbc2a11144220e7cc180377b9f8f2fdfcf8e4639a11145fa0f180072fdf843a99cef06e684c29ab13c23547c74b780c02535f801aedde13dfcbdcd9e399d,
  0xc26f77dd3cae51bfd0b5c2d0bd481eaf54cb03035cee7006eb97b9f7e137bbee9e572836d6c7ad8740a37b59aaea0037fcce98037384f8f2fdfd0cee721014833d7d0351b79d891e,
  0x8c00373ef1e6fdf0197380375bbd76e797eff8e133b9cd873f7bbe8c60f9a63e85acd3d21274c321873be100778f0da06130a6ae19aa42b2c0a06a9570545b8120001b9dd72fdff1,
  0x7a84c29ab12db219aa2aa15960503399303b5e644b718006ef5db9e5fbfe280d86c767cf8c18ccbcd8e8460f7e4000375b9e5fbf7bbee839df1b52ac7ad8140abd79bd43bc1e1624,
  0xcf46001bbd772f73efd786761b1d9f3d011809742a566316d493061d895ec80006ef97efc26bf2b94e784ba0628337b57aaa900377b9e5fbfe384c56bc3280cae539f6b7c194c84b,
  0xc549e4a873a418274fc8a62b800e5ee7dfcd3b1de4f2583a1d7a170b3de2c32a380397efdce13156b42a1ce9eda97a5ca970081a920e5e8eb7f810ea628ebd007bfd5eba9003df9d,
  0xc1241148f8cc6401cbdcfbf0875339ded12ed5eff55956f6525c00dd72f7bbe1a8d897ee8743801efc272f73470ac21ef5c3a99fdb06a9083d2de00e51cb9538c3a1c00dcf2fdf84,
  0xdf43a5d19f61d2a525b4fa4774c7a8c94a01032ee1c00e5fbc2820841c28f4c006e7df84c55312998c6e6b3747006e797efc56120f24b404c29ab13423548672a5c02065d8e8777f,
  0x72f73efe85aecd0824851eb061b12e4cf8429bc3b16a388e3200d76efdfcbdce13e3ce406bf9fb03118ccb24e6dac6c150886de19f2512e310e93e729a7c3180375cbdcfbf09bd,
  0xcadfc018ac27bf72b9e124fab8ceb75efe00e5ee709ef1a8d897ee90c80fe8233fb6a5e96f004059464e54744cb6db401aee5ee7df6b326bf603525be03b4dae0031584c4e45314d,
  0x72b793097da9a6f9761d2370576006eb09cbdcfbf7bbeb3046da128ffb2a5e9bf8ee407f3f4846e3981be0261413456da00e5ee7096d8ffb0eb52907a4777fb680309ef5cdff29c1,
  0xddebb73cbf7e135f95ca6c39fbddf6c767ce4018fa16b779923211e6d72daf52484c29aba6c17552e3b5d8765b5daf00a5b007bf97b9f8e13150577e7e319cb5e5728f892868e8a2,
  0xc565728de90d98256b779f50c6c0c066396772d78ce2a4ba62f73a9e645168c4684e373845200001a0c875fe640061397b9f7e5729203f9f3db52f4b78ce6bb2cc8323d7c18c01ba,
  0xf759825bf318f0c880381fd170d219f6471c3a18c01efc262ab694cc637328b00613dfcbdcc86cc12318f0c995ca7b6a5e96f2007c8b869f0cf1c40000fa86364d11600e5ee7df84,
  0x4523d213940000ca65006e7dfcbc216f45a3d259b4a65006eb77aef7e1397b9d7e5729b0e7ef77db1d996c6e33b3484246232c2a3e13d58d7554d6f1af6b20318ecb600f7f2f7321,
  0x67cc41c0f37ee1c5b7db23001aeddf2f09b9f79875fcfd80dc668090e8bc1e2d1f850000e5ee7df84c57b2a5e91b8ced8140bdac714d0ec34eb1e821309a1879091ec4a6425ee173,
  0xa97a4c3afcae5361b1d9f3f9a1508db210361cf8ad7e10b07037e04623d96064aa9b0098be2451d1a3080373cbf7db0aa4293cc4ea6f8ac304a8f006e7df84f654bd2a57a01884bb,
  0xe7ec0c28c2f96fa1a28568c290830801188c007bf97b9460ded8140bc291800e5ee7dfcd40056d88c000d873354000377cbdcfbf9e803097fa1ceb598401bbd772f73eff8e1315ec,
  0xd5d3603aa08a3e26207b9320019869f0d68474b840a4c006e709cbf7fc615abd523e2620b5e57284c252e5903d0357dd87c07435561a26003e384371c5d2ea0323c01aedde1397ef,
  0xf8c93ddeda97a79a110ae5728160e06e9aab705936a6b938f28ace081ac0184c50192aa6c0262e891474695600dcfbc6e332605c24f32600373cbf7fc708331be57296b850e02614,
  0x2f800ca5b2d803df84dc983c4612de8bc1a3f096c01bbd77bf97b9c216cc05fd7ec363b3e798899cd0a84500f31a4906beef6d4bd28f9890cd65b007bf73cb35dacd600f7e1397b9,
  0x933e0282d42a1f59e4d578d50050335dcc7b0136dbe0d3280373efe5e11ada6d3ea2cfa93100397efdce8f4966d29840060c2648c0002ffbf2660006eb785f2f80315842de171692,
  0xc7254d600e5ee7df84095ac239f8c6732792311a4fa65818535705d50904d0c7c21476fbcae5176df028181ad76d9ecca00e5ee7df84c9e4b3f18ce18bca12b59f4d2111b12f5b6c,
  0x5dd237e20e070dfdc53580397efdce1207abd567e319c92da47624102edfc02cda7925984f003df99cd2480184c572f73ef028192b8e3b395b67406da4482b51a000184c51d4ef62,
  0x840502a178340cde36931940184f7b528f98cc9ac01baf7f2f73bddf0442465358d497ee7c2f64a77e699401b9f7e102411cfc633993c940c2614d5ea8d680c433cec9e3a394020e,
  0xd3e9acbdfef77582ab5183db60b06b2c1600c201c0aa76583c16d56d9c5560038a04cd2d4f00373ef213b835bfe0f138bc6e3a000184f7f2f739f8c6709248c9e48686587188d66e,
  0x30bc09bf608701d166ca1c160017ae05e00e5ee709efb2f7fbddd018133143a76645e1c7c8bc01cbdce13df659741e10eed386859a6dfa781604cc363326ea382c01cbc26e7deee,
  0xc9e486c5517c1df12e0ba02109e00188d66e400004c280cbeb7e2f006ebdfcbdce137bbe1a0cf2792b2bbfbe170905bbd087872bba36e4cbb91074002c9fa92ac9cfa86f8699b001,
  0xcee737bbec9e493ca3bf41c4c280c8be0dbf1aeb557acd526c0443603e731994f00373cbf7e13d8743ad4ad307f4d30521952a6c02ab0072f72808f28c01bac26e797efcee737bbe,
  0xf7e2b08f5d6eb355cd3b5ad7a190c42ce8e54b8100d905c5248c0e07afd7a00c22770c0634b617a00c5613de0149e51b19534eff18930072f72628f1f54600dd72f7384f7ea7e1a6,
  0x6eb09b9f7ef77da9f86993c1109091ceb81b1545ef84f00309cbdcfbed7cdcee732792519dd70b80072f73efc25af9b93c91d926bd0a6aed8f7d51f5b004032e176435c00373cb,
  0x51ae0ec77120a52707a70640d4014803df84e6e77383617c0f5625d532c0a066611dfd99cc2fcc4d76a1b58000e5fbcec7772c2ce8bf0061397efcee7327920a844510883a02fcbd,
  0xd6eb354bf4bddef690454e05e00dd61397ef058cd7bcd1a27b3b9cdeefb27921485c2416842010507130645f061a8d95702290b1f829006eb73cbf7e12d69ecee737bbec9e4b9ac0,
  0x6eb09b9e5fbc163419a7b3b9cdeefb27925e8a45e628ea8cfac00b84a100b006eb97b9f7e1315bddf6fc30195ef353d9dce64f24763bc1ed412120fed6c085b10e8874c64426f5,
  0x2ff2fdf84836af5414b3187448fa3e644198148a400602dee79629920be6354198a401b9f791086f717800b7b9f7983e3841a140a7547bad08847660181cec14803e25f2d994160b,
  0x946d45200d76e4bfcbf7e13e25b30598c3a205ecb69060985357aa14a0903077289802deda91ca0531f2d256081d9601000dce13deb17769b4e580072f7324938ec7e588011c01b9,
  0x434a91400c272f73efc9e4957060a0944d087bc1dec553e2010e003b20001efc26e79756b3e9b4e760011cca00f7e1373cbaad97399d2380309aee5ee765b4cfc63387f401d24a3b,
  0x1491c64b1eff77bc29006e709cbf7e4f2465d0e82319c4394ca4b20380d5e432322bd8743ad4a0fe9130a032f54d85c0308a355c6481334406400dcf2fdf069204c2826a7c220e84,
  0xc26e7dfeca97a73f18ce64f2462359c0da6537c21ae4b930502a170380c0b2c7c110fc2d583a1500a0500397b9f79bce169845302ef532803965b2ffc4c1b9c27becc61d102ca053,
  0x307bf085b2f820e061d151f3398b302ea80a19194ca00e5ee7dff1306123af0ef90bbcb1ee9940184e5ee7de5b2fd98c3a205828920a006bb97b9d96d014743ac947728da82801cb,
  0x36c99ae5d02acd580e04003085fe596f73ef044202906e85aecc5328187440b821d4cbd17720401aee5ee765b43a1d64a3b946d4ca0004020005ff7ee7960814dacca170400397b9,
  0xf797cc05bc27c4116630e88179d19670904932828d662281bcda696bca00e05203346400f797f97b92de13e260b3187440b04742116b0a054a0538320169e8f3f99039d55e70d66f,
  0xe81aca649779ac01842f96f97b9f7f40656630e88166b3a1d4cb26e8bbcacee3580397efdc96cc184f8822cc61d102c8e48cf82a3050ce200d669379b650d72001c0acd3580397b9,
  0x846a90c7d729d8020627b79d26cdaa0a9e3c8381e56261d11d65dfeef781000e5fc7085b3017f73ef04598c3a2058c8d6863e9c052766c02808efaa05c84f005003965fdcfbc6566,
  0x781c12e186e35320661900397b9e2a2ce1211b8e5fc290072f73ae2d983df84b2f7fbdddd9163683ddaf32a795ca02801ae2ffc7965b306e709ef30e8acc0bd96d0100a8304c29ab,
  0xa97a77bbebf8fc79bfb30482393c9667303209850403e1bc0b4fa66232d3095b88c801b9e5fbe4300381fc32d4859d07c00e5ee7df84c56673195ca47fd952f4bd5e8391f07e42c8,
  0x907a4879b49661a8e33a48ed254120ae86f003824181463b61580f190037584e5ee7dfbddf59824118ffb2a5e9bfeff81c3148ca407f3ac86ca390cbe05200dd72f73efc262a3fec,
  0xf6c2aa4130a7a600247b90d16717280408b71f003dfcbdce131521f75982411430cbdb52f4b940206ac2e8d80faf2b13013c88c801cbdcfbf0921431f6cc1208e4f25ec381fea48b,
  0xce6773d65d06841200dd61397b9f7ef77d66090472792148d46d21318c87dec381fea48b90437d243cda4b30d4719d2d22415bc0282d771528609062a01200e5ee7df8490fbacc12,
  0x7ae5a41adca13f58b2d50153a29001dccf0f148035c5b307bf09b2da6d79953cae501800c216cbe61d102c12090061373ef2d97c101230e89de0a1a02414000482401cbdcfbf0809,
  0x9012cb0002d980ce68310fc0184196a8c3a21f0f801b9f7e11bd94caf332d971f00397efdceaed1acd68c8005f2dfc797b9f7983080809044159dce0248eb10665c783d7c0983229,
  0xe5ee7de63d5ea8c3a20665f2d946f0a47408092cdca3d355acce002ff2f73efc216cc00ccbe5b28291d020241130e8a1568d6eb354de4e9a80d573180309cbdc8f8539f8c6707f1f,
  0x21ac0c9a8f8805e8bdc0bc005fe5ee7de5b307c70804d5ea8260ccbe5b283a090449049342684169a403a9250202019b4d3481d06ed3580309f1300140cb55993cd0002fe13e260,
  0x132745e002fee70808091874429cfc63383e2c02c182f1d8e8c629006e4b7cbf78fed52b0c998d504318035c5b2ffbf09cbdc8332fb2da0a4101130e8b2d943185357aa6f6db6e67,
  0x4ef54b0002fee7de290404826141f1fcfd1512099ec3e0016f73cbf7daa572513216083e0017cc05bdcf2fdf84248a4cb9f8c670c40c1d1a3d952f48202411eb8fcc669b575a09d5,
  0xaf101f03e2c04c28268a8bc01f10d07432a21f000bf84e596f73eff8980183aec8a7d952f48202411249a0ca2fec0f950ac2c069f0505a2cc1c2f0017f73efc20a7d952f482023d6,
  0x1b48410002f96f97b9f7e10c029040485e0a23e7448743ae72d30b9014ca426593d406435782001cb2d98309b9f797c19d9148202461d167e319c17c80fe753f0fcc5d83db5c0e05,
  0xc202bdfa2f068fc20a0002373e20500309efdceabcdab1979fd009007c4c1efc2020120c1d8f014b1cee701000c217c1061d102c136d2582401842ff2f722930e88100b04c82da7f,
  0xf7d97bfdeee82f7bbe1e6fdddc00df0dde397807f8a2f1900373efc262a8494ed637b7dc1780309efdce53ab95eb74fae290016fe260e5e1373ef060ec784758e8739a0cee781600,
  0x19597bfdeee9c817cc1f998a011e68dc66f05d0508e9d2800309cb2fee7de0af882465ccb299bbfdeee8fc173e4d8cc28f04e0d8aa476594001842d9800c0d6d91c01ba2fe1397b9,
  0xdc96cc008e5fbecbdfef774e743690a85678848ac005fe5fbc118404fc428722c1d615513c819d4580017c13cbf796fe260040508ea8560b41f0d6c1e4b0000461397b9f7828be09,
  0xeff7bba73390dc66f05cae828150b96151510f8b4ea2f8690d0d2630800105ff7827080ae5ee46565399c8161109735de371996470f05cae8b0661581c0605613748671930ac0184,
  0x3902de0150b87f9aef17964719b622480407cc2f93e0f08365a67833368b200dcfbc16392abbddc1b3180011cb0497f73efb29c8c3cd5d8546cf03080011840517fe209f7f2f7365,
  0xeb8ac0008f797c1409e5ee7085b300cacbdfef774e60b280acc2050318de0590a0542e5452af17c232c0bccd9b21a4a4d9838b445600e597fdfb9c27c4105b303b86565eff7bba73,
  0x2f82b7bbee9e77383fdf8a44c25859e8e70d8e848693e2c000be09f8e1028150f88d3aa90308c01c51914001b9f7e13153d4a76b1bdbee0c8002b1580373efc20c85794eae57adcc,
  0x39c363a171a0e5e6500017f97ef04048490d859e88e00dd610145fe5ee7de092d9833b9cdeef853d3dff047fc42866730232c4fd363608db2829d0691daa711180309ba047bf97b9,
  0xc67739bddf0a42e160ddb1e655199e50ca3c3c5ce43c365682e002ffbf97b90402b08160b819e63419c74e564078394f63039498c55007c4120b1b0dcaacb1b80011cb2fee7de7a,
  0x30020125fe5ee7dff1c20ac16230c0673b9cdeef85247528100c501b85e1a7951b64e40e74ab02b6c799c068336ed80d85475b140e17006eb085fe5ee7de5b307c410061b8ac1623,
  0x588c319dce6f77c290b8fc78a9528a95a0302b446e338f1c8eae00b803745ff7e10b660e5ee4100915e77383f05ef77c2902019a23719c78e475700f00009411c11e33006e8145b,
  0x8e85c01baf8824b660c5610145ff7ee4560b11e7739bddf0a47e3c411f0fe33753a5a2864aa53304cbee67359b1180397ef118648f0b280dc01ba2ffbfe20ac216cc1cbdc820122b,
  0xb92c764d5dae40a0624af0a823391ce5f33331e1b40b006e709ba2f824b6600405c764d05ef77c2925aec0b9f8c670c4d73c08c005ff782397b9058ac2e14128dc476c860e4f473,
  0xf782397b92d983740bc262be2092f9ce4a5c2f14ed4d2334adb5bd1ca5c09bec105f7e3d0d0747c644c12adf4446852e8230002414b95b90c2e00dd17c158404820b66005ef77c29,
  0x497f09efdc88c0a79390fcea7c70233280ccae5b2e2b00020b6602fe13dfb93c9e0e4231f9d4f8d2466501995cb65c46000402f97b9c2028f27839c964e532f1704601013244600,
  0xb9288798cc8bc641915800b660e5ee7dfba2f8f50167de86b7dbf15800118af782f97b9c202813f1399e0f22303a58062bb54964e532f17184c92191402b9c78f45831a288c0008,
  0x2d983e38439c96d42315c9db27219730cc6c6c0100c0e0bbac925203b141c00c56103a3e4c01c2032249498a3200028138ac27bc18b90b8d48694cc5bb3232000281384f794c56b9,
  0x9381c060557bac8c42364ae96860adb07600c2183e20b2d97f97b9f7da857272494864b25880c0aaf75918846c95d2d0c15b60dc0184038418a32006e8bfbddf05c01ef0582397b9,
  0xdcfbc140e39c96d42315c9db272df85c6e3b2712a56c8332180806a5854231278a64400e0016c1660dce13de761dac8832957f7331daede647600c2183e20b2d97f97b9f79dad42b,
  0x472fe38adc97fdf8439c96d4236c8ac1c190d0747d09c3a600e10023bc64122916882fd60e67300400028138ac21249c4a643412e042d5c838224f81001f130023960b2d827085f,
  0x4ca53b575edf700800c202cc05f0572f73ef1e8180aa406ad874ef59048b441535a45e2207003dfcbdcda6185743490080005f2f09efdcda80802ca0a47c17cb0332e020016cc00b,
  0x7c417b9f78faa0f80d8480184048180a21100895a0e00023e2092d980be0ac5613dfb9011d4467274819b095028fce7d3e605f2e76cb0f7294a6904c2884a68104a2007262f011,
  0x90583af809003e209f7e13145f2d98397b9cae51d2051fb490895a684931780a85101221a848005b3072f73ef05cec28d119df2d88e46a2485370a0031584f7ee529dabaf6fb814,
  0x3a88ce4e9028fda48439b641d698486836f81e900a761a6bc82013152b81c002d98309cbdcfbfe209cae51d2051fb49080e090f48167b0d343610170c15c0e000482400f7ee4165f,
  0x100011f1c216cc0092fee797ef05828e672118087e75748140cd80265728d24203819591a8da9a160e84df10a1a21975300697194020016c1060c272fe20bdcfbcbe09026572802,
  0x3b0803018001d840381c000ec20140a0006980085b0135c1c0003020f00d00010c0022d9880c00026133804007bf3a040200373efe580b3d65cf81001b9c27bfbe02ce7773bde,
  0xb4928b9460b8001205dce13dfcc4ee5f29960b800045fe5fbc1009f88141a060b41026280c8c55111168500010031b80c0006048003820030180001980085b01350200003020f208,
  0x804000801010be06e582f73eff881c0a16b5848270a1f9faba140b854236c7915890cd0a000200603808085f0401415cbdcfbc1216b5848270a3f575c83f37c11580f0b8614a24,
  0x100e01f88240a06010347caa4e8b05a268a024005f0101b97ef0a8a20a100003b15844b038005f0102021ef05f2f72090281c15840b04e096b851bc2414b54945019299713ac9,
  0x552840810000201a0ef7ee796060207c3d6cbd444376bbc8e4ba564724511360200020041f8100009f7ee7960bb504000040281c03f1c20340defdc8f820aa048b05bd588f5bae09,
  0x48801000058489e0d0002c1a0ec782c00080488416000880c140700a801200047bf720905bd810000900811cbdc94c931d0400023efdc82c12f209000205f0884401f10281c0601,
  0x10280e0108a980400010404e0200027dfcb0300a0a0200010180400037e201038128a04000201c440400013efdcf2c0d6c07000205f0a824000df7ee410047a0200009020100008,
  0x2008010280c04c30080016122880800020083c020008828020704a9c0200]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2.refute 9 9 511 63 333 50 0x10000000000000036a00000000000000000000000000000000000000000000000000000000018800000062000000188000000620000001880000036200000000000000000000000000000000000000000000000000000000000000000000000000000000014a40000000000000032500000000000000000000000000644ff4e500000000000053de40000000000000006a0000001a80000006a000000da80000006a0000001a80000000a0f0f09470000000000000001c44400020000001b14400040000001c14400040000000000000000800ff0061590c10e2f000081418210c0000007448040cf0000000000000000000000000000000000000000000000142800000000000008800008000038014152e14fff90088000000000102c41d1000fbe248948d2000f7fa7f8113f7ff000af7f4fff7f8000efbd2e1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f000000000000000000000000000040d86201008000ffde6fe7fffe00f9bffffffffe00392d3fbbbffe00e58c10000001fc _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2.cert (by decide +kernel) a hF hC
