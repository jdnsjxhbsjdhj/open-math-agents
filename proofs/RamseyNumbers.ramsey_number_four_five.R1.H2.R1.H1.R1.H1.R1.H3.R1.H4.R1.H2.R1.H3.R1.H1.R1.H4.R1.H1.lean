import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1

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
  0xba2a5a9400b36dca92d2380e0002cdba2ceb46cd002cda92dcb42cd002ceba2cdb3ecd002ce0aaeb002e8b3911ba800b36e8b3ace002dca92cdb3400ba2dca9275384efa02e9002e8a92a4002e8b72dc,
  0x58c4258800a92ceba2a6382a84490611e5297c43ab0001104597ea9002a4a94a52a2aaa9ea8002a5a98e0ab2ae812afa9c00a98e0a96a9a9400a98e0a96a8a9400382a5a9ea6002a4ba2a5a9aa5002a4,
  0x902ab3c0548a2a004968a6d0002ceb702a0a12149401b3c00aa05015a5fb3400a92ceba2a8449060a828446b3ad2b6aa6acab96310963002a63827fae2ae002a4ba2ceaa024449060a828446a9ab162,
  0x410f444a1cb2000b3adcb1ec8b1c00b3adcb1ec7002e8b72edbb8f1bbc00b3ae8bb67743eee002a4b3adca08e341277bb4002389f7beec002a4ba2a6380a829cc230e0cb4800a96aaa9ed1002ceb702b,
  0xb22f0abec8002a5aaeadbc000a92d129ac811ac8000a511a15002a4b72ceba2a7294a638502b20f043af0854a5002e8a98e0a9045110c230e0c948a9109a2bc000a98e0a92dcb3ae89404210da2958e3,
  0x2a81425f1c0565a2f4002dcb1ea4b384a12046b20e240ef1bcacab2ef3012cc486c8002dca92ceba137868e33c50644a5abcc00b700100937bc800b1edcb3aa4b24020042408ce240d2cbc400b4615,
  0x4191120893bbd8161af423278bd400ba2dcb38c6b2067ad6b7ab84fbd19c4e45dbd48224c916115f6669fa86a0bd000ba2a8b72cead6b7ab84f440c664863a4a5f135992759b6588a25d5163290a46f5,
  0xad6b7ab992a4af4bbca02795863290a46f4002e8a98e0b72a4b382a0a125386d129cef814f23102b44906446f412c639e0a227899808d2355c2bd000ba2a6382dca92ce0a828494e1b44a73be053c82b,
  0x449068ee7dbd04001ce33c401488e13bef5bda6d208a0279925618ca4a90a46f4002a6382619a87e27987bd800218a261e6a282f5002e8a98e0a92dcb3a7d100418eef50a828494e1b44a73be053c82b,
  0x38cf100523488e13bed129e05bd6859c26d214a3290929847a77cae84cd58350bbd988669950d0411b8605b213001dc77dd52c9df002a4b72e8a98e03bce121c7f986f5002a4ba2dcb3939446ac0ac24,
  0x61dd42ba0b3560d2f90b9b5231e80c0295cbd000b3ae844539ab2f4acd39002a4b3ae8aa139446ac449060a828bd2134b52510440bd670214a329188bd000b3adcba2a4aa2a63802b091124182844407,
  0x1345044670b44e229c2a0a2f712eef2489e6721328e19669df1b85e2c1b077c00ad6b7ab9966544f27af6bdc00bbef6002dca92ceba2a8a98e04450644a70386d129cef814c4b4aec38a610102b09028,
  0x2c20b838d52fa0d84c00a98e0b3ae8aa2dca9111419129c0e1b44a73be05312d2bb285ba45758963ad6b7ab850388044e6f403ddf258959b55d38ddf002dcba2cea92a841912a16e915d6258eb5adeae,
  0xb72a4b3ae8aa2a638111419129c0e1b44a73be05312d2bb28558963ad6b7ab84d140f238a610102b0a9502348861dd49e22f100ae84c6e0d20b66d863484f1ea015d51a0d000ba2a4a98e029e0c310ae,
  0x449060aae98bc5714e856487c23d846183b8bc00ba2a6382dca916258ce13bed1984a71ec7a6726a38e2f270a274dd42c22f002a4b3ae8b700458963ad6b7ab91241a8577c4d0340e6655d244348bc00,
  0xb72a4a98e0ba2a858963ad6b7ab91241911ba6cd0a828b40e13bed1984a71ec7a815813122f2388b9e5841483b6498623d81002e8b3adca10f3446799e400b3ae8a98e0b72a4b40e13be611e87b58963,
  0x382e8aa2ceb716258eb5adeae44906446e9b342a00ce13bed1984a7b487e1f480816ec665843ca70a843ba8186a7ca1582fa002ce0a2f9002ce092f8002ce0aed0002a4b3906a1000ba2ce44a2f002ce,
  0xbf400a92ceba2a86056258efbbbeb5adeae44906446e9b342b1044061d88278a1a167015ca3672fc002b5adeae13c4b65afb002e8b3adca9aa83802b0902a446fab3c05488018a49f1fa66be800a92a6,
  0xb2d0338acc486ca002cea92c7b72f140ce2bcaf3b2acb012cc486f2002c8c0c00b3aa4b72c7bc50338802012cab2ecc48702002d0be2cf8ab00c0400b7005c0000aa270bfc00382a8a9a66bf800aa279,
  0x83702418bd9eacc2788674ecc002d2b30a1259987e488b3000b3ae8a98e0b72a4aa2ca384a73be05440f2b4af1ad6b7ab9d3899e31f87a205f9b2c8d1459bb30006499967062b2c00b72cea92c7bc6ca,
  0xa98e0aa2dca92f2bbf02bc503388a7b2803384ef814c6310f2441c4490d2355110942a836cc96a5f38cbe2d45f5092c69c0f1492d5984159800ba2dcaa2a6382cea92ca384a73be05440033caf149111,
  0xa92ccb56cc002ceba2ccb52cc002dca92d3b3000b72e8a92ceaa0e059801c0942b8aef40ce229cc6310f244285969044b0264940f4b4415cee30eae4660a169e3427c7e741730000b0316169c00ba2ce,
  0x27c7e74573002a8a98e0832659bc7e376899bc00a92ceaa2a6382dcba103386dbb300138902495040a8a7008a64de5a17cc644a0c888f3b4c00b1ecca98e0b26d7b6ad8b66cc002ccba2dcb5acc002ce,
  0xb397417c56149924f16bb7eddb7ad5000a128896661f9222d4002a4a98e0298aa8166f002a6b72a4b3ae8aa0e059801bbf0240ce229d73830c03160538502b4d254125a6b1122b0ad2ba7a9bca12899b,
  0x8cc00a92dc38573002a5a92dcba2cec0ad2c0eb5adeaebbef2174595980150ae25cca641aaa9ea1c9bc290a90443cc63ca53710d2356d469ed5b8ee465c4e88d180e9c38cc4c3ee882fce96b4e9002dc,
  0x878285a6ef64a921485397d9c1349e665758f98bb9c9c1b859a46e687690b94225694107d41002fc6056258efbbe6ebad6b7aba2fa12eaba6cd5a6d0bf6febfc5e17c7f1f19b664a11363ec04e95ced1,
  0xb3d28c0022071225700c0700077c3487434002dc0100d0395787400b3ae8a98e0b72a4386d129cef814c4b48e2011120d00dbd088255527de1d3d434001fa7e09687400ba2a8b3adc0aab5adeae446cd,
  0x2a4b70e30d000b700701c00bf18158963beeefad6b7aba2fa12eaba6cdbac920703b5d44d1382264c5207000aa25f088006056258efbbbc92bf2ebad6b7aba2fa12eaba6cd87ad0be14128d781fc34,
  0x3c4f1002e8311810018158963ad6b7aba2fa12eaba6cdb42f8baef9beafbbbefc8cc92070070d141969221345777d735d6d10f23e48c0d085595689ebd59c48800a92dc38a3e002dc011df002dc00541,
  0x9465011ab5ade50002dcb3aa4408e1391058aad8002dc00ad7002a429a33001df5cd2cb463e48800baeea489813c6d4b56d15ce29b5a330701c0009f1fafeb5800a90a7b5400382a6aa20cb5000ba2dc,
  0x66ab725e65ae6bab88001d0771e5ef1dc00b72ceba1113ccf444a35b6800b3aa4b70059450261ce1b6ecc006294947a0c1854988a02d4a53c1bb6400b72a4b38e1b6ecc0050209c2949651002a6382ae,
  0x2344d1b99b13e5571c5a17d1a96572461fd002a4aa2a6382dcb3ae8140f444a7a13051408e13060c314f344477888561c27521881216bbb8aed6d5b927c47370d166d967f4977f400a98e01086cad595,
  0x3ccc3994e1b6ecc00801408a60165161dfd552279ac7a0b91251d2f06405002a8a98e0b72a4b3ae8016d19450261ed8a0e0c30215accc3941f53751131665386dbb300229ad94121084512b68ad9e9fd,
  0xb46f0856b3386dbb30020050229a2a5382b0a40b0327a8d52f530501346e7588a5119b13dfd002ceb72a4386dbb30014088124a294bc00a98e0abeb0ac607ac82e002a4aa2a6382dcb3ae8b46d883111,
  0xb600553a651f00b5314c002a4b72e8aa2cea98e0b46d8a0e0c30215accc3941f5444f3994e1b6ecc00801408058a94e7f42b0a651030ab9ea29042081406f1e92e400350e62460c3a01400b72a4b382e,
  0x60eb10021e882fbc0eb2002ebbe525c023e5322925ad1b6eccb5c1cbaae9ac2d47f5295284002a1e882fbc0eb1000561622487042beeb0000e0a9aa894a24002a4b39057f400b72a4a98e0b44e1b6ecc,
  0xaa62aad49627ab7ac2fbaba1c13457670a3049440300a52879000120454f04800aa2a9aa400ba2ce442e2002e831ab2002ebbe5258fad1b6eccb5f008a41cbaae9b514c7f496ac2b1030104bab210036,
  0xb8c00a96aaac4005cedbac000072ebbe6eaba52249629c023eb5ad11e633b6efdbfacc110561c87ab5eb1beeb2b8a1cbfe2a15c7f2799c1e400072ebbe6eaba5258a7008f879b4633b6eccb5eb1acae2,
  0xb46d5b52ca8f89ebeaf51f19c15c548696617966002b28022d3488880efa002feb46d5b52b2750ae2c2f478cd21f20078c00aa1e378c00382a6aa20bbd000beec8110424c6e4002dc02008000e0a9a61,
  0x15d9a1bb012bcb075703002a86c30100079506ccac2b13c4349a81cbe6eaba56624ae31caeb158526499328c5f5a43f10188bf000b32b0b4702bf6fe112b31eafb78d6659800bf87abf444acc56b32b0,
  0x6f4426c800a98a5b49b26d4426c8001e541b32b0ac4f10d26a072f9baae959892b8c7a1cad1c0acaad6b7abafcc0f049e87cb2c511319659800ad6b7ab85015d9cc1000ad6b7abad1c0ad528ef59e84d,
  0x404ff8e8b70003f10188c2000382a6aa20dc1c00acad1b4ad5ac4d2351c4811f61520ec04da16e4cc1800a98e0812062be04002b21544c711c134b05002a4ba2a6380a5b48a829e0c318c46c84411652,
  0x84d3100079506ccac2b13c4349a89eb8c7ab4702b56eab52e2acaca02007072e959ac8aa444115b24c67abd47c28705c1a697c1f136b072f7011385bc222003cb750cd71524e2dc00bd1c42dc54a224c,
  0x1e400ba8790d0f1506ccac2b19a81cb581c00079506ccac2b13c4349aae31e872b4702b56eab52e2ac80801c1cbaee9b90b761e7875040b20ae2c131bf166bd1d38909c34a7a804501351a5d41c002a8,
  0xb563e6cad21f87d2dd8159ae2bb1ef9aa014b1844943b00d868c88c61000a92ce41201002a4b39036c8001e6ccac2b1b46d5b28b700d66b89245d400ba2dc3c966002dc00c03000e0a9a052dc00b1ec9,
  0x7d0fd3f4007bd48bf1ef002e8b70f0bf000b382308c00ba2ce43ee4002ce0a6c9000a0b589f1f986745e52b0899a6c7000e0aa1ce9a400a99e579400382a8745d1002e830d860001c5d6d7506b1b46e3,
  0x666a1136a04f1900548c5370a002e830709002e830308001845cc1c5d541ba6c78a6c9b90237bc8e22f08bf54b5dd8511056a7c80acea0666a1b1c00b3aa0a8000b729fa7c0022c8c3f7080014d52df2,
  0xc2c00b9201ac633c263ebf210c2800ba2dc3bec70001c5d541ba5848cd73b1f08c26d6aa629aceb5b2601b92b7abacdc29488fafc84184002b3ad6b7abad6bbc4f5d6d75048e22efdbf94b14880a7c0b,
  0x38279acd03386dbb30013890249429bc4a76699c1b8856c2275dcaf221d273cacc4000ac633c27080893c14b0f0004d1853cc3800ac633c2309aa6b3ad6b7abacd667041853cc3400b3a8bc3000b728a,
  0x2d5c22d459ab18cf09aa6b3ad6b7abacdb5c0b0570ec3c571bb104ec5205400506c7536d5c22d459aefac633c26a9aceb5adeae13ecdb5d4b02c15c347bc39971530f1bb104ec5252c00b72cea92a8,
  0xac633c266db26efba708aa6b3ad6b7ab84f612fba330bc32d7b55b2b51668a88c288955359b52c7c5e01549c3b0c92a0512b0e13b08a1a17815002b18cf08c26a9aceb5adeaeb344d15c6ec416c1493b,
  0x2589e762af23088249fcc287f1f2cb52c00a99ecc2800aa1deabc00aa21252c00382a68213b002a42a52b002d2abd27002b18cef0b1f090717550629806e405610abc150001c5d541b1e29c2948806e4,
  0x50229a166dd04840d8365ed82c00a99787997779d1b46c00aa1fc7f000a92a6380a682ddb354ab835fc002b1bc12705633ba708c26a9aceb5adeaeb36c78402e4acab2c6d44ed4b59ae231cc83522a,
  0x29a657411b318742165a82c431d000a98e0b72e8b3aa4386dbb3001408a66720b29ce240e65494c63c910412789686f82c00382a8a919c29a0b14c5764881742792a45f68a0b002dcb3aa4a98e1b6ecc,
  0x6d5335945fb9679b9ae7666752146b002dcb3aa4aa0e040ce1b6ecc004e240925410a713c4e008a610d376b047118ac6c1d22be0b002dcb3aa4a9aa8382e840ce1b6ecc004e240925412f129c5113c4e,
  0x235795e8331ac00b3aa4aa2a6382dcba103386dbb3001389024950f13ed310c29b48a71444ec406b1bc5730217830f21ac00a92dcaa2ce13ed31d0e1b6ecc006ee1e10338902494291444e1ae0b1bc57,
  0x6546e18191222baa0cf21ac00b72cea9102384842222aae800acc85aed9c64853ae400b72cea92b3408e1234a389d9caec5782c00ae6ba1d000b3adca92a89e44f386dbb3001bb89240ce240925bc46b,
  0x2140a52a750020b9d60b002e8b3adca04f043a769d400b72cea90e240e7682c00b3aa4aa2dcba05f9e44f386dbb3001bb89216903389024950fb4c43aceb5adc2929c511ac7a1d20bae6279d4576699c,
  0x89d668062a2589e23088bee5a13457c12f7668601af10179380300a5286b002d5b523eaceb5adeae8cd411feff249fc64cad2b86b972714e2754046b002dcaceb5adeb80060b2399313c51a09924e07a,
  0xbb54b52c00382a6aa14b94aae126b5add4b002dcb3aa4aa2a63820c414e429d02384501344313d9b1b9c885c5e15da452c00056b18cee9c2309aa6b3ad6b7abacdb1d84071755054bb563e6cad494525,
  0x36ef42d9d8abc88249ff3307f1f2cb05400a99ea33000b72a4a98e0aa2ceba09e264a2408e129a0c29ca9765e01d88c2d8ba2b60d52e6d8490f330db8a5ff208ba002a8a98e0b3ae8835123667a8c10f,
  0x3c000b4633aa6b3ad6b7abacdc119c089a21505e6614b002fc3312549c00ba2ce438cc002e83146b0018407175b5d41ba708c26b1bc233aa6b3ad6b7abacd055271ad81b52d5b602e2e8962ad3b31cc8,
  0xaa6b3ad6b7abacd43a0b9aca11fc7c6644e16d9b438001aed18cea9aceb5adeaeb3496bed81b512bb908c2214b1feffa149215ef76686064d91168f068cad76cab4ecd036dff43800b72ceba0f043a19,
  0xb52a98a52b7f6d8aceb52e896adefbaba8cb370c49d0ebf9e52488d2217852e12bdc68181936445a68cad949cf4210a5b068000e073dcf000e073252002b31505364612002b3669981514b0006bb4633,
  0x2d79c56a86c3e0327e5a8001051c8684d1b9c99c400ba0c2308001a2d18cc15612d842166b51868410e806d95b000a99e643800b45736122a532e242000b45738cc156101c5d70bb5d41ba5811aee4,
  0x27892beef752c6064c4e16a755113804a760000c0294a9d400bfefe1fe71002d18ceb3ad6b7abae9b368c07175c2f0c1a17305584506ef8a4fd7d04f8059b9b6101f0c2bf0cc329785a85b1745e7216a,
  0xaceb5adeaeb45738cd8407175b5d41ba56a15c5414c226605e95afc332f34d6fb12c964d94d05014002d18ceb3ad6b7abae9b35736101c5d56a2589ebdd4b670609c676249915a800aceb5adeae50496,
  0x1a2d15ce330558407175506e92308805186842018a49627afb52d2fbdc4c1816abf45e645be7d8dd05000370d16e99100096acef72794b182b5adeae13276249915a800b463315e129592f17afd4bc00,
  0xa92dc391ba002fc332275b0001a2d15ce336101c5d6d7506e95b08c052c8aa444115864be22842d08061f8a700259256ea764980b050005294f06e76001840ec30621ba002e8b70f34bc00aceb5adeae,
  0x1be1c5082aa6974a6e2b000141a015b457307175505ef1e09e8cee94bc06aa42289f04331e59ac7f51c00b70060180005068b45738cd8407175505ba59b009dad451e2702d8606e108ae010bd2649800,
  0x95c6595c00ba2dcb3aa4310c640ce2298e140a6d38d04495e6002a4ba2a8a98e0a9ca6995e62a481215a2955a37ac6f314d02b59c8348620cab76da3002e8a9adcb39123185917d98a7888a75e620d9a,
  0xb72e8382cea91113ce7f730ae771062fe7a8d6301408541288a08dd13e8973000a98e0b72cea90a829e7f99a0d21657730ae770e5418bf9e850136886c4d71ba8992c4f92c002d4b2a084213c4b66d93,
  0x79a027eaaa98606810d2354762308292cf34465749001009cc2ca589de82411cc0004213c4b64e5819258002a6382e8b72cea92f19fcf34452400402730b5a0a6d1084f4199b64e7a1946e87e57002a6,
  0x81800ba0e0b72cea92a6bc503388a829c9e264a29fdcc830c03166f814e14092100402495544108ca0a6d781ec7d04fb68ae2b485a266e35dcc002a5a98e0ba2dcb3aa4b4af12789928a7f318c43c910,
  0x6c000b72cea90a8338d184e4b770e5418bd838e341230770002d0b583a4b002a6382dca92ceba2f140ce22a0a7830c0314dc9be05385024840100925551041d88ca0a6d7804213d122b59b9e8501ba5d,
  0x77000a92e8a98e02a0a76c20c300d18160a2adb0002a5278a279aaa6c1b0002a63808c1d89e28a616c0826c000ba2a6382dcb3aa49fca829cc4319dc98cb42d6829b44213ce54199366e7a184631b9b0,
  0x30dfa988f4448e240e2d40c00a96a6382e8b72cea92d2bc4a82789928a7f73206318c43c91079a027eaaa984d51d88c6c082834f3444d1491ff00402574fc77277a09043f0001084f66d938e0631ba1f,
  0xa504780ac2b608844d9374dc6e2897d9ec15cea208fa2eddc178194fcbb000ae2f0bb690bb002dca92ce27aed264a2a166d1b8e3412292099319063576300ae1f074194fce3002a6382e8b72cea90c5,
  0xa98e0b72a4ba2a7386dbb300200662238c68ada3221981a99a2e8bb2f000b72e8b3aa4382a63f27f27899288c030cc53cd1140e6fa9eed1d88c385021084f12d9bb6ecc008e30055d44a7a8c0501346e,
  0x298e140adbb3001a2a8b2f2ee24c921645f6608846c8520d926686f14e5f858c54121031800b72ceba2a4382a7386dbb3001bb90229a561bd9a2789368cc43c9109562a2a483735982acb1199a124c00,
  0x5d5417bc7882d84ba4c61105e17d9b3180005068056d15cc1c5d5417bc964987827a0b8cd84ba6fd2494787ec8176b5bed9a66eb715c53ab822a168c14586319921fcc6002a6382dcaa2e8b3aa498aa7,
  0x5cd6c055e58ce6b1f07f1a2108052b07175505ef612d7259ee284c6b42e209e51b5180048370d5494a12e3e4f87d8dd9b0ad37d2047e3604800382a69ca739d0df37c00b382709c0005068056d15cc1c,
  0x5cd8407175b5d41ba651522271ea750509e285560be2802c1654492bf4441485fc113c050006102f0c1880bc00611876143005000b45738cc15610145b1e59ac7c04908c025189d876143004800052d1,
  0x2fd5d6d7506b5c114bade22ab8060dc4e16c6164d35248185346800197664550dc0004a2facad10558407175b5ee982de51fc73053000194c284a20d62211704050001105e17d9b0d4001cc7c1fe0b,
  0xbc3d8fc324a81853ce337a114290c91418001f69310038c006118860c3837c00b45736101c5d675b5c128be224beb2b512b01a518cc15ba576720d93613b7d8ac469ac62183154389f4c6002a66d073,
  0x1302f38cb606000aa1a838c00aa1ae0bc00b45736101c5d675b92d704a2f88ae99f4df0e83e0617415018002d15cd84071759d67d37e3b061828fc38060004bc12acad44ac068bed15cc156101c5d6d7,
  0x1d8128bed15cc156101c5d541ba47f1f01811035c1068bec968a4fdb9018002d18ced7505a2872011a00004a2facad15ce330558407175b5d41ba468b2045296224bed41cc42bbe1c1e8c61385b06055,
  0x3aa2fb45738cd8407175b5d410d6224bc06b52514adba3e54bb2042bbe1c25ae408e75845782b5ac73c5542a2008c0016c5d720f9000581144d52dc91b8ea002a679cc6000e0a9a7f1cc00288142208c,
  0xacad10558405108439f5c007c945f361d85468140001404a2facad15ce330558407175506e91d88c220a206073318d8378ea08c68296fb12c9668229806e4844ad2e5e105000054c6048de36073acae9,
  0x16d15ce33364d84ecac2ac1808cea2607b31818002b3ad6b7ab975b5e7a135419d6fbbdd44bbe9702cf65295a294922e58e3a800b3a962e400b729529400acd9c66499245db08c00382a681c1800012,
  0x3a8979d6fbbdd44bbe9702c9e52b04294a32e58e01400116b3ad6b7ab84d15c58acad108c6e724de7d8dd35dc8bd0352b0ad690ea002b3ad6b7ab99b6684f27af608c00aceb5adeae5d6d78be7a136b2,
  0x378cabd1ac32455a2620970df43005002332b4b6970e3130ca00186319f61fcc9bd1c52b0ad1545491818000cb329f60500004a2facad15cc156101c5d6d7506e9050059e85811457aceb5adeae13418,
  0x8062f968c9000e0aa19d06000048140027aa122fa1412000156101c5d6d7506e9b46335cc12aca2f01586bf0cc49d6cb5251806e46ead82e87623088050ea9ea1a0d4f98914bb2042722ef138969d418,
  0x2209252e121756a87c033a8000163eb541507175b5d41ba6c81101810aef4dc96326b259ae23521f7c12faa6ac8ce7ab8c7c32c00ba444b2005b5418109b28f81507175b5d419bcb7b51731ad2f49622,
  0x5d541bec4b259f28194d2887c5e1082bcb2850e3428ec1583586cdc000e074908000e0a9a0a40c00aceb5adeaeac966b88d43a84f12d9b6ec5b174357021f4bcf6002b35d6d7506ef4dc96278357bafd,
  0x968358be2237000016d26ca3eb54156101c5d6d7506e932eb33da6f2ded45cc6b4bd25804dc4de5a0d62f888cb000cb016d28f8156101cba4f6b56d4345032dcab5cdb289c883706b9beb3ad6b7abaf1,
  0x8ce0183a0432c00016d28f8156101c5d6d7506e9accdcac98159ae27d096bed373a83534afd710921505a64c23bdc6037000acc056ca3eb54156101c5d6d7506e99bcb7b51731ad2f495f480496bed37,
  0xb5d41ba6c8110c9062b260566b884287eef4dd2f00c9627aa9ab305496758ce7a80620b8c7fc18df0e9f15d0da478549383a00005b49b28f81507175506e932cdcb2044326b260566b8a1f4bc03aa525,
  0x360ceab8c99bcb7b5103a15731acab289258065abec4f12c963f47c420df2c8da38dbf1483a000e0a9a6837c00aceb5adeae59ae2350ea13c4b66dbb1743587dc14bcc9000cb015b28fad50558407175,
  0x16f10541c5d6d70503a3249b1f11b050000163e05584325739462a61d85598cb324007d5f3468cb002d5751d32c0c90001c5d6d70503a2843a00005b49b28fad50558407175506e932c3aaceb5372b7,
  0x3746e66c4f0a5be0d429000290a400ba2ceb70e0a9aa4a9429aaaa729e053c9108a829002cea92dcaa2a6382e8b6ecc005250a42a4110f8a987390f2830c030df53765c71dbe2b51a16a595c9180a400,
  0x6101c5d6d75051b1f0295ccb775166b88ae2c2781b99b13eef1e83a4e00c0295c0a4000d4590e83a002a86ac3a00014ba445aceb5adeae13458016d26ca3eb54156101c5d541496c9b922a59ad4a0df5,
  0x52e9116b315c056ca3e6101c5d6d72849723152602f7296972e49000005b49b28f81507175b5d413242926c90229e55522d5407a8bdee549f73d429000c9052e9116b3ad6b7ab84d16005bc63eb5415,
  0xba445aceb5adeae134586101c5d6d7506fb3255c0300b510c900014ba445610570a6b3bde97beeef240231bab5adeae13458015b28fad507175504a5028b94e1800d488bf7015a8af2c173754c900029,
  0xa98e0b3ae8bc4a8999ce4457c5fd092a00024029052e911457610231bab3ad6b7ab805b481507175504c925895bbc4b32eb260566b89e680a6a348d5805bc8a43500e1f32400b56d48186b7d0cb00014,
  0x1400ba41c5d58405405b563e6cad20505811457aceb5adeae13429240231b8c928b04bd47f89ee331888c40a8148355a991bbed412cd46f0d532cac2b5086c4af01400382a6990cb000a8744a8002a4,
  0xa9a4f324005ceb0b31414ca16c02c985cc6002240612fba9ba7f61f060001cec60a4146e9fd0541c126244beea87c9000073b18140541cb204906029002c2b0c1c002e8a92c405400ba2a4b141400005,
  0xc045d6ecd434b0a3f400ac8af3a908350b4704f6344fd000e0a9a633d800382a699cea00005bf4a81787482ebe32cd837000af2bd36000ba6bb32c001cec605015072c8240181104731ab132418000e0,
  0xb8a783f400c0ad501487218751084f12eb5bed9bade99a60dc20593190631859c140fdb512fbaa224f8a52e5715bc3c3700001475ad6b766c8721870142fd20593184fd1f0740dccb3f400acad2b54fd,
  0x338cd6d8cd002d1ac2ccb5e336192fbaa5688a2f424000148721875b563e6cb020a44213c4b372fb66e992569840c6c1b85d6721a4d870a122f296fd088b9206ea5c5930f0615bcdc000fd40c00a0d66,
  0x2efaca2f19e24b50424adba7f4b62e2fb9e1e1254b80012fbaa2219c00b463321c861d6c81b067ad59c66ab71c071176aebf4e313c8164c6142422c26b2b50b62e02f156bb1d0ea420ab334f618400,
  0x95a1015d2baecfd1d095746692b070002d18cc8721875bf4810ec420a6244ad861ae101a400671921903b002d1ac2ccb5d418cc701a47138cb8089861ad2fba90919e104f85bb420187d7606c3b8c41b,
  0x19081bf45e82ebe1c074bf9d1619912ac7167cd92e0710004d10db8670572e000a99ed1c400014cb360700000521c861d4691944917ab5bed9c64a0bafab7206ae1c2fe1d0cb36069002aeb46336186b,
  0x6c0040dba7f6780540001475bbcdc184142404213d9b05000bbcdc01461b46b0b32d71d41b1a709aca2f1c473b18b805015070491162419c14002a66ccb8002b2c26d18cc0521c861d442ad59c0eeb7,
  0xbc54bd170334d9358f99224d456408fc3e33400939c234ccd0012b1a44c154e36b0b62e0004beea87c90000750708721b0468835bf4811c451131961cc006719214c71002a42a86900042bec1c00015,
  0xbf405206b0b317321c864245b3e4605d8d90ca875b8ab432420c8000148721a89934dea210a432444a40c3b63b4240035903938d6000d7376f440c000148721a418803e031293f400bac6908ab238cb6,
  0x21c86334322b4b6328ac760dec1e46220d9150f99264d35c32002eb24022acafd01481ac2cc5ce1721c860bef4150fd35a890c90916cf91817636647a1d132ad6e9090c0c8009023f0f90900289ac890,
  0x117041a40006c14258051d41c1a6d54adba7f6d15ce171cc44115a224022ac8321705a721ac364acc1c32002d5b45737f5ba85d2b1a41b05096014731109011475071a2ab2b0b3141b5e1cb9022ac8b8,
  0xa10d2356b1b45f9c1c882f7011385b328ae4c4be90cbf97103934ce6fc533340350cfb03a3b33400bc63eb2acf50574871173f4cd00289914d72fe8832800a92dc394b8002d0b8ad4ba8675d6d71cc00,
  0x1d41c21c863340959b0001ed450b086186b4bc670666f2de2f4f82f5cdc49684c2b4ac8065d9192534c536ca0f908b133400b7009024000c81b05096014750708721890b52b230981089bd71b058ccb8,
  0x19e6f2dd378bd7316a5a8052534cd716c418780c8e8ec916442f84100041366408fe5e474dd938410004143240364005d5760c27e0300b510d7003089be5d918dd2fa6034c000c873bf4052041b05096,
  0x88e404011c930d300233b44bea224634cbe000d3a25019fa3a478ff9064c474d3000aebd0d6934ff8ea393b4d300233b44bfa1a452b8eebd23a354ff938be000730148721b081aeea2417502566c0007,
  0xac8c260566089bd8cc5aac6d12f85bc04b02f604a2707350da705c7180d34067e4791d904410023b51637058d3002842e0be9f63b34cbf91644430ed88cbe00288918d3a264d3b51c9fa3f42cd30011e,
  0x840090005e17d9b11cd3002f2b46335cda20d201858cd0001b05096014750708721869104560d44482ef2afab51c488b4470adc811d1d19a4ac10400bf4052043206c142587507087218cd15454106d4,
  0x33ad460566b89b785ec72d000334d31cc096c8d6ac4b7ac98159a53242170d20108922a100900009c08738cd73b2a175056685ad4806e419e5a8bcd600073b46335ce170256601ed4859861ac678062f,
  0x2187506c96070321040914043135991f0b334cc6ac6d12ded2605b50240006c05bf701204b42bcb3b442e3d8d15ceb0bc088b3252504ac858dfb90cf6dcb3000e0728d1002fd01481c04ea420b43d8d1,
  0x52c8ad6b7aec743345d164d366efd1705120441ac6d1b54b7ac981711b794db9354ce37cf62d441002335ceb00becc2b4ac50508859334d2013adaf10400014dc18432002c81bc50670140001401487,
  0xb3141c2e16c32c9bae015f9ac234ac0c835000e072c320000521c861d409050321043517009002f2b4633ac1a2b3034804683c22f9585c002c821c861d435176fd66c81144710d400024320148721875,
  0x1cd7a5ec611a11417400a99e91a000a99e81840082c15166335ceb038c2fb30b62b141c2c730cb0c8f9b25ed255e8331740013efb18c8f64c4100005aec15b22b5adc181d28c050e9172d1166335ceb0,
  0x8b1755041f002d1b56b12dd66c09b28f8331862c2d0085655850c1f07c00b72dd2d000b3ade18400014750600928415b22b5ade8c21c860509baec740d44bbec4123efd2345d0d400176d1b55b2bc6d2,
  0x8fad2a25fb555010287307c0014051131401cc00ba0c4340db7f833002b1b46d58f9b2b48b71ceb2605667ec1f9f18a0ce3469c215d62cbac1f0011e101c35c5160cc00b46d51cdb28f81f6318b0f840,
  0x25000b5f00018105827e4f29f05aa056ca5028b99f58d1005d00035014750600928415b228c21c860509bbf494234711444c155936585db84531eae007e33ac0e30becc2d8ad2b141b5de4a1dda2c033,
  0x2dca92a82a4e1b6ecc008a6ad6b7ab873b2d99670811346c1aaef6b07a2b0b677802002a4aa2a6382dcba07c21d61b44e1b6ecc028752180283283300c33ce1594160ad481adc74ae6bb1404c1593e,
  0xa5052a4e3323c5c17c599f93c0f4301198f62925120368056b96a2f0c000b3a9112000b7290118006046bb51ba00802002dcb3aa41f087b44e1b6ecc69c75218a65840a250a9416780084a1204668802,
  0x1f014750600928415b204121c860509b3a6d1ac2cc5045c166d7508351587123c3069c1e065530c00007c051d418024a1056c8104872181426ce9b46b0b330ba330c5cecf0d4561c48194590b5d41,
  0x2e009a1409002e8b70f4024000147521887060092849b056c8052b5a32b70d41f10456148e917071666d11645f2048fb06a15ceb065acca5d41b5f0b50b0c17651b3d7e64074a80d8a7c020c2c0afc02,
  0x6649120c8a6499866e921644faf8701d0175d541c2d38c300c568461217bb4027b252c05c00be6eb8656901d410fc795197d898170e52305c00b5ddf1e575b3c30002b3ad2b610eae07c000241200012,
  0x10e8cc32b5adc4d14005c103baed6559c811d03d5fc3600141060020485013443666a3a8aef2789605304596a0a7d440300a57035002d009ec94b027000300081201415b22b3ad418ade8c1404d1b814,
  0x1a44a00018008121404d10d99a8ea20c175504270d44f12efb66c961b95d0d8916486519176a829f06439b56d4aca02348d570819002d12e9fcac8c22b2024ecd50e4004bc904f419064000604f5d70b,
  0x56291a405d002a4b72ce0ac24010e103ed155cfca417ba445d00019be6ea060020484d10c3450479b3121ac2c7b46d5b4ad4ac84a13c4bbed9b2586e9b602348d5c1cbd67b0115cd36f034002ef94c9e,
  0x4e40d87550220835602826804002ceb72a48740d386d138804540880a8285682161d2d10028002e8a92a6382ceb710644a85ad6b7ab84d140e1b44a73be053c82b092612148120d996489da48fc1757b,
  0x48c14c103c5940400284baa2f00aff0148187418048431419200c4bbec3b190634fc960115d06804002a6382dca92ceba2a84450644a7058963176b5adeae1d0cba1457140e1b44a73be053c8e20102b,
  0x35fdb8ad403400060020485013443666d1ac2ccb5d415cc3513efb66c961ba171a4910e40d0003005c76230880643409c0401000baef9ba81800812134430c0054952ca122fbe2ff2061d012ef0d49e,
  0x400382a874010000048fad1ac2ccb5d4101b00008121d88c220181404313599036ea05c3513efb66c961b95d0d810245dc034000600204843ac2ccb5d415ced0b263027896c101c858170000d03400,
  0x1404d0528c664832299866c5913ebe954704ac74040012f09300400a94e0a9adcba2cea9262306aa3bd0daaead29adb0bacc2ac01a2a08bba8b31cc8249ea221eb310f244210ae9774119220e1666853,
  0xd4ba06042c101485c010000204815b22b306050134146640424404002e8b72cea92a8a98e0310c5830aa29ce4416d1385028a88321833834ac2addb0100000812014048fafc03415b206eaceb5062b7,
  0x3c4340a8000601210eb5adc4d01704052bb1d00d05c198f9b2bc7028b57ab403c59428000e0a9a620640030986b5017002d56e9fdb46175cc0d00002048016046b3c6d4b55ba7f6d15ceb0b32d701076,
  0x66fc331505e4b41842e002d12ae33bbdd912c632c42b0ac00004020481814043135990a09e246ef6484b190630aad18cdd9758ab2c42b0a800aa1a90ac00004020a09ebbc1804843bec972663ec0954,
  0x20815011921bc6e166920723e6caf1b4b025422d11a2f121f77e9791e9527e0f5004000484307c5064ae1b828cb4633ac1d6b330bc302b0b87a071d72c4b296dad2b4b6a201737a6b07000b46b0b32d7,
  0x6043ad6b7136d50702aaf8701d0a8040fc0700034c8c2281565c590a800c09b28fafd0481f82e2d34e848bc98012715481c39d2f5781c002a87741c002a878804000020481f06043140050060b0a02a]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x8cc040aa0b34c9875cb605e6bacadab50010001cb46330040521002214042b0adbf41207c1810eb5adc4d1402aaf9a41c0571bc7403415bf9d105c9e2ec6bb693b808d50a80000405216fd210020481f,
  0xbf8120100004ada04800a98e0ba2dca92ce444f39fd5e8d69a41824a157c1369b65e9c0480030986b580401000aa2a6382a499a0c238aa29ca9764040007d2019900800014020481f00485212fd072d1,
  0x1486b44190c8ab618d1bf88107c008fafc0641c000010140907c1814043134020123e6caf1c081289541550a027c282a08401000013020241f2388b226fe04812000040241fb46b0b32d70648e22c89,
  0x4f04639848695a65b50c08000081003b54597966080000280c500170020b010051d41821c861a414034170663e6caf1c097a8954109d650f56713c5f2cc0d0000401487218750049f206ef0ec2400004,
  0x3a0fa0a80d000e0a9a090a800ba92f1af086dcfe465334c173598b70a0005060b17c0401487219565100b058fe4f1b7148160014109c24bf60b17c0401475218876701812c3b18c6ca529305e7d55820,
  0x9d56254286546c595670f41600024bfaea61975066d70340d00024bf92f1af08bf60b17c04014867447521d9926c0d672d58f9b2bc6d25ea251a14109c102a095080160280c56c2814c544f142398f7,
  0x4c00554175d6f9bae2c058000700d0c00d0001fbc5b2072255040d010051d4181305114087004170595527c0d0030b010051d418a330c0344c1445005d4121c86bf6fe15986ba8191a17fb563e2a010,
  0x2854b9ec950fc386340600056154e350c2f39c130000401475ad6b706087218010347e1f474008cb1405113037158556509504e3eb46330bcad2b1da03400bf4052040421c30058070213e50c1306958,
  0xbe58910079b3c07ad6b71d0cb1f486672cb1b064152df8856d08461558b403d3a01c000047ebbc04014750604bad6b71d0cb1f487218068fad18ceb0b3141b5c1757e9f02c11a814004d9c0927d1b015,
  0x136a113ab5adc870047e1d2ef32c4b0183005808506cc5d6b0baab1b46d52deb201c561553e50dc1718f8018000360b16c04014750604da844e018300047ebbc4b21c16506ccac2d1b56b12dee25d6eb,
  0x56c1a01c000740e0792902c000181fbc5b207225506d201005218685e8300360b16c750604d138870044c05817b589f8bb08bf5d1158075a1640e0080003e4750b496545cc070000d82c5b010051d418,
  0x5580b5093a1b0465b44801c0050404014750608605c0a12d5b5080b03800020240181f01005218a8b5410256fe4bf087447521d9cbc5b2072255043009ed21a17a034181344e82c0759c6c1654202d56,
  0x1d4182180d1384d0181c07c306caf1b497a8946850408091d101c3e4750b4b2848be600180001c08010051d48621d9c1500d18992a52930900607ca8b5410256fe4bef16c81c895410c0270604d1380e,
  0x23afd01eb5adc081f874bbccb3606315871afabfb06c000400018012248e01005219d12a269b44ac020000180123afd010051d41810c471085c01c00010051d4180060b0184710afdbbc9f0180001005,
  0x2c0d0380f4b011000086c80f00005b5c0e000010340d002ce0980d000088f80b00007b44080000101c07002a4b390201c00015410180001175014000040401000b38250100001401010752188706006,
  0x1c130680f034060380bbbc49acc2912eb5adc631b66a20074aecd81a4561c61a05ac1afec0078000180e02c2707400022f107000022d5068000041906400ba2ce43419000118041800011b901300006,
  0x2a07b1d069aec02000180640704c1a03c0e02c0dbbefd126b30a66a050860262d1404d04802008000680807004004110180e02c1dbbefd126b30a44b18c6d078a85fc9a2242c0f8165b4140500006019,
  0x1c87a1a4571fd958d52fbea00054d43486e199c50780004ab20580004966050000681901cb7048000601901c130680f0380b03408bf6ef9a8491b463aceb50a6b700841bed9334d9b20a0b8686e05488,
  0x802033481e000080680e0340400afd07afe2a0104bc881e23582ca134c1e00002bf47a1c81e126fb07800020021cafd078091707c1fcd33a4a106c1e00007060190100d03c0b038160481394efd11002,
  0x417f8d4891e02c0f8a182c471785f6681f94c631b16d00800068010441c010080341e0087e280a82260bbf45f5fc3e0b0101e09a148695b81f0001a0501d01007058120081e278108c87a4bde321883,
  0x14020180b86847ad6b7ab85fa02532046312d9305c9f2395505c00008180640704c8124a6a07c000081004c191dc1e00008b4810000080681c0380d010010440704c180641dbf402078a0b587e4bca8,
  0x1c130041e0180b01485290a3a02e39a8d311056a3c7a086fb091389d425002dca3424002cea38210000206407024202147fb8c200000f0380b0341e07e1a11c17158710800003c0d01c13060190780e,
  0x980004c18064070780e0100d058110480f0741c07c20a02bb94cc91084b0eeb5142b719d701d1c10c4d4349795ec8c2230a09400080200001f078070641804c200946994cc91243b140200000206019,
  0x2bcbd41e874223d8f0da1f11e928280000f02c020380d07c1e06407040160681209469080261c46789042bbc9fb2015024a108a1a350d2811c6c045a1505b2f8270000e03416048678904c155c1718d2,
  0x7e707220bdc044e16cbe328542b9425d2430b4bf882883ec220000f02c020380d078160481d0101a0201f09c251a42019dc10987189042bbc9fb2015024a108a1abd1c62b85a152892f85b183015d9a6,
  0x2c0d01c1e0140208022214a428e80b8e6a1fc098b44515f036686e054885a8200000f02c160781f00810068120200e0180d0100107414080251a4098686708a2409871b2042056ef2849f258270a0d5,
  0x4c19040140140102622218a227003bb14e69c03000020601904c2001c1a020010141e0180b214a428e80b8e6a1e87f27809055d4114582b8b0ad68fbeeb7086ae0904d9d43a4e001000180641303c0e,
  0x13c5abbd380280c8615c0c47a5ec050001e0800706808062b5adeae66c236604f20dd42b8b06a8090000104c190782001c1a02018ad6b7ab84d12c60128151999820dd42b8b06a8040000d0100e08002,
  0x504515eb564ab7ab84d6649d2722d234040146e240060100006820064070401305812057012789981202350d57080600002034200041e0180502c0f038110741c07d992722d2349dad6b7ab99b08c09,
  0x601901c020041f07a5332417124631419200c0004c180640703c0e02c0d0081e0800800c04a02bb94cc92184213e2dad48e236b766c741b8fc06c0200003160040100007c1e0042003c0e02c0d0081d,
  0x4014020781f005920040000c021580200003008440140000c021480400013]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1.refute 10 10 1023 63 692 63 0x10000000000000000000000000000000000000000148000000520000000000000035200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000064912480000149a0000000000000000000000000000001952000005290014d34f70065de54c00000352000000d4800000352000000d480000000000000014800000052ff0eff0c000000000001a001550000140aff00177012806483300e02884200000000e00080100000000e10000300000000f0000010000000000100000000000007b0000563d120097f0000171900000000000000000000000000000000842068106ff00014af7bff97f000dce9bba0ff8000fcf87c76203000ff6efa2020000000000000000fff000000000000004076c1ff7de0007a7fc1ea00100000000000000000f4cfffff040000b5fdea5220000054006af2213000000000000000600000000000000000e020ccc4400007ee0000202400005ee0006e4c600007ee0002e0c000005f00000000800000e4fd7bc70601fc845f6bc70e017c7ff7bfbffffeffbb0fbfbfffffffe4f779470a01ff849f7bc70e95ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1.cert (by decide +kernel) a hF hC
