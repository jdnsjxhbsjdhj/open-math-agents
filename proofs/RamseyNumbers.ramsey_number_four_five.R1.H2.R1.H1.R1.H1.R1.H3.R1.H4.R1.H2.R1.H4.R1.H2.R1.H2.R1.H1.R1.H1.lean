import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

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
  0x5eb5004010003150100100b165e97a0031bd380401000c5402c6b150031bd380200800c5801c5719c5400c5801c5718c5400c5401c5f160031bd380100400d431bc5716c5400d431bc57150034fc6f1b,
  0x48005e817054137831a00179c6c0300c00047150082d0fe84c64005eb50044110034fc6ce531317c6000d3979c6ce6390c530e54c5c005e74fc6ce439000c6f4ed3ce6398000400100b16c55795e400,
  0x215ad6b86f1dc0f5ec1506dd8d540001002c15f27c0651f07d68f540031500803c58019f6800b7530034fc57160080301001044100488ac5d154ce7d0b420621be087520017ad3f504350d0017ad4012,
  0xd5355d5a2c7645cd6000c6f160134e00c015e4100498903588b38c3314340e18601754d55b2d5a2c7645cd5c001bb56d580000c041b06f6b7560017ac581605db26c80000c04d3b15c5802004101847f,
  0x10b591845e7d0861a1a2d6000c6f4fc540204412c171739759d59f2d6a9379465d6400048601d9dfd6800d3979c6c10048c33162c75c5c1d9f6d6400c6f16d380300579040126240db38c3315866c805,
  0xc6f5004b05c5ce5b3a7dd4c2d0b9886240d607576c01a053580f03d141926f330cc7327b5ec1785f1d1dfd4c005e811c6f4fc574e00c010431600804d5db06240dc5ce5604140601a6227db3b05d6030,
  0x6838ba5bdbab5d00003d386fd5aa60375c0034ec6f4f0471500803d435222b53c1717394c5098274603cb52847d1f21702d21ed58ccf0d6c00047150082e10284d6400d3c040074e0471500b1600c10,
  0x394c33175b7b45c176ee8b2d47d2ed0a83f0af5c7c83dd787017ea6a880dd6c005e74ec5716008015e81004412012b8d740601c0d5eed605c186f1e50e06aa975e00011c540201003c6c10d418166192,
  0x17760d7c00045aba5c0bd800004811c16b07b82b0a9cad7c00d3979c6f4f008110497ac5705c5ce530cc5d6a2ca4ed4190650a9df7947017c6205a007c5b60c35e00179c6f4f04403d3b5222b53c1717,
  0x1705da4df1194307bf61003150097900c040441004b0517c74c09d7c046cd7c651f29368c5c014077b9956602a0d0506fb5f000125e81000c045e74ec6f5077816060196f43866006036fea22ffd7c5c,
  0xc5403010025e705d86cfa10641942a0fdde7bc166d0346618e01f5f0031bd3c110497a0431500c0400979d4f05c5ce50f03d1075ed7f61b3e84190650a9de7bc166d0346618e01f5e00011c5402c15ec,
  0x20a28195de7c016060356f63700011c54020497ad7c280a519c0362a4c6419637779c605a370017a04811d431b1906577816066b01705d8dde8a5e39bfcd2bf9a98dc00c145c181eed8800044125e810,
  0xd3c11c540200f50d488ad4f05c5ce530cc5d7a3709918b5284170600b6358a91b7cc6fb56333c2370034ed431bd3c11c54020497a0435222b5ed4f05c5ce53bcc58dc5f1d1d71b1f346c2a8c6d4a111c,
  0x4622a0f3567ce37000290b197d8c005e71bd3c110497a04315c58020074ed4f05c5ce530cc50a83f0ef628b293195e5058186f5c50557b03c0cd5b5e7cc5f189acd7c0000c040f4386635e0034e5e71b,
  0x34e5e71b398e4d488ad4f05c5cc3315180f25258a2ad59f2212357cd1bd6c00d3f50c6c045e411c571600801d3b5222b53b7b05c5ce530cc5d6e37b76dcd7ed4170601d88269807604135ec0fd8f62,
  0x8de8dd4b53b7b053bcc33175bd7ded1c4795899b67a52b706720c8db75f48bdcb0b0c9d59f36483dd6c00c540200404c6f50c597a0428db7b05190652108266edcb75cb73756058186f75e7c1f30d75f,
  0x77dde1bc180659d6f6f302ef4b5ef50b1f0a9438d9000d3979c6c0300404398e464f0530cc57b5a01c47958b5c66e528a4c9d9000d39795eb4f0471500804004e63931bd4010c580322b17396840b6d4,
  0xd4edec5ce530cc5b52840b75b01807037644603c949628ab656835cd6c0000c0400705210828d59e46c6f7cf650031500803c58125e8010431bd40045ec17a370564f64190652108266d9eb7067b75cb,
  0x35a0d980000c04c6f50049926635dba450ba9c6d74005e401010e63931bd4010c5b4e00f057b6de30cc51c4795899b94adc326dd64dcb03756649f20f7650031bd3c11c54025e74e398e400637d488a,
  0xf75e660506f3670034f5e74ec571600801c6c12d417a00c11a34e5018070357b6776464ef302de5bd018bd68b06e97a30670ae03a2c00c6f4f5e74e00705c5ce530cc57b6eebb7658b35c7c83dd7406,
  0x1bc6e67a370034e5e71b30cc5d7f568b36900315c5802399793934e044125e80300750c6f174e4c530e510ec3fd4c2ad9a8d196dec168bd7e2c79416d9df37c070bd59cbd2f3da00000c04040120ec3f,
  0x48ac5ce5a102db53598df52d4f053bf5ba34681a5edd95f41c4798bd1a8bc00c145e173627b029d6c00c6ce639179d380301001d488ad4edec5cc331637d6c2a0fd390ee51d9b68da40601c0dd922c,
  0x5eed605dc67101c069e88bc00d3979c6f4f044e639315c58020048ac5ce5d6637d4b53c14c3316d4a122f09d18948b958a5147364a3461179f189d1989c00c14681a5f4d90005eb50c6f4f04715c5802,
  0x394c331752c1753d663789c2a0fd390ee518be8d1a069d91edd951abba2dbb75c7c83dd7406035a00ec005e74ec5716008015e81204759c146117b62a4c68d91ed4682bbba2d8e6edd71257cb5d0180d,
  0x7adce18c6a67a2700179d3801c15edbbaedd71f2d7406035a04e40000c04004851bd9e4cc00d3f15c580204410048030100122b17455339f42007dbe6202145400c6f4f398e4c571600979d380122b17,
  0x501a70a37003051d4837a9eb0b22f00315c580200c040068d1a2cec17647b42c89c711e5eb6788389c00c5402040125eb1600c040068dd92ce0ad1a0b0691a3058b5337c8524e5190da396f06d05817,
  0x7336800004d380100f16c15ee67c0d67a90b386a1b5aa7b1a702c28b5e3706dcfd9800008040c84b1458dd4c000134e00410c580367c0d67acec142c0adee8ddcc1a86d6a9ec69d198ca363375200012,
  0x1e2976700502d8e0bdf00e43664b6600179c6f4fc58040074ed4315008110401200c3b22b17394c389e8d1a468b3a2f67e906780d3c07921581d4b53da0291204fd8d946f80b0ea9cd480004316d9a37,
  0x1a93300316005790440400803b52ce0ab05a419c06c05a5d8e02c300c5f064836da800c14631c1ebda400040125eb15c5811005790100200f53b52ce0a9818ddcf05dbc7304da37057a863a419ed981b,
  0x89c00c6f4fc571600979d3803007050ec8ac5ce530ecea34681a627d49330180d6819f1bc778b5ea4693300011c5402c597a0401200c04006d4136ce0aa8d1a468607538ddcc4cdcf05dbcd9b6967b6a,
  0x5e74e008030100dda807c16a61358ea8c301a9efdb000c571600804004039f431622a61376b000030042c13c536276a0001104003c5716008017722d06d1aa027d0c75200011c5404008861a29368c60,
  0xbf97b05e27db1ea7d1f1cb04b13300719bcd8aff0dad47a18f134190bd917072acaf6c003058e762171ed7b04cdb000d3b1600579c5411008065ec0d01e93b5352dab69dad1a8e519db0311498f8e400,
  0x474e00f15c58015e8100497901002c15f17a981a4ed46b068d906313c4d03f536b57b8dc8505dbc0db6d6adf00142f63b6e000101e06a76b6d00179c57160057a040110080404b1bd405e1870501807,
  0x172d46b04f03f575edbc05f70003057b5ec1336f00011d3b160057a00c04c540204012c1762a4dac03d7b05f52d5b696b46a6ac0ba08330c1bc7c1ef0db520005e187057a9f1dbb6217076131eddb800,
  0x633776b387a5f058075217569463a018ca5ee7e055330031bd3c03005790ec8ac5ce530d331845edb36ed482c12453dc18689c0512400c6f4f00c11d3b15c5802004100497ac5ce50b0539f6800cf6f,
  0x35e25ed87a581b02e8adc00004715008681da93db000d3b4f01003c6c110497ad4010398e45e71500b16006ce17a7d45449c143b22b17394ef30cc5a01883c04211444619b2d62d4017360c85c89dc8,
  0xc6f5000f4ec15ea9f5f40bdc106019776d703d87cd80bcdf387c06f1cb566a00ddc4000401200c045e979d3b15c5802004119f431c16ce178617c6d46f85c180751d83a0d9f47cc2f215c86c9ad06006,
  0x679ea1877000315c58020062f18467a376c0034fc540200404c6f500431604915127050ec8ac5ce5b3a7d1845e4cc317a9f1b86e0db1f40c84cdc044616dcb75af70836dc53300315c58020497a04001,
  0xbdc80581878b733c0450e4368d2a36609d21406036326805e8c800044125e810d400301001c15c805818769e23c234276321787f679f01ab7300315c580200705d91f4a3461dc80000c040070521876,
  0x315ed4622a8ccf0786900586079d7d1986a015a34cc00d3979c6f4f04715008e6391150ec8ac5ce530cc51253309827462d4a12522e5629476cdc3728c83212400040110497ad400301179d38016fb72,
  0x19e320034ec6f4f04715c58020042b12515c143b22b17394c5b52840c9f44cc7520c677ae8d46c5c7b63546133001334cc000040400d3317079679330034ec6f505e81200f16005790100212515c14c3,
  0xab738b293da774dd43214753638074cc00c15f47b45ddd40000c040074e044125e810c159f6780d1b86ad4df279539058180e5bddd000c57160080301001d3b05d8a8d8c99f6780d1e7537b7730022f,
  0x6618d6642f03d7b05dbc0e5f07cc6bdd0005e715c58010097a0401201305018075ed8e05c2f6f2b0175ea7c47217ea8a94391aa03dd000d3b1bd3c11c540400979125150ec8ac5ce530cc50ac284cc26,
  0xddc000457a04012c15e56a41617dbc7cc36de00000c040bc31a8e031ab7700374dd0000100300979dd37601d8e0bc31a8e031ab7400003008046618d0c776000030134ec5716008015e81004b05dd356,
  0x6f2b071836174197aad71c80f7c3600be82dd0000134e5e71600411c540204012c14661a86b7aaa47baa51c80f01df35ed810d8136eb78000110097900c04b504dc17776380501f56de06a1aea37cc52,
  0x7ec727c8520e2d56e81c056975ec0fde0000441200c04c15edddde51a86ba8dfb148727cb770017a04012d3b05058186f2d603756dd9f20db77000115e81004b4ec5402a4f69b530513774ddf7879416,
  0xc6c1004b504cc49457050ec8ac5ce530cc58b293b50260ab698e59e1b86a7959c05af36f2f4bd6037c0398e4000471500a93da705dd1eddd45dddf7817e39d4a39000030401204715c58020074ec16b8,
  0x125150ec8ac5ce53168d8c99fa419e034f01e46e606338dd1873eb005f740000301001d3811c54020497a043160982ad8a8d8c99f6780d1e581ac23705dcc73c6ed4800d3979d3f1500804044030057a,
  0x173628a918dd00004410c6f4fd40125eb15c58020074e8e533125150ec8ac5ce5d49bec14c5dd05c183627ed181d6333c2b77843905df35ef56032b70031bd3c0301001d3b500471500b160497a8e533,
  0xd5c805818dd377a363267a031a93300012170608d6b0463770001204316765cc173740031bd3c10c580300411c5402d3a394cd150ec8ac5ce5adf74a35cc8ca3767d81036b70034e5e71b1251530cc5,
  0xa5682e0c368e280140722c92607636525603c354757b6fe5d04d10591de22c00c57160080301001a359e8ca390034ec6f4f040110497ac57160080301001125150ec8ac5ce5315338e7526fab746c3a,
  0x196327a4356fd1022c000497a44016065e344000049e77781c3c5e344000d3d7ad431b011793934ec57160080104410398124cc824543b8e45c213051d9eb46cc512635234ef8c02a22b17396840b1ea,
  0x12515c143b22b17394c33153322e2ca4ed4190650a9e57a5ebda418bd481bd2f3671a918806035ea5ed7e0ac15ab8810031bd397ad40110413312515c143b3bcc520876211eb0b02a46e308e45c8d48b,
  0x7a5eb0bc356c2b700315008010131bd4010c58129f6cec146d18933b8464b81f47c43213c4d616dcb75af70836dc628003057a5ea0c133000300cc3180c8b0034f0457ad431b5e74ec540200f1600412,
  0xe6280001200c01c6f500431601179b3b05b8464b8374176b0111886144eb72dd6bc397cc6ed5aa501f770001200c010131bd4010c5b057d04f136b862185b72dd6bf710e7740031500801043169f705,
  0x315c58025eb50c6c030067d05a28197381ac66cdf36a04300c5868a000c5716008019f7057a9f4ddc32a0400c54025e810c5b4e00c040041805a7db3b0522e28adc64ddc32a05b0dd40d11356621f2,
  0xd3c110488ac5ce5b5293124c33162c2067d457050ee28794651ac66a05ea7d2e10cae0dd2810031bd3f4e04803010010471500810c58819f5150ec8ac5ce5dac300cc31035c1a01886044d051b0d5e81,
  0xe3387c281da80004012766031be8100179c6f4f00c01d38120471500810c58819f449457050ec8ac5ce530cc58b293b528118c67da5ea14f6a13c33a000dd5eae605b00522c003160074e5e71500b1b,
  0x396806204dd5d896bdb0034146077900315c580300579c6c0400ace1805c9f7050c0330c58861805cdb6a1104ddaded68c82dd0005e812c1444136b07b416196b2dac00044100497ad4305721be05b37,
  0x404398e4c6f50d3810c58038b081b386017115c143b22b1730cc5de44e7adeeb85601d4761113bb825161652326dc6a2dd035af69c391cdf34ec00c6f4f0100300410c5b4e04715008814543b22b17,
  0xd59d98ab7a580751ce51324f19fb7b0034e5e71bc580100e2c206ce1704930cc569f563262a32400d3979c6c10048c3315d78a4f1de8005e715c5801010025e8100480601d7b691a305c6e7677900179,
  0xc5a7d6f9b00cb7d0017ac574e04403c58015e40400b1bd40601701605d7b7580f65e8a0717d015a368482ba77cbaaebdf000d8b751337c0034e5e71b04012398e4c58018b081b385c1243b22b1730cc5,
  0x1727d1251522b570d03261b6acdb570031bd3c02c57160101100c014ee2c2044945774b38601708ac5ce5de581def7ca49d306b7ddfa806201c0d28a6180bdfc00c14390e9f3df800c54020041104810,
  0xb3860170494570522b1730cc50e43a7cdeb1dc73582513240601d7ba94171b9d932400c5402c580301001044100493b2067d4548aa0188d5dbe0c850d63570031500b16010030071b20588a013b8b2ce,
  0x31f4dec32df9bed6000c147519dea6c400d3979c6c010497a398e4043168b081b385c1243b22b1730cc57662a05b7a582513c5af6c4c90d0c90034ec6ce639179c5716008010117a040122043b6162c,
  0x8e96032a510ec00c6f4f00411c540204316d5d3b8b081b38604543b22b1739581def7e6bf7d0513b0017ac571600801d381104012dfe2c20449457740edb1d5d3bb38601727dc15e10581779d7b19466,
  0xce10e3c1ef92f002daffc5dd2310646a3717680b18777a28490034ec6d7ad4179c540204316004e6390ef30cc522b170ed15c1449206ce8b060dd37fd5cc96c7583c13b0197b055af9fb7e0e86e1b1eb,
  0xcdc195fb38438f07be4bc00b6bff17748c41928a6a00b22800040122146e764810017ac5716008015ef1a05d8a0c82f61c49124000497ac58014374fd4315c6c0304011cdacec143b3bdc1063370657e,
  0x5e74ec6f15c58015e802010030e839c171801807036fe5ed8fb60170b4317ac771cc727b8490988168ea5190346a1962280b0a032aa5ef19849000125eb160050dd3f50c571b04403cdb050ecef72018,
  0x7a01b32400c540200c04c6f500441200410c58721cc77c1581d59a76b6e921481ba9dbbac601d9ecb39cc0a237310000eb18c6705125eb22849000030131bd43051dc731c9a76b5eeba481baeea22800,
  0xc54116053b00179c57160097a00c040043a0e705018075ed8f05c317a86221c7b67881454005e71bc57160097a00c04007500443a0e719c14771cc723100601efe5ed8f05c312059e180627c700bfde0,
  0x80104316d5b186071961c175ec0f74a8d72e2c051810034e5e71b043160ecc3315cb87dcc3c4688aa2c00062749d20006017dac7480004810c571600801c15d0764891a1ea768318de7d0ad8700002,
  0x719c600179016cf0017a05c170000263d8f0000100b16c557b5ec00d380f03c0004011771dc002399f5db1a27e000120401176ddb00316041cc9f40000402c5b159f62c00002c56cf61c000457ad3b15,
  0x639c200012705c1000127098100011b50c900002c5411a4c7b0003a0e718c6705124c94553bd59811ec7a7a83161e2c0ac278de7e171d276ddc03f555ed8f05ecf7197d0644900001c58035f57d00012,
  0xc6ef3bcc0000daadc400010036b7580013bc1693a37577ca7dd4e37a4c001a08476f570000100b16c568da34004ef05180627487b325db7700f1a17b7c81306f53135810657d706cf0bdc2a4c0000804,
  0x119164400005a068000c15f0bd42f7c8841edabd92f3796f4dfc00d380ddec005e40701c005e40601800c16931c06d1af587c371bd434b3ef3bd1c20bdf2210867977700012045e579400d42f4bd000,
  0xd432bca800c6f2a1f400c6319c14390e849dfb7701807ded7b63c31dfc7d1ac7e7c9a07a82f0c860b84c9772e01341b6457eb7380b75c112400d42ddb74005e818e0000c6edcb70000071600d7e5f800,
  0x7480fc7400c670501807ded7b6806017c62325dc1381b5fb80cac527d5f47c71f1344bc79916eb1dc731c0031bc731c00350c771d00012041ba6e80013b057c98f0bc3213431705917d47dcb32acac00,
  0x22000040116fdbf00012040116f9be00002c5411a12840031c4ef19c169314b1dd4df4ab4621f888e0014a41ce6ec1b22000041bb6ec00c59ce738000071600e90a4000042adab4004edba8dc139f57b,
  0xc70767a88230cc51a1b119629c785d8a910440000040400d9ec7800d3b1b314c50031b5e4c330c001eddb1a31c000882200022084d5c7b22000c148814c4ea10c96f9bf0c86020df4ab6901fb8006dce,
  0xd2347e0800c6f47d1c00d4348d20000119064000d380c03000c55d675800c5410741d000049c6088c6705c7076209eb14c4e7a9bf4428dc7c6117407caf7ce0400048107672b00002011a3c7c00c1718,
  0x14b2c1c5ee1158509a846f83212b72cac175ec0f03199e0c000119966400615af1f72a61400c58106bdaf00004005856140022319c1587a3431171d005d7b7580f0313bdf01a13aad7af53137496e990,
  0x14b2cdc84d61426ab40601d7b708170c9bc14c00048106f1bc003721ec69dbb66ab400c6705e0b8314c4e6c6846f9bf0c9f27d372ab44a14066e01e706d7b03c0c664530001279de700088c67057cdeb,
  0x31673dcf003057d372199e5dbb808a1bd09b81000106f5bd0017a05b6e0030501f7b221f4dcad6199e5e036600305135c2644320bc7d6eb2acb1eb7a46b2200012718c67052238114cc976c4e7cdeb,
  0x305e0b83dcb52dcc60d89eb1172c6175200001c5acedcc0009b52dcf52003051348801d3bd4dba8dc1373c60d89eb09b2c61783003051ef69d993be044dd4dba8dc135edcf03dd2641eb1f72ccab82,
  0xb3c076a722003821ec687976ee0228099bc6d1bd0ca2800315041b46d00013b19c1452d4b821ef691a064195e57adea7a462c899cc8720c8800c6f20c8000d4321c8400004036719c003051d8847af82,
  0x143527ac711d78307384a41e119b7cde78500012785e100019071e7e1000b61e301c176657b03f830001278de3003051c06d1ac607be90672f506ef373af4d4800c670513b227cc701b46b8a1f222383,
  0x78ddf1c7700001277ddf001bf3277020b84c7b5a171e305d7b03c0cd8d3bdf414d68003246ac785ce1b7019779df1e37841ce18003245cc15f4dc866de77c78de107386002840c8c9c17827c9f4dc84a,
  0xa453001bf6fb8532705d68756c5eaa3461173794ef7c78e920641c0697ddf40bd8f5a00002c5692a48006fdbee16840c8c9c1786d69f2dc84ae137001b7b5eda005c5c78f5a000c94ed9703d7b05c13,
  0x7af2c1c9ee09844617860005312718c64c33148321060dcf1ed48851e86edeeaccae2ad4c17de9f65ecc40980fd8f8500012042acab0000040367f5200049c631914f22a10c96f8316ff85d6860d4b73,
  0xc7c5c05c1bd91e144000e1449c6319a11be0c4326fd101738705d7b033884ec4a0a3896bc1444000c59b3e240003c0c65f88001d0caf64e1c00c62840cb73a34286c510d9290d481cdef7044000c144e,
  0x227667ddf57c4771c8c412c066e97bc68490004ec64318b0260adb4c74170197bd980032719e184e1ec6fd586b018078a3660c45263e280005312718c6785e1a846f9100c4321bf561b9bf01807c797b,
  0x4364b8a000d40f03c000d3f504390e00316041cb7dc00d417a3bcef0030505c1b14d1018c267102b7d1ea101f500012711c400001c5803a011000003b545300305c631912453440c913b868a1dbc707f,
  0x1787fdce7d0982ae00147b9e67dc7818f1e92c0076f181ec697731c32449c143b3bcc303c0c4edd26b3739f6201fc26e00147dc63c7853438f006e28798b61e3177b52d92c00d3cb62d800045e679800,
  0xd5868179f5dcdcf0982ae001406aba79ad81aacfc797cda4090f592c700000d9264800007165f17c00011a5e970002611280b54000040400d88a0000c60c91ec49c15dbc7069771f55ec0f0324b4edac,
  0x8b2801104d7d1ed7c8540c3320e1bc6c36ecc414707300f59211000c6f30cc000d4331cc400c58106c1b000356c14260a9ee7ceeebb75dda453072b80af537d36600012ae2b8003590f75dd74001b40c,
  0x3247bc14651a0646ade5bcef4bd5f07a7676b0003247b03c0ca5d3bd59ac1b71c11065191b079413065df110003270579b6ee001978eee6c0260aaed7cdebd75b000280adc4dd9f896c000d593bc1766,
  0xd89c70001117b05cc9b5705d59acaddf21004fd4df36f377adc00d58446b17b3247b7d53b04c17b57676c3601aab70ab69a8c38141bcadc0001003a8ea3002806bc38adc006484a0d9bc6c0005ec17,
  0x38141bcd8400adf7b32766bf807112d563f7f1bc6e1b2a3c7b857a04dbff5cc0361d7000d42ffbfc00045e87a000d60530181b5ef85003057cd8f1af7f7c030dfc00c6efebf80013c2ac736600001,
  0x5eb701f7bd9b5cd87861c3691bed8a97591a993d81f5064687944400004a96a50035c1117b05cc9b5761adc07def667087bc1453a8c1b1b86ad8193100322202f4cc3680c647bda017b860000364d93,
  0x7c3561bb7bc7b66adc440036e14ed5a002aadd9cb3f5c7081b0648b5edc603c0c0a199d7000a0380b3ef370af422ef580c280c998ded93a300bd70000100366198003051885d7bab7000c9b547b1117b,
  0xa2d26000040059b66c00110831d449b57050ecef3144f0ab66dcd10dec5c438f07b628208b6c5d2e8c09b8d468201a292c0001002689a200049c17181ecc992ed511069198677976ee035c137616f434,
  0x49853438f08a0b6c5d2d1805cd884fd992e7b77b1d882d62301789b8d44f00305c787920a257b52d4b400126d511305c603b3bc7520e4bd89eb7bb73a3759b78798899b49adcc5eddd95f7d7c651a06f,
  0x110821d85c1804914cf03bc3b43a282db1713f18a10c58cdfc26c338c52c01b795ec6505c158e1e34b4f84b000049de4b4003bc3b8a3184ef5856d263ed2cdc12c0010d9792600044127050ecef316d5,
  0x3152cdcf1e7782c0a479209f44bb521237b6576302c4800003655950028dc7869198798e19c4ba33335de00003a712e0004fc628411049c145c4b1eddbc32179fc4b000113182092c20227d60074b000,
  0xc14c514cf012362c79de1e4827bb527b77bd64324ed2c6f8c4ddf680e036dd84800004d380300410c599f0359e4b1cb730144b00000d7901002c146a1b5aa7a4050bc476392c0004914cf013c44c1718,
  0x67800c6f3c6380031305dce8d0b02919e32e21f1d657bc09f405f01d7efebfdc34b01b4b800045ca4b00020c75c17627adeeb7aee1e6ed66edcb75f71bdf3d740601d7ba9417d84c40004fc628411049,
  0xc140601d7b05da6729eddbc32179aa698001708320a27c7daa6c4337280004ab06a8000197b05d8edec0717305d66de7b71c20a270b029c7d9e78dec196dccfadd67d2d4b01969800d433d67c00011a6,
  0x65f7472c006993b311ca05d7b03f63a01cb0d4386c9ca0037d6bc1472c006992e170c420e8472dcab3dcc6f9de0cc6fd69ca00010aa9de000370d59573000c15eddbc32179aa72c004b85c310831d684,
  0xcaf541bd2e00011a24c40004fc628411049c14481d4833112e171a64edcad65ed209cb6f8336fc8077829d8d92dc00b070195f44800110df41c051df778001a080688800005cc1437731ec6480b17b63,
  0xcac6f89d9810845659f0b3c65c7e35003050a4367ce2700011a29de0008220c75070195f6cfc7d9e8c865b72de4b6dd72c00dc0280a6b8698004ee846f8320cdbf7782866388dc0421157b064c405ecf,
  0x7c354ce032a2a8b92c00048117228b00350cde8a0032bda86f0cb54a2400c6f369780020f05208808d6801084592db2b3f2bc7c6f195f08d4000040361a4b00082200831d52ec1427699cb7780f5ec17,
  0x23000d3cb72dc003924491000390e694a4b000831d684c145c8d64b09e894ba9c7d08789df2660384b800a1305d64320bdeb7a68b7333897a8aa7000db372d668900305442801084592db2b3e5ea2755,
  0x20b52895340c82fa2f6ee036d672233453400352a37057d3721999c8e0d14d00017079c792e0004813f18a1044127050ecef30cc51d52edce8d09c678cb597d0828d6224911c92d624d3179108c2de28,
  0x18016063376cf380541b7c1d9a0461215a36b4631bdd801400040121786c765d900003a7e23003050c82f6fa8bdbb802076d80df01783658a2200003a89620004914cf01204fc62841103b31773c7827,
  0xa1033110824ba22dc8c58ccb6c5c9b1813b123050a1a6660fb116317c8730580000da70340014dbe0160309f7201400d3979c6c01044125eb50c580200c04041880d186cd8050e189036cec16d47205c,
  0x231344b84fc62841262214cf0120c501443dca338e1280140011082231344b84fc62841262214cf0123053162301433dca338e0cd03416a00457c9b2204050008c4d04914cf03bc3b43a2856d2613f18,
  0x1270520a220146a05986e1c81119f201400a136e05e8b5ec180cf88129860001172418000051a8442088c4d12e13f18a10498886014cf0123053144210e80661f4dcb870a4668cf7cde88a0580011082,
  0x7076ae006818696a600b058001204fc628411049c143b3bcc54ec8c14d0e3c2282db174b93418005a8f58108451795b61a33499e37649b3edf38c0767c8321336a6525e01400231341112e1204fc6284,
  0x13f18a10441270565a5e0587526f590c9e9a2f38a28160031cd50271bf8726c000140613f186597b05f7b01c44124534d2a306c151831f0588cc73541946876681800280580000ea62300097a84d6432,
  0x6c764b70357d2de6fedd72ddf058000140712044c60161c45c4bb73a359b09e39b7359b783cd5364b746f26c1600012041d726c0001448110490583c11680a8e32db083de416000050197b05f7b01c48,
  0x7c00b119de0140000da83c00020a8410f051d4673bf590c9e9a2f6de00ef00305c71f409cef0030510c2f7d08c19c4300002690c50000501c4813f18a1044127050584210c2fa02a31d483c7d9ea9467,
  0x910160034f4c84600016014b6113178b28045c20085be05800d3d31110000171807c24a101600318c14491104fa10480140601f7b5ec17058792088168060314433bc533c08c06c15d643270780db623,
  0x7b050a02ba34490569019c6f7c5ea1fede7972bb7479b719b13c00c59cd12400c1465199f47c5ea0c840cf83b67c4800315045b70ec00a34631935205800c600505a2ca101d01400058050ecc311916,
  0xe5984c800dcc1ec142ba3465199174c40007b537d11700002c5580458000059d3bc00a3468dcc49794828e59bb7adcb74c30037b0598edcc280782ba34480197b13f805f8157dc6e1bf1e2d80005f73,
  0x2af4a22f50f1f06000000716a398800002c557f5fc004c753dcc1ec142ba353b04c1a56c64208498e419bd3194d2f5d79f0600004c753dcc1e0ae8dd930545df219c50e11324d15b000107013400036,
  0xdcc1ec14280ae8d03d7b05d8001f7b639a0190651a082678efc7a39b700b19ede459f1b75cbcf84967f804b026102886240003d7b05f7307b05a37534c4efb3ef302d166017f0681356c642098812639,
  0xbd17ebd4157bdf777c6d69000dec066828d194efbcc645ec1701f7307b0545989e02f4bd5f07a43c676880c9a300002c568267400dec066828d1a0651917bdcc1e0ac4979415212906246772ed762400,
  0x199f47a8321003b13c000197bdef730782ba357e69c1c05464195887dc49021a83bd9c1bda800305bcc0bbd28cbd7597a5a800001c5a9169c002d806dec1663b730a01e0ae8d120efbcda01a17bc1780,
  0x2d80012353dcc1e0ae8dd9131c1428125e530d1719d2ea41ed054265ec0f664501081813c00dcc280782ba3406ded8e058482d9a030da36904f12000dec160197bdcc1ec14280ae8d6a3800698913c65,
  0x6342d68c00010026358d00050105986240013cb612353dcc1e0ae8dd9131c1428c799c20af376ef4d5af57c1e9140416615b00380db8484c753dcc1ec14280ae8d45e7d19f566715b7cacf4585002d99,
  0xbbef06b61635d228a9620034e35cd7000051e48285dad00350ba9a80031bba55b00048d4f730782ba37644c7050a04fdbb802d95b19deab798968da47c3567dddbb7482b719b13c000d0426f5a400198,
  0x11608240031e167736c81d0982a7b5ec0f84d64423000230901da001d00352def1e1677358822badeddbdec0fb53645bea2c346c80007c226c42200315040116d5b100005dec59588286f9fcbaeec,
  0x11c00a3463c7864c14481986a7d27d11c4de028b13c00a37730ac1e0a305123534c76413c642d9e508df26005066448000761d752def1e1c756214811ce7ddb8170357b56c096a023b3c0e0917c05023,
  0x7c04f0030511ded1c4721e1e67c817d84b60028d193051204f2d838115bed844ddbb647b5e51c44f0004fa3463672f3193052db80bd27dbd7567c0b60004fa3464c144811f647c9e508cb6000471368b,
  0x123766618d68d9903d7b05c1b055bb0e43a2d99c19b6d7d3800bdc12d8001200f5ee8d18e900558105c16192cf02d915fc0a06a7dd5b7f2d800a3463c7864c1448dcc4f09cb6dbb80d85bcdb67d0d356,
  0x19016c784f2d82908d801aa7d6083d4c6370393b13c00c15f27cc3ea4c0e0299160800dcc29c1448672cf709317c9f00bd80000360f5ba64748d1d310028d18f1ed5823215db08c00a3463a431e19305,
  0xb3c0e5f75243a32770b64d47866edc1f6ddcaae0cb6e2cbae3cbe14602083fd12562da3fc00d46c3600000150e7da173f52b3ce143fd1a49a284d5350017a3f4fd000053d4f1850b600048a377318f49,
  0xf5be7adea0986bc74526f0175ecff4484d7b47866c0a025933fc000143dc15ebc1b07c21c24c430d2912d36088195044800d334b44800014486fb73099bcdbb050a5eb1ae8d1967d199ea6eb06c1f08,
  0x44acf5f415071c64c4300c53541d0682e11540e2830ff0034e388e200005c1706c1f088220654135003156e53100005c1706c1f08709910c07dcab2dcbb2f8220654112003730a68d1986513f0512036,
  0x560003fe8d1986513f05123737a8270b3767ac6b9f7808dc4741ded7c831ccb6164b31cc13100002c568341c000168d1986513f05c1b07c2048dcc293fdf27cc3e1adea7de7d09f8011d82d49a08c9dc,
  0x68edd0d2dca2f6b66c7a4c400a346513f05120ff4c6de68d581a99b4e5f211f59e000a69cff001a3123730e03c105be6482a134084e5390028d19865c1448dcdf79f6dde02dc11d9b7d1f21e0270e1f6,
  0x13df70513be0066dcecf0397dd48158c97b76c0f1fc854e558000046b939000ffd5a8d1967d13df705066c1448dced341c7f76d317aa2f09c314b9fc4c4003ff56a34659f44f7dc14b4c7f122ace02de,
  0x4fc168ddcc65198ffd59f74c5580fade7d2dd09edc7b59b1e8ff00131dcc293ff56a34659f44f7dc144ef8019b05121ea7ac275611211ded1e99b02808609930c5580000263182000ffd5a8d1967d,
  0x5d843003519c5b9003519c1b70013e4fd426cdb5000e49e5b300179378de000e69bdb2000e439a6d6b800d38e338c0001705c1b07c220e8415a568007b6eb66800d3f1b3958c00012ac9580000166931,
  0xd84b200005b78ff13f05c1b07c2048a37567deddb719b4c47a21481b3eac76f6e05c825617b9f4340d41468d327093b0f8300b58c7b59a7d0436a06756c0d568e038ce16b9b2379364ea0f6d4b26ddb9,
  0xa34673fd9cbcf1e1a443c1448561ce20b6ebd176bd7677c1b200012046b45d80073dcee015800305dbaf42caf57c136000433fc4fc1448dcdf71276e2c9f0bd6f4bcd9c1c1f30a8356f8e00003d0f1a3,
  0x13f0512373b7843382ddb7131bcd3630dce41c170541309cb2711f20fc2d0f83b10c00381b210cff13f0530dce7d0130f82e41d07000433fc4fc1448a346919e90672f36c815126f4bd5f080c416c800,
  0x4ed7f0219b1e8816c800a3773dbb809f87a20536003057a6f5a377341f6ebd2f3670ef4c467025ea4cc2767507003057a68ddcc49381ceb3c170569019dea4cc270b1c26d03441c0000716a3ce0000ff,
  0x3c303fd3600004a90ff00315045b813c00a370513cff10de941f567dd3630e7d0513b6c8175ec0f6dc7f214694e443000e0b3c48a3773796ac8c8340d7526440a6dc0010cff13d07d593630e7d7dc14]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x5e4c731c00390e6951b800005d58237dc43074486f82108998dcc294ca8dc799b15c67b72dd4d9b204c145ec4f9f40f19468d5cff7eeb80c2dfa2ee2b8e1584cf86dc004ed7f021b20036e05e8b5ec4f,
  0x318c600005630175ec0f0bc3016482b5ea92d9ad350d73cdb84892131dc94fd3e735ce4f4bf75cbf00351985d7000e49e9ce000e49cdcd000056e5c0720c172400d466572000d466070000d46646e400,
  0x5d85b00048a3468209763180001443074486f82108998dcc294c844a375608df76dc7a2148176f6e05c821668b13e7d118144ecbf19867383527f2cf0299131a13490f36b423000c6345288acc600179,
  0x20ecfa6ea8b61cd739027600001617870cf738000161586124734001101d05c4f118bf2fc009f5f70513b08c43074486f821089984cb731128d76c79cac175604f198462fdb700068209db4f40016c59,
  0x8dbe0842266132dcc792fdb25fdd80555854cbf000796317b13c0f0c02faa5ce3f4d435cf36e122484c7725748015554e0854c0039ac082000436d98000008c43074486f82108998dcc294ca905f5c4,
  0x6dc692fddc54c170557f5f5c4b3c0b09dc25542faa574344f32fc000158c350d73cdb876214488e8405b5724f3000e696dd8000058721e405740002f119f455400046b554c00a34690513b10c1d1228b,
  0x1613868f26200a32da03cc0001613868f23c80010c1d31b6d1ab801605800043074c608d5873c6ae00582fc0010c1d1228ba353d6dcbf16058001f710c1d1228b08dbe08422663730a532a367d0513b,
  0x15743dccc85131000233ce0038131e000a69cf30000508e003480f879a034600002cf10c1d121be08422663730a5c205c23554270c1c4a2c1506f806229802a00002d75d01b3457eaa7800be8b55400,
  0x2ea80346d160000141716043074c608cf34ecc904c7962049e01a782213868cc272173cc003cd3b04c49e01a76201708c43074486f82108998dcd31802d109ebbabc3e82000014093bcd13361780000,
  0x8998dcc294ca8d3257603869708bf770301aa023cc00046b62fc0010c1d1205b2fc581600010c1d31823121be08422663730a532a3417160f31a4675da9067203d492e0541bb3db76a98809c0a7780f,
  0x5fd1606988000051628d18d9cb3e9006cf31c417058430744816cc608dbe08422663730a532622d709ed17f43e645b202600aa21a1b4f93fa3662000b3c0f02ea80346d620001601608c43074486f821,
  0x4a1216b60b35ccc4de0c83800390e69460c0020892c9682c003924c82000e001a5f53b054085f2000017f4581a6dc001628d18e9006c1710c1d318486f82108998dcc29672cf709889f780a2c30b5c0b,
  0x605b283a2b8be17878d08c0000141a3ea1b858d0b5c270b02b71a2f000058ae1c3e8d7331c96d5374ea118ac00438fc3e4fe49a2857d186b4d7332118953a8ac0039a588940039a57844005e8fc3f000,
  0x112300500e6ca8406a37119c683a2b0362f85e1e3402400380deecf038245f014050000158810c1d31817db7801228b1628d18e9006cf31c4150585b08dbe08422663730a444708460bdfd6dc0b8017c,
  0x3452885d8800058a3463a401b3cc7105c43074c6121be08422663730a588db780a2c24b5c270c1c6b45c2802cf090000158810c1d31817db7801228b1628d18e9006cf31c41616c236f82108998dcc29,
  0x436501c400014d735a1c1b40001458a3463a401610c1d1205b318236f82108998dcc294c81706cf31c4241a466cadaa80d9cb3d8886a0e3f86d8e2a8358240034e358d60000586a193f8a58e20e00005,
  0x5096e6ce2f0020b4e99c83a0c581376e2373513b8ac0027c928393f4fa2b83800392c98ac00015c8838ee83800d38ee3b80039acb8380039a5d670000151d484a491071464f38596759c004364e3cc00,
  0x8761c1807edce8dd4a7d09c26decd7e00fd6fa8b48c4248435661228bc9e7618c581694ee84846370bd1c7d0711187100380a2dbe0d4d7dec9e351c98453ba115c8ddb54dc9e0015d5953a1c4917253f,
  0x701b9504710010d9149e000245ec58058430744816cc608c6d73f80a2dbe0853213c305628d1980fb5c63a401c08998dcc29ae82f1e1fd1186a54d0e111ad3f5678ac71672254e899000051d87526899,
  0x7dd5304c580000508c43074486f82108998dcc294c844a34c616c5818c16a410e0917b5604f54dcf1e06a11b80a2c2f7f46d26528460718722031c24000053f628278712460c581b83513b8dcfa4ddb5,
  0x8721e28c7100024c7843074486f82108998dcc29a346816d76b3c83a945b00024c7a8d19c43074486f8214c93608f73194683bdaa03c273fc5b00024c7a8d19c43074486f8214c93618d9b6c8231c083,
  0x7e83e66c6708d5c680ef1955c0000f024ff64c275700016043074486f8210931ea346308998dcc297e83ea94674c93666db215c2316c9956027734ff3640f6805b001c6ac41a56000016171c49900005,
  0xa96cfc7a8d18d9b15c2319468380ef7f6113e213868cb8ac0001615874cb844006fab873dfd001cc0e9cf0000533167855690037b36598a942959c001602410c1d121be08422663730a6a5b3f1ea3463,
  0x4f0005013c300c00010d392779d676300c000005364da87a350001aaec1906d7d8c400651960da30002848be1131c90912110000503c0cd8cff7e920472148bc000145809043074486f82108998dcc29,
  0x88446f8214c9980a4230931e18c5719d9b4d9b2161faa943eb3c5b5700a5a68411a2b8721e1c4ad2ba115ecef8c1743e430aecff8c7808d5c65f50e895614dcc04f1d7500c208c00d466350000d4662,
  0x5ec151201d088177137309c6669f80a2dbe0d4077082faa57d02d1615ea566df920edc325dcb7424b7ee2b8ee4852e5349038ee3c540430034fd3979c6ce6390e5374db3726d0900001448a377310c1d,
  0x197b05f7b05807680685d9aa20c27a95e37e4357368b46f803e2218917e27cfc43a2816c0008c065ec17decc6205a01600008c065ec17dee8d195a010c7a2044300005a346508c06deda0d486f059f7,
  0x5f827e01f93fce0b7ee2b8e1484cd216c0010c1d088230197b05f7b058071228ddcc58c786716c6f7df2b054131fdc45f827e02052b82920ea516000045e42b80007458c7a8d19c5710c486fb7311023,
  0x10db04e500350414e0003505e90437000014c2d10db370db0034fd14dc00351d18db00351b18c20017a3d8c000005852133487f0000508f7b0599bb731ea346715c43074220197b05c48dcc15b75c4,
  0x10c1d08f7b058065ed8e01e8ddcf1e66c5719c5b7dc491bc70e01a03bea55f8680b0294381b77cff8152c67f3fd0742d0c7f328f6868fc3f92636cdc380e510c000150e300f8874fe498db370e0394f6,
  0x197b05690a346705c071237366edcb76de7e4270b1bc712a54545b0006e1bf1e160000170508f7b05806a35a0194c341cefbcef4bd5f0bdef8be613869271240008f7b0181d160431e8c66804300005,
  0x5800124160580008c065ec1716f7b0599bb70587dedd05690a346715c48dcede7a8270b1bc711eb454160007a2045b000431201d085be10c0008c065ec1710c4916c7a20443000431245808f7b059f7,
  0xbfc070185822c580022c63c7fd848b0002609cbf1fc001235801ea37081f124580004822c492fc2315c00c01ef7c4301240005b05154560742210d7607848000238b280080216f8430001d08c0010c16,
  0x742a30cc6328dc380e53bc000170a394000170938000017083700005b0b3280012307318001230630c000586017c6276c701af5879406deefedbb805ed7e06de8bfc578b0580a82c2fc57001e8d62fe,
  0x138003944c3d8330b0315db7410c4c000e081425085be3d800dec060a437131be3d84a130000058a3d8008b02a0b0296c4e08142139400121f138000328dc30c2210cc6000c3318c3000dc380e537000,
  0x3c0cd59db178854e507000051541dc1b07c2309c2b0b0982ad89050000505b05c1b07c2309c2b0b6f8260a9bcadc175ec0f03356ab05e21539410003182207aa36f82139400d637b1304e13000d984e,
  0x771db06c19179c40fc3963c31d91ea0bc631c9c1c69400000505b05c1b07c2309c2b0b0a826add0541d7b05dc616d04d5915771db06c19179c45f7580fc39b3c637a98f0c53c00315040117451500016,
  0x67f00c0740c0f41c1342d0cdb824c253913451696290c3fabf68000d46c762800d46725a40005ab7c15ee7b06bc02ff2b9e80655c000050593c01f05c1b07c2309c2b0b0a826add0541d7b05dc641115,
  0x7193cdeefe639401bc6c57072680db2b9e81af857ac3f4500001705c1b07c22ff67c1ac0301d017ec0f4143b04d0b4336e093094e44d145a58a430feafcdb0000541d7bc1706c1f08e00195f9e843aff,
  0x5d9075ec17718db455dc06c197117da2c39b3d8f0c42fd90db00016d89075ec17719145d88517904d5807deefe6395c680dba2cae0d06ba94db0000505b05c1b07c2309c2b0b414260aab741d7b05c5b,
  0xc2c274505b7432b767871a1f10f93c8cb80d628b11c070bdc2570000141636f05c1b07c2309c2b0b09d141fd7641d1517b645ec687c43e05c1b7a8631cb1a4f1e06041a50000041da4f0000591441362,
  0x28d1805c681d605da70031574da00000601cc55a400d586e01f1f570000580536f05c1b07c2309c2b0b09d14411405736e05e8b5ec34031324d84f2082f7d1400000505940170dbc1706c1f08c270a,
  0xa042d768000168d15706c1f08c270ac2c60571697477e89dd30e0347c1951aacfc7dd70037e89d9874c00015a7a34605a455c1b07c2309c2b0b09d056f9bfd4c280641c5f6cfc7cc52080f7c999115d1,
  0x9df1c0356bfaff0197b05f7b1bc5c7801bb5dda0fb823c1e43421e86d2b768000161685d2b7900001416181401bb5601ea54103436dd71706cc1706c1f08c270ac2c277c4360198f5ec17d91f419782,
  0xd5f1a2c5e1b36e500db00016caddb171400001601504c1706c1f08c270ac2cdb09d40d586e1bc6c01807bf9f15ef000d817bfd8f7687f06f857802d1c9ea36c00058055006cc14dbc1b07c2309c2b0b,
  0x844d357a3a8851e338003924d88400d38d334c003925584400630ce6e1f70012348a3a48c00659de02de00001618576174350ea8b80dfcdb866501d7768000141645104c1706c1f08c270ac2cdb0b029,
  0x8fd282280039ac234c000141636c874510476ab7c1706c1f08c270ac2c2718861ae1761745b76540787585701c01807dec665eea5c68340e28b80def63f800b7823c2d6791297818c020cea18d048df7,
  0x11a52d40005805c1706c1f08c270ac2d04450db1845d188875d9daadeb8bac2733b6e05da8a2d7b56c3403c0c4c88a13deb0bdcd0b55a14ea34381c40082778f0630e3385ae37a0f430b534cd735a17,
  0x141622b05c1b07c2309c2b0b0a02b0d03536d7b05c5b7675801df1a94623840003c0c664db000050588ac1706c1f08c270ac2c280ac7721c6f7c5ea179d9b789b76c17b757bb700f030b545c8233800,
  0xa02b411d9a4ad1431f11a426189e36fc1c4100000e9543000014163848ac1706c1f08c270ac2c280ac175ec0c36f53d580d140427b45e1cd9238ddb0b5057a9bf5695454a1282508410000098b38c00,
  0xbaf33031eccd353cd5ed82a09548e1000050588ac1706c1f08c270ac2c280add9431f143000014161886122b05c1b07c2309c2b0b0a02b765e3785ec070266fd0c00005058e122b05c1b07c2309c2b0b,
  0xc270ac2c280acce3850416dd97c7587bc6118b791985b000050588ac1706c1f08c270ac2c280af6e05d7b36c50061050982a41eb7410000580522b05c1b07c2309c2b0b0a0e14115bcc10c05da8cc57b,
  0x41104000e6b310400351b10f7000e6b6ce10000584e19494d8000d23dd7d34800d38d8338000161486d252280001416c1706c1f08c270ac2c8a0ac2816c5c175f11786c76c5b000050588ac1706c1f08,
  0x5bdc85c8f746266b20955a8d31c800014161e85b0742210c1e6f821a8c6f1745c771075ec1b05dc409c727e57617a041588a3fcd2360ce40515324241118a8fd785dd735214d384f75151890abd2556a,
  0x816164650c000058521e86c9d41000059156886001f1f1e8000580516c1d08843079be084441705d1c87a5d8c941ea31585e0917b1bc17455dc06dc409e047e4ff22901338d23610456557538e15e16d,
  0x708170c13ca2f801e800058e15b5782145b0742210c1e6f821a8c7717861158441a16f4110c2b4d32dd6a9d0ad001142b6662b400014912561445000058052145e184561c85b0742210c1e6f8214688d,
  0x1616c1d0884307976180551c9be0847721c6f5036e05e8b5ec3503c0c7f9fbae19809dcd22ad740cad000161c85b0742210c1e6f8211586117885566a31dc6f55c7a1a0ad410ce3fd390b00601d7b,
  0x2318c6b9442b4b32dd37450f4461192b400436bc464005e8f43d00001617894d745000392682dc004366b2b40016c1d08843079761c9be084ada8c812086edb817a2d7b031320344f56c2f6a08c5886e,
  0x4d8b640c8285e14aa4d72a8928a8c7268d32cd6a93c6c0034f2e0b3000161e86e1c9d9db85b0742210c1ea2dbe0d4735d8607edfe155cd05d7b030216603e09eb8388de03c4414ea34381c40082559de,
  0xf84faa6d7118d740e2a850c72691c1ea256713a1e8002cd6a93c7a000160147216c1d08843079be0847a5d8551806e1cc6c7649bdb817a2d7b0d40f030e27fab87ed984c8270f9cd13c462b48755ed7,
  0x48a4192d462eabd1e800046b32e000436482b4000742210c1e6f82105d365ed320189a000160146f21c771c85b0742210c1e6f82120485db8175da8b5ec60209ad0d40f032182a8a47fab87ed984c827,
  0xdb8175d86e7f28b5ec60209ad1cc270d61836eb87ed000fa33230d71e800014161b07216c1d08843079be1107721c6f1e89a76540742161a10485c9d4f10c29ca63e8fd854ad180c941ddc2e0245ed01,
  0x2176e05d7626e8b5ec602d83503ed77f8271cc000587a1c85b0742210c1e6f82111053a8d0e20485db8f45d86e7f28b18073460358a2b87ed007346e000160147216c1d08843079be0847a14ea320485,
  0x76540740684113c28ca0e028b0d49ba95c218030325dc814ff7e424360d08fd16541039046c000161cc6e21c5b268721bdd0500684f380b3c075f75526c000586e1bc871dc7a1c85b0742210c1e6f881,
  0x6f9761b0351ba8b78f6a0665e4b1cf67d8e1c8000585c1b8001585b1b00005d7b0336e74c380d01816c000585b0742210c1e1b0551597615800058051b07216c1d08843079be0847a1b87721c6f1cc9a,
  0x6f9b10c82d1cc771d04c00056df8ba000ef3944ccf8c60b05714ea31c851140731d077b789b6fc1b0717b77c0fb74b5b709d000351eacf01dcf26c0015b541e800121ea1dc00121f41cc003bcc60a42c,
  0x3bcc60a42c3d84c15dbf6c4321cc741dede0b4d377edd37adc6619e01cd3002ddb719e2d6cf01c0f6557b1081706c1370cde000570641c72de55f465b3f1f34c0012302274003bcc60b057130e5274ba,
  0x66019bf92cbfc72000ef318290b0f61305734c631d0de3e8d30004845cfa000565a4de000d30d4573bcc61b0290b0f6277011dede37807bf99ebfedc3892cb741977cd30001171ce2003532c89b37800,
  0xa2df936d986a9e3e017bdecde0f0d35f8f846d0e402283f1071950c2653013000120562649900056a9d0c00048014568690700048734d3000ef318290b0f627457cfb0134dbe5d86c0d43a1ba8b1c9e3,
  0x1231247800158487c91b003533bcc64509b1409b000ef319be0d43a451cfdaa5e46400159d34500031822078e56f867084de66072000161745d000ef318290b05713072088442681e6f9760d4211b875,
  0x4a45d4d84264944cc0745154653731ccd4e5520a825524d80001735550001233453800681e31a54d000190717d518003bcc6b3c0b67b6302145000487b144001951eacf4d800017144a4001231348c00,
  0x55000479234a60a82552538003bcc60a47246d1e48d291755bcc1455594654d4d55da8cc46619eebccf715395482a09549450005669d570005654d530005d05c1b5357d06556000ef318291c91b47923,
  0x19074689060004c3bcc60a4571c85d4645026c2c6ff534d9b10b51b479234a545552cfc7c7a1986710b58e12d1539df4210681d060011b479234a45d5594654d4d77d57db86619c18dc4425390841a07,
  0x3bcc60b0291305d1c89b0198e3797b1986705de106dbf4b03567d06cf84c000487bd060004c3bcc60a4571c85d0b11926dbf418db5ec1706d56786cf19f1f26c00130ef3182915c7217519d4c5046d06,
  0x6353607c745147307c001754d559bb4d0138017f51400012a14d8006f9bc07426cb185464003790807421095be09400120567cd0800045d84de0004c15c0601d7b1caa505c45d849b00056aa07200057,
  0xe200721c6731557000026840200002c569455000014175ec0f1ee8d4158661c307780cdb8601557d071d6d55a6c2dfd08306c1f08c270a4d8005e4c83200013057096a5b3c9b2c9327e91912b5315198,
  0x564a435e2631ced374e13b9c86d53e3a6ca37400d3b1b374dd00005bca3d3dd513b58a3b400014c9168756f91c249571e4826b5592721c5640021481048f15640004aae04800324831d5fa0dc2c661f9,
  0xd4dd7d89bd73ce1000051ee8d414601545c61c176197b0c02f03c0ce21de4ed36b3f1f550022081a0715b026d66a19a088460811014dbe0a4750d036a6eb9d588521dfebb1cdbbd033eef0bc61486e1e,
  0x3dc00392463b800014c85eeb90693b631023561c6e0d63b40016dd716c00015a7a345c740175ec0cdb9051805561f06c1f08c270ac2c5b6f9d10cf536fdf6070825f71fb3c5b0028d171d001ecf61c20,
  0xa371f186cf01d3b661cc4e2b8068fb402d65f4d93e0f784cbc8465a59110000053b8c96f88420aa355c5a8521519ca9a371f186cf01d3b661cc4e2b8068fb4017e5f4d93e0f784d6858e5a2100039247,
  0x4750084da61a8618815100005324791676ee0081db61c84cd647596544002a8966e1360000520c601fa8d84c69476031f8000149325a131aa1f8a46124c00014843b8c96faa355c8316b598521519ca9,
  0x3245925491850796f8bb2f1366e2115455461a8b207808736d35a13314f81a5e31a400014a92549185035476d884d0059053968872961c55000014a96e1363245925491851beb3c07660365468b5f430,
  0x471cc201fb2a000014671946884d1c7e5f80c09500005169ad85c5ca362019c6f87a1c480fc3fd7b03c93002a34ba34208840011d3028b1f800014913b8953248444059850933dc7e854691a400014a9,
  0x16a3208594b884288f4870812a4000147e3247516a134709222479209ad288f48708122400324831d5be7e8350dc2c7e1987e7882240719cc522400014a12a0f72107520c5a6b49325563c7e13b3c07,
  0x6d5b9701c83049200082204922a4ee2a400258fd6e36d2e4f492ca900005208796b4a23d21c20481002a34b8a92086a248963f53c831b83d0b992c89000051f8c9226a3164a924896832136e16016400,
  0x2a05922475168a9248f758c9328a1c21e1e25d206e1f92f11c83059000053245a20c759107e6f89247c963f4ee855b829cb992ca23d167b597e2568dc7c5cb3c07681cc66080071fa7f83d09e8c03d96,
  0xa371f172cf01e177313b288a3ae0923ec810000520c5a1d6152cd361e482205ad2261e21c675ae1ca3492187794ecfb3e5d61e4004365f2480001497280a384e1c1a8858a48900005910c96fa281fa49,
  0x206cf5f76ee01c4b582739d9b1861e3fcda1bc006faa56783539e8bb5b80204000150e14d59324796f95720c5a1d6152cd362061e8bc975ee2905c6f7121c4dca392c6f00005438531688321c675ae1c,
  0x55c6f2061419d6ba371f8445c186cf01d7d4edcc7fab84dcfb3e092284a892e4a2ac59000c9168831d52025095c7ecf01cda5f480779a606481000052ed0e14d59324796f957d648316875854b34d86f,
  0x516d870828d415be08422a8c7518169660377e855171cdc7cc80bacf0d8431104669ced05e92802d659c0e85e1c460a2278691645a00005910c96f8592cd0e14c7520c5a564ee854bd4d8f72ec79,
  0xe495883000051d16859a11885264716b85081000206f8210884311046278691647900005b3c17a345ca49a718169801d016d87081056f821089980d84309c5516a171a8d9b597e0bc1ba81de03c6f,
  0xa48274146061c821d2a37e88121d672917e4381b499de4440f65a0b4e99c258894fd424fa6720400015b944d6c9e0890008920d7d7781921c0020c873a8830010e06d267796620c873a889000e494c87,
  0x1d4531e400014fca34605a53b69cfbb3c1717292800c816d87081056f821089980d83710c2711046156161bc821d0792408f204fe27d7d5f8193e16777a1320d635a1669688700005a34553ec5c85817,
  0x6f9cf1a5ee6a82211843110211845e1661b234690007ba35056f98716c221184311021460591a400910594006914c75164000152d868f821c003205b61c20a35056f82108843110463f087460591e4fe,
  0x4eda0068e1415beb3dcf200767edaa155cd3205b0842210c4461c461648f240271a4fb68a925f57e064f859dde23483248005a16658e5a23400014074ecc8b3c7ba35051805517187681d0068fb570e1,
  0x6801a385056facf73c801d9fb6a8557347904c873205b0842210c4461c461648f240271a4fbd79a2a490e07100778811f88d20e0b2b13a6707e000a41f883885681f8001ec82a3460c7cdd171d057169,
  0x16c2210c271d97b03dde0641c5f4760007b20a8d1831f3745c7415c5a53b6801a384806a85b4142210c276facf73c767ec557375e04c7921c920707e7799603c760007b20a8d1831f3745c7415c5a53b,
  0x1bc69000053747ba345c74060571694ec1316d87081056f8210884309c5a1a9a006a921540f025de6401906de21d52d73461179033ee1b1e4003747ba345c74060571694eda00690520b1f202cf385aa,
  0x10c5b000053747ba345c74060571694eda00690515587ac45b168220806a10dbe1102166036ae479316cf65869876183f0f927128462152b6191d55f14d0e3f9261a4001e4dd1ee8d171d01815c31469,
  0xc42e7415c5a46fb3f1f1e443889ca1bc001d86961c2f1ee8d41432a2cdd1805c68019778310b9d0571691becf6fb63d6d91084790005c1bc276a861179391aa9988c751bc00005841bc0061c3116c27,
  0x1d8690bc326f85b03c0b651960d85b000761a5870bc7ba35050ca8b37460171a0065be7415c5a6927783116daa1bc61178094e4c51aacfa81950d85b000761a5870bc7ba35050ca8b37460171a0065de,
  0x557cc2210c44a104603ea81717b05c5ba9d581a5e38c46714c6f321003645921118164000150e876183f0fe462281bc000140f5ec6117a35876183e4a386c6900187a347b17060414dda49d057169,
  0x5f459000554ec0fa11cf8c0344c9f31642016400014557cc2210c44a104603ea80d02f0c05c5ec1305c5b1646419468209df0492d6aaa3734f8320fb21e13256193f124820f34e9112253f5093e99c59,
  0x22481000058f4890000590087000058f8840007e5494920481000e49a4810001650c7e00056120871e4001208a1d800014488506900016158591640003d7b05e8416c5c165be08033d4f646fde30641b,
  0x144884c89000561685a0004c15d08074c607976394757ec2226c256603e1b9fe34c27ae044a96cf500673fc5936824038691d90c49125194815f57ee00810010e055004b4793e0fc499662048421cb4,
  0xa320007c0013057096a5b3c9b4201d088e5319981101e5dab81b875519fe7ec2734c3e3208161c5b68a92168466300e3560002221a31b85f91c258da43815400698457c3e08959249239182348320400,
  0x68a92a30d64709625f808468b5f56b47500225649265c239183a48d9648a00056120ed20c0015aba2040013057096a5b3c9b07d082041d088e503cc66601e5dab81b875519fe7ec270f8ff7786703a92,
  0x590523c001285436c8a0009b130570941f5ec8a2c9327e9191285436c1f0001f5ec0f13057096a5b3c9b4208107422395463195313d981101e1b875119fe7ec2734c3e3fdde20cc8354676300e6e221,
  0x27ca04bca0000051221e280001200515a1c27c00120561b46d002edbac9600048bb8950001f05d7b03f6e26c4c15d327e88a6f88f2489318c66a8cff148940005679893000562409200315045d524000,
  0x2500007c175ef6e13057250450e0507f9beae1ba7eeac11c6e174950749224c9618c646a38156c52de05364d8c4386d280d46e0c728498400a776161576253c5c95c1725b9b325000158051221d28400,
  0x13c18174671101e1d4460bc307f85bc7da2169fb34d8cb3c0e320d55f546a32216e10e4010247097474d684489592499708e460be236590600007c9b13057250410f75e0f189649fe6f95b2541d6a096,
  0x10c1e6f8213941807c4c01da24e5a318c76368a1168a31d800120058605a0001d088430601f1302c0a4f615c0005861130000585e07c0006018000571309b07f6e05d7b03c944208107422268e510d53,
  0x30cdc3288d3bc2c0a4f61d8001d81807d080f43c513321040601d7ba94173788d0003c0f4412c992cc730104000601f1301d0889a10c1e6f82115ea501c76201392c9a31b80f0f8c94300e1d80007422,
  0x2e1be1635868c411c03454ddca2c17065c62500030cdc328270ac8e2341807c4c01b7bbf97bbfc177181a5f81b770701ac941605800048124940001807c4c3bc2c0a4f62380005860234000601f13076,
  0xc003e46c6820095bfaff0fc001d88d0601f130e02503f104061617b255e81a1f50fc00c54117509500094100181301f380c3370ca09d44cc8801051b104000604c07ce030cdc32827513320ac8e1d88d,
  0x44d50520975d56eb3480000056e497000058fc84001072008444d505209425897200005e90b25c004366c258000158a25000014c220000120565d06800010046ab0440012104104001d88d0601f0fc3d,
  0x54c1b1a101710273fc0f338d243107dec0e3518f6e1d811922594805fcd002c845f561250965d56e5ca7b200000149625800d46c5258005414825096250005e909250001200585884001072010a25084,
  0x79be084573943f0601f7eaa518c07688760001807c4c1d88d0fc1d0889a3944315c70079dc2020409dc67101c0fc000fc1d394761c08d45463d5c1807c4c10411085dc324246302210c1e15c9a0f43e,
  0x48cb88000005cbc7600016c345700016c301c0001d01004000e51d88d1c004010000742210c1e6f8210fce555c570604c2691577063011f902027201c60700400003a1c8000004a68040001d08843,
  0xfd9170adc0bedd70497000520c58f25000122e115c0023515d5c18131dc010c3370ca070572383f07c771042b09d1ac3b0fc43110c1330c5351d880cb494a2dc17d72a5ec7d03cb507000db81971894,
  0x1af5801b7bbf97b12c58bfce0c001c0001f131e82b81be017e12c002340430cdc3288e0fc1807c4c455dcd5c1c15c63b8358e140601f7b5ec1b5fb80250733804b25c1c0009711c970000430cdc3288e,
  0x10c1e06284a2c530c02f19ea9070000101d088430788620976060000601f0fc0430cdc3288e070571635868863010000700430cdc3288e4200601d7ba941737858000487ac57000040601f1308d07070,
  0x3783f000300bc77d9067199e7268000111e48d2926206198651e14f2649a3f4650010daf89a000487a4980034fb9c9700351ba094000056008e00005b906b00005b8c5800048b883f0017ee005b07422,
  0x30cdc3287ad90520ac277106b000300bf6419400011401a9e74b4631600002ecf0257b05c0816c7db7015b772a5fb800711e48cc3b7ae0cb1293703fcb4ca160801ac76b988e250971949aa102a7098f,
  0xc3370ca1d82c09c7a1f6971d80005ab71f40005b621e80030cdc32ad77785d1882a0986b1d800121ee1ac0005862188005ec1716c1c30cdc3286ba102a099c263f6107000160651ac2e0c9c11ac00,
  0x15c265006418c801a872001be6ff53e137220000158c51e800059d20fc0002ecf0257b0203f073805f81b1d81d0884307818325dea606e2342c09c4c7f81c0017b0701b1d81d0884307a8477a8b0c01c,
  0x6284325de1b88d0b0270c1fe3104ce0298268005f57ee0097000042087c23894000566ac8e00008026cf02c1cdec3f1c8ef31b63070000117b05c25b607a1c8b24c9916c813069af6eb531501e6f764,
  0x19c36b612c8c49a0000425d7b06c9b30cdc328a0a108f0a8262387d1a9dc28000010975ec1506c1716c300bc655006a2392d2348f208636fc8c2e8a00000416cc4b488f1986a7709b000760742210c1e,
  0x23b591b88d23d3ca10320bdbe2803988c6718eaf0481f1052f288a10480015848288a2000052086a8721a290a200056a80a0000975ec1b2685b26ca00742210c1e06284325be0c02f234590d48c43007,
  0xef318290b19732459280005f41b26c2f0c09a074c97788d1649b0001746c73378b24c8625149a000042517b05e2ca108f0a82623841db41a0a800c55b610400010945ec1716c9706c1526b80db6d6,
  0x24000200800004024085ec5b05c1c25012dedb204c2a26f80db48e1b88d23ca01644a1c8c6421960782f0c1587781b519561a1e2604d918cd30200005c254c8b26bdba12b531501e51457380fa1d04a,
  0x1c47100067a34617ef790dd980dc001202a15000015ad861020a800010300bd7b05c1c1ea92234621e0737948607000010300bc655006a7946e208f01cc6707000174623c00219c1200004218821f1e5,
  0xf5c10dc00120567c07100009a2c280c8e2b581a0dc000701c0001c0dc23070003197b05d160bc1c0881e0608c64dbe432d610836068375d8b807c37000040f06e23475150371c52a408a10dc0012056,
  0xd4dc1070000101c03c090483d0308e23d166dc37db4930dc00024c6a2c2b3e88e0002f0c2a90f4005ec174581c0dc1c000370742210c1ea2c370000405cc3370ca0dc8f09ad11e1e512c7107c1341828,
  0x608173bd7b238060700009c26a2c8e07828638e23819fcf84e00037608ef0d5b10dc008b042099c26c4350dc00010090481c03c0c0f48e0748f138c3370ca0983705c9224c783c29d1ac631004d1dd12,
  0x218821f0185d8a40a0327fe881d03c260a300056808a4000043181cdb9160678004ad6a5b6d0c86e804a307ca3000561dca3000bf1fc2b0c1bc7fe020d8770002fbd6d60604e000090481c8b0371399d,
  0xbef262d4b82e4ba138002eb51ca0ba00179007292e800d3efc2e400d3f272e000d46fd2d400017252d000016fa2b8000173b2b000016f92ac001233a2a400123242a000122f829c000101ce036e318a3,
  0x200a800048620960000497b20bcecf0736ebd321a284e61e2c0dd9d098122087c06064290980f04e0001cdb9160678004a961fc6e0480007380138a30751e48f38bdf23ce52929ca82a4ab2b0ae2d096,
  0x318c91b88d224175ec0fe23630a29eb61be1081a4c8a922400010081380a3248d1b8c616f7bb3d166ded1db5a4259072a022079986f8290d8722a40f32dde2241b18de22240015ab92a4003187345067,
  0x5ec9303c780fc6b14800010096df6d794712c9b02b8521480015aad2b8000245b31986a2cc9239160782b0c88d198712a0de2b000024081380a16c2f0c0890748f1947379466194000204edec0a4eecf,
  0x15b222d000041dd04000159ac2b800010c63246e23482b476d09dde6fc0f1c8290e998378211c4ac00065bcef40bc30bd41d06089224000204e02b7bb3c6514865000042b01d23cef30cdc3282614817,
  0xdec0a26d7b03c3f282d8518230fc007787608c2300008b3c4e028108b284098ef60810000081380adee5eb3c65dbb80a2916064892b01d23cef30f381d8713700f378ca1c8ae4c826188102d1b004000,
  0x69e8d1816941455171870c0350d1990d9f3ae42211843068444ec2abc0f4462ef27aec6a15b00acf0397d2310e1d628400918542a000c646c731949a114625ed14229be1d80005b7519400024100201c,
  0x748fdc873269e5248660fc000c03f01c090bc10020c61d822079be0d42a0d00e4c93b26cc92a41a2348110800011be0bc8c64c424c90c03c3d1305d19d76a482a0a8001582a0a8000148205d7b03f6e,
  0x18c571080012005854570001002116519340d455074c3370ca0987da2065b5c0a03c94154000100810882060bf1f45d18802420640f05715400042d6aef7b028623242316442000300bc100243f01c42,
  0x23cc3370ca09a88b45bd03878451a917c3f0001617c5f0000401c085fc1031842218820617632428028db68c975ec1306dbb2fd141885c0000401c10db6d61080e5185b3246e235e35341f26771330d9,
  0x455db1f6d12241f770400c944035c12446324801000482d8920004879091000487b489000010268b0782b0c876154000fc080737b0285214800007169fc0100004040080bc300ff6ee01a4154071701d,
  0x370ca098ef1f48f772d6a60402200f2603988c631c07a250003781d30cdc328260237b029b04c8b4154000076e0211604146e003f28f7b028ac148000103f0400802401b48781a85201c550748f3bc26,
  0x7cdee09c3c115eb1d5d36f880d4c28dcb83114000136da5ad61b832291be379321540001001e036e0fc1002116518520748f3bcc3370ca0987db45dc1e0711568825040220980d874418520001d1c4c3,
  0x804a40ac321405c10800010c61480700780db83f04008db4550385b325941b88d0a428b4459094456f827089321082388c2e5186718d81204802204200048158f222000120564c480000561204511400]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0xfa37108000044f05c086762c09e84029870409a4302203c8caa467108001b85d1fc3f000040203f0076ee005201c42074c3370ca09ad11e071379326f1bd0c8010000414801e036e0fcc6108862087c,
  0xdc071081d23cef0987d674e3db8170a00924c781a8891addc1005f5180d2458118c920dc00010010203701e2c6c4350d132634281088620976108000044f05c08676840281025c1b8b03f5fc2810a96,
  0x4008a11b1028970480710b6ee019d1144f06c3fa58821f0a4028003793211400048070dc0161c10b488e198420000400684028378b1870201cdb99d048821f018190a42603c04800010018b18704008,
  0x5ec0802d7d5f0150200000406dec2f430de0c03d6404c1743c6a889078080000402010005878b0370281d23cef0987d67582db807026d238c781a8282246b7704017dc10349118c9200400010370062c,
  0xdb412000041b8102342f33cc71685492caaac53a4ddb8830b38399c04800120567381000001378b26400d0000402c08024300bed60f44c17462535401a9e5150cd41ccf1c90c0a4de6640a0000102406,
  0x54cc95d98c1301f0dcbf06c68710d7351b8761223a03d0fdb51e101211c94900a000480161b0fc00120058643d00048159550dc00004040d4346440b0c00d0bd1b1186e23472b60101b4d1048a141d02,
  0xd132b60a940854284cf028001219a0280000404024c60c02f0200a5f57c1d8150797b6f8350d13254ca91b88d042d840854284cf020000040431808024300bc0b0280d46c22078466f8350d19166412,
  0xdedb769009db57f458c61b88db4692258a841c22079986f8294c8722a46d04cf90f41f1612d3f8758e00a000040242f56c0805da85ec0c0289354c6a044344c808000045ec0c3186e234100281e6f835,
  0x297d5f146055342a53202800010080737b6dc09db5160c02f028c924c117958c1301f2fe040cc6829922351b802800120560cc33000058661b3450187033001be08033d4dbf065e521b72044000101c,
  0x1b191b629e36ca911046068542593b3d1184918c0dcad2649f4e1371306631db58b8f70f4eb505719f03d000057003d0018c408d4285b831c370001e0a11b36c5004400004080737b024300bdb7459a4,
  0x80000404024c60c02f0201cdec0a05d7b03c6d045be0d4344c95346ca91b88d0f44400ad8a797c518544a0f1b5c233d118198372b50743cc73dc02000010108d1b80205d7b1b77b318300bc350d132,
  0x6e21a31c0a00001b5b7b31acf03876324220786e235beac4594c99008ca906d561a0533647534c0800001010c60c02f02402b3c075f57c1d8150881e5edbe0d4344c9532a46e234142042a1508333ca1,
  0x31d0703400010010bc02e02d6def6edb5a431830bcc0bbd00d66590bd6f62a4290a02d29dbe2ac1241cc95d84c07cbf0283306c6840472488533522d1c00a000481580a02800016d7632a95d0d435cd1,
  0x1ed15254241c012c1b0712709bff0abfb0bd589005c7706c530c77245c2f6fa020e412001870882014dbe086a32149006cbf0c1ff80836048000137be036edb46e23472b600f1b41006423630d46e121,
  0x8e00a000481586f03400010010bc02e02d6def6edb5a431830028760881e661be0a532644a9034c95d98c1301f2ff7151868b60d7350126e0634841402800120d80500005848048120000561c5e18460,
  0x500001082219763182836d7b0607c5181b5fb7b68c12176044cc7404800501e3784700480001002e002fdb9a431830db6d6dec080291606534aec354c84c174621c91b2a6d1a486d110677840d3e100,
  0x5aff17de80480015a27058001951e48d293814e37e10835520480030cdc3291417c70dc40a000040c02f31802dbb806900a20818bd6f4bcc124d0bf0506201d1400800005342fc35174626446b4203c,
  0x5d90a154de1ecf02c4e1a87adeca80440000802000040bc300081d23cef30ef5370ca098651f4861f00976f6ee02f4691bdbcc0adec125f8020006502780db9bd30cdc32806deefe5ee8806ed704b00,
  0x846e23598ac53c0a427021911cad803c6d06423aed8c1320319c75a48d3040a2350c76e0080036e319be0acfa6fc5d188195341600001010c600809a2c1e0a02b0c81146c651cce25ec3c1405d18813,
  0x56d003c22085910b19002e231d4635d81003c0012056040100009005e8d61c61178bf1dc300c443809ef0d810000013187137836645060b33e4b19f03c0000404e036edb4c6b5b7b0584546ca40881e,
  0x229065ec9d1d3012603c0b5a3716fe06eff4b0080000400411e036e31802db4080b8326f80f114a41c422085980a591b3e9988c75020000100104402020326f82ee036edb4c601807ded8e5eca35f81b,
  0x7706a04400074c3370ca0991b194450adbc04000004ef01c0f1004d6440f000040197bdec1d30cdc328263bc8fb5889194780ade57184b0680f00004008c60476ee0008218821f01829176378280ac32,
  0x3781610032645bc01d3204400042d6dec16000040201d30cdc328263bc7d23c1105c931e06a2246b265dc17d442452b3d43f04400004040201d30cdc328263bc7d23c0203c10100321359171acf51ad2,
  0xd80601dc54197b17c74056d8048a11e4120000101008074c3370ca0981102780db9bd1f0021c436418740e5c53793223cef1f41201d914bd271a4120000400408074c3370ca098ef00811dbb80db471,
  0x2080601c12048000088b708120000261c11000028b00800004004020201d3bcc3370ca098111f0091c76e3781210032645bc01d3200800010111f0020201d1c409db8dee008630cdc328263bdbd4c839,
  0x50000080801019218825d8280ec2b02780db8181f00601f7b6397b5f99f06f3e7fda405014000040440800809e036e4f4181f0ef099b4048451c5a47080ab3c19000040080809809db8ef104190607d,
  0x4c154ec0303b805f8030000360c03000020440803db10500601f7bb590ce00de0e5c22302c0d4671ce8b078100001403c0f000100580fe000f0000402002218821f009db8196c5760a0141158d29034,
  0x3bc2604840135b46440ab3c090000203c175ec0c041b113c1303c004c83804c000200403c17db8140748f0988924c7804000020020041403e846c4101144f46c216342970acf03803b597ce000f002cf,
  0x7705f4ac910fcf5028000200f008043bc4d70807b3c260747d23db4105467706a0280a000040200f008862087c060096c5760a3531443b01d8e67dc2cf8357fc09000040440803c0200409db93d0607c,
  0x2c00028bf5d84c05400020100080a0442c0a4350ed9fcf8e0418660500000807019c263cde01c0002802a10120000a009b104000020020100f0241d23cef0984d7087d01d8d02b6e05c931e06a1ac99,
  0xdc4090001003c0402406117530d0471c780db407000100200a0100904406ded8e5ec070b0350e81407a8be036d5f81b0546e2369602c4c19e03018000400903c110e835a609902d3088c5a2846327057,
  0x505805000b02be4005800010152dd4a054004366a054005314752e43050001200585c0b000020400801807635140a45f024070000a0400203c0104404024061144f7098db3c030f97cb438018f6d,
  0x9dfc0040001003b3c4a420185f38005f6d0397e438246301d088430784409581b419018f7107d405d86e7f80d320da35500289b8844fc294ec8a1264615f02d36050151f80521c162c404000e69b816,
  0x80104013004000040c004000057b00400004020284f0080000417004000400f0080a048110040801b531144f01c22085980a43e7080900c1f17ed05d8041d46e]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1.refute 10 10 1023 63 1406 71 0xf000006d480000000000000000000000000000a967480000195200000654800001952000000000000000000000000000000000000629254800000000000000c4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000019520000001900195396500000000000001b52000a967480000dbd2000ab6f4800000000000000000000000000e00e5f600000000040000004004000021400000000000000001f049400040005000f4714318f000000eb86a6a600000008040028004aad008840129200ead000100000b16d000000000000004c004082080258000000000010040f9dd61fae33db000000000100045cd76ff7a855f8fff20200000000fbfbfef9400000fff3df9ff5f9380002df9ff5b938000eb5601a8fe0000eb5601acfe00000300001c4a7000048029488094500018cce18c04610026b56948c30770000000008608418000000018e00418b600cc06ae5ef98b0000a0010000000000024040000030022021812000030e3e0eda62000030040000400000000800002cc000004c0c040280080004cdc0c16de788004c0080010080020000021ac00000850008500400c800bfebd6f17fac85ffffbfffffffcfffffffffffffff60953300000150846048c700012a _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1.cert (by decide +kernel) a hF hC
