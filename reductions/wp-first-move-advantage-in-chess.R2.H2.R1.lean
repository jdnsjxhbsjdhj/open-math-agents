import OMAReductions.R_wp_first_move_advantage_in_chess_R2
import Mathlib

/-!
# Exact clock thresholds for bounded Black safety

A certificate needs one integer per position and remaining horizon.
Labels 0 through 100 are lower bounds on the half-move clock. Label 101
excludes the position. At positive depth we test only the labelled clock.
The test includes checkmate even at 100. A White turn at 100 represents
Black claiming on the intended move. No history or dead-position test
enters the certificate.

The two opening classes may use independent certificates. Conversely,
`necessary` extracts certificates from any solution of the parent step.
Along a shortest failure line, a return to a raw position would contradict
monotonicity in clock and horizon. Equal boards force the newer en passant
field empty, so three occurrences in the sense of Article 9 would include
two equal raw positions. This also handles claims on an intended move.

Source: https://en.wikipedia.org/wiki/First-move_advantage_in_chess#Solving_chess
Rules: https://handbook.fide.com/chapter/E012023
The original formalization is by @chalu72. The horizon and the idea of
checking one clock threshold per position come from @ipt01titus (R2, R3).
The board weight here only detects irreversibility, so it does not need
the tight move bound of the sibling R2.H3.
-/

-- Credit: @winsid96

namespace OMA.R_wp_first_move_advantage_in_chess_R2_H2_R1

open OMA.S_wp_first_move_advantage_in_chess

/- A pawn is worth more than every possible promotion. Its weight
drops with each step toward the last rank. All other men weigh one. -/
theorem weight_update (w : Square → Option Piece → ℕ) (b : Board)
    (a : Square) (v : Option Piece) :
    (∑ s : Square, w s (Function.update b a v s)) + w a (b a) =
      (∑ s : Square, w s (b s)) + w a v := by
  have rest : ∑ s ∈ Finset.univ.erase a, w s (Function.update b a v s) =
      ∑ s ∈ Finset.univ.erase a, w s (b s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
  have ha : a ∈ (Finset.univ : Finset Square) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ (fun s => w s (Function.update b a v s)) ha,
    ← Finset.add_sum_erase _ (fun s => w s (b s)) ha,
    rest, Function.update_self]
  omega

theorem pawn_drop (p : Position) (m : Move) (h : PawnMove p m)
    (w : Square → Option Piece → ℕ)
    (spec : ∀ s c k, w s (some ⟨c,k⟩) =
      if k = .pawn then (if c = .white then 9 - s.2.val else 2 + s.2.val) else 1) :
    w m.dst (some (match m.promotion with
      | some k => ⟨p.turn,k⟩
      | none => ⟨p.turn,.pawn⟩)) < w m.src (some ⟨p.turn,.pawn⟩) := by
  have progress : rankOf m.dst = rankOf m.src + forward p.turn ∨
      rankOf m.dst = rankOf m.src + 2 * forward p.turn := by
    rcases h.1 with ha | hb | hc
    · exact .inl ha.2.1
    · exact .inr hb.2.2.1
    · exact .inl hc.1.2
  have hp := h.2
  split at hp
  · rcases hp with hp | hp | hp | hp <;> simp [hp, spec] <;> split <;> omega
  · rw [hp]
    cases ht : p.turn <;> simp [rankOf, ht, forward, spec] at progress ⊢ <;> omega

theorem castle_rook (p : Position) (m : Move) (hm : PseudoLegal p m)
    (hk : p.board m.src = some ⟨p.turn, .king⟩)
    (hs : m.src = (4, homeRank p.turn)) :
    (m.dst = (6, homeRank p.turn) → p.board (7, homeRank p.turn) = some ⟨p.turn,.rook⟩) ∧
    (m.dst = (2, homeRank p.turn) → p.board (0, homeRank p.turn) = some ⟨p.turn,.rook⟩) := by
  obtain ⟨pc, ha, _, _, mov⟩ := hm
  have eq := Option.some.inj (ha.symm.trans hk)
  subst pc
  simp only [if_neg (by decide : Kind.king ≠ Kind.pawn), Reaches] at mov
  rcases mov.2 with step | ⟨_, short | long⟩
  · have dist := step.2.1
    constructor <;> intro hd <;> rw [hs, hd] at dist <;> change 2 ≤ 1 at dist <;> omega
  · exact ⟨fun _ => short.2.2.2.2.1, fun hd => by
      have e := short.2.1.symm.trans hd
      exact absurd (congrArg Prod.fst e) (by decide : (6 : Fin 8) ≠ 2)⟩
  · exact ⟨fun hd => by
      have e := long.2.1.symm.trans hd
      exact absurd (congrArg Prod.fst e) (by decide : (2 : Fin 8) ≠ 6),
      fun _ => long.2.2.2.2.1⟩

/- Reversible moves cannot create an en passant field. Every clock
reset strictly decreases a function of the board alone. -/
set_option maxHeartbeats 800000 in
theorem board_descent :
    ∃ B : Board → ℕ, ∀ (g : Game) (m : Move), Legal g.pos m →
      B (g.next m).pos.board ≤ B g.pos.board ∧
      (B (g.next m).pos.board = B g.pos.board →
        g.clock ≤ (g.next m).clock ∧ (g.next m).pos.enPassant = none) := by
  let w : Square → Option Piece → ℕ := fun s x => match x with
    | none => 0
    | some pc => if pc.kind = .pawn then
        (if pc.color = .white then 9 - s.2.val else 2 + s.2.val) else 1
  let B : Board → ℕ := fun b => ∑ s, w s (b s)
  have change_one (b : Board) (s : Square) (v : Option Piece) :
      B (Function.update b s v) + w s (b s) = B b + w s v :=
    weight_update w b s v
  clear_value B
  have drop (b : Board) (s : Square) : B (Function.update b s none) + w s (b s) = B b :=
    change_one b s none
  have rook (b : Board) (a d : Square) (c : Color) (ha : b a = some ⟨c,.rook⟩) :
      B (Function.update (Function.update b a none) d (some ⟨c,.rook⟩)) ≤ B b := by
    have h := drop b a
    rw [ha] at h
    have t := change_one (Function.update b a none) d (some ⟨c,.rook⟩)
    change B _ + 1 = B b at h
    change B _ + _ = B _ + 1 at t
    omega
  refine ⟨B, ?_⟩
  rintro ⟨p, c, l⟩ m hm
  change Legal p m at hm
  obtain ⟨⟨col,k⟩, ha, hcol, hd, move⟩ := hm.1
  change col = p.turn at hcol
  subst col
  have ne : m.dst ≠ m.src := by
    intro e
    exact hd _ (e.symm ▸ ha) rfl
  let v : Option Piece := (p.board m.src).map fun pc =>
    match m.promotion with
    | some t => ⟨pc.color,t⟩
    | none => pc
  let b : Board := Function.update (Function.update p.board m.src none) m.dst v
  let b' : Board :=
    if p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b (m.dst.1, m.src.2) none
    else b
  have h₁ : B b + w m.dst (p.board m.dst) + w m.src (p.board m.src) =
      B p.board + w m.dst v := by
    have put := change_one (Function.update p.board m.src none) m.dst v
    rw [Function.update_of_ne ne] at put
    change B b + _ = B _ + _ at put
    have erase := drop p.board m.src
    omega
  have h₂ : B b' ≤ B b := by
    unfold b'
    split
    · exact Nat.le.intro (drop b _)
    · exact le_rfl
  have h₃ : B (play p m).board ≤ B b' := by
    change B (if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (6, homeRank p.turn) then
      Function.update (Function.update b' (7, homeRank p.turn) none) (5, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (2, homeRank p.turn) then
      Function.update (Function.update b' (0, homeRank p.turn) none) (3, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else b') ≤ B b'
    split
    · next h =>
      obtain ⟨king, src, dst⟩ := h
      apply rook
      have see := (castle_rook p m hm.1 king src).1 dst
      unfold b'
      rw [if_neg (fun e => by have h' := e.1; simp [king] at h')]
      simp [b, src, dst, Function.update, see]
    · split
      · next h =>
        obtain ⟨king, src, dst⟩ := h
        apply rook
        have see := (castle_rook p m hm.1 king src).2 dst
        unfold b'
        rw [if_neg (fun e => by have h' := e.1; simp [king] at h')]
        simp [b, src, dst, Function.update, see]
      · exact le_rfl
  have nonpawn : B (play p m).board ≤ B p.board ∧
      (B (play p m).board = B p.board →
        p.board m.src ≠ some ⟨p.turn,.pawn⟩ ∧ p.board m.dst = none) := by
    rw [ha] at h₁
    by_cases pawn : k = .pawn
    · subst k
      have hp : PawnMove p m := by simpa using move
      have decrease : w m.dst v < w m.src (some ⟨p.turn,.pawn⟩) := by
        unfold v
        rw [ha, Option.map_some]
        exact pawn_drop p m hp w (fun _ _ _ => rfl)
      constructor
      · omega
      · intro eq
        omega
    · simp only [if_neg pawn] at move
      have prom : m.promotion = none := move.1
      have same : w m.dst v = w m.src (some ⟨p.turn,k⟩) := by
        simp [v, ha, prom, w, pawn]
      refine ⟨by omega, fun eq => ⟨by simp [ha, pawn], ?_⟩⟩
      have zero : w m.dst (p.board m.dst) = 0 := by omega
      cases hd' : p.board m.dst with
      | none => rfl
      | some pc =>
        rw [hd'] at zero
        simp only [w] at zero
        split at zero
        · split at zero <;> omega
        · omega
  refine ⟨nonpawn.1, fun eq => ?_⟩
  obtain ⟨h, d⟩ := nonpawn.2 eq
  simp [Game.next, play, h, d]

/- W records Black safety. At clock 100 a White-to-move node can
stand for Black claiming before playing the intended move. A Black-to-move
node at the same clock must still pass the checkmate test. -/
theorem clock_mono (p : Position) (m : Move) {a b : ℕ} (h : a ≤ b) :
    (Game.next ⟨p,a,[]⟩ m).clock ≤ (Game.next ⟨p,b,[]⟩ m).clock := by
  simp only [Game.next]
  split <;> omega

theorem safety_mono (W : ℕ → Position → ℕ → Prop)
    (zero : ∀ p c, W 0 p c)
    (step : ∀ (n : ℕ) (p : Position) (c : ℕ), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock))
    (n j : ℕ) (p : Position) (a b : ℕ) (depth : n ≤ j) (le : a ≤ b) (win : W j p a) : W n p b := by
  induction n generalizing j p a b with
  | zero => exact zero p b
  | succ n ih =>
    obtain _ | j := j
    · omega
    obtain ⟨mate, cont⟩ := (step _ _ _).mp win
    refine (step _ _ _).mpr ⟨mate, fun small => ?_⟩
    have moves := cont (le.trans_lt small)
    by_cases ht : p.turn = .black <;> simp only [ht, ↓reduceIte] at moves ⊢
    · intro has
      obtain ⟨m, hm, next⟩ := moves has
      exact ⟨m, hm, ih j _ _ _ (Nat.le_of_succ_le_succ depth) (clock_mono p m le) next⟩
    · exact fun m hm => ih j _ _ _ (Nat.le_of_succ_le_succ depth) (clock_mono p m le) (moves m hm)

theorem dead_safe (W : ℕ → Position → ℕ → Prop)
    (zero : ∀ p c, W 0 p c)
    (step : ∀ (n : ℕ) (p : Position) (c : ℕ), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock))
    (n : ℕ) (p : Position) (c : ℕ) (dead : Dead p) : W n p c := by
  induction n generalizing p c with
  | zero => exact zero p c
  | succ n ih =>
    refine (step _ _ _).mpr ⟨fun mate => (dead ⟨_, .refl, mate⟩).elim, fun _ => ?_⟩
    have all (m : Move) (hm : Legal p m) : W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock := by
      apply ih
      rintro ⟨q, path, mate⟩
      exact dead ⟨q, path.head ⟨m,hm,rfl⟩, mate⟩
    split
    · rintro ⟨m,hm⟩
      exact ⟨m, hm, all m hm⟩
    · exact all

/- Positions are stored newest first. On a minimal losing line,
two equal boards force the newer position's en passant field to be
empty. Among three equivalent positions, the newest two would then
be literally equal. -/
theorem at_most_two (g : Game) (pair : (g.pos :: g.earlier).Pairwise
    (fun p q : Position =>
      p.board = q.board → p.enPassant = none ∧ p ≠ q)) (k : ℕ) (hk : 3 ≤ k) :
    ¬ Repeated k g := by
  rintro ⟨l, sub, len, same⟩
  have hl := pair.sublist sub
  obtain _ | ⟨p, _ | ⟨q, _ | ⟨r, tail⟩⟩⟩ := l <;> simp only [List.length_nil, List.length_cons] at len
  · omega
  · omega
  · omega
  have hp := same p (by simp)
  have hq := same q (by simp)
  have hr := same r (by simp)
  obtain ⟨pn, diff⟩ := (List.pairwise_cons.mp hl).1 q (by simp) (hp.1.symm.trans hq.1)
  have qn := ((List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 r
    (by simp) (hq.1.symm.trans hr.1)).1
  apply diff
  have board := hp.1.symm.trans hq.1
  have turn := hp.2.1.symm.trans hq.2.1
  have short := hp.2.2.1.symm.trans hq.2.2.1
  have long := hp.2.2.2.1.symm.trans hq.2.2.2.1
  cases p
  cases q
  simp only [Position.mk.injEq]
  exact ⟨board, turn, short, long, pn.trans qn.symm⟩

theorem extend_pair (B : Board → ℕ) (W : ℕ → Position → ℕ → Prop)
    (n : ℕ) (g : Game)
    (trail : ∀ q ∈ g.earlier, B g.pos.board ≤ B q.board ∧
      (B g.pos.board = B q.board → g.pos.enPassant = none ∧ W n q g.clock))
    (pair : g.earlier.Pairwise (fun p q : Position =>
      p.board = q.board → p.enPassant = none ∧ p ≠ q))
    (fail : ¬ W n g.pos g.clock) :
    (g.pos :: g.earlier).Pairwise (fun p q : Position =>
      p.board = q.board → p.enPassant = none ∧ p ≠ q) := by
  refine List.pairwise_cons.mpr ⟨?_, pair⟩
  intro q hq eq
  obtain ⟨empty, safe⟩ := (trail q hq).2 (congrArg B eq)
  exact ⟨empty, fun e => fail (e.symm ▸ safe)⟩

/- The induction is on the desired horizon, which may be shorter than
the one certified by S. Thus we can first obtain safety one ply earlier
at the current node, even when S itself is not downward closed. -/
theorem forget_history (W : ℕ → Position → ℕ → Prop)
    (zero : ∀ p c, W 0 p c)
    (step : ∀ (n : ℕ) (p : Position) (c : ℕ), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock))
    (B : Board → ℕ)
    (desc : ∀ (g : Game) (m : Move), Legal g.pos m →
      B (g.next m).pos.board ≤ B g.pos.board ∧
      (B (g.next m).pos.board = B g.pos.board →
        g.clock ≤ (g.next m).clock ∧ (g.next m).pos.enPassant = none))
    (S : ℕ → Game → Prop)
    (playable : ∀ (n : ℕ) (g : Game), S (n+1) g →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else ∀ m, Legal g.pos m → S n (g.next m))
)
    (n j : ℕ) (g : Game) (depth : n ≤ j) (region : S j g)
    (pair : g.earlier.Pairwise (fun p q : Position =>
      p.board = q.board → p.enPassant = none ∧ p ≠ q))
    (trail : ∀ q ∈ g.earlier, B g.pos.board ≤ B q.board ∧
      (B g.pos.board = B q.board → g.pos.enPassant = none ∧ W n q g.clock)) :
    W n g.pos g.clock := by
  induction n generalizing j g with
  | zero => exact zero _ _
  | succ n ih =>
    obtain _ | j := j
    · omega
    have shorter : W n g.pos g.clock := by
      apply ih (j+1) g (by omega) region pair
      intro q hq
      obtain ⟨le, eq⟩ := trail q hq
      exact ⟨le, fun h => ⟨(eq h).1, safety_mono W zero step n (n+1) q _ _
        (by omega) le_rfl (eq h).2⟩⟩
    by_contra fail
    have fresh := extend_pair B W _ g trail pair fail
    have child (m : Move) (hm : Legal g.pos m) :
        ∀ q ∈ (g.next m).earlier, B (g.next m).pos.board ≤ B q.board ∧
        (B (g.next m).pos.board = B q.board →
          (g.next m).pos.enPassant = none ∧ W n q (g.next m).clock) := by
      obtain ⟨down, keep⟩ := desc g m hm
      intro q hq
      rcases List.mem_cons.mp hq with rfl | old
      · exact ⟨down, fun h => ⟨(keep h).2,
          safety_mono W zero step n n _ _ _ le_rfl (keep h).1 shorter⟩⟩
      · obtain ⟨le, eq⟩ := trail q old
        refine ⟨down.trans le, fun h => ?_⟩
        obtain ⟨clock, empty⟩ := keep (by omega)
        exact ⟨empty, safety_mono W zero step n (n+1) q _ _ (by omega) clock (eq (by omega)).2⟩
    have go (m : Move) (hm : Legal g.pos m) (next : S j (g.next m)) :
        W n (g.next m).pos (g.next m).clock :=
      ih j _ (by omega) next fresh (child m hm)
    obtain ⟨mate, act⟩ := playable j g region
    apply fail
    refine (step _ _ _).mpr ⟨mate, fun small => ?_⟩
    have live (has : ∃ m, Legal g.pos m) : ∀ o, ¬ Ended g o := by
      rintro o (⟨mat, _⟩ | ⟨_, _, stale | dead | rep | clock⟩)
      · exact mat.2 has
      · exact stale.2 has
      · exact fail (dead_safe W zero step _ _ _ dead)
      · exact at_most_two g fresh 5 (by decide) rep
      · omega
    by_cases ht : g.pos.turn = .black
    · rw [if_pos ht]
      intro has
      have choices := act (live has)
      rw [if_pos ht] at choices
      rcases choices with (rep | large | ⟨m, hm, reason⟩) | ⟨m, hm, next⟩
      · exact (at_most_two g fresh 3 le_rfl rep).elim
      · omega
      · refine ⟨m, hm, ?_⟩
        change W n (g.next m).pos (g.next m).clock
        rcases reason with repeatNext | large
        · by_contra fails
          exact at_most_two _ (extend_pair B W n _ (child m hm) fresh fails) 3 le_rfl repeatNext
        · cases n with
          | zero => exact zero _ _
          | succ k =>
            have white : (g.next m).pos.turn ≠ .black := by
              change g.pos.turn.other ≠ .black
              rw [ht]
              decide
            exact (step _ _ _).mpr ⟨fun _ => white, fun h => (Nat.not_lt.mpr large h).elim⟩
      · exact ⟨m, hm, go m hm next⟩
    · rw [if_neg ht]
      intro m hm
      have all := act (live ⟨m,hm⟩)
      rw [if_neg ht] at all
      exact go m hm (all m hm)

theorem safety_exists : ∃ W : ℕ → Position → ℕ → Prop,
    (∀ p c, W 0 p c) ∧ (∀ (n : ℕ) (p : Position) (c : ℕ), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock)) := by
  let W : ℕ → Position → ℕ → Prop :=
    Nat.rec (motive := fun _ => Position → ℕ → Prop) (fun _ _ => True)
      (fun _ prev p c => (Checkmate p → p.turn ≠ .black) ∧
        (c < 100 → if p.turn = .black then
          (∃ m, Legal p m) → ∃ m, Legal p m ∧
            prev (play p m) (Game.next ⟨p,c,[]⟩ m).clock
        else ∀ m, Legal p m → prev (play p m) (Game.next ⟨p,c,[]⟩ m).clock))
  exact ⟨W, fun _ _ => trivial, fun _ _ _ => Iff.rfl⟩

/- Return to the original rules. White never has to play at 100,
since Black claims on the intended move in that case. -/
theorem initial_iff (W : ℕ → Position → ℕ → Prop)
    (zero : ∀ p c, W 0 p c)
    (step : ∀ (n : ℕ) (p : Position) (c : ℕ), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock)) :
    OMA.R_wp_first_move_advantage_in_chess_R2.H2 ↔ W 11801 initial.pos 0 := by
  constructor
  · rintro ⟨S, start, playS⟩
    obtain ⟨B, desc⟩ := board_descent
    exact forget_history W zero step B desc S playS 11801 11801 initial le_rfl start
      List.Pairwise.nil (by simp [initial])
  · intro start
    refine ⟨fun n g => W n g.pos g.clock ∧ (g.pos.turn ≠ .black → g.clock < 100),
      ⟨start, fun _ => by decide⟩, ?_⟩
    rintro n g ⟨safe, white⟩
    obtain ⟨mate, move⟩ := (step _ _ _).mp safe
    refine ⟨mate, fun live => ?_⟩
    by_cases ht : g.pos.turn = .black
    · rw [if_pos ht]
      by_cases big : 100 ≤ g.clock
      · exact Or.inl (Or.inr (Or.inl big))
      have has : ∃ m, Legal g.pos m := by
        by_contra none
        have noMate : ¬ Checkmate g.pos := fun h => mate h ht
        exact live .draw (Or.inr ⟨noMate, rfl,
          Or.inl ⟨fun h => noMate ⟨h,none⟩, none⟩⟩)
      have choices := move (by omega)
      rw [if_pos ht] at choices
      obtain ⟨m, hm, next⟩ := choices has
      by_cases claim : 100 ≤ (g.next m).clock
      · exact Or.inl (Or.inr (Or.inr ⟨m,hm,Or.inr claim⟩))
      · exact Or.inr ⟨m, hm, next, fun _ => by omega⟩
    · rw [if_neg ht]
      have all := move (white ht)
      rw [if_neg ht] at all
      refine fun m hm => ⟨all m hm, ?_⟩
      have black : (g.next m).pos.turn = .black := by
        change g.pos.turn.other = .black
        cases h : g.pos.turn
        · rfl
        · exact (ht h).elim
      exact fun h => (h black).elim

theorem threshold_exists (W : ℕ → Position → ℕ → Prop)
    (zero : ∀ p c, W 0 p c)
    (step : ∀ (n : ℕ) (p : Position) (c : ℕ), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock)) :
    ∃ T : ℕ → Position → ℕ,
    (∀ n p c, c ≤ 100 → (T n p ≤ c ↔ W n p c)) ∧
    (∀ n p, T n p ≤ 101) ∧
    ∀ (n : ℕ) (p : Position), n < 11800 → T (n+1) p ≤ 100 →
      (Checkmate p → p.turn ≠ .black) ∧
      (T (n+1) p < 100 →
        let afterMove := fun m : Move => (Game.next ⟨p,T (n+1) p,[]⟩ m).clock
        if p.turn = .black then
          (∃ m, Legal p m) → ∃ m, Legal p m ∧ T n (play p m) ≤ afterMove m
        else ∀ m, Legal p m → T n (play p m) ≤ afterMove m) := by
  classical
  have ex (n : ℕ) (p : Position) : ∃ c, 100 < c ∨ W n p c :=
    ⟨101, Or.inl (by decide)⟩
  let T : ℕ → Position → ℕ := fun n p => Nat.find (ex n p)
  have char (n p c) (hc : c ≤ 100) : T n p ≤ c ↔ W n p c := by
    constructor
    · intro le
      have found : 100 < T n p ∨ W n p (T n p) := Nat.find_spec (ex n p)
      exact safety_mono W zero step n n p _ c le_rfl le (found.resolve_left (by omega))
    · exact fun h => Nat.find_min' (ex n p) (Or.inr h)
  refine ⟨T, char, fun n p => Nat.find_min' (ex n p) (Or.inl (by decide)), ?_⟩
  intro n p _ le
  obtain ⟨mat,cont⟩ := (step _ _ _).mp ((char _ _ _ le).mp le_rfl)
  refine ⟨mat, fun small => ?_⟩
  have moves := cont small
  have cap (m : Move) : (Game.next ⟨p,T (n+1) p,[]⟩ m).clock ≤ 100 := by
    simp only [Game.next]
    split <;> omega
  dsimp only
  by_cases ht : p.turn = .black <;> simp only [ht, ↓reduceIte] at moves ⊢
  · intro has
    obtain ⟨m,hm,safe⟩ := moves has
    exact ⟨m, hm, (char _ _ _ (cap m)).mpr safe⟩
  · exact fun m hm => (char _ _ _ (cap m)).mpr (moves m hm)

theorem threshold_safe (W : ℕ → Position → ℕ → Prop)
    (zero : ∀ p c, W 0 p c)
    (step : ∀ (n : ℕ) (p : Position) (c : ℕ), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock))
    (T : ℕ → Position → ℕ)
    (cert : (∀ n p, T n p ≤ 101) ∧
    ∀ (n : ℕ) (p : Position), n < 11800 → T (n+1) p ≤ 100 →
      (Checkmate p → p.turn ≠ .black) ∧
      (T (n+1) p < 100 →
        let afterMove := fun m : Move => (Game.next ⟨p,T (n+1) p,[]⟩ m).clock
        if p.turn = .black then
          (∃ m, Legal p m) → ∃ m, Legal p m ∧ T n (play p m) ≤ afterMove m
        else ∀ m, Legal p m → T n (play p m) ≤ afterMove m))
    (n : ℕ) (p : Position) (c : ℕ) (depth : n ≤ 11800)
    (hc : c ≤ 100) (ok : T n p ≤ c) : W n p c := by
  induction n generalizing p c with
  | zero => exact zero p c
  | succ n ih =>
    obtain ⟨mate,cont⟩ := cert.2 n p depth (ok.trans hc)
    refine (step _ _ _).mpr ⟨mate, fun small => ?_⟩
    have moves := cont (ok.trans_lt small)
    have lift (m : Move) (h : T n (play p m) ≤ (Game.next ⟨p,T (n+1) p,[]⟩ m).clock) :
        W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock := by
      refine ih _ _ (by omega) ?_ (h.trans (clock_mono _ m ok))
      simp only [Game.next]
      split <;> omega
    dsimp only at moves
    by_cases ht : p.turn = .black <;> simp only [ht, ↓reduceIte] at moves ⊢
    · intro has
      obtain ⟨m,hm,h⟩ := moves has
      exact ⟨m,hm,lift m h⟩
    · exact fun m hm => lift m (moves m hm)

theorem blocked (a d : Square) (home : a.2 = 0) (far : 2 ≤ d.2.val)
    (line : RookLine a d ∨ BishopLine a d) : ¬ Clear initialBoard a d := by
  intro clear
  have block (i : Fin 8) (step : ℤ) (small : step.natAbs ≤ 1)
      (h : (i.val : ℤ) = fileOf a + step)
      (e : fileOf d = fileOf a + rankOf d * step) : False := by
    have occ := clear (i,1) (by
      refine ⟨step,1,1,rankOf d,small,by decide,by decide,by unfold rankOf; omega,?_,?_,e,?_⟩
      · simpa [fileOf] using h
      · simp [rankOf, home]
      · simp [rankOf, home])
    simp [initialBoard] at occ
  have zero : rankOf a = 0 := by simp [rankOf,home]
  have two : 2 ≤ rankOf d := by unfold rankOf; omega
  rcases line with ⟨_, h | h⟩ | ⟨_, diag⟩
  · exact block a.1 0 (by decide) (by simp [fileOf]) (by simp [h])
  · omega
  · unfold fileDist rankDist at diag
    by_cases f : fileOf a < fileOf d
    · refine block ⟨a.1.val+1, by unfold fileOf at f diag; omega⟩ 1 (by decide) ?_ ?_
      · simp [fileOf]
      · rw [Int.mul_one]
        omega
    · refine block ⟨a.1.val-1, by omega⟩ (-1) (by decide) ?_ ?_
      · unfold fileOf at *
        dsimp only
        omega
      · rw [Int.mul_neg, Int.mul_one]
        omega

theorem opening_type (m : Move) (legal : Legal initial.pos m) :
    (initialBoard m.src = some ⟨.white,.pawn⟩ ∧ (initial.next m).clock = 0) ∨
    (initialBoard m.src = some ⟨.white,.knight⟩ ∧ (initial.next m).clock = 1) := by
  obtain ⟨⟨col,k⟩, src, color, dst, move⟩ := legal.1
  change col = .white at color
  subst col
  change initialBoard m.src = some ⟨.white,k⟩ at src
  change ∀ q, initialBoard m.dst = some q → q.color ≠ .white at dst
  by_cases pawn : k = .pawn
  · subst k
    exact Or.inl ⟨src, by simp [Game.next, initial, src]⟩
  have home : m.src.2 = 0 := by
    by_contra h
    unfold initialBoard at src
    simp only [if_neg h] at src
    split at src
    · exact pawn (by simpa using src.symm)
    · split at src
      · cases src
      · split at src <;> cases src
  have far : 2 ≤ m.dst.2.val := by
    by_contra h
    have low : m.dst.2 = 0 ∨ m.dst.2 = 1 := by omega
    rcases low with e | e
    · exact dst ⟨.white,backRank m.dst.1⟩ (by simp [initialBoard,e]) rfl
    · exact dst ⟨.white,.pawn⟩ (by simp [initialBoard,e]) rfl
  simp only [if_neg pawn] at move
  rcases move.2 with reaches | ⟨_, short | long⟩
  · have block := blocked _ _ home far
    cases k with
    | pawn => exact (pawn rfl).elim
    | queen => exact (block reaches.1 reaches.2).elim
    | rook => exact (block (Or.inl reaches.1) reaches.2).elim
    | bishop => exact (block (Or.inr reaches.1) reaches.2).elim
    | king =>
      have h : rankDist m.src m.dst ≤ 1 := reaches.2.2
      simp only [rankDist, rankOf, home, Fin.val_zero] at h
      omega
    | knight =>
      have jump : KnightJump m.src m.dst := reaches
      have rank : m.dst.2 = 2 := by
        simp only [KnightJump, rankDist, rankOf, home, Fin.val_zero] at jump
        omega
      have empty : initialBoard m.dst = none := by simp [initialBoard,rank]
      exact Or.inr ⟨src, by simp [Game.next, initial, src, empty]⟩
  · rw [short.2.1] at far
    exact absurd far (by decide)
  · rw [long.2.1] at far
    exact absurd far (by decide)

/-- Safety after any legal pawn opening. -/
def H1 : Prop :=
  ∃ T : ℕ → Position → ℕ,
    (∀ m, Legal initial.pos m → initialBoard m.src = some ⟨.white,.pawn⟩ →
      T 11800 (play initial.pos m) = 0) ∧
    (∀ n p, T n p ≤ 101) ∧
    ∀ (n : ℕ) (p : Position), n < 11800 → T (n+1) p ≤ 100 →
      (Checkmate p → p.turn ≠ .black) ∧
      (T (n+1) p < 100 →
        let afterMove := fun m : Move => (Game.next ⟨p,T (n+1) p,[]⟩ m).clock
        if p.turn = .black then
          (∃ m, Legal p m) → ∃ m, Legal p m ∧ T n (play p m) ≤ afterMove m
        else ∀ m, Legal p m → T n (play p m) ≤ afterMove m)

/-- Safety after any legal knight opening. -/
def H2 : Prop :=
  ∃ T : ℕ → Position → ℕ,
    (∀ m, Legal initial.pos m → initialBoard m.src = some ⟨.white,.knight⟩ →
      T 11800 (play initial.pos m) ≤ 1) ∧
    (∀ n p, T n p ≤ 101) ∧
    ∀ (n : ℕ) (p : Position), n < 11800 → T (n+1) p ≤ 100 →
      (Checkmate p → p.turn ≠ .black) ∧
      (T (n+1) p < 100 →
        let afterMove := fun m : Move => (Game.next ⟨p,T (n+1) p,[]⟩ m).clock
        if p.turn = .black then
          (∃ m, Legal p m) → ∃ m, Legal p m ∧ T n (play p m) ≤ afterMove m
        else ∀ m, Legal p m → T n (play p m) ≤ afterMove m)

/- The same least-threshold table works for both opening classes
if Black has any strategy satisfying the parent objective. -/
theorem necessary (h : OMA.R_wp_first_move_advantage_in_chess_R2.H2) : H1 ∧ H2 := by
  obtain ⟨W, zero, step⟩ := safety_exists
  have start := (initial_iff W zero step).mp h
  obtain ⟨T, char, cert⟩ := threshold_exists W zero step
  have next := ((step 11800 initial.pos 0).mp start).2 (by decide)
  rw [if_neg (by decide : initial.pos.turn ≠ .black)] at next
  have bound (m : Move) (legal : Legal initial.pos m) :
      T 11800 (play initial.pos m) ≤ (initial.next m).clock := by
    apply (char _ _ _ (by
      rcases opening_type m legal with h | h <;> rw [h.2] <;> decide)).mpr
    exact next m legal
  refine ⟨⟨T, ?_, cert⟩, ⟨T, ?_, cert⟩⟩
  · intro m legal pawn
    have le := bound m legal
    rcases opening_type m legal with h | h
    · exact Nat.eq_zero_of_le_zero (le.trans h.2.le)
    · simp [pawn] at h
  · intro m legal knight
    have le := bound m legal
    rcases opening_type m legal with h | h
    · simp [knight] at h
    · exact le.trans h.2.le

theorem main : H1 → H2 → OMA.R_wp_first_move_advantage_in_chess_R2.H2 := by
  rintro ⟨P, pawns, goodP⟩ ⟨K, knights, goodK⟩
  obtain ⟨W, zero, step⟩ := safety_exists
  apply (initial_iff W zero step).mpr
  have white : initial.pos.turn ≠ .black := by decide
  refine (step 11800 initial.pos 0).mpr ⟨fun _ => white, fun _ => ?_⟩
  rw [if_neg white]
  intro m legal
  change W 11800 (play initial.pos m) (initial.next m).clock
  rcases opening_type m legal with ⟨pawn, clock⟩ | ⟨knight, clock⟩
  · rw [clock]
    exact threshold_safe W zero step P goodP _ _ _ le_rfl (by decide) (pawns m legal pawn).le
  · rw [clock]
    exact threshold_safe W zero step K goodK _ _ _ le_rfl (by decide) (knights m legal knight)

end OMA.R_wp_first_move_advantage_in_chess_R2_H2_R1
