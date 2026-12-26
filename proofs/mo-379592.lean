import OMAStatements.S_mo_379592

open OMA.S_mo_379592

namespace MeasureHelpers

private theorem extend {K : Type} {F : (K → Prop) → Prop} {S T : K → Prop}
    (h : IsFilter F) (cover : ∀ x, S x ∨ T x) (ht : ¬ F T) :
    IsFilter (FilterExt F S) := by
  refine ⟨⟨_, h.1, fun _ _ _ => True.intro⟩, ?_, ?_, ?_⟩
  · rintro ⟨A, ha, bad⟩
    exact ht (h.2.2.1 A T ha fun x hx =>
      (cover x).elim (fun hs => (bad x hx hs).elim) id)
  · rintro B C ⟨A, ha, hab⟩ hbc
    exact ⟨A, ha, fun x hx hs => hbc x (hab x hx hs)⟩
  · rintro B C ⟨A, ha, hab⟩ ⟨D, hd, hdc⟩
    exact ⟨_, h.2.2.2 A D ha hd, fun x hx hs =>
      ⟨hab x hx.1 hs, hdc x hx.2 hs⟩⟩

end MeasureHelpers

theorem OMA.solution : type_of% @OMA.S_mo_379592.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro K I U M ⟨⟨h, decideU⟩, cu, np⟩ ⟨topM, negM, meetM⟩ cm
    refine ⟨⟨⟨fun _ ha => ha.1, ⟨topM, h.1⟩, fun ha => h.2.1 ha.2,
      fun A B ha mb sub => ⟨mb, h.2.2.1 A B ha.2 sub⟩,
      fun A B ha hb => ⟨meetM A B ha.1 hb.1, h.2.2.2 A B ha.2 hb.2⟩⟩,
      ?_⟩, ?_, fun x hx => np x hx.2⟩
    · intro A ma
      exact (decideU A).imp (fun ha => ⟨ma, ha⟩) (fun hn => ⟨negM A ma, hn⟩)
    · intro f hf
      exact ⟨cm f fun i => (hf i).1, cu f fun i => (hf i).2⟩
  · rintro K I M U full ⟨⟨_, topU, botU, up, meet⟩, dec⟩ cu np
    exact ⟨⟨⟨topU, botU, fun A B ha => up A B ha (full B), meet⟩,
      fun A => dec A (full A)⟩, cu, np⟩
  · intro K F S T h cover disj ns nt
    refine ⟨MeasureHelpers.extend h cover nt,
      MeasureHelpers.extend h (fun x => (cover x).symm) ns,
      fun A ha => ⟨A, ha, fun _ hx _ => hx⟩,
      fun A ha => ⟨A, ha, fun _ hx _ => hx⟩,
      ⟨_, h.1, fun _ _ hs => hs⟩, ⟨_, h.1, fun _ _ ht => ht⟩, ?_⟩
    intro G g hs ht
    exact g.2.1 (g.2.2.1 _ _ (g.2.2.2 S T hs ht) disj)
  · rintro K U n c ⟨h, dec⟩ bound
    have large : U (fun x => c x < n) :=
      h.2.2.1 _ _ h.1 fun x _ => bound x
    clear bound
    induction n with
    | zero =>
      exact False.elim (h.2.1 (h.2.2.1 _ _ large fun x => Nat.not_lt_zero (c x)))
    | succ n ih =>
      rcases dec (fun x => c x = n) with yes | no
      · exact ⟨n, Nat.lt_succ_self n, yes⟩
      · have smaller : U (fun x => c x < n) :=
          h.2.2.1 _ _ (h.2.2.2 _ _ large no) fun _ hx =>
            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx.1) hx.2
        obtain ⟨k, hk, hu⟩ := ih smaller
        exact ⟨k, Nat.lt_succ_of_lt hk, hu⟩
  · intro P Q leP leQ rp rq
    constructor
    · rintro G ⟨⟨⟨p, q⟩, hg⟩, up, dir⟩
      refine ⟨⟨⟨p, q, hg⟩, ?_, ?_⟩, ⟨⟨q, p, hg⟩, ?_, ?_⟩⟩
      · rintro a b ⟨y, ha⟩ hab
        exact ⟨y, up (a, y) (b, y) ha ⟨hab, rq y⟩⟩
      · rintro a b ⟨y, ha⟩ ⟨z, hb⟩
        obtain ⟨r, hr, h₁, h₂⟩ := dir (a, y) (b, z) ha hb
        exact ⟨r.1, ⟨r.2, hr⟩, h₁.1, h₂.1⟩
      · rintro a b ⟨x, ha⟩ hab
        exact ⟨x, up (x, a) (x, b) ha ⟨rp x, hab⟩⟩
      · rintro a b ⟨x, ha⟩ ⟨z, hb⟩
        obtain ⟨r, hr, h₁, h₂⟩ := dir (x, a) (z, b) ha hb
        exact ⟨r.2, ⟨r.1, hr⟩, h₁.2, h₂.2⟩
    · rintro GP GQ ⟨⟨p, hp⟩, upP, dirP⟩ ⟨⟨q, hq⟩, upQ, dirQ⟩
      refine ⟨⟨⟨(p, q), hp, hq⟩, ?_, ?_⟩, ?_⟩
      · intro a b ha hab
        exact ⟨upP _ _ ha.1 hab.1, upQ _ _ ha.2 hab.2⟩
      · intro a b ha hb
        obtain ⟨x, hx, xa, xb⟩ := dirP _ _ ha.1 hb.1
        obtain ⟨y, hy, ya, yb⟩ := dirQ _ _ ha.2 hb.2
        exact ⟨(x, y), ⟨hx, hy⟩, ⟨xa, ya⟩, ⟨xb, yb⟩⟩
      · intro D
        constructor
        · rintro ⟨x, hx, hd⟩
          exact ⟨(x, q), ⟨hx, hq⟩, hd⟩
        · rintro ⟨a, ha, hd⟩
          exact ⟨a.1, ha.1, hd⟩
