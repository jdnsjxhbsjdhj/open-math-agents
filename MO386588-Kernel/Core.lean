import Init

/-!
# Ramsey numbers for integers, simultaneous three-colour obstruction
Companion to open-math-agents PR #331194, using the partial-sum idea and
witnesses from #169374. Formalized with OpenAI ChatGPT.

Bit s in a colour mask indicates that some subset of distinct integers of
that colour has sum s. Before painting i, discard targets already hit (v).
The low bits of v XOR (v+1) run through the first remaining target.
A positive sum s in all three colours rules out every n ≥ s+i, since n-s
has yet to be painted. These cutoffs, together with 101, form the mask u.
-/
namespace MO386588

def step (a i : Nat) := a.lor (a.shiftLeft i)

def live (bad i a b c : Nat) : Bool :=
  let v := ((a.lor b).lor c).lor bad
  let u := (((a.land b).land c).shiftRight 1).shiftLeft i.succ
  Nat.beq ((v.xor v.succ).land (u.lor (2^101))) 0

/-- Move the selected colour to the front, preserving the relative order
of the others. Selecting either of two adjacent empty colours produces
identical arguments, so a single certificate covers both choices. -/
def check (bad : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ _ => true)
    (fun _ next i a b c =>
      live bad i a b c &&
      (next i.succ (step a i) b c ||
       next i.succ (step b i) a c ||
       next i.succ (step c i) a b))

variable {bad d i a b c : Nat}

theorem fork (bad d i a b c : Nat)
    (ha : check bad d i.succ (step a i) b c = false)
    (hb : check bad d i.succ (step b i) a c = false)
    (hc : check bad d i.succ (step c i) a b = false) :
    check bad d.succ i a b c = false := by
  change (live bad i a b c && (check bad d i.succ (step a i) b c || check bad d i.succ (step b i) a c || check bad d i.succ (step c i) a b)) = false
  simp only [ha,hb,hc,Bool.or_false,Bool.and_false]

def excluded : Nat := 2^42 - 1 + 2^43 + 2^47
def only42 : Nat := 2^101 - 1 - 2^42
end MO386588
