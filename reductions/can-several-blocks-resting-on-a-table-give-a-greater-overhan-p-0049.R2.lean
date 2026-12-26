import OMAStatements.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination

/-!
# Converting several bases into one by clipping contact pressures
Credit: @0thomas

Consider a fixed ordered set of vertices in layers. Edges between
successive layers carry nonnegative forces f. Each vertex passes on
one more unit than it receives. The following test uses just these data.

Give each edge a signed rate a and each block a real number l. Send
t units from a specified block to the table by the flows f*a and by
nonnegative horizontal flows s directed from left to right. At the
table, require nonnegative rates. The cost is half the sum of f*|a-l|
over incidences with blocks, less the sum of the horizontal flows.

BeamDual.criterion proves that block centres and contact positions
realizing a prescribed centre d or further right exist precisely when
all these costs are at least t*d, including the tests with t = 0.
The proof of sufficiency uses a finite theorem of alternatives,
proved here by eliminating one variable at a time. First moments are
independent coordinates, so even single-point contacts are allowed.

Next remove the entire bottom row. Write w for each outgoing terminal
force in the remaining graph and M = 1 + sum w. Add a charge of
w*|a-t/M|/2 per terminal. The new tests with nonnegative terminal
rates are necessary by BeamDual.collapse. We can clip the points of
application from below at the left endpoint of the rightmost base,
since the rates in question are nonnegative. The signs in this
test never change the physical forces.

BeamDual.free_criterion also gives a geometric interpretation of the
nonnegative test in both directions. Normalize the supporting interval
to [-1/2,1/2]. The terminal pressures must be at most 1/2. For the
total moment, charge each pressure below -1/2 as though it were -1/2.
The proof tests each subset of the terminals at flow M. If all the
positive terminal loads have pressures within one unit of each other,
BeamDual.move_cap and BeamDual.pack_one immediately give a single base.

For fixed forces and centres, BeamDual.calm gives a common choice
of contact moments minimizing the cost at every clipping threshold.
First minimize the linear cost given by the dot product of terminal
moments with terminal centres. Between each pair of terminals, no
moment can pass from right to left along internal contacts because
this would lower the linear cost. By the capacitated flow theorem
proved here, a separating cut has all outgoing contacts at the right
limit of each overlap and incoming contacts at the left limit.
All the cuts can be encoded in one potential p agreeing with the
terminal pressures. For any threshold t, summing torque over the cut
p > t proves optimality of the positive part above t. Both steps can
therefore assume the existence of p for their input.

When the bottom row consists of just two blocks, H2 can also assume
that no assignment of forces or contact points at these centres
fits a single supporting interval. The competitor need not have any
particular price. To see this, write W for the active count, X for
the sum of the active centres, u for the right terminal load, z for
its first moment, and

  G(u,z) = u^2 + W z - (X+W)u.

Fitting both pressure centres in one unit interval is equivalent
to G <= 0. Suppose G > 0 initially but a different reaction fits.
Interpolate linearly in all forces and moments. The quadratic chord
identity in BeamDual.chord gives a fitting reaction at (a,b) with
(u-a)^2 <= G(u,z). With M=W+1 the cost relative to the original
one-sided price is at most 1/(4 M^2), by completing the square in
BeamDual.quarter. A harmonic step recovers more than this loss,
proving BeamDual.rebalance.

In the obstructed case BeamDual.motion gives just one field of
affine velocities witnessing impossibility for every interval.
Minimize G, calling the new right load v. The supporting line
inequality at this minimum gives

  W z - (X+W-2v)u > v^2

for every feasible reaction (u,z). By linear separation there are
affine functions b_i + a_i p, nonincreasing upwards at every overlap,
at most W p - (X+W-2v) on the right terminal and at most zero on
the left. Their sum at the active centres is greater than v^2.
Conversely BeamDual.pitch_bound and the square (u-v)^2 then give
G(u,z)>0 for any assignment. In particular no terminal reaction
can fit one unit interval even when all other reactions can change.

The two remaining problems are stated geometrically. Write k for
the number of active vertices. A zero
level marks an unused label. The predicate ok tests a one-sided
upper assembly with k+2 labels, including an intended root and a
spare. The target threshold h is the supremum of single-base centres
plus a fixed positive allowance g. By BeamDual.roster4 any uniform
gain on extending a single-base stack gives a lower bound on the
growth of h.

BeamDual.deeper gives a harmonic gain of 1/(2(n+1)) on adding a new
base. BeamDual.brick shows that a support of 14 blocks can give
50/(3(n+14)) when n >= 198. The six successive row widths are
1,2,2,3,3,3. We found this support using numerical optimization
and then rational linear programming. The proof checks its contacts
exactly using affine displacements. The initial test load is 1977/10.
Additional weight passes at zero along the rightmost blocks.

To prove balance, BeamDual.placement tests affine displacements on
the blocks that increase weakly upwards at every overlap. The total
displacement at the centres has to be nonnegative after fixing the
bottom block. This suffices by finite separation on the endpoints.

A different set of supports gives a useful bound for all increments.
Let m >= n > 0 and suppose n >= 47 or m >= 65. BeamDual.shelf_all
proves

  h(m) - h(n) >= (m-n-3/2)/(m-1).

The idea of using short supports repeatedly comes from the work on
R1.H3, PR 371152 by @0thomas, with thresholds 247 and 495. Here all
the supports and verifications for this argument are new. In
particular, by BeamDual.wing, we can occupy some of the space beside
the original base and allow it to split its support reaction.

BeamDual.four_wing adds two new levels of widths one and two, and
a fourth block beside the original base. The gain for n >= 6 is

  (5/2 + (n-1)(n+4)/(2n(4n+1)))/(n+4).

For n >= 15 it suffices already for the stated bound when m=n+4.
Normalize the old base pressure to zero, its left endpoint to -t.
Write c=(n-1)/(2n(4n+1)) and z=1/2-(n-1)c. If t <= z, use a pair of
blocks touching at -1/2-(n+1)c and place the fourth at -1/2-z. The
old base puts all its load on the right. Otherwise let the pair
touch at -x for x=min(t,1/2-1/(2n)). Put the fourth block at -1-x.
The old base diverts one unit onto the left block at -x. The
remaining n-1 units press at x/(n-1) on the right block.

The fixed supports BeamDual.shelf5, shelf7, shelf9, shelf11 and
shelf12 have moment gains of 321/80, 481/80, 385/48, 161/16 and 12.
We found these with the same method as the 14-block support.
The first four, optionally followed by a single extension, cover
all increments between 5 and 12 at initial size at least 47.
The last support permits induction. Starting below 47 we can
use the construction for one, four or eleven blocks, as needed.

One consequence of this improvement concerns disconnected parts.
Consider any set S of active blocks containing the target and
closed under all positive contacts in both directions. If S has
just one terminal, BeamDual.island_pack makes it a single-base
stack by itself. Using the extension bound, BeamDual.island_root
shows that this can only happen in a one-sided obstruction with
k+2 <= 64, |S| <= 46 and at least two active blocks outside S.
BeamDual.island_price gives the corresponding test at higher cuts.

Moreover, when k+2 >= 65 the strict price conditions imply that at
most eleven active blocks can be outside S (BeamDual.most_labels).

A tighter extension is useful when removing the first pair.
BeamDual.three_boost extends any single-base n-stack by three blocks,
gaining (2-2/n)/(n+3) for n >= 8. Normalize the old base to [0,1]
and write t for its pressure. At most two blocks rest on the base.
For t <= 1/2 put a block beside the base at t-1, support the two
on one new base and finish with one harmonic step. Otherwise,
if just one block rests on the base, remove the base and use
the four-block construction. With two such blocks t <= 1-1/n.
When t >= 3/4-3/(4n), put two touching supports with seam at
t-3/4+3/(4n), divert one unit of the load to the left at this
point, and use one more block to support the pair.

For intermediate t, remove the base and put a pair of blocks
touching at a seam c. Let l be the left upper pressure and take
c = min(l,(t-1/2)/2). Send one unit left at c if l<(t-1/2)/2,
and half a unit otherwise. Let s be that amount. This works
because the left upper block has at least 1/2 of moment
about its right endpoint. The lower pressures
  c+(nt-(n-1)c)/(n-s) and c-1/(2(1+s))
fit a common base. Finish with one more harmonic step.

We next remove a row of r supports from the upper assembly.
Write n-1 for the number strictly above that row. With clipping
threshold -1/2, delete every terminal except the rightmost one.
The sum A of the remaining n centres satisfies
  A <= n/2 and A-r/2 <= (n+r)P.
In fact the incoming moment on each deleted block is bounded
by its charged moment plus 1/2, with just one possible exception
where we can use 1 instead. Only one terminal can straddle the
threshold with its centre strictly to the left.

For m >= 382 and k >= 5 with n=m-k positive, BeamDual.long_boost gives
  (m-1)(h(m)-h(n)) >= k-1+1/25.
Use the five-block truss for k=5,6, the seven-block truss for k=7,
and the eight-block truss for k=8,9. For k>=10 finish with the
ten-block truss. Thus if r >= 4 and n+r+1 >= 382, we have
  A + n/(25(n+r)) <= n (x u - h n).

We obtain a stronger bound with four additional blocks from the
positions in the next row. BeamDual.four_boost proves a gain of
  (3-2/n)/(n+4) for all n >= 6.
Normalize the old base to [0,1] with pressure t. For t >= 1/2
apply the second four-block construction above. Suppose t <= 1/2.
If all blocks immediately above the base have centres at least t,
put a column of two at t-1 alongside these two rows, then put a
base under both and take one harmonic step. Otherwise a block
immediately above the base has centre less than t. Divert 1/2
of its reaction to p=t-1/2 and adjust the rest to preserve torque.
The half unit of moment about its right endpoint ensures this is
possible. Add a block centred at t-1 to receive the diverted force,
two supports at t-1/4 and t-5/4, and one base centred at t-1/2.
The two supports have pressures exactly t and t-1, and the total
moment of the added blocks about t is -3.

A quadratic estimate works for every width r >= 2. In the
notation of row_loss write Q for the pressure of the rightmost
support, u for its load, and b for the right endpoint of the
next support to its left. Put s=n-u, t=A/n, k=Q-t, g=b+1-Q
and e=r+(n+r)(P-t). The s units pass at or to the left of b,
so nk >= s(1-g). The cap Q <= 1/2 lets us bound each clipped
moment from below by its weight times Q-1. Thus
  e >= (n+r)k + 1/2 - s.
If we use the actual first moment on the second support and
note that all remaining supports end at or before Q-1, we get
  e >= rk+g.
Put d=e-rk. Then (1+s)d >= 1/2. If e<1 then rs<=n, and
  ne >= rs+(n-rs)d >= rs+(n-rs)/(2(1+s)).
In all cases e>=0 and
  (ne+3r/2)^2 >= 2r(n+r).
See BeamDual.sharp_loss and BeamDual.fine_row.

Compare with the gains from three_boost, four_boost and shelf5.
For r=2 and n>=8 the square estimate gives
  2-e <= (n+2)(2-2/n)/(n+3).
For r=3 and n>=9 it gives
  3-e <= (n+3)(3-2/n)/(n+4).
For r=4 and n>=47 we use ne>=5 and
  4-e <= (n+4)(321/80)/(n+5).
In each case this proves A <= n (x u - h n).

Together with the larger-size estimates this proves that any
one-sided obstruction with k active blocks needs second row
pressures of span strictly greater than one whenever
  k >= 380, or r=2 and k >= 9, or r=3 and k >= 11,
  or r=4 and k >= 50.
This condition in H1 and H2 applies to every rebalancing on
the same centres. Indeed a unit span would allow a replacement
root no further right than the rightmost old support, giving
n (x u - h n) < A by BeamDual.higher_mean, a contradiction.

For the wide-row step H1 we can also require that at most one
terminal has weight exactly one. Two such blocks carry no other
loads and can be restacked as a detached column far to the left.
Its price contribution is -1, no greater than the original
contribution. BeamDual.aside proves that this preserves the target
and active count while decreasing the number of terminals.

At a terminal of weight w, the reach in the relaxed problem is at
most 2 - 1/(2w) - (w+1/2)/(k+1). BeamDual.close_low_now beats this
with one base, two supports and a crosspiece carrying a column.
BeamDual.balance_load clips w to the realizable range for this
construction. The case k = 2 allows a column of height zero.

A second way to make progress is to cut at any layer up to
the target. Retain any union S of connected components above
the cut containing the target, with connectivity determined by
positive forces. Choose k between the cardinality of S and the
original active count. Include k minus the cardinality of S more
labels as isolated terminals placed far to the left. With M = k+1,
BeamDual.mask and BeamDual.remount prove that the following price
must strictly exceed x u - h (k+2) when either the size or the
target height decreases.

  b + (1/2 + sum of w*(q-b) positive parts on the cut in S) / M

Here q denotes the centre of pressure and b may be any number such
that every q on the cut in S is at most b+1. In particular consider
the entire assembly above any higher cut, keeping all labels active.
This gives a strict bound with the same denominator at every height.

There is also a constructive test with any budget n >= k+1, even
outside the range of the original labels. Use a new base on [b,b+1]. Raise every
old pressure point below b to b, and add n-k-1 units of load at b.
The price condition at b suffices for this new base. Now proceed up
the stack, carrying e extra units at y. At level j retain the old
blocks to the right of a subset A. Replace A with one block ending
at d and carry e+#A-1 extra units at a new threshold t. The condition
go in each hypothesis tests separation, inclusion of contacts, force
and moment balance for this block. Only the first moments at changed
contacts need updating, by taking a maximum. An arbitrary sequence of
successful steps all the way to exhaustion gives a genuine balanced
stack with a single base by BeamDual.walk. It retains or improves all
the original centres simultaneously, measured from the new table end.
The growth bounds allow the use of fewer than N labels.

BeamDual.bottleneck shows that otherwise there must be a path ending
at a row with a positive reserve but no possible next step. In fact
there must be a block strictly to the right of the threshold. The
first such left endpoint a has less than half a unit of spare moment
about a in the group that has to go to its left. This uses a local
intermediate value argument in BeamDual.window.

Both hypotheses give the strict cut barriers and rule
out every complete affordable path. It suffices to attain the threshold
with one base at any size, or find another one-sided assembly with
smaller triple (active count, target height, terminal width) in
lexicographic order. The target,
order and force magnitudes can change. Keeping them fixed can fail
even with five blocks.

We include several further tools for the two open steps.
BeamDual.single_gap treats a stall with just one block beyond the
threshold and a target still higher. Suppose the earlier steps have
used C blocks whose new centres sum to B. The initial total mass M
(including reserve) has moment at most M P - 1/2. If the left
endpoint of that one block is a and the cut above it has the strict
price barrier at Z using denominator D, then

  B < C P + (M-C-D)(P-a) - D(Z-P).

In particular B < C a under the original one-sided price condition
with D=M and Z=P.

An affordable full restart at a strict cut of an
obstruction of size k+2 >= 312 must keep at least k-9 of the k active
labels. Indeed, dropping ten labels yields a comparison with lower
bound 717/(64(k+2)) on the gain of h. The price test requires a gain
smaller than this by BeamDual.credit_limit.

BeamDual.refoot replaces all levels under a closed cut by two new
supports touching at a chosen seam a, plus isolated terminals as
needed. The old assembly above stays fixed. The admissible forces to
the right support range independently over intervals. With U,V the
new right and left loads, A,B their moments about a measured outward,
and c=1-A/U, the new one-sided price is at most Z exactly when

  M(a-Z)+A+1/2 <= min ((M-U)c, (M-U-V)c+B).

-/

namespace OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R2

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

/-- Wide bottom row of a one-sided upper assembly. The threshold h adds the
same strict margin g to each supremum of single-base centres.
The upper row pressure condition tests all equilibria on the same centres.
It suffices to exhibit a one-sided example of strictly smaller rank r. -/
def H1 : Prop :=
  ∀ (N:ℕ) (g:ℝ),0<g→
  let h:=fun n=>sSup {y:ℝ|∃ (S:Stack n) (i:Fin n),IsBalanced S∧HasSingleBase S∧y=S.x i}+g
  let V:=Fin N
  let o:Option V:=none
  let c:=fun j (L:V→ℕ)=> #{i|L i=j}
  let r:=fun L u=> ((N-c 0 L)*(N+1)+L u)*(N+1)+c 1 L
  let w:=fun (L:V→ℕ) (f m:V→Option V→ℝ) (x:V→ℝ)=>
    (∀i j,0≤f i j∧(f i j≠0→
      L i=supportLayer L j+1∧(j=o∨0<supportLayer L j)))∧
    (∀i,∑ j,f i j=(if L i=0 then 0 else 1)+∑ k,f k i)∧
    (∀i j,|f i j*x i-m i j|≤f i j/2)∧
    (∀i k:V,|m k i-f k i*x i|≤f k i/2)∧
    (∀i,(∑j,(f i j*x i-m i j))+(∑ k,(m k i-f k i*x i))=0)
  let ok:=fun L f m x u=>
    2≤c 0 L∧0<L u∧w L f m x∧
    (∀i j,i≠j→0<L i→L i=L j→1≤|x i-x j|)∧
    (∀i,m i o≤f i o/2)∧
    (∑ i,max (m i o) (-(f i o/2)))≤(1+∑ i,f i o)*(x u-h (N-c 0 L+2))
  ∀ L f m x u,ok L f m x u→3≤c 1 L→1<L u→
  (∀i j,f i o=1→f j o=1→i=j)→
  (∃ p:V→ℝ,(∀i,f i o*p i=m i o)∧∀ i j:V,p j<p i→
    m i j=min (f i j*x i) (f i j*x j)+f i j/2∧
    m j i=max (f j i*x j) (f j i*x i)-f j i/2)→
  (380≤N-c 0 L∨c 1 L=3∧11≤N-c 0 L∨c 1 L=4∧50≤N-c 0 L→
    ∀ a b z,w L a b x→∃ i,L i=2∧(∑j,a i j)/2< |(∑j,b i j)-(∑j,a i j)*z|)→
  let go:=fun (k e:ℕ) (y:ℝ) (v:ℕ) (t:ℝ) (A:Finset V) (d:ℝ)=>
    (∀i∈A,L i=k)∧
    (∀i,L i=k→i∉A→d≤x i-1/2∧y≤x i-1/2∧t≤x i-1/2)∧
    (∀i∈A,x i+1/2≤d∧y≤d∧t≤d∧
      ((d≤y+1∧d≤t+1)∨d=x i+1/2))∧
    (0<e→y≤d∧d≤y+1)∧(0<v→t≤d∧d≤t+1)∧
    e+A.card=1+v∧
    e*y+(∑ i∈A,((∑j,max (m i j) (f i j*y))-
      (∑j,max (m j i) (f j i*t))))=d-1/2+v*t
  (∀ r (S:Finset V) k (b:ℝ),0<r→(1<r∨k<N-c 0 L)→u∈S→S.card≤k→k≤N-c 0 L→
    (∀i∈S,r≤L i)→
    (∀i j,r≤L j→f i j≠0→(i∈S↔j∈S))→
    (∀i∈S,L i=r→(∑j,m i j)≤(∑j,f i j)*(b+1))→
    (1+(k:ℝ))*(x u-h (k+2)-b)<1/2+
      (∑ i∈S,if L i=r then max ((∑j,m i j)-(∑j,f i j)*b) 0 else 0))→
  (∀ (e:ℕ→ℕ) (y:ℕ→ℝ) H,e (H+1)=0→(∀i,L i≤H)→
    (∀ j,1≤j→j≤H→∃ A d,go j (e j) (y j) (e (j+1)) (y (j+1)) A d)→
    let b:=y 1
    let n:=1+e 1+(N-c 0 L)
    (∀i,m i o≤f i o*(b+1))→
    n*(x u-h n)<n*b+1/2+∑ i,max (m i o-f i o*b) 0)→
  ∃ K g n z v,ok K g n z v∧r K v < r L u

/-- Two blocks in the bottom row of the upper assembly. As in H1
the potential p certifies optimal pressures for fixed x and f.
For large inputs the span obstruction persists one row higher,
even after an arbitrary change of equilibrium on this layout.
No other redistribution of the forces at these centres fits in one base interval.
There are strict inequalities on higher cuts, and no affordable
complete sequence of local steps, even allowing zero reserve. -/
def H2 : Prop :=
  ∀ (N:ℕ) (g:ℝ),0<g→
  let h:=fun n=>sSup {y:ℝ|∃ (S:Stack n) (i:Fin n),IsBalanced S∧HasSingleBase S∧y=S.x i}+g
  let V:=Fin N
  let o:Option V:=none
  let F:=V→Option V→ℝ
  let c:=fun j (L:V→ℕ)=> #{i|L i=j}
  let r:=fun L u=> ((N-c 0 L)*(N+1)+L u)*(N+1)+c 1 L
  let w:=fun (L:V→ℕ) (f m:F) (x:V→ℝ)=>
    (∀ i j,0≤f i j∧(f i j≠0→
      L i=supportLayer L j+1∧(j=o∨0<supportLayer L j)))∧
    (∀ i,∑ j,f i j=(if L i=0 then 0 else 1)+∑ k,f k i)∧
    (∀ i j,|f i j*x i-m i j|≤f i j/2)∧
    (∀ i k:V,|m k i-f k i*x i|≤f k i/2)∧
    (∀ i,(∑ j,(f i j*x i-m i j))+(∑ k,(m k i-f k i*x i))=0)
  let ok:=fun L f m x u=>
    2≤c 0 L∧0<L u∧w L f m x∧
    (∀ i j,i≠j→0<L i→L i=L j→1≤|x i-x j|)∧
    (∀ i,m i o≤f i o/2)∧
    (∑ i,max (m i o) (-(f i o/2)))≤(1+∑ i,f i o)*(x u-h (N-c 0 L+2))
  ∀ L f m x u,ok L f m x u→c 1 L=2→1<L u→
  (∃ p:V→ℝ,(∀ i,f i o*p i=m i o)∧∀ i j:V,p j<p i→
    m i j=min (f i j*x i) (f i j*x j)+f i j/2∧
    m j i=max (f j i*x j) (f j i*x i)-f j i/2)→
  (∀ a b z,w L a b x→∃ i,a i o/2< |b i o-a i o*z|)→
  (9≤N-c 0 L→∀ a b z,w L a b x→∃ i,L i=2∧(∑j,a i j)/2< |(∑j,b i j)-(∑j,a i j)*z|)→
  let go:=fun (k e:ℕ) (y:ℝ) (v:ℕ) (t:ℝ) (A:Finset V) (d:ℝ)=>
    (∀ i∈A,L i=k)∧
    (∀ i,L i=k→i∉A→d≤x i-1/2∧y≤x i-1/2∧t≤x i-1/2)∧
    (∀ i∈A,x i+1/2≤d∧y≤d∧t≤d∧
      ((d≤y+1∧d≤t+1)∨d=x i+1/2))∧
    (0<e→y≤d∧d≤y+1)∧(0<v→t≤d∧d≤t+1)∧
    e+A.card=1+v∧
    e*y+(∑ i∈A,((∑ j,max (m i j) (f i j*y))-
      (∑ j,max (m j i) (f j i*t))))=d-1/2+v*t
  (∀ r (S:Finset V) k (b:ℝ),0<r→(1<r∨k<N-c 0 L)→u∈S→S.card≤k→k≤N-c 0 L→
    (∀ i∈S,r≤L i)→
    (∀ i j,r≤L j→f i j≠0→(i∈S↔j∈S))→
    (∀ i∈S,L i=r→(∑ j,m i j)≤(∑ j,f i j)*(b+1))→
    (1+(k:ℝ))*(x u-h (k+2)-b)<1/2+
      (∑ i∈S,if L i=r then max ((∑ j,m i j)-(∑ j,f i j)*b) 0 else 0))→
  (∀ (e:ℕ→ℕ) (y:ℕ→ℝ) H,e (H+1)=0→(∀ i,L i≤H)→
    (∀ j,1≤j→j≤H→∃ A d,go j (e j) (y j) (e (j+1)) (y (j+1)) A d)→
    let b:=y 1
    let n:=1+e 1+(N-c 0 L)
    (∀ i,m i o≤f i o*(b+1))→
    n*(x u-h n)<n*b+1/2+∑ i,max (m i o-f i o*b) 0)→
  ∃ K g n z v,ok K g n z v∧r K v < r L u

namespace BeamDual

variable {N:ℕ}

/-- Elimination of one scalar variable. Rows with opposite leading signs
give the compatibility conditions between lower and upper bounds. -/
lemma fit {J: Type} (R: Finset J) (u v: J → ℝ)
    (h0: ∀ a ∈ R, u a = 0 → 0 ≤ v a)
    (h: ∀ a ∈ R, ∀ b ∈ R, u a < 0 → 0 < u b → u a * v b ≤ u b * v a) :
    ∃ t:ℝ, ∀ a ∈ R, u a * t ≤ v a := by
  classical
  by_cases hn: (R.filter fun a => u a < 0).Nonempty
  · obtain ⟨a,ha,hm⟩ := exists_max_image _ (fun b => v b / u b) hn
    obtain ⟨har,na⟩ := mem_filter.mp ha
    refine ⟨v a / u a, fun b hb => ?_⟩
    rcases lt_trichotomy (u b) 0 with nb|eb|pb
    · rw [mul_comm]
      exact (div_le_iff_of_neg nb).mp (hm b (mem_filter.mpr ⟨hb,nb⟩))
    · rw [eb,zero_mul]
      exact h0 b hb eb
    rw [← mul_div_assoc,div_le_iff_of_neg na]
    linarith only [h a har b hb na pb]
  obtain ⟨t,ht⟩ := (R.image (fun a => v a / u a)).bddBelow
  refine ⟨t,fun a ha => ?_⟩
  have n: 0 ≤ u a := le_of_not_gt fun hlt => hn ⟨a,mem_filter.mpr ⟨ha,hlt⟩⟩
  rcases n.eq_or_lt with z|p
  · rw [← z,zero_mul]
    exact h0 a ha z.symm
  rw [mul_comm,← le_div_iff₀ p]
  exact ht (mem_image.mpr ⟨a,ha,rfl⟩)

/-- A finite form of the theorem of alternatives. The rows may be
represented by any type equipped with a nonnegative mixing operation.
Costs need only be sublinear. -/
lemma separate {I J: Type} (V: Finset I) (A: J → I → ℝ) (cost: J → ℝ)
    (mix:ℝ → J → ℝ → J → J)
    (valid: J → Prop)
    (combine: ∀ r a s b, 0 ≤ r → valid a → 0 ≤ s → valid b →
      valid (mix r a s b) ∧ cost (mix r a s b) ≤ r * cost a + s * cost b ∧
        ∀ i, A (mix r a s b) i = r * A a i + s * A b i)
    (zero: ∀ a, valid a → (∀ i ∈ V, A a i = 0) → 0 ≤ cost a)
    (R: Finset J) (hr: ∀ a ∈ R, valid a) :
    ∃ x: I → ℝ, ∀ a ∈ R, ∑ i ∈ V, A a i * x i ≤ cost a := by
  classical
  induction V using Finset.induction_on generalizing valid R with
  | empty =>
    exact ⟨fun _ => 0,fun a ha => by simpa using zero a (hr a ha) (by simp)⟩
  | @insert i V hi ih =>
    let Z := R.filter fun a => A a i = 0
    let L := R.filter fun a => A a i < 0
    let U := R.filter fun a => 0 < A a i
    let squash := fun p: J × J => mix (A p.2 i) p.1 (-A p.1 i) p.2
    let T := Z ∪ (L ×ˢ U).image squash
    let ok := fun a => valid a ∧ A a i = 0
    have comp: ∀ r a s b, 0 ≤ r → ok a → 0 ≤ s → ok b →
        ok (mix r a s b) ∧ cost (mix r a s b) ≤ r * cost a + s * cost b ∧
        ∀ j, A (mix r a s b) j = r * A a j + s * A b j := by
      intro r a s b p ha q hb
      obtain ⟨h1,h2,h3⟩ := combine r a s b p ha.1 q hb.1
      exact ⟨⟨h1, by rw [h3 i,ha.2,hb.2]; ring⟩,h2,h3⟩
    have tozero: ∀ a, ok a → (∀ j ∈ V, A a j = 0) → 0 ≤ cost a := by
      intro a ha e
      exact zero a ha.1 (by simpa only [forall_mem_insert] using And.intro ha.2 e)
    have ts: ∀ a ∈ T, ok a := by
      intro a ha
      rcases mem_union.mp ha with z|t
      · obtain ⟨m,e⟩ := mem_filter.mp z
        exact ⟨hr _ m,e⟩
      obtain ⟨⟨l,u⟩,m,rfl⟩ := mem_image.mp t
      obtain ⟨ml,mu⟩ := mem_product.mp m
      obtain ⟨hl,nl⟩ := mem_filter.mp ml
      obtain ⟨hu,pu⟩ := mem_filter.mp mu
      obtain ⟨h1,_,h3⟩ := combine (A u i) l (-A l i) u pu.le (hr l hl)
        (neg_nonneg.mpr nl.le) (hr u hu)
      exact ⟨h1, by dsimp [squash]; rw [h3]; ring⟩
    obtain ⟨x,hx⟩ := ih ok comp tozero T ts
    let d := fun a => cost a - ∑ j ∈ V, A a j * x j
    have hd0: ∀ a ∈ R, A a i = 0 → 0 ≤ d a := by
      intro a ha z
      exact sub_nonneg.mpr (hx a (mem_union_left _ (mem_filter.mpr ⟨ha,z⟩)))
    have hd: ∀ a ∈ R, ∀ b ∈ R, A a i < 0 → 0 < A b i →
        A a i * d b ≤ A b i * d a := by
      intro a ha b hb na pb
      have m: (a,b) ∈ L ×ˢ U := mem_product.mpr ⟨mem_filter.mpr ⟨ha,na⟩,
        mem_filter.mpr ⟨hb,pb⟩⟩
      have e := hx _ (mem_union_right Z (mem_image_of_mem squash m))
      obtain ⟨_,h2,h3⟩ := combine (A b i) a (-A a i) b pb.le (hr a ha)
        (neg_nonneg.mpr na.le) (hr b hb)
      dsimp only [squash] at e
      have p := e.trans h2
      simp only [h3,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at p
      dsimp only [d]
      linarith only [p]
    obtain ⟨t,ht⟩ := fit R (fun a => A a i) d hd0 hd
    refine ⟨fun j => if j = i then t else x j, fun a ha => ?_⟩
    simp only [sum_insert hi]
    have w: (∑ j ∈ V, A a j * (if j = i then t else x j)) =
        ∑ j ∈ V, A a j * x j := by
      exact sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_of_not_mem hj hi)]
    rw [w,← le_sub_iff_add_le]
    exact ht a ha

section
variable {V: Type} [Fintype V] [DecidableEq V]

/-- Summation by parts, retaining a pair of independent coefficients for
each contact until the coefficients of its moment have vanished. -/
lemma work (f a b: V → Option V → ℝ) (s: V → V → ℝ) (u: V) (t:ℝ)
    (x: V → ℝ) (m: V → Option V → ℝ) :
    (∑ i, ((∑ j, f i j * a i j) - (∑ k, f k (some i) * b k (some i)) +
      (∑ j, s i j) - (∑ k, s k i) - (if i = u then t else 0)) * x i) +
      (∑ i, ∑ j, (b i j - a i j) * m i j) =
    (∑ i, ((∑ j, a i j * (f i j * x i - m i j)) +
      (∑ k, b k (some i) * (m k (some i) - f k (some i) * x i)) +
      (∑ j, s i j * (x i - x j)) + b i none * m i none)) - t * x u := by
  have swap: (∑ i, ∑ k, b k (some i) * m k (some i)) =
      ∑ i, ∑ k, b i (some k) * m i (some k) := sum_comm
  have lateral: (∑ i, ∑ k, s k i * x i) = ∑ i, ∑ k, s i k * x k := sum_comm
  have h: (∑ i, (if i = u then t else 0) * x i) = t * x u := by
    simp [ite_mul]
  simp only [sub_mul,add_mul,sum_mul,mul_sub,sum_sub_distrib,sum_add_distrib,h,lateral]
  have top (i: V) (j: Option V): f i j * a i j * x i = a i j * (f i j * x i) := by ring
  have bot (i j: V): f j (some i) * b j (some i) * x i = b j (some i) * (f j (some i) * x i) := by ring
  simp only [Fintype.sum_option,sum_add_distrib,swap,top,bot]
  ring

lemma scaled_abs (r s a b l k:ℝ) (hr: 0 ≤ r) (hs: 0 ≤ s) :
    |r*a+s*b - (r*l+s*k)| ≤ r*|a-l|+s*|b-k| := by
  rw [show r*a+s*b - (r*l+s*k) = r*(a-l)+s*(b-k) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs])

lemma scaled_group {I: Type} [Fintype I] (r s:ℝ) (a b f: I → ℝ) (l k:ℝ)
    (hr: 0 ≤ r) (hs: 0 ≤ s) (nn: ∀ i, 0 ≤ f i) :
    (∑ i, f i * |r*a i+s*b i-(r*l+s*k)|/2) ≤
      r * (∑ i, f i * |a i-l|/2) + s * (∑ i, f i * |b i-k|/2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (scaled_abs r s (a i) (b i) l k hr hs) (nn i)]
end

section
variable {V: Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1400000 in
/-- Separate block centres and contact moments. A test is a pair of
rates for each contact, a rotation at each block, and nonnegative
multipliers for the order and reach inequalities. -/
lemma floor_dual (f: V → Option V → ℝ) (nn: ∀ i j, 0 ≤ f i j)
    (w: V → ℝ) (nw: ∀ i, 0 ≤ w i)
    (R: V → V → Prop) (u: V) (d:ℝ)
    (dual: ∀ (a: V → Option V → ℝ) (l: V → ℝ) (s: V → V → ℝ) (t:ℝ),
      (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
      (∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
      t*d ≤ (∑ i, ((∑ j, f i j * |a i j-l i|/2) +
        (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
          ∑ i, w i * |a i none-t/(1+∑ j, w j)|/2) :
    ∃ (x: V → ℝ) (m: V → Option V → ℝ),
      ∀ (a b: V → Option V → ℝ) (l: V → ℝ) (s: V → V → ℝ) (t:ℝ),
      (∀ i, 0 ≤ b i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
      (∀ i j, a i j ∈ ({-1,0,1}: Set ℝ)) → (∀ i j, b i j ∈ ({-1,0,1}: Set ℝ)) →
      (∀ i, l i ∈ ({-1,0,1}: Set ℝ)) → (∀ i j, s i j ∈ ({-1,0,1}: Set ℝ)) →
      (t ∈ ({-1,0,1}: Set ℝ) ∨ t = 1+∑ j, w j) →
      (∑ i, ((∑ j, a i j * (f i j * x i - m i j)) +
        (∑ k, b k (some i) * (m k (some i) - f k (some i) * x i)) +
        (∑ j, s i j * (x i - x j)) + b i none * m i none)) - t * x u ≤
      (∑ i, ((∑ j, f i j * |a i j-l i|/2) +
        (∑ k, f k (some i) * |b k (some i)-l i|/2) - ∑ j, s i j)) +
        (∑ i, w i * |b i none-t/(1+∑ j, w j)|/2) - t*d := by
  classical
  let J := (V → Option V → ℝ) × (V → Option V → ℝ) × (V → ℝ) × (V → V → ℝ) × ℝ
  let I := V ⊕ V × Option V
  let a := fun z: J => z.1
  let b := fun z: J => z.2.1
  let l := fun z: J => z.2.2.1
  let g := fun z: J => z.2.2.2.1
  let t := fun z: J => z.2.2.2.2
  let ok := fun z: J => (∀ i, 0 ≤ b z i none) ∧
    (∀ i j, 0 ≤ g z i j ∧ (g z i j ≠ 0 → R i j)) ∧ 0 ≤ t z
  let mix := fun (r:ℝ) (w: J) (s:ℝ) (z: J) =>
    ((fun i j => r*a w i j+s*a z i j),(fun i j => r*b w i j+s*b z i j),
     (fun i => r*l w i+s*l z i),(fun i j => r*g w i j+s*g z i j),r*t w+s*t z)
  let A := fun (z: J) (v: I) => Sum.elim
    (fun i => (∑ j, f i j * a z i j) - (∑ k, f k (some i) * b z k (some i)) +
      (∑ j, g z i j) - (∑ k, g z k i) - (if i = u then t z else 0))
    (fun e: V × Option V => b z e.1 e.2 - a z e.1 e.2) v
  let due := fun (z: J) (i: V) => (∑ j, f i j * |a z i j-l z i|/2) +
    (∑ k, f k (some i) * |b z k (some i)-l z i|/2) - ∑ j, g z i j
  let aux := fun z => ∑ i, w i * |b z i none-t z/(1+∑ j, w j)|/2
  let cost := fun z => (∑ i, due z i) + aux z - t z*d
  have mixok: ∀ r w s z, 0 ≤ r → ok w → 0 ≤ s → ok z →
      ok (mix r w s z) ∧ cost (mix r w s z) ≤ r * cost w + s * cost z ∧
        ∀ v, A (mix r w s z) v = r * A w v + s * A z v := by
    intro r w₁ s z hr hw hs hz
    refine ⟨⟨fun i => add_nonneg (mul_nonneg hr (hw.1 i)) (mul_nonneg hs (hz.1 i)),
      fun i j => ⟨add_nonneg (mul_nonneg hr (hw.2.1 i j).1) (mul_nonneg hs (hz.2.1 i j).1),
        ?_⟩,add_nonneg (mul_nonneg hr hw.2.2) (mul_nonneg hs hz.2.2)⟩,?_,?_⟩
    · intro nz
      by_contra ng
      have q := not_not.mp (mt (hw.2.1 i j).2 ng)
      have p := not_not.mp (mt (hz.2.1 i j).2 ng)
      apply nz
      change r*g w₁ i j+s*g z i j = 0
      rw [q,p]
      ring
    · have h1: (∑ i, due (mix r w₁ s z) i) ≤ ∑ i, (r * due w₁ i + s * due z i) := by
        apply sum_le_sum
        intro i _
        have p := scaled_group r s (a w₁ i) (a z i) (f i) (l w₁ i) (l z i) hr hs (nn i)
        have q := scaled_group r s (fun k => b w₁ k (some i)) (fun k => b z k (some i))
          (fun k => f k (some i)) (l w₁ i) (l z i) hr hs (fun k => nn k _)
        have e: (∑ j, g (mix r w₁ s z) i j) =
            r * (∑ j, g w₁ i j) + s * ∑ j, g z i j := by
          dsimp only [mix,g]
          rw [sum_add_distrib,mul_sum,mul_sum]
        dsimp only [due]
        rw [e]
        dsimp only [mix,a,b,l,g] at p q ⊢
        linarith only [p,q]
      rw [sum_add_distrib,← mul_sum,← mul_sum] at h1
      have e: t (mix r w₁ s z) = r*t w₁+s*t z := rfl
      have h2: aux (mix r w₁ s z) ≤ r * aux w₁ + s * aux z := by
        have q := scaled_group r s (fun i => b w₁ i none) (fun i => b z i none) w
          (t w₁/(1+∑ j, w j)) (t z/(1+∑ j, w j)) hr hs nw
        have eq: t (mix r w₁ s z) / (1+∑ j, w j) =
            r * (t w₁/(1+∑ j, w j)) + s * (t z/(1+∑ j, w j)) := by
          rw [e]
          ring
        dsimp only [aux]
        rw [eq]
        exact q
      dsimp only [cost]
      rw [e]
      linarith only [h1,h2]
    · intro v
      cases v with
      | inl i =>
        have fs (i: V) (j: Option V) (m n:ℝ) :
            f i j * (r*m+s*n) = r*(f i j*m)+s*(f i j*n) := by ring
        dsimp only [A,Sum.elim,mix,a,b,t,g]
        simp only [fs,sum_add_distrib,← mul_sum]
        split <;> ring
      | inr e =>
        dsimp only [A,Sum.elim,mix,a,b]
        ring
  have zero: ∀ z, ok z → (∀ i ∈ univ, A z i = 0) → 0 ≤ cost z := by
    intro z hz hA
    have e: b z = a z := by
      funext i j
      exact sub_eq_zero.mp (hA (.inr (i,j)) (mem_univ _))
    have div: ∀ i, (∑ j, f i j * a z i j) - (∑ k, f k (some i) * a z k (some i)) +
        (∑ j, g z i j) - (∑ k, g z k i) = if i = u then t z else 0 := by
      intro i
      have t0 := hA (.inl i) (mem_univ _)
      dsimp only [A,Sum.elim] at t0
      rw [e] at t0
      exact sub_eq_zero.mp t0
    have hb := hz.1
    rw [e] at hb
    dsimp only [cost,due,aux]
    rw [e]
    exact sub_nonneg.mpr (dual (a z) (l z) (g z) (t z) hb hz.2.1 hz.2.2 div)
  let K: Set ℝ := {-1,0,1}
  have fk: K.Finite := by simp [K]
  have fa: {h: V → Option V → ℝ | ∀ i j, h i j ∈ K}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => fk
  have fl: {h: V → ℝ | ∀ i, h i ∈ K}.Finite := Set.Finite.pi' fun _ => fk
  have fg: {h: V → V → ℝ | ∀ i j, h i j ∈ K}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => fk
  have ft: {v:ℝ | v ∈ K ∨ v = 1+∑ j, w j}.Finite := fk.union (Set.finite_singleton _)
  have fin := fa.prod (fa.prod (fl.prod (fg.prod ft)))
  let tests := fin.toFinset.filter ok
  have allok: ∀ z ∈ tests, ok z := fun _ h => (mem_filter.mp h).2
  obtain ⟨y,hy⟩ := separate univ A cost mix ok mixok zero tests allok
  let x := fun i: V => y (.inl i)
  let m := fun (i: V) (j: Option V) => y (.inr (i,j))
  refine ⟨x,m,?_⟩
  intro a' b' l' s' t' hb hg ht ha' hb' hl' hs' ht'
  have test: (a',b',l',s',t') ∈ tests := mem_filter.mpr
    ⟨fin.mem_toFinset.mpr ⟨ha',hb',hl',hs',ht'⟩,hb,hg,ht⟩
  have result := hy _ test
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at result
  rw [← work f a' b' s' u t' x m]
  exact result
end

section
variable {V: Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000 in
/-- Unit tests recover the endpoint restrictions and exact local equilibrium. -/
lemma price_moments (f: V → Option V → ℝ) (nn: ∀ i j, 0 ≤ f i j)
    (w: V → ℝ) (nw: ∀ i, 0 ≤ w i)
    (R: V → V → Prop) (u: V) (d:ℝ)
    (dual: ∀ (a: V → Option V → ℝ) (l: V → ℝ) (s: V → V → ℝ) (t:ℝ),
      (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
      (∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
      t*d ≤ (∑ i, ((∑ j, f i j * |a i j-l i|/2) +
        (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
          ∑ i, w i * |a i none-t/(1+∑ j, w j)|/2) :
    ∃ (x: V → ℝ) (m: V → Option V → ℝ), (1+∑ j, w j)*d + (∑ i, max (m i none) (-(w i/2))) ≤ (1+∑ j, w j)*x u ∧
      (∀ i j, R i j → x i + 1 ≤ x j) ∧ (∀ i, m i none ≤ w i/2) ∧
      (∀ i j, |f i j*x i - m i j| ≤ f i j/2) ∧
      (∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2) ∧
      ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0 := by
  obtain ⟨x,m,h⟩ := floor_dual f nn w nw R u d dual
  let K: Set ℝ := {-1,0,1}
  have z: (0:ℝ) ∈ K := by simp [K]
  have o: (1:ℝ) ∈ K := by simp [K]
  have n: (-1:ℝ) ∈ K := by simp [K]
  have both: ∀ (p q:ℝ), (∀ r ∈ K, r*p ≤ |r| * q) → |p| ≤ q := by
    intro p q hh
    have a := hh 1 o
    have b := hh (-1) n
    rw [abs_le]
    simp only [abs_neg,abs_one,one_mul,neg_mul] at a b
    exact ⟨by linarith only [b],a⟩
  let O := fun (_: V) (_: Option V) => (0:ℝ)
  let H := fun (_ _: V) => (0:ℝ)
  let L := fun (_: V) => (0:ℝ)
  have no: ∀ i j, 0 ≤ H i j ∧ (H i j ≠ 0 → R i j) := by simp [H]
  refine ⟨x,m,?_,?_,?_,?_,?_,?_⟩
  · let M := 1+∑ j, w j
    have pos: 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => nw i)
    let B := fun i => if -(w i/2) ≤ m i none then (1:ℝ) else 0
    let b := fun i (j: Option V) => j.elim (B i) (fun _ => (0:ℝ))
    have nn': ∀ i, 0 ≤ b i none := by
      intro i
      change 0 ≤ B i
      unfold B
      split <;> first | exact zero_le_one | exact le_rfl
    have kb: ∀ i j, b i j ∈ K := by
      intro i j
      cases j with
      | none =>
        change B i ∈ K
        unfold B
        split <;> first | exact o | exact z
      | some _ => exact z
    have e := h O b L H M nn' no pos.le
      (fun _ _ => z) kb (fun _ => z) (fun _ _ => z) (Or.inr rfl)
    have q: ∀ i, max (m i none) (-(w i/2)) =
        B i * m i none - w i * |B i-1|/2 := by
      intro i
      unfold B
      split
      · rename_i hi
        simp [max_eq_left hi]
      · rename_i hi
        simp [max_eq_right (le_of_not_ge hi)]
    have unit: M/(1+∑ j, w j) = 1 := div_self pos.ne'
    simp only [O,b,L,H,unit,Option.elim_some,Option.elim_none,zero_mul,sub_self,abs_zero,
      mul_zero,zero_div,sum_const_zero,add_zero,zero_add] at e
    simp only [q,sum_sub_distrib]
    change M*d + _ ≤ M*x u
    linarith only [e]
  · intro i j hij
    let s := fun (k p: V) => if p = j then if k = i then (1:ℝ) else 0 else 0
    have hs: ∀ k p, 0 ≤ s k p ∧ (s k p ≠ 0 → R k p) := by
      intro k p
      by_cases hj: p = j
      · by_cases hi: k = i
        · simp [s,hj,hi,hij]
        · simp [s,hj,hi]
      · simp [s,hj]
    have kk: ∀ k p, s k p ∈ K := by
      intro k p
      unfold s
      split_ifs <;> first | exact o | exact z
    have e := h O O L s 0 (fun _ => le_rfl) hs le_rfl
      (fun _ _ => z) (fun _ _ => z) (fun _ => z) kk (Or.inl z)
    simp [O,L,s,ite_mul] at e
    linarith only [e]
  · intro i
    let b := fun (k: V) (p: Option V) => if p = none then if k = i then (1:ℝ) else 0 else 0
    have kb: ∀ k p, b k p ∈ K := by
      intro k p
      unfold b
      split_ifs <;> first | exact o | exact z
    have e := h O b L H 0 (fun k => by by_cases ek: k = i <;> simp [b,ek]) no le_rfl
      (fun _ _ => z) kb (fun _ => z) (fun _ _ => z) (Or.inl z)
    simpa [O,b,L,H,ite_mul,apply_ite abs,mul_ite,ite_div] using e
  · intro i j
    apply both
    intro r hr
    let a := fun k p => if p = j then if k = i then r else 0 else 0
    have ka: ∀ k p, a k p ∈ K := by
      intro k p
      unfold a
      split_ifs <;> first | exact hr | exact z
    have e := h a O L H 0 (fun _ => le_rfl) no le_rfl
      ka (fun _ _ => z) (fun _ => z) (fun _ _ => z) (Or.inl z)
    simp [O,a,L,H,ite_mul,apply_ite abs,mul_ite,ite_div] at e
    linarith only [e]
  · intro i j
    apply both
    intro r hr
    let b: V → Option V → ℝ := fun k p => if k = j then if p = some i then r else 0 else 0
    have kb: ∀ k p, b k p ∈ K := by
      intro k p
      unfold b
      split_ifs <;> first | exact hr | exact z
    have e := h O b L H 0 (fun k => by simp [b]) no le_rfl
      (fun _ _ => z) kb (fun _ => z) (fun _ _ => z) (Or.inl z)
    simp [O,b,L,H,ite_mul,apply_ite abs,mul_ite,ite_div] at e
    linarith only [e]
  · intro i
    apply abs_nonpos_iff.mp
    apply both
    intro r hr
    let l := fun k => if k = i then r else 0
    let a := fun k (_: Option V) => l k
    let b := fun (_: V) (j: Option V) => j.elim (0:ℝ) l
    have kl: ∀ k, l k ∈ K := by
      intro k
      unfold l
      split <;> first | exact hr | exact z
    have kb: ∀ k p, b k p ∈ K := by
      intro k p
      cases p with
      | none => exact z
      | some p => exact kl p
    have e := h a b l H 0 (fun _ => le_rfl) no le_rfl
      (fun k _ => kl k) kb kl (fun _ _ => z) (Or.inl z)
    simp only [a,b,H,Option.elim_some,Option.elim_none,sub_self,abs_zero,mul_zero,
      zero_mul,zero_div,sum_const_zero,add_zero,sub_zero,← mul_sum,sum_add_distrib] at e
    simp [l,ite_mul] at e ⊢
    linarith only [e]
end

section
variable {V: Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000 in
/-- Unit tests recover the endpoint restrictions and exact local equilibrium. -/
lemma obtain_moments (f: V → Option V → ℝ) (nn: ∀ i j, 0 ≤ f i j)
    (R: V → V → Prop) (u: V) (d:ℝ)
    (dual: ∀ (a: V → Option V → ℝ) (l: V → ℝ) (s: V → V → ℝ) (t:ℝ),
      (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
      (∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
      t*d ≤ ∑ i, ((∑ j, f i j * |a i j-l i|/2) +
        (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) :
    ∃ (x: V → ℝ) (m: V → Option V → ℝ), d ≤ x u ∧
      (∀ i j, R i j → x i + 1 ≤ x j) ∧ (∀ i, m i none ≤ 0) ∧
      (∀ i j, |f i j*x i - m i j| ≤ f i j/2) ∧
      (∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2) ∧
      ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0 := by
  obtain ⟨x,m,hd,order,floor,out,inc,eq⟩ :=
    price_moments f nn (fun _ => 0) (fun _ => le_rfl) R u d
      (fun a l s t ta side tp div => by simpa using dual a l s t ta side tp div)
  have nonpos: ∀ i, m i none ≤ 0 := by simpa using floor
  refine ⟨x,m,?_,order,nonpos,out,inc,eq⟩
  have empty: ∀ i, max (m i none) 0 = 0 := fun i => max_eq_right (nonpos i)
  simpa only [zero_div,neg_zero,empty,sum_const_zero,add_zero,one_mul] using hd
end

section
lemma one_term (a l z f:ℝ) (h: |z| ≤ f/2) :
    a * z ≤ f * |a-l| / 2 + l * z := by
  have bound := le_trans (le_abs_self ((a-l)*z)) (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg (a-l)) :
      |(a-l)*z| ≤ |a-l| * (f/2))
  linarith only [bound]

lemma face {I: Type} [Fintype I] (a z f: I → ℝ) (l:ℝ) (h: ∀ i, |z i| ≤ f i/2) :
    (∑ i, a i * z i) ≤ (∑ i, f i * |a i-l|/2) + l * ∑ i, z i := by
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => one_term _ _ _ _ (h i)

variable {V: Type} [Fintype V] [DecidableEq V]

/-- Every admissible signed flow gives a bound for the horizontal
coordinate. This direction uses no separation theorem. -/
lemma upper (f: V → Option V → ℝ) (R: V → V → Prop) (u: V) (d:ℝ)
    (x: V → ℝ) (m: V → Option V → ℝ)
    (hd: d ≤ x u) (order: ∀ i j, R i j → x i + 1 ≤ x j)
    (floor: ∀ i, m i none ≤ 0) (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (a: V → Option V → ℝ) (l: V → ℝ) (s: V → V → ℝ) (t:ℝ)
    (ta: ∀ i, 0 ≤ a i none) (ss: ∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j))
    (nt: 0 ≤ t)
    (div: ∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) :
    t*d ≤ ∑ i, ((∑ j, f i j * |a i j-l i|/2) +
        (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j) := by
  have w := work f a a s u t x m
  simp only [div,sub_self,zero_mul,sum_const_zero,add_zero] at w
  refine le_trans (mul_le_mul_of_nonneg_left hd nt) ?_
  rw [← sub_eq_zero.mp w.symm]
  apply sum_le_sum
  intro i _
  have top := face (a i) (fun j => f i j * x i - m i j) (f i) (l i) (out i)
  have bottom := face (fun k => a k (some i))
    (fun k => m k (some i)-f k (some i)*x i) (fun k => f k (some i)) (l i) (inc i)
  have side: (∑ j, s i j * (x i - x j)) ≤ -(∑ j, s i j) := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    by_cases h: s i j = 0
    · simp [h]
    have b: x i - x j ≤ -1 := by linarith only [order i j ((ss i j).2 h)]
    simpa using mul_le_mul_of_nonneg_left b (ss i j).1
  have rot := congrArg (fun y => l i * y) (eq i)
  have zero := mul_nonpos_of_nonneg_of_nonpos (ta i) (floor i)
  linarith only [top,bottom,side,rot,zero]
end

lemma arm_iff (z:ℝ) (hz: 0 < z) (x p:ℝ) :
    |z*x-z*p| ≤ z/2 ↔ p ∈ Set.Icc (x-1/2) (x+1/2) := by
  rw [← mul_sub,abs_mul,abs_of_pos hz,show z/2=z*(1/2) by ring,mul_le_mul_iff_right₀ hz,
    abs_le,Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith


lemma to_contact (w x m:ℝ) (_hw: 0 ≤ w) (h: |w*x-m| ≤ w/2) :
    w*(m/w) = m := by
  by_cases e: w = 0
  · rw [e] at h ⊢
    simp only [zero_mul,zero_sub,abs_neg,zero_div,abs_nonpos_iff] at h
    rw [zero_mul,h]
  exact mul_div_cancel₀ _ e

/-- A position-free criterion, with no rationality or genericity assumptions.
The direction from right to left engineers the contact abscissae, including
contacts of zero width. The order is specified only where needed. -/
lemma criterion (L: Fin N → ℕ) (R: Fin N → Fin N → Prop)
    (f: Fin N → Option (Fin N) → ℝ) (u: Fin N) (d:ℝ)
    (levels: ∀ i, 1 ≤ L i ∧ L i ≤ N)
    (comparable: ∀ i j, i ≠ j → L i = L j → R i j ∨ R j i)
    (nn: ∀ i j, 0 ≤ f i j)
    (down: ∀ i j, f i j ≠ 0 → L i = supportLayer L j + 1)
    (balance: ∀ i, ∑ j, f i j = 1 + ∑ k, f k (some i)) :
    (∃ (x: Fin N → ℝ) (p: Fin N → Option (Fin N) → ℝ),
      d ≤ x u ∧ (∀ i j, R i j → x i + 1 ≤ x j) ∧
      (∀ i j, f i j ≠ 0 → p i j ∈ supportInterval x (some i) ∧ p i j ∈ supportInterval x j) ∧
      (∀ i, ∑ j, f i j * p i j = x i + ∑ k, f k (some i) * p k (some i)) ∧
      IsBalanced (Stack.mk x L)) ↔
    ∀ (a: Fin N → Option (Fin N) → ℝ) (l: Fin N → ℝ) (s: Fin N → Fin N → ℝ) (t:ℝ),
      (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
      (∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
      t*d ≤ ∑ i, ((∑ j, f i j * |a i j-l i|/2) +
        (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j) := by
  constructor
  · rintro ⟨x,p,hd,order,hit,torque,_⟩
    refine upper f R u d x (fun i j => f i j*p i j) hd order ?_ ?_ ?_ ?_
    · intro i
      by_cases e: f i none = 0
      · simp [e]
      exact mul_nonpos_of_nonneg_of_nonpos (nn i _) (hit i none e).2
    · intro i j
      by_cases e: f i j = 0
      · simp [e]
      exact (arm_iff _ (lt_of_le_of_ne (nn i j) (Ne.symm e)) _ _).mpr (hit i j e).1
    · intro i k
      by_cases e: f k (some i) = 0
      · simp [e]
      rw [abs_sub_comm]
      exact (arm_iff _ (lt_of_le_of_ne (nn k _) (Ne.symm e)) _ _).mpr (hit k _ e).2
    · intro i
      simp only [sum_sub_distrib,← sum_mul,balance,torque]
      ring
  intro dual
  obtain ⟨x,m,hd,order,floor,out,inc,eq⟩ := obtain_moments f nn R u d dual
  let p := fun i j => m i j / f i j
  have pm: ∀ i j, f i j * p i j = m i j :=
    fun i j => to_contact _ _ _ (nn i j) (out i j)
  have hit: ∀ i j, f i j ≠ 0 →
      p i j ∈ supportInterval x (some i) ∧ p i j ∈ supportInterval x j := by
    intro i j e
    have pos := lt_of_le_of_ne (nn i j) (Ne.symm e)
    refine ⟨(arm_iff _ pos _ _).mp (by rw [pm]; exact out i j),?_⟩
    cases j with
    | none => exact div_nonpos_of_nonpos_of_nonneg (floor i) pos.le
    | some k =>
      apply (arm_iff _ pos _ _).mp
      rw [pm,abs_sub_comm]
      exact inc k i
  have torque: ∀ i, ∑ j, f i j * p i j = x i + ∑ k, f k (some i) * p k (some i) := by
    intro i
    have e := eq i
    simp only [sum_sub_distrib,← sum_mul,balance] at e
    simp only [pm]
    linarith only [e]
  refine ⟨x,p,hd,order,hit,torque,⟨levels,?_⟩,f,p,nn,?_,balance,torque⟩
  · intro i j ne e
    change 1 ≤ |x i - x j|
    rcases comparable i j ne e with h|h
    · exact le_trans (by linarith only [order i j h]: 1 ≤ -(x i - x j)) (neg_le_abs _)
    · exact le_trans (by linarith only [order j i h]: 1 ≤ x i - x j) (le_abs_self _)
  · intro i j h
    exact ⟨down _ _ h,hit _ _ h⟩

lemma clip_point (m e w c a r:ℝ)
    (me: m ≤ e) (hw: |e-w*c| ≤ w/2) (ha: 0 ≤ a) :
    a*m ≤ w * |a-r|/2 + r*e + (a-r)*w*c := by
  have p := mul_le_mul_of_nonneg_left me ha
  have h := one_term a r (e-w*c) w hw
  linarith only [p,h]

/-- At the left end of the last support interval, moving reactions to the right
can only increase the work of nonnegative terminal rates. The new reactions
need not be realizable on the upper blocks. -/
lemma clip {V: Type} [Fintype V] (w m e: V → ℝ) (c:ℝ)
    (pw: 0 < 1 + ∑ i, w i)
    (me: ∀ i, m i ≤ e i) (hw: ∀ i, |e i-w i*c| ≤ w i/2)
    (room: c + ∑ i, e i ≤ 0) (a: V → ℝ) (ha: ∀ i, 0 ≤ a i)
    (t:ℝ) (ht: 0 ≤ t) (total: ∑ i, w i * a i = t) :
    ∑ i, a i * m i ≤ ∑ i, w i * |a i-t/(1+∑ j, w j)|/2 := by
  let r := t/(1+∑ i, w i)
  have nn: 0 ≤ r := div_nonneg ht pw.le
  have h := sum_le_sum (s := univ) (fun i _ =>
    clip_point (m i) (e i) (w i) c (a i) r (me i) (hw i) (ha i))
  have p: ∑ i, (a i - r)*w i = r := by
    have e: r * (1+∑ i, w i) = t := div_mul_cancel₀ _ pw.ne'
    simp only [sub_mul,sum_sub_distrib,← mul_sum]
    rw [show (∑ i, a i*w i) = ∑ i, w i*a i by exact sum_congr rfl fun i _ => mul_comm _ _,total]
    linarith only [e]
  simp only [sum_add_distrib,← mul_sum,← sum_mul,p] at h
  exact h.trans (by
    change _ ≤ ∑ i, w i * |a i-r|/2
    linarith only [mul_nonpos_of_nonneg_of_nonpos nn room])

section
variable {V: Type} [Fintype V] [DecidableEq V]

lemma total_rate (f a: V → Option V → ℝ) (s: V → V → ℝ) (u: V) (t:ℝ)
    (div: ∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) :
    ∑ i, f i none * a i none = t := by
  have e := sum_congr (s₁ := univ) rfl (fun i _ => div i)
  have sw: (∑ i, ∑ k, f k (some i)*a k (some i)) =
      ∑ i, ∑ k, f i (some k)*a i (some k) := sum_comm
  have sg: (∑ i, ∑ k, s k i) = ∑ i, ∑ k, s i k := sum_comm
  simpa only [Fintype.sum_option,sum_sub_distrib,sum_add_distrib,sw,sg,
    add_sub_cancel_right,sum_ite_eq',mem_univ,ite_true] using e

/-- On removing the old supports, this gives the cost of the new root
as an extra absolute-deviation term. -/
lemma floating (f: V → Option V → ℝ) (R: V → V → Prop) (u: V)
    (x: V → ℝ) (m: V → Option V → ℝ)
    (order: ∀ i j, R i j → x i + 1 ≤ x j)
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (a: V → Option V → ℝ) (l: V → ℝ) (s: V → V → ℝ) (t:ℝ)
    (ss: ∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j))
    (div: ∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) :
    t*x u ≤ (∑ i, ((∑ j, f i j * |a i j-l i|/2) +
        (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
      ∑ i, a i none * m i none := by
  have w := work f a a s u t x m
  simp only [div,sub_self,zero_mul,sum_const_zero,add_zero] at w
  rw [← sub_eq_zero.mp w.symm,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have top := face (a i) (fun j => f i j * x i - m i j) (f i) (l i) (out i)
  have bottom := face (fun k => a k (some i))
    (fun k => m k (some i)-f k (some i)*x i) (fun k => f k (some i)) (l i) (inc i)
  have side: (∑ j, s i j * (x i - x j)) ≤ -(∑ j, s i j) := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    by_cases h: s i j = 0
    · simp [h]
    have b: x i - x j ≤ -1 := by linarith only [order i j ((ss i j).2 h)]
    simpa using mul_le_mul_of_nonneg_left b (ss i j).1
  have rot := congrArg (fun y => l i * y) (eq i)
  linarith only [top,bottom,side,rot]
end

section
lemma regroup {V: Type} [Fintype V] (L: V → ℕ) (F: V → Option V → ℝ)
    (G: V → Option V → ℝ)
    (bot: ∀ i, G i none = ∑ j, if L j = 1 then F i (some j) else 0)
    (int: ∀ i j, G i (some j) = if L j = 1 then 0 else F i (some j)) (i: V) :
    (∑ j, G i j) = ∑ j, F i (some j) := by
  rw [Fintype.sum_option,bot,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [int]; split <;> simp

lemma aggregate {V: Type} [Fintype V] (w z: V → ℝ) (c:ℝ)
    (h: ∀ i, |w i*c-z i| ≤ w i/2) :
    |(∑ i, w i)*c - ∑ i, z i| ≤ (∑ i, w i)/2 := by
  rw [sum_mul,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by simpa only [div_eq_mul_inv] using h i)

variable {N:ℕ} {S: Stack N} {F p: Fin N → Option (Fin N) → ℝ}

/-- Cap the moment of each contact with the bottom row at the left
endpoint of its rightmost member. -/
lemma capped (valid: IsValidPlacement S) (nn: ∀ i j, 0 ≤ F i j)
    (edge: ∀ i j, F i j ≠ 0 → S.layer i = supportLayer S.layer j + 1 ∧
        p i j ∈ supportInterval S.x (some i) ∧ p i j ∈ supportInterval S.x j)
    (torque: ∀ i, ∑ j, F i j*p i j = S.x i + ∑ k, F k (some i)*p k (some i))
    (b: Fin N) (hb: S.layer b = 1)
    (right: ∀ j, S.layer j = 1 → S.x j ≤ S.x b)
    (w z: Fin N → ℝ)
    (hw: ∀ i, w i = ∑ j, if S.layer j = 1 then F i (some j) else 0)
    (hz: ∀ i, z i = ∑ j, if S.layer j = 1 then F i (some j)*p i (some j) else 0) :
    ∃ e: Fin N → ℝ, (∀ i, z i ≤ e i) ∧ (∀ i, |e i-w i*S.x b| ≤ w i/2) ∧
      S.x b + ∑ i, e i ≤ 0 := by
  classical
  let c := S.x b-1/2
  have far: ∀ j, S.layer j = 1 → j ≠ b → S.x j+1/2 ≤ c := by
    intro j h ne
    have d := valid.2 j b ne (h.trans hb.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr (right j h))] at d
    dsimp only [c]
    linarith
  have base: S.x b + (∑ i, F i (some b)*p i (some b)) ≤ 0 := by
    rw [← torque]
    apply sum_nonpos
    intro j _
    by_cases h: F b j = 0
    · simp [h]
    obtain ⟨le,_,mem⟩ := edge b j h
    cases j with
    | none => exact mul_nonpos_of_nonneg_of_nonpos (nn b none) mem
    | some j =>
      have := (valid.1 j).1
      change S.layer b = S.layer j+1 at le
      omega
  have pos: ∀ i, 0 ≤ F i (some b)*(p i (some b)-c) := by
    intro i
    by_cases h: F i (some b) = 0
    · simp [h]
    exact mul_nonneg (nn i _) (sub_nonneg.mpr (edge i _ h).2.2.1)
  have pay: S.x b + (∑ i, F i (some b)*(p i (some b)-c)) +
      (∑ i, F i (some b))*c ≤ 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    linarith only [base]
  have neg: c ≤ 0 := by
    by_contra ng
    have posc := lt_of_not_ge ng
    have a := sum_nonneg (s := univ) (fun i _ => pos i)
    have g := mul_nonneg (sum_nonneg (s := univ) (fun i _ => nn i (some b))) posc.le
    have h: S.x b > 0 := by dsimp only [c] at posc; linarith
    linarith only [pay,a,g,h]
  have big: ∀ i, F i (some b) ≤ w i := by
    intro i
    rw [hw]
    have aux: ∀ j, 0 ≤ if S.layer j = 1 then F i (some j) else 0 :=
      fun j => by split; exact nn _ _; exact le_rfl
    simpa only [hb,if_true] using single_le_sum (f := fun j =>
      if S.layer j = 1 then F i (some j) else 0) (fun j _ => aux j) (mem_univ b)
  let e := fun i => w i*c + F i (some b)*(p i (some b)-c)
  refine ⟨e,?_,?_,?_⟩
  · intro i
    dsimp only [e]
    rw [hz,hw,sum_mul]
    have r: F i (some b)*(p i (some b)-c) =
        ∑ j, if j = b then F i (some j)*(p i (some j)-c) else 0 := by simp
    rw [r,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases je: j = b
    · subst j
      simp only [hb,if_true]
      exact le_of_eq (by ring)
    rw [if_neg je,add_zero]
    by_cases hj: S.layer j = 1
    · simp only [hj,if_true]
      by_cases zero: F i (some j) = 0
      · simp [zero]
      exact mul_le_mul_of_nonneg_left ((edge i _ zero).2.2.2.trans (far j hj je)) (nn _ _)
    simp [hj]
  · intro i
    have hi: F i (some b)*(p i (some b)-c) ≤ F i (some b) := by
      by_cases h: F i (some b) = 0
      · simp [h]
      have m: p i (some b) ≤ S.x b+1/2 := (edge i _ h).2.2.2
      have l: p i (some b)-c ≤ 1 := by dsimp [c]; linarith
      simpa only [mul_one] using mul_le_mul_of_nonneg_left l (nn i (some b))
    dsimp only [e,c] at *
    rw [abs_le]
    constructor <;> linarith [pos i,big i]
  · dsimp only [e]
    rw [sum_add_distrib,← sum_mul]
    have mul := mul_le_mul_of_nonpos_right (sum_le_sum (s := univ) fun i _ => big i) neg
    linarith only [pay,mul]
end

set_option maxHeartbeats 1300000 in
/-- Removing the complete first row leaves a flow network. Zero levels
are unused labels. Every test with nonnegative terminal rates passes
at the old target position, with a single absolute deviation charge. -/
lemma collapse (S: Stack N) (bal: IsBalanced S)
    (u: Fin N) (above: 1 < S.layer u)
    (b: Fin N) (hb: S.layer b = 1) (right: ∀ j, S.layer j = 1 → S.x j ≤ S.x b) :
    let L := fun i => S.layer i - 1
    ∃ (R: Fin N → Fin N → Prop) (f: Fin N → Option (Fin N) → ℝ),
      0 < L u ∧ (∀ i, L i < N) ∧
      (∀ i j, i ≠ j → 0 < L i → L i = L j → R i j ∨ R j i) ∧
      (∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i)) ∧
      ∀ (a: Fin N → Option (Fin N) → ℝ) (l: Fin N → ℝ) (s: Fin N → Fin N → ℝ) (t:ℝ),
        (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
        (∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
          (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
        t*S.x u ≤ (∑ i, ((∑ j, f i j * |a i j-l i|/2) +
          (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
          ∑ i, f i none * |a i none-t/(1+∑ j, f j none)|/2 := by
  intro L
  obtain ⟨valid,F,p,nn,edge,mass,torque⟩ := bal
  let R := fun i j => S.layer i = S.layer j ∧ S.x i + 1 ≤ S.x j
  let w := fun i => ∑ j, if S.layer j = 1 then F i (some j) else 0
  let z := fun i => ∑ j, if S.layer j = 1 then F i (some j)*p i (some j) else 0
  let f := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (w i) (fun k => if S.layer k = 1 then 0 else F i (some k))
  let m := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (z i) (fun k => if S.layer k = 1 then 0 else F i (some k)*p i (some k))
  have wnn: ∀ i, 0 ≤ w i := by
    intro i
    exact sum_nonneg fun j _ => by split; exact nn _ _; exact le_rfl
  have g: ∀ i, ∑ j, f i j = ∑ j, F i (some j) :=
    regroup S.layer F f (fun _ => rfl) (fun _ _ => rfl)
  have q: ∀ i, ∑ j, m i j = ∑ j, F i (some j) * p i (some j) :=
    regroup S.layer (fun i j => F i j*p i j) m (fun _ => rfl) (fun _ _ => rfl)
  have lowest: ∀ i, S.layer i = 1 → ∀ j, F i (some j) = 0 := by
    intro i hi j
    by_contra nz
    have := (valid.1 j).1
    have e: S.layer i = S.layer j+1 := (edge _ _ nz).1
    omega
  have top: ∀ i, S.layer i ≠ 1 → F i none = 0 := by
    intro i hi
    by_contra nz
    exact hi (edge _ _ nz).1
  refine ⟨R,f,by dsimp only [L]; omega,?_,?_,?_,?_,?_⟩
  · intro i
    have := valid.1 i
    dsimp only [L]
    omega
  · intro i j ne pos same
    have li := valid.1 i
    have lj := valid.1 j
    dsimp only [L] at same pos
    have ll: S.layer i = S.layer j := by omega
    have h := valid.2 i j ne ll
    unfold R
    rcases le_total (S.x i) (S.x j) with lt|lt
    · rw [abs_of_nonpos (sub_nonpos.mpr lt)] at h
      exact Or.inl ⟨ll,by linarith⟩
    rw [abs_of_nonneg (sub_nonneg.mpr lt)] at h
    exact Or.inr ⟨ll.symm,by linarith⟩
  · intro i j
    cases j with
    | none =>
      refine ⟨wnn i,fun nz => ⟨?_,Or.inl rfl⟩⟩
      have l: S.layer i = 2 := by
        by_contra no
        apply nz
        change w i = 0
        apply sum_eq_zero
        intro j _
        split
        · rename_i h
          by_contra e
          have a: S.layer i = S.layer j+1 := (edge _ _ e).1
          omega
        · rfl
      simp only [L,l,supportLayer]
    | some j =>
      dsimp only [f,Option.elim_some]
      by_cases hj: S.layer j = 1
      · simp [hj]
      rw [if_neg hj]
      refine ⟨nn _ _,fun h => ⟨?_,Or.inr ?_⟩⟩
      · have d: S.layer i = S.layer j+1 := (edge _ _ h).1
        have := (valid.1 j).1
        simp only [supportLayer,L]
        omega
      · have := (valid.1 j).1
        simp only [supportLayer,L]
        omega
  · intro i
    rw [g]
    by_cases h: S.layer i = 1
    · simp [f,L,h,lowest i h]
    have a: L i ≠ 0 := by have := (valid.1 i).1; dsimp only [L]; omega
    have e := mass i
    rw [Fintype.sum_option,top i h,zero_add] at e
    simpa only [f,Option.elim_some,if_neg h,if_neg a] using e
  intro a l s t ta side tp div
  have out0: ∀ i j, |F i j*S.x i - F i j*p i j| ≤ F i j/2 := by
    intro i j
    by_cases h: F i j = 0
    · simp [h]
    exact (arm_iff _ (lt_of_le_of_ne (nn _ _) (Ne.symm h)) _ _).mpr (edge i j h).2.1
  have out: ∀ i j, |f i j*S.x i-m i j| ≤ f i j/2 := by
    intro i j
    cases j with
    | none =>
      change |w i*S.x i-z i| ≤ w i/2
      apply aggregate
      intro j
      split
      · exact out0 i _
      · simp
    | some j =>
      by_cases h: S.layer j = 1
      · simp [f,m,h]
      simpa only [f,m,Option.elim_some,if_neg h] using out0 i (some j)
  have inc: ∀ i k, |m k (some i)-f k (some i)*S.x i| ≤ f k (some i)/2 := by
    intro i k
    by_cases hi: S.layer i = 1
    · simp [f,m,hi]
    simp only [f,m,Option.elim_some,if_neg hi]
    by_cases nz: F k (some i) = 0
    · simp [nz]
    rw [abs_sub_comm]
    exact (arm_iff _ (lt_of_le_of_ne (nn _ _) (Ne.symm nz)) _ _).mpr (edge k _ nz).2.2
  have eq: ∀ i, (∑ j, (f i j*S.x i-m i j)) +
      (∑ k, (m k (some i)-f k (some i)*S.x i)) = 0 := by
    intro i
    rw [sum_sub_distrib,← sum_mul,g,q]
    by_cases hi: S.layer i = 1
    · simp [f,m,hi,lowest i hi]
    have e := mass i
    have h := torque i
    simp only [Fintype.sum_option,top i hi,zero_mul,zero_add] at e h
    simp only [f,m,Option.elim_some,if_neg hi,sum_sub_distrib,← sum_mul,e,h]
    ring
  obtain ⟨e,he,bound,room⟩ := capped valid nn edge torque b hb right w z
    (fun _ => rfl) (fun _ => rfl)
  have pw := add_pos_of_pos_of_nonneg (zero_lt_one: (0:ℝ) < 1)
    (sum_nonneg (s := univ) (fun i _ => wnn i))
  refine (floating f R u S.x m (fun _ _ h => h.2) out inc eq a l s t side div).trans
    (add_le_add le_rfl ?_)
  exact clip w z e (S.x b) pw he bound room (fun i => a i none) ta t tp
    (total_rate f a s u t div)

/-- An aligned tower arranged so that its base alone attains the largest
possible reach of any block on the table. -/
lemma tower (hN: 0 < N): ∃ T: Stack N, IsBalanced T ∧ HasSingleBase T ∧
    1 - (1/2)/(N:ℝ) ≤ overhang hN T := by
  let δ:ℝ := (1/2)/(N:ℝ)
  let L: Fin N → ℕ := fun i => i.val+1
  let x: Fin N → ℝ := fun i => if i.val = 0 then 1/2-δ else -δ
  let F: Fin N → Option (Fin N) → ℝ :=
    fun i j => if supportLayer L j = i.val then (N:ℝ) - i.val else 0
  let p: Fin N → Option (Fin N) → ℝ := fun _ j => j.elim 0 (fun _ => -δ)
  let b: Fin N := ⟨0,hN⟩
  have pos: 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have dp: 0 ≤ δ := div_nonneg (by norm_num) pos.le
  have dh: δ ≤ 1/2 := by
    have e: (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [show δ=(1/2)/(N:ℝ) by rfl,div_le_iff₀ pos]
    linarith
  have pay: (N:ℝ)*δ = 1/2 := mul_div_cancel₀ _ pos.ne'
  have prev (i: Fin N): ∑ j, F i j = (N:ℝ)-i.val := by
    obtain ⟨j,e⟩: ∃ j, supportLayer L j = i.val := by
      by_cases h: i.val = 0
      · exact ⟨none,h.symm⟩
      exact ⟨some ⟨i.val-1,by omega⟩,by simp [supportLayer,L]; omega⟩
    rw [sum_eq_single j]
    · simp [F,e]
    · intro k _ h
      exact if_neg fun a => h (by
        have b1 := a.trans e.symm
        cases j <;> cases k <;> simp [supportLayer,L,Fin.ext_iff] at b1 ⊢; omega)
    simp
  have inc (i: Fin N): ∑ k, F k (some i) = (N:ℝ)-i.val-1 := by
    by_cases h: i.val+1 < N
    · let j: Fin N := ⟨i.val+1,h⟩
      rw [sum_eq_single j]
      · simp [F,supportLayer,L,j]
        ring
      · intro k _ e
        exact if_neg fun a => e (Fin.ext a.symm)
      simp
    have e: N = i.val+1 := by omega
    rw [sum_eq_zero]
    · have h1 := congrArg (fun k:ℕ => (k:ℝ)) e
      simp only [Nat.cast_add,Nat.cast_one] at h1
      linarith
    intro k _
    exact if_neg (by simp only [supportLayer,L]; omega)
  have interval (i: Fin N): -δ ∈ supportInterval x (some i) := by
    change x i - 1/2 ≤ -δ ∧ -δ ≤ x i + 1/2
    unfold x
    split <;> constructor <;> linarith
  refine ⟨⟨x,L⟩,⟨⟨fun i => ⟨Nat.succ_pos _,i.isLt⟩,?_⟩,F,p,?_,?_,?_,?_⟩,
    ⟨b,rfl,?_⟩,?_⟩
  · intro i j ne e
    exact (ne (Fin.ext (Nat.succ.inj e))).elim
  · intro i j
    unfold F
    split
    · exact sub_nonneg.mpr (Nat.cast_le.mpr i.isLt.le)
    exact le_rfl
  · intro i j h
    have e: supportLayer L j = i.val := by
      by_contra ng
      exact h (if_neg ng)
    refine ⟨congrArg Nat.succ e.symm,?_⟩
    cases j with
    | none =>
      have k: i.val = 0 := e.symm
      refine ⟨?_,(show (0:ℝ) ≤ 0 from le_rfl)⟩
      change x i - 1/2 ≤ 0 ∧ 0 ≤ x i + 1/2
      rw [show x i = 1/2-δ from if_pos k]
      constructor <;> linarith
    | some j => exact ⟨interval i,interval j⟩
  · intro i
    rw [prev,inc]
    ring
  · intro i
    change (∑ j, F i j * p i j) = x i + ∑ k, F k (some i) * (-δ)
    rw [← sum_mul,inc]
    by_cases h: i.val = 0
    · have e (k: Fin N): F i (some k) = 0 := by simp [F,supportLayer,L,h]
      simp only [Fintype.sum_option,p,Option.elim_none,Option.elim_some,e,mul_zero,
        zero_mul,sum_const_zero,add_zero,x,h,if_true,Nat.cast_zero]
      linarith
    have e: F i none = 0 := if_neg (Ne.symm h)
    have m := prev i
    rw [Fintype.sum_option,e,zero_add] at m
    simp only [Fintype.sum_option,p,Option.elim_none,Option.elim_some,mul_zero,
      zero_add,← sum_mul,m,x,if_neg h]
    ring
  · intro i h
    exact Fin.ext (Nat.succ.inj h)
  · refine le_trans ?_ (le_sup' (fun i => x i+1/2) (mem_univ b))
    change 1-δ ≤ x b+1/2
    rw [show x b = 1/2-δ from if_pos rfl]
    linarith

lemma base_reach {N:ℕ} (hN: 0 < N) (S: Stack N) (good: IsBalanced S)
    (u: Fin N) (hu: S.layer u = 1) :
    S.x u + 1/2 ≤ 1 - (1/2)/(N:ℝ) := by
  obtain ⟨valid,F,p,nn,edge,mass,torque⟩ := good
  have act: ∀ j, F u (some j) = 0 := by
    intro j
    by_contra ng
    have d: S.layer u = S.layer j+1 := (edge _ _ ng).1
    have := (valid.1 j).1
    omega
  have total: ∑ i, F i none = (N:ℝ) := by
    have h := sum_congr (s₁ := univ) rfl (fun i _ => mass i)
    simp only [Fintype.sum_option,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one] at h
    have sw: (∑ i, ∑ j, F j (some i)) = ∑ i, ∑ j, F i (some j) := sum_comm
    rw [sw] at h
    exact add_right_cancel h
  have lim: F u none ≤ (N:ℝ) := total ▸
    single_le_sum (f := fun i => F i none) (fun i _ => nn i none) (mem_univ u)
  have w := mass u
  have t := torque u
  simp only [Fintype.sum_option,act,zero_mul,sum_const_zero,add_zero] at w t
  have low: (∑ i, F i (some u)) * (S.x u-1/2) ≤ ∑ i, F i (some u)*p i (some u) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    by_cases h: F i (some u) = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (edge i _ h).2.2.1 (nn _ _)
  have nz: F u none ≠ 0 := by
    have := sum_nonneg (s := univ) (fun i _ => nn i (some u))
    linarith
  have h: p u none ≤ 0 := (edge u none nz).2.2
  have pay: (1:ℝ)/2 ≤ (1/2 - S.x u)*F u none := by
    rw [w]
    linarith only [t,low,mul_nonpos_of_nonneg_of_nonpos (nn u none) h]
  have z: 0 ≤ 1/2-S.x u := by
    by_contra ng
    linarith only [pay,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ng) (nn u none)]
  have g: (1/2)/(N:ℝ) ≤ 1/2-S.x u :=
    (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (pay.trans (mul_le_mul_of_nonneg_left lim z))
  linarith

lemma filled_layers (L: Fin N → ℕ) (f: Fin N → Option (Fin N) → ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i)) :
    ∀ i, L i + (univ.filter fun k => L k = 0).card ≤ N := by
  let A := univ.filter fun k => ¬ L k = 0
  have lower: ∀ i, 1 < L i → ∃ j, L i = L j + 1 := by
    intro i hi
    have ne: ∑ j, f i j ≠ 0 := by
      rw [mass, if_neg (by omega: L i ≠ 0)]
      exact (add_pos_of_pos_of_nonneg zero_lt_one
        (sum_nonneg fun j _ => (contact j (some i)).1)).ne'
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero ne
    have e := ((contact i j).2 hj).1
    cases j with
    | none => simp only [supportLayer] at e; omega
    | some j => exact ⟨j,e⟩
  have covers: ∀ k, ∀ i, L i = k → range k ⊆ A.image (fun j => L j-1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i e d hd
      have hd' := mem_range.mp hd
      by_cases last: d = k
      · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,by omega⟩
      obtain ⟨j,ej⟩ := lower i (by omega)
      exact ih j (by omega) (mem_range.mpr (by omega))
  intro i
  have hi: L i ≤ A.card := by
    simpa only [card_range] using (card_le_card (covers _ i rfl)).trans card_image_le
  have eq: (univ.filter fun i => L i = 0).card + A.card = N := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => L i = 0))
  omega

lemma size_force (L: Fin N → ℕ) (f: Fin N → Option (Fin N) → ℝ)
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i)) :
    ∑ i, f i none = ((N - (univ.filter fun i => L i = 0).card:ℕ):ℝ) := by
  let A := univ.filter fun i => L i = 0
  let B := univ.filter fun i => ¬ L i = 0
  have eq: A.card + B.card = N := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => L i = 0))
  have sw: (∑ i, ∑ j, f j (some i)) = ∑ i, ∑ j, f i (some j) := sum_comm
  have c: ∑ i, (if L i = 0 then (0:ℝ) else 1) = (B.card:ℝ) := by
    have e: ∀ i, (if L i = 0 then (0:ℝ) else 1) = if ¬ L i = 0 then 1 else 0 := by
      intro i
      by_cases p: L i = 0 <;> simp [p]
    simp only [e,← sum_filter,sum_const,nsmul_eq_mul,mul_one,B]
  have h := sum_congr (s₁ := univ) rfl (fun i _ => mass i)
  simp only [Fintype.sum_option,sum_add_distrib,sw,c] at h
  have k: N - A.card = B.card := by omega
  rw [k]
  exact add_right_cancel h

section
variable {V: Type} [Fintype V]

/-- At each terminal we may use the actual first moment with any sign,
or a larger moment with a nonnegative test rate. -/
lemma terminal_lever (w m e: V → ℝ) (c x d:ℝ)
    (pos: 0 < 1+∑ i, w i)
    (interval: ∀ i, |e i-w i*c| ≤ w i/2)
    (price: c + (∑ i, e i) ≤ (1+∑ i, w i)*(x-d))
    (a: V → ℝ) (mon: ∀ i, a i*m i ≤ a i*e i)
    (t:ℝ) (tp: 0 ≤ t) (total: ∑ i, w i*a i = t) :
    (∑ i, a i*m i) ≤ (∑ i, w i*|a i-t/(1+∑ j, w j)|/2) + t*(x-d) := by
  let M := 1 + ∑ j, w j
  let r := t/M
  have nn: 0 ≤ r := div_nonneg tp pos.le
  have eq: r*M = t := div_mul_cancel₀ _ pos.ne'
  have one: ∀ i, a i*m i ≤ w i*|a i-r|/2 + r*e i + (a i-r)*w i*c := by
    intro i
    have h := one_term (a i) r (e i-w i*c) (w i) (interval i)
    linarith only [mon i,h]
  have z: (∑ i, (a i-r)*w i) = r := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum]
    rw [show (∑ i, a i*w i) = ∑ i, w i*a i from sum_congr rfl fun _ _ => mul_comm _ _,total]
    unfold M at eq
    linarith only [eq]
  have bound: r*(c+∑ i, e i) ≤ t*(x-d) := by
    have p := mul_le_mul_of_nonneg_left price nn
    rw [← mul_assoc r (1+∑ i, w i) (x-d),eq] at p
    exact p
  have h := sum_le_sum (s := univ) (fun i _ => one i)
  simp only [sum_add_distrib,← mul_sum,← sum_mul,z] at h
  change _ ≤ (∑ i, w i*|a i-r|/2) + _
  linarith only [h,bound]

lemma priced [DecidableEq V] (f: V → Option V → ℝ) (R: V → V → Prop) (u: V) (d:ℝ)
    (nn: ∀ i j, 0 ≤ f i j)
    (x: V → ℝ) (m: V → Option V → ℝ)
    (order: ∀ i j, R i j → x i + 1 ≤ x j)
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (e: V → ℝ) (c:ℝ)
    (interval: ∀ i, |e i-f i none*c| ≤ f i none/2)
    (price: c + (∑ i, e i) ≤ (1+∑ i, f i none)*(x u-d))
    (a: V → Option V → ℝ) (l: V → ℝ) (s: V → V → ℝ) (t:ℝ)
    (mon: ∀ i, a i none*m i none ≤ a i none*e i)
    (ss: ∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j))
    (tp: 0 ≤ t)
    (div: ∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) :
    t*d ≤ (∑ i, ((∑ j, f i j * |a i j-l i|/2) +
      (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
      ∑ i, f i none * |a i none-t/(1+∑ j, f j none)|/2 := by
  have h := floating f R u x m order out inc eq a l s t ss div
  have p := terminal_lever (fun i => f i none) (fun i => m i none) e c (x u) d
    (add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun i _ => nn i none))) interval price
    (fun i => a i none) mon t tp (total_rate f a s u t div)
  linarith only [h,p]
end

section
variable {V: Type} [Fintype V] [DecidableEq V]

/-- The nonnegative test is exactly the one-sided relaxation in which
all terminal pressures are at most 1/2, but the portion to the left of
-1/2 is charged at -1/2. All moments are unnormalized. -/
lemma free_criterion (f: V → Option V → ℝ) (nn: ∀ i j, 0 ≤ f i j)
    (R: V → V → Prop) (u: V) (d:ℝ) :
    ( ∀ (a: V → Option V → ℝ) (l: V → ℝ) (s: V → V → ℝ) (t:ℝ),
      (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
      (∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
      t*d ≤ (∑ i, ((∑ j, f i j * |a i j-l i|/2) +
        (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
          ∑ i, f i none * |a i none-t/(1+∑ j, f j none)|/2) ↔
    ∃ (x: V → ℝ) (m: V → Option V → ℝ), (1+∑ j, f j none)*d + (∑ i, max (m i none) (-(f i none/2))) ≤ (1+∑ j, f j none)*x u ∧
      (∀ i j, R i j → x i + 1 ≤ x j) ∧ (∀ i, m i none ≤ f i none/2) ∧
      (∀ i j, |f i j*x i - m i j| ≤ f i j/2) ∧
      (∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2) ∧
      ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0 := by
  constructor
  · exact price_moments f nn (fun i => f i none) (fun i => nn i none) R u d
  rintro ⟨x,m,hd,order,floor,out,inc,eq⟩ a l s t ta side tp div
  let e := fun i => max (m i none) (-(f i none/2))
  have interval: ∀ i, |e i-f i none*0| ≤ f i none/2 := by
    intro i
    rw [mul_zero,sub_zero,abs_le]
    have := nn i none
    exact ⟨le_max_right _ _,max_le (floor i) (by linarith)⟩
  have room: 0 + (∑ i, e i) ≤ (1+∑ i, f i none)*(x u-d) := by
    unfold e
    linarith only [hd]
  exact priced f R u d nn x m order out inc eq e 0 interval room a l s t
    (fun i => mul_le_mul_of_nonneg_left (le_max_left _ _) (ta i)) side tp div
end

section
variable {V: Type} [Fintype V]

/-- If all terminals fit in a common unit interval the sign restriction is
irrelevant. The centre of that interval may be to the left of the origin. -/
lemma move_cap (w m: V → ℝ)
    (nn: ∀ i, 0 ≤ w i) (null: ∀ i, w i = 0 → m i = 0)
    (upper: ∀ i, m i ≤ w i/2)
    (short: ∀ i j, w i ≠ 0 → w j ≠ 0 → m i/w i ≤ m j/w j + 1) :
    ∃ c:ℝ, c ≤ 0 ∧ ∀ i, |m i - w i*c| ≤ w i/2 := by
  classical
  by_cases live: (univ.filter fun i => w i ≠ 0).Nonempty
  · obtain ⟨i,hi,top⟩ := exists_max_image _ (fun j => m j/w j) live
    have wi := (mem_filter.mp hi).2
    have pos := lt_of_le_of_ne (nn i) (Ne.symm wi)
    have h: m i / w i ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith only [upper i])
    refine ⟨m i/w i-1/2, by linarith,?_⟩
    intro j
    by_cases hj: w j = 0
    · simp [hj,null j hj]
    have pj := lt_of_le_of_ne (nn j) (Ne.symm hj)
    have tl: m j / w j ≤ m i / w i := top j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    have bl: m i / w i-1 ≤ m j / w j := by linarith only [short i j wi hj]
    have a := (le_div_iff₀ pj).mp bl
    have b := (div_le_iff₀ pj).mp tl
    rw [abs_le]
    constructor <;> linarith only [a,b]
  refine ⟨0,le_rfl,?_⟩
  intro i
  have h: w i = 0 := by
    by_contra ng
    exact live ⟨i,mem_filter.mpr ⟨mem_univ _,ng⟩⟩
  simp [h,null i h]
end

set_option maxHeartbeats 1300000 in
/-- Restrict to a union of components above the cut at r.
Any of the other labels can optionally be kept as isolated terminals. -/
lemma mask
    (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (r:ℕ) (S C: Finset (Fin N)) (b:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (hr: 0 < r) (cut: ∀ i ∈ S, r ≤ L i)
    (closed: ∀ i j, r ≤ L j → f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S)) :
    let K := fun i => if i ∈ S then L i - r + 1 else if i ∈ C then 1 else 0
    ∃ (g n: Fin N → Option (Fin N) → ℝ) (y: Fin N → ℝ),
      (∀ i ∈ S, y i = x i) ∧ (∀ i, i ∉ S → y i ≤ b) ∧
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        K i = supportLayer K j + 1 ∧ (j = none ∨ 0 < supportLayer K j))) ∧
      (∀ i, ∑ j, g i j = (if K i = 0 then 0 else 1) + ∑ k, g k (some i)) ∧
      (∀ i j, |g i j*y i - n i j| ≤ g i j/2) ∧
      (∀ i k, |n k (some i) - g k (some i)*y i| ≤ g k (some i)/2) ∧
      (∀ i, (∑ j, (g i j*y i-n i j)) + (∑ k, (n k (some i) - g k (some i)*y i)) = 0) ∧
      (∀ i j, i ≠ j → 0 < K i → K i = K j → 1 ≤ |y i-y j|) ∧
      (∀ i, g i none = if i ∈ S then (if L i = r then ∑ j, f i j else 0)
          else if i ∈ C then 1 else 0) ∧
      (∀ i, n i none = if i ∈ S then (if L i = r then ∑ j, m i j else 0)
          else g i none*y i) := by
  intro K
  obtain ⟨l,hl⟩ := (univ.image x).bddBelow
  let c := min l b
  let y := fun i: Fin N => if i ∈ S then x i else c-1-(i.val:ℝ)
  have old: ∀ i ∈ S, y i = x i := fun i hi => if_pos hi
  have far (i) (hi: i ∉ S): y i+1 ≤ c := by
    simp only [y,if_neg hi]
    linarith only [Nat.cast_nonneg (α := ℝ) i.val]
  have low (i): c ≤ x i := (min_le_left _ _).trans (hl (mem_image_of_mem x (mem_univ i)))
  let g: Fin N → Option (Fin N) → ℝ := fun i j =>
    Option.elim j (if i ∈ S then (if L i = r then ∑ j, f i j else 0)
          else if i ∈ C then 1 else 0) fun k => if k ∈ S then f i (some k) else 0
  let n: Fin N → Option (Fin N) → ℝ := fun i j =>
    Option.elim j (if i ∈ S then (if L i = r then ∑ j, m i j else 0)
          else g i none*y i) fun k => if k ∈ S then m i (some k) else 0
  have fn (i): g i none = if i ∈ S then (if L i = r then ∑ j, f i j else 0)
          else if i ∈ C then 1 else 0 := rfl
  have mn (i): n i none = if i ∈ S then (if L i = r then ∑ j, m i j else 0)
          else g i none*y i := rfl
  have fs (i j): g i (some j) = if j ∈ S then f i (some j) else 0 := rfl
  have ms (i j): n i (some j) = if j ∈ S then m i (some j) else 0 := rfl
  have zero (i j) (z: f i j = 0): m i j = 0 := by simpa [z] using out i j
  have lev (i j) (nz: f i (some j) ≠ 0): L i = L j+1 := ((contact i (some j)).2 nz).1
  have tgt (i j) (nz: f i (some j) ≠ 0): j ∈ S ↔ i ∈ S ∧ r < L i := by
    have := lev i j nz
    constructor
    · intro hj
      have h := cut j hj
      exact ⟨(closed i j h nz).mpr hj,by omega⟩
    rintro ⟨hi,h⟩
    exact (closed i j (by omega) nz).mp hi
  have fkey (i j): g i (some j) = if i ∈ S ∧ r < L i then f i (some j) else 0 := by
    by_cases z: f i (some j) = 0
    · simp [fs,z]
    simp only [fs,tgt i j z]
  have mkey (i j): n i (some j) = if i ∈ S ∧ r < L i then m i (some j) else 0 := by
    by_cases z: f i (some j) = 0
    · simp [ms,zero _ _ z]
    simp only [ms,tgt i j z]
  have off (i) (hi: r < L i): f i none = 0 := by
    by_contra ng
    have h := ((contact i none).2 ng).1
    simp only [supportLayer] at h
    omega
  have nan (i): 0 ≤ g i none := by
    rw [fn]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact sum_nonneg fun j _ => (contact i j).1
  refine ⟨g,n,y,old,fun i hi => by linarith only [far i hi,show c ≤ b from min_le_right _ _],
    ?_,?_,?_,?_,?_,?_,fn,mn⟩
  · intro i j
    cases j with
    | none =>
      refine ⟨nan i,fun nz => ⟨?_,Or.inl rfl⟩⟩
      rw [fn] at nz
      simp only [K,supportLayer]
      split_ifs at nz ⊢ <;> first | contradiction | omega
    | some j =>
      rw [fs]
      split
      · rename_i hj
        refine ⟨(contact i _).1,fun nz => ?_⟩
        have hi := ((tgt i j nz).mp hj).1
        have := lev i j nz
        have := cut j hj
        simp only [K,supportLayer,if_pos hi,if_pos hj]
        exact ⟨by omega,Or.inr (by omega)⟩
      exact ⟨le_rfl,fun nz => (nz rfl).elim⟩
  · intro i
    rw [Fintype.sum_option,fn]
    by_cases hi: i ∈ S
    · have h := cut i hi
      have pos: L i ≠ 0 := by omega
      have nz: K i ≠ 0 := by simp [K,hi]
      rcases eq_or_lt_of_le h with eq|lt
      · simp only [if_pos hi,if_pos eq.symm,fkey i,if_neg (show ¬ (i ∈ S ∧ r < L i) by omega),
          sum_const_zero,add_zero,fs,mass,if_neg pos,if_neg nz]
      have bal := mass i
      rw [Fintype.sum_option,off i lt,if_neg pos] at bal
      simp only [if_pos hi,if_neg lt.ne',fkey i,if_pos (And.intro hi lt),if_neg nz,fs]
      exact bal
    simp [fkey i,hi,fs,K]
  · intro i j
    cases j with
    | none =>
      rw [mn]
      by_cases hi: i ∈ S
      · simp only [if_pos hi,fn,old i hi]
        split
        · rw [sum_mul,← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans ?_
          rw [div_eq_mul_inv,sum_mul]
          exact sum_le_sum fun j _ => by simpa only [div_eq_mul_inv] using out i j
        simp
      simp only [if_neg hi,sub_self,abs_zero]
      exact div_nonneg (nan i) (by norm_num)
    | some j =>
      by_cases hi: i ∈ S
      · simp only [mkey,fkey,old i hi]
        split
        · exact out i _
        simp
      simp [fkey i,mkey i,hi]
  · intro i k
    by_cases hi: i ∈ S
    · simpa only [ms,fs,if_pos hi,old i hi] using inc i k
    simp [ms,fs,hi]
  · intro i
    rw [Fintype.sum_option,mn]
    by_cases hi: i ∈ S
    · have h := cut i hi
      rcases eq_or_lt_of_le h with eq'|lt
      · simp only [if_pos hi,if_pos eq'.symm,fn,mkey i,fkey i,if_neg
          (show ¬(i ∈ S ∧ r < L i) by omega),old i hi,ms,fs,zero_mul,sub_self,
          sum_const_zero,add_zero]
        simpa only [sum_sub_distrib,← sum_mul] using eq i
      have bal := eq i
      rw [Fintype.sum_option,off i lt,zero i _ (off i lt)] at bal
      simp only [if_pos hi,fn,if_neg lt.ne',mkey i,fkey i,if_pos (And.intro hi lt),
        old i hi,ms,fs]
      exact bal
    simp [fkey i,mkey i,ms,fs,hi]
  intro i j ne ki e
  by_cases hi: i ∈ S
  · rw [old i hi]
    by_cases hj: j ∈ S
    · rw [old j hj]
      have := cut i hi
      have := cut j hj
      simp only [K,if_pos hi,if_pos hj] at e
      exact apart i j ne (by omega) (by omega)
    exact le_trans (by linarith only [low i,far j hj]: 1 ≤ x i-y j) (le_abs_self _)
  by_cases hj: j ∈ S
  · rw [old j hj]
    exact le_trans (by linarith only [far i hi,low j]: 1 ≤ -(y i-x j)) (neg_le_abs _)
  have h: (1:ℝ) ≤ |(j.val:ℝ)-(i.val:ℝ)| := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with l|l
    · exact le_trans (le_sub_iff_add_le'.mpr (by exact_mod_cast (show i.val+1 ≤ j.val by omega))) (le_abs_self _)
    have h: (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
    exact le_trans (by linarith only [h]: 1 ≤ -((j.val:ℝ)-(i.val:ℝ))) (neg_le_abs _)
  simpa only [y,if_neg hi,if_neg hj,sub_sub_sub_cancel_left] using h

set_option maxHeartbeats 1300000 in
/-- Test the actual connected part at any affordable size k.
A spare label kept in the graph counts in the denominator even
when it is not connected to the specified target. -/
lemma remount
    (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (r:ℕ) (S: Finset (Fin N)) (b:ℝ)
    (u: Fin N) (k:ℕ) (d:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (hr: 0 < r) (cut: ∀ i ∈ S, r ≤ L i)
    (closed: ∀ i j, r ≤ L j → f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S))
    (live: u ∈ S) (small: S.card ≤ k) (big: k ≤ N)
    (top: ∀ i ∈ S, L i = r → (∑ j, m i j) ≤ (∑ j, f i j)*(b+1))
    (p: (1+(k:ℝ))*(x u-d-b) ≥ 1/2+
      (∑ i ∈ S, if L i = r then max ((∑ j, m i j)-(∑ j, f i j)*b) 0 else 0)) :
    ∃ (K: Fin N → ℕ) (R: Fin N → Fin N → Prop) (g: Fin N → Option (Fin N) → ℝ),
      N - (univ.filter fun i => K i = 0).card = k ∧ 0 < K u ∧ K u = L u - r + 1 ∧
      (∀ i j, i ≠ j → 0 < K i → K i = K j → R i j ∨ R j i) ∧
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        K i = supportLayer K j + 1 ∧ (j = none ∨ 0 < supportLayer K j))) ∧
      (∀ i, ∑ j, g i j = (if K i = 0 then 0 else 1) + ∑ k, g k (some i)) ∧
      ∀ (a: Fin N → Option (Fin N) → ℝ) (l: Fin N → ℝ) (s: Fin N → Fin N → ℝ) (t:ℝ),
        (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
        (∀ i, (∑ j, g i j * a i j) - (∑ k, g k (some i) * a k (some i)) +
          (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
        t*d ≤ (∑ i, ((∑ j, g i j * |a i j-l i|/2) +
          (∑ k, g k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
            ∑ i, g i none * |a i none-t/(1+∑ j, g j none)|/2 := by
  obtain ⟨C,sub,_,num⟩ := exists_subsuperset_card_eq (subset_univ S) small (by simpa using big)
  let K := fun i => if i ∈ S then L i - r + 1 else if i ∈ C then 1 else 0
  obtain ⟨g,n,y,old,far,ct,ma,no,ni,ne,sep,bot,bo⟩ :=
    mask L f m x r S C b contact mass out inc eq apart hr cut closed
  have act: (univ.filter fun i => K i = 0) = Cᶜ := by
    ext i
    by_cases hi: i ∈ S
    · simp [K,hi,sub hi]
    simp [K,hi]
  have size: N-(univ.filter fun i => K i = 0).card = k := by
    rw [act,card_compl,Fintype.card_fin,num]
    omega
  have same: (∑ j, g j none) = (k:ℝ) := by rw [size_force K g ma,size]
  let R := fun i j => y i+1 ≤ y j
  have ord: ∀ i j, i ≠ j → 0 < K i → K i = K j → R i j ∨ R j i := by
    intro i j ij pos e
    have gg := sep i j ij pos e
    unfold R
    rcases le_total (y i) (y j) with l | l
    · rw [abs_of_nonpos (sub_nonpos.mpr l)] at gg
      left; linarith only [gg]
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at gg
    right; linarith only [gg]
  have kl: K u = L u - r + 1 := if_pos live
  refine ⟨K,R,g,size,by omega,kl,ord,ct,ma,?_⟩
  let G := fun i => if L i = r then max ((∑ j, m i j)-(∑ j, f i j)*b) 0 else 0
  let E := fun i => g i none*b + (if i ∈ S then G i else 0)
  have pay: b+1/2+(∑ i, E i) ≤ (1+∑ j, g j none)*(y u-d) := by
    unfold E
    rw [old u live,sum_add_distrib,← sum_mul,← sum_filter,same]
    simp only [filter_mem_eq_inter,univ_inter]
    dsimp only [G]
    linarith only [p]
  have price (i): n i none ≤ E i ∧ |E i-g i none*(b+1/2)| ≤ g i none/2 := by
    have nn := (ct i none).1
    rw [bo]
    by_cases hi: i ∈ S
    · simp only [E,bot,if_pos hi,G] at nn ⊢
      by_cases e: L i = r
      · simp only [if_pos e] at nn ⊢
        have lim: max ((∑ j, m i j)-(∑ j, f i j)*b) 0 ≤ ∑ j, f i j :=
          max_le (by linarith only [top i hi e]) nn
        have a := le_max_left ((∑ j, m i j)-(∑ j, f i j)*b) 0
        have b' := le_max_right ((∑ j, m i j)-(∑ j, f i j)*b) 0
        rw [abs_le]
        constructor
        · linarith only [a]
        constructor <;> linarith only [lim,b']
      simp [e]
    simp only [E,if_neg hi,add_zero,abs_le]
    exact ⟨mul_le_mul_of_nonneg_left (far i hi) nn,by linarith only [nn],by linarith only [nn]⟩
  intro a l s t ta side tp div
  exact priced g R u d (fun i j => (ct i j).1) y n (fun _ _ h => h) no ni ne
    E (b+1/2) (fun i => (price i).2) pay a l s t
    (fun i => mul_le_mul_of_nonneg_left (price i).1 (ta i)) side tp div

/-- Clip the desired load to the range realizable by a bridge with
one block and a column. The extra label pays for both endpoints. -/
lemma balance_load (n w:ℝ) (hn: 4 ≤ n) (hw: 1 ≤ w) :
    ∃ u:ℝ, 3/2 ≤ u ∧ 2*u ≤ n-1 ∧
      (1/2)/u+(u+1/2)/n ≤ (1/2)/w+(w+1/2)/(n-1) := by
  have pn: 0 < n := by linarith
  have pm: 0 < n-1 := by linarith
  have pw: 0 < w := by linarith
  by_cases lo: w < 3/2
  · refine ⟨3/2,le_rfl,by linarith,?_⟩
    have d: 0 ≤ (n-3*w)*(3/2-w)+3*w*((w+1/2)/(n-1)) := by
      by_cases good: 3*w ≤ n
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr good) (by linarith))
          (mul_nonneg (by linarith) (div_nonneg (by linarith) pm.le))
      have h: 1/3 ≤ (w+1/2)/(n-1) := (le_div_iff₀ pm).mpr (by linarith)
      have low := mul_nonneg (show 0 ≤ n-3*w+1/2 by linarith)
        (show 0 ≤ 3/2-w by linarith)
      linarith only [low,hw,mul_le_mul_of_nonneg_left h (show 0 ≤ 3*w by linarith)]
    have id: 3*w*n*((1/2)/w+(w+1/2)/(n-1)-((1/2)/(3/2)+((3/2)+1/2)/n)) =
        (n-3*w)*(3/2-w)+3*w*((w+1/2)/(n-1)) := by
      field_simp
      ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (id.symm ▸ d)
      (mul_pos (by linarith: 0 < 3*w) pn))
  let u := min w ((n-1)/2)
  have ul: 3/2 ≤ u := le_min (le_of_not_gt lo) (by linarith)
  have uw: u ≤ w := min_le_left _ _
  have un: u ≤ (n-1)/2 := min_le_right _ _
  have up: 0 < u := by linarith
  refine ⟨u,ul,by linarith,?_⟩
  have ge: (1/2)/u + (u+1/2)/(n-1) ≤ (1/2)/w+(w+1/2)/(n-1) := by
    rcases uw.eq_or_lt with he|hl
    · rw [he]
    have eq: u = (n-1)/2 := min_eq_right (le_of_not_ge (fun h => hl.ne (min_eq_left h)))
    have mul := mul_le_mul_of_nonneg_right hw (show 0 ≤ u from up.le)
    have mm: 0 ≤ (w-u)*(2*u*w-(n-1)) :=
      mul_nonneg (sub_nonneg.mpr uw) (by linarith only [eq,mul])
    field_simp
    linarith only [mm]
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left
    (by linarith: 0 ≤ u+1/2) pm (by linarith))) ge

lemma saddle_geometry (u v:ℝ) (hu: 3/2 ≤ u) (hv: u ≤ v) :
    let a := 1 - (1/2)/u
    (2/3:ℝ) ≤ a ∧ a ≤ 1 ∧ u = a + 1/2 + (u-1)*a ∧
    |1/2-a-(v-1)*(a-1/2)| ≤ (v-1)/2 ∧
    ∃ z:ℝ, a-1 ≤ z ∧ z ≤ a ∧
      (u-1)*a + (1/2-a) = a-1/2 + (u+v-3)*z := by
  intro a
  have up: 0 < u := by linarith
  have au: a ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) up.le)
  have al: 2/3 ≤ a := by
    have := (div_le_iff₀ up).mpr (show 1/2 ≤ 1/3*u by linarith)
    unfold a
    linarith
  have ua: u*(1-a)=1/2 := by
    unfold a
    rw [sub_sub_cancel,mul_div_cancel₀ _ up.ne']
  have va: 1/2 ≤ v*(1-a) := by
    linarith only [ua,mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr au)]
  have vv: 1 ≤ v*a := by
    linarith only [ua,hu,mul_le_mul_of_nonneg_right hv (show 0 ≤ a by linarith)]
  refine ⟨al,au,by linarith only [ua],?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [va,vv]
  let C := (u-3)*a + 1
  have lo: (a-1)*(u+v-3) ≤ C := by unfold C; linarith only [hu,va]
  have hi: C ≤ a*(u+v-3) := by unfold C; linarith only [vv]
  by_cases z: u+v-3 = 0
  · rw [z,mul_zero] at lo hi
    have eq: C = 0 := le_antisymm hi lo
    refine ⟨a,by linarith,le_rfl,?_⟩
    rw [z,zero_mul]
    unfold C at eq
    linarith only [eq]
  have p: 0 < u+v-3 := lt_of_le_of_ne (by linarith) (Ne.symm z)
  refine ⟨C/(u+v-3),(le_div_iff₀ p).mpr lo,(div_le_iff₀ p).mpr hi,?_⟩
  rw [mul_div_cancel₀ _ z]
  unfold C
  ring

/-- The same incidence computation applies to loads and moments.
Labels 0,1 are the supports and label 2 is the crosspiece. -/
lemma saddle_sums (n:ℕ) (hn: 4 ≤ n) (nb: n ≤ N)
    (A B C D t:ℝ) :
    let T := fun i:ℕ => ((n - (i+1):ℕ):ℝ)
    let g: Fin N → Option (Fin N) → ℝ := fun i j =>
      Option.elim j (if i.val = 0 then A else if i.val = 1 then B else 0) fun k =>
        if k.val = 0 then (if i.val = 2 then C else 0) else
        if k.val = 1 then (if i.val = 2 then D else 0) else
        if i.val = k.val+1 then T i.val*t else 0
    (∀ i, ∑ j, g i j = if i.val = 0 then A else if i.val = 1 then B else
      if i.val = 2 then C+D else T i.val*t) ∧
    (∀ i, ∑ k, g k (some i) = if i.val = 0 then C else if i.val = 1 then D else T (i.val+1)*t) ∧
    ∑ i, g i none = A+B := by
  intro T g
  let a: Fin N := ⟨0,by omega⟩
  let b: Fin N := ⟨1,by omega⟩
  let c: Fin N := ⟨2,by omega⟩
  have two: ∀ F: Fin N → ℝ, (∀ i, 2 ≤ i.val → F i = 0) → (∑ i, F i) = F a+F b := by
    intro F off
    have ne: a ≠ b := by simp [a,b]
    have eq: ∑ i, F i = ∑ i ∈ ({a,b}: Finset (Fin N)), F i := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro i _ h
      simp only [mem_insert,mem_singleton,Fin.ext_iff,a,b] at h
      exact off i (by omega)
    rw [eq]
    simp [ne]
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [Fintype.sum_option]
    by_cases sm: i.val ≤ 2
    · have off: ∀ k: Fin N, 2 ≤ k.val → g i (some k) = 0 := by
        intro k hk
        simp [g,show k.val ≠ 0 by omega,show k.val ≠ 1 by omega,show i.val ≠ k.val+1 by omega]
      rw [two _ off]
      rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with u|u|u <;>
        simp [g,u,a,b]
    let k: Fin N := ⟨i.val-1,by omega⟩
    have ki: i.val = k.val+1 := by simp only [k]; omega
    rw [sum_eq_single_of_mem k (mem_univ k)]
    · simp [g,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega,show i.val ≠ 2 by omega,
        show k.val ≠ 0 by omega,show k.val ≠ 1 by omega,← ki]
    intro j _ hj
    have n: i.val ≠ j.val+1 := fun e => hj (Fin.ext (by omega))
    simp [g,show i.val ≠ 2 by omega,n]
  · intro i
    by_cases sm: i.val ≤ 1
    · rw [sum_eq_single_of_mem c (mem_univ c)]
      · rcases (show i.val=0 ∨ i.val=1 by omega) with u|u <;> simp [g,c,u]
      intro k _ h
      have ne: k.val ≠ 2 := fun q => h (Fin.ext q)
      rcases (show i.val=0 ∨ i.val=1 by omega) with u|u <;> simp [g,ne,u]
    have h0: i.val ≠ 0 := by omega
    have h1: i.val ≠ 1 := by omega
    by_cases z: i.val+1 < N
    · let j: Fin N := ⟨i.val+1,z⟩
      rw [sum_eq_single_of_mem j (mem_univ j)]
      · simp [g,j,h0,h1]
      intro k _ h
      simp [g,h0,h1,show k.val ≠ i.val+1 from fun e => h (Fin.ext e)]
    rw [sum_eq_zero]
    · simp [T,h0,h1,show n-(i.val+1+1)=0 by omega]
    intro k _
    simp [g,h0,h1,show k.val ≠ i.val+1 by omega]
  rw [two (fun i => g i none) (fun i h => by simp [g,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega])]
  simp [g,a,b]

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049


set_option maxHeartbeats 550000 in
lemma saddle_balance (n:ℕ) (hn: 4 ≤ n) (nb: n ≤ N)
    (u v a z:ℝ) (uv: u+v = n-1)
    (ua: u = a + 1/2 + (u-1)*a)
    (ba: (u-1)*a + (1/2-a) = a-1/2 + (u+v-3)*z) :
    let T := fun i:ℕ => ((n - (i+1):ℕ):ℝ)
    let F := fun (A B C D t:ℝ) => show Fin N → Option (Fin N) → ℝ from fun i j =>
      Option.elim j (if i.val = 0 then A else if i.val = 1 then B else 0) fun k =>
        if k.val = 0 then (if i.val = 2 then C else 0) else
        if k.val = 1 then (if i.val = 2 then D else 0) else
        if i.val = k.val+1 then T i.val*t else 0
    let L := fun i: Fin N => if i.val+1 < n then max 1 i.val else 0
    let x := fun i: Fin N => if i.val = 0 then a+1/2 else if i.val ≤ 2 then a-1/2 else z
    let g := F u v (u-1) (v-1) 1
    let m := F u 0 ((u-1)*a) (1/2-a) z
    (∀ i, ∑ j, g i j = (if L i = 0 then 0 else 1) + ∑ k, g k (some i)) ∧
    (∀ i, (∑ j, (g i j*x i-m i j)) + (∑ k, (m k (some i) - g k (some i)*x i)) = 0) ∧
    (∑ i, g i none) = u+v ∧ (∑ i, m i none) = u := by
  intro T F L x g m
  obtain ⟨go,gi,gs⟩ := saddle_sums n hn nb u v (u-1) (v-1) 1
  obtain ⟨mo,mi,ms⟩ := saddle_sums n hn nb u 0 ((u-1)*a) (1/2-a) z
  have bal: ∀ i, ∑ j, g i j = (if L i = 0 then 0 else 1) + ∑ k, g k (some i) := by
    intro i
    rw [go,gi]
    have h3: ((n-(2+1+1):ℕ):ℝ) = (n:ℝ)-4 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ 2<i.val by omega) with h|h|h|h
    · simp [L,h,show 0+1<n by omega]
    · simp [L,h,show 1+1<n by omega]
    · simp only [L,h,if_pos (show 2+1<n by omega),if_neg (by decide: (2:ℕ) ≠ 0),
        if_neg (by decide: (2:ℕ) ≠ 1), if_neg (by decide: max 1 (2:ℕ) ≠ 0),
        if_true,h3,mul_one]
      linarith only [uv]
    have no: max 1 i.val ≠ 0 := by omega
    by_cases q: i.val+1 < n
    · simp [L,q,no,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega,show i.val ≠ 2 by omega,
        Nat.cast_sub (show i.val+1 ≤ n by omega),Nat.cast_sub (show i.val+1+1 ≤ n by omega)]
      ring
    simp [L,q,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega,show i.val ≠ 2 by omega,
      show n-(i.val+1) = 0 by omega,show n-(i.val+1+1) = 0 by omega]
  refine ⟨bal,?_,gs,by simpa only [add_zero] using ms⟩
  intro i
  simp only [sum_sub_distrib,← sum_mul]
  rw [bal i,mo,mi]
  have h3: ((n-(2+1+1):ℕ):ℝ) = u+v-3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
    linarith only [uv]
  rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ 2<i.val by omega) with h|h|h|h
  · simp [L,x,h,show 0+1<n by omega]
    linarith only [ua]
  · simp [L,x,h,show 1+1<n by omega]
    ring
  · simp [L,x,h,show 2+1<n by omega,h3]
    linarith only [ba]
  have e: (if L i = 0 then (0:ℝ) else 1) + ∑ k, g k (some i) = T i.val*1 := by
    rw [← bal i,go]
    simp [show i.val ≠ 0 by omega,show i.val ≠ 1 by omega,show i.val ≠ 2 by omega,T]
  rw [e,gi]
  simp [x,T,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega,show i.val ≠ 2 by omega,not_le.mpr h]

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049


set_option maxHeartbeats 850000 in
lemma saddle_contact (n:ℕ) (hn: 4 ≤ n) (_nb: n ≤ N)
    (u v a z:ℝ) (hu: 3/2 ≤ u) (hv: u ≤ v)
    (al: 2/3 ≤ a) (ar: a ≤ 1) (zl: a-1 ≤ z) (zr: z ≤ a)
    (left: |1/2-a-(v-1)*(a-1/2)| ≤ (v-1)/2) :
    let T := fun i:ℕ => ((n - (i+1):ℕ):ℝ)
    let F := fun (A B C D t:ℝ) => show Fin N → Option (Fin N) → ℝ from fun i j =>
      Option.elim j (if i.val = 0 then A else if i.val = 1 then B else 0) fun k =>
        if k.val = 0 then (if i.val = 2 then C else 0) else
        if k.val = 1 then (if i.val = 2 then D else 0) else
        if i.val = k.val+1 then T i.val*t else 0
    let L := fun i: Fin N => if i.val+1 < n then max 1 i.val else 0
    let x := fun i: Fin N => if i.val = 0 then a+1/2 else if i.val ≤ 2 then a-1/2 else z
    let g := F u v (u-1) (v-1) 1
    let m := F u 0 ((u-1)*a) (1/2-a) z
    ∀ i j, 0 ≤ g i j ∧
      (g i j ≠ 0 → L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)) ∧
      |g i j*x i - m i j| ≤ g i j/2 ∧
      |m i j - g i j*(Option.elim j (1/2) x)| ≤ g i j/2 := by
  intro T F L x g m i j
  have up: 0 ≤ u := by linarith only [hu]
  have vp: 0 ≤ v := by linarith only [up,hv]
  have up1: 0 ≤ u-1 := by linarith only [hu]
  have vp1: 0 ≤ v-1 := by linarith only [hu,hv]
  have hi: ∀ i: Fin N, i.val ≤ 2 → L i = max 1 i.val := by
    intro k sm
    exact if_pos (by omega)
  cases j with
  | none =>
    rcases (show i.val=0 ∨ i.val=1 ∨ 1 < i.val by omega) with h|h|h
    · simp [g,m,F,x,supportLayer,hi i (by omega),h,up,abs_le]
      repeat' apply And.intro
      all_goals linarith only [up,mul_le_mul_of_nonneg_left al up,mul_le_mul_of_nonneg_left ar up]
    · simp [g,m,F,x,supportLayer,hi i (by omega),h,vp,-abs_mul,abs_le]
      repeat' apply And.intro
      all_goals linarith only [vp,mul_le_mul_of_nonneg_left al vp,mul_le_mul_of_nonneg_left ar vp]
    simp [g,m,F,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]
  | some k =>
    rcases (show k.val=0 ∨ k.val=1 ∨ 1 < k.val by omega) with h|h|h
    · by_cases c: i.val = 2
      · simp [g,m,F,x,supportLayer,hi i (by omega),hi k (by omega),h,c,up1,abs_le]
        repeat' apply And.intro
        all_goals linarith only [up1]
      simp [g,m,F,h,c]
    · by_cases c: i.val = 2
      · have rev := left
        rw [abs_sub_comm] at rev
        simpa [g,m,F,x,supportLayer,hi i (by omega),hi k (by omega),h,c,vp1] using And.intro rev left
      simp [g,m,F,h,c]
    have k0: k.val ≠ 0 := by omega
    have k1: k.val ≠ 1 := by omega
    by_cases c: i.val = k.val+1
    · by_cases s: i.val+1 < n
      · have ii: 2 < i.val := by omega
        have pos: 0 ≤ T i.val := Nat.cast_nonneg _
        have ii': L i = i.val := by simp [L,s,max_eq_right (by omega: 1 ≤ i.val)]
        have kk: L k = k.val := by
          simp [L,show k.val+1 < n by omega,max_eq_right (by omega: 1 ≤ k.val)]
        have dz: |T i.val*z - T i.val*x k| ≤ T i.val/2 := by
          have low: x k - 1/2 ≤ z := by unfold x; split_ifs <;> first | omega | linarith only [zl]
          have high: z ≤ x k + 1/2 := by unfold x; split_ifs <;> first | omega | linarith only [zr]
          rw [abs_le]
          exact ⟨by linarith only [mul_le_mul_of_nonneg_left low pos],
            by linarith only [mul_le_mul_of_nonneg_left high pos]⟩
        have xp: x i = z := by simp [x,show i.val ≠ 0 by omega,not_le.mpr ii]
        simp only [g,m,F,Option.elim_some,if_neg k0,if_neg k1,if_pos c,mul_one,
          xp,ii',kk,supportLayer]
        exact ⟨pos,fun _ => ⟨c,Or.inr (by omega)⟩,
          by rw [sub_self,abs_zero]; exact div_nonneg pos (by norm_num), dz⟩
      have zt: T i.val = 0 := by simp [T,show n-(i.val+1)=0 by omega]
      simp only [g,m,F,Option.elim_some,if_neg k0,if_neg k1,if_pos c,zt]
      simp
    simp [g,m,F,k0,k1,c]

lemma terminal_cap (M w x m d:ℝ) (hw: 1 ≤ w) (hM: w ≤ M)
    (hc: m ≤ w/2) (ha: w*x-m ≤ (w-1)/2) (hp: M*d+m-(M-1-w)/2 ≤ M*x) :
    d ≤ 3/2-(1/2)/w-(w+1/2)/M := by
  have pw: 0 < w := by linarith
  have pm := lt_of_lt_of_le pw hM
  have c := mul_div_cancel₀ (1/2) pw.ne'
  have up: x ≤ 1 - (1/2)/w := (mul_le_mul_iff_right₀ pw).mp (by linarith only [hc,ha,c])
  refine (mul_le_mul_iff_right₀ pm).mp ?_
  linarith only [mul_le_mul_of_nonneg_left up (sub_nonneg.mpr hM),ha,hp,c,
    mul_div_cancel₀ (w+1/2) pm.ne']

lemma terminal_bound {N:ℕ} (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (u: Fin N) (d:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (price: (1+∑ j, f j none)*d + (∑ i, max (m i none) (-(f i none/2))) ≤ (1+∑ j, f j none)*x u)
    (cap: ∀ i, m i none ≤ f i none/2)
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (base: L u = 1) :
    1 ≤ f u none ∧ d ≤ 3/2-(1/2)/f u none-(f u none+1/2)/(1+∑ j, f j none) := by
  classical
  have fn: ∀ j, f u (some j) = 0 := by
    intro j
    by_contra ng
    obtain ⟨le,lo⟩ := (contact u (some j)).2 ng
    simp only [supportLayer] at le lo
    have := lo.resolve_left (by simp)
    omega
  have mn: ∀ j, m u (some j) = 0 := fun j => by simpa [fn] using out u (some j)
  have w := mass u
  simp only [Fintype.sum_option,fn,sum_const_zero,add_zero,base,one_ne_zero,if_false] at w
  have eq1 := eq u
  simp only [Fintype.sum_option,fn,mn,zero_mul,sub_self,sum_const_zero,add_zero] at eq1
  have pos: 1 ≤ f u none := by
    rw [w]
    exact le_add_of_nonneg_right (sum_nonneg fun k _ => (contact k (some u)).1)
  have force: f u none ≤ ∑ j, f j none :=
    single_le_sum (f := fun j => f j none) (fun j _ => (contact j none).1) (mem_univ u)
  refine ⟨pos,terminal_cap _ _ (x u) _ _ pos (by linarith only [force]) (cap u) ?_ ?_⟩
  · have h: (∑ k, -(f k (some u)*(1/2))) ≤ ∑ k, (m k (some u) - f k (some u)*x u) := by
      exact sum_le_sum fun k _ => by linarith only [(abs_le.mp (inc u k)).1]
    rw [sum_neg_distrib,← sum_mul] at h
    linarith only [h,eq1,w]
  have low: (∑ i, ((if i=u then m u none + f u none/2 else 0)-f i none*(1/2))) ≤
      ∑ i, max (m i none) (-(f i none/2)) := by
    refine sum_le_sum fun i _ => ?_
    by_cases h: i = u
    · rw [if_pos h,h]
      linarith only [le_max_left (m u none) (-(f u none/2))]
    rw [if_neg h]
    linarith only [le_max_right (m i none) (-(f i none/2))]
  rw [sum_sub_distrib, sum_ite_eq',if_pos (mem_univ u),← sum_mul] at low
  linarith only [low,price]

/-- A coordinate description using unnormalized contact moments,
allowing an arbitrary table endpoint P. -/
lemma move_table (L: Fin N → ℕ) (x: Fin N → ℝ)
    (F M: Fin N → Option (Fin N) → ℝ) (P:ℝ)
    (level: ∀ i, 1 ≤ L i ∧ L i ≤ N)
    (apart: ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (down: ∀ i j, 0 ≤ F i j ∧ (F i j ≠ 0 → L i = supportLayer L j + 1))
    (mass: ∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i))
    (price: ∀ i, M i none ≤ F i none*P)
    (out: ∀ i j, |F i j*x i-M i j| ≤ F i j/2)
    (inc: ∀ i k, |F k (some i)*x i-M k (some i)| ≤ F k (some i)/2)
    (eq: ∀ i, ∑ j, M i j = x i + ∑ k, M k (some i)) :
    IsBalanced (Stack.mk (fun i => x i-P) L) := by
  let p := fun i j => M i j/F i j-P
  have pm (i: Fin N) (j: Option (Fin N)): F i j*p i j = M i j-F i j*P := by
    rw [show p i j = M i j/F i j-P from rfl,mul_sub,to_contact _ _ _ (down i j).1 (out i j)]
  refine ⟨⟨level,?_⟩,F,p,fun i j => (down i j).1,?_,mass,?_⟩
  · intro i j ne e
    simpa only [sub_sub_sub_cancel_right] using apart i j ne e
  · intro i j nz
    have pos := lt_of_le_of_ne (down i j).1 (Ne.symm nz)
    refine ⟨(down i j).2 nz,?_,?_⟩
    · apply (arm_iff (F i j) pos (x i-P) (p i j)).mp
      rw [pm,mul_sub,sub_sub_sub_cancel_right]
      exact out i j
    cases j with
    | none =>
      change M i none/F i none-P ≤ 0
      exact sub_nonpos.mpr ((div_le_iff₀ pos).mpr ((price i).trans_eq (mul_comm _ _)))
    | some k =>
      apply (arm_iff (F i (some k)) pos (x k-P) (p i (some k))).mp
      rw [pm,mul_sub,sub_sub_sub_cancel_right]
      exact inc k i
  · intro i
    change (∑ j, F i j*p i j) = x i-P+∑ k, F k (some i)*p k (some i)
    simp only [pm,sum_sub_distrib,← sum_mul,eq,mass]
    ring

section
variable {V: Type}

/-- Move all pressure points up to a common lower bound, with extra
mass e at that bound. The total moment takes every intermediate value. -/
lemma move_floor (s: Finset V) (f m: V → ℝ) (e a b z:ℝ)
    (hab: a ≤ b)
    (hl: e*a + (∑ i ∈ s, max (m i) (f i*a)) ≤ z)
    (hu: z ≤ e*b + (∑ i ∈ s, max (m i) (f i*b))) :
    ∃ t ∈ Set.Icc a b, e*t + (∑ i ∈ s, max (m i) (f i*t)) = z := by
  have hc: Continuous fun t:ℝ => e*t + (∑ i ∈ s, max (m i) (f i*t)) :=
    (continuous_const.mul continuous_id).add
      (continuous_finsetSum s fun _ _ => continuous_const.max (continuous_const.mul continuous_id))
  exact intermediate_value_Icc hab hc.continuousOn ⟨hl,hu⟩

/-- A boundary block with lower resultant (v,F) must end at least at
(F+1/2)/v. The larger of this and the old endpoint b works whenever
the new block clears its neighbour. The upper pressure points then
rise to a new common threshold t. -/
lemma advance (s: Finset V) (f m: V → ℝ) (e v F a b y:ℝ)
    (nn: ∀ i ∈ s, 0 ≤ f i) (cap: ∀ i ∈ s, m i ≤ f i*b)
    (hv: 0 < v) (mass: e + (∑ i ∈ s, f i) = v-1)
    (ba: b ≤ a) (by1: b ≤ y+1)
    (lo: v*y ≤ F) (hi: F+1/2 ≤ v*(y+1))
    (space: F+1/2 ≤ v*a)
    (old: b-1/2 + e*(b-1) + (∑ i ∈ s, max (m i) (f i*(b-1))) ≤ F) :
    ∃ d t:ℝ, b ≤ d ∧ y ≤ d ∧ d ≤ a ∧ d ≤ y+1 ∧ t ∈ Set.Icc (d-1) d ∧
      d-1/2 + e*t + (∑ i ∈ s, max (m i) (f i*t)) = F := by
  let d := max b ((F+1/2)/v)
  have bd: b ≤ d := le_max_left _ _
  have md: (F+1/2)/v ≤ d := le_max_right _ _
  have yd: y ≤ d := le_trans ((le_div_iff₀ hv).mpr (by linarith only [lo])) md
  have da: d ≤ a := max_le ba ((div_le_iff₀ hv).mpr (by linarith only [space]))
  have dy: d ≤ y+1 := max_le by1 ((div_le_iff₀ hv).mpr (by linarith only [hi]))
  have eq: e*d + (∑ i ∈ s, max (m i) (f i*d)) = (v-1)*d := by
    have mp: (∑ i ∈ s, max (m i) (f i*d)) = ∑ i ∈ s, f i*d := by
      exact sum_congr rfl fun i h => max_eq_right
        ((cap i h).trans (mul_le_mul_of_nonneg_left bd (nn i h)))
    rw [mp,← sum_mul,← add_mul,mass]
  have up: F-(d-1/2) ≤ e*d + (∑ i ∈ s, max (m i) (f i*d)) := by
    rw [eq]
    linarith only [(div_le_iff₀ hv).mp md]
  have dn: e*(d-1) + (∑ i ∈ s, max (m i) (f i*(d-1))) ≤ F-(d-1/2) ∨
      F-(d-1/2) = e*d + (∑ i ∈ s, max (m i) (f i*d)) := by
    by_cases h: (F+1/2)/v ≤ b
    · left
      have hb: d = b := max_eq_left h
      rw [hb]
      linarith only [old]
    right
    have hd: d = (F+1/2)/v := max_eq_right (le_of_not_ge h)
    rw [eq]
    linarith only [(eq_div_iff hv.ne').mp hd]
  have give: ∃ t ∈ Set.Icc (d-1) d, e*t + (∑ i ∈ s, max (m i) (f i*t)) = F-(d-1/2) := by
    rcases dn with h|h
    · exact move_floor s f m e (d-1) d _ (by linarith) h up
    exact ⟨d,⟨by linarith,le_rfl⟩,h.symm⟩
  obtain ⟨t,ht,et⟩ := give
  exact ⟨d,t,bd,yd,da,dy,ht,by linarith only [et]⟩
end

section
open Finset
variable {V U: Type}

/-- Preserving the old right endpoint leaves the required half-unit of
moment at the *new* right endpoint. This also covers a split pressure. -/
lemma upper_guard (s: Finset V) (f m: V → ℝ) (b y:ℝ)
    (nn: ∀ i ∈ s, 0 ≤ f i) (arm: ∀ i ∈ s, f i*(b-1) ≤ m i)
    (cap: b ≤ y+1) (hi: (∑ i ∈ s, m i)+1/2 ≤ (∑ i ∈ s, f i)*b) :
    (∑ i ∈ s, max (m i) (f i*y))+1/2 ≤ (∑ i ∈ s, f i)*(y+1) := by
  have sm: (∑ i ∈ s, max (m i) (f i*y)) ≤
      ∑ i ∈ s, (m i + f i*(y+1-b)) := by
    refine sum_le_sum fun i hi' => max_le ?_ ?_
    · exact le_add_of_nonneg_right (mul_nonneg (nn i hi') (sub_nonneg.mpr cap))
    linarith only [arm i hi']
  rw [sum_add_distrib,← sum_mul] at sm
  linarith only [sm,hi]

/-- Sum the estimates for a nonempty family of blocks to be folded
into a new boundary block. The rightmost old block supplies half a
unit in each direction. All other blocks may use the weaker bounds. -/
lemma accumulate_guard (r: Finset U) (v D J: U → ℝ) (i: U) (e b y:ℝ)
    (hi: i ∈ r) (he: 0 ≤ e) (by1: b ≤ y+1)
    (low: ∀ j ∈ r, v j*y ≤ D j)
    (top: ∀ j ∈ r, D j ≤ v j*(y+1))
    (topi: D i+1/2 ≤ v i*(y+1))
    (bot: ∀ j ∈ r, J j + (b-1) ≤ D j)
    (boti: J i + (b-1/2) ≤ D i) :
    (e + ∑ j ∈ r, v j)*y ≤ e*y + (∑ j ∈ r, D j) ∧
    e*y + (∑ j ∈ r, D j)+1/2 ≤ (e + ∑ j ∈ r, v j)*(y+1) ∧
    b-1/2+(e+r.card-1)*(b-1)+(∑ j ∈ r, J j) ≤ e*y + (∑ j ∈ r, D j) := by
  classical
  have lo: (∑ j ∈ r, v j*y) ≤ ∑ j ∈ r, D j := sum_le_sum low
  rw [← sum_mul] at lo
  have aux1: (∑ j ∈ r, (D j + if j=i then (1/2:ℝ) else 0)) ≤
      ∑ j ∈ r, v j*(y+1) := by
    refine sum_le_sum fun j hj => ?_
    by_cases h: j=i
    · simpa [h] using topi
    simpa [h] using top j hj
  have aux2: (∑ j ∈ r, (J j + (b-1) + if j=i then (1/2:ℝ) else 0)) ≤
      ∑ j ∈ r, D j := by
    refine sum_le_sum fun j hj => ?_
    by_cases h: j=i
    · rw [h, if_pos rfl]
      linarith only [boti]
    simpa [h] using bot j hj
  simp only [sum_add_distrib, sum_ite_eq', if_pos hi, sum_const, nsmul_eq_mul,
    ← sum_mul] at aux1 aux2
  have eb: e*(b-1) ≤ e*y := mul_le_mul_of_nonneg_left (by linarith only [by1]) he
  exact ⟨by linarith only [lo], by linarith only [aux1,he], by linarith only [aux2,eb]⟩
end

section
variable {N:ℕ} {E: Type} [Fintype E]

lemma collect_flux (s t: E → Fin N) (f: E → ℝ)
    (b: Fin N) (c:ℝ) (x: Fin N → ℝ)
    (work: ∀ a: Fin N → ℝ, c*a b+(∑ e, f e*(a (s e)-a (t e))) = ∑ i, x i*a i) :
    let g := fun (i: Fin N) (j: Option (Fin N)) =>
      j.elim (if b = i then c else 0)
        (fun k => ∑ e, if s e = i ∧ t e = k then f e else 0)
    ∀ i, ∑ j, g i j = x i + ∑ k, g k (some i) := by
  intro g i
  have a := work (fun j => if j = i then 1 else 0)
  have so (e: E): (∑ k, if s e = i ∧ t e = k then f e else 0) =
      if s e = i then f e else 0 := by
    by_cases h: s e = i <;> simp [h]
  have ti (e: E): (∑ k, if s e = k ∧ t e = i then f e else 0) =
      if t e = i then f e else 0 := by
    by_cases h: t e = i <;> simp [h]
  simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at a
  simp only [g,Fintype.sum_option,Option.elim_none,Option.elim_some]
  rw [sum_comm (s := univ) (t := univ) (f := fun k e => if s e = i ∧ t e = k then f e else 0),
    sum_comm (s := univ) (t := univ) (f := fun k e => if s e = k ∧ t e = i then f e else 0)]
  simp only [so,ti]
  linarith only [a]

/-- Merge all parallel contacts of a multigraph. This includes
zero-weight terms and point contacts. -/
lemma collect_contact (s t: E → Fin N) (f m: E → ℝ) (x: Fin N → ℝ)
    (L: Fin N → ℕ)
    (phys: ∀ e, 0 ≤ f e ∧ (f e ≠ 0 → L (s e) = L (t e)+1) ∧
      |f e*x (s e)-m e| ≤ f e/2 ∧ |f e*x (t e)-m e| ≤ f e/2) (i j: Fin N) :
    let w := ∑ e, if s e = i ∧ t e = j then f e else 0
    let z := ∑ e, if s e = i ∧ t e = j then m e else 0
    0 ≤ w ∧ (w ≠ 0 → L i = L j+1) ∧ |w*x i-z| ≤ w/2 ∧ |w*x j-z| ≤ w/2 := by
  intro w z
  refine ⟨sum_nonneg fun e _ => ?_,?_,?_,?_⟩
  · split
    · exact (phys e).1
    exact le_rfl
  · intro hn
    obtain ⟨e,_,ne⟩ := exists_ne_zero_of_sum_ne_zero hn
    by_cases ok: s e = i ∧ t e = j
    · rw [if_pos ok] at ne
      simpa only [ok.1,ok.2] using (phys e).2.1 ne
    simp [ok] at ne
  · apply aggregate
    intro e
    by_cases h: s e = i ∧ t e = j
    · rw [if_pos h,if_pos h,← h.1]
      exact (phys e).2.2.1
    simp [h]
  apply aggregate
  intro e
  by_cases h: s e = i ∧ t e = j
  · rw [if_pos h,if_pos h,← h.2]
    exact (phys e).2.2.2
  simp [h]
end

section
variable {N:ℕ} {E: Type} [Fintype E]

lemma stack_edges (s t: E → Fin N) (f m: E → ℝ) (x: Fin N → ℝ)
    (L: Fin N → ℕ) (b: Fin N) (T P:ℝ)
    (layers: ∀ i, 0 < L i)
    (root: ∀ i, L i = 1 ↔ i = b)
    (sep: ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (phys: ∀ e, 0 ≤ f e ∧ (f e ≠ 0 → L (s e) = L (t e)+1) ∧
      |f e*x (s e)-m e| ≤ f e/2 ∧ |f e*x (t e)-m e| ≤ f e/2)
    (force: ∀ a: Fin N → ℝ, N*a b+(∑ e, f e*(a (s e)-a (t e))) = ∑ i, a i)
    (torque: ∀ a: Fin N → ℝ, T*a b+(∑ e, m e*(a (s e)-a (t e))) = ∑ i, x i*a i)
    (room: |N*x b-T| ≤ (N:ℝ)/2) (pay: T ≤ N*P) :
    let S := Stack.mk (fun i => x i-P) L
    IsBalanced S ∧ HasSingleBase S := by
  let G := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (if b = i then (N:ℝ) else 0)
      (fun k => ∑ e, if s e = i ∧ t e = k then f e else 0)
  let R := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (if b = i then T else 0)
      (fun k => ∑ e, if s e = i ∧ t e = k then m e else 0)
  have mass: ∀ i, ∑ j, G i j = 1 + ∑ k, G k (some i) :=
    collect_flux s t f b N (fun _ => 1) (fun a => by simpa only [one_mul] using force a)
  have moment: ∀ i, ∑ j, R i j = x i + ∑ k, R k (some i) :=
    collect_flux s t m b T x torque
  have info := collect_contact s t f m x L phys
  have down: ∀ i j, 0 ≤ G i j ∧ (G i j ≠ 0 → L i = supportLayer L j + 1) := by
    intro i j
    cases j with
    | none =>
      by_cases e: b = i
      · subst i
        simp [G,supportLayer,(root b).mpr rfl]
      simp [G,e]
    | some j => exact ⟨(info i j).1,(info i j).2.1⟩
  have size := filled_layers L G (fun i j => ⟨(down i j).1,fun nz => ⟨(down i j).2 nz,by
    cases j with
    | none => exact Or.inl rfl
    | some j => exact Or.inr (layers j)⟩⟩) (fun i => by
      rw [if_neg (layers i).ne']; exact mass i)
  refine ⟨move_table L x G R P (fun i => ⟨layers i,(Nat.le_add_right _ _).trans (size i)⟩)
    sep down mass ?_ ?_ (fun i k => (info k i).2.2.2) moment,?_⟩
  · intro i
    by_cases h: b = i
    · simpa [R,G,h] using pay
    simp [G,R,h]
  · intro i j
    cases j with
    | none =>
      by_cases h: b = i
      · subst i
        simpa [G,R] using room
      simp [G,R,h]
    | some j => exact (info i j).2.2.1
  exact ⟨b,(root b).mpr rfl,fun j e => (root j).mp e⟩
end

section
variable {N:ℕ} {V E: Type} [Fintype V] [Fintype E]

/-- Force conservation determines the new label count. The vertex set
can be any finite type and multiple parallel contacts are allowed. -/
lemma network (s t: E → V) (f m: E → ℝ) (x: V → ℝ)
    (L: V → ℕ) (b: V) (T P:ℝ)
    (layers: ∀ i, 0 < L i)
    (root: ∀ i, L i = 1 ↔ i = b)
    (sep: ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (phys: ∀ e, 0 ≤ f e ∧ (f e ≠ 0 → L (s e) = L (t e)+1) ∧
      |f e*x (s e)-m e| ≤ f e/2 ∧ |f e*x (t e)-m e| ≤ f e/2)
    (force: ∀ a: V → ℝ, N*a b+(∑ e, f e*(a (s e)-a (t e))) = ∑ i, a i)
    (torque: ∀ a: V → ℝ, T*a b+(∑ e, m e*(a (s e)-a (t e))) = ∑ i, x i*a i)
    (room: |N*x b-T| ≤ (N:ℝ)/2) (pay: T ≤ N*P) :
    ∃ S: Stack N, IsBalanced S ∧ HasSingleBase S ∧ ∀ i, ∃ j, S.x j = x i-P := by
  have count: Fintype.card V = N := by
    have e: (N:ℝ) = Fintype.card V := by simpa using force (fun _ => 1)
    exact_mod_cast e.symm
  let e: V ≃ Fin N := Fintype.equivOfCardEq (by rw [count,Fintype.card_fin])
  obtain ⟨bal,one⟩ := stack_edges (fun j => e (s j)) (fun j => e (t j)) f m
    (fun i => x (e.symm i)) (fun i => L (e.symm i)) (e b) T P (fun i => layers _) (by
      intro i
      rw [root]
      exact e.symm_apply_eq) (fun i j ne eq => sep _ _ (fun h => ne (e.symm.injective h)) eq)
    (fun j => by simpa only [e.symm_apply_apply] using phys j)
    (by
      intro a
      rw [← e.sum_comp a]
      exact force (fun i => a (e i)))
    (by
      intro a
      have h := torque (fun i => a (e i))
      exact h.trans (Fintype.sum_equiv e _ _ fun i => by simp))
    (by simpa only [e.symm_apply_apply] using room) pay
  exact ⟨_,bal,one,fun i => ⟨e i,by simp⟩⟩
end

section
variable {V: Type} [Fintype V]

lemma matrix_accounts (f: V → Option V → ℝ) (a: V → ℝ) (b:ℝ) :
    (∑ i, ∑ j: Option V, f i j*(a i-j.elim b a)) =
      (∑ i, ((∑ j, f i j)-(∑ k, f k (some i)))*a i) - (∑ i, f i none)*b := by
  have sw: (∑ i, ∑ k, f i (some k)*a k) = ∑ k, ∑ i, f i (some k)*a k := sum_comm
  simp only [mul_sub,sum_sub_distrib,sub_mul]
  have h: (∑ i, ∑ j, f i j*(Option.elim j b a)) =
      (∑ i, f i none)*b+(∑ i, (∑ k, f k (some i))*a i) := by
    simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,sum_add_distrib,sw,sum_mul]
  rw [h]
  simp only [← sum_mul]
  ring

lemma chain_accounts (e a:ℕ → ℝ) (H:ℕ) (empty: e (H+1) = 0) :
    (∑ k ∈ range H, e (k+1)*(a (k+1)-a k)) =
      (∑ k ∈ range H, (e (k+1)-e (k+2))*a (k+1)) - e 1*a 0 := by
  have h := sum_range_sub (fun k => e (k+1)*a k) H
  simp only [sum_sub_distrib,empty,zero_mul,zero_add] at h
  simp only [mul_sub,sub_mul,sum_sub_distrib]
  linarith only [h]

variable [DecidableEq V]

lemma grouped_accounts (L: V → ℕ) (Q: Finset V) (H:ℕ)
    (a z: V → ℝ) (b:ℕ → ℝ)
    (off: ∀ i, L i = 0 → z i = 0)
    (same: ∀ i, i ∉ Q → a i = b (L i))
    (top: ∀ i, L i ≤ H) :
    (∑ i, z i*a i) = (∑ i ∈ Q, z i*a i)+
      ∑ k ∈ range H, (∑ i ∈ univ.filter (fun i => i ∉ Q ∧ L i = k+1), z i)*b (k+1) := by
  have part (i: V) :
      z i*a i = (if i ∈ Q then z i*a i else 0)+
        ∑ k ∈ range H, (if i ∉ Q ∧ L i = k+1 then z i else 0)*b (k+1) := by
    by_cases keep: i ∈ Q
    · simp [keep]
    by_cases dead: L i = 0
    · simp [off i dead]
    rw [if_neg keep,zero_add]
    have eq: L i-1+1 = L i := by omega
    rw [sum_eq_single (L i-1)]
    · simp [eq,keep,same i keep]
    · intro k _ h
      have ne: L i ≠ k+1 := by omega
      simp [ne]
    intro out
    have := top i
    exact False.elim (out (mem_range.mpr (by omega)))
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => part i)
  rw [sum_add_distrib, sum_comm] at eq
  have s: (univ.filter fun i => i ∈ Q) = Q := by ext; simp
  simp only [← sum_filter,s] at eq
  simp only [sum_mul,sum_filter,ite_mul,zero_mul] at eq ⊢
  exact eq
end

section
variable {V: Type} [Fintype V] [DecidableEq V]

/-- At each step replace a group of vertices by one vertex.
The balance needed at each replacement is its old divergence
plus the difference of the two consecutive supplementary loads. -/
lemma transfer (L: V → ℕ) (Q: Finset V) (H:ℕ)
    (f: V → Option V → ℝ) (e:ℕ → ℝ) (x: V → ℝ) (c:ℕ → ℝ) (T:ℝ)
    (top: ∀ i, L i ≤ H)
    (empty: e (H+1) = 0)
    (init: T = c 0+e 1+∑ i, f i none)
    (off: ∀ i, L i = 0 → (∑ j, f i j)-(∑ j, f j (some i)) = 0)
    (onQ: ∀ i ∈ Q, (∑ j, f i j)-(∑ j, f j (some i)) = x i)
    (next: ∀ k, 1 ≤ k → k ≤ H →
      e k + (∑ i ∈ univ.filter (fun i => i ∉ Q ∧ L i = k),
        ((∑ j, f i j)-(∑ j, f j (some i)))) = c k+e (k+1))
    (a: V → ℝ) (b:ℕ → ℝ)
    (same: ∀ i, i ∉ Q → a i = b (L i)) :
    T*b 0 + ((∑ i, ∑ j: Option V, f i j*(a i-j.elim (b 0) a)) +
      ∑ k ∈ range H, e (k+1)*(b (k+1)-b k)) =
    (∑ i ∈ Q, x i * a i) + ∑ k ∈ range (H+1), c k * b k := by
  let z := fun i => (∑ j, f i j)-(∑ j, f j (some i))
  have s: (∑ i ∈ Q, z i*a i) = ∑ i ∈ Q, x i*a i :=
    sum_congr rfl fun i hi => by rw [show z i = x i from onQ i hi]
  have tr: (∑ k ∈ range H, (∑ i ∈ univ.filter (fun i => i ∉ Q ∧ L i = k+1), z i)*b (k+1))+
      (∑ k ∈ range H, (e (k+1)-e (k+2))*b (k+1)) =
      ∑ k ∈ range H, c (k+1)*b (k+1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [← add_mul]
    have w := next (k+1) (Nat.succ_pos k) (mem_range.mp hk)
    apply congrArg (fun y => y*b (k+1))
    unfold z
    linarith only [w]
  rw [matrix_accounts,grouped_accounts L Q H a z b off same top,s,chain_accounts e b H empty,
    sum_range_succ' (fun k => c k*b k),init]
  linarith only [tr]
end

section
variable {N:ℕ} {V: Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1500000 in
/-- Retain Q and add one new block per level from zero through H.
Original and supplementary reactions are independent edges of the
new network, so they may coincide even on both endpoints. -/
lemma fuse (L: V → ℕ) (Q: Finset V) (H:ℕ)
    (f m: V → Option V → ℝ) (e r:ℕ → ℝ) (x: V → ℝ) (c:ℕ → ℝ) (T P:ℝ)
    (top: ∀ i, i ∉ Q → L i ≤ H) (pos: ∀ i ∈ Q, 0 < L i)
    (apart: ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (clear: ∀ i ∈ Q, L i ≤ H → c (L i)+1 ≤ x i)
    (phys: ∀ i (j: Option V), 0 ≤ f i j ∧ (f i j ≠ 0 → L i = j.elim 0 L + 1) ∧
      let z := fun i => if i ∈ Q then x i else c (L i)
      |f i j*z i-m i j| ≤ f i j/2 ∧ |f i j*j.elim (c 0) z-m i j| ≤ f i j/2)
    (extra: ∀ k, k < H → 0 ≤ e (k+1) ∧
      |e (k+1)*c (k+1)-r (k+1)| ≤ e (k+1)/2 ∧
      |e (k+1)*c k-r (k+1)| ≤ e (k+1)/2)
    (force: ∀ (a: V → ℝ) (b:ℕ → ℝ), (∀ i, i ∉ Q → a i = b (L i)) →
      N*b 0 + ((∑ i, ∑ j: Option V, f i j*(a i-j.elim (b 0) a)) +
        ∑ k ∈ range H, e (k+1)*(b (k+1)-b k)) =
      (∑ i ∈ Q, a i) + ∑ k ∈ range (H+1), b k)
    (torque: ∀ (a: V → ℝ) (b:ℕ → ℝ), (∀ i, i ∉ Q → a i = b (L i)) →
      T*b 0 + ((∑ i, ∑ j: Option V, m i j*(a i-j.elim (b 0) a)) +
        ∑ k ∈ range H, r (k+1)*(b (k+1)-b k)) =
      (∑ i ∈ Q, x i*a i) + ∑ k ∈ range (H+1), c k*b k)
    (room: |N*c 0-T| ≤ (N:ℝ)/2) (pay: T ≤ N*P) :
    ∃ S: Stack N, IsBalanced S ∧ HasSingleBase S ∧
      ∀ i, ∃ j, S.x j = (if i ∈ Q then x i else c (L i))-P := by
  let W := (↥Q ⊕ Fin (H+1))
  let B:ℕ → W := fun k => Sum.inr ⟨min k H,by omega⟩
  let A: V → W := fun i => if h: i ∈ Q then Sum.inl ⟨i,h⟩ else B (L i)
  let Y: W → ℝ := Sum.elim (fun i => x i.val) (fun k => c k.val)
  let U: W → ℕ := Sum.elim (fun i => L i.val+1) (fun k => k.val+1)
  have bu (k:ℕ) (h: k ≤ H): U (B k) = k+1 := by simp [U,B,min_eq_left h]
  have by' (k:ℕ) (h: k ≤ H): Y (B k) = c k := by simp [Y,B,min_eq_left h]
  have au (i: V): U (A i) = L i+1 := by
    by_cases h: i ∈ Q
    · simp [A,h,U]
    simpa [A,h] using bu (L i) (top i h)
  have ay (i: V): Y (A i) = if i ∈ Q then x i else c (L i) := by
    by_cases h: i ∈ Q
    · simp [A,h,Y]
    simpa [A,h] using by' (L i) (top i h)
  let E := (V × Option V) ⊕ Fin H
  let s: E → W := Sum.elim (fun p => A p.1) (fun k => B (k.val+1))
  let t: E → W := Sum.elim (fun p => p.2.elim (B 0) A) (fun k => B k.val)
  let F: E → ℝ := Sum.elim (fun p => f p.1 p.2) (fun k => e (k.val+1))
  let M: E → ℝ := Sum.elim (fun p => m p.1 p.2) (fun k => r (k.val+1))
  have small: 0 ≤ H := Nat.zero_le _
  have gap (i: ↥Q) (j: Fin (H+1)) (h: L i.val+1 = j.val+1) :
      1 ≤ x i.val-c j.val := by rw [← Nat.succ.inj h]; linarith only [clear _ i.property (by omega)]
  have same (a: W → ℝ) (i: V) (hi: i ∉ Q): a (A i) = a (B (L i)) := by simp [A,hi]
  have verts (a: W → ℝ): ∑ i, a i = (∑ i ∈ Q, a (A i)) + ∑ k ∈ range (H+1), a (B k) := by
    rw [Fintype.sum_sum_type, Q.sum_subtype (p := fun i => i ∈ Q) (fun _ => Iff.rfl),
      ← Fin.sum_univ_eq_sum_range (fun k => a (B k)) (H+1)]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp [A,i.property]
    apply sum_congr rfl
    intro k _
    simp [B,min_eq_left (show k.val ≤ H from Nat.le_of_lt_succ k.isLt)]
  have bundle (a: W → ℝ) (q: V → Option V → ℝ) (h:ℕ → ℝ) :
      (∑ j: E, (Sum.elim (fun p: V × Option V => q p.1 p.2)
        (fun k: Fin H => h (k.val+1)) j)*(a (s j)-a (t j))) =
        (∑ i, ∑ j: Option V, q i j*(a (A i)-j.elim (a (B 0)) (fun k => a (A k)))) +
          ∑ k ∈ range H, h (k+1)*(a (B (k+1))-a (B k)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun k => h (k+1)*(a (B (k+1))-a (B k))) H]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    cases j <;> rfl
  suffices claim: ∃ S: Stack N, IsBalanced S ∧ HasSingleBase S ∧ ∀ i, ∃ j, S.x j = Y i-P by
    obtain ⟨S,bal,one,h⟩ := claim
    exact ⟨S,bal,one,fun i => by simpa only [ay] using h (A i)⟩
  apply network s t F M Y U (B 0) T P
  · intro i
    cases i <;> exact Nat.succ_pos _
  · intro i
    cases i with
    | inl i => simp [U,B,(pos _ i.property).ne']
    | inr j =>
      change j.val+1=1 ↔ Sum.inr j = B 0
      rw [show B 0 = Sum.inr ⟨0,by omega⟩ by simp [B],Sum.inr.injEq,Fin.ext_iff]
      exact ⟨Nat.succ.inj,congrArg Nat.succ⟩
  · intro i j ne eq
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact apart i i.property j j.property (fun e => ne (congrArg Sum.inl (Subtype.ext e))) (Nat.succ.inj eq)
      | inr j => exact (gap _ _ eq).trans (le_abs_self _)
    | inr i =>
      cases j with
      | inl j => rw [abs_sub_comm]; exact (gap _ _ eq.symm).trans (le_abs_self _)
      | inr j => exact False.elim (ne (congrArg Sum.inr (Fin.ext (Nat.succ.inj eq))))
  · intro j
    cases j with
    | inl v =>
      obtain ⟨i,j⟩ := v
      have p := phys i j
      cases j <;> simpa only [s,t,F,M,Sum.elim_inl,Option.elim_none,Option.elim_some,
        ay,au,by' 0 small,bu 0 small,Nat.succ.injEq] using p
    | inr k =>
      have l := Nat.le_of_lt k.isLt
      have u: k.val+1 ≤ H := k.isLt
      simp only [s,t,F,M,Sum.elim_inr,by' _ l,by' _ u,bu _ l,bu _ u,imp_true_iff,true_and]
      exact extra _ k.isLt
  · intro a
    rw [verts a,show (∑ j, F j*(a (s j)-a (t j))) = _ from bundle a f e]
    exact force (fun i => a (A i)) (fun k => a (B k)) (same a)
  · intro a
    rw [verts (fun i => Y i*a i),show (∑ j, M j*(a (s j)-a (t j))) = _ from bundle a m r]
    have q: (∑ i ∈ Q, Y (A i)*a (A i)) = ∑ i ∈ Q, x i*a (A i) :=
      sum_congr rfl fun i hi => by rw [ay,if_pos hi]
    have z: (∑ k ∈ range (H+1), Y (B k)*a (B k)) = ∑ k ∈ range (H+1), c k*a (B k) :=
      sum_congr rfl fun k hk => by rw [by' k (Nat.le_of_lt_succ (mem_range.mp hk))]
    rw [q,z]
    exact torque (fun i => a (A i)) (fun k => a (B k)) (same a)
  · rw [by' _ small]
    exact room
  exact pay
end

lemma clip_arm (w m x d y:ℝ) (nn: 0 ≤ w) (arm: |w*x-m| ≤ w/2)
    (lo: d ≤ y+1 ∨ d ≤ x+1/2) (hi: y ≤ d) (cap: m ≤ w*d) :
    |w*(d-1/2) - max m (w*y)| ≤ w/2 := by
  have up: max m (w*y) ≤ w*d := max_le cap (mul_le_mul_of_nonneg_left hi nn)
  have dn: w*(d-1) ≤ max m (w*y) := by
    rcases lo with h|h
    · exact (mul_le_mul_of_nonneg_left (by linarith only [h]) nn).trans (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    have h' := mul_le_mul_of_nonneg_left h nn
    linarith only [h',(abs_le.mp arm).2]
  rw [abs_le]
  constructor <;> linarith only [up,dn]

lemma retained_arm (w m x y:ℝ) (nn: 0 ≤ w) (arm: |w*x-m| ≤ w/2)
    (le: y ≤ x-1/2): max m (w*y) = m := by
  exact max_eq_left (by linarith only [mul_le_mul_of_nonneg_left le nn,(abs_le.mp arm).2])

lemma added_arm (w d y:ℝ) (nn: 0 ≤ w) (hit: w ≠ 0 → y ≤ d ∧ d ≤ y+1) :
    |w*(d-1/2)-w*y| ≤ w/2 := by
  by_cases z: w = 0
  · simp [z]
  obtain ⟨le,hi⟩ := hit z
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left le nn,mul_le_mul_of_nonneg_left hi nn]


lemma raise_contact (L: Fin N → ℕ) (Q: Finset (Fin N))
    (f m: Fin N → Option (Fin N) → ℝ) (x: Fin N → ℝ) (y d:ℕ → ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (base: d 0 = y 1+1)
    (cap: ∀ i, m i none ≤ f i none*d 0)
    (stay: ∀ i ∈ Q, y (L i) ≤ x i-1/2 ∧ y (L i+1) ≤ x i-1/2)
    (roll: ∀ i, i ∉ Q → 0 < L i →
      x i+1/2 ≤ d (L i) ∧ y (L i) ≤ d (L i) ∧ y (L i+1) ≤ d (L i) ∧
        ((d (L i) ≤ y (L i)+1 ∧ d (L i) ≤ y (L i+1)+1) ∨ d (L i) = x i+1/2)) :
    let z := fun i => if i ∈ Q then x i else d (L i)-1/2
    let r := fun i j => max (m i j) (f i j * y (L i))
    ∀ i (j: Option (Fin N)), 0 ≤ f i j ∧ (f i j ≠ 0 → L i = j.elim 0 L + 1) ∧
      |f i j*z i-r i j| ≤ f i j/2 ∧ |f i j*j.elim (d 0-1/2) z-r i j| ≤ f i j/2 := by
  intro z r i j
  have nn := (contact i j).1
  refine ⟨nn,fun nz => ?_,?_⟩
  · cases j <;> exact ((contact i _).2 nz).1
  by_cases nz: f i j = 0
  · have m0: m i j = 0 := by simpa [nz] using out i j
    simp [r,nz,m0]
  have up := ((contact i j).2 nz).1
  constructor
  · by_cases hi: i ∈ Q
    · simpa only [z,r,if_pos hi,retained_arm _ _ _ _ nn (out i j) (stay i hi).1] using out i j
    have H := roll i hi (by omega)
    rw [show z i = d (L i)-1/2 from if_neg hi]
    apply clip_arm _ _ _ _ _ nn (out i j)
      (H.2.2.2.imp And.left Eq.le) H.2.1
    linarith only [mul_le_mul_of_nonneg_left H.1 nn,(abs_le.mp (out i j)).1]
  cases j with
  | none =>
    have li: L i = 1 := up
    simp only [Option.elim_none,r,li]
    exact clip_arm _ _ _ _ _ nn (out i none)
      (Or.inl base.le) (by linarith only [base]) (cap i)
  | some k =>
    have l: 0 < L k := ((contact i (some k)).2 nz).2.resolve_left (by simp)
    have li: L i = L k + 1 := up
    have a: |f i (some k)*x k-m i (some k)| ≤ f i (some k)/2 := by
      rw [abs_sub_comm]; exact inc k i
    simp only [Option.elim_some,r,li]
    by_cases hk: k ∈ Q
    · simpa only [z,if_pos hk,retained_arm _ _ _ _ nn a (stay k hk).2] using a
    have H := roll k hk l
    rw [show z k = d (L k)-1/2 from if_neg hk]
    apply clip_arm _ _ _ _ _ nn a
      (H.2.2.2.imp And.right Eq.le) H.2.2.1
    linarith only [mul_le_mul_of_nonneg_left H.1 nn,(abs_le.mp a).1]

lemma unchanged (L: Fin N → ℕ) (Q: Finset (Fin N))
    (f m: Fin N → Option (Fin N) → ℝ) (x: Fin N → ℝ) (y:ℕ → ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (pos: ∀ i ∈ Q, 0 < L i)
    (stay: ∀ i ∈ Q, y (L i) ≤ x i-1/2 ∧ y (L i+1) ≤ x i-1/2) :
    let r := fun i j => max (m i j) (f i j * y (L i))
    (∀ i, L i = 0 → (∑ j, r i j)-(∑ j, r j (some i)) = 0) ∧
    (∀ i ∈ Q, (∑ j, r i j)-(∑ j, r j (some i)) = x i) ∧
    ∀ i, r i none = max (m i none) (f i none*y 1) := by
  intro r
  have zero (i j) (z: f i j = 0): m i j = 0 := by simpa [z] using out i j
  have zero' (i j) (z: f i j = 0): r i j = 0 := by simp [r,z,zero i j z]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have a (j): r i j = 0 := by
      apply zero'
      by_contra ng
      have := ((contact i j).2 ng).1
      omega
    have b (j): r j (some i) = 0 := by
      apply zero'
      by_contra ng
      have := ((contact j (some i)).2 ng).2
      simp [supportLayer,hi] at this
    simp [a,b]
  · intro i hi
    have ra (j): r i j = m i j :=
      retained_arm _ _ _ _ (contact i j).1 (out i j) (stay i hi).1
    have rb (j): r j (some i) = m j (some i) := by
      by_cases z: f j (some i) = 0
      · rw [zero' _ _ z,zero _ _ z]
      have h: L j = L i+1 := ((contact j (some i)).2 z).1
      have arm := inc i j
      rw [abs_sub_comm] at arm
      exact retained_arm _ _ _ _ (contact j (some i)).1 arm (by rw [h]; exact (stay i hi).2)
    simp only [ra,rb]
    have e := eq i
    simp only [sum_sub_distrib,← sum_mul,mass,if_neg (pos i hi).ne'] at e
    linarith only [e]
  intro i
  by_cases z: f i none = 0
  · simp [r,z]
  have h: L i = 1 := ((contact i none).2 z).1
  simp [r,h]

lemma roll_base {J:ℕ} (f m: Fin N → ℝ) (y e T P:ℝ) (nn: ∀ i, 0 ≤ f i)
    (he: 0 ≤ e) (num: (J:ℝ) = 1+e+∑ i, f i)
    (cap: ∀ i, m i ≤ f i*(y+1))
    (tt: T = y+1/2+e*y+∑ i, max (m i) (f i*y))
    (pay: J*y+1/2+(∑ i, max (m i-f i*y) 0) ≤ J*P) :
    |J*(y+1/2)-T| ≤ (J:ℝ)/2 ∧ T ≤ J*P := by
  have div: ∀ i, max (m i) (f i*y) = f i*y + max (m i-f i*y) 0 := by
    intro i
    rw [add_max,add_sub_cancel,add_zero]
  have lim: (∑ i, max (m i-f i*y) 0) ≤ ∑ i, f i :=
    sum_le_sum fun i _ => max_le (by linarith only [cap i]) (nn i)
  have low := sum_nonneg (s := univ) (fun i _ => le_max_right (m i-f i*y) 0)
  rw [tt]
  simp only [div,sum_add_distrib,← sum_mul]
  have t := congrArg (fun q => q*y) num
  rw [abs_le]
  exact ⟨⟨by linarith only [lim,he,t,num],by linarith only [low,t]⟩,by linarith only [pay,t]⟩

section
variable {N J:ℕ}

set_option maxHeartbeats 2300000 in
/-- A one-dimensional certificate for a replacement by a single base.
At step k, retain the indicated right-hand group Q and put one new
block ending at d k to its left. Carry e k units at y k. At old
contacts entering the lower layer, raise the application point to y k
whenever it was lower. The last two tests are one scalar force identity
and one scalar moment identity per level. -/
lemma sweep (L: Fin N → ℕ) (Q: Finset (Fin N)) (H:ℕ)
    (f m: Fin N → Option (Fin N) → ℝ) (x: Fin N → ℝ) (y d e:ℕ → ℝ) (P:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (top: ∀ i, L i ≤ H) (pos: ∀ i ∈ Q, 0 < L i)
    (base: d 0 = y 1+1)
    (cap: ∀ i, m i none ≤ f i none*d 0)
    (size: (J:ℝ) = 1+e 1+∑ i, f i none) (end': e (H+1) = 0)
    (pay: J*y 1+1/2+(∑ i, max (m i none-f i none*y 1) 0) ≤ J*P)
    (stay: ∀ i ∈ Q, d (L i) ≤ x i-1/2 ∧ y (L i) ≤ x i-1/2 ∧ y (L i+1) ≤ x i-1/2)
    (roll: ∀ i, i ∉ Q → 0 < L i →
      x i+1/2 ≤ d (L i) ∧ y (L i) ≤ d (L i) ∧ y (L i+1) ≤ d (L i) ∧
        ((d (L i) ≤ y (L i)+1 ∧ d (L i) ≤ y (L i+1)+1) ∨ d (L i) = x i+1/2))
    (nonneg: ∀ k, 0 ≤ e k)
    (extra: ∀ k, k < H → e (k+1) ≠ 0 →
      (y (k+1) ≤ d (k+1) ∧ d (k+1) ≤ y (k+1)+1) ∧ (y (k+1) ≤ d k ∧ d k ≤ y (k+1)+1))
    (steps: ∀ k, 1 ≤ k → k ≤ H →
      let A := univ.filter (fun i => i ∉ Q ∧ L i = k)
      let r := fun i j => max (m i j) (f i j * y (L i))
      e k + A.card = 1 + e (k+1) ∧
      e k*y k + (∑ i ∈ A, ((∑ j, r i j)-(∑ j, r j (some i)))) = d k - 1/2 + e (k+1)*y (k+1)) :
    ∃ S: Stack J, IsBalanced S ∧ HasSingleBase S ∧
      ∀ i, 0 < L i → ∃ j, x i-P ≤ S.x j := by
  let c := fun k => d k-1/2
  let r := fun i j => max (m i j) (f i j * y (L i))
  let h := fun k => e k*y k
  let T := c 0+h 1+∑ i, r i none
  have stay' := fun i hi => (stay i hi).2
  have phys := raise_contact L Q f m x y d contact out inc base cap stay' roll
  obtain ⟨dead,fix,bot⟩ := unchanged L Q f m x y contact mass out inc eq pos stay'
  have c0: c 0 = y 1+1/2 := by dsimp only [c]; linarith only [base]
  obtain ⟨arm,price⟩ := roll_base (fun i => f i none) (fun i => m i none) (y 1) (e 1) T P
    (fun i => (contact i none).1) (nonneg 1) size (by rw [← base]; exact cap)
    (by simp only [T,c0,h,r,bot]) pay
  have off: ∀ i, L i = 0 → (∑ j, f i j)-(∑ j, f j (some i)) = 0 := by
    intro i hi
    simp [mass,hi]
  have keep: ∀ i ∈ Q, (∑ j, f i j)-(∑ j, f j (some i)) = 1 := by
    intro i hi
    simp [mass,(pos i hi).ne']
  have next (k:ℕ) (hk: 1 ≤ k) (lt: k ≤ H) :
      e k + (∑ i ∈ univ.filter (fun i => i ∉ Q ∧ L i = k),
        ((∑ j, f i j)-(∑ j, f j (some i)))) = 1+e (k+1) := by
    let A := univ.filter (fun i => i ∉ Q ∧ L i = k)
    have h: (∑ i ∈ A, ((∑ j, f i j)-(∑ j, f j (some i)))) = ∑ _i ∈ A, (1:ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      have z := (mem_filter.mp hi).2.2
      simp only [mass,if_neg (by omega: L i ≠ 0),add_sub_cancel_right]
    rw [h,sum_const,nsmul_eq_mul,mul_one]
    exact (steps k hk lt).1
  have go := transfer L Q H f e (fun _ => 1) (fun _ => 1) J top end' size off keep next
  have turn := transfer L Q H r h x c T top (by simp [h,end']) rfl dead fix
    (fun k hk lt => (steps k hk lt).2)
  have ex (k:ℕ) (hk: k < H): 0 ≤ e (k+1) ∧
      |e (k+1)*c (k+1)-h (k+1)| ≤ e (k+1)/2 ∧ |e (k+1)*c k-h (k+1)| ≤ e (k+1)/2 :=
    ⟨nonneg _,added_arm _ _ _ (nonneg _) (fun nz => (extra k hk nz).1),
      added_arm _ _ _ (nonneg _) (fun nz => (extra k hk nz).2)⟩
  have clear (i) (hi: i ∈ Q): c (L i)+1 ≤ x i := by
    dsimp only [c]
    linarith only [(stay i hi).1]
  obtain ⟨S,bal,one,hit⟩ := fuse L Q H f r e h x c T P (fun i _ => top i) pos
    (fun i hi j _ ne eq => apart i j ne (pos i hi) eq) (fun i hi _ => clear i hi) phys ex
    (fun a b same => by simpa only [one_mul] using go a b same)
    turn (by rw [c0]; exact arm) price
  refine ⟨S,bal,one,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := hit i
  refine ⟨j,?_⟩
  rw [hj]
  split
  · exact le_rfl
  rename_i nq
  dsimp only [c]
  linarith only [(roll i nq hi).1]
end

set_option maxHeartbeats 1300000 in
/-- Consolidate all indicated vertices of one row. The half unit
in the space test is exactly the least clearance in first moment. -/
lemma window (A: Finset (Fin N)) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (e a y:ℝ)
    (nn: ∀ i j, 0 ≤ f i j)
    (mass: ∀ i ∈ A, ∑ j, f i j = 1 + ∑ k, f k (some i))
    (moment: ∀ i ∈ A, ∑ j, m i j = x i + ∑ k, m k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (apart: ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |x i-x j|)
    (he: 0 ≤ e) (sp: 1 ≤ e+A.card)
    (low: ∀ i ∈ A, x i+1/2 ≤ y+1) (high: ∀ i ∈ A, x i+1/2 ≤ a)
    (space: e*y + (∑ i ∈ A, ∑ j, max (m i j) (f i j*y))+1/2 ≤
        (e+∑ i ∈ A, ∑ j, f i j)*a) :
    ∃ d t:ℝ, y ≤ d ∧ d ≤ a ∧ d ≤ y+1 ∧ t ∈ Set.Icc (d-1) d ∧
      (∀ i ∈ A, x i+1/2 ≤ d) ∧
      e*y+(∑ i ∈ A, ((∑ j, max (m i j) (f i j*y)) -
        (∑ j, max (m j (some i)) (f j (some i)*t)))) = d-1/2+(e+A.card-1)*t := by
  by_cases ne: A.Nonempty
  · obtain ⟨i,hi,peak⟩ := exists_max_image A x ne
    let b := x i+1/2
    let u := fun l => ∑ j, f l j
    let D := fun l => ∑ j, max (m l j) (f l j*y)
    let J := fun l => ∑ j, max (m j (some l)) (f j (some l)*(b-1))
    have cap (l j): m j (some l) ≤ f j (some l)*(x l+1/2) := by
      linarith only [(abs_le.mp (inc l j)).2]
    have dn: ∀ l ∈ A, u l*y ≤ D l := by
      intro l _
      unfold u D
      rw [sum_mul]
      exact sum_le_sum fun j _ => le_max_right _ _
    have up (l) (hl: l ∈ A): D l + 1/2 ≤ u l*(y+1) := by
      apply upper_guard univ (f l) (m l) (x l+1/2) y (fun j _ => nn l j) _
        (low _ hl)
      · have c := sum_le_sum (s := univ) (fun j _ => cap l j)
        rw [← sum_mul] at c
        rw [moment l hl,mass l hl]
        linarith only [c]
      intro j _
      linarith only [(abs_le.mp (out l j)).2]
    have mid: J i + (b-1/2) ≤ D i := by
      have fix: J i = ∑ j, m j (some i) := by
        apply sum_congr rfl
        intro j _
        apply max_eq_left
        dsimp only [b]
        linarith only [(abs_le.mp (inc i j)).1]
      have h: (∑ j, m i j) ≤ D i := sum_le_sum fun j _ => le_max_left _ _
      rw [moment i hi] at h
      rw [fix]
      dsimp only [b]
      linarith only [h]
    have left (l) (hl: l ∈ A): J l + (b-1) ≤ D l := by
      by_cases eq: l = i
      · rw [eq]; linarith only [mid]
      have H := apart l hl i hi eq
      rw [abs_of_nonpos (sub_nonpos.mpr (peak l hl))] at H
      have h: x l+1/2 ≤ b-1 := by dsimp [b]; linarith only [H]
      have j0: J l = (∑ j, f j (some l))*(b-1) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        exact max_eq_right ((cap l j).trans (mul_le_mul_of_nonneg_left h (nn j _)))
      have ub: b-1 ≤ y := by unfold b; linarith only [low i hi]
      have d := (mul_le_mul_of_nonneg_left ub
        (sum_nonneg (s := univ) (fun j _ => nn l j))).trans (dn l hl)
      rw [j0]
      rw [mass l hl] at d
      linarith only [d]
    obtain ⟨w1,w2,w3⟩ := accumulate_guard A u D J i e b y hi he
      (low i hi) dn (fun l h => by linarith only [up l h]) (up i hi) left mid
    let s := A ×ˢ (univ: Finset (Fin N))
    let g := fun j: Fin N × Fin N => f j.2 (some j.1)
    let z := fun j: Fin N × Fin N => m j.2 (some j.1)
    have pair: (∑ l ∈ A, u l) = (A.card:ℝ) + ∑ j ∈ s, g j := by
      have a1 := sum_congr (s₁ := A) rfl (fun l hl => mass l hl)
      simpa only [s,sum_product,g,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using a1
    have mp: 0 ≤ ∑ j ∈ s, g j := sum_nonneg fun _ _ => nn _ _
    have old: b-1/2+(e+A.card-1)*(b-1)+(∑ j ∈ s, max (z j) (g j*(b-1))) ≤
        e*y+∑ l ∈ A, D l := by simpa only [s,g,z,sum_product,J] using w3
    have upper (j) (hj: j ∈ s): z j ≤ g j*b := by
      apply (cap _ _).trans
      exact mul_le_mul_of_nonneg_left (add_le_add (peak _ (mem_product.mp hj).1) le_rfl) (nn _ _)
    obtain ⟨d,t,bd,yd,da,dy,ti,et⟩ := advance s g z (e+A.card-1)
      (e+∑ l ∈ A, u l) (e*y+∑ l ∈ A, D l) a b y (fun _ _ => nn _ _) upper
      (by linarith only [pair,sp,mp]) (by linarith only [pair]) (high i hi) (low i hi)
      w1 w2 space old
    refine ⟨d,t,yd,da,dy,ti,fun j hj => (add_le_add (peak j hj) le_rfl).trans bd,?_⟩
    rw [sum_sub_distrib]
    simp only [s,g,z,sum_product,D] at et
    linarith only [et]
  have zero := not_nonempty_iff_eq_empty.mp ne
  subst A
  simp only [card_empty,Nat.cast_zero,add_zero,sum_empty] at sp space
  let d := y+(1/2)/e
  have pos: 0 < e := by linarith
  have hd: e*d = e*y+1/2 := by rw [show d=y+1/2/e from rfl,mul_add,mul_div_cancel₀ _ pos.ne']
  have yd: y ≤ d := by exact le_add_of_nonneg_right (div_nonneg (by norm_num) he)
  have dy: d ≤ y+1 := by
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [sp,hd]
  refine ⟨d,d,yd,(mul_le_mul_iff_right₀ pos).mp (hd.le.trans space),dy,⟨by linarith,le_rfl⟩,by simp,?_⟩
  simp only [card_empty,Nat.cast_zero,add_zero,sum_empty]
  linarith only [hd]

/-- Among finite paths from a fixed starting point there is a path
with no extension if each legal transition decreases a natural rank. -/
lemma last_state {V: Type} (R:ℕ → V → V → Prop) (n:ℕ → V → ℕ)
    (dec: ∀ k a b, 0 < k → R k a b → n (k+1) b < n k a) (v: V) :
    ∃ (k:ℕ) (g:ℕ → V), 1 ≤ k ∧ g 1 = v ∧
      (∀ j, 1 ≤ j → j < k → R j (g j) (g (j+1))) ∧ ¬ ∃ b, R k (g k) b := by
  classical
  let P := fun t => ∃ (k:ℕ) (g:ℕ → V), 1 ≤ k ∧ g 1 = v ∧
      (∀ j, 1 ≤ j → j < k → R j (g j) (g (j+1))) ∧ n k (g k) = t
  have st: ∃ t, P t :=
    ⟨n 1 v,1,fun _ => v,le_rfl,rfl,fun _ h h' => False.elim (h'.not_ge h),rfl⟩
  obtain ⟨k,g,pos,start,steps,eq⟩ := Nat.find_spec st
  refine ⟨k,g,pos,start,steps,?_⟩
  rintro ⟨b,hb⟩
  let p := fun i => if i = k+1 then b else g i
  have np: ∀ i, i ≤ k → p i = g i := fun i hi => if_neg (by omega)
  have last: p (k+1) = b := if_pos rfl
  have new: P (n (k+1) b) := by
    refine ⟨k+1,p,by omega,(np 1 pos).trans start,?_,by rw [last]⟩
    intro j j1 jb
    rw [np j (by omega)]
    by_cases h: j = k
    · subst j
      rw [last]
      exact hb
    rw [np (j+1) (by omega)]
    exact steps j j1 (by omega)
  exact ((dec _ _ _ pos hb).trans_eq eq).not_ge (Nat.find_min' st new)

lemma row_rank {V: Type} [Fintype V] (L: V → ℕ) (k e v:ℕ) (A: Finset V)
    (eq: e+A.card = 1+v) (good: ∀ i ∈ A, L i = k) :
    v+(univ.filter fun i => k+1 ≤ L i).card < e+(univ.filter fun i => k ≤ L i).card := by
  classical
  let B := univ.filter fun i => k+1 ≤ L i
  have dis: Disjoint A B := disjoint_left.mpr fun i hi h => by
    have := (mem_filter.mp h).2
    have := good i hi
    omega
  have sub: A ∪ B ⊆ univ.filter (fun i => k ≤ L i) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with a|b
    · exact (good i a).symm.le
    exact le_trans (Nat.le_succ k) (mem_filter.mp b).2
  have p := card_le_card sub
  rw [card_union_of_disjoint dis] at p
  dsimp only [B] at p
  omega

lemma node_eq (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ)
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (i: Fin N) (live: 0 < L i) :
    ∑ j, m i j = x i + ∑ k, m k (some i) := by
  have e := eq i
  simp only [sum_sub_distrib,← sum_mul,mass,if_neg live.ne'] at e
  linarith only [e]

lemma default_step (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (k e:ℕ) (y a:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (hk: 1 ≤ k) :
  let step := fun (k e:ℕ) (y:ℝ) (v:ℕ) (t:ℝ) (A: Finset (Fin N)) (d:ℝ) =>
    (∀ i ∈ A, L i = k) ∧
    (∀ i, L i = k → i ∉ A → d ≤ x i-1/2 ∧ y ≤ x i-1/2 ∧ t ≤ x i-1/2) ∧
    (∀ i ∈ A, x i+1/2 ≤ d ∧ y ≤ d ∧ t ≤ d ∧
      ((d ≤ y+1 ∧ d ≤ t+1) ∨ d = x i+1/2)) ∧
    (0 < e → y ≤ d ∧ d ≤ y+1) ∧ (0 < v → t ≤ d ∧ d ≤ t+1) ∧
    e+A.card = 1+v ∧
    e*y + (∑ i ∈ A, ((∑ j, max (m i j) (f i j*y)) -
      (∑ j, max (m j (some i)) (f j (some i)*t)))) = d-1/2+v*t
  let A := univ.filter (fun i => L i = k ∧ x i-1/2 ≤ y)
  1 ≤ e+A.card →
  (∀ i, L i = k → i ∉ A → a ≤ x i-1/2) →
  (∀ i ∈ A, x i+1/2 ≤ a) →
  e*y + (∑ i ∈ A, ∑ j, max (m i j) (f i j*y))+1/2 ≤
        (e+∑ i ∈ A, ∑ j, f i j)*a →
  ∃ v t B d, step k e y v t B d := by
  intro step A sp bound high space
  have lev: ∀ i ∈ A, L i = k := fun i hi => (mem_filter.mp hi).2.1
  have live: ∀ i ∈ A, 0 < L i := fun i hi => (lev i hi).symm ▸ hk
  obtain ⟨d,t,yd,da,dy,ti,lim,mom⟩ :=
    window A f m x e a y (fun i j => (contact i j).1)
      (fun i hi => by rw [mass,if_neg (live i hi).ne'])
      (fun i hi => node_eq L f m x mass eq i (live i hi)) out inc
      (fun i hi j hj ne => apart i j ne (live i hi) ((lev i hi).trans (lev j hj).symm))
      (Nat.cast_nonneg e) (by exact_mod_cast sp)
      (fun i hi => by linarith only [(mem_filter.mp hi).2.2]) high space
  let v := e+A.card-1
  have ve: (v:ℝ) = e+(A.card:ℝ)-1 := by unfold v; rw [Nat.cast_sub sp]; simp
  refine ⟨v,t,A,d,lev,?_,?_,fun _ => ⟨yd,dy⟩,
    fun _ => ⟨ti.2,by linarith only [ti.1]⟩,by unfold v; omega,?_⟩
  · intro i li na
    have low := da.trans (bound i li na)
    exact ⟨low,yd.trans low,ti.2.trans low⟩
  · exact fun i hi => ⟨lim i hi,yd,ti.2,Or.inl ⟨dy,by linarith only [ti.1]⟩⟩
  rw [ve]
  exact mom

lemma zero_step (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (k:ℕ) (y:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (hk: 1 ≤ k) (i: Fin N) (li: L i = k) (low: y ≤ x i-1/2)
    (left: ∀ j, L j = k → x i ≤ x j) :
  let step := fun (k e:ℕ) (y:ℝ) (v:ℕ) (t:ℝ) (A: Finset (Fin N)) (d:ℝ) =>
    (∀ i ∈ A, L i = k) ∧
    (∀ i, L i = k → i ∉ A → d ≤ x i-1/2 ∧ y ≤ x i-1/2 ∧ t ≤ x i-1/2) ∧
    (∀ i ∈ A, x i+1/2 ≤ d ∧ y ≤ d ∧ t ≤ d ∧
      ((d ≤ y+1 ∧ d ≤ t+1) ∨ d = x i+1/2)) ∧
    (0 < e → y ≤ d ∧ d ≤ y+1) ∧ (0 < v → t ≤ d ∧ d ≤ t+1) ∧
    e+A.card = 1+v ∧
    e*y + (∑ i ∈ A, ((∑ j, max (m i j) (f i j*y)) -
      (∑ j, max (m j (some i)) (f j (some i)*t)))) = d-1/2+v*t
  ∃ B d, step k 0 y 0 y B d := by
  intro step
  have up: ∀ j, max (m i j) (f i j*y) = m i j :=
    fun j => retained_arm _ _ _ _ (contact i j).1 (out i j) low
  have dn: ∀ j, max (m j (some i)) (f j (some i)*y) = m j (some i) := by
    intro j
    have e := inc i j
    rw [abs_sub_comm] at e
    exact retained_arm _ _ _ _ (contact _ _).1 e low
  have pos: 0 < L i := by omega
  refine ⟨{i},x i+1/2,?_,?_,?_,by simp,by simp,by simp,?_⟩
  · intro j hj
    rw [mem_singleton.mp hj,li]
  · intro j hj ne
    have a := apart j i (fun e => ne (mem_singleton.mpr e)) (hj.symm ▸ hk) (hj.trans li.symm)
    rw [abs_of_nonneg (sub_nonneg.mpr (left j hj))] at a
    refine ⟨?_,?_,?_⟩ <;> linarith only [a,low]
  · intro j hj
    rw [mem_singleton.mp hj]
    exact ⟨le_rfl,by linarith,by linarith,Or.inr rfl⟩
  simp only [Nat.cast_zero,zero_mul,zero_add,add_zero,sum_singleton,up,dn,node_eq L f m x mass eq i pos]
  ring

lemma row_present (L: Fin N → ℕ) (f: Fin N → Option (Fin N) → ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (k:ℕ) (hk: 1 ≤ k) (i: Fin N) (hi: k ≤ L i): ∃ j, L j = k := by
  have pick: ∃ j ∈ univ.filter (fun j => k ≤ L j), ∀ v ∈ univ.filter (fun j => k ≤ L j), L j ≤ L v :=
    exists_min_image _ L ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,low⟩ := pick
  have jh := (mem_filter.mp hj).2
  refine ⟨j,?_⟩
  by_contra ng
  have nf: (∑ l, f j l) ≠ 0 := by
    rw [mass, if_neg (by omega: L j ≠ 0)]
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (sum_nonneg fun l _ => (contact l _).1)).ne'
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero nf
  have H := ((contact j _).2 hl).1
  cases l with
  | none => simp only [supportLayer] at H; omega
  | some l =>
    simp only [supportLayer] at H
    have := low l (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    omega

lemma safe_step (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (k e:ℕ) (y:ℝ)
    (pe: 0 < e) :
  let step := fun (k e:ℕ) (y:ℝ) (v:ℕ) (t:ℝ) (A: Finset (Fin N)) (d:ℝ) =>
    (∀ i ∈ A, L i = k) ∧
    (∀ i, L i = k → i ∉ A → d ≤ x i-1/2 ∧ y ≤ x i-1/2 ∧ t ≤ x i-1/2) ∧
    (∀ i ∈ A, x i+1/2 ≤ d ∧ y ≤ d ∧ t ≤ d ∧
      ((d ≤ y+1 ∧ d ≤ t+1) ∨ d = x i+1/2)) ∧
    (0 < e → y ≤ d ∧ d ≤ y+1) ∧ (0 < v → t ≤ d ∧ d ≤ t+1) ∧
    e+A.card = 1+v ∧
    e*y + (∑ i ∈ A, ((∑ j, max (m i j) (f i j*y)) -
      (∑ j, max (m j (some i)) (f j (some i)*t)))) = d-1/2+v*t
  (∃ v t B d, step k e y v t B d) →
  ∃ v t B d, step k e y v t B d ∧ (0 < v ∨ ∀ i, t ≤ x i-1/2) := by
  intro step go
  obtain ⟨v,t,B,d,h⟩ := go
  by_cases hv: 0 < v
  · exact ⟨v,t,B,d,h,Or.inl hv⟩
  have v0: v = 0 := by omega
  subst v
  obtain ⟨l,r,c,out,_,num,eq⟩ := h
  have be: B = ∅ := card_eq_zero.mp (by omega)
  subst B
  obtain ⟨z,zt,low⟩: ∃ z, z ≤ t ∧ ∀ i, z ≤ x i-1/2 := by
    by_cases h: (univ: Finset (Fin N)).Nonempty
    · obtain ⟨i,_,top⟩ := exists_min_image _ x h
      exact ⟨min t (x i-1/2),min_le_left _ _,fun j =>
        (min_le_right _ _).trans (sub_le_sub (top j (mem_univ _)) le_rfl)⟩
    exact ⟨t,le_rfl,fun i => False.elim (h ⟨i,mem_univ _⟩)⟩
  refine ⟨0,z,∅,d,⟨l,?_,by simp,out,by simp,num,?_⟩,Or.inr low⟩
  · exact fun i hi n => ⟨(r i hi n).1,(r i hi n).2.1,zt.trans (r i hi n).2.2⟩
  simpa only [sum_empty,Nat.cast_zero,zero_mul] using eq

set_option maxHeartbeats 1300000 in
/-- If a path is stuck at a nonempty stage, then the remaining
integer reserve is positive. Its excess moment at the next seam
is less than one half. -/
lemma blockage (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (k e:ℕ) (y:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (hk: 0 < k) (live: 0 < e ∨ ∃ i, k ≤ L i)
    (safe: 0 < e ∨ ∀ i, y ≤ x i-1/2) :
  let step := fun (k e:ℕ) (y:ℝ) (v:ℕ) (t:ℝ) (A: Finset (Fin N)) (d:ℝ) =>
    (∀ i ∈ A, L i = k) ∧
    (∀ i, L i = k → i ∉ A → d ≤ x i-1/2 ∧ y ≤ x i-1/2 ∧ t ≤ x i-1/2) ∧
    (∀ i ∈ A, x i+1/2 ≤ d ∧ y ≤ d ∧ t ≤ d ∧
      ((d ≤ y+1 ∧ d ≤ t+1) ∨ d = x i+1/2)) ∧
    (0 < e → y ≤ d ∧ d ≤ y+1) ∧ (0 < v → t ≤ d ∧ d ≤ t+1) ∧
    e+A.card = 1+v ∧
    e*y + (∑ i ∈ A, ((∑ j, max (m i j) (f i j*y)) -
      (∑ j, max (m j (some i)) (f j (some i)*t)))) = d-1/2+v*t
  (¬ ∃ v t B d, step k e y v t B d ∧ (0 < v ∨ ∀ i, t ≤ x i-1/2)) →
  let A := univ.filter (fun i => L i = k ∧ x i-1/2 ≤ y)
  0 < e ∧ ∃ i, L i = k ∧ y < x i-1/2 ∧
    (∀ j, L j = k → y < x j-1/2 → x i ≤ x j) ∧
    (e+∑ j ∈ A, ∑ l, f j l)*(x i-1/2) <
      e*y+(∑ j ∈ A, ∑ l, max (m j l) (f j l*y))+1/2 := by
  intro step stop A
  have he: 0 < e := by
    by_contra ng
    have low := safe.resolve_left ng
    obtain ⟨i,hi⟩ := live.resolve_left ng
    obtain ⟨j,hj⟩ := row_present L f contact mass k hk i hi
    let B := univ.filter (fun i => L i = k)
    obtain ⟨u,hu,left⟩ := exists_min_image B x ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    obtain ⟨b,d,h⟩ := zero_step L f m x k y contact mass out inc eq apart hk u
      (mem_filter.mp hu).2 (low u) (fun l hl => left l (mem_filter.mpr ⟨mem_univ _,hl⟩))
    apply stop
    have ez: e = 0 := by omega
    rw [ez]
    exact ⟨0,y,b,d,h,Or.inr low⟩
  have no: ¬ ∃ v t B d, step k e y v t B d :=
    fun go => stop (safe_step L f m x k e y he go)
  have nope (a:ℝ) (up: ∀ i, L i = k → i ∉ A → a ≤ x i-1/2)
      (lo: ∀ i ∈ A, x i+1/2 ≤ a) :
      (e+∑ j ∈ A, ∑ l, f j l)*a < e*y+(∑ j ∈ A, ∑ l, max (m j l) (f j l*y))+1/2 := by
    by_contra! h
    exact no (default_step L f m x k e y a contact mass out inc eq apart hk
      (by omega) up lo h)
  let R := univ.filter (fun i => L i = k ∧ y < x i-1/2)
  have isin (i) (hi: L i = k) (ni: i ∉ A): i ∈ R :=
    mem_filter.mpr ⟨mem_univ _,hi,lt_of_not_ge (fun z => ni (mem_filter.mpr ⟨mem_univ _,hi,z⟩))⟩
  have nonempty: R.Nonempty := by
    by_contra none
    let v := (e:ℝ)+∑ j ∈ A, ∑ l, f j l
    let t := e*y+(∑ j ∈ A, ∑ l, max (m j l) (f j l*y))+1/2
    have vn: 0 < v := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr he)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => (contact i j).1)
    have h := nope (max (y+1) (t/v)) (fun i hi ni => False.elim (none ⟨i,isin i hi ni⟩))
      (fun i hi => le_trans (by linarith only [(mem_filter.mp hi).2.2]) (le_max_left _ _))
    exact (h.not_ge (((div_le_iff₀ vn).mp (le_max_right (y+1) (t/v))).trans_eq (mul_comm _ _)))
  obtain ⟨i,hi,low⟩ := exists_min_image _ x nonempty
  obtain ⟨li,yi⟩ := (mem_filter.mp hi).2
  refine ⟨he,i,li,yi,fun j lj yj => low j (mem_filter.mpr ⟨mem_univ _,lj,yj⟩),
    nope _ (fun j lj nj => sub_le_sub (low j (isin j lj nj)) le_rfl) ?_⟩
  intro j hj
  obtain ⟨lj,yj⟩ := (mem_filter.mp hj).2
  have lt: x j < x i := by linarith
  have h := apart j i (fun ne => lt.ne (congrArg x ne)) (by omega) (lj.trans li.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr lt.le)] at h
  linarith only [h]

section
variable {N J:ℕ}

set_option maxHeartbeats 1800000 in
/-- A completed sequence of local decisions implies a legal
single-base construction. -/
lemma walk (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (H:ℕ) (e:ℕ → ℕ) (y:ℕ → ℝ) (P:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (top: ∀ i, L i ≤ H)
    (size: (J:ℝ) = 1+e 1+∑ i, f i none) (end': e (H+1) = 0)
    (cap: ∀ i, m i none ≤ f i none*(y 1+1))
    (pay: J*y 1+1/2+(∑ i, max (m i none-f i none*y 1) 0) ≤ J*P) :
  let step := fun (k e:ℕ) (y:ℝ) (v:ℕ) (t:ℝ) (A: Finset (Fin N)) (d:ℝ) =>
    (∀ i ∈ A, L i = k) ∧
    (∀ i, L i = k → i ∉ A → d ≤ x i-1/2 ∧ y ≤ x i-1/2 ∧ t ≤ x i-1/2) ∧
    (∀ i ∈ A, x i+1/2 ≤ d ∧ y ≤ d ∧ t ≤ d ∧
      ((d ≤ y+1 ∧ d ≤ t+1) ∨ d = x i+1/2)) ∧
    (0 < e → y ≤ d ∧ d ≤ y+1) ∧ (0 < v → t ≤ d ∧ d ≤ t+1) ∧
    e+A.card = 1+v ∧
    e*y + (∑ i ∈ A, ((∑ j, max (m i j) (f i j*y)) -
      (∑ j, max (m j (some i)) (f j (some i)*t)))) = d-1/2+v*t
  (∀ k, 1 ≤ k → k ≤ H → ∃ A d, step k (e k) (y k) (e (k+1)) (y (k+1)) A d) →
  ∃ S: Stack J, IsBalanced S ∧ HasSingleBase S ∧
    ∀ i, 0 < L i → ∃ j, x i-P ≤ S.x j := by
  intro step path
  have pick: ∀ k, ∃ A d, 1 ≤ k → k ≤ H →
      step k (e k) (y k) (e (k+1)) (y (k+1)) A d := by
    intro k
    by_cases h: 1 ≤ k ∧ k ≤ H
    · obtain ⟨A,d,s⟩ := path k h.1 h.2
      exact ⟨A,d,fun _ _ => s⟩
    exact ⟨∅,0,fun h1 h2 => False.elim (h ⟨h1,h2⟩)⟩
  choose A D ha using pick
  let d := fun k => if k = 0 then y 1+1 else D k
  let Q := univ.filter (fun i => 0 < L i ∧ i ∉ A (L i))
  have hs (k:ℕ) (hk: 1 ≤ k) (le: k ≤ H) :
      step k (e k) (y k) (e (k+1)) (y (k+1)) (A k) (d k) := by
    rw [show d k = D k from if_neg (by omega)]
    exact ha k hk le
  have who (i) (hi: i ∈ Q) := (mem_filter.mp hi).2
  have matchset (k) (hk: 1 ≤ k) (le: k ≤ H) :
      univ.filter (fun i => i ∉ Q ∧ L i = k) = A k := by
    ext i
    rw [mem_filter]
    constructor
    · rintro ⟨_,ni,li⟩
      by_contra ng
      exact ni (mem_filter.mpr ⟨mem_univ _,by omega,by rw [li]; exact ng⟩)
    intro mi
    have li := (hs k hk le).1 i mi
    exact ⟨mem_univ _,fun hi => (who i hi).2 (by rw [li]; exact mi),li⟩
  have trans (k) (hk: 1 ≤ k) (le: k ≤ H) (i: Fin N) (mi: i ∈ A k) :
      (∑ j, max (m i j) (f i j*y (L i)))-(∑ j, max (m j (some i)) (f j (some i)*y (L j))) =
        (∑ j, max (m i j) (f i j*y k))-(∑ j, max (m j (some i)) (f j (some i)*y (k+1))) := by
    have li := (hs k hk le).1 i mi
    rw [li]
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases nz: f j (some i) = 0
    · simp [nz]
    have lj: L j = L i+1 := ((contact j _).2 nz).1
    rw [lj,li]
  apply sweep L Q H f m x y d (fun i => e i) P contact mass out inc eq apart top
    (fun i hi => (who i hi).1) (if_pos rfl) cap size (by simp [end']) pay
  · intro i hi
    have p := who i hi
    exact (hs _ p.1 (top i)).2.1 i rfl p.2
  · intro i ni pos
    have m: i ∈ A (L i) := by
      by_contra nh
      exact ni (mem_filter.mpr ⟨mem_univ _,pos,nh⟩)
    exact (hs _ pos (top i)).2.2.1 i m
  · exact fun k => Nat.cast_nonneg _
  · intro k lt nz
    have pos: 0 < e (k+1) := Nat.pos_of_ne_zero (fun eq => nz (by simp [eq]))
    refine ⟨(hs _ (Nat.succ_pos k) lt).2.2.2.1 pos,?_⟩
    by_cases z: k = 0
    · subst k
      simp only [d,ite_true]
      exact ⟨by linarith,le_rfl⟩
    exact (hs k (Nat.pos_of_ne_zero z) lt.le).2.2.2.2.1 pos
  intro k hk le
  obtain ⟨force,moment⟩ := (hs k hk le).2.2.2.2.2
  dsimp only
  rw [matchset k hk le]
  constructor
  · exact_mod_cast force
  rw [sum_congr rfl (fun i mi => trans k hk le i mi)]
  exact moment
end

section
variable {N J:ℕ}

set_option maxHeartbeats 1300000 in
/-- Each affordable starting point with at least one reserve block
either works or leads to a strict obstruction. At the final row
even changes of the retained group and of the new endpoint are
insufficient. -/
lemma bottleneck (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (b P:ℝ) (r:ℕ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (size: (J:ℝ) = 1+r+∑ i, f i none) (reserve: 0 < r)
    (cap: ∀ i, m i none ≤ f i none*(b+1))
    (pay: J*b+1/2+(∑ i, max (m i none-f i none*b) 0) ≤ J*P) :
  let step := fun (k e:ℕ) (y:ℝ) (v:ℕ) (t:ℝ) (A: Finset (Fin N)) (d:ℝ) =>
    (∀ i ∈ A, L i = k) ∧
    (∀ i, L i = k → i ∉ A → d ≤ x i-1/2 ∧ y ≤ x i-1/2 ∧ t ≤ x i-1/2) ∧
    (∀ i ∈ A, x i+1/2 ≤ d ∧ y ≤ d ∧ t ≤ d ∧
      ((d ≤ y+1 ∧ d ≤ t+1) ∨ d = x i+1/2)) ∧
    (0 < e → y ≤ d ∧ d ≤ y+1) ∧ (0 < v → t ≤ d ∧ d ≤ t+1) ∧
    e+A.card = 1+v ∧
    e*y + (∑ i ∈ A, ((∑ j, max (m i j) (f i j*y)) -
      (∑ j, max (m j (some i)) (f j (some i)*t)))) = d-1/2+v*t
  (∃ S: Stack J, IsBalanced S ∧ HasSingleBase S ∧
    ∀ i, 0 < L i → ∃ j, x i-P ≤ S.x j) ∨
  ∃ (k:ℕ) (e:ℕ → ℕ) (y:ℕ → ℝ), 1 ≤ k ∧ e 1 = r ∧ y 1 = b ∧
    (∀ j, 1 ≤ j → j < k → ∃ A d, step j (e j) (y j) (e (j+1)) (y (j+1)) A d) ∧
    (¬ ∃ v t B d, step k (e k) (y k) v t B d) ∧
    let A := univ.filter (fun i => L i = k ∧ x i-1/2 ≤ y k)
    0 < e k ∧ ∃ i, L i = k ∧ y k < x i-1/2 ∧
      (∀ j, L j = k → y k < x j-1/2 → x i ≤ x j) ∧
      (e k+∑ j ∈ A, ∑ l, f j l)*(x i-1/2) <
        e k*y k+(∑ j ∈ A, ∑ l, max (m j l) (f j l*y k))+1/2 := by
  intro step
  let R := fun k (p q:ℕ × ℝ) =>
    (∃ A d, step k p.1 p.2 q.1 q.2 A d) ∧ (0 < q.1 ∨ ∀ i, q.2 ≤ x i-1/2)
  let n := fun k (p:ℕ × ℝ) => p.1 + (univ.filter fun i => k ≤ L i).card
  have dec: ∀ k a c, 0 < k → R k a c → n (k+1) c < n k a := by
    rintro k a c _ ⟨⟨A,d,h⟩,_⟩
    exact row_rank L _ _ _ A h.2.2.2.2.2.1 h.1
  obtain ⟨k,g,pos,start,run,stop⟩ := last_state R n dec (r,b)
  let e := fun j => (g j).1
  let y := fun j => (g j).2
  have e1: e 1 = r := by simp [e,start]
  have y1: y 1 = b := by simp [y,start]
  have path (j) (hj: 1 ≤ j) (lt: j < k) := (run j hj lt).1
  by_cases live: 0 < e k ∨ ∃ i, k ≤ L i
  · right
    have safe: 0 < e k ∨ ∀ i, y k ≤ x i-1/2 := by
      by_cases first: k = 1
      · exact Or.inl (by rw [first,e1]; exact reserve)
      have h := (run (k-1) (by omega) (by omega)).2
      rw [show k-1+1=k by omega] at h
      exact h
    have no: ¬ ∃ v t B d, step k (e k) (y k) v t B d ∧ (0 < v ∨ ∀ i, t ≤ x i-1/2) := by
      rintro ⟨v,t,B,d,h,g⟩
      exact stop ⟨(v,t),⟨B,d,h⟩,g⟩
    have h := blockage L f m x k (e k) (y k) contact mass out inc eq apart pos live safe no
    exact ⟨k,e,y,pos,e1,y1,path,fun go => no (safe_step L f m x k (e k) (y k) h.1 go),h⟩
  left
  push Not at live
  have eqk: k-1+1 = k := by omega
  apply walk L f m x (k-1) e y P contact mass out inc eq apart (fun i => by have := live.2 i; omega)
    (by rw [e1]; exact size) (by rw [eqk]; omega) (by rw [y1]; exact cap) (by rw [y1]; exact pay)
  intro j hj le
  exact path j hj (by omega)
end

set_option maxHeartbeats 1600000 in
/-- Place a new block below the original base with its right
endpoint at the original pressure point. -/
lemma deeper (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S) :
    ∃ T: Stack (N+1), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i + (1/2)/(1+N) ≤ T.x j := by
  obtain ⟨valid,F,p,nn,edge,mass,torque⟩ := hs
  obtain ⟨b,_,only⟩ := one
  let q := min (p b none) 0
  let z := q-1/2
  let P := q-(1/2)/(1+N)
  let V := Option (Fin N)
  let L: V → ℕ := fun i => i.elim 1 (fun j => S.layer j+1)
  let x: V → ℝ := fun i => i.elim z S.x
  let m := fun i j => F i j*p i j
  have act (i) (nz: F i none ≠ 0): p i none = q := by
    have e: i = b := only _ (edge _ _ nz).1
    subst i
    exact (min_eq_left (show p b none ≤ 0 from (edge _ _ nz).2.2)).symm
  have total: ∑ i, F i none = (N:ℝ) := by
    have h := size_force S.layer F (fun i => by rw [if_neg (show 0 < S.layer i from (valid.1 i).1).ne']; exact mass i)
    have z: (univ.filter fun i => S.layer i = 0) = ∅ :=
      filter_eq_empty_iff.mpr (fun i _ => (show 0 < S.layer i from (valid.1 i).1).ne')
    simpa [z] using h
  have first: ∑ i, m i none = N*q := by
    rw [← total,sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases h: F i none = 0
    · simp [m,h]
    simp [m,act i h]
  have claim: ∃ T: Stack (N+1), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i: V, ∃ j, T.x j = x i-P := by
    apply network (fun a: Fin N × V => some a.1) Prod.snd
      (fun a => F a.1 a.2) (fun a => m a.1 a.2) x L none (z+N*q) P
    · intro i
      cases i with
      | none => exact Nat.zero_lt_one
      | some i => exact Nat.succ_pos _
    · intro i
      cases i with
      | none => simp [L]
      | some i => simp [L,(show 0 < S.layer i from (valid.1 i).1).ne']
    · intro i j ne e
      cases i <;> cases j <;> simp only [L,Option.elim_none,Option.elim_some] at e
      · exact False.elim (ne rfl)
      · rename_i j
        have := (valid.1 j).1
        omega
      · rename_i i
        have := (valid.1 i).1
        omega
      exact valid.2 _ _ (fun h => ne (congrArg some h)) (Nat.succ.inj e)
    · rintro ⟨i,j⟩
      change 0 ≤ F i j ∧ (F i j ≠ 0 → S.layer i+1 = L j+1) ∧
        |F i j*S.x i-m i j| ≤ F i j/2 ∧ |F i j*x j-m i j| ≤ F i j/2
      by_cases h: F i j = 0
      · simp [h,m]
      obtain ⟨e,hi,hj⟩ := edge i j h
      have arm (y:ℝ) (hy: p i j ∈ Set.Icc (y-1/2) (y+1/2)) :
          |F i j*y-m i j| ≤ F i j/2 := by
        dsimp only [m]
        rw [abs_le]
        constructor <;> linarith only [mul_le_mul_of_nonneg_left hy.1 (nn i j),
          mul_le_mul_of_nonneg_left hy.2 (nn i j)]
      refine ⟨nn i j,fun _ => ?_,arm _ hi,arm _ ?_⟩
      · cases j <;> exact congrArg Nat.succ e
      cases j with
      | some j => exact hj
      | none =>
        change p i none ∈ Set.Icc (q-1/2-1/2) (q-1/2+1/2)
        rw [act i h]
        constructor <;> linarith
    · intro a
      rw [Fintype.sum_prod_type,Fintype.sum_option]
      have h := matrix_accounts F (fun i => a (some i)) (a none)
      have e: ∀ j: V, j.elim (a none) (fun i => a (some i)) = a j := by
        intro j; cases j <;> rfl
      simp only [mass,add_sub_cancel_right,one_mul,e,total] at h
      simp only [Nat.cast_add,Nat.cast_one]
      linarith only [h]
    · intro a
      rw [Fintype.sum_prod_type,Fintype.sum_option]
      have h := matrix_accounts m (fun i => a (some i)) (a none)
      have e: ∀ j: V, j.elim (a none) (fun i => a (some i)) = a j := by
        intro j; cases j <;> rfl
      have t (i): ∑ j, m i j = S.x i + ∑ k, m k (some i) := torque i
      simp only [t,add_sub_cancel_right,e,first] at h
      simp only [x,Option.elim_none,Option.elim_some]
      linarith only [h]
    · simp only [Nat.cast_add,Nat.cast_one,x,Option.elim_none,z,abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]
    · have hp: (0:ℝ) < 1+N := by positivity
      simp only [P,z,Nat.cast_add,Nat.cast_one]
      have e := div_mul_cancel₀ ((1:ℝ)/2) hp.ne'
      linarith only [e]
  obtain ⟨T,bt,st,hit⟩ := claim
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit (some i)
  refine ⟨j,?_⟩
  rw [hj]
  simp only [x,Option.elim_some,P]
  linarith only [show q ≤ 0 from min_le_right _ _]

set_option maxHeartbeats 1500000 in
/-- Use one additional label to support an arbitrary set of active
vertices whenever the terminal resultants fit a unit interval. -/
lemma pack_one (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (u: Fin N) (c P:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (live: 0 < L u)
    (cap: ∀ i, |m i none-f i none*c| ≤ f i none/2)
    (pay: c+(∑ i, m i none) ≤ (1+∑ i, f i none)*P) :
    let n := N - (univ.filter fun i => L i = 0).card + 1
    ∃ (S: Stack n) (i: Fin n), IsBalanced S ∧ HasSingleBase S ∧ x u-P ≤ S.x i := by
  intro n
  let Q := univ.filter (fun i => L i ≠ 0)
  have active (i): i ∈ Q ↔ L i ≠ 0 := by simp [Q]
  have count: (n:ℝ) = 1+∑ i, f i none := by
    unfold n
    rw [size_force L f mass,Nat.cast_succ,add_comm]
  let T := c+∑ i, m i none
  let z := fun i => if i ∈ Q then x i else c
  have phys (i j): 0 ≤ f i j ∧ (f i j ≠ 0 → L i = j.elim 0 L + 1) ∧
        |f i j*z i-m i j| ≤ f i j/2 ∧ |f i j*j.elim c z-m i j| ≤ f i j/2 := by
    by_cases h: f i j = 0
    · have a := out i j
      simp only [h,zero_mul] at a
      simp only [h,zero_mul]
      exact ⟨le_rfl,fun g => (g rfl).elim,a,a⟩
    obtain ⟨l,t⟩ := (contact i j).2 h
    have e: z i = x i := if_pos ((active _).mpr (by omega))
    rw [e]
    refine ⟨(contact i j).1,fun _ => ?_,out i j,?_⟩
    · cases j <;> exact l
    cases j with
    | none => rw [Option.elim_none,abs_sub_comm]; exact cap i
    | some j =>
      have lj: 0 < L j := t.resolve_left (by simp)
      rw [Option.elim_some,show z j=x j from if_pos ((active j).mpr lj.ne'),abs_sub_comm]
      exact inc j i
  have counts (a: Fin N → ℝ): ∑ i, ((∑ j, f i j)-(∑ j, f j (some i)))*a i =
      ∑ i ∈ Q, a i := by
    simp [Q,sum_filter,mass,ite_mul]
  have weights (a: Fin N → ℝ): ∑ i, ((∑ j, m i j)-(∑ j, m j (some i)))*a i =
      ∑ i ∈ Q, x i*a i := by
    rw [show Q = univ.filter (fun i => L i ≠ 0) from rfl,sum_filter]
    apply sum_congr rfl
    intro i _
    have hi := eq i
    simp only [sum_sub_distrib,← sum_mul,mass] at hi
    by_cases zero: L i = 0
    · rw [if_neg (not_not.mpr zero)]
      rw [if_pos zero] at hi
      rw [show (∑ j, m i j)-(∑ j, m j (some i)) = 0 by linarith only [hi],zero_mul]
    rw [if_pos zero]
    rw [if_neg zero] at hi
    rw [show (∑ j, m i j)-(∑ j, m j (some i)) = x i by linarith only [hi]]
  have room: |n*c-T| ≤ (n:ℝ)/2 := by
    have h := abs_sum_le_sum_abs (fun i => m i none-f i none*c) univ
    have le := h.trans (sum_le_sum (fun i _ => cap i))
    rw [sum_sub_distrib,← sum_mul,show (∑ i, f i none/2) = (∑ i, f i none)/2 by
      simp only [div_eq_mul_inv,← sum_mul]] at le
    rw [count,show (1+∑ i, f i none)*c-T =
        (∑ i, f i none)*c-(∑ i, m i none) by unfold T; ring,abs_sub_comm]
    linarith only [le]
  have claim: ∃ S: Stack n, IsBalanced S ∧ HasSingleBase S ∧
       ∀ i, ∃ j, S.x j = z i-P := by
    apply fuse L Q 0 f m (fun _ => 0) (fun _ => 0) x (fun _ => c) T P
      (fun i hi => by rw [active] at hi; omega)
      (fun i hi => Nat.pos_of_ne_zero ((active i).mp hi))
      (fun i hi j _ ne => apart i j ne (Nat.pos_of_ne_zero ((active i).mp hi)))
      (fun i hi eq => by rw [active] at hi; omega)
      phys (fun k hk => by omega) _ _ room (by rw [count]; exact pay)
    · intro a b _
      rw [matrix_accounts,counts,count]
      simp only [range_zero,sum_empty,add_zero,sum_range_succ]
      ring
    intro a b _
    rw [matrix_accounts,weights]
    simp only [range_zero,sum_empty,add_zero,sum_range_succ,T]
    ring
  obtain ⟨S,bal,one,hit⟩ := claim
  obtain ⟨j,hj⟩ := hit u
  exact ⟨S,j,bal,one,by rw [hj,show z u=x u from if_pos ((active u).mpr live.ne')]⟩

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049


set_option maxHeartbeats 920000 in
/-- A single base, two supports and a crosspiece followed by a column.
Only the two units at level one need a separation constraint. The
column load may be zero, so the four-block limiting case is included. -/
lemma saddle_now (n:ℕ) (hn: 4 ≤ n) (nb: n ≤ N) (u:ℝ)
    (hu: 3/2 ≤ u) (lim: 2*u ≤ (n:ℝ)-1)
    (d:ℝ) (bound: d ≤ 3/2-(1/2)/u-(u+1/2)/(n:ℝ)) :
    ∃ (S: Stack n) (i: Fin n), IsBalanced S ∧ HasSingleBase S ∧ d ≤ S.x i := by
  let v := (n:ℝ)-1-u
  let a := 1 - (1/2)/u
  have hv: u ≤ v := by unfold v; linarith only [lim]
  have uv: u+v = n-1 := by unfold v; ring
  obtain ⟨al,ar,ua,left,z,zl,zr,ba⟩ := saddle_geometry u v hu hv
  let T := fun i:ℕ => ((n - (i+1):ℕ):ℝ)
  let F := fun (A B C D t:ℝ) => show Fin N → Option (Fin N) → ℝ from fun i j =>
    Option.elim j (if i.val = 0 then A else if i.val = 1 then B else 0) fun k =>
      if k.val = 0 then (if i.val = 2 then C else 0) else
      if k.val = 1 then (if i.val = 2 then D else 0) else
      if i.val = k.val+1 then T i.val*t else 0
  let L := fun i: Fin N => if i.val+1 < n then max 1 i.val else 0
  let x := fun i: Fin N => if i.val = 0 then a+1/2 else if i.val ≤ 2 then a-1/2 else z
  let g := F u v (u-1) (v-1) 1
  let m := F u 0 ((u-1)*a) (1/2-a) z
  let b: Fin N := ⟨0,by omega⟩
  let R := fun i j => x i+1 ≤ x j
  have lu: 0 < L b := by simp [L,b,show 0+1<n by omega]
  have cmp: ∀ i j, i ≠ j → 0 < L i → L i = L j → R i j ∨ R j i := by
    intro i j ne pos eq
    have ij: i.val ≠ j.val := fun e => ne (Fin.ext e)
    have cases: (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by
      unfold L at pos eq
      split_ifs at pos eq <;> omega
    rcases cases with ⟨hi,hj⟩|⟨hi,hj⟩
    · right
      norm_num [R,x,hi,hj]
      linarith
    left
    norm_num [R,x,hi,hj]
    linarith
  have co := saddle_contact n hn nb u v a z hu hv al ar zl zr left
  obtain ⟨mass,eq,gs,ms⟩ := saddle_balance n hn nb u v a z uv ua ba
  have ct: ∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 → L i = supportLayer L j + 1 ∧
      (j = none ∨ 0 < supportLayer L j)) := fun i j => ⟨(co i j).1,(co i j).2.1⟩
  have nf: N - (univ.filter fun i => L i = 0).card + 1 = n := by
    have sz := size_force L g mass
    have s: ((N-(univ.filter fun i => L i = 0).card+1:ℕ):ℝ) = n := by
      rw [Nat.cast_add,Nat.cast_one,← sz,gs,uv]
      ring
    exact_mod_cast s
  have pay: 1/2 + (∑ i, m i none) ≤ (1+∑ i, g i none)*(x b-d) := by
    have pn: (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [gs,uv,ms,show 1+((n:ℝ)-1) = n by ring]
    have x0: x b = a+1/2 := by simp [x,b]
    have p: (u+1/2)/(n:ℝ) ≤ x b-d := by
      rw [x0]
      unfold a
      linarith only [bound]
    linarith only [(div_le_iff₀ pn).mp p]
  have far: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j| := by
    intro i j ij pos eq
    rcases cmp i j ij pos eq with a|a
    · unfold R at a
      exact le_trans (by linarith only [a]: 1 ≤ -(x i-x j)) (neg_le_abs _)
    unfold R at a
    exact le_trans (by linarith only [a]: 1 ≤ x i-x j) (le_abs_self _)
  have got := pack_one L g m x b (1/2) (x b-d) ct mass
    (fun i j => (co i j).2.2.1) (fun i k => (co k (some i)).2.2.2)
    eq far lu (fun i => (co i none).2.2.2) pay
  dsimp only at got
  rw [nf] at got
  simpa only [sub_sub_cancel] using got

lemma close_low_now (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (u: Fin N) (d:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (cap: ∀ i, m i none ≤ f i none/2)
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (base: L u = 1) (two: 2 ≤ (univ.filter fun i => L i = 1).card) :
    let n := N - (univ.filter fun i => L i = 0).card + 2
    (1+∑ j, f j none)*d + (∑ i, max (m i none) (-(f i none/2))) ≤
      (1+∑ j, f j none)*x u →
    ∃ (S: Stack n) (i: Fin n), IsBalanced S ∧ HasSingleBase S ∧ d ≤ S.x i := by
  intro n price
  have sumc: (univ.filter fun i => L i = 0).card +
      (univ.filter fun i => ¬L i = 0).card = N := by
    simpa only [card_univ,Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) (fun i => L i = 0)
  have ss: (univ.filter fun i => L i = 1) ⊆ (univ.filter fun i => ¬L i = 0) := by
    intro i hi
    have := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hn: 4 ≤ n := by
    have := card_le_card ss
    unfold n
    omega
  have M: 1 + (∑ j, f j none) = (n:ℝ)-1 := by
    unfold n
    rw [size_force L f mass,Nat.cast_add,Nat.cast_ofNat]
    ring
  obtain ⟨w,le⟩ := terminal_bound L f m x u d contact mass price cap out inc eq base
  rw [M] at le
  obtain ⟨b,hb,bc,gain⟩ := balance_load n (f u none) (by exact_mod_cast hn) w
  exact saddle_now n hn (le_refl n) b hb bc d (by linarith only [gain,le])

section
variable {V E: Type} [Fintype V] [Fintype E]

/-- Nonnegative representation in the cone of finitely many vectors. -/
lemma conic (v: E → V → ℝ) (u: V → ℝ)
    (test: ∀ a: V → ℝ, (∀ e, 0 ≤ ∑ i, v e i*a i) → 0 ≤ ∑ i, u i*a i) :
    ∃ f: E → ℝ, (∀ e, 0 ≤ f e) ∧ ∀ i, ∑ e, v e i*f e = u i := by
  classical
  let J := (V → ℝ) × (E → ℝ)
  let A := fun (y: J) e => (∑ i, v e i*y.1 i)-y.2 e
  let C := fun (y: J) => ∑ i, u i*y.1 i
  let valid := fun y: J => ∀ e, 0 ≤ y.2 e
  let mix := fun (r:ℝ) (y: J) (s:ℝ) (z: J) =>
    ((fun i => r*y.1 i+s*z.1 i),fun e => r*y.2 e+s*z.2 e)
  have comb: ∀ r y s z, 0 ≤ r → valid y → 0 ≤ s → valid z →
      valid (mix r y s z) ∧ C (mix r y s z) ≤ r*C y+s*C z ∧
        ∀ e, A (mix r y s z) e = r*A y e+s*A z e := by
    intro r y s z p hy q hz
    have eq (a: V → ℝ): ∑ i, a i*(r*y.1 i+s*z.1 i) =
        r*(∑ i, a i*y.1 i)+s*(∑ i, a i*z.1 i) := by
      simp only [mul_add,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    exact ⟨fun e => add_nonneg (mul_nonneg p (hy e)) (mul_nonneg q (hz e)),
      (eq u).le,fun e => by simp only [A,mix,eq]; ring⟩
  have zero: ∀ y, valid y → (∀ e ∈ univ, A y e = 0) → 0 ≤ C y := by
    intro y h he
    exact test y.1 fun e => (h e).trans_eq (sub_eq_zero.mp (he e (mem_univ _))).symm
  let d:ℝ → V → J := fun r i => (fun j => if i = j then r else 0, fun _ => 0)
  let b: E → J := fun e => (fun _ => 0,fun j => if e = j then 1 else 0)
  let R := univ.image (d 1) ∪ univ.image (d (-1)) ∪ univ.image b
  have vr: ∀ y ∈ R, valid y := by
    intro y hy
    simp only [R,mem_union,mem_image,mem_univ,true_and] at hy
    rcases hy with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨e,rfl⟩
    · exact fun _ => le_rfl
    · exact fun _ => le_rfl
    intro j
    simp only [b]
    split <;> norm_num
  obtain ⟨f,h⟩ := separate univ A C mix valid comb zero R vr
  refine ⟨f,?_,?_⟩
  · intro e
    have z := h (b e) (mem_union_right _ (mem_image_of_mem b (mem_univ e)))
    simpa [A,C,b,ite_mul] using z
  intro i
  have pos := h (d 1 i)
    (mem_union_left _ (mem_union_left _ (mem_image_of_mem (d 1) (mem_univ i))))
  have neg := h (d (-1) i)
    (mem_union_left _ (mem_union_right _ (mem_image_of_mem (d (-1)) (mem_univ i))))
  simp [A,C,d,mul_ite] at pos neg
  exact le_antisymm pos neg
end

section
variable {V E: Type} [Fintype V] [Fintype E] [DecidableEq V]

set_option maxHeartbeats 1300000 in
/-- Each upper level set contributes its directed cut capacity to
the positive part of the weighted edge differences. -/
lemma sum_cuts (s t: E → V) (c: E → ℝ) (d: V → ℝ)
    (zero: ∑ i, d i = 0)
    (cuts: ∀ S: Finset V, ∑ i ∈ S, d i ≤
      ∑ e, if s e ∈ S ∧ t e ∉ S then c e else 0)
    (a: V → ℝ) :
    ∑ i, d i*a i ≤ ∑ e, c e*max (a (s e)-a (t e)) 0 := by
  classical
  have lift (n:ℕ) (b: V → ℝ) (nn: ∀ i, 0 ≤ b i)
      (count: (univ.filter fun i => 0 < b i).card = n) :
      ∑ i, d i*b i ≤ ∑ e, c e*max (b (s e)-b (t e)) 0 := by
    induction n using Nat.strong_induction_on generalizing b with
    | h n ih =>
      let S := univ.filter fun i => 0 < b i
      have mem (i): i ∈ S ↔ 0 < b i := by simp [S]
      by_cases empty: ¬S.Nonempty
      · have all (i): b i = 0 :=
          le_antisymm (le_of_not_gt fun p => empty ⟨i,(mem i).mpr p⟩) (nn i)
        simp [all]
      obtain ⟨i,hi,low⟩ := exists_min_image S b (not_not.mp empty)
      have pos := (mem i).mp hi
      let g := fun j => if j ∈ S then b j-b i else b j
      have off (j) (hj: j ∉ S): b j = 0 :=
        le_antisymm (le_of_not_gt (fun z => hj ((mem j).mpr z))) (nn j)
      have dd (j): 0 ≤ g j := by
        unfold g
        split
        · exact sub_nonneg.mpr (low j (by assumption))
        exact nn _
      have sub: (univ.filter fun j => 0 < g j) ⊂ S := by
        constructor
        · intro j hj
          by_contra ng
          have z := (mem_filter.mp hj).2
          simp [g,ng,off _ ng] at z
        intro he
        have z := (mem_filter.mp (he hi)).2
        simp [g,hi] at z
      have prev := ih _ (lt_of_lt_of_eq (card_lt_card sub) count) g dd rfl
      have lb: (∑ j, d j*b j) = (∑ j, d j*g j) + b i*(∑ j ∈ S, d j) := by
        rw [show (∑ j ∈ S, d j) = ∑ j, if j ∈ S then d j else 0 by
          rw [← sum_filter]; simp,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        unfold g
        split <;> ring
      have ub: (∑ e, c e*max (b (s e)-b (t e)) 0) =
          (∑ e, c e*max (g (s e)-g (t e)) 0) +
            b i*(∑ e, if s e ∈ S ∧ t e ∉ S then c e else 0) := by
        rw [mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases u: s e ∈ S <;> by_cases v: t e ∈ S
        · simp [g,u,v]
        · have g1 := dd (s e)
          have b1 := nn (s e)
          simp only [g,if_pos u] at g1
          simp [g,u,v,off _ v,max_eq_left b1,max_eq_left g1]
          ring
        · have g2 := dd (t e)
          simp only [g,if_pos v] at g2
          simp [g,u,v,off _ u,max_eq_right (neg_nonpos.mpr (nn (t e))),
            sub_nonneg.mp g2]
        simp [g,u,v]
      rw [lb,ub]
      exact add_le_add prev (mul_le_mul_of_nonneg_left (cuts S) pos.le)
  obtain ⟨r,hr⟩ := (univ.image a).bddBelow
  have p := lift _ (fun i => a i-r)
    (fun i => sub_nonneg.mpr (hr (mem_image_of_mem a (mem_univ i)))) rfl
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,zero,zero_mul,sub_zero,sub_sub_sub_cancel_right] using p
end

section
variable {V E: Type} [Fintype V] [Fintype E] [DecidableEq V]

set_option maxHeartbeats 1500000 in
/-- A capacitated flow exists if each source set can export its excess. -/
lemma cap_flow (s t: E → V) (c: E → ℝ) (d: V → ℝ)
    (nn: ∀ e, 0 ≤ c e) (zero: ∑ i, d i = 0)
    (cuts: ∀ S: Finset V, ∑ i ∈ S, d i ≤
      ∑ e, if s e ∈ S ∧ t e ∉ S then c e else 0) :
    ∃ f: E → ℝ, (∀ e, 0 ≤ f e ∧ f e ≤ c e) ∧
      ∀ a: V → ℝ, ∑ e, f e*(a (s e)-a (t e)) = ∑ i, d i*a i := by
  classical
  let I := V ⊕ E
  let r := fun (e: E) (i: V) => (if s e = i then (1:ℝ) else 0)-(if t e = i then 1 else 0)
  let δ := fun (e j: E) => if e = j then (1:ℝ) else 0
  let v: E ⊕ E → I → ℝ := Sum.elim
    (fun e => Sum.elim (r e) (δ e)) (fun e => Sum.elim (fun _ => 0) (δ e))
  let u: I → ℝ := Sum.elim d c
  have good (g: I → ℝ) (h: ∀ e, 0 ≤ ∑ i, v e i*g i): 0 ≤ ∑ i, u i*g i := by
    have test := sum_cuts s t c d zero cuts (fun i => -g (.inl i))
    have cap (e: E) :
        c e*max (-g (.inl (s e))- -g (.inl (t e))) 0 ≤ c e*g (.inr e) := by
      have l := h (.inl e)
      have p := h (.inr e)
      rw [Fintype.sum_sum_type] at l p
      simp [v,r,δ,sub_mul,sum_sub_distrib,ite_mul] at l p
      exact mul_le_mul_of_nonneg_left (max_le (by linarith only [l]) p) (nn e)
    have tot := test.trans (sum_le_sum (fun e _ => cap e))
    rw [Fintype.sum_sum_type]
    simp only [u,Sum.elim_inl,Sum.elim_inr]
    simp only [mul_neg,sum_neg_distrib] at tot
    linarith only [tot]
  obtain ⟨f,p,repr⟩ := conic v u good
  refine ⟨fun e => f (.inl e),fun e => ⟨p _,?_⟩,fun a => ?_⟩
  · have eq := repr (.inr e)
    simp [Fintype.sum_sum_type,v,u,δ,ite_mul] at eq
    exact (le_add_of_nonneg_right (p (.inr e))).trans_eq eq
  have eq (i: V): ∑ e, r e i*f (.inl e) = d i := by
    simpa [Fintype.sum_sum_type,v,u] using repr (.inl i)
  have act (e: E): ∑ i, r e i*a i = a (s e)-a (t e) := by
    simp [r,sub_mul,sum_sub_distrib,ite_mul]
  simp only [← act,← eq,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end

section
variable {V E: Type} [Fintype V] [Fintype E] [DecidableEq V]

set_option maxHeartbeats 1500000 in
/-- A demand can be met by real transfers in prescribed intervals
if and only if all directed cuts have sufficient net capacity. -/
lemma bounded_flow (s t: E → V) (l r: E → ℝ) (d: V → ℝ)
    (ord: ∀ e, l e ≤ r e) (zero: ∑ i, d i = 0) :
    (∃ m: E → ℝ, (∀ e, l e ≤ m e ∧ m e ≤ r e) ∧
      ∀ a: V → ℝ, ∑ e, m e*(a (s e)-a (t e)) = ∑ i, d i*a i) ↔
    ∀ S: Finset V, ∑ i ∈ S, d i ≤
      ∑ e, if s e ∈ S then if t e ∈ S then 0 else r e else
        if t e ∈ S then -l e else 0 := by
  classical
  let k := fun (e: E) (i: V) => (if s e = i then l e else 0)-(if t e = i then l e else 0)
  let D := fun i => d i-∑ e, k e i
  have act (a: V → ℝ): ∑ i, D i*a i = (∑ i, d i*a i) - ∑ e, l e*(a (s e)-a (t e)) := by
    simp only [D,sub_mul,sum_sub_distrib,sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun e _ => by simp [k,sub_mul,sum_sub_distrib,ite_mul,mul_sub]
  let b := fun (S: Finset V) (i: V) => if i ∈ S then (1:ℝ) else 0
  have delta (S: Finset V) (f: V → ℝ): ∑ i, f i*b S i = ∑ i ∈ S, f i := by
    simp [b,mul_ite]
  constructor
  · rintro ⟨m,h,eq⟩ S
    rw [← delta S d,← eq]
    refine sum_le_sum fun e _ => ?_
    by_cases u: s e ∈ S <;> by_cases v: t e ∈ S <;> simp [u,v,b,h e]
  intro cuts
  have zd: ∑ i, D i = 0 := by simpa [zero] using act (fun _ => 1)
  have cut (S: Finset V): ∑ i ∈ S, D i ≤
      ∑ e, if s e ∈ S ∧ t e ∉ S then r e-l e else 0 := by
    rw [← delta S D,act,delta,sub_le_iff_le_add,← sum_add_distrib]
    apply (cuts S).trans_eq
    refine sum_congr rfl fun e _ => ?_
    by_cases u: s e ∈ S <;> by_cases v: t e ∈ S <;> simp [u,v,b]
  obtain ⟨f,fe,repr⟩ := cap_flow s t (fun e => r e-l e) D
    (fun e => sub_nonneg.mpr (ord e)) zd cut
  refine ⟨fun e => f e+l e,fun e => ⟨le_add_of_nonneg_left (fe e).1,
    le_sub_iff_add_le.mp (fe e).2⟩,fun a => ?_⟩
  simp only [add_mul,sum_add_distrib,repr,act,sub_add_cancel]
end

section
variable {V: Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1500000 in
/-- Fixed magnitudes and centres. The allowable change of first
moment across a contact is exactly the slack at the tighter arm. -/
lemma moment_flow (f m: V → V → ℝ) (x d: V → ℝ)
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (inc: ∀ i j, |m i j-f i j*x j| ≤ f i j/2)
    (zero: ∑ i, d i = 0) :
    (∃ h: V → V → ℝ, (∀ i j, |f i j*x i-h i j| ≤ f i j/2 ∧
      |h i j-f i j*x j| ≤ f i j/2) ∧
      ∀ i, (∑ j, (h i j-m i j)) - (∑ j, (h j i-m j i)) = d i) ↔
    ∀ S: Finset V, ∑ i ∈ S, d i ≤
      ∑ i, ∑ j, if i ∈ S then if j ∈ S then 0 else
        min (f i j*x i) (f i j*x j) + f i j/2 - m i j else
        if j ∈ S then m i j - max (f i j*x i) (f i j*x j) + f i j/2 else 0 := by
  let l := fun e: V × V => max (f e.1 e.2*x e.1) (f e.1 e.2*x e.2)
                              - f e.1 e.2/2 - m e.1 e.2
  let r := fun e: V × V => min (f e.1 e.2*x e.1) (f e.1 e.2*x e.2)
                              + f e.1 e.2/2 - m e.1 e.2
  have arm (i j: V) (z:ℝ) :
      l (i,j) ≤ z ∧ z ≤ r (i,j) ↔
        |f i j*x i-(m i j+z)| ≤ f i j/2 ∧ |m i j+z-f i j*x j| ≤ f i j/2 := by
    simp only [l,r,abs_le,sub_le_iff_le_add,le_sub_iff_add_le,max_le_iff]
    rw [← sub_le_iff_le_add (a:=z + m i j),le_min_iff]
    constructor
    · rintro ⟨⟨a,b⟩,c,e⟩
      constructor <;> constructor <;> linarith only [a,b,c,e]
    rintro ⟨⟨a,b⟩,c,e⟩
    constructor <;> constructor <;> linarith only [a,b,c,e]
  have ord (e): l e ≤ r e := by
    obtain ⟨i,j⟩ := e
    have h := (arm i j 0).mpr (by simpa using And.intro (out i j) (inc i j))
    exact h.1.trans h.2
  have cuts := bounded_flow Prod.fst Prod.snd l r d ord zero
  have neg (i j: V): -l (i,j) = m i j - max (f i j*x i) (f i j*x j) + f i j/2 := by
    unfold l; ring
  simp only [Fintype.sum_prod_type,neg] at cuts
  rw [← show (∃ g: V × V → ℝ, (∀ e, l e ≤ g e ∧ g e ≤ r e) ∧
        ∀ a: V → ℝ, (∑ i, ∑ j, g (i,j)*(a i-a j)) = ∑ i, d i*a i) ↔ _ from cuts]
  constructor
  · rintro ⟨h,hh,eq⟩
    refine ⟨fun e => h e.1 e.2-m e.1 e.2,?_,fun a => ?_⟩
    · rintro ⟨i,j⟩
      apply (arm i j _).mpr
      simpa using hh i j
    simp only [mul_sub,sum_sub_distrib,← eq,sub_mul,sum_mul]
    rw [sum_comm (f := fun i j => m i j*a j),sum_comm (f := fun i j => h i j*a j)]
  rintro ⟨g,hg,eq⟩
  refine ⟨fun i j => m i j+g (i,j),fun i j => (arm i j _).mp (hg _),fun i => ?_⟩
  have y := eq (fun j => if j=i then 1 else 0)
  simp [mul_sub,sum_sub_distrib,mul_ite] at y
  simpa using y
end

section
variable {V: Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1500000 in
/-- Transfer first moment up to the capacity of a minimum cut. -/
lemma cut_capacity (f m: V → V → ℝ) (x: V → ℝ) (r l: V) (ne: r ≠ l)
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (inc: ∀ i j, |m i j-f i j*x j| ≤ f i j/2) :
    let b := fun (i j) => min (f i j*x i) (f i j*x j) + f i j/2
    let a := fun (i j) => max (f i j*x i) (f i j*x j) - f i j/2
    let C := fun (S: Finset V) => ∑ i, ∑ j, if i ∈ S then if j ∈ S then 0 else
        b i j - m i j else if j ∈ S then m i j - a i j else 0
    ∃ S: Finset V, r ∈ S ∧ l ∉ S ∧ 0 ≤ C S ∧ (∀ T, r ∈ T → l ∉ T → C S ≤ C T) ∧
      ∀ p:ℝ, 0 ≤ p → p ≤ C S →
        let d := fun i => (if i = r then p else 0)-(if i = l then p else 0)
        ∃ h: V → V → ℝ, (∀ i j, |f i j*x i-h i j| ≤ f i j/2 ∧
          |h i j-f i j*x j| ≤ f i j/2) ∧
          (∀ i, (∑ j, (h i j-m i j)) - (∑ j, (h j i-m j i)) = d i) := by
  intro b a C
  have bounds (i j: V) (z:ℝ) (ho: |f i j*x i-z| ≤ f i j/2)
      (hi: |z-f i j*x j| ≤ f i j/2): a i j ≤ z ∧ z ≤ b i j := by
    rw [abs_le] at ho hi
    constructor
    · unfold a
      rw [sub_le_iff_le_add,max_le_iff]
      constructor <;> linarith only [ho,hi]
    unfold b
    rw [← sub_le_iff_le_add,le_min_iff]
    constructor <;> linarith only [ho,hi]
  have nn (T: Finset V): 0 ≤ C T := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    have h := bounds i j _ (out i j) (inc i j)
    split <;> split <;> first | exact le_rfl | exact sub_nonneg.mpr h.1 | exact sub_nonneg.mpr h.2
  obtain ⟨S,hs,low⟩ := exists_min_image (univ.filter fun T: Finset V => r ∈ T ∧ l ∉ T)
    C ⟨{r},by simp [Ne.symm ne]⟩
  obtain ⟨hr,hl⟩ := (mem_filter.mp hs).2
  have minC (T) (u: r ∈ T) (v: l ∉ T) := low T (mem_filter.mpr ⟨mem_univ _,u,v⟩)
  refine ⟨S,hr,hl,nn S,minC,?_⟩
  intro p hp le d
  have delta (T: Finset V): (∑ i ∈ T, d i) =
      (if r ∈ T then p else 0) - (if l ∈ T then p else 0) := by
    simp [d,sum_sub_distrib]
  have cut (T: Finset V): ∑ i ∈ T, d i ≤ C T := by
    rw [delta]
    by_cases u: r ∈ T <;> by_cases v: l ∈ T <;> simp only [u,v,ite_true,ite_false,sub_self,
      sub_zero,zero_sub]
    · exact nn _
    · exact le.trans (minC T u v)
    · exact (neg_nonpos.mpr hp).trans (nn _)
    exact nn _
  obtain ⟨h,hh,he⟩ := (moment_flow f m x d out inc (by simp [delta])).mpr (by
    intro T
    have norm (i j): m i j-a i j = m i j-max (f i j*x i) (f i j*x j) + f i j/2 := by
      unfold a; ring
    simpa only [C,b,norm] using cut T)
  exact ⟨h,hh,he⟩
end

set_option maxHeartbeats 1500000 in
/-- Realise a feasible internal transfer by leaving the magnitudes
unchanged and subtracting the required divergence at the bottom. -/
lemma land (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x d: Fin N → ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (off: ∀ i, f i none = 0 → d i = 0)
    (g: Fin N → Fin N → ℝ)
    (arm: ∀ i j, |f i (some j)*x i-g i j| ≤ f i (some j)/2 ∧
      |g i j-f i (some j)*x j| ≤ f i (some j)/2)
    (div: ∀ i, (∑ j, (g i j-m i (some j)))-(∑ j, (g j i-m j (some i))) = d i) :
    let h := fun (i: Fin N) (j: Option (Fin N)) => j.elim (m i none-d i) (g i)
    (∀ i j, |f i j*x i-h i j| ≤ f i j/2) ∧
    (∀ i k, |h k (some i)-f k (some i)*x i| ≤ f k (some i)/2) ∧
    (∀ i, (∑ j, (f i j*x i-h i j)) + (∑ k, (h k (some i)-f k (some i)*x i)) = 0) := by
  intro h
  have he (i): (∑ j, (f i j*x i-h i j)) + (∑ k, (h k (some i)-f k (some i)*x i)) = 0 := by
    have a := eq i
    have b := div i
    simp only [Fintype.sum_option,sum_sub_distrib,h,Option.elim_none,Option.elim_some] at a b ⊢
    linarith only [a,b]
  refine ⟨?_,fun i k => (arm k i).2,he⟩
  rintro i (_|j)
  · by_cases z: f i none = 0
    · simpa only [h,Option.elim_none,off i z,sub_zero] using out i none
    have b: L i = 1 := ((contact i none).2 z).1
    have ff (j): f i (some j) = 0 := by
      by_contra nz
      obtain ⟨u,v⟩ := (contact i (some j)).2 nz
      simp only [supportLayer,reduceCtorEq,false_or] at u v
      omega
    have gg (j): h i (some j) = 0 := by
      change g i j = 0
      simpa [ff] using (arm i j).1
    have a := he i
    have w := mass i
    simp only [Fintype.sum_option,gg,ff,b,one_ne_zero,if_false,zero_mul,sub_self,sum_const_zero,
      add_zero] at a w
    have lim := (abs_sum_le_sum_abs (fun k => h k (some i)-f k (some i)*x i) univ).trans
      (sum_le_sum (fun k _ => (arm k i).2))
    rw [eq_neg_of_add_eq_zero_left a,abs_neg]
    rw [show (∑ k, f k (some i)/2) = (∑ k, f k (some i))/2 by
      simp only [div_eq_mul_inv,← sum_mul]] at lim
    linarith only [lim,w]
  exact (arm i j).1

set_option maxHeartbeats 1500000 in
/-- Minimize a linear cost in the internal moments in their compact box.
Terminal moments are recovered by summing the torques. -/
lemma least_moment (f m: Fin N → Option (Fin N) → ℝ) (x: Fin N → ℝ)
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0) :
    let F := Fin N → Option (Fin N) → ℝ
    let valid := fun g: F => (∀ i j, |f i j*x i-g i j| ≤ f i j/2) ∧
      (∀ i k, |g k (some i)-f k (some i)*x i| ≤ f k (some i)/2) ∧
      (∀ i, (∑ j, (f i j*x i-g i j)) + (∑ k, (g k (some i)-f k (some i)*x i)) = 0)
    ∃ h: F, valid h ∧ ∀ g, valid g → ∑ i, h i none*x i ≤ ∑ i, g i none*x i := by
  intro F valid
  let K := {g | valid g}
  have closed: IsClosed K := by
    change IsClosed ({g: F | ∀ i j, |f i j*x i-g i j| ≤ f i j/2} ∩
      ({g: F | ∀ i k, |g k (some i)-f k (some i)*x i| ≤ f k (some i)/2} ∩
       {g: F | ∀ i, (∑ j, (f i j*x i-g i j)) + (∑ k, (g k (some i)-f k (some i)*x i)) = 0}))
    simp only [Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun k => ?_)
        (isClosed_iInter fun i => ?_))
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
    exact isClosed_eq (by fun_prop) continuous_const
  have comp: IsCompact K := by
    let a: F := fun i j => f i j*x i-f i j/2
    let b: F := fun i j => f i j*x i+f i j/2
    refine (isCompact_Icc (a := a) (b := b)).of_isClosed_subset closed ?_
    intro g hg
    constructor <;> intro i j
    · have h := abs_le.mp (hg.1 i j)
      unfold a
      linarith only [h]
    have h := abs_le.mp (hg.1 i j)
    unfold b
    linarith only [h]
  exact comp.exists_isMinOn ⟨m,out,inc,eq⟩ (f := fun g: F => ∑ i, g i none*x i)
    (by fun_prop)

set_option maxHeartbeats 1500000 in
/-- There is a common choice of contact points such that every two
positive terminal loads have a saturated separating cut. -/
lemma low_cut (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0) :
    ∃ h: Fin N → Option (Fin N) → ℝ, (∀ i j, |f i j*x i-h i j| ≤ f i j/2) ∧
      (∀ i k, |h k (some i)-f k (some i)*x i| ≤ f k (some i)/2) ∧
      (∀ i, (∑ j, (f i j*x i-h i j)) + (∑ k, (h k (some i)-f k (some i)*x i)) = 0) ∧
      ∀ r l, f r none ≠ 0 → f l none ≠ 0 → x l < x r →
        ∃ S: Finset (Fin N), r ∈ S ∧ l ∉ S ∧ ∀ i ∈ S, ∀ j ∉ S,
          h i (some j) = min (f i (some j)*x i) (f i (some j)*x j) + f i (some j)/2 ∧
          h j (some i) = max (f j (some i)*x j) (f j (some i)*x i) - f j (some i)/2 := by
  obtain ⟨h,⟨ho,hi,he⟩,best⟩ := least_moment f m x out inc eq
  refine ⟨h,ho,hi,he,?_⟩
  intro r l hr hl lt
  have ne: r ≠ l := fun e => lt.ne (congrArg x e.symm)
  let F := fun i j => f i (some j)
  let M := fun i j => h i (some j)
  let b := fun i j => min (F i j*x i) (F i j*x j)+F i j/2
  let a := fun i j => max (F i j*x i) (F i j*x j)-F i j/2
  obtain ⟨S,u,v,nn,_,fill⟩ := cut_capacity F M x r l ne (fun i j => ho i _) (fun i j => hi j i)
  let D := fun i j => if i ∈ S then if j ∈ S then 0 else b i j-M i j else
    if j ∈ S then M i j-a i j else 0
  let C := ∑ i, ∑ j, D i j
  let d := fun i => (if i = r then C else 0)-(if i = l then C else 0)
  obtain ⟨g,arm,div⟩ := fill C nn le_rfl
  have off (i) (p: f i none = 0): d i = 0 := by
    have d1: i ≠ r := fun t => hr (t ▸ p)
    have d2: i ≠ l := fun t => hl (t ▸ p)
    simp [d,d1,d2]
  let z := fun (i: Fin N) (j: Option (Fin N)) => j.elim (h i none-d i) (g i)
  have change := best z (land L f h x d contact mass ho he off g arm div)
  have gain: C*x r-C*x l ≤ 0 := by
    simp [z,d,sub_mul,sum_sub_distrib,ite_mul] at change
    linarith only [change]
  have zero: (∑ i, ∑ j, D i j) = 0 := by
    refine le_antisymm ?_ nn
    exact nonpos_of_mul_nonpos_left (by rw [mul_sub]; exact gain: C*(x r-x l) ≤ 0) (sub_pos.mpr lt)
  have good (i j): 0 ≤ D i j := by
    have s := abs_le.mp (ho i (some j))
    have t := abs_le.mp (hi j i)
    unfold D
    split
    · split
      · exact le_rfl
      refine sub_nonneg.mpr ?_
      unfold b M F
      rw [← sub_le_iff_le_add,le_min_iff]
      constructor <;> linarith only [s,t]
    split
    · refine sub_nonneg.mpr ?_
      unfold a M F
      rw [sub_le_iff_le_add,max_le_iff]
      constructor <;> linarith only [s,t]
    exact le_rfl
  have tight (i j): D i j = 0 := (sum_eq_zero_iff_of_nonneg (fun j _ => good i j)).mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => good i j))).mp zero i
      (mem_univ i)) j (mem_univ j)
  refine ⟨S,u,v,?_⟩
  intro i ii j jj
  have p := tight i j
  have q := tight j i
  simp only [D,if_pos ii,if_neg jj] at p q
  exact ⟨(sub_eq_zero.mp p).symm,sub_eq_zero.mp q⟩

/-- A single potential on all vertices can encode every terminal cut.
It takes the prescribed values at terminal vertices. -/
lemma cut_level {V: Type} [Fintype V] [DecidableEq V] (R: V → V → Prop) (A: V → Prop) (x: V → ℝ)
    (sep: ∀ i j, A i → A j → x j < x i → ∃ S: Finset V, i ∈ S ∧ j ∉ S ∧
      ∀ p ∈ S, ∀ q ∉ S, R p q) :
    ∃ y: V → ℝ, (∀ i, A i → y i = x i) ∧ ∀ i j, y j < y i → R i j := by
  classical
  obtain ⟨a,low⟩ := (univ.image x).bddBelow
  let linked := fun i j => ∀ T: Finset V, i ∈ T → (∀ p ∈ T, ∀ q ∉ T, R p q) → j ∈ T
  let F := fun j => insert a ((univ.filter fun i => A i ∧ linked i j).image x)
  let y := fun j => (F j).max' ⟨a,mem_insert_self _ _⟩
  have mem (j): y j ∈ F j := max'_mem _ _
  have top (j) (b:ℝ) (hb: b ∈ F j): b ≤ y j := le_max' _ _ hb
  refine ⟨y,?_,?_⟩
  · intro j hj
    apply le_antisymm _ (top j _ (mem_insert_of_mem (mem_image_of_mem x
      (mem_filter.mpr ⟨mem_univ _,hj,fun _ e _ => e⟩))))
    rcases mem_insert.mp (mem j) with lo|ha
    · exact lo.trans_le (low (mem_image_of_mem x (mem_univ j)))
    obtain ⟨i,hi,e⟩ := mem_image.mp ha
    obtain ⟨ai,g⟩ := (mem_filter.mp hi).2
    rw [← e]
    by_contra! h
    obtain ⟨T,ht,hj',cl⟩ := sep i j ai hj h
    exact hj' (g T ht cl)
  intro i j lt
  by_contra ng
  apply lt.not_ge
  apply top
  rcases mem_insert.mp (mem i) with e|ha
  · rw [e]; exact mem_insert_self _ _
  obtain ⟨k,hk,e⟩ := mem_image.mp ha
  obtain ⟨ak,g⟩ := (mem_filter.mp hk).2
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,ak,?_⟩,e⟩
  intro T ht cl
  exact by_contra fun no => ng (cl i (g T ht cl) j no)

set_option maxHeartbeats 1500000 in
/-- A potential equal to the terminal pressures, with every falling
edge at its upper limit and every rising edge at its lower limit,
certifies simultaneous minimality for every clipping threshold. -/
lemma convex_price (f h: Fin N → Option (Fin N) → ℝ)
    (x y: Fin N → ℝ)
    (nn: ∀ i j, 0 ≤ f i j)
    (ho: ∀ i j, |f i j*x i - h i j| ≤ f i j/2)
    (he: ∀ i, (∑ j, (f i j*x i-h i j)) + (∑ k, (h k (some i) - f k (some i)*x i)) = 0)
    (tag: ∀ i, f i none ≠ 0 → y i = h i none / f i none)
    (tight: ∀ i j, y j < y i →
      h i (some j) = min (f i (some j)*x i) (f i (some j)*x j) + f i (some j)/2 ∧
      h j (some i) = max (f j (some i)*x j) (f j (some i)*x i) - f j (some i)/2)
    (m: Fin N → Option (Fin N) → ℝ)
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (t:ℝ) :
    (∑ i, max (h i none) (f i none*t)) ≤ ∑ i, max (m i none) (f i none*t) := by
  let a := fun i => if t < y i then (1:ℝ) else 0
  let D := fun i j => h i j-m i j
  have zero (i): ((∑ j, D i j)-(∑ j, D j (some i))) = 0 := by
    have H := he i
    have E := eq i
    simp only [D,sum_sub_distrib] at H E ⊢
    linarith only [H,E]
  have pay := matrix_accounts D a 0
  simp only [zero,zero_mul,mul_zero,sub_zero,sum_const_zero] at pay
  simp only [sub_zero,Fintype.sum_option,Option.elim_none,
    Option.elim_some,sum_add_distrib] at pay
  have pos (i j): 0 ≤ D i (some j)*(a i-a j) := by
    have b := abs_le.mp (out i (some j))
    have c := abs_le.mp (inc j i)
    unfold D a
    by_cases p: t < y i <;> by_cases q: t < y j
    · simp [p,q]
    · simp only [if_pos p,if_neg q,sub_zero,mul_one,sub_nonneg,(tight i j ((not_lt.mp q).trans_lt p)).1]
      rw [← sub_le_iff_le_add,le_min_iff]
      constructor <;> linarith only [b,c]
    · simp only [if_neg p,if_pos q,zero_sub,mul_neg,mul_one,neg_nonneg,sub_nonpos,
        (tight j i ((not_lt.mp p).trans_lt q)).2]
      rw [sub_le_iff_le_add,max_le_iff]
      constructor <;> linarith only [b,c]
    simp [p,q]
  have total: (∑ i, D i none*a i) ≤ 0 := by
    have nn' := sum_nonneg (s := univ) (fun i _ => sum_nonneg (s := univ) (fun j _ => pos i j))
    linarith only [nn',pay]
  rw [← sub_nonpos,← sum_sub_distrib]
  refine le_trans (sum_le_sum (fun i _ => ?_)) total
  have hx: h i none = f i none*y i := by
    by_cases s: f i none = 0
    · simpa [s] using ho i none
    rw [tag i s,mul_div_cancel₀ _ s]
  unfold D a
  by_cases z: t < y i
  · rw [if_pos z,mul_one,max_eq_left (by rw [hx]; exact mul_le_mul_of_nonneg_left z.le (nn i _))]
    exact sub_le_sub_left (le_max_left _ _) _
  rw [if_neg z,mul_zero,max_eq_right (by rw [hx]; exact mul_le_mul_of_nonneg_left (not_lt.mp z) (nn i _))]
  exact sub_nonpos.mpr (le_max_right _ _)

set_option maxHeartbeats 1500000 in
/-- At fixed centres and force magnitudes a single reassignment of
contact points minimizes every clipped terminal price. The potentials
in the conclusion encode all the separating cuts at once. -/
lemma calm (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|) :
    ∃ h: Fin N → Option (Fin N) → ℝ, (∀ i j, |f i j*x i-h i j| ≤ f i j/2) ∧
      (∀ i k, |h k (some i)-f k (some i)*x i| ≤ f k (some i)/2) ∧
      (∀ i, (∑ j, (f i j*x i-h i j)) + (∑ k, (h k (some i)-f k (some i)*x i)) = 0) ∧
      (∀ t:ℝ, (∑ i, max (h i none) (f i none*t)) ≤ ∑ i, max (m i none) (f i none*t)) ∧
      ∃ y: Fin N → ℝ, (∀ i, f i none ≠ 0 → y i = h i none / f i none) ∧
        ∀ i j, y j < y i →
          h i (some j) = min (f i (some j)*x i) (f i (some j)*x j) + f i (some j)/2 ∧
          h j (some i) = max (f j (some i)*x j) (f j (some i)*x i) - f j (some i)/2 := by
  obtain ⟨h,ho,hi,he,sep⟩ := low_cut L f m x contact mass out inc eq
  let A := fun i => f i none ≠ 0
  let q := fun i => h i none / f i none
  let R := fun i j =>
    h i (some j) = min (f i (some j)*x i) (f i (some j)*x j) + f i (some j)/2 ∧
    h j (some i) = max (f j (some i)*x j) (f j (some i)*x i) - f j (some i)/2
  have limits (i) (p: A i): x i-1/2 ≤ q i ∧ q i ≤ x i+1/2 := by
    have pos := lt_of_le_of_ne (contact i none).1 (Ne.symm p)
    have z := abs_le.mp (ho i none)
    unfold q
    rw [le_div_iff₀ pos,div_le_iff₀ pos]
    constructor <;> linarith only [z]
  have ord (i j) (p: A i) (t: A j) (lt: q j < q i): x j < x i := by
    have a1: L i = 1 := ((contact i none).2 p).1
    have a2: L j = 1 := ((contact j none).2 t).1
    have ne: i ≠ j := fun z => lt.ne (congrArg q z.symm)
    have l := apart i j ne (by omega) (by omega)
    by_contra! hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at l
    linarith only [l,lt,(limits j t).1,(limits i p).2]
  obtain ⟨y,tag,sat⟩ := cut_level R A q (fun i j p t lt => sep i j p t (ord i j p t lt))
  exact ⟨h,ho,hi,he,convex_price f h x y (fun i j => (contact i j).1) ho he tag sat m out inc eq,
    y,tag,sat⟩

/-- A pointwise upper bound on terminal pressure passes to the
minimizer by taking the threshold equal to that bound. -/
lemma upper_price (w m h: Fin N → ℝ) (t:ℝ)
    (bound: ∀ i, m i ≤ w i*t)
    (low: (∑ i, max (h i) (w i*t)) ≤ ∑ i, max (m i) (w i*t)) :
    ∀ i, h i ≤ w i*t := by
  simp only [max_eq_right (bound _)] at low
  have eq := le_antisymm (sum_le_sum (s := univ) (fun i _ => le_max_right (h i) (w i*t))) low
  intro i
  exact max_eq_right_iff.mp
    (((sum_eq_sum_iff_of_le (fun j _ => le_max_right (h j) (w j*t))).mp eq i (mem_univ i)).symm)

section
variable {V E: Type} [Fintype V] [Fintype E]

/-- Affine virtual displacements suffice to test the existence of
nonnegative forces at the prescribed points on a finite contact graph. -/
lemma virtual (s t: E → V) (p: E → ℝ) (w m: V → ℝ)
    (test: ∀ a b: V → ℝ,
      (∀ e, b (t e)+a (t e)*p e ≤ b (s e)+a (s e)*p e) →
      0 ≤ (∑ i, w i*b i)+(∑ i, m i*a i)) :
    ∃ f: E → ℝ, (∀ e, 0 ≤ f e) ∧
      (∀ b: V → ℝ, ∑ e, f e*(b (s e)-b (t e)) = ∑ i, w i*b i) ∧
      (∀ a: V → ℝ, ∑ e, f e*p e*(a (s e)-a (t e)) = ∑ i, m i*a i) := by
  classical
  let I := V ⊕ V
  let c := fun (e: E) (i: V) => (if s e = i then (1:ℝ) else 0)-(if t e = i then 1 else 0)
  let v: E → I → ℝ := fun e => Sum.elim (c e) (fun i => p e*c e i)
  let u: I → ℝ := Sum.elim w m
  have act (e: E) (g: V → ℝ): ∑ i, c e i*g i = g (s e)-g (t e) := by
    simp [c,sub_mul,sum_sub_distrib,ite_mul]
  have work (e: E) (g: I → ℝ): ∑ i, v e i*g i =
      g (.inl (s e))-g (.inl (t e))+p e*(g (.inr (s e))-g (.inr (t e))) := by
    rw [Fintype.sum_sum_type]
    simp only [v,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]
    rw [act e (fun i => g (.inl i)), act e (fun i => g (.inr i))]
  have good (g: I → ℝ) (h: ∀ e, 0 ≤ ∑ i, v e i*g i): 0 ≤ ∑ i, u i*g i := by
    rw [Fintype.sum_sum_type]
    apply test (fun i => g (.inr i)) (fun i => g (.inl i))
    intro e
    have := h e
    rw [work] at this
    linarith only [this]
  obtain ⟨f,nn,repr⟩ := conic v u good
  have total (g: I → ℝ): ∑ e, f e*(g (.inl (s e))-g (.inl (t e))+
        p e*(g (.inr (s e))-g (.inr (t e)))) =
      (∑ i: V, w i*g (.inl i))+(∑ i: V, m i*g (.inr i)) := by
    have h: (∑ i, u i*g i) = (∑ i: V, w i*g (.inl i))+(∑ i: V, m i*g (.inr i)) :=
      Fintype.sum_sum_type _
    rw [← h]
    simp only [← work,← repr,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨f,nn,fun b => ?_,fun a => ?_⟩
  · simpa using total (Sum.elim b (fun _ => 0))
  simpa only [Sum.elim_inl,Sum.elim_inr,sub_zero,zero_add,mul_zero,
    sum_const_zero,mul_assoc] using total (Sum.elim (fun _ => 0) a)
end

section
variable {V: Type} [Fintype V] {N:ℕ}

lemma affine_high (l r x a b c d:ℝ)
    (lo: l ≤ x) (hi: x ≤ r) (first: a+b*l ≤ c+d*l) (last: a+b*r ≤ c+d*r) :
    a+b*x ≤ c+d*x := by
  rcases le_total b d with h|h
  · linarith only [first,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr lo)]
  linarith only [last,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi)]

set_option maxHeartbeats 1400000 in
/-- Fixing the root by subtracting an affine field permits a force-free
sufficient condition for balance. -/
lemma placement (x: V → ℝ) (L: V → ℕ) (u: V) (T P:ℝ)
    (num: Fintype.card V = N) (moment: ∑ i, x i = T)
    (layers: ∀ i, 0 < L i)
    (root: ∀ i, L i = 1 ↔ i = u)
    (sep: ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (test: ∀ a b: V → ℝ, a u = 0 → b u = 0 →
      (∀ i j, L i = L j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p) → 0 ≤ ∑ i, (b i+a i*x i))
    (room: |N*x u-T| ≤ (N:ℝ)/2) (pay: T ≤ N*P) :
    ∃ S: Stack N, IsBalanced S ∧ HasSingleBase S ∧ ∀ i, ∃ j, S.x j = x i-P := by
  classical
  let l := fun i j => max (x i-1/2) (x j-1/2)
  let r := fun i j => min (x i+1/2) (x j+1/2)
  let E := {e: V × V × Bool // L e.1 = L e.2.1+1 ∧ l e.1 e.2.1 ≤ r e.1 e.2.1}
  let s := fun e: E => e.val.1
  let t := fun e: E => e.val.2.1
  let p := fun e: E => if e.val.2.2 then l (s e) (t e) else r (s e) (t e)
  let w := fun i => 1-(if i=u then (N:ℝ) else 0)
  let m := fun i => x i-(if i=u then T else 0)
  have suff (a b: V → ℝ) (h: ∀ e, b (t e)+a (t e)*p e ≤ b (s e)+a (s e)*p e) :
      0 ≤ (∑ i, w i*b i)+(∑ i, m i*a i) := by
    have H := test (fun i => a i-a u) (fun i => b i-b u) (sub_self _) (sub_self _) (by
      intro i j ij y yi yj
      obtain ⟨yi,yi'⟩ := abs_le.mp yi
      obtain ⟨yj,yj'⟩ := abs_le.mp yj
      have lo: l i j ≤ y := max_le (by linarith only [yi]) (by linarith only [yj])
      have hi: y ≤ r i j := le_min (by linarith only [yi']) (by linarith only [yj'])
      have g: b j+a j*y ≤ b i+a i*y :=
        affine_high _ _ _ _ _ _ _ lo hi
          (h ⟨(i,j,true),ij,lo.trans hi⟩) (h ⟨(i,j,false),ij,lo.trans hi⟩)
      linarith only [g])
    simp only [w,m,sub_mul,sum_sub_distrib,sum_add_distrib,one_mul,ite_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,num,nsmul_eq_mul,← mul_sum,moment] at H ⊢
    rw [show (∑ i, x i*a i) = ∑ i, a i*x i from sum_congr rfl fun _ _ => mul_comm _ _]
    linarith only [H]
  obtain ⟨f,nn,force,torque⟩ := virtual s t p w m suff
  have phys (e): 0 ≤ f e ∧ (f e ≠ 0 → L (s e) = L (t e)+1) ∧
      |f e*x (s e)-f e*p e| ≤ f e/2 ∧ |f e*x (t e)-f e*p e| ≤ f e/2 := by
    have le: l (s e) (t e) ≤ r (s e) (t e) := e.property.2
    have mid: l (s e) (t e) ≤ p e ∧ p e ≤ r (s e) (t e) := by
      unfold p
      split <;> exact ⟨by first | exact le | exact le_rfl,by first | exact le | exact le_rfl⟩
    obtain ⟨z,z'⟩ := max_le_iff.mp mid.1
    obtain ⟨g,g'⟩ := le_min_iff.mp mid.2
    have arm (v) (a: v-1/2 ≤ p e) (b: p e ≤ v+1/2) :
        |f e*v-f e*p e| ≤ f e/2 := by
      rw [abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_left a (nn e),
        mul_le_mul_of_nonneg_left b (nn e)]
    exact ⟨nn e,fun _ => e.property.1,arm _ z g,arm _ z' g'⟩
  apply network s t f (fun e => f e*p e) x L u T P layers root sep phys _ _ room pay
  · intro a
    rw [force]
    simp [w,sub_mul,ite_mul,sum_sub_distrib]
  intro a
  rw [torque]
  simp [m,sub_mul,ite_mul,sum_sub_distrib]
end

set_option maxHeartbeats 1300000 in
/-- Moving a stack so its sole pressure point is zero leaves a
nonnegative rightward shift. Virtual work then bounds the sum of
displacements at all its centres by the motion at that pressure point. -/
lemma suspended (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S) :
    ∃ q:ℝ, q ≤ 0 ∧ (∑ i, (S.x i-q)) = 0 ∧
      ∀ (a b: Fin N → ℝ) (v:ℝ),
      (∀ i j, S.layer i = S.layer j+1 → ∀ p:ℝ,
        |p-(S.x i-q)| ≤ 1/2 → |p-(S.x j-q)| ≤ 1/2 → b j+a j*p ≤ b i+a i*p) →
      (∀ i, S.layer i = 1 → |0-(S.x i-q)| ≤ 1/2 → v ≤ b i) →
        N*v ≤ ∑ i, (b i+a i*(S.x i-q)) := by
  obtain ⟨valid,F,p,nn,edge,mass,torque⟩ := hs
  obtain ⟨u,_,only⟩ := one
  let q := min (p u none) 0
  let x := fun i => S.x i-q
  let m := fun i j => F i j*(p i j-q)
  have act (i) (nz: F i none ≠ 0): p i none = q := by
    have e: i = u := only _ (edge _ _ nz).1
    subst i
    exact (min_eq_left (show p u none ≤ 0 from (edge _ _ nz).2.2)).symm
  have total: ∑ i, F i none = (N:ℝ) := by
    have h := size_force S.layer F (fun i => by
      rw [if_neg (show 0 < S.layer i from (valid.1 i).1).ne']; exact mass i)
    have z: (univ.filter fun i => S.layer i = 0) = ∅ :=
      filter_eq_empty_iff.mpr (fun i _ => (show 0 < S.layer i from (valid.1 i).1).ne')
    simpa [z] using h
  have clear (i): m i none = 0 := by
    by_cases h: F i none = 0
    · simp [m,h]
    simp [m,act i h]
  have first (i): (∑ j, m i j)-(∑ j, m j (some i)) = x i := by
    simp only [m,x,mul_sub,sum_sub_distrib,← sum_mul,torque,mass]
    ring
  have turn (a: Fin N → ℝ) := matrix_accounts m a 0
  simp only [first,clear,mul_zero,sub_zero] at turn
  refine ⟨q,min_le_right _ _,?_,?_⟩
  · have h := turn (fun _ => 1)
    simpa [Fintype.sum_option,clear,x] using h.symm
  intro a b v touch bottom
  have h (i) (j: Option (Fin N)) :
      0 ≤ F i j*(b i-j.elim v b)+m i j*(a i-j.elim 0 a) := by
    by_cases nz: F i j = 0
    · simp [m,nz]
    obtain ⟨layer,hi,hj⟩ := edge i j nz
    have arm (k) (c: p i j ∈ Set.Icc (S.x k-1/2) (S.x k+1/2)) :
        |(p i j-q)-x k| ≤ 1/2 := by
      rw [abs_le]
      unfold x
      constructor <;> linarith only [c.1,c.2]
    have low := arm i hi
    cases j with
    | none =>
      rw [act i nz,sub_self] at low
      simp only [Option.elim_none,clear,zero_mul,add_zero]
      exact mul_nonneg (nn i none) (sub_nonneg.mpr (bottom i layer low))
    | some j =>
      have t := touch i j layer _ low (arm j hj)
      simp only [Option.elim_some,m]
      linarith only [mul_le_mul_of_nonneg_left t (nn i (some j))]
  have sum := sum_nonneg (s := univ) (fun i _ => sum_nonneg (s := univ) (fun j _ => h i j))
  rw [show (∑ i, ∑ j: Option (Fin N),
        (F i j*(b i-j.elim v b)+m i j*(a i-j.elim 0 a))) =
      (∑ i, ∑ j: Option (Fin N), F i j*(b i-j.elim v b))+
      (∑ i, ∑ j: Option (Fin N), m i j*(a i-j.elim 0 a)) by simp only [sum_add_distrib],
      turn,matrix_accounts F b v,total] at sum
  simp only [mass,add_sub_cancel_right,one_mul] at sum
  rw [sum_add_distrib,show (∑ i, a i*(S.x i-q)) = ∑ i, x i*a i from
    sum_congr rfl fun _ _ => mul_comm _ _]
  linarith only [sum]

section
variable {V: Type} [Fintype V] {N K:ℕ}

set_option maxHeartbeats 1300000 in
/-- A support that can bear N units at zero can be placed under any
balanced single-base stack of N blocks, whatever its shape. -/
lemma stand (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (x: V → ℝ) (L: V → ℕ) (u v: V) (G:ℝ)
    (num: Fintype.card V = K) (moment: ∑ i, x i = -G)
    (layers: ∀ i, 0 < L i ∧ L i ≤ L v)
    (root: ∀ i, L i = 1 ↔ i = u)
    (sep: ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (test: ∀ a b: V → ℝ, a u = 0 → b u = 0 →
      (∀ i j, L i = L j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p) → 0 ≤ N*b v + ∑ i, (b i+a i*x i))
    (top: |0-x v| ≤ 1/2) (room: |(N+K:ℝ)*x u+G| ≤ (N+K:ℝ)/2) :
    ∃ T: Stack (N+K), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+G/(N+K) ≤ T.x j := by
  obtain ⟨q,hq,zero,lifted⟩ := suspended S hs one
  let W := (Fin N ⊕ V)
  let y: W → ℝ := Sum.elim (fun i => S.x i-q) x
  let A: W → ℕ := Sum.elim (fun i => S.layer i+L v) L
  let r: W := Sum.inr u
  have pos (i) := (hs.1.1 i).1
  have count: Fintype.card W = N+K := by simp [W,num]
  have sum: ∑ i, y i = -G := by rw [Fintype.sum_sum_type]; simp [y,zero,moment]
  have ok: ∀ i, 0 < A i := by
    rintro (i|i)
    · exact lt_of_lt_of_le (pos i) (Nat.le_add_right _ _)
    exact (layers _).1
  have sole: ∀ i, A i = 1 ↔ i = r := by
    rintro (i|i)
    · have h: S.layer i+L v ≠ 1 := by have := pos i; have := (layers v).1; omega
      simp [A,h,r]
    rw [show A (.inr i) = L i from rfl,root]; exact ⟨congrArg Sum.inr,Sum.inr.inj⟩
  have apart: ∀ i j, i ≠ j → A i = A j → 1 ≤ |y i-y j| := by
    rintro (i|i) (j|j) ne h
    · change S.layer i + L v = S.layer j + L v at h
      simpa only [y,Sum.elim_inl,sub_sub_sub_cancel_right] using
        hs.1.2 i j (fun e => ne (congrArg Sum.inl e)) (Nat.add_right_cancel h)
    · change S.layer i + L v = L j at h
      have := pos i
      have := (layers j).2
      omega
    · change L i = S.layer j + L v at h
      have := pos j
      have := (layers i).2
      omega
    exact sep i j (fun e => ne (congrArg Sum.inr e)) h
  have pass (a b: W → ℝ) (ar: a r = 0) (br: b r = 0)
      (cont: ∀ i j, A i = A j+1 → ∀ p:ℝ, |p-y i| ≤ 1/2 → |p-y j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p): 0 ≤ ∑ i, (b i+a i*y i) := by
    have old := lifted (fun i => a (.inl i)) (fun i => b (.inl i)) (b (.inr v))
      (fun i j h => cont (.inl i) (.inl j) (by simp only [A,Sum.elim_inl]; omega))
      (fun i hi arm => by
        have h := cont (.inl i) (.inr v) (by simp only [A,Sum.elim_inl,Sum.elim_inr]; omega)
          0 arm top
        simpa using h)
    have new := test (fun i => a (.inr i)) (fun i => b (.inr i)) ar br
      (fun i j => cont (.inr i) (.inr j))
    rw [Fintype.sum_sum_type]
    exact new.trans (add_le_add old le_rfl)
  have size: 0 < N+K := by
    obtain ⟨i,_⟩ := one
    exact lt_of_lt_of_le (Nat.zero_lt_of_lt i.isLt) (Nat.le_add_right _ _)
  have atable: -G ≤ (↑(N+K):ℝ)*(-(G/(N+K:ℝ))) := by
    have e: (N+K:ℝ) ≠ 0 := by exact_mod_cast size.ne'
    rw [Nat.cast_add,mul_neg,mul_div_cancel₀ _ e]
  obtain ⟨T,bt,st,hit⟩ := placement y A r (-G) (-(G/(N+K:ℝ))) count sum ok sole apart pass
    (by simpa only [Nat.cast_add,sub_neg_eq_add,y,r,Sum.elim_inr] using room) atable
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit (.inl i)
  refine ⟨j,?_⟩
  rw [hj]
  simp only [y,Sum.elim_inl]
  linarith only [hq]
end

/-- On a chord of a quadratic sublevel set one need only move
until the square of the horizontal distance reaches the initial
deficit. -/
lemma chord (W X u z v y:ℝ)
    (deficit: 0 ≤ u^2+W*z-(X+W)*u)
    (fits: v^2+W*y-(X+W)*v ≤ 0) :
    ∃ t:ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      let a := (1-t)*u+t*v
      let b := (1-t)*z+t*y
      a^2+W*b-(X+W)*a ≤ 0 ∧ (u-a)^2 ≤ u^2+W*z-(X+W)*u := by
  let D := u^2+W*z-(X+W)*u
  by_cases h: (u-v)^2 ≤ D
  · exact ⟨1,zero_le_one,le_rfl,by simpa using And.intro fits h⟩
  let t := D/(u-v)^2
  have p := lt_of_le_of_lt deficit (lt_of_not_ge h)
  have nn: 0 ≤ t := div_nonneg deficit p.le
  have le: t ≤ 1 := (div_le_one p).mpr (le_of_not_ge h)
  have eq: t*(u-v)^2 = D := div_mul_cancel₀ _ p.ne'
  refine ⟨t,nn,le,?_⟩
  dsimp only
  constructor
  · have de: ((1-t)*u+t*v)^2+W*((1-t)*z+t*y)-(X+W)*((1-t)*u+t*v) =
        (1-t)*(D-t*(u-v)^2) + t*(v^2+W*y-(X+W)*v) := by unfold D; ring
    rw [de,eq,sub_self,mul_zero,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos nn fits
  rw [show (u-((1-t)*u+t*v))^2 = t*(t*(u-v)^2) by ring,eq]
  exact mul_le_of_le_one_left deficit le

set_option maxHeartbeats 1500000 in
/-- Weighted interpolation loses at most 1/(4M) in total moment
relative to the one-sided price, where M = W+1. -/
lemma quarter (W X P u q a p:ℝ)
    (pos: 0 < W) (pu: 0 < u) (small: u ≤ W) (pa: 0 < a)
    (pay: (W+1)*(q-1)+u+1/2 ≤ (W+1)*P)
    (fit: a^2+W*(a*p)-(X+W)*a ≤ 0)
    (near: (u-a)^2 ≤ u^2+W*(u*q)-(X+W)*u) :
    X+p-1/2 ≤ (W+1)*P+1/(4*(W+1)) := by
  let M := W+1
  let E := W*q+u-X-W
  have mp: 0 < M := by unfold M; linarith
  have ip: 0 < 4*M := by positivity
  have high: W*p+a ≤ X+W := by
    apply le_of_mul_le_mul_left _ pa
    linarith only [fit]
  have low: W*(X+p-1/2-(W+1)*P) ≤ (u-a)-M*E := by
    unfold E M
    linarith only [high,mul_le_mul_of_nonneg_left pay pos.le]
  have c: (u-a)-M*E ≤ W/(4*M) := by
    rw [le_div_iff₀ ip]
    apply le_of_mul_le_mul_left _ pu
    have d: (u-a)^2 ≤ u*E := by unfold E; linarith only [near]
    linarith only [sq_nonneg (2*M*(u-a)-u),mul_le_mul_of_nonneg_left d (sq_nonneg M),
      mul_le_mul_of_nonneg_left small pu.le]
  have z := low.trans c
  rw [← sub_le_iff_le_add']
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one_div]
  exact z

set_option maxHeartbeats 1500000 in
/-- Contact forces and first moments form a convex set when the
centres are held fixed. This includes zero-width contacts. -/
lemma blend (L: Fin N → ℕ) (x: Fin N → ℝ)
    (f m g z: Fin N → Option (Fin N) → ℝ)
    (t:ℝ) (p: 0 ≤ t) (q: t ≤ 1) :
    let valid := fun (F M: Fin N → Option (Fin N) → ℝ) =>
      (∀ i j, 0 ≤ F i j ∧ (F i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, F i j = (if L i = 0 then 0 else 1) + ∑ k, F k (some i)) ∧
      (∀ i j, |F i j*x i-M i j| ≤ F i j/2) ∧
      (∀ i k, |M k (some i)-F k (some i)*x i| ≤ F k (some i)/2) ∧
      (∀ i, (∑ j, (F i j*x i-M i j)) + (∑ k, (M k (some i)-F k (some i)*x i)) = 0)
    valid f m → valid g z →
    valid (fun i j => (1-t)*f i j+t*g i j) (fun i j => (1-t)*m i j+t*z i j) := by
  rintro valid ⟨cf,mf,of',if',ef⟩ ⟨cg,mg,og,ig,eg⟩
  have pq: 0 ≤ 1-t := sub_nonneg.mpr q
  have arm (r a w b y:ℝ) (u: |r*y-a| ≤ r/2) (v: |w*y-b| ≤ w/2) :
      |((1-t)*r+t*w)*y-((1-t)*a+t*b)| ≤ ((1-t)*r+t*w)/2 := by
    rw [show ((1-t)*r+t*w)*y-((1-t)*a+t*b) = (1-t)*(r*y-a)+t*(w*y-b) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg pq,abs_of_nonneg p]
    linarith only [mul_le_mul_of_nonneg_left u pq,mul_le_mul_of_nonneg_left v p]
  refine ⟨?_,?_,fun i j => arm _ _ _ _ _ (of' i j) (og i j),?_,?_⟩
  · intro i j
    refine ⟨add_nonneg (mul_nonneg pq (cf i j).1) (mul_nonneg p (cg i j).1),fun nz => ?_⟩
    by_cases h: f i j = 0
    · exact (cg i j).2 fun e => nz (by simp [h,e])
    exact (cf i j).2 h
  · intro i
    simp only [sum_add_distrib,← mul_sum,mf,mg]
    ring
  · intro i k
    rw [abs_sub_comm]
    have a := if' i k
    have b := ig i k
    rw [abs_sub_comm] at a b
    exact arm _ _ _ _ _ a b
  intro i
  have a := ef i
  have b := eg i
  simp only [sum_sub_distrib,← sum_mul,sum_add_distrib,← mul_sum] at a b ⊢
  linear_combination (1-t)*a+t*b

lemma moments_total (L: Fin N → ℕ) (x: Fin N → ℝ)
    (f m: Fin N → Option (Fin N) → ℝ)
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i)-f k (some i)*x i)) = 0) :
    (∑ i, m i none) = ∑ i, if L i=0 then 0 else x i := by
  have total := matrix_accounts m (fun _ => 1) 0
  have a (i): (∑ j, m i j)-(∑ j, m j (some i)) = if L i=0 then 0 else x i := by
    have b := eq i
    simp only [sum_sub_distrib,← sum_mul,mass,add_mul,ite_mul,zero_mul,one_mul] at b
    linarith only [b]
  simp only [a,mul_one,mul_zero,sub_zero] at total
  simpa [Fintype.sum_option] using total

set_option maxHeartbeats 1500000 in
/-- With two terminals the unit-span test is one convex quadratic
inequality on the right force and moment alone. -/
lemma pair_metric (L: Fin N → ℕ) (x: Fin N → ℝ)
    (r l: Fin N) (f m: Fin N → Option (Fin N) → ℝ)
    (pair: ∀ i, L i=1 ↔ i=r ∨ i=l) (sep: x l+1 ≤ x r)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i)-f k (some i)*x i)) = 0) :
    let W := ((N-(univ.filter fun i => L i = 0).card:ℕ):ℝ)
    let X := ∑ i, if L i=0 then 0 else x i
    let u := f r none
    let z := m r none
    let q := z/u
    0 < u ∧ u < W ∧
    (u^2+W*z-(X+W)*u ≤ 0 ↔
      ∀ i, |m i none-f i none*(q-1/2)| ≤ f i none/2) ∧
    (∀ c, (∀ i, |m i none-f i none*c| ≤ f i none/2) → u^2+W*z-(X+W)*u ≤ 0) ∧
    ((∀ i, m i none ≤ f i none/2) →
      (W+1)*(q-1)+u+1/2 ≤ ∑ i, max (m i none) (-(f i none/2))) := by
  intro W X u z q
  have act (i) (p: L i = 1): 0 < f i none := by
    have off (j): f i (some j) = 0 := by
      by_contra nz
      obtain ⟨le,t⟩ := (ct i _).2 nz
      simp only [supportLayer,reduceCtorEq,false_or] at le t
      omega
    have e := mass i
    simp only [Fintype.sum_option,off,sum_const_zero,add_zero,p,one_ne_zero,if_false] at e
    rw [e]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => (ct k _).1)
  have pu: 0 < u := act r ((pair r).mpr (Or.inl rfl))
  have pv := act l ((pair l).mpr (Or.inr rfl))
  have qr: u*q = z := mul_div_cancel₀ _ pu.ne'
  have rlim: x r-1/2 ≤ q := (le_div_iff₀ pu).mpr (by
    change (x r-1/2)*f r none ≤ m r none
    linarith only [(abs_le.mp (out r none)).2])
  have llim: m l none ≤ f l none*q := by
    linarith only [(abs_le.mp (out l none)).1,
      mul_le_mul_of_nonneg_left (show x l+1/2 ≤ q by linarith only [sep,rlim]) pv.le]
  have singles (i) (hi: i ≠ r) (hj: i ≠ l): f i none = 0 ∧ m i none = 0 := by
    have h: f i none = 0 := by
      by_contra no
      exact ((pair i).mp ((ct i none).2 no).1).elim hi hj
    exact ⟨h,by simpa [h] using out i none⟩
  have ne: r ≠ l := by
    intro e
    rw [e] at sep
    linarith
  have total (b: Fin N → ℝ) (off: ∀ i, i ≠ r → i ≠ l → b i=0) :
      ∑ i, b i = b r+b l := by
    rw [← sum_subset (subset_univ ({r,l}: Finset (Fin N))) (by
      intro i _ h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact off i h.1 h.2),sum_pair ne]
  have w: W = u+f l none := (size_force L f mass).symm.trans
    (total (fun i => f i none) fun i a b => (singles i a b).1)
  have xx: X = z+m l none := (moments_total L x f m mass eq).symm.trans
    (total (fun i => m i none) fun i a b => (singles i a b).2)
  have cond: u^2+W*z-(X+W)*u ≤ 0 ↔ f l none*(q-1) ≤ m l none := by
    rw [w,xx,← qr]
    have cmp: u*(f l none*(q-1)) ≤ u*m l none ↔ f l none*(q-1) ≤ m l none :=
      mul_le_mul_iff_right₀ pu
    rw [← cmp]
    constructor <;> intro H <;> linarith only [H]
  refine ⟨pu,by linarith only [w,pv],?_,?_,?_⟩
  · rw [cond]
    constructor
    · intro H i
      by_cases a: i=r
      · subst i
        change |z-u*(q-1/2)| ≤ u/2
        rw [abs_le]
        constructor <;> linarith only [qr,pu]
      by_cases b: i=l
      · subst i
        rw [abs_le]
        constructor <;> linarith only [H,llim]
      simp [(singles i a b).1,(singles i a b).2]
    intro H
    linarith only [(abs_le.mp (H l)).1]
  · intro c arm
    have hr: z-u*c ≤ u/2 := (abs_le.mp (arm r)).2
    have low: q ≤ c+1/2 := le_of_mul_le_mul_left (by linarith only [qr,hr]) pu
    rw [cond]
    linarith only [mul_le_mul_of_nonneg_left low pv.le,(abs_le.mp (arm l)).1]
  intro cap
  have high: q ≤ 1/2 := (div_le_iff₀ pu).mpr (by
    change m r none ≤ (1/2)*f r none
    linarith only [cap r])
  rw [total _ (fun i a b => by simp [(singles i a b).1,(singles i a b).2]),w]
  have ar: z ≤ max (m r none) (-(f r none/2)) := le_max_left _ _
  have al := le_max_right (m l none) (-(f l none/2))
  linarith only [ar,al,qr,high,mul_le_mul_of_nonneg_left high pv.le]

set_option maxHeartbeats 2400000 in
/-- Any reassignment of reactions on the fixed geometry that fits one
unit interval suffices. There is no cost restriction on the witness.
Interpolating with the original forces attains the full price using
a new base and one more harmonic step. -/
lemma rebalance (L: Fin N → ℕ) (x: Fin N → ℝ)
    (r l k: Fin N) (f m g z: Fin N → Option (Fin N) → ℝ) (P:ℝ)
    (pair: ∀ i, L i=1 ↔ i=r ∨ i=l) (sep: x l+1 ≤ x r)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (live: 0 < L k) :
    let a := N-(univ.filter fun i => L i = 0).card
    let W := (a:ℝ)
    let X := ∑ i, if L i=0 then 0 else x i
    let valid := fun (F M: Fin N → Option (Fin N) → ℝ) =>
      (∀ i j, 0 ≤ F i j ∧ (F i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, F i j = (if L i = 0 then 0 else 1) + ∑ j, F j (some i)) ∧
      (∀ i j, |F i j*x i-M i j| ≤ F i j/2) ∧
      (∀ i k, |M k (some i)-F k (some i)*x i| ≤ F k (some i)/2) ∧
      (∀ i, (∑ j, (F i j*x i-M i j)) + (∑ k, (M k (some i)-F k (some i)*x i)) = 0)
    valid f m → valid g z →
    (∀ i, m i none ≤ f i none/2) →
    (∑ i, max (m i none) (-(f i none/2))) ≤ (W+1)*P →
    (g r none)^2+W*z r none-(X+W)*g r none ≤ 0 →
    ∃ (S: Stack (a+2)) (i: Fin (a+2)), IsBalanced S ∧ HasSingleBase S ∧
      x k-P < S.x i := by
  intro a W X valid h hc cap price fit
  obtain ⟨cf,mf,fo,fi,fe⟩ := h
  obtain ⟨pu,small,old,_,fee⟩ := pair_metric L x r l f m pair sep cf mf fo fe
  have pos: 0 < W := pu.trans small
  have Xle: X ≤ (W+1)*P := by
    rw [show X = ∑ i, m i none from (moments_total L x f m mf fe).symm]
    exact (sum_le_sum (fun i _ => le_max_left (m i none) (-(f i none/2)))).trans price
  let G := fun u Z:ℝ => u^2+W*Z-(X+W)*u
  have move: ∃ (F M: Fin N → Option (Fin N) → ℝ), valid F M ∧
      G (F r none) (M r none) ≤ 0 ∧
      X + M r none/F r none - 1/2 ≤ (W+1)*P+1/(4*(W+1)) := by
    by_cases fine: G (f r none) (m r none) ≤ 0
    · have lo: m r none/f r none ≤ 1/2 :=
        (div_le_iff₀ pu).mpr (by linarith only [cap r])
      have extra: 0 < 1/(4*(W+1)) := by positivity
      exact ⟨f,m,⟨cf,mf,fo,fi,fe⟩,fine,by linarith only [lo,extra,Xle]⟩
    obtain ⟨t,nn,le,yes,near⟩ := chord W X (f r none) (m r none) (g r none) (z r none)
      (le_of_not_ge fine) fit
    let F := fun i j => (1-t)*f i j+t*g i j
    let M := fun i j => (1-t)*m i j+t*z i j
    have mix: valid F M := blend L x f m g z t nn le ⟨cf,mf,fo,fi,fe⟩ hc
    have pos': 0 < F r none := (pair_metric L x r l F M pair sep mix.1 mix.2.1
      mix.2.2.1 mix.2.2.2.2).1
    refine ⟨F,M,mix,yes,?_⟩
    apply quarter W X P (f r none) (m r none/f r none) _ _ pos pu small.le pos'
      ((fee cap).trans price)
    · rw [mul_div_cancel₀ _ pos'.ne']
      exact yes
    rw [mul_div_cancel₀ _ pu.ne']
    exact near
  obtain ⟨F,M,⟨c,w,o,i,e⟩,ok,pay⟩ := move
  have arms := (pair_metric L x r l F M pair sep c w o e).2.2.1.mp ok
  let d := (1/(4*(W+1)))/(W+1)
  have pd: 0 < W+1 := by positivity
  have cost: M r none/F r none-1/2+(∑ i, M i none) ≤ (1+∑ i, F i none)*(P+d) := by
    rw [size_force L F w,moments_total L x F M w e]
    change M r none/F r none-1/2+X ≤ (1+W)*(P+d)
    rw [add_comm 1 W,mul_add,show (W+1)*d = 1/(4*(W+1)) from mul_div_cancel₀ _ pd.ne']
    linarith only [pay]
  obtain ⟨S,j,bs,os,hj⟩ := pack_one L F M x k _ (P+d) c w o i e apart live arms cost
  obtain ⟨T,bt,ot,hit⟩ := deeper S bs os
  obtain ⟨v,hv⟩ := hit j
  have gain: d < (1/2)/(1+(↑(a+1:ℕ):ℝ)) := by
    rw [Nat.cast_add,Nat.cast_one]
    change d < (1/2)/(1+(W+1))
    unfold d
    field_simp
    linarith only [pos,sq_nonneg W]
  exact ⟨T,v,bt,ot,by linarith only [gain,hj,hv]⟩

/-- Linear lower support at a minimum of the pressure-span quadratic,
obtained directly from finite differences. -/
lemma supporting_line (W X u z v y:ℝ)
    (best: ∀ t:ℝ, 0 ≤ t → t ≤ 1 →
      u^2+W*z-(X+W)*u ≤ ((1-t)*u+t*v)^2+W*((1-t)*z+t*y)-(X+W)*((1-t)*u+t*v)) :
    W*z-(X+W-2*u)*u ≤ W*y-(X+W-2*u)*v := by
  let A := W*z-(X+W-2*u)*u-(W*y-(X+W-2*u)*v)
  let D := (u-v)^2
  have n: 0 ≤ D := sq_nonneg _
  by_contra! no
  have p: 0 < A := sub_pos.mpr no
  let t := A/(A+D)
  have pd: 0 < A+D := add_pos_of_pos_of_nonneg p n
  have tp: 0 < t := div_pos p pd
  have le: t ≤ 1 := (div_le_one pd).mpr (le_add_of_nonneg_right n)
  have h: t*A ≤ t^2*D := by
    have line := best t tp.le le
    unfold A D
    linarith only [line]
  have zt: t*(A+D) = A := div_mul_cancel₀ _ pd.ne'
  have strict: t*D < A := by linarith only [zt,mul_pos tp p]
  exact h.not_gt (by rw [sq,mul_assoc]; exact mul_lt_mul_of_pos_left strict tp)


lemma force_bound (L: Fin N → ℕ) (f: Fin N → Option (Fin N) → ℝ)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i)) :
    ∀ i j, f i j ≤ ∑ k, (L k:ℝ) := by
  have edge (i: Fin N) (j: Option (Fin N)) :
      f i j*((L i:ℝ)-j.elim 0 (fun k => (L k:ℝ))) = f i j := by
    by_cases h: f i j = 0
    · simp [h]
    have eq := ((ct i j).2 h).1
    cases j <;> simp [eq,supportLayer]
  have pay := matrix_accounts f (fun k => (L k:ℝ)) 0
  have node (i): ((∑ j, f i j)-(∑ j, f j (some i)))*(L i:ℝ) = L i := by
    by_cases z: L i = 0 <;> simp [z,mass]
  simp only [edge,node,mul_zero,sub_zero] at pay
  intro i j
  rw [← pay]
  exact (single_le_sum (fun j _ => (ct i j).1) (mem_univ j)).trans
    (single_le_sum (fun i _ => sum_nonneg (fun j _ => (ct i j).1)) (mem_univ i))

set_option maxHeartbeats 2400000 in
/-- Minimize a convex quadratic cost of the force and first moment
at one terminal. The box used for compactness is independent of the
choice of active contacts. -/
lemma min_quadratic (L: Fin N → ℕ) (x: Fin N → ℝ)
    (r: Fin N) (f m: Fin N → Option (Fin N) → ℝ) (W X:ℝ) :
    let F := Fin N → Option (Fin N) → ℝ
    let valid := fun (g z: F) =>
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, g i j = (if L i = 0 then 0 else 1) + ∑ j, g j (some i)) ∧
      (∀ i j, |g i j*x i-z i j| ≤ g i j/2) ∧
      (∀ i k, |z k (some i)-g k (some i)*x i| ≤ g k (some i)/2) ∧
      (∀ i, (∑ j, (g i j*x i-z i j)) + (∑ k, (z k (some i)-g k (some i)*x i)) = 0)
    valid f m → ∃ g z, valid g z ∧ ∀ h e, valid h e →
      (g r none)^2+W*z r none-(X+W)*g r none ≤ (h r none)^2+W*e r none-(X+W)*h r none := by
  intro F valid seed
  let K := {a: F × F | valid a.1 a.2}
  have closed: IsClosed K := by
    unfold K valid
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
      (IsClosed.inter (isClosed_iInter fun i => ?_)
        (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
         (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun k => ?_)
           (isClosed_iInter fun i => ?_))))
    · refine IsClosed.inter (isClosed_le continuous_const (by fun_prop)) ?_
      by_cases good: L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)
      · simp [good]
      simp only [good,imp_false,ne_eq,not_not]
      exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    exact isClosed_eq (by fun_prop) continuous_const
  have comp: IsCompact K := by
    let D := ∑ k, (L k:ℝ)
    let T: F := fun _ _ => D
    let B: F := fun i _ => D*(|x i|+1/2)
    refine (isCompact_Icc (a := ((0:F),-B)) (b := (T,B))).of_isClosed_subset closed ?_
    rintro ⟨g,z⟩ ⟨ct,mass,arm,_⟩
    have cap := force_bound L g ct mass
    have bound (i j): |z i j| ≤ B i j := by
      have n := (ct i j).1
      have e := abs_sub_abs_le_abs_sub (z i j) (g i j*x i)
      rw [abs_sub_comm,abs_mul,abs_of_nonneg n] at e
      unfold B D
      linarith only [e,arm i j,cap i j,mul_le_mul_of_nonneg_right (cap i j) (abs_nonneg (x i))]
    exact ⟨⟨fun i j => (ct i j).1,fun i j => (abs_le.mp (bound i j)).1⟩,
      ⟨cap,fun i j => (abs_le.mp (bound i j)).2⟩⟩
  obtain ⟨⟨g,z⟩,ok,low⟩ := comp.exists_isMinOn ⟨(f,m),seed⟩ (f := fun a: F × F =>
      (a.1 r none)^2+W*a.2 r none-(X+W)*a.1 r none) (by fun_prop)
  exact ⟨g,z,ok,fun h e v => low (a := (h,e)) v⟩

section
variable {V E: Type} [Fintype V] [Fintype E]

lemma cost_cone (v: E → V → ℝ) (u: V → ℝ) (c: E → ℝ) (M:ℝ)
    (test: ∀ (a: V → ℝ) (r:ℝ), 0 ≤ r →
      (∀ e, ∑ i, v e i*a i ≤ c e*r) → ∑ i, u i*a i ≤ M*r) :
    ∃ f: E → ℝ, (∀ e, 0 ≤ f e) ∧ (∀ i, ∑ e, v e i*f e = u i) ∧ ∑ e, c e*f e ≤ M := by
  let w: Option E → Option V → ℝ := fun e => e.elim
    (fun i => i.elim 1 (fun _ => 0))
    (fun j i => i.elim (c j) (fun k => -v j k))
  let t: Option V → ℝ := fun i => i.elim M (fun j => -u j)
  have suff (b: Option V → ℝ) (good: ∀ e, 0 ≤ ∑ i, w e i*b i): 0 ≤ ∑ i, t i*b i := by
    have pos: 0 ≤ b none := by simpa [Fintype.sum_option,w] using good none
    have arms (e: E): (∑ i, v e i*b (some i)) ≤ c e*b none := by
      have z := good (some e)
      simp only [Fintype.sum_option,w,Option.elim_some,Option.elim_none,neg_mul,sum_neg_distrib] at z
      linarith only [z]
    have r := test (fun i => b (some i)) _ pos arms
    simp only [Fintype.sum_option,t,Option.elim_some,Option.elim_none,neg_mul,sum_neg_distrib]
    linarith only [r]
  obtain ⟨f,nn,repr⟩ := conic w t suff
  refine ⟨fun e => f (some e),fun e => nn _,?_,?_⟩
  · intro i
    simpa [Fintype.sum_option,t,w] using repr (some i)
  have h := repr none
  simp only [Fintype.sum_option,t,w,Option.elim_some,Option.elim_none,one_mul] at h
  exact (le_add_of_nonneg_left (nn none)).trans_eq h

set_option maxHeartbeats 1500000 in
lemma virtual_cost (s: E → V) (t: E → Option V) (p c: E → ℝ)
    (w z: V → ℝ) (M:ℝ)
    (test: ∀ (b a: V → ℝ) (r:ℝ), 0 ≤ r →
      (∀ e, b (s e)+a (s e)*p e ≤ (t e).elim 0 b+(t e).elim 0 a*p e+c e*r) →
      ∑ i, (w i*b i+z i*a i) ≤ M*r) :
    ∃ f: E → ℝ, (∀ e, 0 ≤ f e) ∧
      (∀ b: V → ℝ, ∑ e, f e*(b (s e)-(t e).elim 0 b) = ∑ i, w i*b i) ∧
      (∀ a: V → ℝ, ∑ e, f e*p e*(a (s e)-(t e).elim 0 a) = ∑ i, z i*a i) ∧
      ∑ e, c e*f e ≤ M := by
  classical
  let I := V ⊕ V
  let d := fun (e: E) (i: V) => (if s e=i then (1:ℝ) else 0)-(if t e=some i then 1 else 0)
  let v: E → I → ℝ := fun e => Sum.elim (d e) (fun i => p e*d e i)
  let u: I → ℝ := Sum.elim w z
  have act (e: E) (g: V → ℝ): ∑ i, d e i*g i = g (s e)-(t e).elim 0 g := by
    cases he: t e <;> simp [d,he,sub_mul,sum_sub_distrib,ite_mul]
  have work (e: E) (g: I → ℝ): ∑ i, v e i*g i =
      g (.inl (s e))-(t e).elim 0 (fun i => g (.inl i))+
        p e*(g (.inr (s e))-(t e).elim 0 (fun i => g (.inr i))) := by
    rw [Fintype.sum_sum_type]
    simp only [v,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]
    rw [act e (fun i => g (.inl i)), act e (fun i => g (.inr i))]
  have good (g: I → ℝ) (r:ℝ) (nn: 0 ≤ r)
      (h: ∀ e, ∑ i, v e i*g i ≤ c e*r): ∑ i, u i*g i ≤ M*r := by
    rw [Fintype.sum_sum_type,← sum_add_distrib]
    apply test (fun i => g (.inl i)) (fun i => g (.inr i)) r nn
    intro e
    have := h e
    rw [work] at this
    linarith only [this]
  obtain ⟨f,nn,repr,cost⟩ := cost_cone v u c M good
  have total (g: I → ℝ): ∑ e, f e*(g (.inl (s e))-(t e).elim 0 (fun i => g (.inl i))+
        p e*(g (.inr (s e))-(t e).elim 0 (fun i => g (.inr i)))) =
      (∑ i: V, w i*g (.inl i))+(∑ i: V, z i*g (.inr i)) := by
    have h: (∑ i, u i*g i) = (∑ i: V, w i*g (.inl i))+(∑ i: V, z i*g (.inr i)) :=
      Fintype.sum_sum_type _
    rw [← h]
    simp only [← work,← repr,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have nil (j: Option V): j.elim (0:ℝ) (fun _ => 0) = 0 := by cases j <;> rfl
  refine ⟨f,nn,fun b => ?_,fun a => ?_,cost⟩
  · simpa [nil] using total (Sum.elim b (fun _ => 0))
  simpa only [Sum.elim_inl,Sum.elim_inr,nil,sub_zero,zero_add,mul_zero,
    sum_const_zero,mul_assoc] using total (Sum.elim (fun _ => 0) a)
end

section
variable {N:ℕ} {E: Type} [Fintype E]

lemma transfer_cost (s: E → Fin N) (t: E → Option (Fin N)) (f: E → ℝ)
    (w: Fin N → ℝ)
    (eq: ∀ a: Fin N → ℝ, ∑ e, f e*(a (s e)-(t e).elim 0 a) = ∑ i, w i*a i) :
    let F := fun i j => ∑ e, if s e = i ∧ t e = j then f e else 0
    ∀ i, ∑ j, F i j = w i + ∑ k, F k (some i) := by
  intro F i
  have a := eq (fun j => if j=i then 1 else 0)
  have sw (e): ∑ j, (if s e=i ∧ t e=j then f e else 0) = if s e=i then f e else 0 := by
    by_cases h: s e=i <;> simp [h]
  have tw (e): ∑ k, (if s e=k ∧ t e=some i then f e else 0) =
      if t e=some i then f e else 0 := by
    by_cases h: t e=some i <;> simp [h]
  have b (e): (t e).elim (0:ℝ) (fun j => if j=i then 1 else 0) =
      if t e=some i then 1 else 0 := by cases z: t e <;> simp
  simp only [b,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at a
  unfold F
  rw [sum_comm (f := fun j e => if s e=i ∧ t e=j then f e else 0),
    sum_comm (f := fun k e => if s e=k ∧ t e=some i then f e else 0)]
  simp only [sw,tw]
  linarith only [a]

set_option maxHeartbeats 1500000 in
lemma contacts_cost (L: Fin N → ℕ) (x: Fin N → ℝ)
    (s: E → Fin N) (t: E → Option (Fin N)) (p f: E → ℝ)
    (r: Fin N) (W D U:ℝ)
    (edges: ∀ e, L (s e) = supportLayer L (t e) + 1 ∧
      (t e = none ∨ 0 < supportLayer L (t e)) ∧ |p e-x (s e)| ≤ 1/2 ∧
      ∀ j, t e = some j → |p e-x j| ≤ 1/2)
    (nn: ∀ e, 0 ≤ f e)
    (mass: ∀ a: Fin N → ℝ, ∑ e, f e*(a (s e)-(t e).elim 0 a) =
      ∑ i, (if L i=0 then 0 else 1)*a i)
    (work: ∀ a: Fin N → ℝ, ∑ e, f e*p e*(a (s e)-(t e).elim 0 a) =
      ∑ i, (if L i=0 then 0 else x i)*a i)
    (cost: (∑ e, (if s e=r ∧ t e=none then W*p e-D else 0)*f e) ≤ U) :
    ∃ g z: Fin N → Option (Fin N) → ℝ,
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, g i j = (if L i = 0 then 0 else 1) + ∑ j, g j (some i)) ∧
      (∀ i j, |g i j*x i-z i j| ≤ g i j/2) ∧
      (∀ i k, |z k (some i)-g k (some i)*x i| ≤ g k (some i)/2) ∧
      (∀ i, (∑ j, (g i j*x i-z i j)) + (∑ k, (z k (some i)-g k (some i)*x i)) = 0) ∧
      W*z r none-D*g r none ≤ U := by
  let g := fun i j => ∑ e, if s e=i ∧ t e=j then f e else 0
  let z := fun i j => ∑ e, if s e=i ∧ t e=j then f e*p e else 0
  have bal: ∀ i, ∑ j, g i j = (if L i = 0 then 0 else 1) + ∑ j, g j (some i) :=
    transfer_cost s t f _ mass
  have eq: ∀ i, ∑ j, z i j = (if L i=0 then 0 else x i) + ∑ j, z j (some i) :=
    transfer_cost s t (fun e => f e*p e) _ work
  have arm (e) (y) (h: |p e-y| ≤ 1/2): |f e*y-f e*p e| ≤ f e/2 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (nn e),abs_sub_comm]
    linarith only [mul_le_mul_of_nonneg_left h (nn e)]
  refine ⟨g,z,?_,bal,?_,?_,?_,?_⟩
  · intro i j
    refine ⟨sum_nonneg fun e _ => ?_,fun nz => ?_⟩
    · split
      · exact nn _
      exact le_rfl
    obtain ⟨e,_,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
    by_cases h: s e=i ∧ t e=j
    · simpa only [h.1,h.2] using And.intro (edges e).1 (edges e).2.1
    simp [h] at ne
  · intro i j
    apply aggregate
    intro e
    by_cases h: s e=i ∧ t e=j
    · rw [if_pos h,if_pos h,← h.1]
      exact arm e _ (edges e).2.2.1
    simp [h]
  · intro i k
    rw [abs_sub_comm]
    apply aggregate
    intro e
    by_cases h: s e=k ∧ t e=some i
    · simp only [if_pos h]
      exact arm e _ ((edges e).2.2.2 i h.2)
    simp [h]
  · intro i
    simp only [sum_sub_distrib,← sum_mul,bal,eq]
    split <;> ring
  apply le_trans _ cost
  unfold g z
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun e _ => by split <;> exact le_of_eq (by ring)
end

set_option maxHeartbeats 2400000 in
/-- Fixed geometry with a charge W p - D per unit of force at
abscissa p on a single chosen terminal. -/
lemma pitch (L: Fin N → ℕ) (x: Fin N → ℝ)
    (r: Fin N) (W D U:ℝ)
    (test: ∀ (b a: Fin N → ℝ) (q:ℝ), 0 ≤ q →
      (∀ i j, 0 < L j → L i=L j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b i+a i*p ≤ b j+a j*p) →
      (∀ i, L i=1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → b i+a i*p ≤
        if i=r then (W*p-D)*q else 0) →
      ∑ i, (if L i=0 then 0 else b i+a i*x i) ≤ U*q) :
    ∃ g z: Fin N → Option (Fin N) → ℝ,
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, g i j = (if L i = 0 then 0 else 1) + ∑ j, g j (some i)) ∧
      (∀ i j, |g i j*x i-z i j| ≤ g i j/2) ∧
      (∀ i k, |z k (some i)-g k (some i)*x i| ≤ g k (some i)/2) ∧
      (∀ i, (∑ j, (g i j*x i-z i j)) + (∑ k, (z k (some i)-g k (some i)*x i)) = 0) ∧
      W*z r none-D*g r none ≤ U := by
  classical
  let l := fun i (j: Option (Fin N)) => max (x i-1/2) (j.elim (x i) x-1/2)
  let h := fun i (j: Option (Fin N)) => min (x i+1/2) (j.elim (x i) x+1/2)
  let E := {e: Fin N × Option (Fin N) × Bool //
    L e.1 = supportLayer L e.2.1+1 ∧ (e.2.1=none ∨ 0 < supportLayer L e.2.1) ∧
    l e.1 e.2.1 ≤ h e.1 e.2.1}
  let s := fun i: E => i.val.1
  let t := fun i: E => i.val.2.1
  let p := fun i: E => if i.val.2.2 then l (s i) (t i) else h (s i) (t i)
  let c := fun i: E => if s i=r ∧ t i=none then W*p i-D else 0
  let w := fun i => if L i=0 then (0:ℝ) else 1
  let m := fun i => if L i=0 then 0 else x i
  have good (e: E): L (s e) = supportLayer L (t e) + 1 ∧
      (t e = none ∨ 0 < supportLayer L (t e)) ∧ |p e-x (s e)| ≤ 1/2 ∧
      ∀ j, t e = some j → |p e-x j| ≤ 1/2 := by
    have low: l (s e) (t e) ≤ p e := by unfold p; split; exact le_rfl; exact e.property.2.2
    have high: p e ≤ h (s e) (t e) := by unfold p; split; exact e.property.2.2; exact le_rfl
    obtain ⟨li,lj⟩ := max_le_iff.mp low
    obtain ⟨hi,hj⟩ := le_min_iff.mp high
    refine ⟨e.property.1,e.property.2.1,abs_le.mpr ⟨?_,?_⟩,?_⟩
    · linarith only [li]
    · linarith only [hi]
    intro j e'
    simp only [e',Option.elim_some] at lj hj
    rw [abs_le]
    constructor <;> linarith only [lj,hj]
  have suff (b a: Fin N → ℝ) (q:ℝ) (pos: 0 ≤ q) (H: ∀ e, b (s e)+a (s e)*p e ≤
      (t e).elim 0 b+(t e).elim 0 a*p e+c e*q) :
      ∑ i, (w i*b i+m i*a i) ≤ U*q := by
    have conv (i): w i*b i+m i*a i = if L i=0 then 0 else b i+a i*x i := by
      unfold w m
      split <;> ring
    simp only [conv]
    apply test b a q pos
    · intro i j lj ij y yi yj
      rw [abs_le] at yi yj
      have lo: l i (some j) ≤ y := max_le (by linarith only [yi]) (by
        rw [Option.elim_some]; linarith only [yj])
      have hi: y ≤ h i (some j) := le_min (by linarith only [yi]) (by
        rw [Option.elim_some]; linarith only [yj])
      have ep (v: Bool) := H ⟨(i,some j,v),ij,Or.inr lj,lo.trans hi⟩
      exact affine_high _ _ _ _ _ _ _ lo hi
        (by simpa [p,s,t,c] using ep true) (by simpa [p,s,t,c] using ep false)
    intro i li y hy
    rw [abs_le] at hy
    have lo: l i none ≤ y := by simp [l]; linarith only [hy]
    have hi: y ≤ h i none := by simp [h]; linarith only [hy]
    have ep (v: Bool) := H ⟨(i,none,v),li,Or.inl rfl,lo.trans hi⟩
    by_cases er: i=r
    · rw [if_pos er,show (W*y-D)*q = (-D*q)+(W*q)*y by ring]
      apply affine_high _ _ _ _ _ _ _ lo hi
      · have d := ep true
        simp only [s,t,c,p,and_true,if_pos er,ite_true,Option.elim_none,zero_mul,zero_add] at d
        linarith only [d]
      have d := ep false
      simp only [s,t,c,p,and_true,if_pos er,ite_false,Bool.false_eq_true,
        Option.elim_none,zero_mul,zero_add] at d
      linarith only [d]
    rw [if_neg er]
    have z := affine_high _ _ _ (b i) (a i) 0 0 lo hi
      (by simpa [s,t,c,p,er] using ep true) (by simpa [s,t,c,p,er] using ep false)
    simpa using z
  obtain ⟨f,nn,mass,work,cost⟩ := virtual_cost s t p c w m U suff
  exact contacts_cost L x s t p f r W D U good nn mass work cost

set_option maxHeartbeats 1500000 in
lemma pitch_bound (L: Fin N → ℕ) (x: Fin N → ℝ)
    (r: Fin N) (W D:ℝ)
    (f m: Fin N → Option (Fin N) → ℝ)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i)-f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i)-f k (some i)*x i)) = 0)
    (b a: Fin N → ℝ) (q:ℝ)
    (beam: ∀ i j, 0 < L j → L i=L j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b i+a i*p ≤ b j+a j*p)
    (base: ∀ i, L i=1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → b i+a i*p ≤
        if i=r then (W*p-D)*q else 0) :
    ∑ i, (if L i=0 then 0 else b i+a i*x i) ≤ (W*m r none-D*f r none)*q := by
  let C := fun (i: Fin N) (j: Option (Fin N)) =>
    f i j*(b i-j.elim 0 b)+m i j*(a i-j.elim 0 a)
  have pay: (∑ i, (if L i=0 then 0 else b i+a i*x i)) = ∑ i, ∑ j, C i j := by
    unfold C
    rw [show (∑ i, ∑ j, (f i j*(b i-j.elim 0 b)+m i j*(a i-j.elim 0 a))) =
      (∑ i, ∑ j, f i j*(b i-j.elim 0 b))+(∑ i, ∑ j, m i j*(a i-j.elim 0 a)) by
        simp only [sum_add_distrib],matrix_accounts,matrix_accounts,mul_zero,mul_zero,sub_zero,
      sub_zero,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h := eq i
    simp only [sum_sub_distrib,← sum_mul,mass] at h
    rw [mass]
    split <;> next hh =>
      simp only [hh,ite_true,ite_false] at h ⊢
      linear_combination a i*h
  have arm (f m x:ℝ) (pf: 0 < f) (h: |f*x-m| ≤ f/2): |m/f-x| ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ pf
    rw [show f*|m/f-x| = |f*(m/f-x)| by rw [abs_mul,abs_of_pos pf],
      mul_sub,mul_div_cancel₀ _ pf.ne',abs_sub_comm,mul_one_div]
    exact h
  have cost (i: Fin N) (j: Option (Fin N)) :
      C i j ≤ if i=r ∧ j=none then (W*m r none-D*f r none)*q else 0 := by
    by_cases zero: f i j=0
    · have off: m i j = 0 := by simpa [zero] using out i j
      unfold C
      split
      · next h => rw [← h.1,← h.2,zero,off]; ring_nf; exact le_rfl
      simp [zero,off]
    have pos := lt_of_le_of_ne (ct i j).1 (Ne.symm zero)
    obtain ⟨le,t⟩ := (ct i j).2 zero
    have low := arm _ _ _ pos (out i j)
    have de := mul_div_cancel₀ (m i j) zero
    unfold C
    cases j with
    | none =>
      have p := mul_le_mul_of_nonneg_left (base i le _ low) pos.le
      simp only [Option.elim_none,sub_zero] at p ⊢
      by_cases ir: i=r
      · simp only [and_true,← ir,ite_true] at p ⊢
        rw [mul_add,mul_left_comm _ (a i),de,← mul_assoc (f i none) _ q,
          mul_sub,mul_left_comm (f i none) W,de] at p
        linarith only [p]
      simp only [and_true,if_neg ir] at p ⊢
      rw [mul_add,mul_left_comm _ (a i),de,mul_zero] at p
      linarith only [p]
    | some j =>
      have h := inc j i
      rw [abs_sub_comm] at h
      have p := mul_le_mul_of_nonneg_left
        (beam i j (t.resolve_left (by simp)) le _ low (arm _ _ _ pos h)) pos.le
      simp only [Option.elim_some,reduceCtorEq,and_false,ite_false]
      rw [mul_add,mul_add,mul_left_comm _ (a i),mul_left_comm _ (a j),de] at p
      linarith only [p]
  rw [pay]
  apply (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => cost i j))).trans_eq
  simp [Fintype.sum_option]

set_option maxHeartbeats 2100000 in
/-- A single field of affine velocities obstructs every rebalancing
of the upper geometry, simultaneously at all offsets of a new base.
The parameter v is the right load in a minimizing assignment. -/
lemma motion (L: Fin N → ℕ) (x: Fin N → ℝ)
    (r l k: Fin N) (f m: Fin N → Option (Fin N) → ℝ) (P:ℝ)
    (pair: ∀ i, L i=1 ↔ i=r ∨ i=l) (sep: x l+1 ≤ x r)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (live: 0 < L k)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ j, f j (some i))
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (inc: ∀ i j, |m j (some i)-f j (some i)*x i| ≤ f j (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ j, (m j (some i)-f j (some i)*x i)) = 0)
    (cap: ∀ i, m i none ≤ f i none/2) :
    let n := N-(univ.filter fun i => L i = 0).card
    let W := (n:ℝ)
    let X := ∑ i, if L i=0 then 0 else x i
    (∑ i, max (m i none) (-(f i none/2))) ≤ (W+1)*P →
    (∃ (S: Stack (n+2)) (i: Fin (n+2)), IsBalanced S ∧ HasSingleBase S ∧ x k-P < S.x i) ∨
    (∃ (v:ℝ) (b a: Fin N → ℝ), 0 < v ∧ v < W ∧
      (∀ i j, 0 < L j → L i=L j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b i+a i*p ≤ b j+a j*p) ∧
      (∀ i, L i=1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → b i+a i*p ≤
        if i=r then W*p-(X+W-2*v) else 0) ∧
      v^2 < ∑ i, if L i=0 then 0 else b i+a i*x i) := by
  intro n W X pay
  obtain ⟨g,z,ok,best⟩ := min_quadratic L x r f m W X ⟨ct,mass,out,inc,eq⟩
  let v := g r none
  let D := X+W-2*v
  by_cases hit: v^2+W*z r none-(X+W)*v ≤ 0
  · exact Or.inl (rebalance L x r l k f m g z P pair sep apart live
      ⟨ct,mass,out,inc,eq⟩ ok cap pay hit)
  right
  have pos := pair_metric L x r l g z pair sep ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.2
  have impossible: ¬ ∃ h e: Fin N → Option (Fin N) → ℝ,
      (∀ i j, 0 ≤ h i j ∧ (h i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, h i j = (if L i = 0 then 0 else 1) + ∑ j, h j (some i)) ∧
      (∀ i j, |h i j*x i-e i j| ≤ h i j/2) ∧
      (∀ i j, |e j (some i)-h j (some i)*x i| ≤ h j (some i)/2) ∧
      (∀ i, (∑ j, (h i j*x i-e i j)) + (∑ j, (e j (some i)-h j (some i)*x i)) = 0) ∧
      W*e r none-D*h r none ≤ v^2 := by
    rintro ⟨h,e,c,w,o,i,a,cost⟩
    have line: W*z r none-D*v ≤ W*e r none-D*h r none :=
      supporting_line W X v (z r none) (h r none) (e r none) fun t p q =>
        best _ _ (blend L x g z h e t p q ok ⟨c,w,o,i,a⟩)
    apply hit
    unfold D at line cost
    linarith only [line,cost]
  have no := mt (pitch L x r W D (v^2)) impossible
  push Not at no
  obtain ⟨b,a,q,nn,edge,floor,large⟩ := no
  have qp: 0 < q := by
    by_contra! nq
    have bound := pitch_bound L x r W D f m ct mass out inc eq b a q edge floor
    rw [le_antisymm nq nn,mul_zero] at bound large
    exact large.not_ge bound
  refine ⟨v,fun i => b i/q,fun i => a i/q,pos.1,pos.2.1,?_,?_,?_⟩
  · intro i j lj ij y yi yj
    have l := edge i j lj ij y yi yj
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div]
    exact div_le_div_of_nonneg_right l qp.le
  · intro i li y yi
    have l := floor i li y yi
    rw [div_mul_eq_mul_div,← add_div,div_le_iff₀ qp]
    simpa only [ite_mul,zero_mul,D] using l
  have eqv (i): (if L i=0 then 0 else b i/q+a i/q*x i) =
      (if L i=0 then 0 else b i+a i*x i)/q := by
    split
    · exact (zero_div _).symm
    rw [div_mul_eq_mul_div,add_div]
  simp only [eqv]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  exact (lt_div_iff₀ qp).mpr large

lemma sum_brick (g: Fin 14 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9+g 10+g 11+g 12+g 13 := by
  rw [show (univ: Finset (Fin 14)) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- A fixed support for a heavy stack. Heights from bottom up
have widths 1,2,2,3,3,3. The contact certificate works for an
initial load of 1977/10 and every extra unit passes through the
rightmost block of each row at zero. -/
lemma brick {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 198 ≤ N) :
    ∃ T: Stack (N+14), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(50/3)/((N:ℝ)+14) ≤ T.x j := by
  let L: Fin 14 → ℕ := ![1,2,2,3,3,4,4,4,5,5,5,6,6,6]
  let c: Fin 14 → ℤ := ![-4,-1,-13,-4,-21,-4,-16,-28,-5,-22,-34,-4,-16,-28]
  let X := fun i => (c i:ℝ)/12
  have pos: (198:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 11 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 12 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (12:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<12)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 14) = 14 := Fintype.card_fin 14
  have x0: X 0 = -1/3 := by change (↑(-4:ℤ):ℝ)/12 = _; norm_num
  have x1: X 1 = -1/12 := by change (↑(-1:ℤ):ℝ)/12 = _; norm_num
  have x2: X 2 = -13/12 := by change (↑(-13:ℤ):ℝ)/12 = _; norm_num
  have x3: X 3 = -1/3 := by change (↑(-4:ℤ):ℝ)/12 = _; norm_num
  have x4: X 4 = -7/4 := by change (↑(-21:ℤ):ℝ)/12 = _; norm_num
  have x5: X 5 = -1/3 := by change (↑(-4:ℤ):ℝ)/12 = _; norm_num
  have x6: X 6 = -4/3 := by change (↑(-16:ℤ):ℝ)/12 = _; norm_num
  have x7: X 7 = -7/3 := by change (↑(-28:ℤ):ℝ)/12 = _; norm_num
  have x8: X 8 = -5/12 := by change (↑(-5:ℤ):ℝ)/12 = _; norm_num
  have x9: X 9 = -11/6 := by change (↑(-22:ℤ):ℝ)/12 = _; norm_num
  have x10: X 10 = -17/6 := by change (↑(-34:ℤ):ℝ)/12 = _; norm_num
  have x11: X 11 = -1/3 := by change (↑(-4:ℤ):ℝ)/12 = _; norm_num
  have x12: X 12 = -4/3 := by change (↑(-16:ℤ):ℝ)/12 = _; norm_num
  have x13: X 13 = -7/3 := by change (↑(-28:ℤ):ℝ)/12 = _; norm_num
  have sum: ∑ i, X i = -(50/3) := by rw [sum_brick,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13]; norm_num
  have tip: |0-X 11| ≤ 1/2 := by rw [x11]; norm_num
  have room: |((N:ℝ)+14)*X 0+(50/3)| ≤ (N+14:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 11 (50/3) size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 11 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    have r2 := link 5 3 rfl 0 (by rw [x5]; norm_num) (by rw [x3]; norm_num)
    have r3 := link 8 5 rfl 0 (by rw [x8]; norm_num) (by rw [x5]; norm_num)
    have r4 := link 11 8 rfl 0 (by rw [x11]; norm_num) (by rw [x8]; norm_num)
    linarith only [r0,r1,r2,r3,r4,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-(1977/10) by linarith only [pos]) above
  have h0 := link 1 0 rfl (158/957) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-5/6) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (1/6) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-7/12) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-19/12) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  have h5 := link 5 3 rfl (1597/22200) (by rw [x5]; norm_num) (by rw [x3]; norm_num)
  have h6 := link 6 3 rfl (-5/6) (by rw [x6]; norm_num) (by rw [x3]; norm_num)
  have h7 := link 6 4 rfl (-5/4) (by rw [x6]; norm_num) (by rw [x4]; norm_num)
  have h8 := link 7 4 rfl (-9/4) (by rw [x7]; norm_num) (by rw [x4]; norm_num)
  have h9 := link 8 5 rfl (1637/22080) (by rw [x8]; norm_num) (by rw [x5]; norm_num)
  have h10 := link 8 6 rfl (-11/12) (by rw [x8]; norm_num) (by rw [x6]; norm_num)
  have h11 := link 9 6 rfl (-11/6) (by rw [x9]; norm_num) (by rw [x6]; norm_num)
  have h12 := link 9 7 rfl (-11/6) (by rw [x9]; norm_num) (by rw [x7]; norm_num)
  have h13 := link 10 7 rfl (-17/6) (by rw [x10]; norm_num) (by rw [x7]; norm_num)
  have h14 := link 11 8 rfl (-10/5961) (by rw [x11]; norm_num) (by rw [x8]; norm_num)
  have h15 := link 12 9 rfl (-4/3) (by rw [x12]; norm_num) (by rw [x9]; norm_num)
  have h16 := link 13 9 rfl (-7/3) (by rw [x13]; norm_num) (by rw [x9]; norm_num)
  rw [sum_brick,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]

lemma base_position (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (u: Fin N) (hu: S.layer u = 1) (q:ℝ) (zero: (∑ i, (S.x i-q)) = 0) :
    |(N:ℝ)*(S.x u-q)| ≤ ((N:ℝ)-1)/2 := by
  obtain ⟨valid,F,p,nn,edge,mass,torque⟩ := hs
  obtain ⟨v,_,sole⟩ := one
  have off (i) (hi: i ≠ u): F i none = 0 := by
    by_contra hn
    exact hi ((sole i (edge i none hn).1).trans (sole u hu).symm)
  have no (i): F u (some i) = 0 := by
    by_contra hn
    have low := (edge u (some i) hn).1
    have pos := (valid.1 i).1
    simp only [supportLayer] at low
    omega
  have book (a: Fin N → Option (Fin N) → ℝ) (z: ∀ i, i ≠ u → a i none = 0) :
      ∑ i, ((∑ j, a i j)-(∑ j, a j (some i))) = a u none := by
    simp only [sum_sub_distrib,Fintype.sum_option,sum_add_distrib]
    rw [sum_comm (f := fun i j => a j (some i)),add_sub_cancel_right]
    exact sum_eq_single_of_mem u (mem_univ _) fun i _ ne => z i ne
  have total := book F off
  simp only [mass,add_sub_cancel_right,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at total
  let m := fun i j => F i j*(p i j-q)
  have tally := book m (fun i ne => by simp [m,off i ne])
  have row (i): (∑ j, m i j)-(∑ j, m j (some i)) = S.x i-q := by
    simp only [m,mul_sub,sum_sub_distrib,← sum_mul,torque,mass]
    ring
  simp only [row,zero] at tally
  have head := row u
  simp only [Fintype.sum_option,m,no,zero_mul,sum_const_zero,add_zero] at head
  unfold m at tally
  rw [← tally] at head
  have cnt := mass u
  simp only [Fintype.sum_option,no,sum_const_zero,add_zero,← total] at cnt
  have term (j: Fin N) :
      |F j (some u)*(p j (some u)-q)-F j (some u)*(S.x u-q)| ≤ F j (some u)/2 := by
    by_cases nz: F j (some u) = 0
    · simp [nz]
    obtain ⟨l,r⟩ := (edge j _ nz).2.2
    change S.x u-1/2 ≤ _ at l
    change _ ≤ S.x u+1/2 at r
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left l (nn j (some u)),
      mul_le_mul_of_nonneg_left r (nn j (some u))]
  let z := fun j => F j (some u)*(p j (some u)-q)-F j (some u)*(S.x u-q)
  have l := sum_le_sum (s := univ) (f := fun j => -(F j (some u)/2)) (g := z)
    (fun j _ => (abs_le.mp (term j)).1)
  have r := sum_le_sum (s := univ) (f := z) (g := fun j => F j (some u)/2)
    (fun j _ => (abs_le.mp (term j)).2)
  have w: ∑ j, F j (some u) = (N:ℝ)-1 := by linarith only [cnt]
  simp only [z,sum_sub_distrib,sum_neg_distrib,← sum_mul,div_eq_mul_inv,w] at l r
  rw [abs_le]
  constructor <;> linarith only [l,r,head]

section
variable {V: Type} [Fintype V] {N K:ℕ}

set_option maxHeartbeats 1300000 in
/-- A support may also place counterweights on the level of the
old base. Its reaction can split anywhere along that base. -/
lemma wing (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (u: Fin N) (hu: S.layer u = 1) (q:ℝ) (hq: q ≤ 0) (zero: (∑ i, (S.x i-q)) = 0)
    (lifted: ∀ (a b: Fin N → ℝ) (v:ℝ),
      (∀ i j, S.layer i = S.layer j+1 → ∀ p:ℝ,
        |p-(S.x i-q)| ≤ 1/2 → |p-(S.x j-q)| ≤ 1/2 → b j+a j*p ≤ b i+a i*p) →
      (∀ i, S.layer i = 1 → |0-(S.x i-q)| ≤ 1/2 → v ≤ b i) →
        N*v ≤ ∑ i, (b i+a i*(S.x i-q)))
    (x: V → ℝ) (L: V → ℕ) (v: V) (G:ℝ) (H:ℕ) (hH: 0 < H)
    (num: Fintype.card V = K) (moment: ∑ i, x i = -G)
    (layers: ∀ i, 0 < L i ∧ L i ≤ H+1)
    (root: ∀ i, L i = 1 ↔ i = v)
    (sep: ∀ i j, i ≠ j → L i = L j → 1 ≤ |x i-x j|)
    (side: ∀ j, L j = H+1 → x j+1 ≤ S.x u-q)
    (test: ∀ a b: V → ℝ, a v = 0 → b v = 0 →
      (∀ i j, L i = L j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p) → ∀ A B:ℝ,
      (∀ j, L j = H → ∀ p:ℝ, |p-(S.x u-q)| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b j+a j*p ≤ B+A*p) → 0 ≤ N*B + ∑ i, (b i+a i*x i))
    (room: |(N+K:ℝ)*x v+G| ≤ (N+K:ℝ)/2) :
    ∃ T: Stack (N+K), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+G/(N+K) ≤ T.x j := by
  let W := (Fin N ⊕ V)
  let y: W → ℝ := Sum.elim (fun i => S.x i-q) x
  let J: W → ℕ := Sum.elim (fun i => S.layer i+H) L
  let r: W := Sum.inr v
  have pos (i) := (hs.1.1 i).1
  have sole (i) (e: S.layer i = 1): i = u := by
    obtain ⟨_,_,only⟩ := one
    exact (only i e).trans (only u hu).symm
  have count: Fintype.card W = N+K := by simp [W,num]
  have sum: ∑ i, y i = -G := by rw [Fintype.sum_sum_type]; simp [y,zero,moment]
  have ok: ∀ i, 0 < J i := by
    rintro (i|i)
    · exact lt_of_lt_of_le (pos i) (Nat.le_add_right _ _)
    exact (layers _).1
  have base: ∀ i, J i = 1 ↔ i = r := by
    rintro (i|i)
    · have h: S.layer i+H ≠ 1 := by have := pos i; omega
      simp [J,r,h]
    rw [show J (.inr i) = L i from rfl,root]; exact ⟨congrArg Sum.inr,Sum.inr.inj⟩
  have diff (i: Fin N) (j: V) (h: S.layer i + H = L j): 1 ≤ (S.x i-q) - x j := by
    have := (layers j).2
    have := pos i
    rw [sole i (by omega)]
    linarith only [side j (by omega)]
  have apart: ∀ i j, i ≠ j → J i = J j → 1 ≤ |y i-y j| := by
    rintro (i|i) (j|j) ne h
    · change S.layer i+H = S.layer j+H at h
      simpa only [y,Sum.elim_inl,sub_sub_sub_cancel_right] using
        hs.1.2 i j (fun e => ne (congrArg Sum.inl e)) (Nat.add_right_cancel h)
    · exact (diff i j h).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (diff j i h.symm).trans (le_abs_self _)
    exact sep i j (fun e => ne (congrArg Sum.inr e)) h
  have pass (a b: W → ℝ) (ar: a r = 0) (br: b r = 0)
      (cont: ∀ i j, J i = J j+1 → ∀ p:ℝ, |p-y i| ≤ 1/2 → |p-y j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p): 0 ≤ ∑ i, (b i+a i*y i) := by
    have old := lifted (fun i => a (.inl i)) (fun i => b (.inl i)) (b (.inl u))
      (fun i j h => cont (.inl i) (.inl j) (by simp only [J,Sum.elim_inl]; omega))
      (fun i hi _ => by rw [sole i hi])
    have new := test (fun i => a (.inr i)) (fun i => b (.inr i)) ar br
      (fun i j h => cont (.inr i) (.inr j) h) (a (.inl u)) (b (.inl u))
      (fun j hj => cont (.inl u) (.inr j) (by simp only [J,Sum.elim_inl,Sum.elim_inr,hu,hj]; omega))
    rw [Fintype.sum_sum_type]
    exact new.trans (add_le_add old le_rfl)
  have size: 0 < N+K := Nat.zero_lt_of_lt (by omega: u.val < N+K)
  have atable: -G ≤ (↑(N+K):ℝ)*(-(G/(N+K:ℝ))) := by
    have e: (N+K:ℝ) ≠ 0 := by exact_mod_cast size.ne'
    rw [Nat.cast_add,mul_neg,mul_div_cancel₀ _ e]
  obtain ⟨T,bt,st,hit⟩ := placement y J r (-G) (-(G/(N+K:ℝ))) count sum ok base apart pass
    (by simpa only [Nat.cast_add,sub_neg_eq_add,y,r,Sum.elim_inr] using room) atable
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit (.inl i)
  refine ⟨j,?_⟩
  rw [hj]
  simp only [y,Sum.elim_inl]
  linarith only [hq]
end

/-- Conditions for an old base with support coordinate 0 and left
edge -t. Send r of its n units through the left block at -x and
the rest to the right at p. The new bottom block ends at a. -/
lemma wing_room {n t x z a b r p:ℝ} (h: (
      (t ≤ z) ∧
      (|p-(1/2-t)| ≤ 1/2) ∧
      (|p-(1/2-x)| ≤ 1/2) ∧
      (0 ≤ r ∧ r ≤ n) ∧
      (r = 0 ∨ |-x-(1/2-t)| ≤ 1/2) ∧
      (|(-1/2-z)-(-1/2-x)| ≤ 1/2) ∧
      (|a-(1/2-x)| ≤ 1/2) ∧
      (|b-(-1/2-x)| ≤ 1/2) ∧
      (|b-(a-1/2)| ≤ 1/2) ∧
      ((n-r)*p = r*x) ∧
      ((n+1-r)*a = 1/2-x+r*x) ∧
      ((2+r)*b = -1-x-z-r*x))) :
    |(n+4)*(a-1/2)+(1+2*x+z-a)| ≤ (n+4)/2 := by
  obtain ⟨_,_,_,hdivide,_,_,_,_,hbase,_,hupper,hlower⟩ := h
  obtain ⟨le,ge⟩ := hdivide
  obtain ⟨l,u⟩ := abs_le.mp hbase
  rw [abs_le]
  constructor <;> linarith only [ge,hupper,hlower,
    mul_le_mul_of_nonneg_right l (show 0 ≤ 2+r by linarith only [le]),
    mul_le_mul_of_nonneg_right u (show 0 ≤ 2+r by linarith only [le])]

lemma wing_paid {n t x z a b r p:ℝ} (h: (
      (t ≤ z) ∧
      (|p-(1/2-t)| ≤ 1/2) ∧
      (|p-(1/2-x)| ≤ 1/2) ∧
      (0 ≤ r ∧ r ≤ n) ∧
      (r = 0 ∨ |-x-(1/2-t)| ≤ 1/2) ∧
      (|(-1/2-z)-(-1/2-x)| ≤ 1/2) ∧
      (|a-(1/2-x)| ≤ 1/2) ∧
      (|b-(-1/2-x)| ≤ 1/2) ∧
      (|b-(a-1/2)| ≤ 1/2) ∧
      ((n-r)*p = r*x) ∧
      ((n+1-r)*a = 1/2-x+r*x) ∧
      ((2+r)*b = -1-x-z-r*x)))
    (A B C D E F W:ℝ)
    (first: 0 ≤ D+C*a) (second: 0 ≤ F+E*b)
    (spare: F+E*(-1/2-z) ≤ W)
    (big: D+C*p ≤ B+A*p)
    (small: r = 0 ∨ F+E*(-x) ≤ B+A*(-x)) :
    0 ≤ n*B + (D+C*(1/2-x)+(F+E*(-1/2-x))+W) := by
  obtain ⟨_,_,_,hdivide,_,_,_,_,_,hold,hupper,hlower⟩ := h
  have sm: r*(F+E*(-x)) ≤ r*(B+A*(-x)) := by
    rcases small with hr|hr
    · simp [hr]
    exact mul_le_mul_of_nonneg_left hr hdivide.1
  have left := mul_le_mul_of_nonneg_left second (show 0 ≤ 2+r by linarith only [hdivide.1])
  have right := mul_le_mul_of_nonneg_left first (show 0 ≤ n+1-r by linarith only [hdivide.2])
  have mass := mul_le_mul_of_nonneg_left big (sub_nonneg.mpr hdivide.2)
  linarith only [left,right,spare,sm,mass,congrArg (fun y => y*C) hupper,
    congrArg (fun y => y*E) hlower,congrArg (fun y => y*A) hold,
    congrArg (fun y => y*C) hold]



lemma early_wing (n t x a z:ℝ) (nt: 0 ≤ t) (tz: t ≤ z)
    (bounds: 1/2 ≤ x ∧ x ≤ 3/4 ∧ 1/4 ≤ z)
    (right: (n+1)*a = 1/2-x) (left: x+z+2*a=1)
    (low: 0 ≤ n): (
      (t ≤ z) ∧
      (|0-(1/2-t)| ≤ 1/2) ∧
      (|0-(1/2-x)| ≤ 1/2) ∧
      (0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ n) ∧
      ((0:ℝ) = 0 ∨ |-x-(1/2-t)| ≤ 1/2) ∧
      (|(-1/2-z)-(-1/2-x)| ≤ 1/2) ∧
      (|a-(1/2-x)| ≤ 1/2) ∧
      (|(a-1)-(-1/2-x)| ≤ 1/2) ∧
      (|(a-1)-(a-1/2)| ≤ 1/2) ∧
      ((n-(0:ℝ))*0 = (0:ℝ)*x) ∧
      ((n+1-(0:ℝ))*a = 1/2-x+(0:ℝ)*x) ∧
      ((2+(0:ℝ))*(a-1) = -1-x-z-(0:ℝ)*x)) := by
  obtain ⟨xl,xh,zl⟩ := bounds
  have neg: a ≤ 0 := by
    by_contra! h
    linarith only [right,xl,mul_pos (show 0 < n+1 by linarith only [low]) h]
  have quarter: -(1/4) ≤ a := by
    linarith only [right,xh,mul_nonpos_of_nonneg_of_nonpos low neg]
  have zh: z ≤ 1 := by linarith only [left,xl,quarter]
  refine ⟨tz,?_,?_,⟨le_rfl,low⟩,Or.inl rfl,?_,?_,?_,?_,by ring,?_,?_⟩
  all_goals first | (rw [abs_le]; constructor <;> linarith) | linarith

lemma late_wing (n t x a p:ℝ) (size: 6 ≤ n)
    (s: n*a = 1/2) (tlo: x ≤ t) (thi: t ≤ 1-a)
    (xl: 1/4 ≤ x) (xh: x+a ≤ 1/2) (tz: t ≤ x+1/2)
    (push: (n-1)*p=x) :
    (
      (t ≤ (x+1/2)) ∧
      (|p-(1/2-t)| ≤ 1/2) ∧
      (|p-(1/2-x)| ≤ 1/2) ∧
      (0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ n) ∧
      ((1:ℝ) = 0 ∨ |-x-(1/2-t)| ≤ 1/2) ∧
      (|(-1/2-(x+1/2))-(-1/2-x)| ≤ 1/2) ∧
      (|a-(1/2-x)| ≤ 1/2) ∧
      (|(-1/2-x)-(-1/2-x)| ≤ 1/2) ∧
      (|(-1/2-x)-(a-1/2)| ≤ 1/2) ∧
      ((n-(1:ℝ))*p = (1:ℝ)*x) ∧
      ((n+1-(1:ℝ))*a = 1/2-x+(1:ℝ)*x) ∧
      ((2+(1:ℝ))*(-1/2-x) = -1-x-(x+1/2)-(1:ℝ)*x)) := by
  have nn: 0 ≤ a := by
    by_contra! h
    linarith only [s,mul_neg_of_pos_of_neg (show 0 < n by linarith only [size]) h]
  have pp: 0 ≤ p := by
    by_contra! h
    linarith only [push,xl,mul_neg_of_pos_of_neg (show 0 < n-1 by linarith only [size]) h]
  have pa: p ≤ a := by
    by_contra! h
    linarith only [s,xh,push,mul_lt_mul_of_pos_left h (show 0 < n-1 by linarith only [size])]
  refine ⟨tz,?_,?_,⟨by norm_num,by linarith⟩,Or.inr ?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (rw [abs_le]; constructor <;> linarith) | linarith


set_option maxHeartbeats 1300000 in
/-- Switch between two different placements according to the
horizontal position of the old base relative to its reaction. -/
lemma wing_range (n t:ℝ) (size: 6 ≤ n) (pos: 0 ≤ t)
    (side: t ≤ 1-(1/2)/n) :
    ∃ x z a b r p, (
      (t ≤ z) ∧
      (|p-(1/2-t)| ≤ 1/2) ∧
      (|p-(1/2-x)| ≤ 1/2) ∧
      (0 ≤ r ∧ r ≤ n) ∧
      (r = 0 ∨ |-x-(1/2-t)| ≤ 1/2) ∧
      (|(-1/2-z)-(-1/2-x)| ≤ 1/2) ∧
      (|a-(1/2-x)| ≤ 1/2) ∧
      (|b-(-1/2-x)| ≤ 1/2) ∧
      (|b-(a-1/2)| ≤ 1/2) ∧
      ((n-r)*p = r*x) ∧
      ((n+1-r)*a = 1/2-x+r*x) ∧
      ((2+r)*b = -1-x-z-r*x)) ∧ (5/2 + (n-1)*(n+4)/(2*n*(4*n+1))) ≤ 1+2*x+z-a := by
  have np: 0 < n := by linarith only [size]
  have nm: 0 < n-1 := by linarith only [size]
  have D: 0 < 2*n*(4*n+1) := mul_pos (mul_pos (by norm_num) np) (by linarith only [size])
  let c := (n-1)/(2*n*(4*n+1))
  have cp: 0 ≤ c := (div_pos nm D).le
  have ce: c*(2*n*(4*n+1))=n-1 := div_mul_cancel₀ _ D.ne'
  let z := 1/2-(n-1)*c
  have zl: 1/4 ≤ z := by
    unfold z c
    rw [← mul_div_assoc]
    have h: (n-1)*(n-1)/(2*n*(4*n+1)) ≤ 1/4 := by
      rw [div_le_iff₀ D]
      linarith only [size,mul_pos np np]
    linarith only [h]
  have good: (5/2 + (n-1)*(n+4)/(2*n*(4*n+1))) = 5/2+(n+4)*c := by
    unfold c
    rw [← mul_div_assoc,mul_comm (n-1)]
  by_cases tz: t ≤ z
  · let x := 1/2+(n+1)*c
    have xl: 1/2 ≤ x :=
      le_add_of_nonneg_right (mul_nonneg (by linarith only [size]) cp)
    have xh: x ≤ 3/4 := by
      unfold x c
      rw [← mul_div_assoc]
      have h: (n+1)*(n-1)/(2*n*(4*n+1)) ≤ 1/4 := by
        rw [div_le_iff₀ D]
        linarith only [size,mul_pos np np]
      linarith only [h]
    refine ⟨x,z,-c,-c-1,0,0,early_wing n t x (-c) z pos tz ⟨xl,xh,zl⟩ ?_ ?_ np.le,?_⟩
    all_goals (simp only [x,z]; linarith only [good])
  let a := (1/2)/n
  have aa: n*a=1/2 := mul_div_cancel₀ _ np.ne'
  let x := min t (1/2-a)
  have zh: z+a ≤ 1/2 := by
    have le: a ≤ (n-1)*c := by
      unfold a c
      rw [← mul_div_assoc,div_le_div_iff₀ np D]
      linarith only [mul_nonneg np.le (mul_nonneg np.le (sub_nonneg.mpr size))]
    unfold z
    linarith only [le]
  have xz: z ≤ x := le_min (le_of_not_ge tz) (by linarith only [zh])
  have tx: t ≤ x+1/2 := by
    unfold x
    rw [← min_add_add_right]
    exact le_min (by linarith) (by unfold a; linarith only [side])
  refine ⟨x,x+1/2,a,-1/2-x,1,x/(n-1),late_wing n t x a _ size aa (min_le_left _ _)
    side (zl.trans xz) (by linarith only [show x ≤ 1/2-a from min_le_right _ _]) tx
    (mul_div_cancel₀ _ nm.ne'),?_⟩
  have ac: a+(4*n+1)*c=1/2 := by
    apply mul_left_cancel₀ (show 2*n ≠ 0 by linarith only [np])
    linarith only [ce,aa]
  unfold z at xz
  linarith only [good,ac,xz]



lemma sum_four (g: Fin 4 → ℝ): ∑ i, g i = g 0+g 1+g 2+g 3 := by
  rw [show (univ: Finset (Fin 4)) = {0,1,2,3} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 1700000 in
/-- Four additional blocks. There are two new lower levels and
one of the new blocks shares a level with the old base. -/
lemma four_wing {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 6 ≤ N) :
    ∃ T: Stack (N+4), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(5/2 + ((N:ℝ)-1)*(N+4)/(2*N*(4*N+1)))/((N:ℝ)+4) ≤ T.x j := by
  have large: (6:ℝ) ≤ N := by exact_mod_cast big
  have pos: 0 < (N:ℝ) := by linarith only [large]
  obtain ⟨q,hq,zero,lifted⟩ := suspended S hs one
  obtain ⟨u,hu,_⟩ := (show HasSingleBase S from one)
  have base: S.layer u = 1 := hu
  let t := 1/2-(S.x u-q)
  obtain ⟨l,r⟩ := abs_le.mp (base_position S hs one u base q zero)
  have tz: 0 ≤ t := by
    apply nonneg_of_mul_nonneg_right _ pos
    unfold t
    linarith only [r]
  have hi: t ≤ 1-(1/2)/(N:ℝ) := by
    rw [le_sub_comm,div_le_iff₀ pos]
    unfold t
    linarith only [l]
  obtain ⟨x,z,a,b,w,p,h,g⟩ := wing_range N t large tz hi
  have bill := wing_paid h
  have how := wing_room h
  obtain ⟨hfree,hfirst,hnext,_,hsecond,hspare,hright,hleft,hbase,_,_,_⟩ := h
  let L: Fin 4 → ℕ := ![1,2,2,3]
  let X: Fin 4 → ℝ := ![a-1/2,1/2-x,-1/2-x,-1/2-z]
  have x0: X 0 = a-1/2 := rfl
  have x1: X 1 = 1/2-x := rfl
  have x2: X 2 = -1/2-x := rfl
  have x3: X 3 = -1/2-z := rfl
  have count: Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have moment: ∑ i, X i = -(1+2*x+z-a) := by rw [sum_four,x0,x1,x2,x3]; ring
  have high: ∀ i, 0 < L i ∧ L i ≤ 2+1 := by unfold L; decide
  have only: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have middle: ∀ i j, i ≠ j → L i = L j → (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by
    unfold L; decide
  have sep (i j) (ne: i ≠ j) (e: L i = L j): 1 ≤ |X i-X j| := by
    rcases middle i j ne e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [x1,x2,show 1/2-x-(-1/2-x) = 1 by ring,abs_one]
    rw [abs_sub_comm,x1,x2,show 1/2-x-(-1/2-x) = 1 by ring,abs_one]
  have old: S.x u-q = 1/2-t := by unfold t; ring
  have side (i) (e: L i = 2+1): X i+1 ≤ S.x u-q := by
    have top: ∀ j, L j=2+1 → j=3 := by unfold L; decide
    rw [top i e,x3,old]
    linarith only [hfree]
  have test (c d: Fin 4 → ℝ) (c0: c 0=0) (d0: d 0=0)
      (contact: ∀ i j, L i = L j+1 → ∀ y:ℝ, |y-X i| ≤ 1/2 → |y-X j| ≤ 1/2 →
        d j+c j*y ≤ d i+c i*y) (A B:ℝ)
      (pass: ∀ j, L j = 2 → ∀ y:ℝ, |y-(S.x u-q)| ≤ 1/2 → |y-X j| ≤ 1/2 →
        d j+c j*y ≤ B+A*y): 0 ≤ N*B + ∑ i, (d i+c i*X i) := by
    have e1 := contact 1 0 rfl a hright (by rw [x0,sub_sub_cancel,abs_of_pos (by norm_num: (0:ℝ)<1/2)])
    have e2 := contact 2 0 rfl b hleft hbase
    simp only [c0,d0,zero_mul,add_zero] at e1 e2
    have e3 := contact 3 2 rfl (X 3) (by simp) hspare
    have er := pass 1 rfl p (by rw [old]; exact hfirst) hnext
    have el: w = 0 ∨ d 2+c 2*(-x) ≤ B+A*(-x) := by
      rcases hsecond with ew|ew
      · exact Or.inl ew
      refine Or.inr (pass 2 rfl _ (by rw [old]; exact ew) ?_)
      rw [x2,show -x-(-1/2-x) = 1/2 by ring,abs_of_pos (by norm_num: (0:ℝ)<1/2)]
    rw [sum_four,c0,d0,zero_mul,add_zero,zero_add,x1,x2]
    exact bill A B (c 1) (d 1) (c 2) (d 2) _ e1 e2 e3 er el
  obtain ⟨T,bt,st,hit⟩ := wing S hs one u base q hq zero lifted X L 0 _ 2 (by decide)
    count moment high only sep side test (by simpa only [Nat.cast_ofNat,x0] using how)
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit i
  simp only [Nat.cast_ofNat] at hj
  exact ⟨j,(add_le_add le_rfl (div_le_div_of_nonneg_right g (by linarith only [large]))).trans hj⟩



lemma wing_bound (n:ℝ) (size: 15 ≤ n) :
    (5/2)/(n+3) ≤ (5/2 + (n-1)*(n+4)/(2*n*(4*n+1)))/(n+4) := by
  have p: 0 < n := by linarith
  have v: 0 < n+3 := by linarith
  have w: 0 < n+4 := by linarith
  have u: 0 < 2*n*(4*n+1) :=
    mul_pos (mul_pos (by norm_num) p) (by linarith)
  have pay: (5/2)/(n+3) ≤ (n-1)*(n+4)/(2*n*(4*n+1)) := by
    rw [div_le_div_iff₀ v u]
    linarith only [mul_nonneg (mul_pos p p).le (sub_nonneg.mpr size),
      mul_le_mul_of_nonneg_right size p.le,size]
  have pay' := mul_le_mul_of_nonneg_right pay v.le
  rw [div_mul_cancel₀ _ v.ne'] at pay'
  rw [div_le_div_iff₀ v w]
  linarith only [pay']

lemma four_extra {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 15 ≤ N) :
    ∃ T: Stack (N+4), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(5/2)/((N:ℝ)+3) ≤ T.x j := by
  obtain ⟨T,bt,st,hit⟩ := four_wing S hs one (by omega)
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit i
  exact ⟨j,(add_le_add le_rfl (wing_bound N (by exact_mod_cast big))).trans hj⟩

lemma sum_shelf5 (g: Fin 5 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4 := by
  rw [show (univ: Finset (Fin 5)) = {0,1,2,3,4} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- Fixed support, with rows of widths 1,2,2.
The starting weight is 4781/102 and additional weight can
pass at zero through a block on each row. -/
lemma shelf5 {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 47 ≤ N) :
    ∃ T: Stack (N+5), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(321/80)/((N:ℝ)+5) ≤ T.x j := by
  let L: Fin 5 → ℕ := ![1,2,2,3,3]
  let c: Fin 5 → ℤ := ![-69,-35,-195,-68,-275]
  let X := fun i => (c i:ℝ)/160
  have pos: (47:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 3 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 160 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (160:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<160)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have x0: X 0 = -69/160 := by change (↑(-69:ℤ):ℝ)/160 = _; norm_num
  have x1: X 1 = -7/32 := by change (↑(-35:ℤ):ℝ)/160 = _; norm_num
  have x2: X 2 = -39/32 := by change (↑(-195:ℤ):ℝ)/160 = _; norm_num
  have x3: X 3 = -17/40 := by change (↑(-68:ℤ):ℝ)/160 = _; norm_num
  have x4: X 4 = -55/32 := by change (↑(-275:ℤ):ℝ)/160 = _; norm_num
  have sum: ∑ i, X i = -(321/80) := by rw [sum_shelf5,x0,x1,x2,x3,x4]; norm_num
  have tip: |0-X 3| ≤ 1/2 := by rw [x3]; norm_num
  have room: |((N:ℝ)+5)*X 0+(321/80)| ≤ (N+5:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 3 (321/80) size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 3 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    linarith only [r0,r1,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-(4781/102) by linarith only [pos]) above
  have h0 := link 1 0 rfl (24417/357520) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-149/160) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (3/40) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-23/32) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-55/32) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  rw [sum_shelf5,x0,x1,x2,x3,x4]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4]

lemma sum_shelf7 (g: Fin 7 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4+g 5+g 6 := by
  rw [show (univ: Finset (Fin 7)) = {0,1,2,3,4,5,6} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- Fixed support, with rows of widths 1,2,2,2.
The starting weight is 278/7 and additional weight can
pass at zero through a block on each row. -/
lemma shelf7 {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 40 ≤ N) :
    ∃ T: Stack (N+7), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(481/80)/((N:ℝ)+7) ≤ T.x j := by
  let L: Fin 7 → ℕ := ![1,2,2,3,3,4,4]
  let c: Fin 7 → ℤ := ![-33,-8,-88,-32,-120,-40,-160]
  let X := fun i => (c i:ℝ)/80
  have pos: (40:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 5 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 80 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (80:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<80)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
  have x0: X 0 = -33/80 := by change (↑(-33:ℤ):ℝ)/80 = _; norm_num
  have x1: X 1 = -1/10 := by change (↑(-8:ℤ):ℝ)/80 = _; norm_num
  have x2: X 2 = -11/10 := by change (↑(-88:ℤ):ℝ)/80 = _; norm_num
  have x3: X 3 = -2/5 := by change (↑(-32:ℤ):ℝ)/80 = _; norm_num
  have x4: X 4 = -3/2 := by change (↑(-120:ℤ):ℝ)/80 = _; norm_num
  have x5: X 5 = -1/2 := by change (↑(-40:ℤ):ℝ)/80 = _; norm_num
  have x6: X 6 = -2 := by change (↑(-160:ℤ):ℝ)/80 = _; norm_num
  have sum: ∑ i, X i = -(481/80) := by rw [sum_shelf7,x0,x1,x2,x3,x4,x5,x6]; norm_num
  have tip: |0-X 5| ≤ 1/2 := by rw [x5]; norm_num
  have room: |((N:ℝ)+7)*X 0+(481/80)| ≤ (N+7:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 5 (481/80) size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 5 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    have r2 := link 5 3 rfl 0 (by rw [x5]; norm_num) (by rw [x3]; norm_num)
    linarith only [r0,r1,r2,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-(278/7) by linarith only [pos]) above
  have h0 := link 1 0 rfl (7/80) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-73/80) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (1141/12290) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-3/5) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-8/5) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  have h5 := link 5 3 rfl 0 (by rw [x5]; norm_num) (by rw [x3]; norm_num)
  have h6 := link 5 4 rfl (-1) (by rw [x5]; norm_num) (by rw [x4]; norm_num)
  have h7 := link 6 4 rfl (-2) (by rw [x6]; norm_num) (by rw [x4]; norm_num)
  rw [sum_shelf7,x0,x1,x2,x3,x4,x5,x6]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4,h5,h6,h7]

lemma sum_shelf9 (g: Fin 9 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8 := by
  rw [show (univ: Finset (Fin 9)) = {0,1,2,3,4,5,6,7,8} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- Fixed support, with rows of widths 1,2,2,2,2.
The starting weight is 26638/667 and additional weight can
pass at zero through a block on each row. -/
lemma shelf9 {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 40 ≤ N) :
    ∃ T: Stack (N+9), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(385/48)/((N:ℝ)+9) ≤ T.x j := by
  let L: Fin 9 → ℕ := ![1,2,2,3,3,4,4,5,5]
  let c: Fin 9 → ℤ := ![-19,-3,-51,-18,-70,-24,-104,-24,-72]
  let X := fun i => (c i:ℝ)/48
  have pos: (40:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 7 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 48 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (48:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<48)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 9) = 9 := Fintype.card_fin 9
  have x0: X 0 = -19/48 := by change (↑(-19:ℤ):ℝ)/48 = _; norm_num
  have x1: X 1 = -1/16 := by change (↑(-3:ℤ):ℝ)/48 = _; norm_num
  have x2: X 2 = -17/16 := by change (↑(-51:ℤ):ℝ)/48 = _; norm_num
  have x3: X 3 = -3/8 := by change (↑(-18:ℤ):ℝ)/48 = _; norm_num
  have x4: X 4 = -35/24 := by change (↑(-70:ℤ):ℝ)/48 = _; norm_num
  have x5: X 5 = -1/2 := by change (↑(-24:ℤ):ℝ)/48 = _; norm_num
  have x6: X 6 = -13/6 := by change (↑(-104:ℤ):ℝ)/48 = _; norm_num
  have x7: X 7 = -1/2 := by change (↑(-24:ℤ):ℝ)/48 = _; norm_num
  have x8: X 8 = -3/2 := by change (↑(-72:ℤ):ℝ)/48 = _; norm_num
  have sum: ∑ i, X i = -(385/48) := by rw [sum_shelf9,x0,x1,x2,x3,x4,x5,x6,x7,x8]; norm_num
  have tip: |0-X 7| ≤ 1/2 := by rw [x7]; norm_num
  have room: |((N:ℝ)+9)*X 0+(385/48)| ≤ (N+9:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 7 (385/48) size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 7 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    have r2 := link 5 3 rfl 0 (by rw [x5]; norm_num) (by rw [x3]; norm_num)
    have r3 := link 7 5 rfl 0 (by rw [x7]; norm_num) (by rw [x5]; norm_num)
    linarith only [r0,r1,r2,r3,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-(26638/667) by linarith only [pos]) above
  have h0 := link 1 0 rfl (5/48) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-43/48) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (79859/732496) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-9/16) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-25/16) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  have h5 := link 5 3 rfl (-1783/220008) (by rw [x5]; norm_num) (by rw [x3]; norm_num)
  have h6 := link 5 4 rfl (-23/24) (by rw [x5]; norm_num) (by rw [x4]; norm_num)
  have h7 := link 6 4 rfl (-47/24) (by rw [x6]; norm_num) (by rw [x4]; norm_num)
  have h8 := link 7 5 rfl (-667/54610) (by rw [x7]; norm_num) (by rw [x5]; norm_num)
  have h9 := link 8 5 rfl (-1) (by rw [x8]; norm_num) (by rw [x5]; norm_num)
  have h10 := link 8 6 rfl (-57/34) (by rw [x8]; norm_num) (by rw [x6]; norm_num)
  rw [sum_shelf9,x0,x1,x2,x3,x4,x5,x6,x7,x8]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

lemma sum_shelf11 (g: Fin 11 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9+g 10 := by
  rw [show (univ: Finset (Fin 11)) = {0,1,2,3,4,5,6,7,8,9,10} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- Fixed support, with rows of widths 1,2,2,3,2,1.
The starting weight is 2402/63 and additional weight can
pass at zero through a block on each row. -/
lemma shelf11 {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 39 ≤ N) :
    ∃ T: Stack (N+11), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(161/16)/((N:ℝ)+11) ≤ T.x j := by
  let L: Fin 11 → ℕ := ![1,2,2,3,3,4,4,4,5,5,6]
  let c: Fin 11 → ℤ := ![-7,-1,-17,-7,-26,-4,-20,-36,-7,-28,-8]
  let X := fun i => (c i:ℝ)/16
  have pos: (39:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 10 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 16 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (16:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<16)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 11) = 11 := Fintype.card_fin 11
  have x0: X 0 = -7/16 := by change (↑(-7:ℤ):ℝ)/16 = _; norm_num
  have x1: X 1 = -1/16 := by change (↑(-1:ℤ):ℝ)/16 = _; norm_num
  have x2: X 2 = -17/16 := by change (↑(-17:ℤ):ℝ)/16 = _; norm_num
  have x3: X 3 = -7/16 := by change (↑(-7:ℤ):ℝ)/16 = _; norm_num
  have x4: X 4 = -13/8 := by change (↑(-26:ℤ):ℝ)/16 = _; norm_num
  have x5: X 5 = -1/4 := by change (↑(-4:ℤ):ℝ)/16 = _; norm_num
  have x6: X 6 = -5/4 := by change (↑(-20:ℤ):ℝ)/16 = _; norm_num
  have x7: X 7 = -9/4 := by change (↑(-36:ℤ):ℝ)/16 = _; norm_num
  have x8: X 8 = -7/16 := by change (↑(-7:ℤ):ℝ)/16 = _; norm_num
  have x9: X 9 = -7/4 := by change (↑(-28:ℤ):ℝ)/16 = _; norm_num
  have x10: X 10 = -1/2 := by change (↑(-8:ℤ):ℝ)/16 = _; norm_num
  have sum: ∑ i, X i = -(161/16) := by rw [sum_shelf11,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10]; norm_num
  have tip: |0-X 10| ≤ 1/2 := by rw [x10]; norm_num
  have room: |((N:ℝ)+11)*X 0+(161/16)| ≤ (N+11:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 10 (161/16) size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 10 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    have r2 := link 5 3 rfl 0 (by rw [x5]; norm_num) (by rw [x3]; norm_num)
    have r3 := link 8 5 rfl 0 (by rw [x8]; norm_num) (by rw [x5]; norm_num)
    have r4 := link 10 8 rfl 0 (by rw [x10]; norm_num) (by rw [x8]; norm_num)
    linarith only [r0,r1,r2,r3,r4,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-(2402/63) by linarith only [pos]) above
  have h0 := link 1 0 rfl (353/5984) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-15/16) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (1/16) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-9/16) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-25/16) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  have h5 := link 5 3 rfl (10811/199856) (by rw [x5]; norm_num) (by rw [x3]; norm_num)
  have h6 := link 6 3 rfl (-15/16) (by rw [x6]; norm_num) (by rw [x3]; norm_num)
  have h7 := link 6 4 rfl (-9/8) (by rw [x6]; norm_num) (by rw [x4]; norm_num)
  have h8 := link 7 4 rfl (-17/8) (by rw [x7]; norm_num) (by rw [x4]; norm_num)
  have h9 := link 8 5 rfl (1/16) (by rw [x8]; norm_num) (by rw [x5]; norm_num)
  have h10 := link 8 6 rfl (-51585/63728) (by rw [x8]; norm_num) (by rw [x6]; norm_num)
  have h11 := link 9 6 rfl (-7/4) (by rw [x9]; norm_num) (by rw [x6]; norm_num)
  have h12 := link 9 7 rfl (-7/4) (by rw [x9]; norm_num) (by rw [x7]; norm_num)
  have h13 := link 10 8 rfl (-63/4930) (by rw [x10]; norm_num) (by rw [x8]; norm_num)
  rw [sum_shelf11,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]

lemma sum_shelf12 (g: Fin 12 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9+g 10+g 11 := by
  rw [show (univ: Finset (Fin 12)) = {0,1,2,3,4,5,6,7,8,9,10,11} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- Fixed support, with rows of widths 1,2,2,3,2,2.
The starting weight is 982/21 and additional weight can
pass at zero through a block on each row. -/
lemma shelf12 {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 47 ≤ N) :
    ∃ T: Stack (N+12), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+12/((N:ℝ)+12) ≤ T.x j := by
  let L: Fin 12 → ℕ := ![1,2,2,3,3,4,4,4,5,5,6,6]
  let c: Fin 12 → ℤ := ![-7,-1,-17,-7,-27,-4,-20,-37,-7,-25,-8,-32]
  let X := fun i => (c i:ℝ)/16
  have pos: (47:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 10 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 16 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (16:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<16)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 12) = 12 := Fintype.card_fin 12
  have x0: X 0 = -7/16 := by change (↑(-7:ℤ):ℝ)/16 = _; norm_num
  have x1: X 1 = -1/16 := by change (↑(-1:ℤ):ℝ)/16 = _; norm_num
  have x2: X 2 = -17/16 := by change (↑(-17:ℤ):ℝ)/16 = _; norm_num
  have x3: X 3 = -7/16 := by change (↑(-7:ℤ):ℝ)/16 = _; norm_num
  have x4: X 4 = -27/16 := by change (↑(-27:ℤ):ℝ)/16 = _; norm_num
  have x5: X 5 = -1/4 := by change (↑(-4:ℤ):ℝ)/16 = _; norm_num
  have x6: X 6 = -5/4 := by change (↑(-20:ℤ):ℝ)/16 = _; norm_num
  have x7: X 7 = -37/16 := by change (↑(-37:ℤ):ℝ)/16 = _; norm_num
  have x8: X 8 = -7/16 := by change (↑(-7:ℤ):ℝ)/16 = _; norm_num
  have x9: X 9 = -25/16 := by change (↑(-25:ℤ):ℝ)/16 = _; norm_num
  have x10: X 10 = -1/2 := by change (↑(-8:ℤ):ℝ)/16 = _; norm_num
  have x11: X 11 = -2 := by change (↑(-32:ℤ):ℝ)/16 = _; norm_num
  have sum: ∑ i, X i = -(12) := by rw [sum_shelf12,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11]; norm_num
  have tip: |0-X 10| ≤ 1/2 := by rw [x10]; norm_num
  have room: |((N:ℝ)+12)*X 0+12| ≤ (N+12:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 10 12 size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 10 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    have r2 := link 5 3 rfl 0 (by rw [x5]; norm_num) (by rw [x3]; norm_num)
    have r3 := link 8 5 rfl 0 (by rw [x8]; norm_num) (by rw [x5]; norm_num)
    have r4 := link 10 8 rfl 0 (by rw [x10]; norm_num) (by rw [x8]; norm_num)
    linarith only [r0,r1,r2,r3,r4,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-(982/21) by linarith only [pos]) above
  have h0 := link 1 0 rfl (285/4784) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-15/16) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (1/16) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-9/16) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-25/16) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  have h5 := link 5 3 rfl (893/16080) (by rw [x5]; norm_num) (by rw [x3]; norm_num)
  have h6 := link 6 3 rfl (-15/16) (by rw [x6]; norm_num) (by rw [x3]; norm_num)
  have h7 := link 6 4 rfl (-19/16) (by rw [x6]; norm_num) (by rw [x4]; norm_num)
  have h8 := link 7 4 rfl (-35/16) (by rw [x7]; norm_num) (by rw [x4]; norm_num)
  have h9 := link 8 5 rfl (1/16) (by rw [x8]; norm_num) (by rw [x5]; norm_num)
  have h10 := link 8 6 rfl (-19779/26320) (by rw [x8]; norm_num) (by rw [x6]; norm_num)
  have h11 := link 9 6 rfl (-7/4) (by rw [x9]; norm_num) (by rw [x6]; norm_num)
  have h12 := link 9 7 rfl (-91/48) (by rw [x9]; norm_num) (by rw [x7]; norm_num)
  have h13 := link 10 8 rfl (-21/2006) (by rw [x10]; norm_num) (by rw [x8]; norm_num)
  have h14 := link 11 9 rfl (-2) (by rw [x11]; norm_num) (by rw [x9]; norm_num)
  rw [sum_shelf12,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]

lemma shelf_both (h:ℕ → ℝ) (n k:ℕ) (g:ℝ)
    (big: 47 ≤ n) (low: 5 ≤ k) (high: k ≤ 11)
    (large: (k:ℝ)-99/100 ≤ g)
    (move: h n+g/(n+k:ℝ) ≤ h (n+k))
    (harm: h (n+k)+(1/2)/(1+((n+k:ℕ):ℝ)) ≤ h (n+k+1)) :
    h n+((k:ℝ)-3/2)/(n+k-1:ℝ) ≤ h (n+k) ∧
    h n+((k:ℝ)+1-3/2)/(n+k:ℝ) ≤ h (n+k+1) := by
  have bn: (47:ℝ) ≤ n := by exact_mod_cast big
  have lk: (5:ℝ) ≤ k := by exact_mod_cast low
  have hk: (k:ℝ) ≤ 11 := by exact_mod_cast high
  have np: (0:ℝ) < n+k-1 := by linarith only [bn,lk]
  have nk: (0:ℝ) < n+k := by linarith only [bn,lk]
  have p: (0:ℝ) < 1+(n+k:ℝ) := by linarith only [bn,lk]
  have goal: ((k:ℝ)-3/2)/(n+k-1:ℝ) ≤ g/(n+k:ℝ) := by
    rw [div_le_div_iff₀ np nk]
    linarith only [bn,hk,lk,mul_le_mul_of_nonneg_right large np.le]
  have plus: ((k:ℝ)+1-3/2)/(n+k:ℝ) ≤ g/(n+k:ℝ)+(1/2)/(1+(n+k:ℝ)) := by
    rw [← sub_le_iff_le_add',← sub_div,div_le_div_iff₀ nk p]
    linarith only [bn,lk,mul_le_mul_of_nonneg_right large p.le]
  rw [Nat.cast_add] at harm
  exact ⟨by linarith only [move,goal],by linarith only [plus,move,harm]⟩

lemma harmonic_three (h:ℕ → ℝ) (n:ℕ)
    (harm: ∀ i:ℕ, 0 < i → h i+(1/2)/(1+i) ≤ h (i+1)) (pos: 0 < n) :
    h n+(3/2)/((n:ℝ)+2) ≤ h (n+3) := by
  have h1 := harm n pos
  have h2 := harm (n+1) (by omega)
  have h3 := harm (n+2) (by omega)
  push_cast at h2 h3
  have cost: (3/2:ℝ)/(n+2:ℝ) ≤
      (1/2)/(1+n:ℝ)+(1/2)/(1+(n+1):ℝ)+(1/2)/(1+(n+2):ℝ) := by
    have e: (0:ℝ) < n := by exact_mod_cast pos
    field_simp
    linarith
  linarith only [h1,h2,h3,cost]

lemma wing_uniform (n:ℝ) (size: 6 ≤ n): 21/8 ≤ (5/2 + (n-1)*(n+4)/(2*n*(4*n+1))) := by
  have np: 0 < n := by linarith
  have D: 0 < 2*n*(4*n+1) := mul_pos (mul_pos (by norm_num) np) (by linarith only [size])
  rw [← sub_le_iff_le_add',le_div_iff₀ D]
  linarith only [size]

set_option maxHeartbeats 2100000 in
lemma shelf_large (h:ℕ → ℝ)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (n d:ℕ) (size: 47 ≤ n) :
    h n+((d:ℝ)-3/2)/(n+d-1:ℝ) ≤ h (n+d) := by
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
    have hn: 0 < n := by omega
    have big: (47:ℝ) ≤ n := by exact_mod_cast size
    have harm (i:ℕ) (p: 0 < i) := grow i 1 p _ deeper
    by_cases long: 12 < d
    · have step := grow n 12 hn _ (fun S b o => shelf12 S b o size)
      have hd: (13:ℝ) ≤ d := by exact_mod_cast (show 13 ≤ d by omega)
      have cmp := div_le_div_of_nonneg_left (show 0 ≤ (12:ℝ) by norm_num)
        (show 0 < (n:ℝ)+12 by positivity)
        (show (n:ℝ)+12 ≤ n+d-1 by linarith only [hd])
      have pass := ih (d-12) (by omega) (n+12) (by omega)
      rw [show n+12+(d-12)=n+d by omega,Nat.cast_add,Nat.cast_sub (by omega: 12 ≤ d),
        Nat.cast_ofNat,show (n:ℝ)+12+(d-12)=n+d by ring] at pass
      rw [show (d:ℝ)-3/2=12+(d-12-3/2) by ring,add_div]
      linarith only [pass,step,cmp]
    have a5 := shelf_both h n 5 (321/80) size (by omega) (by omega) (by norm_num)
      (grow n 5 hn _ (fun S b o => shelf5 S b o size)) (harm _ (by omega))
    have a7 := shelf_both h n 7 (481/80) size (by omega) (by omega) (by norm_num)
      (grow n 7 hn _ (fun S b o => shelf7 S b o (by omega))) (harm _ (by omega))
    have a9 := shelf_both h n 9 (385/48) size (by omega) (by omega) (by norm_num)
      (grow n 9 hn _ (fun S b o => shelf9 S b o (by omega))) (harm _ (by omega))
    have a11 := shelf_both h n 11 (161/16) size (by omega) (by omega) (by norm_num)
      (grow n 11 hn _ (fun S b o => shelf11 S b o (by omega))) (harm _ (by omega))
    have small: d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨
        d=10 ∨ d=11 ∨ d=12 := by omega
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Nat.cast_zero,add_zero,add_le_iff_nonpos_right]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith only [big])
    · have mono := harm n hn
      have neg: ((↑(1:ℕ):ℝ)-3/2)/(n+↑(1:ℕ)-1:ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (by norm_num)
      linarith only [neg,mono,show (0:ℝ) ≤ (1/2)/(1+n:ℝ) by positivity]
    · have h1 := harm n hn
      have h2 := harm (n+1) (by omega)
      rw [Nat.cast_ofNat,show (2:ℝ)-3/2=1/2 by norm_num,show (n:ℝ)+2-1=1+n by ring]
      exact h1.trans ((le_add_of_nonneg_right (by positivity)).trans h2)
    · rw [Nat.cast_ofNat,show (3:ℝ)-3/2=3/2 by norm_num,show (n:ℝ)+3-1=n+2 by ring]
      exact harmonic_three h n harm hn
    · rw [Nat.cast_ofNat,show (4:ℝ)-3/2=5/2 by norm_num,show (n:ℝ)+4-1=n+3 by ring]
      exact grow n 4 hn _ (fun S b o => four_extra S b o (by omega))
    · exact a5.1
    · rw [Nat.cast_ofNat,show (6:ℝ)=5+1 by norm_num,show (n:ℝ)+(5+1)-1=n+5 by ring]
      exact a5.2
    · exact a7.1
    · rw [Nat.cast_ofNat,show (8:ℝ)=7+1 by norm_num,show (n:ℝ)+(7+1)-1=n+7 by ring]
      exact a7.2
    · exact a9.1
    · rw [Nat.cast_ofNat,show (10:ℝ)=9+1 by norm_num,show (n:ℝ)+(9+1)-1=n+9 by ring]
      exact a9.2
    · exact a11.1
    · rw [Nat.cast_ofNat,show (12:ℝ)=11+1 by norm_num,show (n:ℝ)+(11+1)-1=n+11 by ring]
      exact a11.2

lemma shelf_combine (h:ℕ → ℝ) (n k m:ℕ) (g:ℝ)
    (low: h n+g ≤ h (n+k))
    (high: h (n+k)+((m:ℝ)-↑(n+k:ℕ)-3/2)/(m-1) ≤ h m)
    (cost: (k:ℝ)/(m-1) ≤ g) :
    h n+((m:ℝ)-n-3/2)/(m-1) ≤ h m := by
  rw [Nat.cast_add] at high
  rw [show (m:ℝ)-n-3/2=(k:ℝ)+(m-(n+k)-3/2) by ring,add_div]
  linarith only [low,high,cost]

set_option maxHeartbeats 1500000 in
/-- Uniform extension estimate. For n below 47 we can start with
an eleven-block support, the four-block construction, or a single.
The size at the other end pays for this short initial portion. -/
lemma shelf_all (h:ℕ → ℝ)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (n m:ℕ) (pos: 0 < n) (le: n ≤ m) (large: 47 ≤ n ∨ 65 ≤ m) :
    h n+((m:ℝ)-n-3/2)/(m-1) ≤ h m := by
  generalize he: 47-n = t
  induction t using Nat.strong_induction_on generalizing n with
  | h t ih =>
    by_cases big: 47 ≤ n
    · have h' := shelf_large h grow n (m-n) big
      rw [Nat.add_sub_of_le le,Nat.cast_sub le,show (n:ℝ)+(m-n)=m by ring] at h'
      exact h'
    have hm: (65:ℝ) ≤ m := by exact_mod_cast (show 65 ≤ m by omega)
    have mp: 0 < (m:ℝ)-1 := by linarith only [hm]
    have np: 0 < (n:ℝ) := by exact_mod_cast pos
    by_cases first: 39 ≤ n
    · have last: (n:ℝ) ≤ 46 := by exact_mod_cast (show n ≤ 46 by omega)
      refine shelf_combine h n 11 m _
        (grow n 11 pos _ (fun S b o => shelf11 S b o first))
        (ih (47-(n+11)) (by omega) (n+11) (by omega) (by omega) (by omega) rfl) ?_
      rw [Nat.cast_ofNat,div_le_div_iff₀ mp (by positivity)]
      linarith only [hm,last]
    by_cases second: 6 ≤ n
    · have last: (n:ℝ) ≤ 38 := by exact_mod_cast (show n ≤ 38 by omega)
      refine shelf_combine h n 4 m _
        (grow n 4 pos _ (fun S b o => four_wing S b o second))
        (ih (47-(n+4)) (by omega) (n+4) (by omega) (by omega) (by omega) rfl) ?_
      rw [Nat.cast_ofNat]
      refine le_trans ?_ (div_le_div_of_nonneg_right (wing_uniform n (by exact_mod_cast second))
        (by positivity: 0 ≤ (n:ℝ)+4))
      rw [div_le_div_iff₀ mp (by positivity)]
      linarith only [hm,last]
    have last: (n:ℝ) ≤ 5 := by exact_mod_cast (show n ≤ 5 by omega)
    refine shelf_combine h n 1 m _ (grow n 1 pos _ deeper)
      (ih (47-(n+1)) (by omega) (n+1) (by omega) (by omega) (by omega) rfl) ?_
    rw [Nat.cast_one,div_le_div_iff₀ mp (by positivity)]
    linarith only [hm,last]

set_option maxHeartbeats 1300000 in
/-- Internal contact moments or forces cancel in a closed upper
assembly. Only the resultant at its bottom vertex b remains. -/
lemma island_book (L: Fin N → ℕ) (g: Fin N → Option (Fin N) → ℝ)
    (r:ℕ) (S: Finset (Fin N)) (b: ↥S)
    (ct: ∀ i j, g i j ≠ 0 → L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))
    (above: ∀ i ∈ S, r ≤ L i)
    (closed: ∀ i j, r ≤ L j → g i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S))
    (hr: 0 < r) (sole: ∀ i ∈ S, L i = r ↔ i = b.val) (a: ↥S → ℝ) :
    (∑ j, g b.val j)*a b+
      (∑ e: ↥S × ↥S, g e.1.val (some e.2.val)*(a e.1-a e.2)) =
    ∑ i: ↥S, ((∑ j, g i.val j)-(∑ j, g j (some i.val)))*a i := by
  classical
  have up (i: ↥S): (∑ j: ↥S, g j.val (some i.val)) = ∑ j, g j (some i.val) := by
    rw [← S.sum_subtype (p := fun j => j ∈ S) (fun _ => Iff.rfl) (fun j => g j (some i.val))]
    refine sum_subset (subset_univ _) ?_
    intro j _ nj
    by_contra ng
    exact nj ((closed j i (above i i.property) ng).mpr i.property)
  have dn (i: ↥S): (∑ j: ↥S, g i.val (some j.val)) =
      (∑ j, g i.val j) - (if i=b then ∑ j, g b.val j else 0) := by
    rw [← S.sum_subtype (p := fun j => j ∈ S) (fun _ => Iff.rfl) (fun j => g i.val (some j))]
    by_cases same: i = b
    · subst i
      rw [if_pos rfl,sub_self]
      refine sum_eq_zero fun j hj => ?_
      by_contra ng
      have l: L b.val = L j+1 := (ct _ _ ng).1
      have := above j hj
      have := (sole b.val b.property).mpr rfl
      omega
    have ne: L i.val ≠ r := fun e => same (Subtype.ext ((sole _ i.property).mp e))
    have top := above _ i.property
    have off: g i.val none = 0 := by
      by_contra ng
      have l: L i.val = 1 := (ct _ _ ng).1
      omega
    rw [if_neg same,sub_zero,Fintype.sum_option,off,zero_add]
    refine sum_subset (subset_univ _) ?_
    intro j _ nj
    by_contra ng
    have le: L i.val = L j+1 := (ct _ _ ng).1
    exact nj ((closed _ j (by omega) ng).mp i.property)
  rw [Fintype.sum_prod_type]
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j: ↥S => g i.val (some j.val)*a j)]
  simp only [← sum_mul,up,dn,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,ite_true]
  ring

set_option maxHeartbeats 1500000 in
/-- Extract a closed part above a cut, rebasing directly at the
pressure at the unique lowest vertex. No additional label is used. -/
lemma island_pack (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (r:ℕ) (S: Finset (Fin N)) (b u: Fin N)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (above: ∀ i ∈ S, r ≤ L i)
    (closed: ∀ i j, r ≤ L j → f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S))
    (hr: 0 < r) (sole: ∀ i ∈ S, L i = r ↔ i = b) (hb: b ∈ S) (hu: u ∈ S) :
    (∑ j, f b j) = (S.card:ℝ) ∧
    ∃ (T: Stack S.card) (v: Fin S.card), IsBalanced T ∧ HasSingleBase T ∧
      T.x v = x u-(∑ j, m b j)/S.card := by
  let root: ↥S := ⟨b,hb⟩
  let X: ↥S → ℝ := fun i => x i.val
  let J: ↥S → ℕ := fun i => L i.val - r + 1
  let E := ↥S × ↥S
  let F: E → ℝ := fun e => f e.1.val (some e.2.val)
  let M: E → ℝ := fun e => m e.1.val (some e.2.val)
  let R := ∑ j, m b j
  have pos (i: ↥S): 0 < L i.val := hr.trans_le (above _ i.property)
  have ext (i j) (ne: m i j ≠ 0): f i j ≠ 0 := by
    intro z
    have := out i j
    simp [z] at this
    exact ne this
  have force (a: ↥S → ℝ) :
      (∑ j, f b j)*a root+(∑ e: E, F e*(a e.1-a e.2)) = ∑ i, a i := by
    apply (island_book L f r S root (fun i j => (contact i j).2) above closed hr sole a).trans
    refine sum_congr rfl fun i _ => ?_
    rw [mass,if_neg (pos i).ne',add_sub_cancel_right,one_mul]
  have count: (∑ j, f b j) = (S.card:ℝ) := by simpa using force (fun _ => 1)
  have torque (a: ↥S → ℝ) :
      R*a root+(∑ e: E, M e*(a e.1-a e.2)) = ∑ i, X i*a i := by
    apply (island_book L m r S root (fun i j nz => (contact i j).2 (ext i j nz)) above
      (fun i j h nz => closed i j h (ext i _ nz)) hr sole a).trans
    refine sum_congr rfl fun i _ => ?_
    have hi := eq i.val
    simp only [sum_sub_distrib,← sum_mul,mass,if_neg (pos i).ne'] at hi
    exact congrArg (fun y => y*a i) (show (∑ j, m i.val j)-(∑ j, m j (some i.val)) = X i by
      unfold X; linarith only [hi])
  have base (i: ↥S): J i = 1 ↔ i = root := by
    have ai := above _ i.property
    rw [show J i = 1 ↔ L i.val = r by unfold J; omega,sole _ i.property]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have clear (i j: ↥S) (ne: i ≠ j) (e: J i = J j): 1 ≤ |X i-X j| := by
    have := above _ i.property
    have := above _ j.property
    unfold J at e
    exact apart _ _ (fun h => ne (Subtype.ext h)) (pos i) (by omega)
  have phys (e: E): 0 ≤ F e ∧ (F e ≠ 0 → J e.1 = J e.2+1) ∧
      |F e*X e.1-M e| ≤ F e/2 ∧ |F e*X e.2-M e| ≤ F e/2 := by
    refine ⟨(contact _ _).1,fun nz => ?_,out _ _,?_⟩
    · have h: L e.1.val = L e.2.val + 1 := ((contact _ _).2 nz).1
      have := above _ e.2.property
      unfold J; omega
    rw [abs_sub_comm]
    exact inc _ _
  have room: |S.card*X root-R| ≤ (S.card:ℝ)/2 := by
    have z := (abs_sum_le_sum_abs (fun j => f b j*x b-m b j) univ).trans
      (sum_le_sum fun j _ => out b j)
    simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul,count] at z
    simpa only [X,root,R,div_eq_mul_inv] using z
  have positive: (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hb⟩)
  have pay: R ≤ S.card*(R/(S.card:ℝ)) := (mul_div_cancel₀ _ positive.ne').symm.le
  simp only [count] at force
  obtain ⟨T,bt,st,hit⟩ := network Prod.fst Prod.snd F M X J root R (R/S.card)
    (fun _ => Nat.succ_pos _) base clear phys force torque room pay
  obtain ⟨v,hv⟩ := hit ⟨u,hu⟩
  exact ⟨count,T,v,bt,st,hv⟩

lemma island_credit (h:ℕ → ℝ)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (n m:ℕ) (positive: 0 < n) (le: n+2 ≤ m)
    (large: 47 ≤ n ∨ 65 ≤ m ∨ m ≤ n+3 ∨ (15 ≤ n ∧ m ≤ n+4)) :
    h n+((m:ℝ)-n-3/2)/(m-1) ≤ h m := by
  by_cases general: 47 ≤ n ∨ 65 ≤ m
  · exact shelf_all h grow n m positive (by omega) general
  have harm (i:ℕ) (p: 0 < i) := grow i 1 p _ deeper
  rcases (show m=n+2 ∨ m=n+3 ∨ (m=n+4 ∧ 15 ≤ n) by omega) with rfl|rfl|⟨rfl,hn⟩
  · rw [Nat.cast_add,Nat.cast_ofNat,show (n:ℝ)+2-n-3/2=1/2 by ring,show (n:ℝ)+2-1=1+n by ring]
    exact (harm n positive).trans ((le_add_of_nonneg_right (by positivity)).trans (harm (n+1) (by omega)))
  · rw [Nat.cast_add,Nat.cast_ofNat,show (n:ℝ)+3-n-3/2=3/2 by ring,show (n:ℝ)+3-1=n+2 by ring]
    exact harmonic_three h n harm positive
  rw [Nat.cast_add,Nat.cast_ofNat,show (n:ℝ)+4-n-3/2=5/2 by ring,show (n:ℝ)+4-1=n+3 by ring]
  exact grow n 4 positive _ (fun S b o => four_extra S b o hn)

set_option maxHeartbeats 1300000 in
/-- At every closed cut with a unique lowest block, the pressure
bound holds at the full budget. It also applies on the original
terminal row, where the general strict cut test does not apply. -/
lemma island_price (h:ℕ → ℝ)
    (upper: ∀ n (S: Stack n) (i: Fin n), IsBalanced S → HasSingleBase S → S.x i < h n)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (r:ℕ) (S: Finset (Fin N)) (b u: Fin N)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (above: ∀ i ∈ S, r ≤ L i)
    (closed: ∀ i j, r ≤ L j → f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S))
    (hr: 0 < r) (sole: ∀ i ∈ S, L i = r ↔ i = b) (hb: b ∈ S) (hu: u ∈ S)
    (k:ℕ) (le: S.card+2 ≤ k)
    (large: 47 ≤ S.card ∨ 65 ≤ k ∨ k ≤ S.card+3 ∨ (15 ≤ S.card ∧ k ≤ S.card+4))
    (a:ℝ) (cap: (∑ j, m b j) ≤ (∑ j, f b j)*(a+1)) :
    ((k:ℝ)-1)*(x u-h k-a) < 1/2+(∑ j, m b j)-(∑ j, f b j)*a := by
  obtain ⟨cnt,T,v,bal,one,hv⟩ :=
    island_pack L f m x r S b u contact mass out inc eq apart above closed hr sole hb hu
  have pos: 0 < S.card := card_pos.mpr ⟨_,hb⟩
  have cost := island_credit h grow _ _ pos le large
  let q := (∑ j, m b j)/(S.card:ℝ)
  have wp := (Nat.cast_pos (α := ℝ)).mpr pos
  have qcap: q ≤ a+1 := by rw [cnt,mul_comm (S.card:ℝ)] at cap; exact (div_le_iff₀ wp).mpr cap
  have qeq: (S.card:ℝ)*q = ∑ j, m b j := mul_div_cancel₀ _ wp.ne'
  have lift: x u-q < h S.card := by rw [← hv]; exact upper _ _ _ bal one
  have w: (S.card:ℝ)+2 ≤ k := by exact_mod_cast le
  have kp: 0 < (k:ℝ)-1 := by linarith only [wp,w]
  have a1 := mul_le_mul_of_nonneg_left cost kp.le
  rw [mul_add,mul_div_cancel₀ _ kp.ne'] at a1
  have a2 := mul_lt_mul_of_pos_left lift kp
  have a3 := mul_le_mul_of_nonneg_left qcap
    (show 0 ≤ (k:ℝ)-1-S.card by linarith only [w])
  rw [cnt]
  linarith only [a1,a2,a3,qeq]

set_option maxHeartbeats 1300000 in
/-- In a one-sided obstruction of size at least 65, the part
connected to the target has to use at least two terminals. -/
lemma island_root (h:ℕ → ℝ)
    (upper: ∀ n (S: Stack n) (i: Fin n), IsBalanced S → HasSingleBase S → S.x i < h n)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (u: Fin N)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (cap: ∀ i, m i none ≤ f i none/2) :
    let k := N-(univ.filter fun i => L i = 0).card+2
    (∑ i, max (m i none) (-(f i none/2))) ≤ (1+∑ i, f i none)*(x u-h k) →
    ∀ (S: Finset (Fin N)) (b: Fin N), u ∈ S → b ∈ S →
      (∀ i ∈ S, 0 < L i) →
      (∀ i j, f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S)) →
      (∀ i ∈ S, L i = 1 ↔ i = b) →
      k < 65 ∧ S.card < 47 ∧ S.card+3 < k ∧ (15 ≤ S.card → S.card+4 < k) := by
  intro k price S b hu hb above closed sole
  by_contra ng
  have large: 47 ≤ S.card ∨ 65 ≤ k ∨ k ≤ S.card+3 ∨ (15 ≤ S.card ∧ k ≤ S.card+4) := by
    omega
  have small: S.card+2 ≤ k := by
    let B := univ.filter (fun i => L i=0)
    have sub: S ⊆ Bᶜ := by
      intro i hi
      simp only [mem_compl,B,mem_filter,mem_univ,true_and]
      exact (above i hi).ne'
    have size := card_le_card sub
    rw [card_compl,Fintype.card_fin] at size
    exact Nat.add_le_add_right size 2
  have off (i): f b (some i) = 0 := by
    by_contra nz
    obtain ⟨le,t⟩ := (contact b _).2 nz
    have a := (sole b hb).mpr rfl
    simp only [supportLayer,Option.some_ne_none,false_or] at le t
    omega
  have moff (i): m b (some i)=0 := by simpa [off] using out b (some i)
  have pay: (∑ j, m b j) ≤ (∑ j, f b j)*(-(1/2)+1) := by
    simp only [Fintype.sum_option,off,moff,sum_const_zero,add_zero]
    linarith only [cap b]
  have low := island_price h upper grow L f m x 1 S b u contact mass out inc eq apart
    above (fun i j _ => closed i j) (by decide) sole hb hu k small large (-(1/2)) pay
  simp only [Fintype.sum_option,off,moff,sum_const_zero,add_zero] at low
  let w := fun i => max (m i none) (-(f i none/2))+f i none/2
  have high: m b none+f b none/2 ≤ ∑ i, w i :=
    le_trans (add_le_add (le_max_left _ _) le_rfl) (single_le_sum (f := w)
      (fun i _ => by unfold w; linarith only [le_max_right (m i none) (-(f i none/2))]) (mem_univ b))
  simp only [w,sum_add_distrib] at high
  rw [show (∑ i, f i none/2)=(∑ i, f i none)/2 by simp only [div_eq_mul_inv,← sum_mul]] at high
  have size: (k:ℝ)-1 = 1+∑ i, f i none := by
    rw [size_force L f mass]
    unfold k
    rw [Nat.cast_add,Nat.cast_ofNat]; ring
  rw [size] at low
  linarith only [low,high,price]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354715 (via LTS Wiki)
-- Bound by the layer number from R1 by @0thomas.
lemma ceiling {s: Stack N} (hN: 0 < N) (hs: IsBalanced s): overhang hN s ≤ (N:ℝ) := by
  obtain ⟨hv,F,P,nn,edge,force,_⟩ := hs
  have bound: ∀ n:ℕ, ∀ j, s.layer j = n → s.x j + 1/2 ≤ (n:ℝ) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have := (hv.1 j).1
      omega
    | succ n ih =>
      intro j hj
      have has: ∃ k, F j k ≠ 0 := by
        by_contra hf
        have hz: ∀ k, F j k = 0 := fun k => by by_contra hn; exact hf ⟨k,hn⟩
        have le: 0 ≤ ∑ k, F k (some j) := sum_nonneg fun k _ => nn k _
        have eq := force j
        simp only [hz,sum_const_zero] at eq
        linarith
      obtain ⟨k,nz⟩ := has
      obtain ⟨e,hi,hk⟩ := edge j k nz
      have lo: s.x j - 1/2 ≤ P j k := hi.1
      rw [Nat.cast_succ]
      cases k with
      | none =>
        have up: P j none ≤ 0 := hk
        linarith [Nat.cast_nonneg (α := ℝ) n]
      | some k =>
        change s.layer j = s.layer k + 1 at e
        have up: P j (some k) ≤ s.x k + 1/2 := hk.2
        linarith [ih k (by omega)]
  unfold overhang
  apply Finset.sup'_le
  exact fun j _ => (bound _ j rfl).trans (Nat.cast_le.mpr (hv.1 j).2)

/-- At each positive size take the supremum of all attainable
single-base centres and add the same strictly positive allowance.
This avoids any assumption that an optimum is attained. -/
lemma roster4 (gap:ℝ) (pos: 0 < gap) :
    let A := fun n:ℕ => {y:ℝ | ∃ (S: Stack n) (i: Fin n),
      IsBalanced S ∧ HasSingleBase S ∧ y = S.x i}
    let h := fun n => sSup (A n) + gap
    (∀ n (S: Stack n) (i: Fin n), IsBalanced S → HasSingleBase S → S.x i < h n) ∧
    (∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k)) := by
  intro A h
  have full (n:ℕ) (hn: 0 < n): (A n).Nonempty := by
    obtain ⟨S,bal,one,_⟩ := tower hn
    exact ⟨_,S,⟨0,hn⟩,bal,one,rfl⟩
  have bounded (n:ℕ): BddAbove (A n) := by
    refine ⟨(n:ℝ),?_⟩
    rintro z ⟨S,i,bal,_,rfl⟩
    have hn: 0 < n := Nat.zero_lt_of_lt i.isLt
    have b: S.x i + 1/2 ≤ overhang hn S :=
      le_sup' (fun j => S.x j+1/2) (mem_univ i)
    linarith only [b,ceiling hn bal]
  have jump (n k:ℕ) (hn: 0 < n) (g:ℝ)
      (build: ∀ S: Stack n, IsBalanced S → HasSingleBase S →
        ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
          ∀ i, ∃ j, S.x i+g ≤ T.x j): h n+g ≤ h (n+k) := by
    have le: sSup (A n) ≤ sSup (A (n+k))-g := by
      apply csSup_le (full n hn)
      rintro y ⟨S,i,bs,os,rfl⟩
      obtain ⟨T,bt,ot,cover⟩ := build S bs os
      obtain ⟨j,hj⟩ := cover i
      exact le_sub_iff_add_le.mpr (hj.trans (le_csSup (bounded _) ⟨T,j,bt,ot,rfl⟩))
    unfold h
    linarith only [le]
  refine ⟨fun n S i bal one => ?_,jump⟩
  have le := le_csSup (bounded n) (show S.x i ∈ A n from ⟨S,i,bal,one,rfl⟩)
  exact le.trans_lt (lt_add_of_pos_right _ pos)

/-- A test at the left endpoint of the rightmost block of the row below.
Only this block can be supporting a load to the right of that endpoint. -/
lemma next_price (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (i: Fin N)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (right: ∀ j, L j = L i → j ≠ i → x j+1 ≤ x i) (live: 0 < L i) :
    let a := x i - 1/2
    (∀ k, L k = L i+1 → (∑ j, m k j) ≤ (∑ j, f k j)*(a+1)) ∧
    (∑ k, if L k = L i+1 then max ((∑ j, m k j)-(∑ j, f k j)*a) 0 else 0) ≤
      ∑ k, (m k (some i)-f k (some i)*a) := by
  intro a
  have nz: ∀ k j, f k j = 0 → m k j = 0 := by
    intro k j h
    simpa [h] using out k j
  have low: ∀ k, 0 ≤ m k (some i) - f k (some i)*a := by
    intro k
    unfold a
    linarith only [(abs_le.mp (inc i k)).1]
  have sep: ∀ k, L k = L i+1 → ∀ j, j ≠ some i → m k j ≤ f k j*a := by
    intro k h j ne
    by_cases zero: f k j = 0
    · simp [zero,nz _ _ zero]
    have link := ((contact k j).2 zero).1
    cases j with
    | none =>
      simp only [supportLayer] at link
      omega
    | some j =>
      simp only [supportLayer] at link
      have far := right j (by omega) (fun e => ne (by rw [e]))
      have bound: x j+1/2 ≤ a := by unfold a; linarith only [far]
      linarith only [(abs_le.mp (inc j k)).2,mul_le_mul_of_nonneg_left bound (contact k (some j)).1]
  constructor
  · intro k h
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    by_cases ne: j = some i
    · subst j
      unfold a
      linarith only [(abs_le.mp (inc i k)).2]
    linarith only [sep k h j ne,(contact k j).1]
  refine sum_le_sum fun k _ => ?_
  split
  next h =>
    refine max_le ?_ (low k)
    rw [sum_mul,← sum_sub_distrib]
    have cp: (∑ j, (m k j-f k j*a)) ≤
        ∑ j: Option (Fin N), if j = some i then m k (some i)-f k (some i)*a else 0 := by
      refine sum_le_sum fun j _ => ?_
      split
      · next e => rw [e]
      next e => exact sub_nonneg.mp (by linarith only [sep k h j e])
    rwa [sum_ite_eq',if_pos (mem_univ _)] at cp
  exact low k

lemma balance_left (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (i: Fin N)
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (live: 0 < L i) :
    let a := x i - 1/2
    1/2 + (∑ k, (m k (some i)-f k (some i)*a)) =
      (∑ j, m i j) - (∑ j, f i j)*a := by
  intro a
  have hg := congrArg (fun w:ℝ => w*(1/2)) (mass i)
  simp only [if_neg live.ne'] at hg
  have he := eq i
  simp only [sum_sub_distrib,← sum_mul] at he ⊢
  unfold a
  linarith only [hg,he]

lemma terminal_count (L: Fin N → ℕ) (f: Fin N → Option (Fin N) → ℝ)
    (S: Finset (Fin N))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (live: ∀ i ∈ S, 0 < L i)
    (closed: ∀ i j, f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S)) :
    ∑ i ∈ S, f i none = (S.card:ℝ) := by
  let a := fun i => if i ∈ S then (1:ℝ) else 0
  have bal: (∑ i, ∑ j: Option (Fin N), f i j*(a i-j.elim 0 a)) =
      ∑ i ∈ S, f i none := by
    have e (i j): f i (some j)*(a i-a j) = 0 := by
      by_cases nz: f i (some j) = 0
      · simp [nz]
      simp only [a,closed i j nz,sub_self,mul_zero]
    simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,sub_zero,e,sum_const_zero,add_zero]
    simp only [a,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← bal,matrix_accounts,mul_zero,sub_zero]
  have z (i): ((∑ j, f i j)-(∑ j, f j (some i)))*a i=a i := by
    by_cases hi: i ∈ S
    · simp [mass,(live i hi).ne']
    simp [a,hi]
  simp only [z,a,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

lemma terminal_limb (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (i: Fin N)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (base: L i = 1) :
    (∑ j, f i j) = f i none ∧ (∑ j, m i j) = m i none ∧ 1 ≤ f i none ∧
    m i none ≤ f i none*(x i+1/2)-1/2 := by
  have off (j): f i (some j) = 0 := by
    by_contra nz
    obtain ⟨le,t⟩ := (contact i _).2 nz
    simp only [supportLayer,Option.some_ne_none,false_or] at le t
    omega
  have moff (j): m i (some j)=0 := by simpa [off] using out i (some j)
  have wf: (∑ j, f i j) = f i none := by simp [Fintype.sum_option,off]
  have wm: (∑ j, m i j) = m i none := by simp [Fintype.sum_option,moff]
  have p := mass i
  rw [wf,if_neg (by omega: L i≠0)] at p
  have bal := balance_left L f m x i mass eq (by omega)
  rw [wf,wm] at bal
  have le: (∑ k, (m k (some i)-f k (some i)*(x i-1/2))) ≤ ∑ k, f k (some i) := by
    refine sum_le_sum fun k _ => ?_
    linarith only [(abs_le.mp (inc i k)).2]
  exact ⟨wf,wm,by linarith only [p,sum_nonneg (s := univ) (fun k _ => (contact k (some i)).1)],
    by linarith only [le,p,bal]⟩

set_option maxHeartbeats 1300000 in
/-- Attach a counterweight beside an old root that extends at
most half a unit to the left of its pressure point. -/
lemma half_side (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (u: Fin N) (hu: S.layer u = 1) (q:ℝ) (hq: q ≤ 0) (zero: (∑ i, (S.x i-q)) = 0)
    (lifted: ∀ (a b: Fin N → ℝ) (v:ℝ),
      (∀ i j, S.layer i = S.layer j+1 → ∀ p:ℝ,
        |p-(S.x i-q)| ≤ 1/2 → |p-(S.x j-q)| ≤ 1/2 → b j+a j*p ≤ b i+a i*p) →
      (∀ i, S.layer i = 1 → |0-(S.x i-q)| ≤ 1/2 → v ≤ b i) →
        N*v ≤ ∑ i, (b i+a i*(S.x i-q)))
    (right: 0 ≤ S.x u-q) (endpt: S.x u-q ≤ 1/2) :
    ∃ T: Stack (N+2), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(3/2)/((N:ℝ)+2) ≤ T.x j := by
  let L: Fin 2 → ℕ := ![1,2]
  let X: Fin 2 → ℝ := ![-(1/2),-1]
  have x0: X 0 = -(1/2) := rfl
  have x1: X 1 = -1 := rfl
  have moment: ∑ i, X i = -(3/2) := by
    rw [show (univ: Finset (Fin 2)) = {0,1} by decide,sum_pair (by decide),x0,x1]
    ring
  have high: ∀ i, 0 < L i ∧ L i ≤ 1+1 := by unfold L; decide
  have only: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have mono: ∀ i j, L i = L j → i=j := by unfold L; decide
  have side (i) (eq: L i = 1+1): X i+1 ≤ S.x u-q := by
    rw [show i=1 from mono i 1 eq,x1]
    linarith
  refine wing S hs one u hu q hq zero lifted X L 0 (3/2) 1 (by decide)
    (Fintype.card_fin 2) moment high only (fun i j ne e => (ne (mono _ _ e)).elim) side ?_ ?_
  · intro a b a0 b0 pin A B push
    have low := pin 1 0 rfl (-1) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have top := push 0 rfl 0 (by rw [abs_le]; constructor <;> linarith only [right,endpt])
      (by rw [x0]; norm_num)
    simp only [a0,b0,zero_mul,add_zero,mul_zero] at low top
    rw [show (univ: Finset (Fin 2)) = {0,1} by decide,sum_pair (by decide),x1,a0,b0,zero_mul,add_zero]
    linarith only [low,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) top]
  rw [x0,abs_le]
  push_cast
  constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) N]

set_option maxHeartbeats 1900000 in
/-- Work on the stack above an old base with left endpoint taken
as the origin. No contact inequality is used at the old interface. -/
lemma socket (S: Stack N) (hs: IsBalanced S) (u: Fin N)
    (sole: ∀ i, S.layer i=1 ↔ i=u) :
    let x := fun i => S.x i-(S.x u-1/2)
    ∃ f m: Fin N → ℝ,
      (∀ i, 0 ≤ f i ∧ (f i ≠ 0 ↔ S.layer i=2) ∧ 0 ≤ m i ∧ m i ≤ f i ∧
        (f i ≠ 0 → 1 ≤ f i ∧ |f i*x i-m i|+1/2 ≤ f i/2)) ∧
      (∀ a b: Fin N → ℝ,
        (∀ i j, j ≠ u → S.layer i=S.layer j+1 → ∀ p:ℝ,
          |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 → b j+a j*p ≤ b i+a i*p) →
        b u+a u*(1/2)+(∑ i, (f i*b i+m i*a i)) ≤ ∑ i, (b i+a i*x i)) := by
  intro x
  obtain ⟨valid,F,p,nn,edge,mass,torque⟩ := hs
  have lu := (sole u).mpr rfl
  let P := fun i j => p i j-(S.x u-1/2)
  let M := fun i j => F i j*P i j
  let f := fun i => F i (some u)
  let m := fun i => M i (some u)
  have height (i j) (h: F i (some j) ≠ 0): S.layer i=S.layer j+1 := (edge i _ h).1
  have center: x u=1/2 := by dsimp [x]; ring
  have support (i j k: Fin N) (a: p i (some j) ∈ supportInterval S.x (some k)) :
      |P i (some j)-x k| ≤ 1/2 := by
    change S.x k-1/2 ≤ p i (some j) ∧ p i (some j) ≤ S.x k+1/2 at a
    unfold P x
    rw [abs_le]
    constructor <;> linarith only [a]
  have account (i): ∑ j, M i j = x i + ∑ k, M k (some i) := by
    simp only [M,P,x,mul_sub,sum_sub_distrib,← sum_mul,torque,mass]
    ring
  have off (i) (no: i ≠ u): F i none = 0 := by
    by_contra ng
    exact no ((sole i).mp (edge _ _ ng).1)
  have out (i) (li: S.layer i=2): ∑ j, F i j = f i ∧ ∑ j, M i j = m i := by
    have low (j) (ne: j ≠ u): F i (some j) = 0 := by
      by_contra ng
      have := height i j ng
      exact ne ((sole j).mp (by omega))
    have no: i ≠ u := fun h => by subst i; omega
    rw [Fintype.sum_option,Fintype.sum_option,off i no,zero_add,
      show M i none=0 by simp [M,off i no],zero_add]
    exact ⟨sum_eq_single_of_mem u (mem_univ _) (fun j _ hj => low j hj),
      sum_eq_single_of_mem u (mem_univ _) (fun j _ hj => by simp [M,low j hj])⟩
  have shape (i) (li: S.layer i=2): 1 ≤ f i ∧ |f i*x i-m i|+1/2 ≤ f i/2 := by
    have w := (out i li).1.symm.trans (mass i)
    have z := (out i li).2.symm.trans (account i)
    have h: |(∑ k, F k (some i))*x i - ∑ k, M k (some i)| ≤ (∑ k, F k (some i))/2 := by
      simp only [sum_mul,div_eq_mul_inv]
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      by_cases nk: F k (some i) = 0
      · simp [M,nk]
      unfold M
      rw [←mul_sub,abs_mul,abs_of_nonneg (nn k _),abs_sub_comm,←div_eq_mul_inv,←mul_one_div]
      exact mul_le_mul_of_nonneg_left (support k i i (edge _ _ nk).2.2) (nn _ _)
    rw [w,z,add_mul,one_mul,add_sub_add_left_eq_sub]
    exact ⟨le_add_of_nonneg_right (sum_nonneg fun k _ => nn k _),by linarith only [h]⟩
  refine ⟨f,m,?_,?_⟩
  · intro i
    have live: f i ≠ 0 ↔ S.layer i=2 := by
      refine ⟨fun ne => by have := height i u ne; omega,fun hi => ?_⟩
      linarith only [(shape i hi).1]
    have q: 0 ≤ m i ∧ m i ≤ f i := by
      by_cases nz: F i (some u)=0
      · simp [f,m,M,nz]
      have h := support i u u (edge _ _ nz).2.2
      rw [center,abs_le] at h
      exact ⟨mul_nonneg (nn _ _) (by linarith only [h]),
        mul_le_of_le_one_right (nn _ _) (by linarith only [h])⟩
    exact ⟨nn _ _,live,q.1,q.2,fun ne => shape i (live.mp ne)⟩
  intro a b step
  let C := fun i (j: Option (Fin N)) =>
    F i j*(b i-j.elim 0 b)+M i j*(a i-j.elim 0 a)
  have summ: ∀ i, ∑ j, C i j ≥
      F i none*b i+M i none*a i+(f i*b i+m i*a i)-(f i*b u+m i*a u) := by
    intro i
    have each (j: Fin N) (ne: j ≠ u): 0 ≤ C i (some j) := by
      by_cases nz: F i (some j)=0
      · simp [C,M,nz]
      have cmp := step i j ne (height i j nz) _ (support i j i (edge _ _ nz).2.1)
        (support i j j (edge _ _ nz).2.2)
      simp only [C,Option.elim_some,M]
      linarith only [mul_le_mul_of_nonneg_left cmp (nn i (some j))]
    have h := sum_nonneg (s := univ.erase u) fun j hj => each j (mem_erase.mp hj).1
    rw [Fintype.sum_option,← sum_erase_add _ _ (mem_univ u)]
    simp only [C,Option.elim_none,Option.elim_some,sub_zero] at h ⊢
    unfold f m
    linarith only [h]
  have bound := sum_le_sum (s := univ) (fun i _ => summ i)
  have ident: (∑ i, ∑ j, C i j) = ∑ i, (b i+a i*x i) := by
    unfold C
    rw [show (∑ i, ∑ j, (F i j*(b i-j.elim 0 b)+M i j*(a i-j.elim 0 a))) =
      (∑ i, ∑ j, F i j*(b i-j.elim 0 b))+(∑ i, ∑ j, M i j*(a i-j.elim 0 a)) by
        simp only [sum_add_distrib],matrix_accounts,matrix_accounts]
    simp only [mass,account,add_sub_cancel_right,one_mul,mul_zero,sub_zero,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [mul_comm (x i)]
  have load: F u none=1+∑ i, f i ∧ M u none=1/2+∑ i, m i := by
    have zero (j): F u (some j) = 0 := by
      by_contra nz
      have := height u j nz
      have := (valid.1 j).1
      omega
    simpa only [Fintype.sum_option,show ∀ j, M u (some j)=0 from fun j => by simp [M,zero],
      zero,sum_const_zero,add_zero,center] using And.intro (mass u) (account u)
  rw [ident,sum_sub_distrib,sum_add_distrib,
    sum_eq_single_of_mem u (mem_univ _) (fun i _ ne => by simp [M,off i ne])] at bound
  simp only [sum_add_distrib,←sum_mul,load.1,load.2] at bound ⊢
  linarith only [bound]

set_option maxHeartbeats 1500000 in
/-- Move a fraction of a single old reaction to the left foot. The
moment lost by the rest of the reactions is exactly s times the seam. -/
lemma mid_split (x f m: Fin N → ℝ) (l: Fin N) (t:ℝ)
    (tl: 1/2 ≤ t)
    (arms: ∀ i, 0 ≤ f i ∧ 0 ≤ m i ∧ m i ≤ f i ∧
        (f i ≠ 0 → 1 ≤ f i ∧ |f i*x i-m i|+1/2 ≤ f i/2))
    (nz: f l ≠ 0) (low: x l ≤ 1/2)
    (apart: ∀ j, f j ≠ 0 → j ≠ l → x l+1 ≤ x j) :
    ∃ (c s:ℝ) (g: Fin N → ℝ), 0 ≤ c ∧ 2*c ≤ t-1/2 ∧
      ((s=1/2 ∧ 2*c=t-1/2) ∨ s=1) ∧ (∑ i, g i)=s ∧
      ∀ i, 0 ≤ g i ∧ g i ≤ f i ∧ (g i ≠ 0 → |c-x i| ≤ 1/2) ∧
      |(m i-g i*c)-(f i-g i)*x i| ≤ (f i-g i)/2 ∧
      |(m i-g i*c)-(f i-g i)*(c+1/2)| ≤ (f i-g i)/2 := by
  let z := (t-1/2)/2
  let y := m l/f l
  let c := min z y
  let s:ℝ := if z ≤ y then 1/2 else 1
  let g := fun i => if i=l then s else 0
  obtain ⟨_,mn,_,a⟩ := arms l
  obtain ⟨pl,al⟩ := a nz
  have pos: 0 < f l := by linarith
  have mly: f l*y=m l := mul_div_cancel₀ _ nz
  have cc: 0 ≤ c := le_min (by unfold z; linarith) (div_nonneg mn pos.le)
  have cu: 2*c ≤ t-1/2 := by
    have := min_le_left z y
    unfold c
    unfold z at *
    linarith
  have sl: 1/2 ≤ s ∧ s ≤ 1 := by unfold s; split <;> constructor <;> norm_num
  have yb: c ≤ x l+1/2 := by
    apply (min_le_right z y).trans
    apply le_of_mul_le_mul_left _ pos
    linarith only [mly,al,neg_le_abs (f l*x l-m l)]
  refine ⟨c,s,g,cc,cu,?_,by simp [g],?_⟩
  · unfold c s z
    split
    · next hz => exact Or.inl ⟨rfl,by rw [min_eq_left hz]; ring⟩
    exact Or.inr rfl
  intro i
  obtain ⟨fn,_,mu,arm⟩ := arms i
  by_cases il: i=l
  · subst i
    rw [show g l=s from if_pos rfl]
    have cm: f l*c ≤ m l := (mul_le_mul_of_nonneg_left (min_le_right z y) pos.le).trans_eq mly
    have spare: m l-s*c ≤ (f l-s)*(x l+1/2) := by
      by_cases h: z ≤ y
      · rw [show s=1/2 from if_pos h]
        linarith only [al,neg_le_abs (f l*x l-m l),low,cc]
      have eq: c=y := min_eq_right (le_of_not_ge h)
      have cap: c ≤ x l+1/2 := yb
      have ex: f l*c=m l := by rw [eq,mly]
      linarith only [ex,mul_le_mul_of_nonneg_left cap (show 0 ≤ f l-s by linarith)]
    have base: (f l-s)*(x l-1/2) ≤ (f l-s)*c := mul_le_mul_of_nonneg_left
      (by linarith) (by linarith)
    have top: (f l-s)*(x l+1/2) ≤ (f l-s)*(c+1) := mul_le_mul_of_nonneg_left
      (by linarith) (by linarith)
    refine ⟨by linarith,by linarith,fun _ => ?_,?_,?_⟩
    all_goals rw [abs_le]; constructor <;> linarith only [cm,spare,base,top,yb,low,cc]
  rw [show g i=0 from if_neg il]
  by_cases h: f i = 0
  · have zero := le_antisymm (mu.trans_eq h) (arms i).2.1
    simp [h,zero]
  have sep := apart i h il
  have bot := mul_le_mul_of_nonneg_left (show c ≤ x i-1/2 by linarith) fn
  obtain ⟨_,ai⟩ := arm h
  simp only [zero_mul,sub_zero,ne_eq,not_true_eq_false,false_implies,true_and,le_refl]
  refine ⟨fn,?_,?_⟩
  · rw [abs_sub_comm]; linarith
  rw [abs_le]
  constructor <;> linarith only [mul_nonneg fn cc,mu,bot,ai,le_abs_self (f i*x i-m i)]

set_option maxHeartbeats 1500000 in
/-- Evaluate arbitrary virtual displacements at the transferred
pressure points and sum. -/
lemma mid_charge (x f m g a b: Fin N → ℝ) (c p q s t A B C D:ℝ)
    (count: ∑ i, f i = (N:ℝ)-1) (mom: 1/2+∑ i, m i = N*t)
    (split: ∀ i, 0 ≤ g i ∧ g i ≤ f i ∧ (g i ≠ 0 → |c-x i| ≤ 1/2) ∧
      |(m i-g i*c)-(f i-g i)*x i| ≤ (f i-g i)/2 ∧
      |(m i-g i*c)-(f i-g i)*(c+1/2)| ≤ (f i-g i)/2)
    (total: (∑ i, g i)=s)
    (up: 0 < (N:ℝ)-s) (vp: 0 < 1+s)
    (pe: (N-s)*p=N*t+(1-s)*c) (qe: (1+s)*q=(1+s)*c-1/2)
    (h1: 0 ≤ B+A*p) (h2: 0 ≤ D+C*q)
    (right: ∀ i, f i ≠ 0 → ∀ y:ℝ, |y-x i| ≤ 1/2 → |y-(c+1/2)| ≤ 1/2 →
      B+A*y ≤ b i+a i*y)
    (left: ∀ i, f i ≠ 0 → |c-x i| ≤ 1/2 → D+C*c ≤ b i+a i*c) :
    0 ≤ (∑ i, (f i*b i+m i*a i)) + (B+A*(c+1/2)) + (D+C*(c-1/2)) := by
  have cmp (i): (f i-g i)*B+(m i-g i*c)*A+g i*(D+C*c) ≤ f i*b i+m i*a i := by
    obtain ⟨nn,le,side,top,bot⟩ := split i
    have hl: g i*(D+C*c) ≤ g i*(b i+a i*c) := by
      by_cases ng: g i = 0
      · simp [ng]
      exact mul_le_mul_of_nonneg_left (left i (((lt_of_le_of_ne nn (Ne.symm ng)).trans_le le).ne') (side ng)) nn
    have hr: (f i-g i)*B+(m i-g i*c)*A ≤ (f i-g i)*b i+(m i-g i*c)*a i := by
      rcases le.eq_or_lt with h|h
      · have turn: m i-g i*c=0 := by
          linarith only [h,abs_le.mp bot,congrArg (fun z => z*(c+1/2)) h]
        rw [h,sub_self,show m i-f i*c=0 by rw [← h]; exact turn]
        simp
      have pos := sub_pos.mpr h
      let z := (m i-g i*c)/(f i-g i)
      have arm (r) (data: |(m i-g i*c)-(f i-g i)*r| ≤ (f i-g i)/2) :
          |z-r| ≤ 1/2 := by
        apply le_of_mul_le_mul_left _ pos
        rw [show (f i-g i)*|z-r| = |(f i-g i)*(z-r)| by rw [abs_mul,abs_of_pos pos],
          mul_sub,show (f i-g i)*z=m i-g i*c from mul_div_cancel₀ _ pos.ne',mul_one_div]
        exact data
      have hb := right i (by linarith) z (arm _ top) (arm _ bot)
      have step := mul_le_mul_of_nonneg_left hb pos.le
      rw [mul_add,mul_add,mul_left_comm _ A,mul_left_comm _ (a i),
        show (f i-g i)*z=m i-g i*c from mul_div_cancel₀ _ pos.ne'] at step
      linarith only [step]
    linarith only [hr,hl]
  have z := sum_le_sum (s := univ) (fun i _ => cmp i)
  simp only [sum_add_distrib,←sum_mul,sum_sub_distrib,count,total] at z ⊢
  linarith only [z,mul_nonneg up.le h1,mul_nonneg vp.le h2,congrArg (fun y => y*A) pe,
    congrArg (fun y => y*C) qe,congrArg (fun y => y*A) mom]

lemma socket_totals (x f m: Fin N → ℝ) (L: Fin N → ℕ) (u: Fin N)
    (test: ∀ a b: Fin N → ℝ,
      (∀ i j, j ≠ u → L i=L j+1 → ∀ p:ℝ,
        |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 → b j+a j*p ≤ b i+a i*p) →
      b u+a u*(1/2)+(∑ i, (f i*b i+m i*a i)) ≤ ∑ i, (b i+a i*x i)) :
    (∑ i, f i) = (N:ℝ)-1 ∧ 1/2+(∑ i, m i)=∑ i, x i := by
  have a := test (fun _ => 0) (fun _ => 1) (by intros; exact le_rfl)
  have b := test (fun _ => 0) (fun _ => -1) (by intros; exact le_rfl)
  have c := test (fun _ => 1) (fun _ => 0) (by intros; exact le_rfl)
  have d := test (fun _ => -1) (fun _ => 0) (by intros; exact le_rfl)
  simp only [zero_mul,one_mul,mul_one,mul_zero,zero_add,add_zero,neg_mul,mul_neg,
    sum_neg_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a b c d
  constructor <;> linarith

set_option maxHeartbeats 1300000 in
lemma part_pressure (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (S: Finset (Fin N)) (u: Fin N)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (cap: ∀ i, m i none ≤ f i none/2)
    (live: ∀ i ∈ S, 0 < L i)
    (closed: ∀ i j, f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S)) (us: u ∈ S)
    (many: ∀ b ∈ S, ¬(∀ i ∈ S, L i = 1 ↔ i = b)) :
    1/2+(∑ i ∈ S, max (m i none+f i none/2) 0) ≤ (S.card:ℝ) := by
  let T := S.filter fun i => L i = 1
  have cnt := terminal_count L f S mass live closed
  have filled: T.Nonempty := by
    have pos: (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,us⟩)
    obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ S, f i none) ≠ 0 by
      rw [cnt]; exact pos.ne')
    exact ⟨i,mem_filter.mpr ⟨hi,((contact i none).2 ne).1⟩⟩
  obtain ⟨j,hj,right⟩ := exists_max_image T x filled
  obtain ⟨js,jb⟩ := mem_filter.mp hj
  have pair: ∃ i ∈ T, i ≠ j := by
    by_contra! h
    exact many j js (fun i hi => ⟨fun e => h i (mem_filter.mpr ⟨hi,e⟩),fun e => e.symm ▸ jb⟩)
  obtain ⟨i,hi,ne⟩ := pair
  obtain ⟨ism,ib⟩ := mem_filter.mp hi
  have sep := apart i j ne (live _ ism) (ib.trans jb.symm)
  rw [abs_of_nonpos (sub_nonpos.mpr (right i hi))] at sep
  have pos := (terminal_limb L f m x j contact mass out inc eq jb).2.2.1
  have first: x j ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (show 0 < f j none by linarith only [pos])).mp
    linarith only [cap j,(abs_le.mp (out j none)).2]
  obtain ⟨massI,step⟩ := (terminal_limb L f m x i contact mass out inc eq ib).2.2
  have low: 1/2+max (m i none+f i none/2) 0 ≤ f i none := by
    rw [add_max]
    have z := mul_nonpos_of_nonneg_of_nonpos (contact i none).1
      (show x i ≤ 0 by linarith only [first,sep])
    exact max_le (by linarith only [z,step]) (by linarith only [massI])
  have all: (∑ j ∈ S, ((if j=i then (1:ℝ)/2 else 0)+max (m j none+f j none/2) 0)) ≤
      ∑ j ∈ S, f j none := by
    refine sum_le_sum fun j _ => ?_
    by_cases same: j=i
    · rw [if_pos same,same]; exact low
    rw [if_neg same,zero_add]
    exact max_le (by linarith only [cap j]) (contact j none).1
  rw [sum_add_distrib,sum_ite_eq',if_pos ism,cnt] at all
  exact all

lemma weight_cost (n s d h P Q:ℝ)
    (pos: 1 < n) (run: d+1 < n)
    (low: Q ≤ (n-1)*P) (high: (n-1-d)*(P+h) < Q) (bound: Q ≤ s) (pd: 0 ≤ d) :
    (n-1)*(n-1-d)*h < d*s := by
  have a := mul_le_mul_of_nonneg_left low (show 0 ≤ n-1-d by linarith only [run])
  have b := mul_lt_mul_of_pos_left high (sub_pos.mpr pos)
  linarith only [a,b,mul_le_mul_of_nonneg_left bound pd]

lemma width_bound (h:ℕ → ℝ)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (n s:ℕ) (large: 59 ≤ n)
    (cost: ∀ a:ℕ, s+2 ≤ a → a < n →
      ((n:ℝ)-1)*(a-1)*(h n-h a) < (n-a:ℝ)*s) :
    n ≤ s+13 := by
  by_contra! ng
  let k := n-12
  have e: n = k+12 := by unfold k; omega
  have move := grow k 12 (by omega) _ (fun S b o => shelf12 S b o (by omega))
  have p := cost k (by omega) (by omega)
  rw [e,Nat.cast_add,Nat.cast_ofNat] at p
  have sz: (47:ℝ) ≤ k := by exact_mod_cast (show 47 ≤ k by omega)
  have ss: (s:ℝ)+2 ≤ k := by exact_mod_cast (show s+2 ≤ k by omega)
  have pay: (12:ℝ)/(k+12:ℝ) ≤ h (k+12)-h k := by linarith only [move]
  have claim: ((k:ℝ)+12-k)*s ≤ ((k:ℝ)+12-1)*(k-1)*(12/(k+12:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [ss,mul_le_mul_of_nonneg_right ss (Nat.cast_nonneg k)]
  have pos := mul_nonneg (show 0 ≤ (k:ℝ)+12-1 by linarith only [sz])
    (show 0 ≤ (k:ℝ)-1 by linarith only [sz])
  exact p.not_ge (claim.trans (mul_le_mul_of_nonneg_left pay pos))

set_option maxHeartbeats 1300000 in
/-- In a one-sided obstruction of size at least 65, the part
connected to the target can miss at most eleven active blocks. -/
lemma most_labels (h:ℕ → ℝ)
    (upper: ∀ n (S: Stack n) (i: Fin n), IsBalanced S → HasSingleBase S → S.x i < h n)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (u: Fin N)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (cap: ∀ i, m i none ≤ f i none/2) :
    let k := N-(univ.filter fun i => L i = 0).card+2
    (∑ i, max (m i none) (-(f i none/2))) ≤ (1+∑ i, f i none)*(x u-h k) →
    65 ≤ k →
    (∀ (S: Finset (Fin N)) (j:ℕ), u ∈ S → S.card ≤ j → j+2 < k →
      (∀ i ∈ S, 0 < L i) → (∀ i l, f i (some l) ≠ 0 → (i ∈ S ↔ l ∈ S)) →
      (∀ i ∈ S, L i=1 → (∑ l, m i l) ≤ (∑ l, f i l)*(-(1/2)+1)) →
      (1+(j:ℝ))*(x u-h (j+2)-(-(1/2))) < 1/2+
        (∑ i ∈ S, if L i=1 then max ((∑ l, m i l)-(∑ l, f i l)*(-(1/2))) 0 else 0)) →
    ∀ S: Finset (Fin N), u ∈ S → (∀ i ∈ S, 0 < L i) →
      (∀ i j, f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S)) →
      k ≤ S.card+13 := by
  intro k price large cut S us live closed
  have many (b) (bs: b ∈ S) (sole: ∀ i ∈ S, L i = 1 ↔ i = b): False := by
    have low := (island_root h upper grow L f m x u contact mass out inc eq apart cap
      price S b us bs live closed sole).1
    exact low.not_ge large
  let Z := fun i => max (m i none+f i none/2) 0
  let A := 1/2 + ∑ i ∈ S, Z i
  have bound: A ≤ S.card :=
    part_pressure L f m x S u contact mass out inc eq apart cap live closed us many
  have comp: A ≤ 1/2 + ∑ i, Z i :=
    add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _))
  have subtotal: (∑ i, Z i) =
      (∑ i, max (m i none) (-(f i none/2)))+(∑ i, f i none)/2 := by
    rw [show (∑ i, f i none)/2 = (∑ i, f i none/2) by simp only [div_eq_mul_inv,← sum_mul],
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [max_add,neg_add_cancel]
  have size: (k:ℝ)-1 = 1+∑ i, f i none := by
    rw [size_force L f mass]
    unfold k
    rw [Nat.cast_add,Nat.cast_ofNat]; ring
  have low: A ≤ ((k:ℝ)-1)*(x u-h k+1/2) := by
    rw [size]
    linarith only [subtotal,comp,price]
  have step (i) (base: L i = 1) := terminal_limb L f m x i contact mass out inc eq base
  have limit (i) (_: i ∈ S) (base: L i=1) :
      (∑ l, m i l) ≤ (∑ l, f i l)*(-(1/2)+1) := by
    rw [(step i base).1,(step i base).2.1]
    linarith only [cap i]
  have val (i): (if L i=1 then max ((∑ l, m i l)-(∑ l, f i l)*(-(1/2))) 0 else 0) = Z i := by
    by_cases same: L i = 1
    · rw [if_pos same,(step i same).1,(step i same).2.1]
      unfold Z
      congr 1
      ring
    have f0: f i none = 0 := by
      by_contra ng
      exact same ((contact i none).2 ng).1
    have m0: m i none = 0 := by simpa [f0] using out i none
    simp [same,Z,f0,m0]
  refine width_bound h grow k S.card (by omega) ?_
  intro a small big
  have test := cut S (a-2) us (by omega) (by omega) live closed limit
  simp only [val,show a-2+2=a by omega,Nat.cast_sub (by omega: 2 ≤ a),Nat.cast_ofNat] at test
  have p: (a:ℝ) < k := by exact_mod_cast big
  have r: (2:ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
  have g: ((k:ℝ)-1-(k-a))*(x u-h k+1/2+(h k-h a)) < A := by
    unfold A
    linarith only [test]
  have out := weight_cost k S.card ((k:ℝ)-a) (h k-h a) (x u-h k+1/2) A
    (by linarith only [p,r]) (by linarith only [r]) low g bound (by linarith only [p])
  linarith only [out]

/-- The output of row k+1 is the input of row k. At row zero
interpret this as the output to the table. -/
lemma through_level (L: Fin N → ℕ) (g: Fin N → Option (Fin N) → ℝ)
    (layer: ∀ i j, g i j ≠ 0 → L i = supportLayer L j + 1 ∧
      (j = none ∨ 0 < supportLayer L j)) (k:ℕ) :
    (∑ i ∈ univ.filter (fun i => L i = k+1), ∑ j, g i j) =
    if k=0 then ∑ i, g i none else ∑ i ∈ univ.filter (fun i => L i = k), ∑ j, g j (some i) := by
  have tab (i: Fin N): (if L i = k+1 then g i none else 0) =
      if k=0 then g i none else 0 := by
    by_cases h: g i none = 0
    · simp [h]
    have w: L i = 1 := (layer i none h).1
    by_cases z: k=0
    · simp [z,w]
    simp [w,z]
  have high (i j: Fin N): (if L i = k+1 then g i (some j) else 0) =
      if k=0 then 0 else if L j=k then g i (some j) else 0 := by
    by_cases h: g i (some j) = 0
    · simp [h]
    have a := layer i _ h
    simp only [supportLayer,reduceCtorEq,false_or] at a
    by_cases z: k=0
    · rw [if_neg (by omega: L i ≠ k+1),if_pos z]
    simp only [a.1,Nat.add_right_cancel_iff,if_neg z]
  simp only [Fintype.sum_option,sum_filter,sum_add_distrib,ite_sum_zero,tab,high]
  by_cases z: k=0
  · simp only [if_pos z,sum_const_zero,add_zero]
  simp only [if_neg z,sum_const_zero,zero_add]; exact sum_comm

/-- Bookkeeping for an unfinished path. The row term d is either 1
or the centre of the replacement block. The reservoir t is either its
mass or its moment. -/
lemma weighted_ledger (L: Fin N → ℕ) (g: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (t d:ℕ → ℝ) (A:ℕ → Finset (Fin N)) (k:ℕ)
    (layer: ∀ i j, g i j ≠ 0 → L i = supportLayer L j + 1 ∧
      (j = none ∨ 0 < supportLayer L j))
    (valid: ∀ r, 1 ≤ r → r ≤ k → (∀ i ∈ A r, L i = r) ∧
      (∀ i, L i = r → i ∉ A r →
        (∑ j, g i j) - (∑ j, g j (some i)) = x i) ∧
      t r + (∑ i ∈ A r, ((∑ j, g i j) - (∑ j, g j (some i)))) = d r + t (r+1)) :
    t 1 + (∑ i, g i none) =
      (∑ j ∈ range k, (d (j+1) +
        ∑ i ∈ univ.filter (fun i => L i = j+1 ∧ i ∉ A (j+1)), x i)) +
      (t (k+1) + ∑ i ∈ univ.filter (fun i => L i = k+1), ∑ j, g i j) := by
  induction k with
  | zero => rw [through_level L g layer 0]; simp
  | succ k ih =>
    rw [ih (fun r hr hk => valid r hr (by omega)),sum_range_succ]
    have upper := through_level L g layer (k+1)
    rw [if_neg (by omega: k+1 ≠ 0)] at upper
    rw [upper]
    obtain ⟨sub,good,step⟩ := valid (k+1) (by omega) le_rfl
    let row := univ.filter fun i => L i = k+1
    let flux := fun i => (∑ j, g i j) - (∑ j, g j (some i))
    have part: (∑ i ∈ row, flux i) = (∑ i ∈ A (k+1), flux i) +
        ∑ i ∈ univ.filter (fun i => L i = k+1 ∧ i ∉ A (k+1)), x i := by
      have ha: row.filter (fun i => i ∈ A (k+1)) = A (k+1) := by
        ext i
        simp only [row,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
        exact sub i
      rw [← sum_filter_add_sum_filter_not row (fun i => i ∈ A (k+1)),ha]
      congr 1
      rw [show row.filter (fun i => i ∉ A (k+1)) =
        univ.filter (fun i => L i = k+1 ∧ i ∉ A (k+1)) from filter_filter _ _ _]
      exact sum_congr rfl fun i hi => good i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
    dsimp only [row,flux] at part
    rw [sum_sub_distrib] at part
    linarith only [part,step]

set_option maxHeartbeats 1500000 in
/-- Conservation at an intermediate row of the pressure sweep. -/
lemma entries (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (k:ℕ) (e:ℕ → ℕ) (y d:ℕ → ℝ)
    (A:ℕ → Finset (Fin N))
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ j, f j (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i j, |m j (some i) - f j (some i)*x i| ≤ f j (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ j, (m j (some i) - f j (some i)*x i)) = 0)
    (path: ∀ r, 1 ≤ r → r ≤ k →
      (∀ i ∈ A r, L i = r) ∧
      (∀ i, L i = r → i ∉ A r → y r ≤ x i-1/2 ∧ y (r+1) ≤ x i-1/2) ∧
      e r+(A r).card = 1+e (r+1) ∧
      e r*y r + (∑ i ∈ A r, ((∑ j, max (m i j) (f i j*y r)) -
        (∑ j, max (m j (some i)) (f j (some i)*y (r+1))))) = d r-1/2+e (r+1)*y (r+1)) :
    let Q := fun j => univ.filter (fun i => L i = j+1 ∧ i ∉ A (j+1))
    let S := univ.filter (fun i => L i = k+1)
    let C := ∑ j ∈ range k, (1+((Q j).card:ℝ))
    let B := ∑ j ∈ range k, (d (j+1)-1/2+∑ i ∈ Q j, x i)
    let g := fun i j => max (m i j) (f i j*y (k+1))
    (e 1:ℝ)+(∑ i, f i none) = C+(e (k+1) + ∑ i ∈ S, ∑ j, f i j) ∧
    e 1*y 1+(∑ i, max (m i none) (f i none*y 1)) =
      B+(e (k+1)*y (k+1) + ∑ i ∈ S, ∑ j, g i j) := by
  intro Q S C B g
  let h := fun i j => max (m i j) (f i j*y (L i))
  have layer (i j) := (contact i j).2
  have source (i j) (p: h i j ≠ 0): L i = supportLayer L j + 1 ∧
      (j = none ∨ 0 < supportLayer L j) := by
    apply layer i j
    intro z
    have a: m i j = 0 := by simpa [z] using out i j
    exact p (by simp [h,z,a])
  have outgoing (i j r) (u: supportLayer L j = r) :
      h i j = max (m i j) (f i j*y (r+1)) := by
    by_cases w: f i j = 0
    · simp [w,h]
    unfold h
    rw [(layer i j w).1,u]
  have base (i): h i none = max (m i none) (f i none*y 1) := outgoing i none 0 rfl
  have cap (i) (p: i ∈ S): (∑ j, h i j) = ∑ j, g i j := by
    simp only [h,g,(mem_filter.mp p).2]
  have force (i) (live: 0 < L i): (∑ j, f i j) - (∑ j, f j (some i)) = 1 := by
    simp only [mass,if_neg live.ne',add_sub_cancel_right]
  constructor
  · have a := weighted_ledger L f (fun _ => 1) (fun r => e r) (fun _ => 1) A k layer
    have v := a (by
      intro r hr hk
      obtain ⟨sel,_,extra,_⟩ := path r hr hk
      refine ⟨sel,fun i li _ => force i (by omega),?_⟩
      have all := sum_congr (s₁ := A r) rfl (fun i hi => force i (hr.trans_eq (sel i hi).symm))
      rw [all,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast extra)
    simpa only [sum_const,nsmul_eq_mul,mul_one,C,Q,S] using v
  have a := weighted_ledger L h x (fun r => e r*y r) (fun r => d r-1/2) A k source
  have v := a (by
    intro r hr hk
    obtain ⟨sel,stay,_,extra⟩ := path r hr hk
    refine ⟨sel,?_,?_⟩
    · intro i li left
      obtain ⟨ya,yb⟩ := stay i li left
      have fa (j): h i j = m i j :=
        retained_arm _ _ _ _ (contact i j).1 (out i j) (by rwa [li])
      have fb (j): h j (some i) = m j (some i) := by
        rw [outgoing j (some i) r li]
        have arm := inc i j
        rw [abs_sub_comm] at arm
        exact retained_arm _ _ _ _ (contact j (some i)).1 arm yb
      simp only [fa,fb]
      have z := eq i
      simp only [sum_sub_distrib,← sum_mul,mass,if_neg (by omega: L i ≠ 0)] at z
      linarith only [z]
    have term (i) (hi: i ∈ A r) :
        (∑ j, h i j) - (∑ j, h j (some i)) =
          (∑ j, max (m i j) (f i j*y r)) -
          (∑ j, max (m j (some i)) (f j (some i)*y (r+1))) := by
      have sh (j): h j (some i) = max (m j (some i)) (f j (some i)*y (r+1)) :=
        outgoing j (some i) r (sel i hi)
      simp only [sh]
      simp only [h,sel i hi]
    rw [sum_congr rfl term]
    exact extra)
  simp only [base] at v
  rw [← sum_congr rfl cap]
  exact v

set_option maxHeartbeats 1300000 in
/-- At a stalled row with one block wholly beyond the threshold, the
charge at the next cut also limits the moment of the earlier rows.
B and C are their first moment and block count, M is the initial
available mass, and D is the denominator used for the next cut. -/
lemma single_gap (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (i: Fin N) (e y M C B P D Z:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ j, f j (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i j, |m j (some i) - f j (some i)*x i| ≤ f j (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ j, (m j (some i) - f j (some i)*x i)) = 0)
    (pos: 0 < L i)
    (right: ∀ j, L j = L i → j ≠ i → x j+1 ≤ x i)
    (seam: y < x i-1/2)
    (only: ∀ j, L j = L i → j ≠ i → x j-1/2 ≤ y) :
    let a := x i - 1/2
    let S := univ.filter (fun j => L j = L i)
    let A := univ.filter (fun j => L j = L i ∧ x j-1/2 ≤ y)
    let w := fun j => ∑ l, f j l
    let z := fun j => ∑ l, max (m j l) (f j l*y)
    M = C+(e+∑ j ∈ S, w j) →
    B+(e*y+∑ j ∈ S, z j)+1/2 ≤ M*P →
    (e+∑ j ∈ A, w j)*a < e*y+(∑ j ∈ A, z j)+1/2 →
    D*(Z-a) < 1/2 + (∑ j, if L j = L i+1 then max ((∑ l, m j l)-w j*a) 0 else 0) →
    B < C*a + M*(P-a) - D*(Z-a) := by
  intro a S A w z wt init gap cut
  have split: A = S.erase i := by
    ext j
    simp only [A,S,mem_erase,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨fun n => seam.not_ge (n ▸ h.2),h.1⟩,
      fun h => ⟨h.2,only j h.2 h.1⟩⟩
  have is: i ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [← sum_erase_add _ w is, ← split] at wt
  rw [← sum_erase_add _ z is, ← split] at init
  have orig: z i = ∑ l, m i l :=
    sum_congr rfl fun l _ => retained_arm _ _ _ _ (contact i l).1 (out i l) seam.le
  have next := (next_price L f m x i contact out inc right pos).2
  have bal := balance_left L f m x i mass eq pos
  change 1/2+_ = _-w i*a at bal
  have charge: D*(Z-a) < z i-w i*a := by
    rw [orig,← bal]
    exact cut.trans_le (add_le_add le_rfl next)
  linarith only [congrArg (fun z => z*a) wt,init,gap,charge]

lemma sum_truss5 (g: Fin 5 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4 := by
  rw [show (univ: Finset (Fin 5)) = {0,1,2,3,4} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- Fixed support, with rows of widths 1,2,2.
The starting weight is 340 and additional weight can
pass at zero through a block on each row. -/
lemma truss5 {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 340 ≤ N) :
    ∃ T: Stack (N+5), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(109/24)/((N:ℝ)+5) ≤ T.x j := by
  let L: Fin 5 → ℕ := ![1,2,2,3,3]
  let c: Fin 5 → ℤ := ![-11,-9,-33,-11,-45]
  let X := fun i => (c i:ℝ)/24
  have pos: (340:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 3 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 24 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (24:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<24)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have x0: X 0 = -11/24 := by change (↑(-11:ℤ):ℝ)/24 = _; norm_num
  have x1: X 1 = -3/8 := by change (↑(-9:ℤ):ℝ)/24 = _; norm_num
  have x2: X 2 = -11/8 := by change (↑(-33:ℤ):ℝ)/24 = _; norm_num
  have x3: X 3 = -11/24 := by change (↑(-11:ℤ):ℝ)/24 = _; norm_num
  have x4: X 4 = -15/8 := by change (↑(-45:ℤ):ℝ)/24 = _; norm_num
  have sum: ∑ i, X i = -(109/24) := by rw [sum_truss5,x0,x1,x2,x3,x4]; norm_num
  have tip: |0-X 3| ≤ 1/2 := by rw [x3]; norm_num
  have room: |((N:ℝ)+5)*X 0+(109/24)| ≤ (N+5:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 3 (109/24) size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 3 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    linarith only [r0,r1,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-340 by linarith only [pos]) above
  have h0 := link 1 0 rfl (79/1956) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-23/24) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (1/24) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-7/8) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-15/8) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  rw [sum_truss5,x0,x1,x2,x3,x4]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4]

lemma sum_truss7 (g: Fin 7 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4+g 5+g 6 := by
  rw [show (univ: Finset (Fin 7)) = {0,1,2,3,4,5,6} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- Fixed support, with rows of widths 1,2,2,2.
The starting weight is 375 and additional weight can
pass at zero through a block on each row. -/
lemma truss7 {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 375 ≤ N) :
    ∃ T: Stack (N+7), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(34/5)/((N:ℝ)+7) ≤ T.x j := by
  let L: Fin 7 → ℕ := ![1,2,2,3,3,4,4]
  let c: Fin 7 → ℤ := ![-9,-7,-27,-9,-36,-10,-38]
  let X := fun i => (c i:ℝ)/20
  have pos: (375:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 5 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 20 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (20:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<20)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
  have x0: X 0 = -9/20 := by change (↑(-9:ℤ):ℝ)/20 = _; norm_num
  have x1: X 1 = -7/20 := by change (↑(-7:ℤ):ℝ)/20 = _; norm_num
  have x2: X 2 = -27/20 := by change (↑(-27:ℤ):ℝ)/20 = _; norm_num
  have x3: X 3 = -9/20 := by change (↑(-9:ℤ):ℝ)/20 = _; norm_num
  have x4: X 4 = -9/5 := by change (↑(-36:ℤ):ℝ)/20 = _; norm_num
  have x5: X 5 = -1/2 := by change (↑(-10:ℤ):ℝ)/20 = _; norm_num
  have x6: X 6 = -19/10 := by change (↑(-38:ℤ):ℝ)/20 = _; norm_num
  have sum: ∑ i, X i = -(34/5) := by rw [sum_truss7,x0,x1,x2,x3,x4,x5,x6]; norm_num
  have tip: |0-X 5| ≤ 1/2 := by rw [x5]; norm_num
  have room: |((N:ℝ)+7)*X 0+(34/5)| ≤ (N+7:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 5 (34/5) size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 5 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    have r2 := link 5 3 rfl 0 (by rw [x5]; norm_num) (by rw [x3]; norm_num)
    linarith only [r0,r1,r2,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-375 by linarith only [pos]) above
  have h0 := link 1 0 rfl (87/1780) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-19/20) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (1/20) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-17/20) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-37/20) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  have h5 := link 5 3 rfl (-1/752) (by rw [x5]; norm_num) (by rw [x3]; norm_num)
  have h6 := link 6 4 rfl (-19/10) (by rw [x6]; norm_num) (by rw [x4]; norm_num)
  rw [sum_truss7,x0,x1,x2,x3,x4,x5,x6]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4,h5,h6]

lemma sum_truss8 (g: Fin 8 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7 := by
  rw [show (univ: Finset (Fin 8)) = {0,1,2,3,4,5,6,7} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- Fixed support, with rows of widths 1,2,2,3.
The starting weight is 3131/10 and additional weight can
pass at zero through a block on each row. -/
lemma truss8 {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 314 ≤ N) :
    ∃ T: Stack (N+8), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(74/9)/((N:ℝ)+8) ≤ T.x j := by
  let L: Fin 8 → ℕ := ![1,2,2,3,3,4,4,4]
  let c: Fin 8 → ℤ := ![-16,-11,-47,-16,-65,-11,-47,-83]
  let X := fun i => (c i:ℝ)/36
  have pos: (314:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 5 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 36 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (36:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<36)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
  have x0: X 0 = -4/9 := by change (↑(-16:ℤ):ℝ)/36 = _; norm_num
  have x1: X 1 = -11/36 := by change (↑(-11:ℤ):ℝ)/36 = _; norm_num
  have x2: X 2 = -47/36 := by change (↑(-47:ℤ):ℝ)/36 = _; norm_num
  have x3: X 3 = -4/9 := by change (↑(-16:ℤ):ℝ)/36 = _; norm_num
  have x4: X 4 = -65/36 := by change (↑(-65:ℤ):ℝ)/36 = _; norm_num
  have x5: X 5 = -11/36 := by change (↑(-11:ℤ):ℝ)/36 = _; norm_num
  have x6: X 6 = -47/36 := by change (↑(-47:ℤ):ℝ)/36 = _; norm_num
  have x7: X 7 = -83/36 := by change (↑(-83:ℤ):ℝ)/36 = _; norm_num
  have sum: ∑ i, X i = -(74/9) := by rw [sum_truss8,x0,x1,x2,x3,x4,x5,x6,x7]; norm_num
  have tip: |0-X 5| ≤ 1/2 := by rw [x5]; norm_num
  have room: |((N:ℝ)+8)*X 0+(74/9)| ≤ (N+8:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 5 (74/9) size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 5 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    have r2 := link 5 3 rfl 0 (by rw [x5]; norm_num) (by rw [x3]; norm_num)
    linarith only [r0,r1,r2,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-(3131/10) by linarith only [pos]) above
  have h0 := link 1 0 rfl (1442/26541) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-17/18) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (1/18) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-29/36) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-65/36) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  have h5 := link 5 3 rfl (-55/56538) (by rw [x5]; norm_num) (by rw [x3]; norm_num)
  have h6 := link 6 4 rfl (-47/36) (by rw [x6]; norm_num) (by rw [x4]; norm_num)
  have h7 := link 7 4 rfl (-83/36) (by rw [x7]; norm_num) (by rw [x4]; norm_num)
  rw [sum_truss8,x0,x1,x2,x3,x4,x5,x6,x7]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4,h5,h6,h7]

lemma sum_truss10 (g: Fin 10 → ℝ): ∑ i, g i =
    g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7+g 8+g 9 := by
  rw [show (univ: Finset (Fin 10)) = {0,1,2,3,4,5,6,7,8,9} by decide,
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

set_option maxHeartbeats 3200000 in
/-- Fixed support, with rows of widths 1,2,2,3,2.
The starting weight is 203447/675 and additional weight can
pass at zero through a block on each row. -/
lemma truss10 {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 302 ≤ N) :
    ∃ T: Stack (N+10), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(717/64)/((N:ℝ)+10) ≤ T.x j := by
  let L: Fin 10 → ℕ := ![1,2,2,3,3,4,4,4,5,5]
  let c: Fin 10 → ℤ := ![-26,-17,-81,-26,-124,-31,-95,-160,-31,-126]
  let X := fun i => (c i:ℝ)/64
  have pos: (302:ℝ) ≤ N := by exact_mod_cast big
  have layers: ∀ i, 0 < L i ∧ L i ≤ L 8 := by unfold L; decide
  have root: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have apart: ∀ i j, i ≠ j → L i = L j → 64 ≤ |c i-c j| := by
    unfold c L
    decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    have d: (64:ℝ) ≤ |(c i:ℝ)-c j| := by exact_mod_cast apart i j ne e
    unfold X
    rw [← sub_div,abs_div,abs_of_pos (by norm_num: (0:ℝ)<64)]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa using d)
  have size: Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  have x0: X 0 = -13/32 := by change (↑(-26:ℤ):ℝ)/64 = _; norm_num
  have x1: X 1 = -17/64 := by change (↑(-17:ℤ):ℝ)/64 = _; norm_num
  have x2: X 2 = -81/64 := by change (↑(-81:ℤ):ℝ)/64 = _; norm_num
  have x3: X 3 = -13/32 := by change (↑(-26:ℤ):ℝ)/64 = _; norm_num
  have x4: X 4 = -31/16 := by change (↑(-124:ℤ):ℝ)/64 = _; norm_num
  have x5: X 5 = -31/64 := by change (↑(-31:ℤ):ℝ)/64 = _; norm_num
  have x6: X 6 = -95/64 := by change (↑(-95:ℤ):ℝ)/64 = _; norm_num
  have x7: X 7 = -5/2 := by change (↑(-160:ℤ):ℝ)/64 = _; norm_num
  have x8: X 8 = -31/64 := by change (↑(-31:ℤ):ℝ)/64 = _; norm_num
  have x9: X 9 = -63/32 := by change (↑(-126:ℤ):ℝ)/64 = _; norm_num
  have sum: ∑ i, X i = -(717/64) := by rw [sum_truss10,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]; norm_num
  have tip: |0-X 8| ≤ 1/2 := by rw [x8]; norm_num
  have room: |((N:ℝ)+10)*X 0+(717/64)| ≤ (N+10:ℝ)/2 := by
    rw [x0,abs_le]
    norm_num
    constructor <;> linarith only [pos]
  refine stand S hs one X L 0 8 (717/64) size sum layers root sep ?_ tip room
  intro a b a0 b0 link
  have above: 0 ≤ b 8 := by
    have r0 := link 1 0 rfl 0 (by rw [x1]; norm_num) (by rw [x0]; norm_num)
    have r1 := link 3 1 rfl 0 (by rw [x3]; norm_num) (by rw [x1]; norm_num)
    have r2 := link 5 3 rfl 0 (by rw [x5]; norm_num) (by rw [x3]; norm_num)
    have r3 := link 8 5 rfl 0 (by rw [x8]; norm_num) (by rw [x5]; norm_num)
    linarith only [r0,r1,r2,r3,b0]
  have paid := mul_nonneg (show 0 ≤ (N:ℝ)-(203447/675) by linarith only [pos]) above
  have h0 := link 1 0 rfl (1081479/11701376) (by rw [x1]; norm_num) (by rw [x0]; norm_num)
  have h1 := link 2 0 rfl (-29/32) (by rw [x2]; norm_num) (by rw [x0]; norm_num)
  have h2 := link 3 1 rfl (3/32) (by rw [x3]; norm_num) (by rw [x1]; norm_num)
  have h3 := link 3 2 rfl (-49/64) (by rw [x3]; norm_num) (by rw [x2]; norm_num)
  have h4 := link 4 2 rfl (-113/64) (by rw [x4]; norm_num) (by rw [x2]; norm_num)
  have h5 := link 5 3 rfl (6453/26122432) (by rw [x5]; norm_num) (by rw [x3]; norm_num)
  have h6 := link 6 4 rfl (-94323/65344) (by rw [x6]; norm_num) (by rw [x4]; norm_num)
  have h7 := link 7 4 rfl (-39/16) (by rw [x7]; norm_num) (by rw [x4]; norm_num)
  have h8 := link 8 5 rfl (48303/26036032) (by rw [x8]; norm_num) (by rw [x5]; norm_num)
  have h9 := link 8 6 rfl (-63/64) (by rw [x8]; norm_num) (by rw [x6]; norm_num)
  have h10 := link 9 6 rfl (-377/192) (by rw [x9]; norm_num) (by rw [x6]; norm_num)
  have h11 := link 9 7 rfl (-2) (by rw [x9]; norm_num) (by rw [x7]; norm_num)
  rw [sum_truss10,x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]
  linarith only [a0,b0,paid,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]

/-- A full-budget restart at a strict cut of an assembly of size
m at least 312 including a root and a spare must keep at least
m-11 of the old blocks. -/
lemma credit_limit (h:ℕ → ℝ)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (m s:ℕ) (large: 312 ≤ m) (q z:ℝ)
    (paid: q ≤ m*z) (cap: q ≤ (s:ℝ)+1/2)
    (strict: ∀ n:ℕ, s+2 ≤ n → n < m → (n-1:ℝ)*(z+(h m-h n)) < q) :
    m ≤ s+11 := by
  by_contra! ng
  let k := m-10
  have high: 302 ≤ k := by unfold k; omega
  have hi: (302:ℝ) ≤ k := by exact_mod_cast high
  have sz: (s:ℝ)+2 ≤ k := by exact_mod_cast (show s+2 ≤ k by unfold k; omega)
  have size: m = k+10 := by unfold k; omega
  have mv := grow k 10 (by omega) _ (fun S b o => truss10 S b o high)
  have cost := strict k (by omega) (by omega)
  rw [size,Nat.cast_add,Nat.cast_ofNat] at paid
  rw [size] at cost
  have rise: (717/64)/(k+10:ℝ) ≤ h (k+10)-h k := by linarith only [mv]
  have low: (k-1:ℝ)*(z+(717/64)/(k+10:ℝ)) < q :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add le_rfl rise) (by linarith only [hi])) cost
  have a := mul_lt_mul_of_pos_left low (show (0:ℝ) < k+10 by positivity)
  have b := mul_le_mul_of_nonneg_left paid (show (0:ℝ) ≤ k-1 by linarith only [hi])
  rw [mul_add,mul_add] at a
  field_simp at a
  linarith only [a,b,cap,sz,hi]

lemma terminal_debit (x w z:ℝ) (pw: 1 ≤ w)
    (arm: z ≤ w*(x+1/2)-1/2) :
    z-x-1/2 ≤ max z (-(w/2))+(if -1 < x ∧ x < -(1/2) then 1/2 else 0) := by
  split
  next h => linarith only [h.1,le_max_left z (-(w/2))]
  next h =>
    by_cases c: -(1/2) ≤ x
    · linarith only [c,le_max_left z (-(w/2))]
    have low: x ≤ -1 := le_of_not_gt (fun e => h ⟨e,lt_of_not_ge c⟩)
    linarith only [arm,le_max_right z (-(w/2)),mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr pw) (show x+1 ≤ 0 by linarith only [low])]

/-- At most one terminal can straddle the lower clipping point with
its centre strictly on the left. -/
lemma sum_debits (T: Finset (Fin N)) (x: Fin N → ℝ)
    (apart: ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |x i-x j|) :
    (∑ i ∈ T, if -1 < x i ∧ x i < -(1/2) then (1:ℝ)/2 else 0) ≤ 1/2 := by
  by_cases some: ∃ i ∈ T, -1 < x i ∧ x i < -(1/2)
  · obtain ⟨i,hi,lo,hi'⟩ := some
    rw [sum_eq_single_of_mem i hi,if_pos ⟨lo,hi'⟩]
    intro j hj ne
    rw [if_neg]
    rintro ⟨u,v⟩
    exact (apart j hj i hi ne).not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  push Not at some
  rw [sum_eq_zero (fun i hi => if_neg (fun h => (some i hi h.1).not_gt h.2))]
  norm_num

set_option maxHeartbeats 1700000 in
/-- Removing every terminal except the rightmost one. A is the sum
of the remaining n centres. The old row has r blocks. -/
lemma row_loss (L: Fin N → ℕ) (x: Fin N → ℝ) (u: Fin N)
    (f m: Fin N → Option (Fin N) → ℝ)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ j, f j (some i))
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (inc: ∀ i j, |m j (some i)-f j (some i)*x i| ≤ f j (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ j, (m j (some i)-f j (some i)*x i)) = 0)
    (sep: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (cap: ∀ i, m i none ≤ f i none/2)
    (bottom: L u=1) (right: ∀ i, L i=1 → i ≠ u → x i+1 ≤ x u) :
    let T := (univ.filter fun i => L i=1).erase u
    let r := (T.card:ℝ)+1
    let n := (∑ i, f i none) - T.card
    let A := (∑ i, if L i=0 then 0 else x i) - ∑ i ∈ T, x i
    A ≤ n/2 ∧ A-r/2 ≤ ∑ i, max (m i none) (-(f i none/2)) := by
  intro T r n A
  have act (i) (hi: i ∈ T) := (mem_filter.mp (mem_erase.mp hi).2).2
  have term (i) (hi: i ∈ T) := (terminal_limb L f m x i ct mass out inc eq (act i hi)).2.2
  have arm := (terminal_limb L f m x u ct mass out inc eq bottom).2.2.1
  have xr: x u ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < f u none by linarith only [arm])
    linarith only [cap u,(abs_le.mp (out u none)).2]
  have zm (i) (hi: i ∉ T) (ne: i ≠ u): f i none = 0 ∧ m i none = 0 := by
    have nf: f i none = 0 := by
      by_contra ng
      exact hi (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,((ct i none).2 ng).1⟩⟩)
    exact ⟨nf,by simpa [nf] using out i none⟩
  have total (b: Fin N → ℝ) (z: ∀ i, i ∉ T → i ≠ u → b i=0) :
      ∑ i, b i = b u+∑ i ∈ T, b i := by
    rw [← sum_subset (subset_univ (insert u T)) (fun i _ h => z i
      (fun hi => h (mem_insert_of_mem hi)) (fun e => h (mem_insert.mpr (Or.inl e))))]
    exact sum_insert (notMem_erase _ _)
  have fsum := total (fun i => f i none) (fun i hi ne => (zm i hi ne).1)
  have msum := total (fun i => m i none) (fun i hi ne => (zm i hi ne).2)
  have paid := total (fun i => max (m i none) (-(f i none/2)))
    (fun i hi ne => by simp [(zm i hi ne).1,(zm i hi ne).2])
  have e: A=m u none+∑ i ∈ T, (m i none-x i) := by
    unfold A
    rw [← moments_total L x f m mass eq,msum,sum_sub_distrib,add_sub_assoc]
  constructor
  · have le: ∑ i ∈ T, (m i none-x i) ≤ ∑ i ∈ T, (f i none*(1/2)-1/2) := by
      refine sum_le_sum fun i hi => ?_
      have low := right i (act i hi) (mem_erase.mp hi).1
      linarith only [(term i hi).2,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (term i hi).1)
        (show x i ≤ 0 by linarith only [low,xr])]
    rw [sum_sub_distrib (f := fun i => f i none*(1/2)) (g := fun _ => 1/2),← sum_mul,sum_const,nsmul_eq_mul] at le
    unfold n
    linarith only [cap u,e,le,fsum]
  have le := sum_le_sum (s := T) (fun i hi =>
    terminal_debit (x i) (f i none) (m i none) (term i hi).1 (term i hi).2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_add_distrib] at le
  have one := sum_debits T x
    (fun i hi j hj ne => sep i j ne (by rw [act i hi]; decide) ((act i hi).trans (act j hj).symm))
  unfold r
  linarith only [e,le,one,paid,le_max_left (m u none) (-(f u none/2))]

lemma after_ten (m k g r:ℝ) (high: 382 ≤ m) (large: 10 ≤ k)
    (first: (k-10-3/2)/(m-10-1) ≤ g) (last: (717/64)/m ≤ r) :
    k-1+1/25 ≤ (m-1)*(g+r) := by
  have pos: 0 < m := by linarith
  have dn: 0 < m-10-1 := by linarith
  have fee: k-10-3/2 ≤ (m-10-1)*g := (div_le_iff₀' dn).mp first
  have rate: 11 ≤ (m-1)*r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left last (by linarith))
    field_simp
    linarith only [high]
  have low: -(1/24) ≤ 10*g := by
    apply le_of_mul_le_mul_left _ dn
    linarith only [fee,large,high]
  linarith only [fee,rate,low]

set_option maxHeartbeats 2300000 in
/-- Uniform extension within one block of unit moment per label,
including small initial sizes, as soon as the final size reaches 382
and at least five labels are available. -/
lemma long_boost (h:ℕ → ℝ)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (n k:ℕ) (hn: 0 < n) (hk: 5 ≤ k) (hm: 382 ≤ n+k) :
    (k:ℝ)-1+1/25 ≤ ((n:ℝ)+k-1)*(h (n+k)-h n) := by
  have high: (382:ℝ) ≤ (n:ℝ)+k := by exact_mod_cast hm
  by_cases many: 10 ≤ k
  · let t := n+k-10
    have big: 302 ≤ t := by unfold t; omega
    have st: t+10=n+k := by unfold t; omega
    have den: (t:ℝ)=(n:ℝ)+k-10 := by
      unfold t
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_ofNat]
    have left := shelf_all h grow n t hn (by omega) (Or.inr (by omega))
    have right := grow t 10 (by omega) _ (fun S b o => truss10 S b o big)
    rw [st,den,show (n:ℝ)+k-10+10=n+k by ring] at right
    rw [den] at left
    rw [show h (n+k)-h n=(h t-h n)+(h (n+k)-h t) by ring]
    apply after_ten _ _ _ _ high (by exact_mod_cast many)
    · rw [show (k:ℝ)-10-3/2=(n:ℝ)+k-10-n-3/2 by ring]
      linarith only [left]
    linarith only [right]
  have pos: 0 < (n:ℝ) := by exact_mod_cast hn
  have fee (H:ℝ) (gain: h n+H/((n:ℝ)+k) ≤ h (n+k))
      (s: ((k:ℝ)-1+1/25)*(n+k) ≤ (n+k-1)*H) :
      (k:ℝ)-1+1/25 ≤ ((n:ℝ)+k-1)*(h (n+k)-h n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr gain) (by linarith))
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr s
  have options: k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl <;> push_cast at high fee ⊢
  · exact fee _ (grow n 5 hn _ (fun S b o => truss5 S b o (by omega))) (by linarith)
  · have a := grow n 5 hn _ (fun S b o => truss5 S b o (by omega))
    have b := grow (n+5) 1 (by omega) _ deeper
    push_cast at b
    rw [show (1:ℝ)+(n+5)=n+6 by ring] at b
    have low: (109/24)/((n:ℝ)+5)+(1/2)/(n+6) ≤ h (n+6)-h n := by linarith only [a,b]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by linarith))
    rw [show (n:ℝ)+6-1=n+5 by ring,mul_add,mul_div_cancel₀ _ (by positivity: (n:ℝ)+5 ≠ 0)]
    field_simp
    linarith only [high]
  · exact fee _ (grow n 7 hn _ (fun S b o => truss7 S b o (by omega))) (by linarith)
  · exact fee _ (grow n 8 hn _ (fun S b o => truss8 S b o (by omega))) (by linarith)
  have a := grow n 8 hn _ (fun S b o => truss8 S b o (by omega))
  have b := grow (n+8) 1 (by omega) _ deeper
  push_cast at b
  have up: (74/9)/((n:ℝ)+9) ≤ (74/9)/(n+8) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  apply fee (74/9+1/2)
  · rw [add_div,show (n:ℝ)+9=1+(n+8) by ring]
    linarith only [a,b,up,show (74/9:ℝ)/(n+9)=(74/9)/(1+(n+8)) by ring]
  linarith

/-- Combine the two bounds from row_loss with a uniform extension.
For n-1 upper blocks this permits an extra first moment of
n/(25*(n+r)) even with the target centre held fixed. -/
lemma wide (h:ℕ → ℝ)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (n r:ℕ) (hn: 0 < n) (hr: 4 ≤ r) (large: 382 ≤ n+r+1)
    (A X P:ℝ) (low: A ≤ n/2) (debit: A-r/2 ≤ P)
    (pay: P ≤ ((n:ℝ)+r)*(X-h (n+r+1))) :
    A+n/(25*((n:ℝ)+r)) ≤ n*(X-h n) := by
  have high := long_boost h grow n (r+1) hn (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_one,← Nat.add_assoc,← add_assoc,add_sub_cancel_right,
    add_sub_cancel_right] at high
  have nn: (0:ℝ) < n := by exact_mod_cast hn
  have den: (0:ℝ) < (n:ℝ)+r := by positivity
  apply le_of_mul_le_mul_left _ den
  rw [mul_add,show ((n:ℝ)+r)*(n/(25*((n:ℝ)+r)))=(n:ℝ)/25 by field_simp]
  linarith only [mul_le_mul_of_nonneg_left high nn.le,
    mul_le_mul_of_nonneg_left (debit.trans pay) nn.le,
    mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) r)]

set_option maxHeartbeats 1800000 in
/-- Put a prescribed row of supports on selected inactive labels.
This is before imposing the one-sided or two-sided price test. -/
lemma under (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x a: Fin N → ℝ) (F M: Fin N → Fin N → ℝ) (S: Finset (Fin N))
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (free: ∀ i ∈ S, L i = 0)
    (dist: ∀ i j, i ∈ S → j ∈ S → i ≠ j → 1 ≤ |a i-a j|)
    (sumF: ∀ i, ∑ j, F i j = f i none) (sumM: ∀ i, ∑ j, M i j = m i none)
    (hit: ∀ i j, 0 ≤ F i j ∧ (F i j ≠ 0 → j ∈ S) ∧
        |F i j*x i-M i j| ≤ F i j/2 ∧ |F i j*a j-M i j| ≤ F i j/2) :
    let K := fun i => if L i = 0 then if i ∈ S then 1 else 0 else L i+1
    ∃ (g n: Fin N → Option (Fin N) → ℝ) (y: Fin N → ℝ),
      (∀ i, L i ≠ 0 → y i = x i) ∧
      (∀ i, g i none = if i ∈ S then 1+∑ k, F k i else 0) ∧
      (∀ i, n i none = if i ∈ S then a i+∑ k, M k i else 0) ∧
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        K i = supportLayer K j + 1 ∧ (j = none ∨ 0 < supportLayer K j))) ∧
      (∀ i, ∑ j, g i j = (if K i = 0 then 0 else 1) + ∑ k, g k (some i)) ∧
      (∀ i j, |g i j*y i - n i j| ≤ g i j/2) ∧
      (∀ i k, |n k (some i) - g k (some i)*y i| ≤ g k (some i)/2) ∧
      (∀ i, (∑ j, (g i j*y i-n i j)) + (∑ k, (n k (some i) - g k (some i)*y i)) = 0) ∧
      (∀ i j, i ≠ j → 0 < K i → K i = K j → 1 ≤ |y i-y j|) := by
  intro K
  let c := fun i => if L i = 0 then a i else x i
  let g := fun i j => F i j+f i (some j)
  let r := fun i j => M i j+m i (some j)
  let G := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (if i ∈ S then 1+∑ k, F k i else 0) (g i)
  let R := fun (i: Fin N) (j: Option (Fin N)) =>
    j.elim (if i ∈ S then a i+∑ k, M k i else 0) (r i)
  have fz (j: Fin N) (lj: L j = 0) (i: Fin N): f i (some j) = 0 := by
    by_contra ng
    have := ((contact i (some j)).2 ng).2
    simp [supportLayer,lj] at this
  have mz (j: Fin N) (lj: L j = 0) (i: Fin N): m i (some j) = 0 := by
    simpa [fz j lj] using out i (some j)
  have Fz (j: Fin N) (lj: L j ≠ 0) (i: Fin N): F i j = 0 := by
    by_contra ng
    exact lj (free _ ((hit i j).2.1 ng))
  have Mz (j: Fin N) (lj: L j ≠ 0) (i: Fin N): M i j = 0 := by
    simpa [Fz j lj] using (hit i j).2.2.1
  have src (i j: Fin N) (nz: F i j ≠ 0): L i = 1 := by
    have h := single_le_sum (f := F i) (fun k _ => (hit i k).1) (mem_univ j)
    rw [sumF] at h
    have pos := (lt_of_le_of_ne (hit i j).1 (Ne.symm nz)).trans_le h
    exact ((contact i none).2 pos.ne').1
  have positive (i j: Fin N) (ng: g i j ≠ 0): L i = L j+1 := by
    by_cases h: L j = 0
    · have a: F i j ≠ 0 := by simpa [g,fz j h] using ng
      rw [src i j a,h]
    have a: f i (some j) ≠ 0 := by simpa [g,Fz j h] using ng
    exact ((contact i _).2 a).1
  have ff (i: Fin N): ∑ j, g i j = ∑ j, f i j := by
    simp only [g,sum_add_distrib,sumF,Fintype.sum_option]
  have mm (i: Fin N): ∑ j, r i j = ∑ j, m i j := by
    simp only [r,sum_add_distrib,sumM,Fintype.sum_option]
  have balance (i: Fin N) :
      ∑ j, m i j = (if L i = 0 then 0 else x i) + ∑ k, m k (some i) := by
    have e := eq i
    simp only [sum_sub_distrib,← sum_mul,mass] at e
    by_cases h: L i = 0
    · simp only [if_pos h] at e ⊢
      linarith only [e]
    simp only [if_neg h] at e ⊢
    linarith only [e]

  have far (i j) (hj: j ∉ S): F i j = 0 := by
    by_contra ng
    exact hj ((hit i j).2.1 ng)
  have miss (i j) (hj: j ∉ S): M i j = 0 := by simpa [far _ _ hj] using (hit i j).2.2.1
  have keep (i) (hi: L i ≠ 0): i ∉ S := fun h => hi (free _ h)
  have nzl (i j: Fin N) (ng: g i j ≠ 0): 0 < K j ∧ K i = K j+1 := by
    have lj := positive _ _ ng
    by_cases hj: L j = 0
    · have h: F i j ≠ 0 := by simpa [g,fz j hj] using ng
      have hh := (hit i j).2.1 h
      simp [K,hj,hh,lj]
    simp [K,hj,lj]
  have ma (i): ∑ j, G i j = (if K i = 0 then 0 else 1) + ∑ j, G j (some i) := by
    simp only [Fintype.sum_option,G,Option.elim_none,Option.elim_some,ff,mass]
    by_cases h: L i = 0
    · by_cases s: i ∈ S
      · simp [K,g,h,s,fz i h]
      simp [K,g,h,s,fz i h,far _ _ s]
    simp [K,g,h,Fz i h,keep i h]
  have mo (i): ∑ j, R i j = (if K i = 0 then 0 else c i) + ∑ j, R j (some i) := by
    simp only [Fintype.sum_option,R,Option.elim_none,Option.elim_some,mm,balance]
    by_cases h: L i = 0
    · by_cases s: i ∈ S
      · simp [K,r,c,h,s,mz i h]
      simp [K,r,c,h,s,mz i h,miss _ _ s]
    simp [K,r,c,h,Mz i h,keep i h]
  refine ⟨G,R,c,fun i hi => if_neg hi,fun i => rfl,fun i => rfl,?_,ma,?_,?_,?_,?_⟩
  · intro i j
    cases j with
    | none =>
      dsimp only [G,Option.elim_none,supportLayer]
      by_cases h: i ∈ S
      · simp [K,free i h,h]
        exact add_nonneg zero_le_one (sum_nonneg fun k _ => (hit k i).1)
      simp [h]
    | some j =>
      refine ⟨add_nonneg (hit i j).1 (contact i (some j)).1,fun nz => ?_⟩
      exact ⟨(nzl i j nz).2,Or.inr (nzl i j nz).1⟩
  · intro i j
    cases j with
    | none =>
      by_cases h: i ∈ S
      · simp only [G,R,c,Option.elim_none,if_pos h,free i h,ite_true]
        have e := aggregate (fun k => F k i) (fun k => M k i) (a i) (fun k => (hit k i).2.2.2)
        rw [show (1+∑ k, F k i)*a i-(a i+∑ k, M k i) =
          (∑ k, F k i)*a i-∑ k, M k i by ring]
        linarith only [e]
      simp [G,R,h]
    | some j =>
      change |g i j*c i-r i j| ≤ g i j/2
      have arm: |g i j*x i-r i j| ≤ g i j/2 := by
        by_cases h: L j = 0
        · simpa [g,r,fz j h,mz j h] using (hit i j).2.2.1
        simpa [g,r,Fz j h,Mz j h] using out i (some j)
      by_cases h: L i = 0
      · have zer: g i j = 0 := by
          by_contra nz
          have := positive i j nz
          omega
        simpa [zer] using arm
      simpa [c,h] using arm
  · intro j i
    rw [abs_sub_comm]
    change |g i j*c j-r i j| ≤ g i j/2
    by_cases h: L j = 0
    · simpa [g,r,c,h,fz j h,mz j h] using (hit i j).2.2.2
    rw [abs_sub_comm]
    simpa [g,r,c,h,Fz j h,Mz j h] using inc j i

  · intro i
    simp only [sum_sub_distrib,← sum_mul,ma,mo]
    by_cases e: K i = 0
    · simp [e]
    simp only [if_neg e]
    ring
  intro i j ne pos eql
  by_cases hi: L i = 0
  · have si: i ∈ S := by by_contra ng; simp [K,hi,ng] at pos
    have hj: L j = 0 := by
      by_contra h
      simp [K,hi,si,h] at eql
    have sj: j ∈ S := by by_contra ng; simp [K,hi,si,hj,ng] at eql
    simpa [c,hi,hj] using dist i j si sj ne
  have hj: L j ≠ 0 := by
    intro h
    simp only [K,if_pos h,if_neg hi] at eql
    split at eql <;> omega
  have q: L i = L j := by simpa [K,hi,hj] using eql
  simpa [c,hi,hj] using apart i j ne (Nat.pos_of_ne_zero hi) q

/-- Split across two upper faces meeting at a. The inequalities only
use the excess in either direction and the mass assigned to each
face. No choice of contact point remains. -/
lemma cantilever (w m x a t:ℝ)
    (arm: |w*x-m| ≤ w/2)
    (nn: 0 ≤ t) (le: t ≤ w)
    (r: max (m-w*a) 0 ≤ t*min 1 (x+1/2-a))
    (l: max (w*a-m) 0 ≤ (w-t)*min 1 (a+1/2-x)) :
    let p := t*a+max (m-w*a) 0
    |t*x-p| ≤ t/2 ∧ |t*(a+1/2)-p| ≤ t/2 ∧
    |(w-t)*x-(m-p)| ≤ (w-t)/2 ∧ |(w-t)*(a-1/2)-(m-p)| ≤ (w-t)/2 := by
  intro p
  have rest: m-p = (w-t)*a-max (w*a-m) 0 := by
    unfold p
    rcases le_total m (w*a) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  have cap := r.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) nn)
  have hi := r.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) nn)
  have n := sub_nonneg.mpr le
  have low := l.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) n)
  have bot := l.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) n)
  have sr := le_max_right (m-w*a) 0
  have sl := le_max_right (w*a-m) 0
  have ra: t*(x-1/2-a) ≤ max (m-w*a) 0 := by
    rcases le_total (x-1/2-a) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos nn h).trans sr
    apply (mul_le_mul_of_nonneg_right le h).trans
    linarith only [(abs_le.mp arm).2,le_max_left (m-w*a) 0]
  have la: (w-t)*(a-1/2-x) ≤ max (w*a-m) 0 := by
    rcases le_total (a-1/2-x) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos n h).trans sl
    apply (mul_le_mul_of_nonneg_right (sub_le_self w nn) h).trans
    linarith only [(abs_le.mp arm).1,le_max_left (w*a-m) 0]
  rw [rest]
  dsimp only [p]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  all_goals linarith only [cap,hi,low,bot,ra,la,sr,sl]

/-- Every load obtainable with these two supports satisfies the same
two inequalities. The moments at optimum may always be exchanged for
the canonical split in cantilever, keeping the force magnitudes. -/
lemma cantilever_bounds (w m x a t p:ℝ)
    (nn: 0 ≤ t) (le: t ≤ w)
    (r: |t*x-p| ≤ t/2) (rr: |t*(a+1/2)-p| ≤ t/2)
    (l: |(w-t)*x-(m-p)| ≤ (w-t)/2)
    (ll: |(w-t)*(a-1/2)-(m-p)| ≤ (w-t)/2) :
    max (m-w*a) 0 ≤ t*min 1 (x+1/2-a) ∧
    max (w*a-m) 0 ≤ (w-t)*min 1 (a+1/2-x) := by
  rw [mul_min_of_nonneg _ _ nn,mul_min_of_nonneg _ _ (sub_nonneg.mpr le)]
  rw [abs_le] at r rr l ll
  constructor <;> apply le_min <;> apply max_le <;> linarith only [r,rr,l,ll,nn,le]

set_option maxHeartbeats 1700000 in
/-- Each upper terminal can send any admissible mass t to the right
support. Only the sum of those masses enters either bottom pressure.
The two first moments about the seam are independent of that sum. -/
lemma tuned (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x t: Fin N → ℝ) (r s: Fin N) (a:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (lr: L r = 0) (ls: L s = 0) (rs: r ≠ s)
    (ok: ∀ i, 0 ≤ t i ∧ t i ≤ f i none ∧
      max (m i none-f i none*a) 0 ≤ t i*min 1 (x i+1/2-a) ∧
      max (f i none*a-m i none) 0 ≤ (f i none-t i)*min 1 (a+1/2-x i)) :
    let S: Finset _ := {r,s}
    let K := fun i => if L i = 0 then if i ∈ S then 1 else 0 else L i+1
    let u := 1+∑ i, t i
    let v := 1+∑ i, (f i none-t i)
    let A := 1/2+∑ i, max (m i none-f i none*a) 0
    let B := 1/2+∑ i, max (f i none*a-m i none) 0
    ∃ (g n: Fin N → Option (Fin N) → ℝ) (y: Fin N → ℝ),
      (∀ i, L i ≠ 0 → y i = x i) ∧
      g r none = u ∧ n r none = u*a+A ∧ g s none = v ∧ n s none = v*a-B ∧
      (∀ i, i ∉ S → g i none = 0 ∧ n i none = 0) ∧
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        K i = supportLayer K j + 1 ∧ (j = none ∨ 0 < supportLayer K j))) ∧
      (∀ i, ∑ j, g i j = (if K i = 0 then 0 else 1) + ∑ k, g k (some i)) ∧
      (∀ i j, |g i j*y i - n i j| ≤ g i j/2) ∧
      (∀ i k, |n k (some i) - g k (some i)*y i| ≤ g k (some i)/2) ∧
      (∀ i, (∑ j, (g i j*y i-n i j)) + (∑ k, (n k (some i) - g k (some i)*y i)) = 0) ∧
      (∀ i j, i ≠ j → 0 < K i → K i = K j → 1 ≤ |y i-y j|) := by
  intro S K u v A B
  let W := fun i => f i none
  let p := fun i => t i*a+max (m i none-W i*a) 0
  let F := fun i j => (if j=r then t i else 0) + (if j=s then W i-t i else 0)
  let M := fun i j => (if j=r then p i else 0) + (if j=s then m i none-p i else 0)
  let z := fun j => if j=r then a+1/2 else a-1/2
  have sm (i): ∑ j, F i j = f i none := by simp [F,W,sum_add_distrib]
  have tm (i): ∑ j, M i j = m i none := by simp [M,sum_add_distrib]
  have rem (i): m i none-p i = (W i-t i)*a-max (W i*a-m i none) 0 := by
    unfold p
    rcases le_total (m i none) (W i*a) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  have fr (i): F i r=t i ∧ M i r=p i := by simp [F,M,rs]
  have fs (i): F i s=W i-t i ∧ M i s=m i none-p i := by simp [F,M,rs.symm]
  have free: ∀ i ∈ S, L i=0 := by simpa [S] using And.intro lr ls
  have dist: ∀ i j, i ∈ S → j ∈ S → i ≠ j → 1 ≤ |z i-z j| := by
    intro i j hi hj ne
    simp [S] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> try contradiction
    all_goals
      simp only [z,ite_true,if_neg rs.symm,le_abs]
      first | left; linarith | right; linarith
  have hit (i j): 0 ≤ F i j ∧ (F i j ≠ 0 → j ∈ S) ∧
        |F i j*x i-M i j| ≤ F i j/2 ∧ |F i j*z j-M i j| ≤ F i j/2 := by
    obtain ⟨hl,hu,rp,lp⟩ := ok i
    obtain ⟨one,two,three,four⟩ := cantilever _ _ _ a _ (out i none) hl hu rp lp
    by_cases h: j=r
    · subst j
      rw [(fr i).1,(fr i).2,show z r = a+1/2 from if_pos rfl]
      exact ⟨hl,fun _ => by simp [S],one,two⟩
    by_cases e: j=s
    · subst j
      rw [(fs i).1,(fs i).2,show z s = a-1/2 from if_neg rs.symm]
      exact ⟨sub_nonneg.mpr hu,fun _ => by simp [S],three,four⟩
    simp [F,M,h,e]
  obtain ⟨g,n,y,old,fn,mn,stuff⟩ :=
    under L f m x z F M S contact mass out inc eq apart free dist sm tm hit
  have mr: r ∈ S := by simp [S]
  have ms: s ∈ S := by simp [S]
  refine ⟨g,n,y,old,?_,?_,?_,?_,?_,stuff⟩
  · simp only [fn,if_pos mr,fun i => (fr i).1,u]
  · simp only [mn,if_pos mr,fun i => (fr i).2,z,ite_true,p,W,sum_add_distrib,← sum_mul,u,A]
    ring
  · simp only [fn,if_pos ms,fun i => (fs i).1,v,W]
  · simp only [mn,if_pos ms,fun i => (fs i).2,rem,z,if_neg rs.symm,sum_sub_distrib,
      ← sum_mul,W,v,B]
    ring
  intro i hi
  simp [fn,mn,hi]

set_option maxHeartbeats 1300000 in
/-- Increase the active count to k by adding isolated terminals. -/
lemma recount
    (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (u: Fin N) (k:ℕ) (b d:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (live: 0 < L u)
    (small: (univ.filter fun i => 0 < L i).card ≤ k) (big: k ≤ N)
    (top: ∀ i, m i none ≤ f i none*(b+1))
    (p: (1+(k:ℝ))*(x u-d-b) ≥ 1/2+(∑ i, max (m i none-f i none*b) 0)) :
    ∃ (K: Fin N → ℕ) (R: Fin N → Fin N → Prop) (g: Fin N → Option (Fin N) → ℝ),
      N - (univ.filter fun i => K i = 0).card = k ∧ 0 < K u ∧ K u = L u ∧
      (∀ i j, i ≠ j → 0 < K i → K i = K j → R i j ∨ R j i) ∧
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        K i = supportLayer K j + 1 ∧ (j = none ∨ 0 < supportLayer K j))) ∧
      (∀ i, ∑ j, g i j = (if K i = 0 then 0 else 1) + ∑ k, g k (some i)) ∧
      ∀ (a: Fin N → Option (Fin N) → ℝ) (l: Fin N → ℝ) (s: Fin N → Fin N → ℝ) (t:ℝ),
        (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
        (∀ i, (∑ j, g i j * a i j) - (∑ k, g k (some i) * a k (some i)) +
          (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
        t*d ≤ (∑ i, ((∑ j, g i j * |a i j-l i|/2) +
          (∑ k, g k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
            ∑ i, g i none * |a i none-t/(1+∑ j, g j none)|/2 := by
  let S := univ.filter fun i => 0 < L i
  have act (i): i ∈ S ↔ 0 < L i := by simp [S]
  have cut (i) (hi: i ∈ S): 1 ≤ L i := (act i).mp hi
  have closed (i j) (hj: 1 ≤ L j) (ne: f i (some j) ≠ 0): i ∈ S ↔ j ∈ S := by
    have e: L i = L j+1 := ((contact i (some j)).2 ne).1
    rw [act,act]
    omega
  have sum (i) (hi: L i = 1): ∑ j, f i j = f i none ∧ ∑ j, m i j = m i none := by
    have z (j): f i (some j) = 0 := by
      by_contra ng
      obtain ⟨le,lo⟩ := (contact i (some j)).2 ng
      simp only [supportLayer] at le lo
      have := lo.resolve_left (by simp)
      omega
    have t (j): m i (some j) = 0 := by simpa [z] using out i (some j)
    simp [Fintype.sum_option,z,t]
  have box (i) (_: i ∈ S) (hi: L i = 1) :
      ∑ j, m i j ≤ (∑ j, f i j)*(b+1) := by
    rw [(sum i hi).1,(sum i hi).2]
    exact top i
  have pay: (1+(k:ℝ))*(x u-d-b) ≥ 1/2+
      (∑ i ∈ S, if L i = 1 then max ((∑ j, m i j)-(∑ j, f i j)*b) 0 else 0) := by
    refine le_trans (add_le_add le_rfl ?_) p
    rw [show S = univ.filter fun i => 0 < L i from rfl,sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases h: L i = 1
    · simp [h,(sum i h).1,(sum i h).2]
    simp [h]
  obtain ⟨K,R,g,num,pos,lev,rest⟩ :=
    remount L f m x 1 S b u k d contact mass out inc eq apart (by decide)
      cut closed ((act _).mpr live) small big box pay
  exact ⟨K,R,g,num,pos,by omega,rest⟩

set_option maxHeartbeats 1600000 in
/-- If a two-support restart is affordable, it gives a one-sided
upper assembly of the chosen size with the target one row higher. -/
lemma paired
    (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x t: Fin N → ℝ) (u: Fin N) (k:ℕ) (a b d:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (live: 0 < L u)
    (small: (univ.filter fun i => 0 < L i).card + 2 ≤ k) (big: k ≤ N)
    (ok: ∀ i, 0 ≤ t i ∧ t i ≤ f i none ∧
      max (m i none-f i none*a) 0 ≤ t i*min 1 (x i+1/2-a) ∧
      max (f i none*a-m i none) 0 ≤ (f i none-t i)*min 1 (a+1/2-x i)) :
    let U := 1+∑ i, t i
    let V := 1+∑ i, (f i none-t i)
    let A := U*(a-b)+1/2+∑ i, max (m i none-f i none*a) 0
    let B := V*(a-b)-1/2-∑ i, max (f i none*a-m i none) 0
    A ≤ U → B ≤ V →
    (1+(k:ℝ))*(x u-d-b) ≥ 1/2+max A 0+max B 0 →
    ∃ (K: Fin N → ℕ) (R: Fin N → Fin N → Prop) (g: Fin N → Option (Fin N) → ℝ),
      N - (univ.filter fun i => K i = 0).card = k ∧ 0 < K u ∧ K u = L u+1 ∧
      (∀ i j, i ≠ j → 0 < K i → K i = K j → R i j ∨ R j i) ∧
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        K i = supportLayer K j + 1 ∧ (j = none ∨ 0 < supportLayer K j))) ∧
      (∀ i, ∑ j, g i j = (if K i = 0 then 0 else 1) + ∑ k, g k (some i)) ∧
      ∀ (a: Fin N → Option (Fin N) → ℝ) (l: Fin N → ℝ) (s: Fin N → Fin N → ℝ) (t:ℝ),
        (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
        (∀ i, (∑ j, g i j * a i j) - (∑ k, g k (some i) * a k (some i)) +
          (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
        t*d ≤ (∑ i, ((∑ j, g i j * |a i j-l i|/2) +
          (∑ k, g k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
            ∑ i, g i none * |a i none-t/(1+∑ j, g j none)|/2 := by
  intro U V A B ar bl cost
  let T := univ.filter fun i => 0 < L i
  have two: 1 < (Tᶜ: Finset _).card := by
    change T.card+2 ≤ k at small
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨r,rr,s,ss,rs⟩ := one_lt_card.mp two
  have lr: L r = 0 := by simpa [T] using rr
  have ls: L s = 0 := by simpa [T] using ss
  let S: Finset _ := {r,s}
  let H := fun i => if L i = 0 then if i ∈ S then 1 else 0 else L i+1
  obtain ⟨g,n,y,old,fr,mr,fs,ms,far,ct,ma,no,ni,ne,sep⟩ :=
    tuned L f m x t r s a contact mass out inc eq apart lr ls rs ok
  have hu: H u = L u+1 := if_neg live.ne'
  have spare: (univ.filter fun i => 0 < H i).card ≤ k := by
    have h: (univ.filter fun i => 0 < H i) = T ∪ S := by
      ext i
      by_cases l: L i = 0
      · by_cases s: i ∈ S <;> simp [H,T,l,s]
      simp [H,T,l,Nat.pos_of_ne_zero l]
    have w: S.card = 2 := by simp [S,rs]
    rw [h]
    exact (card_union_le _ _).trans (w.symm ▸ (show T.card+2 ≤ k from small))
  have er: n r none-g r none*b = A := by rw [fr,mr]; unfold A U; ring
  have es: n s none-g s none*b = B := by rw [fs,ms]; unfold B V; ring
  have cap (i): n i none ≤ g i none*(b+1) := by
    by_cases h: i ∈ S
    · simp [S] at h
      rcases h with e|e
      · subst i
        change g r none = U at fr
        linarith only [er,fr,ar]
      subst i
      change g s none = V at fs
      linarith only [es,fs,bl]
    simp [(far i h).1,(far i h).2]
  have pay: (1+(k:ℝ))*(y u-d-b) ≥ 1/2+(∑ i, max (n i none-g i none*b) 0) := by
    rw [old u live.ne']
    have sums: (∑ i, max (n i none-g i none*b) 0) = max A 0+max B 0 := by
      rw [← sum_subset (subset_univ S) (fun i _ h => by simp [(far i h).1,(far i h).2])]
      simp [S,rs,er,es]
    rw [sums,← add_assoc]
    exact cost
  obtain ⟨K,R,G,num,pos,lev,rest⟩ :=
    recount H g n y u k b d ct ma no ni ne sep (by omega) spare big cap pay
  exact ⟨K,R,G,num,pos,lev.trans hu,rest⟩

set_option maxHeartbeats 1600000 in
/-- The surplus over the one-support price depends on only two
first moments and the total transfer. The two terms in the minimum
come from the left resultant being outside or inside the price window. -/
lemma surplus
    (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x t: Fin N → ℝ) (u: Fin N) (k:ℕ) (a d:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (live: 0 < L u)
    (small: (univ.filter fun i => 0 < L i).card + 2 ≤ k) (big: k ≤ N)
    (ok: ∀ i, 0 ≤ t i ∧ t i ≤ f i none ∧
      max (m i none-f i none*a) 0 ≤ t i*min 1 (x i+1/2-a) ∧
      max (f i none*a-m i none) 0 ≤ (f i none-t i)*min 1 (a+1/2-x i)) :
    let U := 1+∑ i, t i
    let V := 1+∑ i, (f i none-t i)
    let A := 1/2+∑ i, max (m i none-f i none*a) 0
    let B := 1/2+∑ i, max (f i none*a-m i none) 0
    let M := 1+(k:ℝ)
    let c := 1-A/U
    M*(a+d-x u)+A+1/2 ≤ min ((M-U)*c) ((M-U-V)*c+B) →
    ∃ (K: Fin N → ℕ) (R: Fin N → Fin N → Prop) (g: Fin N → Option (Fin N) → ℝ),
      N - (univ.filter fun i => K i = 0).card = k ∧ 0 < K u ∧ K u = L u+1 ∧
      (∀ i j, i ≠ j → 0 < K i → K i = K j → R i j ∨ R j i) ∧
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        K i = supportLayer K j + 1 ∧ (j = none ∨ 0 < supportLayer K j))) ∧
      (∀ i, ∑ j, g i j = (if K i = 0 then 0 else 1) + ∑ k, g k (some i)) ∧
      ∀ (a: Fin N → Option (Fin N) → ℝ) (l: Fin N → ℝ) (s: Fin N → Fin N → ℝ) (t:ℝ),
        (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
        (∀ i, (∑ j, g i j * a i j) - (∑ k, g k (some i) * a k (some i)) +
          (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
        t*d ≤ (∑ i, ((∑ j, g i j * |a i j-l i|/2) +
          (∑ k, g k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
            ∑ i, g i none * |a i none-t/(1+∑ j, g j none)|/2 := by
  intro U V A B M c imp
  have up: 0 < U := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun i _ => (ok i).1)
  have vn: 0 ≤ V := add_nonneg zero_le_one
    (sum_nonneg fun i _ => sub_nonneg.mpr (ok i).2.1)
  have ap: 0 ≤ A := add_nonneg (by norm_num)
    (sum_nonneg fun i _ => le_max_right _ _)
  have bp: 0 ≤ B := add_nonneg (by norm_num)
    (sum_nonneg fun i _ => le_max_right _ _)
  have uc: U*c = U-A := by
    unfold c
    rw [mul_sub,mul_one,mul_div_cancel₀ _ up.ne']
  have vc: V*c ≤ V :=
    le_trans (mul_le_mul_of_nonneg_left (sub_le_self 1 (div_nonneg ap up.le)) vn) (mul_one _).le
  have r: U*(a-(a-c))+1/2+(∑ i, max (m i none-f i none*a) 0) = U := by
    unfold A at uc
    linarith only [uc]
  have l: V*(a-(a-c))-1/2-(∑ i, max (f i none*a-m i none) 0) = V*c-B := by
    unfold B
    ring
  apply paired L f m x t u k a (a-c) d contact mass out inc eq apart live small big ok
  · exact r.le
  · rw [l]
    exact (sub_le_self _ bp).trans vc
  rw [l,r,max_eq_left up.le]
  rcases le_total (V*c-B) 0 with lf|rt
  · rw [max_eq_right lf]
    unfold M at imp
    linarith only [(le_min_iff.mp imp).1,uc]
  rw [max_eq_left rt]
  unfold M at imp
  linarith only [(le_min_iff.mp imp).2,uc]

set_option maxHeartbeats 1300000 in
/-- Replace the supports by a new pair under any closed cut.
Each reaction varies independently over a linear interval and the
threshold depends only on the sum of those transfers. -/
lemma refoot
    (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (r:ℕ) (S: Finset (Fin N)) (a:ℝ) (t: Fin N → ℝ)
    (u: Fin N) (k:ℕ) (d:ℝ)
    (contact: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i))
    (out: ∀ i j, |f i j*x i - m i j| ≤ f i j/2)
    (inc: ∀ i k, |m k (some i) - f k (some i)*x i| ≤ f k (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ k, (m k (some i) - f k (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (hr: 0 < r) (cut: ∀ i ∈ S, r ≤ L i)
    (closed: ∀ i j, r ≤ L j → f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S))
    (live: u ∈ S) (small: S.card+2 ≤ k) (big: k ≤ N) :
    let w := fun i => if i ∈ S ∧ L i = r then ∑ j, f i j else 0
    let z := fun i => if i ∈ S ∧ L i = r then ∑ j, m i j else 0
    (∀ i, 0 ≤ t i ∧ t i ≤ w i ∧
      max (z i-w i*a) 0 ≤ t i*min 1 (x i+1/2-a) ∧
      max (w i*a-z i) 0 ≤ (w i-t i)*min 1 (a+1/2-x i)) →
    let U := 1+∑ i, t i
    let V := 1+∑ i, (w i-t i)
    let A := 1/2+∑ i, max (z i-w i*a) 0
    let B := 1/2+∑ i, max (w i*a-z i) 0
    let M := 1+(k:ℝ)
    let c := 1-A/U
    M*(a+d-x u)+A+1/2 ≤ min ((M-U)*c) ((M-U-V)*c+B) →
    ∃ (K: Fin N → ℕ) (R: Fin N → Fin N → Prop) (g: Fin N → Option (Fin N) → ℝ),
      N - (univ.filter fun i => K i = 0).card = k ∧ 0 < K u ∧ K u = L u-r+2 ∧
      (∀ i j, i ≠ j → 0 < K i → K i = K j → R i j ∨ R j i) ∧
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        K i = supportLayer K j + 1 ∧ (j = none ∨ 0 < supportLayer K j))) ∧
      (∀ i, ∑ j, g i j = (if K i = 0 then 0 else 1) + ∑ k, g k (some i)) ∧
      ∀ (a: Fin N → Option (Fin N) → ℝ) (l: Fin N → ℝ) (s: Fin N → Fin N → ℝ) (t:ℝ),
        (∀ i, 0 ≤ a i none) → (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
        (∀ i, (∑ j, g i j * a i j) - (∑ k, g k (some i) * a k (some i)) +
          (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
        t*d ≤ (∑ i, ((∑ j, g i j * |a i j-l i|/2) +
          (∑ k, g k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
            ∑ i, g i none * |a i none-t/(1+∑ j, g j none)|/2 := by
  intro w z ok U V A B M c imp
  let L' := fun i => if i ∈ S then L i-r+1 else if i ∈ S then 1 else 0
  obtain ⟨g,n,y,old,_,ct,ma,no,ni,ne,sep,bot,bo⟩ :=
    mask L f m x r S S a contact mass out inc eq apart hr cut closed
  have act: (univ.filter fun i => 0 < L' i) = S := by
    ext i
    by_cases h: i ∈ S <;> simp [L',h]
  have hu: L' u = L u-r+1 := if_pos live
  have fn (i): g i none = w i := by
    rw [bot]
    by_cases h: i ∈ S <;> simp [w,h]
  have mn (i): n i none = z i := by
    rw [bo]
    by_cases h: i ∈ S <;> simp [z,h,fn,w]
  have ok' (i): 0 ≤ t i ∧ t i ≤ g i none ∧
      max (n i none-g i none*a) 0 ≤ t i*min 1 (y i+1/2-a) ∧
      max (g i none*a-n i none) 0 ≤ (g i none-t i)*min 1 (a+1/2-y i) := by
    rw [fn,mn]
    by_cases h: i ∈ S
    · rw [old i h]
      exact ok i
    have e: t i = 0 := le_antisymm (by simpa [w,h] using (ok i).2.1) (ok i).1
    simp [e,w,z,h]
  have goal := surplus L' g n y t u k a d ct ma no ni ne sep (by omega)
    (by rwa [act]) big ok'
  simp only [fn,mn,old u live] at goal
  obtain ⟨K,R,G,num,pos,lev,rest⟩ := goal imp
  exact ⟨K,R,G,num,pos,by omega,rest⟩

set_option maxHeartbeats 1300000 in
/-- Send half a unit to the left of the old base at p. The old
contact with the base can absorb the compensating moment because
the upper block has half a unit of moment about its right end. -/
lemma half_push (x f m a b: Fin N → ℝ) (l: Fin N) (p A B C D:ℝ)
    (arms: ∀ i, 0 ≤ f i ∧ 0 ≤ m i ∧ m i ≤ f i ∧
        (f i ≠ 0 → 1 ≤ f i ∧ |f i*x i-m i|+1/2 ≤ f i/2))
    (nz: f l ≠ 0) (lo: x l-1/2 ≤ p) (hi: p ≤ 0)
    (contact: ∀ i, f i ≠ 0 → ∀ y:ℝ, |y-x i| ≤ 1/2 → |y-1/2| ≤ 1/2 →
      B+A*y ≤ b i+a i*y)
    (left: |p-x l| ≤ 1/2 → D+C*p ≤ b l+a l*p) :
    (∑ i, f i)*B+(∑ i, m i)*A+(D+C*p-(B+A*p))/2 ≤
      ∑ i, (f i*b i + m i*a i) := by
  have act (i: Fin N) (v w:ℝ) (nv: f i ≠ 0) (pv: 0 < v)
      (arm: |v*x i-w| ≤ v/2) (ml: 0 ≤ w) (mr: w ≤ v) :
      v*B+w*A ≤ v*b i+w*a i := by
    have test (z:ℝ) (low: v*z-v/2 ≤ w) (high: w ≤ v*z+v/2) :
        |w/v-z| ≤ 1/2 := by
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le,le_div_iff₀ pv];linarith only [low]
      rw [sub_le_iff_le_add,div_le_iff₀ pv];linarith only [high]
    have h := mul_le_mul_of_nonneg_left (contact i nv _
      (test (x i) (by linarith only [(abs_le.mp arm).2]) (by linarith only [(abs_le.mp arm).1]))
      (test (1/2) (by linarith only [ml]) (by linarith only [mr]))) pv.le
    rw [mul_add,mul_add,mul_left_comm v A,mul_left_comm v (a i),mul_div_cancel₀ _ pv.ne'] at h
    linarith only [h]
  have rest (i: Fin N): f i*B + m i*A ≤ f i*b i+m i*a i := by
    obtain ⟨pn,ml,mr,h⟩ := arms i
    by_cases zero: f i=0
    · simp [zero,show m i=0 by linarith]
    exact act i _ _ zero (by linarith only [(h zero).1]) (by linarith only [(h zero).2]) ml mr
  obtain ⟨pn,ml,_,h⟩ := arms l
  obtain ⟨pf,arm⟩ := h nz
  have endp: 0 ≤ x l+1/2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < f l by linarith)
    linarith only [arm,neg_le_abs (f l*x l-m l),ml]
  have lx := left (by rw [abs_le];constructor <;> linarith)
  have reduced: |(f l-1/2)*x l-(m l-p/2)| ≤ (f l-1/2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [arm,le_abs_self (f l*x l-m l),neg_le_abs (f l*x l-m l),
      lo,hi,endp]
  have cap: m l-p/2 ≤ f l-1/2 := by
    linarith only [(abs_le.mp reduced).1,
      mul_le_mul_of_nonneg_left (show x l ≤ 1/2 by linarith) (show 0 ≤ f l-1/2 by linarith)]
  have split := act l _ _ nz (by linarith only [pf]) reduced (by linarith) cap
  have other := sum_le_sum (s := univ.erase l) (fun i _ => rest i)
  rw [← sum_erase_add _ _ (mem_univ l),← sum_erase_add _ m (mem_univ l),
    ← sum_erase_add _ (fun i => f i*b i+m i*a i) (mem_univ l)]
  rw [sum_add_distrib,← sum_mul,← sum_mul] at other
  linarith only [other,split,lx]

section
variable {N K:ℕ}

set_option maxHeartbeats 1500000 in
/-- Additional blocks can occupy space to the left of several levels.
The test includes all old contacts and all newly used ones. -/
lemma border (x: Fin N → ℝ) (L: Fin N → ℕ) (H:ℕ)
    (X: Fin K → ℝ) (J: Fin K → ℕ) (v: Fin K) (t g:ℝ)
    (hp: 0 < H) (nk: 0 < N)
    (layer: ∀ i, 0 < L i)
    (apart: ∀ i j, i ≠ j → L i=L j → 1 ≤ |x i-x j|)
    (sum: ∑ i, x i = N*t)
    (pos: ∀ i, 0 < J i) (sole: ∀ i, J i=1 ↔ i=v)
    (sep: ∀ i j, i ≠ j → J i=J j → 1 ≤ |X i-X j|)
    (space: ∀ i j, L i+H=J j → X j+1 ≤ x i)
    (total: ∑ i, X i = K*t-g) (base: X v=t-1/2)
    (ge: 0 ≤ g) (le: g ≤ N+K)
    (test: ∀ a b: Fin N → ℝ, ∀ c d: Fin K → ℝ, c v=0 → d v=0 →
      (∀ i j, L i=L j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p) →
      (∀ i j, L i+H=J j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-X j| ≤ 1/2 →
        d j+c j*p ≤ b i+a i*p) →
      (∀ i j, J i=J j+1 → ∀ p:ℝ, |p-X i| ≤ 1/2 → |p-X j| ≤ 1/2 →
        d j+c j*p ≤ d i+c i*p) →
      0 ≤ (∑ i, (b i+a i*x i)) + ∑ i, (d i+c i*X i)) :
    ∃ T: Stack (N+K), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, x i-t+g/((N:ℝ)+K) ≤ T.x j := by
  let W := Fin N ⊕ Fin K
  let y: W → ℝ := Sum.elim x X
  let A: W → ℕ := Sum.elim (fun i => L i+H) J
  let r: W := .inr v
  have card: Fintype.card W = N+K := by simp [W]
  have weight: (∑ i, y i) = ((N:ℝ)+K)*t-g := by
    rw [Fintype.sum_sum_type]
    simp only [y,Sum.elim_inl,Sum.elim_inr,sum,total]
    ring
  have high: ∀ i, 0 < A i := by
    rintro (i|i)
    · exact Nat.add_pos_left (layer i) _
    exact pos _
  have one: ∀ i, A i=1 ↔ i=r := by
    rintro (i|i)
    · have h: L i+H ≠ 1 := by have := layer i; omega
      simp [A,h,r]
    rw [show A (.inr i)=J i from rfl,sole];exact ⟨congrArg Sum.inr,Sum.inr.inj⟩
  have dif (i: Fin N) (j: Fin K) (h: L i+H=J j): 1 ≤ |x i-X j| :=
    le_trans (by linarith only [space i j h]) (le_abs_self _)
  have clear (i j: W) (ne: i ≠ j) (e: A i=A j): 1 ≤ |y i-y j| := by
    rcases i with i|i <;> rcases j with j|j
    · exact apart _ _ (fun h => ne (congrArg Sum.inl h)) (Nat.add_right_cancel e)
    · exact dif _ _ e
    · rw [abs_sub_comm];exact dif _ _ e.symm
    exact sep _ _ (fun h => ne (congrArg Sum.inr h)) e
  have pass (a b: W → ℝ) (av: a r=0) (bv: b r=0)
      (step: ∀ i j, A i=A j+1 → ∀ p:ℝ, |p-y i| ≤ 1/2 → |p-y j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p): 0 ≤ ∑ i, (b i+a i*y i) := by
    rw [Fintype.sum_sum_type]
    apply test (fun i => a (.inl i)) (fun i => b (.inl i)) (fun i => a (.inr i)) (fun i => b (.inr i)) av bv
    · exact fun i j h => step (.inl i) (.inl j) (by change L i+H=L j+H+1;omega)
    · exact fun i j => step (.inl i) (.inr j)
    · exact fun i j => step (.inr i) (.inr j)
  let P := t-g/((N:ℝ)+K)
  have room: |((N+K:ℕ):ℝ)*y r-(((N:ℝ)+K)*t-g)| ≤ ((N+K:ℕ):ℝ)/2 := by
    rw [show y r=t-1/2 from base,Nat.cast_add,abs_le]
    constructor <;> linarith only [le,ge]
  have pay: ((N:ℝ)+K)*t-g ≤ ((N+K:ℕ):ℝ)*P := by
    unfold P
    rw [Nat.cast_add,mul_sub,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨T,bt,st,hit⟩ := placement y A r _ P card weight high one clear pass room pay
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit (.inl i)
  exact ⟨j,by rw [hj];change _ ≤ x i-P;unfold P;linarith⟩
end

set_option maxHeartbeats 2600000 in
/-- Add one block beside the base and let it receive half a unit at
its right endpoint. Two touching blocks and one base suffice below. -/
lemma half_board (x f m: Fin N → ℝ) (L: Fin N → ℕ) (u l: Fin N) (t:ℝ)
    (layers: ∀ i, 0 < L i) (sole: ∀ i, L i=1 ↔ i=u)
    (sep: ∀ i j, i ≠ j → L i=L j → 1 ≤ |x i-x j|)
    (root: x u=1/2) (sum: (∑ i, x i)=N*t)
    (count: ∑ i, f i = (N:ℝ)-1) (mom: 1/2+∑ i, m i = N*t)
    (arms: ∀ i, 0 ≤ f i ∧ (f i ≠ 0 ↔ L i=2) ∧ 0 ≤ m i ∧ m i ≤ f i ∧
        (f i ≠ 0 → 1 ≤ f i ∧ |f i*x i-m i|+1/2 ≤ f i/2))
    (socket: ∀ a b: Fin N → ℝ,
        (∀ i j, j ≠ u → L i=L j+1 → ∀ p:ℝ,
          |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 → b j+a j*p ≤ b i+a i*p) →
        b u+a u*(1/2)+(∑ i, (f i*b i+m i*a i)) ≤ ∑ i, (b i+a i*x i))
    (nz: f l ≠ 0) (low: x l ≤ t) (size: 6 ≤ N) (tl: 0 ≤ t) (th: t ≤ 1/2) :
    ∃ T: Stack (N+4), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, x i-t+3/((N:ℝ)+4) ≤ T.x j := by
  let J: Fin 4 → ℕ := ![1,2,2,3]
  let X: Fin 4 → ℝ := ![t-1/2,t-1/4,t-5/4,t-1]
  have x0: X 0=t-1/2 := rfl
  have x1: X 1=t-1/4 := rfl
  have x2: X 2=t-5/4 := rfl
  have x3: X 3=t-1 := rfl
  have lu := (sole u).mpr rfl
  have high: ∀ j, 0 < J j := by unfold J;decide
  have only: ∀ j, J j=1 ↔ j=0 := by unfold J;decide
  have inner: ∀ i j, i ≠ j → J i=J j → (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by
    unfold J;decide
  have clear (i j) (ne: i ≠ j) (e: J i=J j): 1 ≤ |X i-X j| := by
    rcases inner i j ne e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [x1,x2,show t-1/4-(t-5/4)=1 by ring,abs_one]
    rw [abs_sub_comm,x1,x2,show t-1/4-(t-5/4)=1 by ring,abs_one]
  have space (i j) (e: L i+2=J j): X j+1 ≤ x i := by
    have top: ∀ j, 3 ≤ J j → j=3 := by unfold J;decide
    have j3 := top j (by have := layers i;omega)
    subst j
    rw [show J 3=3 from rfl] at e
    rw [(sole i).mp (by omega),x3,root];linarith
  have total: ∑ i, X i = (↑(4:ℕ):ℝ)*t-3 := by
    rw [sum_four,x0,x1,x2,x3];push_cast;ring
  have big: 6 ≤ (N:ℝ) := by exact_mod_cast size
  have pay: 3 ≤ (N:ℝ)+(↑(4:ℕ):ℝ) := by push_cast;linarith
  let p := t-1/2
  let y := t+(1/4)/((N:ℝ)-1/2)
  have eq: (N-1/2)*y = N*t-p/2 := by
    unfold y p
    rw [mul_add,mul_div_cancel₀ _ (by linarith only [big])]
    ring
  have ly: t ≤ y := le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
  have hy: y ≤ t+1/4 := by
    unfold y
    rw [add_le_add_iff_left,div_le_iff₀ (by linarith only [big])]
    linarith only [big]
  have go := border x L 2 X J 0 t 3 (by decide) (by omega) layers sep sum high only clear
    space total x0 (by norm_num) pay
  push_cast at go
  apply go
  intro a b c d cv dv old link step
  have z := socket a b (fun i j _ => old i j)
  have cut := half_push x f m a b l p (a u) (b u) (c 3) (d 3)
    (fun i => ⟨(arms i).1,(arms i).2.2⟩) nz (by unfold p;linarith) (by unfold p;linarith)
    (fun i h s hs us => old i u (by rw [(arms i).2.1.mp h,lu]) s hs (root.symm ▸ us))
    (fun h => link l 3 (by rw [(arms l).2.1.mp nz];rfl) p h
      (by rw [x3,abs_le];unfold p;constructor <;> linarith))
  rw [count] at cut
  have er := link u 1 (by rw [lu];rfl) y
    (by rw [root,abs_le];constructor <;> linarith)
    (by rw [x1,abs_le];constructor <;> linarith)
  have el := step 3 2 rfl (t-5/6)
    (by rw [x3,abs_le];constructor <;> linarith)
    (by rw [x2,abs_le];constructor <;> linarith)
  have rr := step 1 0 rfl t (by rw [x1,abs_le];constructor <;> linarith)
    (by rw [x0,abs_le];constructor <;> linarith)
  have ll := step 2 0 rfl (t-1) (by rw [x2,abs_le];constructor <;> linarith)
    (by rw [x0,abs_le];constructor <;> linarith)
  simp only [dv,cv,zero_mul,add_zero] at rr ll
  rw [sum_four,dv,cv,zero_mul,x1,x2,x3]
  have nas: 0 ≤ (N:ℝ)-1/2 := by linarith
  unfold p at eq cut
  linarith only [z,cut,mul_le_mul_of_nonneg_left er nas,el,ll,
    mul_nonneg (show 0 ≤ (N:ℝ)+1/2 by positivity) rr,
    congrArg (fun z => z*(a u)) eq,congrArg (fun z => z*(c 1)) eq,
    congrArg (fun z => z*(a u)) mom]

set_option maxHeartbeats 1500000 in
/-- If the two bottom rows have a common free half-line on the
left, a pair of blocks can act at the very end of a new base. -/
lemma side_tower (x: Fin N → ℝ) (L: Fin N → ℕ) (u: Fin N) (t:ℝ)
    (layers: ∀ i, 0 < L i) (sole: ∀ i, L i=1 ↔ i=u)
    (sep: ∀ i j, i ≠ j → L i=L j → 1 ≤ |x i-x j|)
    (sum: (∑ i, x i)=N*t) (size: 6 ≤ N)
    (side: ∀ i, L i ≤ 2 → t ≤ x i) (onbase: |t-x u| ≤ 1/2)
    (old: ∀ a b: Fin N → ℝ,
      (∀ i j, L i=L j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p) → 0 ≤ b u+a u*t → 0 ≤ ∑ i, (b i+a i*x i)) :
    ∃ T: Stack (N+4), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, x i-t+3/((N:ℝ)+4) ≤ T.x j := by
  let J: Fin 3 → ℕ := ![1,2,3]
  let X: Fin 3 → ℝ := ![t-1/2,t-1,t-1]
  have x0: X 0=t-1/2 := rfl
  have x1: X 1=t-1 := rfl
  have x2: X 2=t-1 := rfl
  have high: ∀ j, 0 < J j := by unfold J;decide
  have only: ∀ j, J j=1 ↔ j=0 := by unfold J;decide
  have inj: ∀ i j, J i=J j → i=j := by unfold J;decide
  have space (i j) (e: L i+1=J j): X j+1 ≤ x i := by
    have top: ∀ j, 2 ≤ J j → j=1 ∨ j=2 := by unfold J;decide
    have pos := layers i
    rcases top j (by omega) with rfl|rfl
    · change L i+1=2 at e
      rw [x1,sub_add_cancel];exact side i (by omega)
    change L i+1=3 at e
    rw [x2,sub_add_cancel];exact side i (by omega)
  have threes (g: Fin 3 → ℝ): ∑ i, g i = g 0+g 1+g 2 := by
    rw [show (univ: Finset (Fin 3))={0,1,2} by decide,
      sum_insert (by decide),sum_pair (by decide),add_assoc]
  have total: ∑ i, X i = (↑(3:ℕ):ℝ)*t-5/2 := by
    rw [threes,x0,x1,x2];push_cast;ring
  have pay: 5/2 ≤ (N:ℝ)+(↑(3:ℕ):ℝ) := by push_cast;linarith only [Nat.cast_nonneg (α := ℝ) N]
  have test (a b: Fin N → ℝ) (c d: Fin 3 → ℝ) (cv: c 0=0) (dv: d 0=0)
      (act: ∀ i j, L i=L j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p)
      (link: ∀ i j, L i+1=J j+1 → ∀ p:ℝ, |p-x i| ≤ 1/2 → |p-X j| ≤ 1/2 →
        d j+c j*p ≤ b i+a i*p)
      (step: ∀ i j, J i=J j+1 → ∀ p:ℝ, |p-X i| ≤ 1/2 → |p-X j| ≤ 1/2 →
        d j+c j*p ≤ d i+c i*p) :
      0 ≤ (∑ i, (b i+a i*x i)) + ∑ i, (d i+c i*X i) := by
    have h := link u 0 (by rw [(sole u).mpr rfl];rfl) t onbase
      (by rw [x0,abs_le];constructor <;> linarith)
    have h1 := step 1 0 rfl (t-1) (by rw [x1];simp)
      (by rw [x0,abs_le];constructor <;> linarith)
    have h2 := step 2 1 rfl (t-1) (by rw [x2];simp) (by rw [x1];simp)
    simp only [dv,cv,zero_mul,add_zero] at h h1
    rw [threes,dv,cv,zero_mul,x1,x2]
    linarith only [old a b act h,h1,h2]
  obtain ⟨S,bs,os,h⟩ := border x L 1 X J 0 t (5/2) (by decide) (by omega)
    layers sep sum high only (fun i j ne e => (ne (inj i j e)).elim) space total x0 (by norm_num) pay test
  obtain ⟨T,bt,ot,hit⟩ := deeper S bs os
  refine ⟨T,bt,ot,fun i => ?_⟩
  obtain ⟨j,hj⟩ := h i
  obtain ⟨k,hk⟩ := hit j
  push_cast at hj hk
  have z: (5/2:ℝ)/(N+4) ≤ (5/2:ℝ)/(N+3) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  rw [show (1:ℝ)+(N+3)=N+4 by ring] at hk
  exact ⟨k,by rw [show (3:ℝ)/((N:ℝ)+4)=(5/2)/((N:ℝ)+4)+(1/2)/((N:ℝ)+4) by ring]
              linarith only [hj,hk,z]⟩

set_option maxHeartbeats 1700000 in
/-- Four additional blocks. There are two new lower levels and
one of the new blocks shares a level with the old base. -/
lemma right_four {N:ℕ} (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (big: 6 ≤ N) (u: Fin N) (base: S.layer u=1) (low: (N:ℝ)*S.x u ≤ ∑ i, S.x i) :
    ∃ T: Stack (N+4), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(3-2/N)/((N:ℝ)+4) ≤ T.x j := by
  have large: (6:ℝ) ≤ N := by exact_mod_cast big
  have pos: 0 < (N:ℝ) := by linarith only [large]
  obtain ⟨q,hq,zero,lifted⟩ := suspended S hs one
  have line: S.x u ≤ q := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at zero
    exact le_of_mul_le_mul_left (by linarith only [low,zero]) pos
  let t := 1/2-(S.x u-q)
  obtain ⟨l,r⟩ := abs_le.mp (base_position S hs one u base q zero)
  have tz: 0 ≤ t := by
    apply nonneg_of_mul_nonneg_right _ pos
    unfold t
    linarith only [r]
  have hi: t ≤ 1-(1/2)/(N:ℝ) := by
    rw [le_sub_comm,div_le_iff₀ pos]
    unfold t
    linarith only [l]
  let a := (1/2)/(N:ℝ)
  let x := 1/2-a
  let z := x+1/2
  let w:ℝ := 1
  let b := -1/2-x
  let p := x/((N:ℝ)-1)
  have pa: 0 < a := by unfold a; positivity
  have sm: a ≤ 1/4 := (div_le_iff₀ pos).mpr (by linarith only [large])
  have h: (
      (t ≤ z) ∧
      (|p-(1/2-t)| ≤ 1/2) ∧
      (|p-(1/2-x)| ≤ 1/2) ∧
      (0 ≤ w ∧ w ≤ (N:ℝ)) ∧
      (w = 0 ∨ |-x-(1/2-t)| ≤ 1/2) ∧
      (|(-1/2-z)-(-1/2-x)| ≤ 1/2) ∧
      (|a-(1/2-x)| ≤ 1/2) ∧
      (|b-(-1/2-x)| ≤ 1/2) ∧
      (|b-(a-1/2)| ≤ 1/2) ∧
      (((N:ℝ)-w)*p = w*x) ∧
      (((N:ℝ)+1-w)*a = 1/2-x+w*x) ∧
      ((2+w)*b = -1-x-z-w*x)) :=
    late_wing N t x a p large (mul_div_cancel₀ _ pos.ne')
      (by unfold t x; linarith only [line,pa]) hi (by unfold x; linarith only [sm])
      (by unfold x; linarith) (by unfold x a; linarith only [hi])
      (mul_div_cancel₀ _ (by linarith only [large]))
  have g: (3-2/N:ℝ) ≤ 1+2*x+z-a := by unfold z x a; exact le_of_eq (by ring)
  have bill := wing_paid h
  have how := wing_room h
  obtain ⟨hfree,hfirst,hnext,_,hsecond,hspare,hright,hleft,hbase,_,_,_⟩ := h
  let L: Fin 4 → ℕ := ![1,2,2,3]
  let X: Fin 4 → ℝ := ![a-1/2,1/2-x,-1/2-x,-1/2-z]
  have x0: X 0 = a-1/2 := rfl
  have x1: X 1 = 1/2-x := rfl
  have x2: X 2 = -1/2-x := rfl
  have x3: X 3 = -1/2-z := rfl
  have count: Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have moment: ∑ i, X i = -(1+2*x+z-a) := by rw [sum_four,x0,x1,x2,x3]; ring
  have high: ∀ i, 0 < L i ∧ L i ≤ 2+1 := by unfold L; decide
  have only: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have middle: ∀ i j, i ≠ j → L i = L j → (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by
    unfold L; decide
  have sep (i j) (ne: i ≠ j) (e: L i = L j): 1 ≤ |X i-X j| := by
    rcases middle i j ne e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [x1,x2,show 1/2-x-(-1/2-x) = 1 by ring,abs_one]
    rw [abs_sub_comm,x1,x2,show 1/2-x-(-1/2-x) = 1 by ring,abs_one]
  have old: S.x u-q = 1/2-t := by unfold t; ring
  have side (i) (e: L i = 2+1): X i+1 ≤ S.x u-q := by
    have top: ∀ j, L j=2+1 → j=3 := by unfold L; decide
    rw [top i e,x3,old]
    linarith only [hfree]
  have test (c d: Fin 4 → ℝ) (c0: c 0=0) (d0: d 0=0)
      (contact: ∀ i j, L i = L j+1 → ∀ y:ℝ, |y-X i| ≤ 1/2 → |y-X j| ≤ 1/2 →
        d j+c j*y ≤ d i+c i*y) (A B:ℝ)
      (pass: ∀ j, L j = 2 → ∀ y:ℝ, |y-(S.x u-q)| ≤ 1/2 → |y-X j| ≤ 1/2 →
        d j+c j*y ≤ B+A*y): 0 ≤ N*B + ∑ i, (d i+c i*X i) := by
    have e1 := contact 1 0 rfl a hright (by rw [x0,sub_sub_cancel,abs_of_pos (by norm_num: (0:ℝ)<1/2)])
    have e2 := contact 2 0 rfl b hleft hbase
    simp only [c0,d0,zero_mul,add_zero] at e1 e2
    have e3 := contact 3 2 rfl (X 3) (by simp) hspare
    have er := pass 1 rfl p (by rw [old]; exact hfirst) hnext
    have el: w = 0 ∨ d 2+c 2*(-x) ≤ B+A*(-x) := by
      rcases hsecond with ew|ew
      · exact Or.inl ew
      refine Or.inr (pass 2 rfl _ (by rw [old]; exact ew) ?_)
      rw [x2,show -x-(-1/2-x) = 1/2 by ring,abs_of_pos (by norm_num: (0:ℝ)<1/2)]
    rw [sum_four,c0,d0,zero_mul,add_zero,zero_add,x1,x2]
    exact bill A B (c 1) (d 1) (c 2) (d 2) _ e1 e2 e3 er el
  obtain ⟨T,bt,st,hit⟩ := wing S hs one u base q hq zero lifted X L 0 _ 2 (by decide)
    count moment high only sep side test (by simpa only [Nat.cast_ofNat,x0] using how)
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit i
  simp only [Nat.cast_ofNat] at hj
  exact ⟨j,(add_le_add le_rfl (div_le_div_of_nonneg_right g (by linarith only [large]))).trans hj⟩

set_option maxHeartbeats 2400000 in
/-- Uniform gain of four additional blocks. When the original pressure
is in the left half, use the location of the second row to choose
between diverting half a unit and a two-block counterweight. -/
lemma four_boost (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (large: 6 ≤ N) :
    ∃ T: Stack (N+4), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(3-2/N)/((N:ℝ)+4) ≤ T.x j := by
  have size: 6 ≤ (N:ℝ) := by exact_mod_cast large
  have pos: 0 < (N:ℝ) := by linarith
  obtain ⟨q,hq,zero,lifted⟩ := suspended S hs one
  obtain ⟨u,hu,only⟩ := (show HasSingleBase S from one)
  have sole: ∀ i, S.layer i=1 ↔ i=u := fun i =>
    ⟨only i,fun e => e.symm ▸ (show S.layer u=1 from hu)⟩
  have lu: S.layer u=1 := hu
  let L := S.layer
  let x := fun i => S.x i-(S.x u-1/2)
  let t := 1/2-(S.x u-q)
  have root: x u=1/2 := by unfold x; ring
  have shift (i): x i-t=S.x i-q := by unfold t x; ring
  have sum: (∑ i, x i) = N*t := by
    have e: (∑ i, (x i-t))=0 := by simp only [shift,zero]
    simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sub_eq_zero] using e
  have layers: ∀ i, 0 < L i := fun i => (hs.1.1 i).1
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |x i-x j| := by
    simpa only [x,sub_sub_sub_cancel_right] using hs.1.2 i j ne e
  rcases le_total (1/2) t with high|low
  · have right: (N:ℝ)*S.x u ≤ ∑ i, S.x i := by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at zero
      have ht: S.x u ≤ q := by unfold t at high;linarith
      exact (mul_le_mul_of_nonneg_left ht pos.le).trans_eq (sub_eq_zero.mp zero).symm
    exact right_four S hs one large u lu right
  have tl: 0 ≤ t := by
    apply nonneg_of_mul_nonneg_right _ pos
    unfold t
    linarith only [(abs_le.mp (base_position S hs one u lu q zero)).2]
  have early: ∃ T: Stack (N+4), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, x i-t+3/((N:ℝ)+4) ≤ T.x j := by
    by_cases empty: ∀ i, L i=2 → t ≤ x i
    · have side (i) (hi: L i ≤ 2): t ≤ x i := by
        by_cases h: L i=2
        · exact empty i h
        rw [(sole i).mp (by change L i=1;have := layers i;omega),root]
        exact low
      apply side_tower x L u t layers sole sep sum large side
        (by rw [root,abs_le];constructor <;> linarith only [tl,low])
      intro a b act atbase
      have v := lifted a (fun i => b i+a i*t) 0 (by
        intro i j e p pi pj
        have h := act i j e (p+t)
          (by rwa [← shift,show p-(x i-t)=p+t-x i by ring] at pi)
          (by rwa [← shift,show p-(x j-t)=p+t-x j by ring] at pj)
        linarith only [h]) (by
        intro i e _
        rw [(sole i).mp e];exact atbase)
      rw [mul_zero] at v
      exact v.trans (sum_le_sum (fun i _ => by rw [← shift i];exact le_of_eq (by ring)))
    push Not at empty
    obtain ⟨l,hl,lx⟩ := empty
    obtain ⟨f,m,arm,w⟩ := socket S hs u sole
    obtain ⟨count,mom⟩ := socket_totals x f m L u w
    rw [sum] at mom
    exact half_board x f m L u l t layers sole sep root sum count mom arm w
      ((arm l).2.1.mpr hl) lx.le large tl low
  obtain ⟨T,bt,st,hit⟩ := early
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit i
  rw [shift] at hj
  have gain := div_le_div_of_nonneg_right (sub_le_self (3:ℝ)
    (show 0 ≤ 2/(N:ℝ) by positivity)) (show (0:ℝ) ≤ N+4 by positivity)
  exact ⟨j,by linarith only [hj,hq,gain]⟩

/-- Two-block support gain plus a harmonic step. -/
lemma third_cost (n:ℝ) (size: 8 ≤ n) :
    (2-2/n)/(n+3) ≤ (3/2-2/n)/(n+2)+(1/2)/(1+(n+2)) := by
  have pos: 0 < n := by linarith
  rw [show 1+(n+2)=n+3 by ring]
  field_simp
  linarith only [size]

/-- At a middle pressure t use a pair under the previous upper
reaction with the left foot carrying s additional units at c. -/
lemma pair_cost (n t c s:ℝ) (size: 8 ≤ n)
    (tl: 1/2 ≤ t) (tu: n*t ≤ 3/4*(n-1))
    (cn: 0 ≤ c) (cu: 2*c ≤ t-1/2)
    (kind: (s=1/2 ∧ 2*c=t-1/2) ∨ s=1) :
    let p := (n*t+(1-s)*c)/(n-s)
    let q := c-(1/2)/(1+s)
    0 < n-s ∧ 0 < 1+s ∧
    (n-s)*p=n*t+(1-s)*c ∧ (1+s)*q=(1+s)*c-1/2 ∧
    c ≤ p ∧ p ≤ c+1 ∧ c-1 ≤ q ∧ q ≤ c ∧ p ≤ q+1 ∧
    n*t+2*c+p-1 ≤ (n+2)*(t-(3/2-2/n)/(n+2)) := by
  intro p q
  have pn: 0 < n := by linarith
  have capT: t ≤ 3/4 := by
    apply le_of_mul_le_mul_left _ pn
    linarith only [tu]
  have sm: 1/2 ≤ s ∧ s ≤ 1 := by rcases kind with h|h <;> constructor <;> linarith
  have up: 0 < n-s := by linarith
  have vp: 0 < 1+s := by linarith
  have pe: (n-s)*p=n*t+(1-s)*c := mul_div_cancel₀ _ up.ne'
  have qe: (1+s)*q=(1+s)*c-1/2 := by
    unfold q
    rw [mul_sub,mul_div_cancel₀ _ vp.ne']
  have pc: c ≤ p := by
    apply le_of_mul_le_mul_left _ up
    linarith only [pe,mul_nonneg pn.le (show 0 ≤ t-c by linarith),cn]
  have low: c-1 ≤ q := by apply le_of_mul_le_mul_left _ vp; linarith
  have high: q ≤ c := by apply le_of_mul_le_mul_left _ vp; linarith
  have top: p ≤ q+1 := by
    apply le_of_mul_le_mul_left _ up
    rcases kind with ⟨rfl,cp⟩|rfl
    · have hq: q=c-1/3 := by linarith only [qe]
      rw [hq]
      linarith only [pe,mul_le_mul_of_nonneg_left (show t-c ≤ 5/8 by linarith) pn.le,
        size,cu,capT,tu,congrArg (fun z => z*n) cp]
    have hq: q=c-1/4 := by linarith only [qe]
    rw [hq]
    linarith only [pe,tu,mul_nonneg (show 0 ≤ n-1 by linarith) cn]
  have cost: p ≤ t+2/n := by
    rw [←sub_le_iff_le_add',le_div_iff₀ pn]
    apply le_of_mul_le_mul_right _ up
    have cap: s*t+(1-s)*c ≤ 1 := by
      have := mul_le_mul_of_nonneg_right sm.2 (show 0 ≤ t by linarith)
      linarith only [this,capT,mul_nonneg (show 0 ≤ s by linarith) cn,cu]
    linarith only [congrArg (fun z => z*n) pe,mul_le_mul_of_nonneg_left cap pn.le,sm.2,size]
  refine ⟨up,vp,pe,qe,pc,by linarith,low,high,top,?_⟩
  rw [mul_sub,mul_div_cancel₀ _ (show n+2 ≠ 0 by positivity)]
  linarith only [cu,cost]




lemma late_prices (n t x a p:ℝ) (size: 8 ≤ n) (left: 3/4*(n-1) ≤ n*t)
    (bound: n*t ≤ n-1) (ix: x = 3/4-3/2*a) (ia: n*a=1/2) (ip: (n-1)*p=x) :
    |-x-(1/2-t)| ≤ 1/2 ∧ |p-(1/2-t)| ≤ 1/2 ∧ |p-(1/2-x)| ≤ 1/2 ∧
    |a-(1/2-x)| ≤ 1/2 ∧ |a-1-(-1/2-x)| ≤ 1/2 ∧
    |(n+3)*(a-1/2)+(1/2+2*x-a)| ≤ (n+3)/2 := by
  have pos: 0 < n := by linarith
  have an := nonneg_of_mul_nonneg_right (show 0 ≤ n*a by linarith only [ia]) pos
  have au: a ≤ 1/4 := by linarith only [mul_le_mul_of_nonneg_right size an,ia]
  have px: 0 ≤ x := by linarith
  have pn := nonneg_of_mul_nonneg_right (show 0 ≤ (n-1)*p by linarith only [ip,px])
    (show 0 < n-1 by linarith)
  have pl: p ≤ 2*a := by
    apply le_of_mul_le_mul_left _ (show 0 < n-1 by linarith)
    linarith only [ip,ia,ix,au]
  have lim: t+2*a ≤ 1 := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [bound,ia]
  have xl: x ≤ t := by
    apply le_of_mul_le_mul_left _ pos
    rw [ix]
    linarith only [left,ia]
  have tx: 1/4 ≤ t := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [left,size]
  simp only [abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

set_option maxHeartbeats 1500000 in
/-- The old load splits over a pair of new supports, one unit at
their seam. This works starting at the pressure where diverting
one unit above the old base becomes insufficient. -/
lemma upper_three (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (u: Fin N) (hu: S.layer u = 1) (q:ℝ) (hq: q ≤ 0) (zero: (∑ i, (S.x i-q)) = 0)
    (lifted: ∀ (a b: Fin N → ℝ) (v:ℝ),
      (∀ i j, S.layer i = S.layer j+1 → ∀ p:ℝ,
        |p-(S.x i-q)| ≤ 1/2 → |p-(S.x j-q)| ≤ 1/2 → b j+a j*p ≤ b i+a i*p) →
      (∀ i, S.layer i = 1 → |0-(S.x i-q)| ≤ 1/2 → v ≤ b i) →
        N*v ≤ ∑ i, (b i+a i*(S.x i-q)))
    (t:ℝ) (base: S.x u-q = 1/2-t) (size: 8 ≤ (N:ℝ))
    (left: 3/4*((N:ℝ)-1) ≤ N*t) (bound: N*t ≤ N-1) :
    ∃ T: Stack (N+3), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(2-2/N)/((N:ℝ)+3) ≤ T.x j := by
  let a := (1/2)/(N:ℝ)
  let x := 3/4-3/2*a
  let p := x/(N-1:ℝ)
  have pa: N*a = 1/2 := mul_div_cancel₀ _ (by linarith only [size])
  have pp: (N-1:ℝ)*p = x := mul_div_cancel₀ _ (by linarith only [size])
  obtain ⟨lo,hi,hit,ar,bl,room⟩ := late_prices N t x a p size left bound rfl pa pp
  let L: Fin 3 → ℕ := ![1,2,2]
  let X: Fin 3 → ℝ := ![a-1/2,1/2-x,-1/2-x]
  have x0: X 0 = a-1/2 := rfl
  have x1: X 1 = 1/2-x := rfl
  have x2: X 2 = -1/2-x := rfl
  have total (f: Fin 3 → ℝ): ∑ i, f i = f 0+f 1+f 2 := by
    rw [show (univ: Finset (Fin 3)) = {0,1,2} by decide,sum_insert (by decide),sum_pair (by decide)]
    ring
  have moment: ∑ i, X i = -(1/2+2*x-a) := by rw [total,x0,x1,x2]; ring
  have high: ∀ i, 0 < L i ∧ L i ≤ 2 := by unfold L; decide
  have only: ∀ i, L i = 1 ↔ i = 0 := by unfold L; decide
  have side (i) (eq: L i = 2+1): X i+1 ≤ S.x u-q := by have := high i; omega
  have mono: ∀ i j, i ≠ j → L i=L j → (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by unfold L; decide
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |X i-X j| := by
    rcases mono i j ne e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [x1,x2,show 1/2-x-(-1/2-x)=1 by ring,abs_one]
    rw [abs_sub_comm,x1,x2,show 1/2-x-(-1/2-x)=1 by ring,abs_one]
  rw [show (2-2/N:ℝ) = 1/2+2*x-a by unfold x a; ring]
  refine wing S hs one u hu q hq zero lifted X L 0 _ 2 (by decide)
    (Fintype.card_fin 3) moment (fun i => ⟨(high i).1,Nat.le_succ_of_le (high i).2⟩) only sep side ?_ room
  intro c d c0 d0 pin A B push
  have right := pin 1 0 rfl a ar (by rw [x0,sub_sub_cancel]; norm_num)
  have left := pin 2 0 rfl (-1/4-x)
    (by rw [x2,abs_le]; constructor <;> linarith)
    (by
      have bound: 0 ≤ a := by unfold a; positivity
      have hi': a ≤ 1 := by unfold a; rw [div_le_one (by linarith only [size])]; linarith only [size]
      rw [x0,abs_le]
      unfold x
      constructor <;> linarith)
  have r := push 1 rfl p (by rw [base]; exact hi) hit
  have l := push 2 rfl (-x) (by rw [base]; exact lo)
    (by rw [x2,show -x-(-1/2-x)=1/2 by ring]; norm_num)
  simp only [c0,d0,zero_mul,add_zero] at right left
  rw [total,c0,d0,zero_mul,add_zero,zero_add,x1,x2]
  linarith only [l,mul_le_mul_of_nonneg_left r (show 0 ≤ (N:ℝ)-1 by linarith only [size]),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) right,left,
    congrArg (fun z => z*c 1) pa,congrArg (fun z => z*c 1) pp,
    congrArg (fun z => z*A) pp]


lemma old_credit (n t:ℝ) (size: 8 ≤ n) (top: t ≤ 1) :
    (n*t-1/2)/(n-1)-t+(2-2/n)/(n+3) ≤ (3-2/(n-1))/(n-1+4) := by
  have pos: 0 < n := by linarith
  have ps: 0 < n-1 := by linarith
  rw [show n-1+4=n+3 by ring]
  have cmp: (n*t-1/2)/(n-1)-t ≤ (1/2)/(n-1) := by
    field_simp
    linarith
  have bal: (1/2)/(n-1)+(2-2/n)/(n+3) ≤ (3-2/(n-1))/(n+3) := by
    field_simp
    linarith only [mul_nonneg pos.le (sub_nonneg.mpr size),size]
  exact (add_le_add cmp le_rfl).trans bal

set_option maxHeartbeats 2600000 in
/-- Move the old base, place a block next to it and a single
support under the pair. All original upper centres remain fixed. -/
lemma mid_base (x f m: Fin N → ℝ) (L: Fin N → ℕ) (u l: Fin N) (t:ℝ)
    (layers: ∀ i, 0 < L i) (sole: ∀ i, L i=1 ↔ i=u)
    (sep: ∀ i j, i ≠ j → L i=L j → 1 ≤ |x i-x j|)
    (root: x u=1/2) (sum: (∑ i, x i)=N*t)
    (count: ∑ i, f i = (N:ℝ)-1) (mom: 1/2+∑ i, m i = N*t)
    (arms: ∀ i, 0 ≤ f i ∧ (f i ≠ 0 ↔ L i=2) ∧ 0 ≤ m i ∧ m i ≤ f i ∧
        (f i ≠ 0 → 1 ≤ f i ∧ |f i*x i-m i|+1/2 ≤ f i/2))
    (socket: ∀ a b: Fin N → ℝ,
        (∀ i j, j ≠ u → L i=L j+1 → ∀ p:ℝ,
          |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 → b j+a j*p ≤ b i+a i*p) →
        b u+a u*(1/2)+(∑ i, (f i*b i+m i*a i)) ≤ ∑ i, (b i+a i*x i))
    (nz: f l ≠ 0) (low: x l ≤ 1/2)
    (apart: ∀ j, f j ≠ 0 → j ≠ l → x l+1 ≤ x j)
    (size: 8 ≤ (N:ℝ)) (tl: 1/2 ≤ t) (tu: N*t ≤ 3/4*((N:ℝ)-1)) :
    ∃ T: Stack (N+2), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, x i-t+(3/2-2/N)/((N:ℝ)+2) ≤ T.x j := by
  obtain ⟨c,s,g,cn,cu,kind,total,split⟩ :=
    mid_split x f m l t tl (fun i => ⟨(arms i).1,(arms i).2.2⟩) nz low apart
  let p := (N*t+(1-s)*c)/(N-s)
  let q := c-(1/2)/(1+s)
  obtain ⟨up,vp,pe,qe,pc,pr,ql,qc,fit,pay⟩ := pair_cost N t c s size tl tu cn cu kind
  let W := Fin N ⊕ Fin 2
  let v: W := .inr 0
  let w: W := .inr 1
  let z := fun i => x i+(if i=u then c else 0)
  let y: W → ℝ := Sum.elim z ![p-1/2,c-1/2]
  let J: W → ℕ := Sum.elim (fun i => L i+1) ![1,2]
  have z0: z u=c+1/2 := by simp [z,root,add_comm]
  have zi (i) (no: i ≠ u): z i=x i := by simp [z,no]
  have sizeW: Fintype.card W = N+2 := by simp [W,Fintype.card_sum]
  have exact2 (a: Fin 2 → ℝ): ∑ i, a i = a 0+a 1 := by
    rw [show (univ: Finset (Fin 2))={0,1} by decide,sum_pair (by decide)]
  have sumW: (∑ i, y i) = N*t+2*c+p-1 := by
    rw [Fintype.sum_sum_type,exact2]
    change (∑ i, z i) + (p-1/2+(c-1/2)) = _
    simp only [z,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum]
    ring
  have two: ∀ i: Fin 2, i=0 ∨ i=1 := by decide
  have high: ∀ i, 0 < J i := by
    rintro (i|i)
    · exact Nat.succ_pos _
    rcases two i with rfl|rfl <;> exact Nat.succ_pos _
  have only: ∀ i, J i=1 ↔ i=v := by
    rintro (i|i)
    · simp [J,v,(layers i).ne']
    rcases two i with rfl|rfl <;> norm_num [v,J]
    exact fun h => (by decide: (1:Fin 2) ≠ 0) (Sum.inr.inj h)
  have diff (i: Fin N) (j: Fin 2) (h: J (.inl i)=J (.inr j)) :
      1 ≤ |y (.inl i)-y (.inr j)| := by
    rcases two j with rfl|rfl
    · exact False.elim (Sum.inl_ne_inr ((only _).mp h))
    change L i+1=2 at h
    change 1 ≤ |z i-(c-1/2)|
    rw [(sole i).mp (by omega),z0,show c+1/2-(c-1/2)=1 by ring,abs_one]
  have clear (i j) (ne: i ≠ j) (e: J i=J j): 1 ≤ |y i-y j| := by
    rcases i with i|i <;> rcases j with j|j
    · have ij: i ≠ j := fun h => ne (by rw [h])
      have layer: L i=L j := Nat.add_right_cancel e
      have iu: i ≠ u := fun h => ij (h.trans ((sole j).mp (layer ▸ (sole i).mpr h)).symm)
      have ju: j ≠ u := fun h => iu ((sole i).mp (layer.trans ((sole j).mpr h)))
      change 1 ≤ |z i-z j|
      rw [zi i iu,zi j ju]
      exact sep i j ij layer
    · exact diff _ _ e
    · rw [abs_sub_comm]; exact diff _ _ e.symm
    rcases two i with rfl|rfl <;> rcases two j with rfl|rfl
    · exact (ne rfl).elim
    · exact (by decide: (1:ℕ) ≠ 2) e |>.elim
    · exact (by decide: (2:ℕ) ≠ 1) e |>.elim
    exact (ne rfl).elim
  have room: |((N+2:ℕ):ℝ)*y v-(N*t+2*c+p-1)| ≤ ((N+2:ℕ):ℝ)/2 := by
    rw [show y v=p-1/2 from rfl,abs_le]
    push_cast
    change (N-s)*p=N*t+(1-s)*c at pe
    change (1+s)*q=(1+s)*c-1/2 at qe
    change p ≤ q+1 at fit
    change c ≤ p at pc
    change q ≤ c at qc
    constructor <;> linarith only [pe,qe,up,vp,mul_le_mul_of_nonneg_left fit vp.le,
      mul_le_mul_of_nonneg_left (qc.trans pc) vp.le]
  let P := t-(3/2-2/N)/((N:ℝ)+2)
  have fee: N*t+2*c+p-1 ≤ ((N+2:ℕ):ℝ)*P := by push_cast; exact pay
  have test (a b: W → ℝ) (av: a v=0) (bv: b v=0)
      (step: ∀ i j, J i=J j+1 → ∀ p:ℝ, |p-y i| ≤ 1/2 → |p-y j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p): 0 ≤ ∑ i, (b i+a i*y i) := by
    let A := fun i => a (.inl i)
    let B := fun i => b (.inl i)
    have old := socket A B (by
      intro i j no e r ri rj
      have ni: i ≠ u := by
        intro h
        have := (sole i).mpr h
        have := layers j
        omega
      rw [← zi i ni] at ri
      rw [← zi j no] at rj
      exact step (.inl i) (.inl j) (congrArg (·+1) e) r ri rj)
    have pin1 := step (.inl u) v (by change L u+1=2; rw [(sole u).mpr rfl]) p
      (by change |p-z u| ≤ _; rw [z0,abs_le]; constructor <;> linarith only [pc,pr])
      (by change |p-(p-1/2)| ≤ _; rw [sub_sub_cancel]; norm_num)
    have pin2 := step w v rfl q
      (by change |q-(c-1/2)| ≤ _; rw [abs_le]; constructor <;> linarith only [ql,qc])
      (by change |q-(p-1/2)| ≤ _; rw [abs_le]; constructor <;> linarith only [fit,qc,pc])
    simp only [av,bv,zero_mul,add_zero] at pin1 pin2
    have cover := mid_charge x f m g A B c p q s t (A u) (B u) (a w) (b w)
      count mom split total up vp pe qe pin1 pin2 (by
        intro i fi r ri rj
        have li := (arms i).2.1.mp fi
        have no: i ≠ u := fun h => by have := (sole i).mpr h; omega
        rw [← zi i no] at ri
        rw [← z0] at rj
        exact step (.inl i) (.inl u) (by change L i+1=L u+1+1; rw [li,(sole u).mpr rfl]) r ri rj)
      (by
        intro i fi arm
        have li := (arms i).2.1.mp fi
        have no: i ≠ u := fun h => by have := (sole i).mpr h; omega
        rw [← zi i no] at arm
        exact step (.inl i) w (by change L i+1=3; rw [li]) c arm
          (by change |c-(c-1/2)| ≤ _; rw [sub_sub_cancel]; norm_num))
    rw [Fintype.sum_sum_type,exact2]
    change 0 ≤ (∑ i, (B i+A i*z i)) + (b v+a v*y v+(b w+a w*(c-1/2)))
    have eq: (∑ i, (B i+A i*z i)) = (∑ i, (B i+A i*x i))+A u*c := by
      simp only [z,mul_add,mul_ite,mul_zero,← add_assoc,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    rw [eq,av,bv,zero_mul]
    linarith only [old,cover]
  obtain ⟨T,bt,st,hit⟩ := placement y J v _ P sizeW sumW high only clear test room fee
  refine ⟨T,bt,st,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hit (.inl i)
  refine ⟨j,?_⟩
  rw [hj]
  change x i-t+_ ≤ z i-P
  unfold z P
  split <;> linarith only [cn]


set_option maxHeartbeats 2300000 in
/-- Removing the base is allowable if the next layer is a singleton
and the old base is to the left of the mean. Follow by four labels. -/
lemma single_tip (x f m: Fin N → ℝ) (L: Fin N → ℕ) (u l: Fin N) (t:ℝ)
    (layers: ∀ i, 0 < L i) (sole: ∀ i, L i=1 ↔ i=u)
    (sep: ∀ i j, i ≠ j → L i=L j → 1 ≤ |x i-x j|)
    (root: x u=1/2) (sum: (∑ i, x i)=N*t)
    (count: ∑ i, f i = (N:ℝ)-1) (mom: 1/2+∑ i, m i = N*t)
    (arms: ∀ i, 0 ≤ f i ∧ (f i ≠ 0 ↔ L i=2) ∧ 0 ≤ m i ∧ m i ≤ f i ∧
        (f i ≠ 0 → 1 ≤ f i ∧ |f i*x i-m i|+1/2 ≤ f i/2))
    (socket: ∀ a b: Fin N → ℝ,
        (∀ i j, j ≠ u → L i=L j+1 → ∀ p:ℝ,
          |p-x i| ≤ 1/2 → |p-x j| ≤ 1/2 → b j+a j*p ≤ b i+a i*p) →
        b u+a u*(1/2)+(∑ i, (f i*b i+m i*a i)) ≤ ∑ i, (b i+a i*x i))
    (nz: f l ≠ 0) (only: ∀ j, f j ≠ 0 → j=l)
    (size: 8 ≤ N) (tl: 1/2 < t) (tu: t ≤ 1) :
    ∃ T: Stack (N+3), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, x i-t+(2-2/N)/((N:ℝ)+3) ≤ T.x j := by
  let S := univ.erase u
  let J := fun i: ↥S => L i.val-1
  let y := fun i: ↥S => x i.val
  have act (i): i ∈ S ↔ i ≠ u := by simp [S]
  have inS (i): i ∈ S ↔ 1 < L i := by
    have := sole i
    have := layers i
    rw [act]
    omega
  have ll := (arms l).2.1.mp nz
  let r: ↥S := ⟨l,(inS l).mpr (by omega)⟩
  have ns: Fintype.card ↥S=N-1 := by simp [S]
  have above (i: ↥S): 0 < J i := by
    have := (inS i).mp i.property
    unfold J; omega
  have one (i: ↥S): J i=1 ↔ i=r := by
    have := (inS i).mp i.property
    exact ⟨fun h => Subtype.ext (only i ((arms i).2.1.mpr (by unfold J at h; omega))),
      fun e => by rw [e]; change L l-1=1; omega⟩
  have clear (i j: ↥S) (ne: i ≠ j) (e: J i=J j): 1 ≤ |y i-y j| := by
    have := (inS i).mp i.property
    have := (inS j).mp j.property
    unfold J at e
    exact sep i j (fun h => ne (Subtype.ext h)) (by omega)
  have cut (w: Fin N → ℝ): ∑ i, w i = (∑ i: ↥S, w i.val)+w u := by
    rw [← S.sum_subtype (p := fun j => j ∈ S) (fun _ => Iff.rfl) w]
    exact (sum_erase_add _ _ (mem_univ u)).symm
  have cost: (∑ i: ↥S, y i)=N*t-1/2 := by
    rw [cut x,root] at sum
    exact eq_sub_of_add_eq sum
  have off (i) (no: i ≠ l): f i=0 ∧ m i=0 := by
    have ef: f i=0 := by by_contra nf; exact no (only i nf)
    exact ⟨ef,le_antisymm ((arms i).2.2.2.1.trans_eq ef) (arms i).2.2.1⟩
  have test (a b: ↥S → ℝ) (ar: a r=0) (br: b r=0)
      (step: ∀ i j: ↥S, J i=J j+1 → ∀ p:ℝ, |p-y i| ≤ 1/2 → |p-y j| ≤ 1/2 →
        b j+a j*p ≤ b i+a i*p): 0 ≤ ∑ i, (b i+a i*y i) := by
    let A := fun i => if h: i ∈ S then a ⟨i,h⟩ else 0
    let B := fun i => if h: i ∈ S then b ⟨i,h⟩ else 0
    have au: A u=0 := dif_neg (by simp [S])
    have bu: B u=0 := dif_neg (by simp [S])
    have z := socket A B (by
      intro i j no e p hi hj
      have jS := (act j).mpr no
      have lj := (inS j).mp jS
      have iS := (inS i).mpr (by omega)
      simp only [A,B,dif_pos iS,dif_pos jS]
      exact step ⟨i,iS⟩ ⟨j,jS⟩ (by change L i-1=L j-1+1; omega) p hi hj)
    rw [cut (fun i => B i+A i*x i),au,bu,sum_eq_single_of_mem l (mem_univ _)
      (fun i _ ne => by simp [(off i ne).1,(off i ne).2])] at z
    have al: A l=0 := (dif_pos r.property).trans ar
    have bl: B l=0 := (dif_pos r.property).trans br
    rw [al,bl] at z
    simpa [A,B,y] using z
  have sn: 8 ≤ (N:ℝ) := by exact_mod_cast size
  have p: 0 < (N:ℝ)-1 := by linarith
  have num: ((N-1:ℕ):ℝ) = N-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have room: |((N-1:ℕ):ℝ)*y r-(N*t-1/2)| ≤ ((N-1:ℕ):ℝ)/2 := by
    rw [sum_eq_single_of_mem l (mem_univ _) (fun i _ ne => (off i ne).1)] at count
    rw [sum_eq_single_of_mem l (mem_univ _) (fun i _ ne => (off i ne).2)] at mom
    rw [num,←count,show N*t-1/2=m l by linarith only [mom]]
    exact (le_add_of_nonneg_right (by norm_num: (0:ℝ) ≤ 1/2)).trans
      ((arms l).2.2.2.2 nz).2
  obtain ⟨T,bt,st,hit⟩ := placement y J r _ ((N*t-1/2)/(N-1)) ns cost above one clear test
    room (by rw [num,mul_div_cancel₀ _ p.ne'])
  obtain ⟨R,br,sr,more⟩ := four_boost T bt st (by omega)
  rw [show N+3=N-1+4 by omega]
  refine ⟨R,br,sr,?_⟩
  obtain ⟨i,_,best⟩ := exists_max_image univ x ⟨u,mem_univ _⟩
  have ni: i ≠ u := by
    intro eq
    have ub := sum_le_sum (s := univ) (fun j hj => best j hj)
    rw [sum,eq,root,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ub
    exact tl.not_ge (le_of_mul_le_mul_left ub (by linarith))
  obtain ⟨j,hj⟩ := hit ⟨i,(act i).mpr ni⟩
  obtain ⟨k,hk⟩ := more j
  change T.x j=x i-(N*t-1/2)/(N-1) at hj
  rw [hj,num] at hk
  intro w
  exact ⟨k,by linarith only [hk,best w (mem_univ _),old_credit N t sn tu]⟩


lemma three_finish (S: Stack N) (size: 8 ≤ (N:ℝ))
    (ok: ∃ T: Stack (N+2), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(3/2-2/N)/((N:ℝ)+2) ≤ T.x j) :
    ∃ T: Stack (N+3), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(2-2/N)/((N:ℝ)+3) ≤ T.x j := by
  obtain ⟨T,bt,st,a⟩ := ok
  obtain ⟨U,bu,su,b⟩ := deeper T bt st
  refine ⟨U,bu,su,fun i => ?_⟩
  obtain ⟨j,hj⟩ := a i
  obtain ⟨k,hk⟩ := b j
  push_cast at hk
  exact ⟨k,by linarith only [hj,hk,third_cost N size]⟩

set_option maxHeartbeats 2800000 in
/-- Uniform gain with three new blocks. Some of the placements
use the forces immediately above the old base, including their
admissible freedom on the left. -/
lemma three_boost (S: Stack N) (hs: IsBalanced S) (one: HasSingleBase S)
    (large: 8 ≤ N) :
    ∃ T: Stack (N+3), IsBalanced T ∧ HasSingleBase T ∧
      ∀ i, ∃ j, S.x i+(2-2/N)/((N:ℝ)+3) ≤ T.x j := by
  have size: 8 ≤ (N:ℝ) := by exact_mod_cast large
  have pos: 0 < (N:ℝ) := by linarith
  obtain ⟨q,hq,zero,lifted⟩ := suspended S hs one
  obtain ⟨u,hu,only⟩ := (show HasSingleBase S from one)
  have sole: ∀ i, S.layer i=1 ↔ i=u := fun i =>
    ⟨only i,fun e => e.symm ▸ (show S.layer u=1 from hu)⟩
  have lu: S.layer u=1 := hu
  let L := S.layer
  let x := fun i => S.x i-(S.x u-1/2)
  let t := 1/2-(S.x u-q)
  have root: x u=1/2 := by unfold x; ring
  have shift (i): x i-t=S.x i-q := by unfold t x; ring
  have sum: (∑ i, x i) = N*t := by
    have e: (∑ i, (x i-t))=0 := by simp only [shift,zero]
    simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sub_eq_zero] using e
  have layers: ∀ i, 0 < L i := fun i => (hs.1.1 i).1
  have sep (i j) (ne: i ≠ j) (e: L i=L j): 1 ≤ |x i-x j| := by
    simpa only [x,sub_sub_sub_cancel_right] using hs.1.2 i j ne e
  by_cases low: t ≤ 1/2
  · have right: 0 ≤ S.x u-q := by unfold t at low; linarith
    have lim: S.x u-q ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ pos
      linarith only [(abs_le.mp (base_position S hs one u lu q zero)).2]
    obtain ⟨T,bt,st,hit⟩ := half_side S hs one u lu q hq zero lifted right lim
    apply three_finish S size
    refine ⟨T,bt,st,fun i => ?_⟩
    obtain ⟨j,hj⟩ := hit i
    exact ⟨j,(add_le_add le_rfl (div_le_div_of_nonneg_right
      (sub_le_self _ (by positivity)) (by positivity))).trans hj⟩
  have tl := lt_of_not_ge low
  obtain ⟨f,m,arm,w⟩ := socket S hs u sole
  obtain ⟨count,mom⟩ := socket_totals x f m L u w
  rw [sum] at mom
  have tu: t ≤ 1 := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [mom,count,sum_le_sum (s := univ) (fun i _ => (arm i).2.2.2.1)]
  let A := univ.filter (fun i => f i ≠ 0)
  have non: A.Nonempty := by
    by_contra ng
    have all (i): f i=0 := by by_contra z; exact ng ⟨i,mem_filter.mpr ⟨mem_univ _,z⟩⟩
    rw [show (∑ i, f i)=0 by simp [all]] at count
    linarith
  obtain ⟨l,hl,minimal⟩ := exists_min_image A x non
  have nz := (mem_filter.mp hl).2
  have apart (j) (nf: f j ≠ 0) (ne: j ≠ l): x l+1 ≤ x j := by
    have e := ((arm l).2.1.mp nz).trans ((arm j).2.1.mp nf).symm
    have sd := sep j l ne e.symm
    rw [abs_of_nonneg (sub_nonneg.mpr (minimal j (mem_filter.mpr ⟨mem_univ _,nf⟩)))] at sd
    linarith
  by_cases singleton: ∀ j, f j ≠ 0 → j=l
  · obtain ⟨T,bt,st,hit⟩ := single_tip x f m L u l t layers sole sep root sum count mom arm w
      nz singleton large tl tu
    refine ⟨T,bt,st,fun i => ?_⟩
    obtain ⟨j,hj⟩ := hit i
    rw [shift] at hj
    exact ⟨j,by linarith only [hj,hq]⟩
  push Not at singleton
  obtain ⟨r,nr,ne⟩ := singleton
  have xl: x l ≤ 1/2 := by
    have aa := (arm r).2.2.2.2 nr
    have hr: x r ≤ 3/2 := by
      apply le_of_mul_le_mul_left _ (show 0 < f r by linarith only [aa.1])
      linarith only [(arm r).2.2.2.1,(abs_le.mp (show |f r*x r-m r| ≤ f r/2-1/2 by
        exact le_sub_iff_add_le.mpr aa.2)).2]
    linarith only [apart r nr ne,hr]
  rcases le_total (N*t) (3/4*((N:ℝ)-1)) with small|big
  · obtain ⟨T,bt,st,hit⟩ := mid_base x f m L u l t layers sole sep root sum count mom arm w
      nz xl apart size tl.le small
    apply three_finish S size
    refine ⟨T,bt,st,fun i => ?_⟩
    obtain ⟨j,hj⟩ := hit i
    rw [shift] at hj
    exact ⟨j,by linarith only [hj,hq]⟩
  have cut: N*t ≤ N-1 := by
    have ht := (arm l).2.2.2.2 nz
    have lo: m l+1/2 ≤ f l := by
      have hh := ht.2
      change |f l*x l-m l|+1/2 ≤ f l/2 at hh
      linarith only [hh,neg_le_abs (f l*x l-m l),mul_le_mul_of_nonneg_left xl (arm l).1]
    have cm := sum_le_sum (s := univ.erase l) (fun i _ => (arm i).2.2.2.1)
    rw [←sum_erase_add _ _ (mem_univ l)] at count mom
    linarith only [cm,lo,count,mom]
  exact upper_three S hs one u lu q hq zero lifted t (by unfold t; ring) size big cut

/-- Eliminate s and the support endpoint g. Keeping the full row
width in this estimate is useful for short rows and small n. -/
lemma sharp_loss (r n s g k e:ℝ) (pr: 2 ≤ r)
    (pn: 0 < n) (ps: 0 ≤ s) (gg: g ≤ 1) (load: s*(1-g) ≤ n*k)
    (edge: r*k+g ≤ e) (far: (n+r)*k+1/2-s ≤ e) :
    0 ≤ e ∧ 2*r*(n+r) ≤ (n*e+3*r/2)^2 := by
  have kn: 0 ≤ k := nonneg_of_mul_nonneg_right
    ((mul_nonneg ps (sub_nonneg.mpr gg)).trans load) pn
  let d := e-r*k
  have rp: 0 < r := by linarith
  have md: 1/2 ≤ (1+s)*d := by
    unfold d
    linarith only [load,far,mul_le_mul_of_nonneg_left edge ps]
  have dp: 0 < d := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) md) (by linarith)
  have dn: d ≤ e := sub_le_self _ (mul_nonneg rp.le kn)
  refine ⟨dp.le.trans dn,?_⟩
  have reach: r*s*(1-d) ≤ r*(n*k) :=
    mul_assoc r s (1-d) |>.le.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (show 1-d ≤ 1-g by unfold d;linarith) ps).trans load) rp.le)
  by_cases high: 1 ≤ e
  · have ne := le_mul_of_one_le_right pn.le high
    linarith only [sq_nonneg (n+r/2),mul_nonneg (sub_nonneg.mpr ne)
      (show 0 ≤ n*e+n+3*r by linarith)]
  have ord: r*s ≤ n := by
    by_contra! h
    have low := mul_lt_mul_of_pos_right h (show 0 < 1-d by linarith)
    unfold d at low reach
    linarith only [low,reach,mul_nonneg pn.le (sub_nonneg.mpr (le_of_not_ge high))]
  have hh: r*s+(n-r*s)*d ≤ n*e := by
    unfold d at reach ⊢
    linarith only [reach]
  have pay: n+r ≤ 2*(1+s)*(n*e-r*s+r/2) := by
    linarith only [mul_le_mul_of_nonneg_left md (sub_nonneg.mpr ord),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+s by linarith)]
  linarith only [mul_le_mul_of_nonneg_left pay rp.le,sq_nonneg (n*e+3*r/2-2*r*(1+s))]

lemma sharp_two (n e:ℝ) (size: 8 ≤ n) (ep: 0 ≤ e)
    (sq: 2*2*(n+2) ≤ (n*e+3*2/2)^2) :
    2-e ≤ (n+2)*((2-2/n)/(n+3)) := by
  have pos: 0 < n := by linarith
  have h: 0 ≤ n-8 := by linarith
  have large: (7*n+13)^2 ≤ 4*(n+2)*(n+3)^2 := by
    linarith only [show 0 ≤ 4*(n-8)^3+79*(n-8)^2+398*(n-8)+79 by positivity]
  have q: 7*n+13 ≤ (n*e+3)*(n+3) := by
    by_contra! bad
    linarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg (n+3)),large,
      mul_pos (sub_pos.mpr bad) (show 0 < 7*n+13+(n*e+3)*(n+3) by positivity)]
  field_simp
  linarith only [q]

lemma sharp_three (n e:ℝ) (size: 9 ≤ n) (ep: 0 ≤ e)
    (sq: 2*3*(n+3) ≤ (n*e+3*3/2)^2) :
    3-e ≤ (n+3)*((3-2/n)/(n+4)) := by
  have pos: 0 < n := by linarith
  have h: 0 ≤ n-9 := by linarith
  have large: (19*n+48)^2 ≤ 24*(n+3)*(n+4)^2 := by
    linarith only [show 0 ≤ 24*(n-9)^3+551*(n-9)^2+3222*(n-9)+711 by positivity]
  have q: 19*n+48 ≤ (2*n*e+9)*(n+4) := by
    by_contra! bad
    linarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg (n+4)),large,
      mul_pos (sub_pos.mpr bad) (show 0 < 19*n+48+(2*n*e+9)*(n+4) by positivity)]
  field_simp
  linarith only [q]

set_option maxHeartbeats 2600000 in
/-- The estimate by a square for two supports extends to the whole
row. The last two supports suffice to bound the moment, even when
the other supports carry substantial loads. -/
lemma fine_row (L: Fin N → ℕ) (x: Fin N → ℝ) (u: Fin N)
    (f m: Fin N → Option (Fin N) → ℝ)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ j, f j (some i))
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (inc: ∀ i j, |m j (some i)-f j (some i)*x i| ≤ f j (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ j, (m j (some i)-f j (some i)*x i)) = 0)
    (sep: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (cap: ∀ i, m i none ≤ f i none/2)
    (bottom: L u=1) (right: ∀ i, L i=1 → i ≠ u → x i+1 ≤ x u) :
    let T := (univ.filter fun i => L i=1).erase u
    let r := (T.card:ℝ)+1
    let n := (∑ i, f i none)-T.card
    let A := (∑ i, if L i=0 then 0 else x i)-∑ i ∈ T, x i
    let C := ∑ i, max (m i none) (-(f i none/2))
    2 ≤ r → 0 < n → ∀ P:ℝ, C ≤ (n+r)*P →
    let e := r+(n+r)*(P-A/n)
    0 ≤ e ∧ 2*r*(n+r) ≤ (n*e+3*r/2)^2 := by
  intro T r n A C hr hn P pay
  have large: 0 < T.card := by
    have hh: (0:ℝ) < T.card := by unfold r at hr;linarith
    exact_mod_cast hh
  obtain ⟨l,hl,maxl⟩ := exists_max_image T x (card_pos.mp large)
  have act (i) (hi: i ∈ T) := (mem_filter.mp (mem_erase.mp hi).2).2
  have term (i) (hi: i ∈ T) := (terminal_limb L f m x i ct mass out inc eq (act i hi)).2.2
  have arm := (terminal_limb L f m x u ct mass out inc eq bottom).2.2.1
  have zm (i) (hi: i ∉ T) (ne: i ≠ u): f i none = 0 ∧ m i none = 0 := by
    have nf: f i none = 0 := by
      by_contra ng
      exact hi (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,((ct i none).2 ng).1⟩⟩)
    exact ⟨nf,by simpa [nf] using out i none⟩
  have total (b: Fin N → ℝ) (z: ∀ i, i ∉ T → i ≠ u → b i=0) :
      ∑ i, b i = b u+∑ i ∈ T, b i := by
    rw [← sum_subset (subset_univ (insert u T)) (fun i _ h => z i
      (fun hi => h (mem_insert_of_mem hi)) (fun e => h (mem_insert.mpr (Or.inl e))))]
    exact sum_insert (notMem_erase _ _)
  have fsum := total (fun i => f i none) (fun i hi ne => (zm i hi ne).1)
  have msum := total (fun i => m i none) (fun i hi ne => (zm i hi ne).2)
  have paid := total (fun i => max (m i none) (-(f i none/2)))
    (fun i hi ne => by simp [(zm i hi ne).1,(zm i hi ne).2])
  have e: A=m u none+∑ i ∈ T, (m i none-x i) := by
    unfold A
    rw [← moments_total L x f m mass eq,msum,sum_sub_distrib,add_sub_assoc]
  let Q := m u none/f u none
  let b := x l+1/2
  let s := n-f u none
  let t := A/n
  let y := Q-1
  have pos: 0 < n := by linarith
  have pq: 0 < f u none := by linarith
  have qm: f u none*Q=m u none := mul_div_cancel₀ _ pq.ne'
  have qb: b ≤ Q := (le_div_iff₀ pq).mpr (by
    unfold b
    linarith only [(abs_le.mp (out u none)).2,mul_le_mul_of_nonneg_right
      (right l (act l hl) (mem_erase.mp hl).1) pq.le])
  have qc: Q ≤ 1/2 := (div_le_iff₀ pq).mpr (by linarith only [cap u])
  have ts: n*t=A := mul_div_cancel₀ _ pos.ne'
  have sumf: (∑ i ∈ T, f i none)=s+T.card := by unfold s n;linarith only [fsum]
  have sums: (∑ i ∈ T, (f i none-1))=s := by
    rw [sum_sub_distrib,sumf,sum_const,nsmul_eq_mul,mul_one,add_sub_cancel_right]
  have sn: 0 ≤ s := sums ▸ sum_nonneg (s := T) (fun i hi => sub_nonneg.mpr (term i hi).1)
  have bd: s*(Q-b) ≤ n*(Q-t) := by
    have bound := sum_le_sum (s := T) (fun i hi =>
      show m i none-x i ≤ (f i none-1)*b by
        have lo: x i+1/2 ≤ b := add_le_add_left (maxl i hi) _
        linarith only [(term i hi).2,mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr (term i hi).1)])
    rw [← sum_mul,sums] at bound
    linarith only [ts,e,qm,bound,show s*Q=n*Q-f u none*Q by unfold s;ring]
  let Z := fun i => max (m i none) (-(f i none/2))
  have charge: C=Z u+∑ i ∈ T, Z i := paid
  have bottomCost (i): f i none*y ≤ Z i :=
    le_trans (by unfold y;linarith only [mul_le_mul_of_nonneg_left qc (ct i none).1])
      (le_max_right _ _)
  have one: (n+r)*y+f u none+1/2 ≤ C := by
    have h := sum_le_sum (s := T) (fun i _ => bottomCost i)
    rw [←sum_mul,sumf] at h
    have z: m u none ≤ Z u := le_max_left _ _
    unfold r
    unfold y s at h
    unfold y
    linarith only [qc,h,z,qm,charge]
  have edge: A+b+(r-1)*y ≤ C := by
    have h := sum_le_sum (s := T) (fun i hi =>
      show m i none-x i+y ≤ Z i + (if i=l then 1/2+y-b else 0) by
        split
        · next h =>
          subst i
          unfold b
          linarith only [show m l none ≤ Z l from le_max_left _ _]
        next ne =>
          have dis := sep i l ne (by rw [act i hi]; decide) ((act i hi).trans (act l hl).symm)
          rw [abs_of_nonpos (sub_nonpos.mpr (maxl i hi))] at dis
          have low: x i+1/2 ≤ y := by unfold b at qb;unfold y;linarith
          linarith only [(term i hi).2,bottomCost i,
            mul_le_mul_of_nonneg_left low (sub_nonneg.mpr (term i hi).1)])
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,sum_ite_eq',if_pos hl] at h
    have z: m u none ≤ Z u := le_max_left _ _
    unfold r
    have neg: 1/2+y ≤ 0 := by unfold y;linarith
    linarith only [neg,z,e,h,charge]
  apply sharp_loss r n s (b+1-Q) (Q-t) _ hr hn sn (by linarith)
  · linarith only [bd]
  · unfold y at edge
    linarith only [ts,edge,pay]
  unfold y at one
  unfold s
  linarith only [one,pay]

lemma charge_four (n t P:ℝ) (size: 47 ≤ n) (pay: 5 ≤ n*(4+(n+4)*(P-t))) :
    t-P ≤ (321/80)/(n+5) := by
  have pos: 0 < n := by linarith
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < n*(n+4) by positivity)
  linarith only [mul_le_mul_of_nonneg_left pay (show 0 ≤ n+5 by positivity),size,sq_nonneg n]

lemma fine_price (h:ℕ → ℝ)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k))
    (n r:ℕ) (large: r=2 ∧ 8 ≤ n ∨ r=3 ∧ 9 ≤ n ∨ r=4 ∧ 47 ≤ n)
    (X A:ℝ)
    (debit :
       let e := (r:ℝ)+(n+r)*(X-h (n+r+1)-A/n)
       0 ≤ e ∧ 2*r*(n+r) ≤ (n*e+3*r/2)^2) :
    A ≤ n*(X-h n) := by
  have pos: 0 < n := by omega
  have rn: (0:ℝ) < n := by exact_mod_cast pos
  rw [← div_le_iff₀' rn]
  rcases large with ⟨rfl,hn⟩|⟨rfl,hn⟩|⟨rfl,hn⟩
  · push_cast at debit
    have gg := grow n 3 pos _ (fun S b o => three_boost S b o hn)
    have low := sharp_two n _ (by exact_mod_cast hn) debit.1 debit.2
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left gg (show (0:ℝ) ≤ n+2 by positivity),low]
  · push_cast at debit
    have gg := grow n 4 pos _ (fun S b o => four_boost S b o (by omega))
    have low := sharp_three n _ (by exact_mod_cast hn) debit.1 debit.2
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+3 by positivity)
    linarith only [mul_le_mul_of_nonneg_left gg (show (0:ℝ) ≤ n+3 by positivity),low]
  push_cast at debit
  have gg := grow n 5 pos _ (fun S b o => shelf5 S b o hn)
  have size: 47 ≤ (n:ℝ) := by exact_mod_cast hn
  have sq (e:ℝ) (p: 0 ≤ e) (l: 2*4*(n+4) ≤ (n*e+3*4/2)^2): 5 ≤ n*e := by
    by_contra! h
    linarith only [l,size,mul_pos (sub_pos.mpr h) (show 0 < n*e+17 by positivity)]
  have low := charge_four n _ _ size (sq _ debit.1 debit.2)
  linarith only [gg,low]

set_option maxHeartbeats 2200000 in
/-- A common unit interval in the second row lets us attach a base
no further right than the rightmost old support. -/
lemma higher_mean (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (r i: Fin N) (Z:ℝ)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ j, f j (some i))
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (inc: ∀ i j, |m j (some i)-f j (some i)*x i| ≤ f j (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ j, (m j (some i)-f j (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (lr: L r=1) (right: ∀ j, L j=1 → j ≠ r → x j+1 ≤ x r) (live: 1 < L i)
    (h:ℕ → ℝ)
    (upper: ∀ n (S: Stack n) (i: Fin n), IsBalanced S → HasSingleBase S → S.x i < h n)
    (span: ∀ j, L j=2 →
      (∑ k, f j k)*Z ≤ (∑ k, m j k) ∧ (∑ k, m j k) ≤ (∑ k, f j k)*(Z+1)) :
    let T := (univ.filter fun k => L k=1).erase r
    let n := N-(univ.filter fun j => L j=0).card-T.card
    0 < n ∧ n*(x i-h n) < (∑ k, if L k=0 then 0 else x k)-∑ k ∈ T, x k := by
  intro T n
  have rim (j) (h: L j=L r) := right j (h.trans lr)
  let a := x r-1/2
  let z := min Z a
  let A := univ.filter (fun j => 1 < L j)
  let K := fun j => if j ∈ A then L j-2+1 else if j ∈ A then 1 else 0
  have within (j): j ∈ A ↔ 1 < L j := by simp [A]
  have la (j) (h: j ∈ A): 2 ≤ L j := (within j).mp h
  have closed (j k) (h: 2 ≤ L k) (nz: f j (some k) ≠ 0): j ∈ A ↔ k ∈ A := by
    have e: L j=L k+1 := ((ct j _).2 nz).1
    rw [within,within];omega
  obtain ⟨g,y,w,old,_,gc,gm,go,gi,ge,ga,gw,gy⟩ :=
    mask L f m x 2 A A z ct mass out inc eq apart (by decide) la closed
  have member: i ∈ A := (within _).mpr live
  have active: 0 < K i := by simp [K,member]
  have val (j): g j none=(if L j=2 then ∑ k, f j k else 0) ∧
      y j none=(if L j=2 then ∑ k, m j k else 0) := by
    simp only [gy,gw,within]
    by_cases h: 1 < L j
    · simp [h]
    simp [h,show L j ≠ 2 by omega]
  have bound := (next_price L f m x r ct out inc rim (by omega)).1
  rw [lr] at bound
  have arms (j): g j none*z ≤ y j none ∧ y j none ≤ g j none*(z+1) := by
    rw [(val j).1,(val j).2]
    by_cases h: L j=2
    · rw [if_pos h,if_pos h]
      have nn := sum_nonneg (s := univ) (fun k _ => (ct j k).1)
      refine ⟨(mul_le_mul_of_nonneg_left (min_le_left Z a) nn).trans (span j h).1,?_⟩
      rcases le_total Z a with l|l
      · rw [show z=Z from min_eq_left l];exact (span j h).2
      rw [show z=a from min_eq_right l];exact bound j h
    simp [h]
  have m: r ∈ univ.filter (fun j => L j=1) := mem_filter.mpr ⟨mem_univ _,lr⟩
  have number: A.card+(T.card+1)=N-(univ.filter fun j => L j=0).card := by
    have sa: Disjoint A (univ.filter fun j => L j=1) :=
      disjoint_left.mpr (by intro j hj hk;have := la j hj;have := (mem_filter.mp hk).2;omega)
    have all: A ∪ (univ.filter fun j => L j=1)=(univ.filter fun j => L j=0)ᶜ := by
      ext k
      simp only [mem_union,within,mem_filter,mem_univ,true_and,mem_compl]
      omega
    rw [show T.card+1=(univ.filter fun j => L j=1).card from card_erase_add_one m,
      ← card_union_of_disjoint sa,all,card_compl,Fintype.card_fin]
  have np: 0 < n := by unfold n;omega
  have nq: 0 < (n:ℝ) := by exact_mod_cast np
  have count: N-(univ.filter fun j => K j=0).card+1=n := by
    have same: (univ.filter fun j => K j=0) = Aᶜ := by
      ext j;by_cases b: j ∈ A <;> simp [K,b]
    rw [same,card_compl,Fintype.card_fin]
    unfold n
    omega
  have sn: 1+∑ j, g j none=(n:ℝ) := by
    rw [size_force K g gm,add_comm 1,← Nat.cast_succ,Nat.succ_eq_add_one,count]
  have cap (j): |y j none-g j none*(z+1/2)| ≤ g j none/2 := by
    rw [abs_le]
    constructor <;> linarith only [(arms j).1,(arms j).2]
  let P := (z+1/2+∑ j, y j none)/(n:ℝ)
  have pay: z+1/2+(∑ j, y j none) = (1+∑ j, g j none)*P := by
    rw [sn,mul_div_cancel₀ _ nq.ne']
  have got := pack_one K g y w i (z+1/2) P gc gm go gi ge ga active cap pay.le
  dsimp only at got
  rw [count,old i member] at got
  obtain ⟨S,j,bs,os,hj⟩ := got
  have hi := mul_lt_mul_of_pos_left (show x i-h n < P by linarith only [hj,upper n S j bs os]) nq
  have oldsum: (∑ j, y j none) = ∑ j ∈ A, x j := by
    rw [moments_total K w g y gm ge,show A = univ.filter (fun j => 1<L j) from rfl,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h: j ∈ A
    · simp [K,h,(within j).mp h,old j h]
    simp [K,h,mt (within j).mpr h]
  have total: (∑ j, if L j=0 then 0 else x j) = (∑ j ∈ A, x j)+∑ j ∈ T, x j+x r := by
    rw [add_assoc,show (∑ j ∈ T, x j)+x r = ∑ j ∈ univ.filter (fun j => L j=1), x j
      from sum_erase_add _ _ m]
    unfold A
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> first | omega | simp
  rw [sn,oldsum] at pay
  have zl: z ≤ x r-1/2 := min_le_right _ _
  exact ⟨np,by linarith only [hi,pay,total,zl]⟩

set_option maxHeartbeats 3200000 in
/-- A pressure obstruction one row higher. -/
lemma fine_span (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (i: Fin N)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ j, f j (some i))
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (inc: ∀ i j, |m j (some i)-f j (some i)*x i| ≤ f j (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ j, (m j (some i)-f j (some i)*x i)) = 0)
    (apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (cap: ∀ i, m i none ≤ f i none/2)
    (live: 1 < L i)
    (h:ℕ → ℝ)
    (upper: ∀ n (S: Stack n) (i: Fin n), IsBalanced S → HasSingleBase S → S.x i < h n)
    (grow: ∀ n k:ℕ, 0 < n → ∀ g:ℝ, (∀ S: Stack n, IsBalanced S → HasSingleBase S →
      ∃ T: Stack (n+k), IsBalanced T ∧ HasSingleBase T ∧
        ∀ i, ∃ j, S.x i+g ≤ T.x j) → h n+g ≤ h (n+k)) :
    let R := univ.filter (fun j => L j=1)
    let k := N-(univ.filter fun i => L i=0).card
    2 ≤ R.card →
    ∑ j, max (m j none) (-(f j none/2)) ≤ ((k:ℝ)+1)*(x i-h (k+2)) →
    (R.card=2 ∧ 9 ≤ k ∨ 380 ≤ k ∨ R.card=3 ∧ 11 ≤ k ∨ R.card=4 ∧ 50 ≤ k) →
    ∀ (a b: Fin N → Option (Fin N) → ℝ) (z:ℝ),
      (∀ i j, 0 ≤ a i j ∧ (a i j ≠ 0 →
        L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
      (∀ i, ∑ j, a i j = (if L i = 0 then 0 else 1) + ∑ j, a j (some i)) ∧
      (∀ i j, |a i j*x i-b i j| ≤ a i j/2) ∧
      (∀ i j, |b j (some i)-a j (some i)*x i| ≤ a j (some i)/2) ∧
      (∀ i, (∑ j, (a i j*x i-b i j)) + (∑ j, (b j (some i)-a j (some i)*x i)) = 0) →
      ∃ j, L j=2 ∧ (∑ l, a j l)/2 < |(∑ l, b j l)-(∑ l, a j l)*z| := by
  intro R k two fee large a b z ok
  obtain ⟨ca,wa,oa,ia,ea⟩ := ok
  by_contra! fit
  have span (j) (hj: L j=2): (∑ l, a j l)*(z-1/2) ≤ (∑ l, b j l) ∧
      (∑ l, b j l) ≤ (∑ l, a j l)*(z-1/2+1) := by
    obtain ⟨le,ge⟩ := abs_le.mp (fit j hj)
    constructor <;> linarith only [le,ge]
  obtain ⟨r,hr,right⟩ := exists_max_image R x (card_pos.mp (by omega))
  have lr := (mem_filter.mp hr).2
  have rim (j) (hj: L j=1) (ne: j ≠ r): x j+1 ≤ x r := by
    have low := right j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    have far := apart j r ne (by omega) (hj.trans lr.symm)
    rw [abs_of_nonpos (sub_nonpos.mpr low)] at far
    linarith only [far]
  let T := R.erase r
  let n := k-T.card
  have hc: T.card+1=R.card := card_erase_add_one hr
  have ct': (T.card:ℝ)+1=R.card := by exact_mod_cast hc
  obtain ⟨hn,miss⟩ := higher_mean L a b x r i _ ca wa oa ia ea apart lr rim live h upper span
  change 0<n at hn
  have count: k=n+T.card := by unfold n at hn ⊢;omega
  let A := (∑ j, if L j=0 then 0 else x j)-∑ j ∈ T, x j
  have num: (∑ j, f j none)=(n:ℝ)+T.card := by
    rw [size_force L f mass,← Nat.cast_add]
    exact congrArg Nat.cast count
  have price: (∑ j, max (m j none) (-(f j none/2))) ≤
      ((n:ℝ)+R.card)*(x i-h (n+R.card+1)) := by
    rw [show (n:ℝ)+R.card=k+1 by rw [count,Nat.cast_add];linarith only [ct'],
      show n+R.card+1=k+2 by omega]
    exact fee
  change n*(x i-h n)<A at miss
  by_cases many: 4 ≤ R.card ∧ 382 ≤ n+R.card+1
  · have cost := row_loss L x r f m ct mass out inc eq apart cap lr rim
    change A ≤ ((∑ j, f j none)-(T.card:ℝ))/2 ∧ A-((T.card:ℝ)+1)/2 ≤ _ at cost
    rw [ct',num,add_sub_cancel_right] at cost
    have bound := wide h grow n R.card hn many.1 many.2 A (x i) _ cost.1 cost.2 price
    exact miss.not_ge ((le_add_of_nonneg_right (by positivity)).trans bound)
  have short: R.card=2 ∧ 8 ≤ n ∨ R.card=3 ∧ 9 ≤ n ∨ R.card=4 ∧ 47 ≤ n := by omega
  have hh: (0:ℝ) < n := by exact_mod_cast hn
  have size: (2:ℝ) ≤ (T.card:ℝ)+1 := by rw [ct'];exact_mod_cast (show 2 ≤ R.card by omega)
  have bound := fine_row L x r f m ct mass out inc eq apart cap lr rim size
  rw [num,add_sub_cancel_right,ct'] at bound
  exact miss.not_ge (fine_price h grow n R.card short (x i) A (bound hh _ price))

set_option maxHeartbeats 2600000 in
/-- Two unloaded terminals can be replaced by a single column
without increasing the charge or the number of active blocks. -/
lemma aside (L: Fin N → ℕ) (f m: Fin N → Option (Fin N) → ℝ)
    (x: Fin N → ℝ) (u a b: Fin N) (ne: a ≠ b)
    (fa: f a none=1) (fb: f b none=1) (live: 1 < L u)
    (ct: ∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j)))
    (mass: ∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ j, f j (some i))
    (out: ∀ i j, |f i j*x i-m i j| ≤ f i j/2)
    (inc: ∀ i j, |m j (some i)-f j (some i)*x i| ≤ f j (some i)/2)
    (eq: ∀ i, (∑ j, (f i j*x i-m i j)) + (∑ j, (m j (some i)-f j (some i)*x i)) = 0)
    (sep: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j|)
    (cap: ∀ i, m i none ≤ f i none/2) :
    ∃ (K: Fin N → ℕ) (g z: Fin N → Option (Fin N) → ℝ) (y: Fin N → ℝ),
      K u=L u ∧ y u=x u ∧
      (univ.filter fun i => K i=0)=(univ.filter fun i => L i=0) ∧
      (univ.filter fun i => K i=1).card < (univ.filter fun i => L i=1).card ∧
      (∀ i j, 0 ≤ g i j ∧ (g i j ≠ 0 →
        K i = supportLayer K j + 1 ∧ (j = none ∨ 0 < supportLayer K j))) ∧
      (∀ i, ∑ j, g i j = (if K i = 0 then 0 else 1) + ∑ j, g j (some i)) ∧
      (∀ i j, |g i j*y i-z i j| ≤ g i j/2) ∧
      (∀ i j, |z j (some i)-g j (some i)*y i| ≤ g j (some i)/2) ∧
      (∀ i, (∑ j, (g i j*y i-z i j)) + (∑ j, (z j (some i)-g j (some i)*y i)) = 0) ∧
      (∀ i j, i ≠ j → 0 < K i → K i = K j → 1 ≤ |y i-y j|) ∧
      (∀ i, z i none ≤ g i none/2) ∧
      (∑ i, max (z i none) (-(g i none/2))) ≤ ∑ i, max (m i none) (-(f i none/2)) := by
  obtain ⟨l,hl⟩ := (univ.image x).bddBelow
  let c := min l 0-1
  have far (i): c+1 ≤ x i := (sub_add_cancel _ _).le.trans
    ((min_le_left l 0).trans (hl (mem_image_of_mem x (mem_univ i))))
  have low: c ≤ -1 := by unfold c;linarith only [min_le_right l 0]
  let S: Finset (Fin N) := {a,b}
  let K := fun i => if i=a then 2 else L i
  let y := fun i => if i ∈ S then c else x i
  let g := fun i j => if i ∈ S then
    (if i=a then if j=some b then (1:ℝ) else 0 else if j=none then 2 else 0) else f i j
  let z := fun i j => if i ∈ S then g i j*c else m i j
  have ids (i): i ∈ S ↔ i=a ∨ i=b := by simp [S]
  have level (i) (hi: i ∈ S): L i=1 := by
    have e: f i none=1 := by rcases (ids i).mp hi with rfl|rfl <;> assumption
    exact ((ct i none).2 (by rw [e];norm_num)).1
  have ha := level a ((ids a).mpr (Or.inl rfl))
  have hb := level b ((ids b).mpr (Or.inr rfl))
  have old (i) (hi: i ∈ S) (j): f i (some j)=0 := by
    by_contra ng
    obtain ⟨e,q⟩ := (ct _ _).2 ng
    simp [supportLayer,level i hi] at e q
    omega
  have off (i) (hi: i ∈ S) (j): f j (some i)=0 := by
    have h := mass i
    have e: f i none=1 := by rcases (ids i).mp hi with rfl|rfl <;> assumption
    rw [Fintype.sum_option,e,level i hi] at h
    simp only [old i hi,sum_const_zero,one_ne_zero,if_false,add_zero] at h
    exact (sum_eq_zero_iff_of_nonneg (fun k _ => (ct k (some i)).1)).mp
      (show (∑ k, f k (some i))=0 by linarith) j (mem_univ j)
  have oldK (i) (hi: i ∉ S): K i=L i := if_neg (fun e => hi ((ids i).mpr (Or.inl e)))
  have add (i j): g i (some j)=f i (some j)+(if i=a ∧ j=b then 1 else 0) := by
    by_cases h: i ∈ S
    · by_cases eqi: i=a
      · subst i;simp [g,h,old _ h]
      simp [g,h,old i h,eqi]
    have na: i ≠ a := fun e => h ((ids i).mpr (Or.inl e))
    simp [g,h,na]
  have same (i j) :
      z j (some i)-g j (some i)*y i=m j (some i)-f j (some i)*x i := by
    by_cases h: i ∈ S
    · have h0 := off i h j
      have m0: m j (some i)=0 := by simpa [h0] using out j (some i)
      by_cases hj: j ∈ S
      · simp [z,hj,y,h,h0,m0]
      simp [z,hj,g,h0]
    by_cases hj: j ∈ S
    · have h0 := old j hj i
      have m0: m j (some i)=0 := by simpa [h0] using out j (some i)
      have no: i ≠ b := fun e => h ((ids i).mpr (Or.inr e))
      simp [z,hj,add,h0,m0,no]
    simp [z,g,hj,y,h]
  have active: u ∉ S := fun h => live.ne (level u h).symm
  refine ⟨K,g,z,y,oldK u active,if_neg active,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · ext i
    by_cases e: i=a
    · subst i;simp [K,ha]
    simp [K,e]
  · apply card_lt_card
    refine ⟨fun i hi => ?_,fun h => ?_⟩
    · simp only [mem_filter,mem_univ,true_and,K] at hi ⊢
      split at hi <;> first | contradiction | assumption
    have := h (mem_filter.mpr ⟨mem_univ a,ha⟩)
    simp [K] at this
  · intro i j
    by_cases hi: i ∈ S
    · rcases (ids i).mp hi with rfl|rfl
      · cases j with
        | none => simp [g,hi]
        | some j =>
          by_cases hj: j=b
          · subst j
            simp [g,hi,K,supportLayer,hb,ne.symm]
          simp [g,hi,hj]
      cases j <;> simp [g,hi,K,supportLayer,hb,ne.symm]
    rw [show g i j=f i j from if_neg hi]
    refine ⟨(ct i j).1,fun nz => ?_⟩
    rw [oldK i hi]
    cases j with
    | none => exact (ct _ _).2 nz
    | some j =>
      have nj: j ∉ S := fun hj => nz (off j hj i)
      simp only [supportLayer,oldK j nj]
      exact (ct _ _).2 nz
  · intro i
    rw [Fintype.sum_option]
    have extra: ∑ j, g j (some i)=(∑ j, f j (some i))+(if i=b then 1 else 0) := by
      simp only [add,sum_add_distrib,ite_and,sum_ite_eq',mem_univ,ite_true]
    rw [extra]
    by_cases hi: i ∈ S
    · rcases (ids i).mp hi with rfl|rfl <;> simp [g,hi,K,off _ hi,ne,ne.symm,hb]
      norm_num
    have nb: i ≠ b := fun e => hi ((ids i).mpr (Or.inr e))
    simpa [g,hi,oldK i hi,nb] using (show f i none+(∑ j,f i (some j))=_ by
      simpa only [Fintype.sum_option] using mass i)
  · intro i j
    by_cases hi: i ∈ S
    · simp only [y,if_pos hi,z,sub_self,abs_zero]
      unfold g;split_ifs <;> norm_num
    simpa only [g,z,y,if_neg hi] using out i j
  · intro i j
    rw [same,add]
    exact (inc i j).trans (by split <;> linarith)
  · intro i
    simp only [same]
    by_cases hi: i ∈ S
    · have mz (j): m j (some i)=0 := by simpa [off i hi] using out j (some i)
      simp [y,z,hi,off i hi,mz]
    simpa only [g,z,y,if_neg hi] using eq i
  · intro i j e p q
    by_cases hi: i ∈ S <;> by_cases hj: j ∈ S
    · rcases (ids i).mp hi with rfl|rfl <;> rcases (ids j).mp hj with rfl|rfl <;>
        first | exact (e rfl).elim | simp [K,ne.symm,hb] at q
    · rw [show y i=c from if_pos hi,show y j=x j from if_neg hj,abs_sub_comm]
      exact (by linarith only [far j]: 1 ≤ x j-c).trans (le_abs_self _)
    · rw [show y j=c from if_pos hj,show y i=x i from if_neg hi]
      exact (by linarith only [far i]: 1 ≤ x i-c).trans (le_abs_self _)
    rw [oldK i hi] at p q
    rw [oldK j hj] at q
    simpa only [y,if_neg hi,if_neg hj] using sep i j e p q
  · intro i
    by_cases h: i ∈ S
    · rcases (ids i).mp h with rfl|rfl <;> simp [z,g,h,ne.symm];linarith
    simpa only [z,g,if_neg h] using cap i
  have sub: ∑ i ∈ S, max (z i none) (-(g i none/2)) ≤
      ∑ i ∈ S, max (m i none) (-(f i none/2)) := by
    rw [show S={a,b} from rfl,sum_pair ne,sum_pair ne]
    simp only [z,g,ids,or_true,true_or,ne.symm,if_false,if_true,reduceCtorEq,zero_mul,fa,fb]
    rw [max_eq_right (by norm_num),max_eq_right (by linarith)]
    linarith only [le_max_right (m a none) (-(1/2)),le_max_right (m b none) (-(1/2))]
  rw [← sum_add_sum_compl S,← sum_add_sum_compl S (fun i => max (m i none) (-(f i none/2)))]
  exact add_le_add sub (sum_le_sum (fun i hi => by
    have no := mem_compl.mp hi
    simp [g,z,no]))

end BeamDual

open BeamDual

set_option maxHeartbeats 2100000 in
lemma combine (first: H1) (second: H2) :
  ∀ (N:ℕ) (extra:ℝ), 0 < extra →
  let h := fun n => sSup {y:ℝ | ∃ (S: Stack n) (i: Fin n), IsBalanced S ∧ HasSingleBase S ∧
    y = S.x i} + extra
  let size := fun L: Fin N → ℕ => N - (univ.filter fun i => L i = 0).card
  let Pass := fun (L: Fin N → ℕ) (R: Fin N → Fin N → Prop)
      (f: Fin N → Option (Fin N) → ℝ) (u: Fin N) =>
    let m := size L + 2
    m ≤ N ∧ 0 < L u ∧
    (∀ i j, i ≠ j → 0 < L i → L i = L j → R i j ∨ R j i) ∧
    (∀ i j, 0 ≤ f i j ∧ (f i j ≠ 0 →
      L i = supportLayer L j + 1 ∧ (j = none ∨ 0 < supportLayer L j))) ∧
    (∀ i, ∑ j, f i j = (if L i = 0 then 0 else 1) + ∑ k, f k (some i)) ∧
    ∀ (a: Fin N → Option (Fin N) → ℝ) (l: Fin N → ℝ) (s: Fin N → Fin N → ℝ) (t:ℝ),
      (∀ i, 0 ≤ a i none) →
      (∀ i j, 0 ≤ s i j ∧ (s i j ≠ 0 → R i j)) → 0 ≤ t →
      (∀ i, (∑ j, f i j * a i j) - (∑ k, f k (some i) * a k (some i)) +
        (∑ j, s i j) - (∑ k, s k i) = if i = u then t else 0) →
      t*h m ≤ (∑ i, ((∑ j, f i j * |a i j-l i|/2) +
        (∑ k, f k (some i) * |a k (some i)-l i|/2) - ∑ j, s i j)) +
        ∑ i, f i none * |a i none-t/(1+∑ j, f j none)|/2
  ∀ L R f u, Pass L R f u → False := by
  intro N extra hg h size Pass L R f u hp
  obtain ⟨upper,grow⟩ := roster4 extra hg
  have harm (i:ℕ) (p: 0 < i) := grow i 1 p _ deeper
  let width := fun L: Fin N → ℕ => (univ.filter fun i => L i = 1).card
  let rank := fun L u => (size L * (N+1) + L u) * (N+1) + width L
  let V := Fin N
  let F := V → Option V → ℝ
  let c := fun j (L: V → ℕ) => (univ.filter fun i => L i = j).card
  let ok := fun (L:V → ℕ) (f m:F) (x:V → ℝ) (u:V) =>
    let M:=1+∑ i, f i none
    2 ≤ c 0 L ∧ 0<L u ∧
    (∀ i j, 0≤f i j ∧ (f i j ≠ 0 →
      L i=supportLayer L j+1 ∧ (j=none ∨ 0<supportLayer L j))) ∧
    (∀ i, ∑ j, f i j=(if L i=0 then 0 else 1)+∑ k, f k (some i)) ∧
    (∀ i j, |f i j*x i-m i j| ≤ f i j/2) ∧
    (∀ i k, |m k (some i)-f k (some i)*x i| ≤ f k (some i)/2) ∧
    (∀ i, (∑ j, (f i j*x i-m i j))+(∑ k, (m k (some i)-f k (some i)*x i))=0) ∧
    (∀ i j, i ≠ j → 0<L i → L i=L j → 1≤|x i-x j|) ∧
    (∀ i, m i none ≤ f i none/2) ∧
    (∑ i, max (m i none) (-(f i none/2))) ≤ M*(x u-(h (N-c 0 L+2)))
  generalize hr: rank L u = n
  induction n using Nat.strong_induction_on generalizing L R f u with
  | h n ih =>
    obtain ⟨room,lu,cmp,contact,mass,pass⟩ := hp
    change size L+2 ≤ N at room
    let D := h (size L+2)
    let M := 1+∑ j, f j none
    obtain ⟨x,m₀,hd₀,order,cap₀,out₀,inc₀,eq₀⟩ :=
      (free_criterion f (fun i j => (contact i j).1) R u D).mp pass
    have apart: ∀ i j, i ≠ j → 0 < L i → L i = L j → 1 ≤ |x i-x j| := by
      intro i j ne pos e
      rcases cmp i j ne pos e with h|h
      · exact le_trans (by linarith only [order i j h]: 1 ≤ -(x i-x j)) (neg_le_abs _)
      exact le_trans (by linarith only [order j i h]: 1 ≤ x i-x j) (le_abs_self _)
    obtain ⟨m,out,inc,eq,better,y,tag,tight⟩ := calm L f m₀ x contact mass out₀ inc₀ eq₀ apart
    have cap (i): m i none ≤ f i none/2 := by
      have all := upper_price (fun i => f i none) (fun i => m₀ i none) (fun i => m i none)
        (1/2) (fun j => by simpa only [mul_one_div] using cap₀ j) (better _)
      simpa only [mul_one_div] using all i
    have hd: (1+∑ j, f j none)*D + (∑ i, max (m i none) (-(f i none/2))) ≤
        (1+∑ j, f j none)*x u := by
      have z := better (-(1/2))
      simp only [mul_neg,mul_one_div] at z
      exact (add_le_add le_rfl z).trans hd₀
    have fy (i): f i none*y i = m i none := by
      by_cases z: f i none = 0
      · simpa [z,eq_comm] using out i none
      rw [tag i z,mul_div_cancel₀ _ z]
    have gap: ∃ i j, f i none ≠ 0 ∧ f j none ≠ 0 ∧
        m j none/f j none+1 < m i none/f i none := by
      by_contra absent
      have short: ∀ i j, f i none ≠ 0 → f j none ≠ 0 →
          m i none/f i none ≤ m j none/f j none+1 := by
        intro i j pi pj
        exact le_of_not_gt fun hg => absent ⟨i,j,pi,pj,hg⟩
      have off: ∀ i, f i none = 0 → m i none = 0 := by
        intro i h
        have z := out i none
        simpa [h] using z
      obtain ⟨c,hc,arm⟩ := move_cap (fun i => f i none) (fun i => m i none)
        (fun i => (contact i none).1) off cap short
      have small: (∑ i, m i none) ≤ (∑ i, max (m i none) (-(f i none/2))) :=
        sum_le_sum fun _ _ => le_max_left _ _
      have fee: c+(∑ i, m i none) ≤ (1+∑ i, f i none)*(x u-D) := by
        linarith only [hd,hc,small]
      obtain ⟨S,j,bal,one,hj⟩ := pack_one L f m x u c (x u-D)
        contact mass out inc eq apart lu arm fee
      have le: h (size L+1) ≤ D := (le_add_of_nonneg_right (by positivity)).trans
        (harm (size L+1) (by omega))
      have high: S.x j < D := (upper _ S j bal one).trans_le le
      linarith only [high,hj]
    obtain ⟨i,j,hi,hj,gap⟩ := gap
    have ne: i ≠ j := by
      intro e
      subst j
      linarith only [gap]
    have two: 2 ≤ width L := one_lt_card.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,((contact i none).2 hi).1⟩,
       j,mem_filter.mpr ⟨mem_univ _,((contact j none).2 hj).1⟩,ne⟩
    by_cases low: L u = 1
    · obtain ⟨S,i,bal,one,le⟩ := close_low_now L f m x u D contact mass cap out inc eq low two hd
      exact (upper _ S i bal one).not_ge le
    have high: 1 < L u := by omega
    by_cases cuts: ∀ (r:ℕ) (S: Finset V) (k:ℕ) (b:ℝ), 0 < r →
        (1 < r ∨ k < size L) → u ∈ S → S.card ≤ k → k ≤ size L →
        (∀ i ∈ S, r ≤ L i) →
        (∀ i j, r ≤ L j → f i (some j) ≠ 0 → (i ∈ S ↔ j ∈ S)) →
        (∀ i ∈ S, L i = r → (∑ j, m i j) ≤ (∑ j, f i j)*(b+1)) →
        (1+(k:ℝ))*(x u-h (k+2)-b) < 1/2+
          (∑ i ∈ S, if L i = r then max ((∑ j, m i j)-(∑ j, f i j)*b) 0 else 0)
    · have good: ok L f m x u := by
        have rm: 2 ≤ c 0 L := by
          change N-c 0 L+2 ≤ N at room
          omega
        refine ⟨rm,lu,contact,mass,out,inc,eq,apart,cap,?_⟩
        change (∑ i, max (m i none) (-(f i none/2))) ≤ M*(x u-D)
        rw [mul_sub]
        exact le_sub_iff_add_le'.mpr hd
      let go := fun (k e:ℕ) (y:ℝ) (v:ℕ) (t:ℝ) (A:Finset V) (d:ℝ) =>
        (∀ i ∈ A, L i=k) ∧
        (∀ i, L i=k → i ∉ A → d ≤ x i-1/2 ∧ y ≤ x i-1/2 ∧ t ≤ x i-1/2) ∧
        (∀ i ∈ A, x i+1/2 ≤ d ∧ y ≤ d ∧ t ≤ d ∧
          ((d ≤ y+1 ∧ d ≤ t+1) ∨ d=x i+1/2)) ∧
        (0<e → y ≤ d ∧ d ≤ y+1) ∧ (0<v → t ≤ d ∧ d ≤ t+1) ∧
        e+A.card=1+v ∧
        e*y+(∑ i ∈ A, ((∑ j, max (m i j) (f i j*y))-
          (∑ j, max (m j (some i)) (f j (some i)*t))))=d-1/2+v*t
      have stall: ∀ (e:ℕ→ℕ) (y:ℕ→ℝ) H, e (H+1)=0 → (∀ i,L i≤H) →
          (∀ j,1≤j → j≤H → ∃ A d, go j (e j) (y j) (e (j+1)) (y (j+1)) A d) →
          let b:=y 1
          let J:=1+e 1+(N-c 0 L)
          (∀ i,m i none≤f i none*(b+1)) →
          J*(x u-h J)<J*b+1/2+∑ i,max (m i none-f i none*b) 0 := by
        intro e y H done top path b J capb
        by_contra! pay
        have size': (J:ℝ) = 1+e 1+∑ i, f i none := by
          rw [size_force L f mass]
          change (J:ℝ) = 1+e 1+↑(size L)
          exact_mod_cast (show J = 1+e 1+size L from rfl)
        obtain ⟨S,bal,one,hit⟩ := walk L f m x H e y (x u-h J) contact mass out inc eq apart
          top size' done capb pay path
        obtain ⟨v,hv⟩ := hit u lu
        exact (upper J S v bal one).not_ge (by linarith only [hv])
      have next: ∃ K g n z v, ok K g n z v ∧ rank K v < rank L u := by
        rcases eq_or_lt_of_le two with eq2|lt
        · have pair (v): L v = 1 ↔ v=i ∨ v=j := by
            let S := univ.filter (fun v => L v = 1)
            have li: L i = 1 := ((contact i none).2 hi).1
            have lj: L j = 1 := ((contact j none).2 hj).1
            have sub: ({i,j}: Finset (Fin N)) ⊆ S := by
              intro t ht
              simp only [mem_insert,mem_singleton] at ht
              rcases ht with rfl|rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
            have same: ({i,j}: Finset (Fin N)) = S := eq_of_subset_of_card_le sub (by
              change width L ≤ _
              simp [← eq2,ne])
            have hv: L v = 1 ↔ v ∈ S := by simp [S]
            rw [hv,← same,mem_insert,mem_singleton]
          have sep: x j+1 ≤ x i := by
            have arm (r) (pr: f r none ≠ 0): |x r-m r none/f r none| ≤ 1/2 := by
              have pos := lt_of_le_of_ne (contact r none).1 (Ne.symm pr)
              apply le_of_mul_le_mul_left _ pos
              rw [← abs_of_pos pos,← abs_mul]
              rw [abs_of_pos pos,mul_sub,mul_div_cancel₀ _ pr,mul_one_div]
              exact out r none
            have li := (pair i).mpr (Or.inl rfl)
            have lj := (pair j).mpr (Or.inr rfl)
            have far := apart i j ne (by omega) (li.trans lj.symm)
            rcases le_total (x i) (x j) with l | l
            · linarith only [gap,(abs_le.mp (arm i hi)).1,(abs_le.mp (arm j hj)).2,l]
            rw [abs_of_nonneg (sub_nonneg.mpr l)] at far
            linarith only [far]
          have pay: (∑ p, max (m p none) (-(f p none/2))) ≤
              ((size L:ℝ)+1)*(x u-D) := by
            rw [size_force L f mass] at hd
            change (1+(size L:ℝ))*D+_ ≤ (1+(size L:ℝ))*x u at hd
            linarith only [hd]
          rcases motion L x i j u f m (x u-D) pair sep apart lu contact mass out inc eq cap pay with
            ⟨S,j,bs,os,hj⟩ | ⟨v,B,A,_,_,beam,base,strict⟩
          · exact ((upper _ S j bs os).not_ge (by change D ≤ _; linarith only [hj])).elim

          have high2 (big: 9 ≤ size L) :=
            fine_span L f m x u contact mass out inc eq apart cap high h upper grow eq2.le pay
              (Or.inl ⟨eq2.symm,big⟩)
          refine (fun alt => ?_) (second N extra hg L f m x u ⟨good.1,lu,⟨contact,mass,out,inc,eq⟩,apart,cap,
            good.2.2.2.2.2.2.2.2.2⟩ eq2.symm high ⟨y,fy,tight⟩ ?_ high2 cuts stall)
          · rcases alt with ⟨K,G,m',z,v,⟨rm,lp,⟨c,w,o,t,e⟩,s,d,hp⟩,lt⟩
            exact ⟨K,G,m',z,v,⟨rm,lp,c,w,o,t,e,s,d,hp⟩,lt⟩
          rintro a b z ⟨c,w,o,t,e⟩
          by_contra! fit
          let W := (size L:ℝ)
          let X := ∑ p, if L p=0 then 0 else x p
          have ok := (pair_metric L x i j a b pair sep c w o e).2.2.2.1 z fit
          have bound := pitch_bound L x i W (X+W-2*v) a b c w o t e B A 1 beam
            (by simpa only [mul_one] using base)
          change (a i none)^2+W*b i none-(X+W)*a i none ≤ 0 at ok
          linarith only [bound,strict,ok,sq_nonneg (a i none-v)]
        by_cases few: ∀ a b, f a none=1 → f b none=1 → a=b
        · refine (fun alt => ?_) (first N extra hg L f m x u
            ⟨good.1,lu,⟨contact,mass,out,inc,eq⟩,apart,cap,good.2.2.2.2.2.2.2.2.2⟩ lt high few ⟨y,fy,tight⟩
            (fun large => fine_span L f m x u contact mass out inc eq apart cap high h upper grow
              (by change 2 ≤ width L;omega) ?_ (Or.inr large)) cuts stall)
          · rcases alt with ⟨K,G,m',z,v,⟨rm,lp,⟨c,w,o,t,e⟩,s,d,hp⟩,lt⟩
            exact ⟨K,G,m',z,v,⟨rm,lp,c,w,o,t,e,s,d,hp⟩,lt⟩
          rw [size_force L f mass] at hd
          change (1+(size L:ℝ))*D+_ ≤ (1+(size L:ℝ))*x u at hd
          change _ ≤ ((size L:ℝ)+1)*(x u-D)
          linarith only [hd]
        push Not at few
        obtain ⟨a,b,ha,hb,ne⟩ := few
        obtain ⟨K,G,z,w,ku,wu,same,narrow,ct,ma,o,t,e,s,d,p⟩ :=
          aside L f m x u a b ne ha hb high contact mass out inc eq apart cap
        have ec: c 0 K=c 0 L := congrArg Finset.card same
        have small: size K=size L := by change N-c 0 K=N-c 0 L;rw [ec]
        have eqf: ∑ i,G i none=∑ i,f i none := by rw [size_force K G ma,size_force L f mass,same]
        refine ⟨K,G,z,w,u,⟨by rw [ec];exact good.1,by rw [ku];exact lu,ct,ma,o,t,e,s,d,?_⟩,?_⟩
        · rw [eqf,wu,ec]
          exact p.trans good.2.2.2.2.2.2.2.2.2
        unfold rank
        rw [small,ku]
        exact Nat.add_lt_add_left narrow _
      obtain ⟨K,G,m',z,v,pk,lt⟩ := next
      obtain ⟨rm,live,phys,ma,out',inc',eq',apart',ends,price⟩ := pk
      let T := fun i j => z i+1 ≤ z j
      have cp: ∀ i j, i ≠ j → 0 < K i → K i = K j → T i j ∨ T j i := by
        intro i j ne pos e
        have h := apart' i j ne pos e
        unfold T
        rcases le_total (z i) (z j) with l | l
        · rw [abs_of_nonpos (sub_nonpos.mpr l)] at h
          left; linarith only [h]
        rw [abs_of_nonneg (sub_nonneg.mpr l)] at h
        right; linarith only [h]
      have passK: Pass K T G v := by
        have bd: c 0 K ≤ N := by simpa [c,V] using card_le_univ (univ.filter fun i => K i = 0)
        change 2 ≤ c 0 K at rm
        have sm: size K+2 ≤ N := by change N-c 0 K+2 ≤ N; omega
        refine ⟨sm,live,cp,phys,ma,?_⟩
        apply (free_criterion G (fun i j => (phys i j).1) T v (h (size K+2))).mpr
        refine ⟨z,m',?_,fun _ _ h => h,ends,out',inc',eq'⟩
        change _ ≤ (1+∑ i, G i none)*(z v-h (size K+2)) at price
        rw [mul_sub] at price
        exact le_sub_iff_add_le'.mp price
      exact ih (rank K v) (lt.trans_eq hr) K T G v passK rfl
    push Not at cuts
    obtain ⟨r,S,k,b,rp,red,us,sk,kl,above,closed,top,pay⟩ := cuts
    obtain ⟨K,T,G,same,ku,low,c,t,ma,p⟩ :=
      remount L f m x r S b u k (h (k+2)) contact mass out inc eq apart rp above closed
        us sk (by omega) top pay
    change size K = k at same
    have pk: Pass K T G u := by
      have rm: size K+2 ≤ N := by omega
      refine ⟨rm,ku,c,t,ma,?_⟩
      intro a l s t ta side tp div
      rw [same]
      exact p a l s t ta side tp div
    have strict: rank K u < rank L u := by
      have wK: width K ≤ N := by simpa [width] using card_le_univ (univ.filter fun i => K i = 1)
      have ru := above u us
      have m1: size K*(N+1) + K u + 1 ≤ size L*(N+1) + L u := by
        rw [same]
        rcases red with gt|lt
        · have := Nat.mul_le_mul_right (N+1) kl
          omega
        have h := Nat.mul_le_mul_right (N+1) (show k+1 ≤ size L by omega)
        rw [Nat.add_mul _ 1,one_mul] at h
        omega
      have m2 := Nat.mul_le_mul_right (N+1) m1
      rw [Nat.add_mul _ 1,one_mul] at m2
      unfold rank
      omega
    exact ih (rank K u) (strict.trans_eq hr) K T G u pk rfl


variable {N:ℕ}

lemma single (first: H1) (second: H2) (hN: 0 < N) (S: Stack N)
    (hs: IsBalanced S) :
    overhang hN S ≤ sSup {y:ℝ | ∃ T: Stack N, IsBalanced T ∧ HasSingleBase T ∧
      y = overhang hN T} := by
  let B := {y:ℝ | ∃ T: Stack N, IsBalanced T ∧ HasSingleBase T ∧ y = overhang hN T}
  change overhang hN S ≤ sSup B
  have bounded: BddAbove B := by
    refine ⟨(N:ℝ),?_⟩
    rintro z ⟨T,bt,_,rfl⟩
    exact ceiling hN bt
  have applyBound (T: Stack N) (ht: IsBalanced T) (one: HasSingleBase T) :
      overhang hN T ≤ sSup B := le_csSup bounded ⟨T,ht,one,rfl⟩
  obtain ⟨u,_,maxu⟩ := exists_max_image univ S.x ⟨⟨0,hN⟩,mem_univ _⟩
  have far: overhang hN S ≤ S.x u + 1/2 :=
    Finset.sup'_le _ _ (fun j hj => add_le_add (maxu j hj) le_rfl)
  by_cases root: S.layer u = 1
  · obtain ⟨T,ht,st,gt⟩ := tower hN
    exact far.trans (((base_reach hN S hs u root).trans gt).trans (applyBound T ht st))
  by_cases ok: HasSingleBase S
  · exact applyBound S hs ok
  have above: 1 < S.layer u := by have := (hs.1.1 u).1; omega
  have lower: (univ.filter fun i => S.layer i = 1).Nonempty := by
    obtain ⟨i,_,mi⟩ := exists_min_image univ S.layer ⟨u,mem_univ u⟩
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    obtain ⟨_,F,_,nn,edge,mass,_⟩ := hs
    by_contra ng
    have z: ∀ j, F i j = 0 := by
      intro j
      by_contra nz
      have e := (edge i j nz).1
      cases j with
      | none => exact ng e
      | some j =>
        have a := mi j (mem_univ _)
        change S.layer i = S.layer j+1 at e
        omega
    have pm := sum_nonneg (s := univ) (fun j _ => nn j (some i))
    have w := mass i
    simp only [z,sum_const_zero] at w
    linarith
  obtain ⟨b,hb,right⟩ := exists_max_image _ S.x lower
  have rb := (mem_filter.mp hb).2
  obtain ⟨R,f,l1,_,c,o,mass,p⟩ :=
    collapse S hs u above b rb (fun j h => right j (mem_filter.mpr ⟨mem_univ _,h⟩))
  let L := fun i => S.layer i-1
  have two: 2 ≤ (univ.filter fun i => L i = 0).card := by
    have e: ∃ j, S.layer j = 1 ∧ j ≠ b := by
      by_contra no
      exact ok ⟨b,rb,fun j hj => by by_contra ne; exact no ⟨j,hj,ne⟩⟩
    obtain ⟨j,hj,ne⟩ := e
    have sub: ({j,b}: Finset (Fin N)) ⊆ univ.filter (fun i => L i = 0) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> simp [L,hj,rb]
    simpa [ne] using card_le_card sub
  let A := fun n:ℕ => {y:ℝ | ∃ (T: Stack n) (i: Fin n),
      IsBalanced T ∧ HasSingleBase T ∧ y = T.x i}
  have need: ∀ m:ℕ, 0 < m → (A m).Nonempty := by
    intro m hm
    obtain ⟨T,bt,ot,_⟩ := tower hm
    exact ⟨_,T,⟨0,hm⟩,bt,ot,rfl⟩
  have bound: sSup (A N) ≤ sSup B-1/2 := by
    apply csSup_le (need N hN)
    rintro y ⟨T,i,bt,ot,rfl⟩
    exact le_sub_iff_add_le.mpr ((le_sup' (fun j => T.x j+1/2) (mem_univ i)).trans (applyBound T bt ot))
  by_contra! above_all
  let gap := S.x u-sSup (A N)
  have pos: 0 < gap := by unfold gap; linarith only [far,above_all,bound]
  let h := fun n => sSup (A n) + gap
  obtain ⟨_,grow⟩ := roster4 gap pos
  have harm (i:ℕ) (p: 0 < i) := grow i 1 p _ deeper
  have mono {a b:ℕ} (pa: 0 < a) (ab: a ≤ b): h a ≤ h b := by
    induction b,ab using Nat.le_induction with
    | base => exact le_rfl
    | succ k le ih =>
      have step: h k + (1/2)/(1+k) ≤ h (k+1) := harm k (by omega)
      exact ih.trans ((le_add_of_nonneg_right (by positivity)).trans step)
  let m := N - (univ.filter fun i => L i = 0).card + 2
  have room: m ≤ N := by
    have le: (univ.filter fun i => L i = 0).card ≤ N := by
      simpa using card_le_univ (univ.filter fun i => L i = 0)
    unfold m
    omega
  have estimate: h m ≤ S.x u := (mono (by unfold m; omega) room).trans_eq
    (by unfold h gap; ring)
  exact combine first second N gap pos L R f u
    ⟨room,l1,c,o,mass,fun a l s t ta side tp div =>
      (mul_le_mul_of_nonneg_left estimate tp).trans (p a l s t ta side tp div)⟩

-- Last supremum argument adapted from R1 by @0thomas, credited above.
theorem main : H1 → H2 → type_of% @OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049.main := by
  intro first second n h
  let A := {z:ℝ | ∃ s: Stack n, IsBalanced s ∧ z = overhang h s}
  let B := {z:ℝ | ∃ s: Stack n, IsBalanced s ∧ HasSingleBase s ∧ z = overhang h s}
  change sSup A = sSup B
  have sub: B ⊆ A := by
    rintro z ⟨s,hs,_,rfl⟩
    exact ⟨s,hs,rfl⟩
  have bounded: BddAbove A := by
    refine ⟨(n:ℝ),?_⟩
    rintro z ⟨s,hs,rfl⟩
    exact ceiling h hs
  obtain ⟨t,ht,bt,_⟩ := tower h
  have hb: B.Nonempty := ⟨_,t,ht,bt,rfl⟩
  refine le_antisymm (csSup_le (hb.mono sub) ?_) (csSup_le_csSup bounded hb sub)
  rintro z ⟨s,hs,rfl⟩
  exact single first second h s hs

end OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R2
