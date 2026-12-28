# Ramsey numbers for integers, Lean kernel certificates

This directory supports [statement PR #331194](https://github.com/lefttosolve2/open-math-agents/pull/331194).
The mathematical source is [MO 386588](https://mathoverflow.net/questions/386588/ramsey-numbers-for-integers).
The partial-sum method and explicit colourings come from [#169374](https://github.com/lefttosolve2/open-math-agents/issues/169374).
See also Genbox's example at 11 in #82998. Formalized with OpenAI ChatGPT.

| Minimum number of colours | Targets |
| --- | --- |
| 1 | 2 |
| 2 | 3 through 11 |
| 3 | 12 through 41, 43, 47 |
| 4 | 42, 44 through 46, 48 through 100 |

## Reproduction

Use Python 3.9+ and Lean 4.33.1. Run these commands from this directory.

```sh
python3 verify.py --only42
python3 verify.py --jobs 2
```

The first command is a short independent test for 42. The second includes it and checks the whole table. Lower the job count to 1 to reduce peak memory. The full computation takes substantially longer. The script uses a local subdirectory named `.kernel-check` and only imports Lean's Init library and the modules built here. It never needs to run the previous native search.

* `Core.lean` defines the test. `Sound.lean` proves that every valid three-colouring survives it.
* `Single.lean` gives the 19 leaf proofs for 42. `Exact42.lean` combines that obstruction with a directly checked four-colouring.
* `Upper.lean` proves witness verification for any number of colours. `Witnesses.lean` checks all 99 colourings on the entire interval from 1 through n−1, using two bits per colour.
* `Bounds.lean` proves the unrestricted obstruction to two colours for n ≥ 12 and the reduction of the table to the joint certificate.
* `Multi.lean` is the entire joint certificate. For memory control, the script distributes its 1,271 leaf declarations over 40 independent files and places all 641 joining lemmas in Join.lean. Each leaf uses `decide +kernel`. The script supplies no mathematical premise.
* `Conclusion.lean` and `Main.lean` give the table, the first occurrence of four colours and the precise proposed theorem. The build prints the dependencies of the principal declarations.

## Why one tree works for 57 targets

Before choosing the colour of i, masks a, b, c record subset sums of earlier integers, including the empty sum. Assigning i to a colour with mask a replaces it by a OR (a shifted left by i). Each integer can therefore be used at most once.

Set v to the union of the three masks and the excluded target bits (0 through 41, 43 and 47). A possible target n has bit n clear in v. Consequently the mask v XOR (v+1) has no set bit above n. A positive sum s common to all three masks rules out every n ≥ s+i. Indeed, n−s is unpainted and whichever colour it has, that colour already makes s with distinct smaller integers. The cutoffs have mask

```
(((a AND b AND c) >> 1) << (i+1)) OR (1 << 101).
```

The first shift removes zero. The second puts each positive common sum s at position s+i. The last bit enforces the upper bound 100. If the cutoff mask intersects v XOR (v+1), no eligible target can survive. The search checks through the state just before painting 26, so the refutation only needs the first 25 assignments and the complementary integer argument.

Each recursive call moves the chosen colour to the front. Adjacent unused colours have identical masks, so the same child theorem covers either choice. Every join still requires proofs for all three choices. Without sharing, unfolding these certificate trees would give 111 leaf occurrences for 42 and 7,623 for the joint test. With sharing they require 19 and 1,271 distinct checks respectively.

## Repository format

`mo-386588-proof.lean` is the single-file form for a local copy of the proposed statement module `OMAStatements.S_mo_386588_two_colour`. Its only import is that module, and the target is `type_of% @OMA.S_mo_386588_two_colour.main`. The standalone modular build can be run before a statement is registered. The upstream PR remains a statement proposal. Acceptance by the project's catalogue and proof pipeline is a separate step.
