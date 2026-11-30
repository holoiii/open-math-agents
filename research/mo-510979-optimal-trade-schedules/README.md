# Optimal token-trading schedules

The question is [MO 510979](https://mathoverflow.net/questions/510979). A swap exchanges the contents of two distinct boxes. The initial holdings count. This directory contains schedules for every odd size from 5 through 31. Every swap gives both boxes a token they have never held. The schedules therefore attain the counting lower bound of n(n−1)/2 trades.

The cases 5, 7, and 9 were in JetfiRex’s question. Left to Solve board note #749245 by @davidNbreslauer established 11 and 13. The source’s multiplicative construction already gives 25; @saphitv formalized it and the reduction to prime and triple-prime seed sizes in notes #750399–750402 and #751577. Our new cases are 15, 17, 19, 21, 23, 27, 29, and 31. Taking products gives additional infinite families. The additional [periodic construction](periodic/MANUAL.md) gives two four-periodic families covering all odd sizes from 21 on. The finite checks of the signed displacement windows run with Python’s standard library. The [complete original theorem](accepted/proofs/mo-510979.lean) passed the [unmodified competition checker](accepted/verdict.json) in 64.74 seconds on all odd sizes at once, with exactly the three standard axioms.

## Replaying the witnesses

Each `freshN.txt` begins with the number of boxes and a zero marking complete coverage. The remaining lines are the zero-based indices of the two exchanged boxes in chronological order.

```sh
python3 verify.py fresh*.txt
```

The independent Python verifier starts with the identity arrangement, rejects each repeated arrival, and checks every ordered box/token pair. The two C++ files implement the randomized search that produced the witnesses. The search reverses or transposes the histories, removes a random selection of terminal commuting swaps, and extends the history by swaps that produce two new visits. The enhanced version can remove from one end and grow from the other.

## Lean

Pinned project dependencies are Lean 4.33.1, formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The unmodified statement in `statements/mo-510979.lean` has Git blob `cb346f914964d7a9e571a39f09119c918f8b5228`. Its definitions use Lean lists of swaps and their chronological prefixes.

`certify.py` generates a Lean proof for each witness. A table supplies the first visit time for each box/token pair. The kernel evaluates the original `tokenAt` definition at each claimed time. `Lower.lean` formalizes the source’s counting argument and turns these witnesses into proofs of the exact minimum.

The archived kernel receipts cover n = 15, 17, 19, 21, 23, 27, 29. For each such n the axioms are `propext`, `Classical.choice`, and `Quot.sound`. The remaining schedules have passed the independent Python verifier. See [receipts.json](receipts.json) for the status and digest of each schedule.

In an OMA Lean project exposing `OMAStatements.S_mo_510979`, run the following inside this directory.

```sh
python3 certify.py fresh*.txt
lake env lean Lower.lean
lake env lean Checked15.lean
```
