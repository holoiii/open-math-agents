# Checking the maximum coil length in the seven-dimensional cube

The largest induced cycle in the seven-dimensional binary hypercube has 48 vertices. This archive reproduces the result computed by Kochut in 1996. It contains a length-48 witness, an exhaustive SAT computation with independently verified LRAT proofs, and a second computation that enumerates induced paths. The complete upper bound has yet to pass the Left to Solve Lean checker. [Kochut, 1996](https://plouffe.fr/OEIS/archive_in_pdf/kochut.pdf)

## Replay the full SAT proof

On a POSIX system, install Python 3.10 or later, a C compiler, and CaDiCaL 2.1.2. From this directory run

```sh
sha256sum -c SHA256SUMS
mkdir -p replay
tar -xzf q7-sat-regeneration.tgz -C replay
sh replay/sat/reproduce.sh
```

This regenerates each formula, streams its proof through the bundled independent LRAT checker, and compares the formula and proof digests with the reference results. The script writes a replay log and can resume an interrupted run in the same directory. A fresh extraction repeats all 46 cases. Set `CADICAL` to the absolute path of your solver if needed. [Encoding and completeness argument](METHOD.md) · [Individual case receipts](proofs.jsonl)

The run generated 972,541,877 bytes of binary LRAT traces across 46 cases. The sum of the solver and checker wall times over those cases was 524.747 seconds, excluding Python formula generation. The archive retains source, generator inputs, two small sample certificates, and the per-case digests. It regenerates the full traces on demand. SHA-256 of the regeneration archive is `3aed162f8ec79a5abb679521dafc85d1793522accde4318d4618964b9f4a9361`. [Aggregate receipt](receipt.json)

## Replay the independent path search

With a C++20 compiler, run

```sh
cd walk
c++ -O3 -march=native -std=c++20 two-base.cpp -o q7-two
./q7-two 6 28 3 8 15 8
./q7-two 7 50 5 9 15 8
python3 verify_witness.py
```

This implementation grows both ends of an induced path and rules out completion when too few vertices remain. Its Q7 run completed after 277,615,033 visited states. The Python script verifies every vertex pair of the explicit 48-cycle. The five fixed initial coordinate flips in the Q7 path search use a separate rainbow-path lemma. The SAT calculation covers all cycles using its own independent normalization. [Search algorithms and additional replay commands](walk/REVIEW.md) · [Q7 search output](walk/two-q7-full.log)

## Search from the 46 external-star representatives

A further check searched each classified starting neighborhood directly using degree propagation and face occupancy bounds. It independently reproduced the negative result inside all 46 cases. [Source, results, and replay commands](star/README.md)
