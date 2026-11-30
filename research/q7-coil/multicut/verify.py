"""Reproduce the minimum-coordinate proof of the Q7 coil upper bound with a C++20 compiler."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, check=True, **kw)


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    expected = {
        2: (5, 5, 236883465, 40589188, 27),
        4: (56, 56, 295409983, 44228708, 28),
        6: (742, 742, 430694395, 54234421, 28),
        8: (6714, 2718, 137113975, 9443137, 28),
    }
    receipt = {}
    with tempfile.TemporaryDirectory() as raw:
        work = Path(raw)
        for binary in ["ranksets", "forests"]:
            run(["c++", "-std=c++20", "-O3", "-mpopcnt", str(source / (binary + ".cpp")), "-o", str(work / binary)])
        for k, (all_count, searched_count, calls, forests, maximum) in expected.items():
            catalogue = run([work / "ranksets", "6", str(k)]).stdout
            rows = catalogue.splitlines(keepends=True)
            assert len(rows) == all_count
            goal = 56 if k == 8 else 50
            cutoff = {2: 18, 4: 18, 6: 19, 8: 22}[k]
            relevant = [row for row in rows if k != 8 or int(row.split()[1]) >= goal]
            assert len(relevant) == searched_count
            res = run([work/"forests", "6", str(k), str(goal), str(cutoff), str(len(relevant)), "0"],
                      input=b"".join(relevant))
            data = [line.split() for line in res.stdout.splitlines()]
            assert [r[1] for r in data] == [r.split()[0] for r in relevant]
            assert all(int(r[11]) == 0 for r in data)
            assert all(cutoff - 1 + int(r[9]) < goal for r in data)
            assert (sum(int(r[3]) for r in data),sum(int(r[5]) for r in data),max(int(r[9]) for r in data)) == (calls,forests,maximum)
            receipt[str(k)] = dict(endpoint_orbits=all_count, searched=searched_count,
                endpoint_catalogue_sha256=hashlib.sha256(catalogue).hexdigest(),
                native_calls=calls, forests=forests, max_facet_vertices=maximum, forbidden_total=goal,
                checked_pairs=sum(int(r[13]) for r in data), matching=0)
        # A known induced 48-cycle shows sharpness; the listed directions are in cyclic order.
        transitions = "012031041524104513526351301231536240630132035136"
        vertices=[]
        x=0
        for digit in transitions:
            vertices.append(x)
            x ^= 1 << int(digit)
        assert x == 0 and len(set(vertices)) == len(vertices) == 48
        assert all(sum((u^v).bit_count() == 1 for v in vertices) == 2 for u in vertices)
        receipt["positive"] = {"vertices": 48, "transitions": transitions}
    out=json.dumps(receipt,indent=2)+"\n"
    if args.receipt:
        args.receipt.write_text(out)
    print(out,end="")


if __name__ == "__main__":
    main()
