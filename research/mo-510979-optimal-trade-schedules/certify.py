from pathlib import Path
import sys
for arg in sys.argv[1:]:
    path=Path(arg)
    n,deficit,*raw=map(int,path.read_text().split())
    assert deficit==0
    tours=list(zip(raw[::2],raw[1::2])); assert len(tours)==n*(n-1)//2
    tokens=list(range(n)); first=[{i:0} for i in tokens]
    for t,(a,b) in enumerate(tours,1):
        tokens[a],tokens[b]=tokens[b],tokens[a]
        for box in (a,b):
            assert tokens[box] not in first[box]
            first[box][tokens[box]]=t
    fn=f'Checked{n}'
    cert='!['+',\n    '.join('!['+','.join(str(row[t]) for t in range(n))+']' for row in first)+']'
    ws='['+',\n    '.join(','.join(f'({a},{b})' for a,b in tours[t:t+10]) for t in range(0,len(tours),10))+']'
    source=f'''import Mathlib
import OMAStatements.S_mo_510979

open OMA.S_mo_510979
namespace SwapSchedules

private def w{n} : List (Fin {n} × Fin {n}) :=
  {ws}

private def first{n} : Fin {n} → Fin {n} → Fin ({len(tours)} + 1) :=
  {cert}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem visits{n} : ∀ i j : Fin {n}, tokenAt w{n} (first{n} i j).val i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharp{n} : ∃ w : List (Fin {n} × Fin {n}), w.length = ({n} : ℕ).choose 2 ∧ Complete w := by
  refine ⟨w{n}, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  exact ⟨⟨(first{n} i j).val, (first{n} i j).isLt⟩, visits{n} i j⟩

end SwapSchedules

#print axioms SwapSchedules.sharp{n}
'''
    Path(fn+'.lean').write_text(source)
