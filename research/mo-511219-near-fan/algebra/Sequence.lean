import algebra.Core

namespace NearFan
open Finset

def F (v k : ℕ) : ℤ :=
    if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
      (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0
def shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0
def P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)
def N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
    2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k

end NearFan
