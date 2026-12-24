import Target
import Packed
namespace Twin
open Delta
def smear (x : ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => (x >>> k) ||| smear x k

def trials (x n j : ℕ) :=
  let r := stripes 18 j
  let z := (x >>> 1) ^^^ (r*n)
  decide (x >>> (18*j+1) % 131072 = n ∧ (smear z 17 &&& r) = r)

def test (n j : ℕ) := decide (1 < n ∧ j < size) && trials (packed*packed) n j &&
    (israelTable[n-1]? == some (Int.ofNat (6*j+2)))
end Twin
