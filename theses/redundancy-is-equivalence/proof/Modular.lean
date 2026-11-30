/-! # The modular and in-range rules of the exact normal form

    The one pass keys `x % m`, for a constant `m > 0` and an `x` whose
    integer value stays within 64 bits, by the integer polynomial of `x`
    with every coefficient reduced mod `m`. Three facts make that sound,
    over the integers of Lean's core, with no library beyond it.

    1. `modreduce`: a sum of coefficient-times-value terms has the same
       remainder mod `m` after every coefficient is replaced by its own
       remainder mod `m`. So two polynomials whose reduced coefficients
       agree have equal remainders, whatever values their atoms take.
    2. `inrange`: an integer within 64 bits is recovered exactly from
       its low 64 bits read as a signed number. So for such an `x` the
       64-bit value Idol computes and the integer value Python computes
       are the same number, and the remainder of one is the remainder of
       the other.
    3. `idoldiv`: Idol's division by a positive constant, which takes
       the remainder first and divides the rest, is floor division, the
       division Python performs. -/

namespace Modular

/-- A polynomial as its terms: each a coefficient and the value its
    monomial takes. -/
def eval : List (Int × Int) → Int
  | [] => 0
  | (c, v) :: xs => c * v + eval xs

/-- Reduce every coefficient mod `m`. -/
def reduce (m : Int) (p : List (Int × Int)) : List (Int × Int) :=
  p.map fun cv => (cv.1 % m, cv.2)

theorem modreduce (m : Int) (p : List (Int × Int)) :
    eval p % m = eval (reduce m p) % m := by
  induction p with
  | nil => rfl
  | cons cv xs ih =>
    obtain ⟨c, v⟩ := cv
    show (c * v + eval xs) % m = (c % m * v + eval (reduce m xs)) % m
    rw [Int.add_emod, ih, ← Int.add_emod, Int.add_emod (c % m * v),
      Int.mul_emod (c % m), Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]

/-- Two polynomials with the same reduced terms have equal remainders. -/
theorem modkey (m : Int) (p q : List (Int × Int))
    (h : reduce m p = reduce m q) : eval p % m = eval q % m := by
  rw [modreduce m p, modreduce m q, h]

/-- The low 64 bits of `x`, read as a signed number. -/
def signed64 (x : Int) : Int :=
  if x % 18446744073709551616 ≥ 9223372036854775808 then
    x % 18446744073709551616 - 18446744073709551616
  else x % 18446744073709551616

theorem inrange (x : Int) (lo : -9223372036854775808 ≤ x)
    (hi : x < 9223372036854775808) : signed64 x = x := by
  unfold signed64
  split <;> omega

theorem idoldiv (x m : Int) (hm : 0 < m) : (x - x % m) / m = x / m := by
  have h : x - x % m = m * (x / m) := by
    have := Int.emod_add_ediv x m
    omega
  rw [h, Int.mul_ediv_cancel_left _ (by omega)]

#print axioms modreduce
#print axioms modkey
#print axioms inrange
#print axioms idoldiv

end Modular
