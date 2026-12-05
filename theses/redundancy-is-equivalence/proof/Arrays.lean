/-! # An array a loop rewrites, as a schedule

    `exact/units.py` (`array_state`) reads a loop that keeps the last `L`
    entries of a sequence `S` in `L` slots (a ring: entry `k` in slot
    `k % L`) as reading `S` itself. At step `j` it writes `S j` to slot
    `j % L`; reads of slot `(j - d) % L` with `1 ≤ d ≤ L` before the write
    are `S (j - d)`, and slot `j % L` after the write is `S j`.

    1. `slotne`: two indices less than `L` apart sit in different slots.
    2. `ringwindow`: if every slot holds the entry of the last `L` indices
       that maps to it, writing `S j` to slot `j % L` keeps that true one
       step later.
    3. `ringread`: so, under the window, slot `(j - d) % L` holds
       `S (j - d)` for `1 ≤ d ≤ L`, and after the write slot `j % L` holds
       `S j`.

    Only core Lean is used. -/

namespace Arrays

theorem slotne (L k j : Nat) (hk : k < j) (hj : j < k + L) : k % L ≠ j % L := by
  intro h
  have e1 := Nat.mod_add_div k L
  have e2 := Nat.mod_add_div j L
  by_cases hq : j / L ≤ k / L
  · have := Nat.mul_le_mul_left L hq
    omega
  · have hq' : k / L + 1 ≤ j / L := by omega
    have := Nat.mul_le_mul_left L hq'
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

/-- The window: slot `k % L` holds `S k` for each `k` in `[j - L, j)`. -/
def window (L : Nat) (A : Nat → Nat) (S : Nat → Nat) (j : Nat) : Prop :=
  ∀ k, k < j → j ≤ k + L → A (k % L) = S k

/-- Write `x` at slot `i`. -/
def write (A : Nat → Nat) (i x : Nat) : Nat → Nat :=
  fun s => if s = i then x else A s

theorem ringwindow (L : Nat) (A S : Nat → Nat) (j : Nat) (h : window L A S j) :
    window L (write A (j % L) (S j)) S (j + 1) := by
  intro k hk hj
  unfold write
  by_cases hkj : k = j
  · subst hkj
    simp
  · have hlt : k < j := by omega
    have hne : k % L ≠ j % L := slotne L k j hlt (by omega)
    simp [hne]
    exact h k hlt (by omega)

theorem ringread (L : Nat) (A S : Nat → Nat) (j d : Nat) (h : window L A S j)
    (hd1 : 1 ≤ d) (hd2 : d ≤ L) (hj : d ≤ j) : A ((j - d) % L) = S (j - d) :=
  h (j - d) (by omega) (by omega)

theorem ringnow (L : Nat) (A S : Nat → Nat) (j : Nat) :
    write A (j % L) (S j) (j % L) = S j := by
  simp [write]

#print axioms slotne
#print axioms ringwindow
#print axioms ringread
#print axioms ringnow

end Arrays
