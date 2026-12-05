import SoftwareIsComposable

/-! # The contextual-replacement result, reproduced at the pin

    The claims of the scratch harness reported for PR #9, each checked here
    against the pinned model:

    1. The atomic acquire is simulated by the branch-then-write it replaces
       (`local_simulation`), and that lifts to every unchanged partner
       program, every common set of roots and every scheduler choice
       (`contextual`).
    2. The deceptive control: with the partner disabled, the two versions
       refine each other by observation in both directions
       (`isolated_forward`, `isolated_backward`). With an atomic partner
       enabled, the non-atomic version reaches a collision, by a checked
       trace (`mixed_collision`), and the replaced network never does
       (`replaced_safe`).
    3. So contextual refinement holds atomic to non-atomic and fails the
       other way (`reverse_rejected`), although isolated observation cannot
       tell the two apart. -/

namespace Composition.Repro

open SoftwareIsComposable SharedStatePrograms OperationalExamples
  OperationalSimulation AtomicRefinement

theorem local_simulation : LocalSimulation atomicCode nonAtomicCode :=
  atomic_local_simulation

theorem contextual {r : Nat} (right : Program 1 r) (roots : List (Config 1 3 r))
    (el er : Bool) {s : Config 1 3 r}
    (reachable : Reach (⟨atomicCode, right, roots, el, er⟩ : Network 1 3 r) s) :
    Reach (⟨nonAtomicCode, right, roots, el, er⟩ : Network 1 3 r) s :=
  atomic_left_reach ⟨nonAtomicCode, right, roots, el, er⟩ rfl reachable

def isolatedAtomic : Network 1 3 3 := network atomicCode atomicCode true false
def mixed : Network 1 3 3 := network nonAtomicCode atomicCode true true

/-- With the partner disabled, the right counter stays at 0, so the only
    observation either isolated network can make is the left entry. -/
theorem isolated_only_left (net : Network 1 3 3) (disabled : net.enabledRight = false)
    (roots : net.initial = [initial]) (o : Observation)
    (h : OperationalBridge.Emits net observe o) : o = .leftInside := by
  obtain ⟨s, hs, ho⟩ := h
  have frozen : s.rightPC = 0 := disabled_right_counter_fixed net 0 disabled
    (by intro q hq; rw [roots] at hq; have h : q = initial := List.mem_singleton.mp hq; subst q; rfl) hs
  cases o with
  | leftInside => rfl
  | rightInside =>
    have : s.rightPC = 2 := by
      by_cases hl : s.leftPC = 2 <;> by_cases hr : s.rightPC = 2 <;> simp_all [observe]
    rw [frozen] at this; exact absurd this (by decide)
  | collision =>
    have := ((collision_observation_exact s).mp ho).2
    rw [frozen] at this; exact absurd this (by decide)

theorem isolated_left_trace :
    WorldMachine.traceCheck (OperationalBridge.machine isolatedLeft observe)
      [initial, ⟨1, 0, 0⟩, ⟨2, 0, 1⟩] (.observation .leftInside) = true := by decide

theorem isolated_atomic_trace :
    WorldMachine.traceCheck (OperationalBridge.machine isolatedAtomic observe)
      [initial, ⟨2, 0, 1⟩] (.observation .leftInside) = true := by decide

theorem isolated_left_enters :
    OperationalBridge.Emits isolatedLeft observe .leftInside :=
  (OperationalBridge.emits_exact _ _ _).mp (WorldMachine.traceCheck_sound _ isolated_left_trace)

theorem isolated_atomic_enters :
    OperationalBridge.Emits isolatedAtomic observe .leftInside :=
  (OperationalBridge.emits_exact _ _ _).mp (WorldMachine.traceCheck_sound _ isolated_atomic_trace)

theorem isolated_forward :
    WorldMachine.observationRefines (OperationalBridge.machine isolatedAtomic observe)
      (OperationalBridge.machine isolatedLeft observe) = true := by
  apply (WorldMachine.observationRefines_exact _ _).mpr
  intro o ho
  have := isolated_only_left isolatedAtomic rfl rfl o ((OperationalBridge.emits_exact _ _ _).mp ho)
  subst this
  exact (OperationalBridge.emits_exact _ _ _).mpr isolated_left_enters

theorem isolated_backward :
    WorldMachine.observationRefines (OperationalBridge.machine isolatedLeft observe)
      (OperationalBridge.machine isolatedAtomic observe) = true := by
  apply (WorldMachine.observationRefines_exact _ _).mpr
  intro o ho
  have := isolated_only_left isolatedLeft rfl rfl o ((OperationalBridge.emits_exact _ _ _).mp ho)
  subst this
  exact (OperationalBridge.emits_exact _ _ _).mpr isolated_atomic_enters

/-- Left reads the free bit, the atomic partner takes it and enters, left
    writes and enters too. -/
def mixedTrace : List State := [initial, ⟨1, 0, 0⟩, ⟨1, 2, 1⟩, ⟨2, 2, 1⟩]

theorem mixed_collision :
    WorldMachine.traceCheck (OperationalBridge.machine mixed observe)
      mixedTrace (.observation .collision) = true := by decide

theorem replaced_safe : ¬ OperationalBridge.Emits repaired observe .collision :=
  repaired_never_emits_collision

theorem mixed_emits_collision : OperationalBridge.Emits mixed observe .collision :=
  (OperationalBridge.emits_exact _ _ _).mp (WorldMachine.traceCheck_sound _ mixed_collision)

theorem reverse_rejected :
    WorldMachine.jointRefines (OperationalBridge.machine mixed observe)
      (OperationalBridge.machine repaired observe) = false := by
  cases h : WorldMachine.jointRefines (OperationalBridge.machine mixed observe)
      (OperationalBridge.machine repaired observe)
  · rfl
  · have included := WorldMachine.jointRefines_implies_observationRefines _ _ h
    have emitted := (WorldMachine.observationRefines_exact _ _).mp included .collision
      ((OperationalBridge.emits_exact mixed observe .collision).mpr mixed_emits_collision)
    exact False.elim (repaired_never_emits_collision
      ((OperationalBridge.emits_exact repaired observe .collision).mp emitted))

#print axioms contextual
#print axioms isolated_forward
#print axioms isolated_backward
#print axioms mixed_collision
#print axioms reverse_rejected

end Composition.Repro
