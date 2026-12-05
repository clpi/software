import SoftwareIsComposable

/-! # Forcing rules for local simulation, proved once

    A certificate that `new` may replace `old` in every context is a local
    simulation (`LocalSimulation`, pinned model): every step `new` takes from
    (pc, memory) is matched by a path of `old` from the same state to the
    same endpoint. The pinned `reach_refinement` lifts it to every partner,
    every set of roots and every scheduler choice. It is built one program
    counter at a time (`sim_of_pcs`).

    Each rule below is a lemma for one pc, proved here once for every
    memory width, guard, address and target. A discovered certificate uses
    a rule only after its premises are checked on that program pair (by
    `rfl`). Where no rule's premises hold, `checkPc` runs `old` from each
    memory and is proved sound once (`checkPc_sound`); the kernel then runs
    it for that pc. -/

namespace Composition.Rules

open SoftwareIsComposable SharedStatePrograms OperationalSimulation

def PcSim {v p : Nat} (new old : Program v p) (pc : Fin p) : Prop :=
  ∀ memory target after, InstructionStep (new pc) memory target after →
    ∃ tail, LocalPath old (pc, memory) tail (target, after)

theorem sim_of_pcs {v p : Nat} (new old : Program v p) (h : ∀ pc, PcSim new old pc) :
    LocalSimulation new old :=
  fun pc memory target after step => h pc memory target after step

/-- The same instruction: one step. -/
theorem pc_same {v p : Nat} (new old : Program v p) (pc : Fin p) (h : new pc = old pc) :
    PcSim new old pc := by
  intro memory target after step
  rw [h] at step
  exact ⟨[(target, after)], .cons step (.nil _)⟩

/-- A halted instruction takes no step. -/
theorem pc_halt {v p : Nat} (new old : Program v p) (pc : Fin p) (h : new pc = .halt) :
    PcSim new old pc := by
  intro memory target after step
  rw [h] at step
  cases step

/-- An atomic test-and-write in place of the branch and the write it
    guards: one or two steps (PR #9's fusion lemma, any width and guard). -/
theorem pc_fuse {v p : Nat} (new old : Program v p) (pc pend : Fin p)
    (g : Guard v) (a : Fin v) (val : Guard v) (yes no : Fin p)
    (hn : new pc = .atomicTestWrite g a val yes no)
    (hb : old pc = .branch g pend no) (hw : old pend = .write a val yes) :
    PcSim new old pc := by
  intro memory target after step
  rw [hn] at step
  obtain ⟨tail, path, _⟩ := AtomicRefinement.atomic_test_write_bounded old pc pend yes no g val a
    hb hw memory after target step
  exact ⟨tail, path⟩

/-- A jump to where the old jump's target jumps: two steps. -/
theorem pc_thread {v p : Nat} (new old : Program v p) (pc m t : Fin p)
    (hn : new pc = .jump t) (ho : old pc = .jump m) (hm : old m = .jump t) :
    PcSim new old pc := by
  intro memory target after step
  rw [hn] at step
  cases step
  exact ⟨[(m, memory), (t, memory)],
    .cons (by rw [ho]; exact .jump _ _) (.cons (by rw [hm]; exact .jump _ _) (.nil _))⟩

/-- A jump in place of a branch on the constant true: one step. -/
theorem pc_constbranch {v p : Nat} (new old : Program v p) (pc y n : Fin p)
    (hn : new pc = .jump y) (ho : old pc = .branch (.constant true) y n) :
    PcSim new old pc := by
  intro memory target after step
  rw [hn] at step
  cases step
  exact ⟨[(y, memory)], .cons (by rw [ho]; exact .branchTrue _ _ _ _ rfl) (.nil _)⟩

/-- The old program's run from `s` reaches `goal` within `fuel` steps. -/
def runTo {v p : Nat} (old : Program v p) : Nat → LocalState v p → LocalState v p → Bool
  | 0, s, goal => s == goal
  | fuel + 1, s, goal => s == goal ||
      match execute (old s.1) s.2 with
      | none => false
      | some t => runTo old fuel t goal

theorem runTo_sound {v p : Nat} (old : Program v p) :
    ∀ fuel s goal, runTo old fuel s goal = true → ∃ tail, LocalPath old s tail goal := by
  intro fuel
  induction fuel with
  | zero =>
    intro s goal h
    have : s = goal := by simpa [runTo] using h
    subst this
    exact ⟨[], .nil _⟩
  | succ fuel ih =>
    intro s goal h
    simp only [runTo, Bool.or_eq_true] at h
    rcases h with h | h
    · have : s = goal := by simpa using h
      subst this
      exact ⟨[], .nil _⟩
    · cases hx : execute (old s.1) s.2 with
      | none => simp [hx] at h
      | some t =>
        rw [hx] at h
        obtain ⟨tail, path⟩ := ih t goal h
        have step := (execute_exact _ _ _ _).mp hx
        exact ⟨t :: tail, .cons step path⟩

/-- For every memory, every step `new` takes at `pc` is reached by `old`. -/
def checkPc {v p : Nat} (new old : Program v p) (pc : Fin p) (fuel : Nat) : Bool :=
  (List.finRange (2 ^ v)).all fun i =>
    match execute (new pc) (BitVec.ofFin i) with
    | none => true
    | some t => runTo old fuel (pc, BitVec.ofFin i) t

theorem checkPc_sound {v p : Nat} (new old : Program v p) (pc : Fin p) (fuel : Nat)
    (h : checkPc new old pc fuel = true) : PcSim new old pc := by
  intro memory target after step
  have hx := (execute_exact _ _ _ _).mpr step
  have hm : memory.toFin ∈ List.finRange (2 ^ v) := by simp [List.finRange, List.mem_ofFn]
  have hall := List.all_eq_true.mp h memory.toFin hm
  simp only [BitVec.ofFin_toFin, hx] at hall
  exact runTo_sound old fuel _ _ hall

/-- A configuration on a checked trace is reachable. -/
theorem reach_of_trace {v l r : Nat} (net : Network v l r) (trace : List (Config v l r))
    (s : Config v l r)
    (h : WorldMachine.traceCheck (OperationalBridge.machine net (fun _ => ([] : List Bool)))
      trace (.state s) = true) : Reach net s :=
  (OperationalBridge.reach_exact net _ s).mp (WorldMachine.traceCheck_sound _ h)

/-- A configuration outside a set that holds the roots and is closed under
    steps is unreachable. -/
theorem unreach_of_check {v l r : Nat} (net : Network v l r) (R : List (Config v l r))
    (s : Config v l r)
    (h : (checkInvariant net (fun x => decide (x ∈ R)) && !decide (s ∈ R)) = true) :
    ¬ Reach net s := by
  intro hs
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have := checked_invariant net _ h.1 hs
  rw [h.2] at this
  contradiction

theorem emits_of_trace {v l r : Nat} {O : Type} [DecidableEq O] (net : Network v l r)
    (observe : Config v l r → List O) (o : O) (trace : List (Config v l r))
    (h : WorldMachine.traceCheck (OperationalBridge.machine net observe) trace (.observation o) = true) :
    OperationalBridge.Emits net observe o :=
  (OperationalBridge.emits_exact _ _ _).mp (WorldMachine.traceCheck_sound _ h)

/-- An observation no configuration of a closed set containing the roots
    makes is never made. -/
theorem not_emits_of_check {v l r : Nat} {O : Type} [DecidableEq O] (net : Network v l r)
    (observe : Config v l r → List O) (o : O) (R : List (Config v l r))
    (h : (checkInvariant net (fun x => decide (x ∈ R)) && R.all (fun x => !decide (o ∈ observe x))) = true) :
    ¬ OperationalBridge.Emits net observe o := by
  rintro ⟨s, hs, ho⟩
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hr := checked_invariant net _ h.1 hs
  have := h.2 s (of_decide_eq_true hr)
  simp [ho] at this

#print axioms pc_same
#print axioms pc_halt
#print axioms pc_fuse
#print axioms pc_thread
#print axioms pc_constbranch
#print axioms checkPc_sound
#print axioms reach_of_trace
#print axioms unreach_of_check
#print axioms not_emits_of_check

end Composition.Rules
