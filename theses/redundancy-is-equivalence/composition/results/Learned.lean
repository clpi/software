import Composition.Rules

namespace Composition.Learned

open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules

theorem learned_0_general {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Fin v) (x2 : Guard v) (x3 : Fin p)
    (hn : new x0 = (.write x1 x2 x3)) (h0 : old x0 = (.write x1 x2 x3)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | write _ _ _ _ => exact ⟨[(x3, (writeBit memory x1 (evalGuard x2 memory)))], (.cons (by rw [h0]; exact .write _ _ _ _) (.nil _))⟩

theorem learned_1_general {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Guard v) (x2 : Fin p) (x3 : Fin p)
    (hn : new x0 = (.branch x1 x2 x3)) (h0 : old x0 = (.branch x1 x2 x3)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | branchTrue _ _ _ _ he => exact ⟨[(x2, memory)], (.cons (by rw [h0]; exact .branchTrue _ _ _ _ (by first | assumption | rfl | simp_all [evalGuard])) (.nil _))⟩
  | branchFalse _ _ _ _ he => exact ⟨[(x3, memory)], (.cons (by rw [h0]; exact .branchFalse _ _ _ _ (by first | assumption | rfl | simp_all [evalGuard])) (.nil _))⟩

theorem learned_2_general {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Fin p)
    (hn : new x0 = (.jump x1)) (h0 : old x0 = (.jump x1)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | jump _ _ => exact ⟨[(x1, memory)], (.cons (by rw [h0]; exact .jump _ _) (.nil _))⟩

theorem learned_3_general {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Guard v) (x2 : Fin v) (x3 : Guard v) (x4 : Fin p) (x5 : Fin p) (x6 : Fin p)
    (hn : new x0 = (.atomicTestWrite x1 x2 x3 x4 x5)) (h0 : old x0 = (.branch x1 x6 x5)) (h1 : old x6 = (.write x2 x3 x4)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | atomicTrue _ _ _ _ _ _ he => exact ⟨[(x6, memory), (x4, (writeBit memory x2 (evalGuard x3 memory)))], (.cons (by rw [h0]; exact .branchTrue _ _ _ _ (by first | assumption | rfl | simp_all [evalGuard])) (.cons (by rw [h1]; exact .write _ _ _ _) (.nil _)))⟩
  | atomicFalse _ _ _ _ _ _ he => exact ⟨[(x5, memory)], (.cons (by rw [h0]; exact .branchFalse _ _ _ _ (by first | assumption | rfl | simp_all [evalGuard])) (.nil _))⟩

theorem learned_4_general {v p : Nat} (new old : Program v p) (x0 : Fin p)
    (hn : new x0 = .halt) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step

theorem learned_5_general {v p : Nat} (new old : Program v p) (x0 : Fin p)
    (hn : new x0 = (.jump x0)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | jump _ _ => exact ⟨[], (.nil _)⟩

theorem learned_6_general {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Guard v) (x2 : Fin p)
    (hn : new x0 = (.branch x1 x2 x0)) (h0 : old x0 = (.branch x1 x2 x0)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | branchTrue _ _ _ _ he => exact ⟨[(x2, memory)], (.cons (by rw [h0]; exact .branchTrue _ _ _ _ (by first | assumption | rfl | simp_all [evalGuard])) (.nil _))⟩
  | branchFalse _ _ _ _ he => exact ⟨[], (.nil _)⟩

theorem learned_7_general {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Guard v) (x2 : Fin p)
    (hn : new x0 = (.branch x1 x0 x2)) (h0 : old x0 = (.branch x1 x0 x2)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | branchTrue _ _ _ _ he => exact ⟨[], (.nil _)⟩
  | branchFalse _ _ _ _ he => exact ⟨[(x2, memory)], (.cons (by rw [h0]; exact .branchFalse _ _ _ _ (by first | assumption | rfl | simp_all [evalGuard])) (.nil _))⟩

theorem learned_12_general {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Guard v) (x2 : Fin v) (x3 : Guard v) (x4 : Fin p) (x5 : Fin p)
    (hn : new x0 = (.atomicTestWrite x1 x2 x3 x4 x0)) (h0 : old x0 = (.branch x1 x5 x0)) (h1 : old x5 = (.write x2 x3 x4)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | atomicTrue _ _ _ _ _ _ he => exact ⟨[(x5, memory), (x4, (writeBit memory x2 (evalGuard x3 memory)))], (.cons (by rw [h0]; exact .branchTrue _ _ _ _ (by first | assumption | rfl | simp_all [evalGuard])) (.cons (by rw [h1]; exact .write _ _ _ _) (.nil _)))⟩
  | atomicFalse _ _ _ _ _ _ he => exact ⟨[], (.nil _)⟩

theorem learned_14_general {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Fin p) (x2 : Fin p)
    (hn : new x0 = (.jump x1)) (h0 : old x0 = (.jump x2)) (h1 : old x2 = (.jump x1)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | jump _ _ => exact ⟨[(x2, memory), (x1, memory)], (.cons (by rw [h0]; exact .jump _ _) (.cons (by rw [h1]; exact .jump _ _) (.nil _)))⟩

theorem learned_15_general {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Guard v)
    (hn : new x0 = (.branch x1 x0 x0)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | branchTrue _ _ _ _ he => exact ⟨[], (.nil _)⟩
  | branchFalse _ _ _ _ he => exact ⟨[], (.nil _)⟩

theorem learned_22_guards {v p : Nat} (new old : Program v p) (x0 : Fin p) (x1 : Fin p)
    (hn : new x0 = (.jump x1)) (h0 : old x0 = (.branch (.constant true) x1 x0)) :
    PcSim new old x0 := by
  intro memory target after step
  rw [hn] at step
  cases step with
  | jump _ _ => exact ⟨[(x1, memory)], (.cons (by rw [h0]; exact .branchTrue _ _ _ _ (by first | assumption | rfl | simp_all [evalGuard])) (.nil _))⟩

end Composition.Learned
